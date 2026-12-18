import Conjectures.Goldbach.AlreadFourTerm.Abc.WittCoordinates
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M53441 -/
section
noncomputable section
namespace APF.PPM.WCP.VarPderivCTheory
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
section ring
variable {K : Type} [CommRing K] {y : inrE dep}
theorem finsupp35 (x : inrE dep) (Q R : psIdl K dep) :
    D p K (Finsupp.single x 1) (Q * R) = Q * D p K (Finsupp.single x 1) R + R * D p K (Finsupp.single x 1) Q := by
  rw [finsuppEqInr x (Q * R), finsuppEqInr x Q, finsuppEqInr x R, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [pderiv_mul]
  ring
omit [Fintype ι] in
theorem finsuppMembership_2 (hy : y.1.2 + 1 = dep y.1.1) (x u : inrE dep) :
    D p K (Finsupp.single x 1) (X u) ∈ saMvP K y := by
  refine supported_mono ?_ (finsupp18 x u).2.2
  rintro t ⟨h1, h2⟩ rfl
  have := u.2
  rw [← h1] at this
  omega
theorem finsuppMembership_4 (hy : y.1.2 + 1 = dep y.1.1) (x : inrE dep) {a : psIdl K dep} (ha : a ∈ saMvP K y) :
    D p K (Finsupp.single x 1) a ∈ saMvP K y := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, -, rfl⟩ := ha; exact finsuppMembership_2 hy x u
  | algebraMap c =>
    rw [finsuppEqInr]
    exact sum_mem fun u _ => by rw [algebraMap_eq, pderiv_C, mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb => rw [finsupp35]; exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)
theorem finsuppEqPderiv (hy : y.1.2 + 1 = dep y.1.1) (Q : psIdl K dep) : D p K (Finsupp.single y 1) Q = pderiv y Q := by
  rw [finsuppEqInr, Finset.sum_eq_single y, (finsupp18 y y).1 rfl, one_mul]
  · intro u _ hu
    rw [(finsupp18 y u).2.1, zero_mul]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    have h1 : u.1.1 = y.1.1 := not_not.1 h1
    have := u.2
    rw [h1] at this
    exact hu (Subtype.ext (Prod.ext h1 (by omega)))
  · simp
variable (K y) in
def conj (E : Module.End K (psIdl K dep)) : Polynomial (saMvP K y) →+ Polynomial (saMvP K y) :=
  AddMonoidHom.mk' (fun f => θ K y (E (ε K y f))) fun f g => by rw [map_add, map_add, map_add]
omit [Fintype ι] in
theorem conjEq_3 (E : Module.End K (psIdl K dep)) (f : Polynomial (saMvP K y)) :
    conj K y E f = θ K y (E (ε K y f)) := rfl
omit [Fintype ι] in
theorem conjEqPow (E : Module.End K (psIdl K dep)) (i : ℕ) (Q : psIdl K dep) :
    (conj K y E)^[i] (θ K y Q) = θ K y ((E ^ i) Q) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, conjEq_3, qEq_3, pow_succ', mul_apply_eq_comp]
theorem conjFinsupp (hy : y.1.2 + 1 = dep y.1.1) (x : inrE dep) : ConstSaturation (conj K y (D p K (Finsupp.single x 1))) where
  mul f g := by
    rw [conjEq_3, conjEq_3, conjEq_3, map_mul, finsupp35, map_add, map_mul, map_mul, fEq_8, fEq_8]
  const a := ⟨⟨_, finsuppMembership_4 hy x a.2⟩, by rw [conjEq_3, polynomialEqA]; exact polynomialEq_34 ⟨_, finsuppMembership_4 hy x a.2⟩⟩
  var := ⟨⟨_, finsuppMembership_2 hy x y⟩, by rw [conjEq_3, polynomialEq_31]; exact polynomialEq_34 ⟨_, finsuppMembership_2 hy x y⟩⟩
theorem powMemSubmodDep_4 {ω : ι → ℝ} {γ : ℝ} {Q : psIdl K dep} (h : Q ∈ smDep2 p dep K ω γ) (I : ProjH dep) (i : ℕ) :
    (D p K I ^ i) Q ∈ smDep2 p dep K ω (γ - i * idlEqP p ω I) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact depMem10 I ih
omit [Fintype ι] [DecidableEq ι] in
theorem oneEq_80 (hy : y.1.2 + 1 = dep y.1.1) : natBd p y = 1 := by
  rw [natBd, hy, div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
theorem mulEq_569 {ω : ι → ℝ} {I J : ProjH dep} {k : ℕ} (h : domDeg p J = k • domDeg p I) :
    idlEqP p ω J = k * idlEqP p ω I := by
  rw [depE, depE, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
  ring
end ring
variable {K : Type} [Field K] [Infinite K]
theorem powMemIdeal_4 (I : ProjH dep) (i : ℕ) {c : ℝ} (h : i * idlEqP p 1 I ≤ c) (Q : psIdl K dep) :
    (D p K I ^ i) Q ∈ Ideal.span {x | ∃ J : ProjH dep, idlEqP p 1 J ≤ c ∧ x = D p K J Q} := by
  have hE := powMemSubmod_3 (p := p) (K := K) I i
  generalize D p K I ^ i = E at hE
  induction hE using Submodule.span_induction with
  | mem E hE =>
    obtain ⟨J, hJA, rfl⟩ := hE
    exact Ideal.subset_span ⟨J, (mulEq_569 hJA).trans_le h, rfl⟩
  | zero => exact zero_mem _
  | add E E' _ _ hE hEImpl => exact add_mem hE hEImpl
  | smul a E _ hE =>
    rw [LinearMap.smul_apply, smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ hE
theorem sEq_4 [CharP K p] {y : inrE dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0) :
    ∃ x : inrE dep, natBd p x * p = 1 ∧ ∀ Q : psIdl K dep, (D p K (Finsupp.single x 1) ^ p) Q = pderiv y Q := by
  obtain ⟨⟨l, j⟩, hj⟩ := y
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy0
  refine ⟨⟨(l, j), by dsimp only at hj ⊢; omega⟩, ?_, fun Q => ?_⟩
  · have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hy' : j + 1 + 1 = dep l := hy
    change (p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l * p = 1
    rw [← hy', div_mul_eq_mul_div, ← pow_succ, div_self (pow_ne_zero _ hp)]
  · rw [finsupp21 l j 1 hj]
    exact finsuppEqPderiv hy Q
end APF.PPM.WCP.VarPderivCTheory
end
end
/- P.M28689 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
theorem depDistinct [CharP K p] [Infinite K] {y : inrE dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : psIdl K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ smDep2 p dep K 1 γ) (hp : γ < p) :
    ∃ Q₁ γ₁, Q₁ ≠ 0 ∧ Q₁ ∈ smDep2 p dep K 1 γ₁ ∧ γ₁ ≤ (γ + 1) * γ ∧ Q₁ ∈ idealDep p 1 Q ∧
      Q₁ ∈ supported K {u : inrE dep | u ≠ y} := by
  obtain ⟨x, hx, hxp⟩ := VarPderivCTheory.sEq_4 (p := p) (K := K) hy hy0
  set E := D p K (Finsupp.single x 1) with hE
  set f := VarPderivCTheory.θ K y Q with hf
  have rEqZero : f ≠ 0 := fun h => hQ (by rw [← VarPderivCTheory.qEq_3 (y := y) Q, ← hf, h, map_zero])
  have hdy : (1 : ι → ℝ) y.1.1 * natBd p y = 1 := by rw [VarPderivCTheory.oneEq_80 hy, Pi.one_apply, one_mul]
  have hdx : idlEqP p 1 (Finsupp.single x 1) = natBd p x := by
    rw [VarPderivCTheory.finsuppEqMul, Pi.one_apply, Nat.cast_one, one_mul, one_mul]
  have hd : (f.natDegree : ℝ) ≤ γ := by
    have h0 : (f.coeff f.natDegree : psIdl K dep) ≠ 0 := fun h =>
      rEqZero (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext h))
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have h1 := depIffSupp2.1 (VarPderivCTheory.coeffMemSubmodDep_3 hγ f.natDegree) a ha
    have h2 := degNonneg (p := p) (ω := 1) (fun _ => zero_le_one) a
    rw [h1, hdy] at h2
    linarith
  have hdpImpl : f.natDegree < p := by exact_mod_cast hd.trans_lt hp
  have : CharP (VarPderivCTheory.saMvP K y) p := charP_of_injective_algebraMap (algebraMap K (VarPderivCTheory.saMvP K y)).injective p
  have htriAux : VarPderivCTheory.ConstSaturation (VarPderivCTheory.conj K y E) := VarPderivCTheory.conjFinsupp hy x
  have oneLeExpExp (g : Polynomial (VarPderivCTheory.saMvP K y)) : (VarPderivCTheory.conj K y E)^[p] g = Polynomial.derivative g := by
    rw [← VarPderivCTheory.fEq_8 g, VarPderivCTheory.conjEqPow, hxp, VarPderivCTheory.pderivEqPoly_4]
  set M := Matrix.of fun i k : Fin (f.natDegree + 1) => ((VarPderivCTheory.conj K y E)^[i] f).coeff k with hM
  refine ⟨(M.det : VarPderivCTheory.saMvP K y), ∑ i : Fin (f.natDegree + 1), (γ - i * natBd p x - i), ?_, ?_, ?_, ?_, M.det.2⟩
  · exact fun h => htriAux.matNeZero4 oneLeExpExp rEqZero hdpImpl (Subtype.ext h)
  · have hdetAux : ((M.det : VarPderivCTheory.saMvP K y) : psIdl K dep) = ((VarPderivCTheory.saMvP K y).val.mapMatrix M).det :=
      AlgHom.map_det (VarPderivCTheory.saMvP K y).val M
    rw [hdetAux]
    refine VarPderivCTheory.detMemSubmodDep (c := fun k => (k : ℝ)) fun i k => ?_
    have := VarPderivCTheory.coeffMemSubmodDep_3 (y := y) (VarPderivCTheory.powMemSubmodDep_4 hγ (Finsupp.single x 1) i) k
    rwa [hdy, hdx, mul_one, ← VarPderivCTheory.conjEqPow] at this
  · have hValueNonneg_24 : 0 ≤ γ := (Nat.cast_nonneg _).trans hd
    calc ∑ i : Fin (f.natDegree + 1), (γ - i * natBd p x - i) ≤ ∑ _i : Fin (f.natDegree + 1), γ :=
          Finset.sum_le_sum fun i _ => by
            have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
            have h2 := mul_nonneg h1 (valPos16 (p := p) x).le
            linarith
      _ = (f.natDegree + 1) * γ := by simp
      _ ≤ (γ + 1) * γ := by gcongr
  · obtain ⟨g, hg⟩ := VarPderivCTheory.matrixEqSum_11 fun i : Fin (f.natDegree + 1) => htriAux.natDegreeBound_6 f i
    rw [← VarPderivCTheory.polynomialEqA, hM, hg, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, VarPderivCTheory.conjEqPow, VarPderivCTheory.qEq_3]
    refine Ideal.mul_mem_left _ _ (VarPderivCTheory.powMemIdeal_4 _ _ ?_ Q)
    have hi : ((i : ℕ) : ℝ) ≤ p := Nat.cast_le.2 (Nat.lt_succ_iff.1 i.2 |>.trans hdpImpl.le)
    rw [hdx, ← hx, mul_comm]
    exact mul_le_mul_of_nonneg_left hi (valPos16 x).le
end APF.PPM.WCP
end
end
/- P.M29515 -/
section
noncomputable section
namespace APF.PPM.WCP.FinsuppWt
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
omit [Fintype ι] [DecidableEq ι] in
theorem qMemIdealDep {c : ℝ} (h : 0 ≤ c) (Q : psIdl K dep) : Q ∈ idealDep p c Q := by
  have h0 : D p K (0 : ProjH dep) Q ∈ idealDep p c Q := suppMem3 (by rw [depEqZero3]; exact h) Q
  rwa [depEqOne] at h0
theorem powMemIdealDep (I : ProjH dep) (k : ℕ) (Q : psIdl K dep) : (D p K I ^ k) Q ∈ idealDep p (k * idlEqP p 1 I) Q := by
  induction k with
  | zero => simpa using qMemIdealDep le_rfl Q
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.cast_succ, add_mul, one_mul]
    exact idealDepMem ih I
theorem powMemDep_7 (I : ProjH dep) (k : ℕ) {Q : psIdl K dep} {γ : ℝ} (h : Q ∈ smDep2 p dep K 1 γ) :
    (D p K I ^ k) Q ∈ smDep2 p dep K 1 (γ - k * idlEqP p 1 I) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact depMem10 I ih
section smE
end smE
end APF.PPM.WCP.FinsuppWt
end
end
/- P.M08473 -/
section
noncomputable section
namespace APF.PPM.WCP.FinsuppWt
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep natural37 : ι → ℕ} {K : Type} [Field K]
def mvPId12 (h : ∀ l, natural37 l ≤ dep l) (v : inrE natural37) : inrE dep := ⟨v.1, lt_of_lt_of_le v.2 (h _)⟩
theorem injectiveAux_68 (h : ∀ l, natural37 l ≤ dep l) : Function.Injective (mvPId12 h) :=
  fun _ _ huv => Subtype.ext (congrArg (fun w : inrE dep => w.1) huv)
variable (p) in
def depAux_51 (h : ∀ l, natural37 l ≤ dep l) : ProjH natural37 →+ ProjH dep :=
  up (mvPId12 h) fun v => p ^ (dep v.1.1 - natural37 v.1.1)
theorem injectiveDep_3 (h : ∀ l, natural37 l ≤ dep l) : Function.Injective (depAux_51 p h) :=
  inj8 _ _ (injectiveAux_68 h) fun _ => pow_ne_zero _ (Fact.out : p.Prime).ne_zero
theorem depEq_77 (h : ∀ l, natural37 l ≤ dep l) (a : ProjH natural37) : idlEqP p 1 (depAux_51 p h a) = idlEqP p 1 a := by
  refine finsupp9 (fun v => ?_) a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : (p : ℝ) ^ dep v.1.1 = (p : ℝ) ^ (dep v.1.1 - natural37 v.1.1) * (p : ℝ) ^ natural37 v.1.1 := by
    rw [← pow_add, Nat.sub_add_cancel (h _)]
  simp only [Pi.one_apply, one_mul, natBd, mvPId12, Nat.cast_pow]
  rw [hd]
  field_simp
omit [Fact p.Prime] in
theorem updateLeS [Fintype ι] [DecidableEq ι] (h0 : ∀ l, 1 ≤ dep l) {l : ι} (hl : 2 ≤ dep l) {S : ℕ}
    (hS : ∑ k, (dep k - 1) ≤ S + 1) :
    (∀ k, Function.update dep l (dep l - 1) k ≤ dep k) ∧ (∀ k, 1 ≤ Function.update dep l (dep l - 1) k) ∧
      ∑ k, (Function.update dep l (dep l - 1) k - 1) ≤ S := by
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · by_cases hk : k = l
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]
  · by_cases hk : k = l
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]; exact h0 k
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hS ⊢
    rw [Function.update_self,
      Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
    omega
theorem add135 {S : Type} [CommRing S] (i : ι → ℕ) (x y : Pt p ι S) :
    Pt.valBd3 i (x + y) = Pt.valBd3 i x + Pt.valBd3 i y := by
  funext l
  exact iterate_map_add (WittVector.frobenius (p := p) (R := S)) (i l) (x l) (y l)
variable {h : ∀ l, natural37 l ≤ dep l} {φ : psIdl K natural37 →ₐ[K] psIdl K dep}
theorem aevalEq_11 (hφ : ∀ v, φ (X v) = X (mvPId12 h v) ^ p ^ (dep v.1.1 - natural37 v.1.1))
    {S : Type} [CommRing S] [Algebra K S] [CharP S p] (z : Pt p ι S) (Q : psIdl K natural37) :
    ev K dep z (φ Q) = ev K natural37 (Pt.valBd3 (fun l => dep l - natural37 l) z) Q := by
  have : (ev K dep z).comp φ = ev K natural37 (Pt.valBd3 (fun l => dep l - natural37 l) z) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, hφ, map_pow, depEqCoeff, depEqCoeff, Pt.valBd3, WittVector.iterate_frobenius_coeff]
    rfl
  exact DFunLike.congr_fun this Q
theorem depEq_71 (R : psIdl K dep) :
    ev K dep (Pt.map (C : psIdl K dep →+* psIdl (psIdl K dep) dep) (aevalId p dep K)) R = C R := by
  have := sfE (IsScalarTower.toAlgHom K (psIdl K dep) (psIdl (psIdl K dep) dep)) (aevalId p dep K) R
  rw [depEqQ] at this
  exact this.symm
theorem depEqMonom_2 [CharP K p] (hφ : ∀ v, φ (X v) = X (mvPId12 h v) ^ p ^ (dep v.1.1 - natural37 v.1.1)) (Q : psIdl K natural37)
    {s : Finset (ProjH natural37)} (hs : (isRelBind p natural37 K Q).support ⊆ s) :
    isRelBind p dep K (φ Q) = ∑ I ∈ s, monomial (depAux_51 p h I) (φ (D p K I Q)) := by
  rw [isRelBind, aevalEq_11 hφ, add135, eval10 _ _ Q hs]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hm : ev K natural37 (Pt.valBd3 (fun l => dep l - natural37 l) (aevalId p dep (psIdl K dep))) (monomial I 1) =
      monomial (depAux_51 p h I) 1 := by
    refine monomial6 (fun v => ?_) I
    rw [depEqCoeff, Pt.valBd3, WittVector.iterate_frobenius_coeff, ← aevalIdEqZero (p := p) (mvPId12 h v)]
    rfl
  rw [hm, ← aevalEq_11 hφ, depEq_71, C_mul_monomial, mul_one]
theorem algebraMapEq_80 [CharP K p] (hφ : ∀ v, φ (X v) = X (mvPId12 h v) ^ p ^ (dep v.1.1 - natural37 v.1.1)) (I : ProjH natural37)
    (Q : psIdl K natural37) : φ (D p K I Q) = D p K (depAux_51 p h I) (φ Q) := by
  classical
  rw [pderiv2 (depAux_51 p h I), depEqMonom_2 hφ Q (Finset.subset_insert I _), coeff_sum,
    Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _), coeff_monomial, ite_eq_left rfl]
  intro J _ hJA
  rw [coeff_monomial, ite_eq_right ((injectiveDep_3 h).ne hJA)]
theorem comapIdealMem [CharP K p] (hφ : ∀ v, φ (X v) = X (mvPId12 h v) ^ p ^ (dep v.1.1 - natural37 v.1.1)) {c : ℝ}
    {Q R : psIdl K natural37} (hR : R ∈ idealDep p c Q) : φ R ∈ idealDep p c (φ Q) := by
  have hle : idealDep p c Q ≤ (idealDep p c (φ Q)).comap φ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, algebraMapEq_80 hφ]
    exact suppMem3 (by rwa [depEq_77]) _
  exact hle hR
theorem existsBaseChangeToAffine [Finite ι] (hφ : ∀ v, φ (X v) = X (mvPId12 h v) ^ p ^ (dep v.1.1 - natural37 v.1.1))
    {R : psIdl K dep} {γ : ℝ} (hγ : R ∈ smDep2 p dep K 1 γ)
    (h0 : ∀ b ∈ R.support, ∀ w : inrE dep, natural37 w.1.1 ≤ w.1.2 → b w = 0)
    (hd : ∀ b ∈ R.support, ∀ w : inrE dep, p ^ (dep w.1.1 - natural37 w.1.1) ∣ b w) :
    ∃ Q ∈ smDep2 p natural37 K 1 γ, φ Q = R := by
  obtain ⟨Q, hQ, hs⟩ := supp3 hφ (R := R) fun b hb =>
    neZeroLeLog (injectiveAux_68 h)
      (fun w hw => h0 b hb w (not_lt.1 fun hlt => hw ⟨⟨w.1, hlt⟩, rfl⟩)) fun v => hd b hb (mvPId12 h v)
  refine ⟨Q, depIffSupp2.2 fun a ha => ?_, hQ⟩
  rw [← depEq_77 h]
  exact depIffSupp2.1 hγ _ (hs a ha)
end APF.PPM.WCP.FinsuppWt
end
end
/- P.M82888 -/
section
noncomputable section
namespace APF.PPM.WCP.FinsuppWt
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
section supported
variable {σ : Type} {y : σ} {Q : MvPolynomial σ K}
theorem supportedIffSupport : Q ∈ supported K {u | u ≠ y} ↔ ∀ a ∈ Q.support, a y = 0 := by
  rw [mem_supported]
  constructor
  · intro h a ha
    by_contra h0
    exact h (Finset.mem_coe.2 ((mem_vars_iff_mem_support y).2 ⟨a, ha, Finsupp.mem_support_iff.2 h0⟩)) rfl
  · intro h u hu
    obtain ⟨a, ha, hu⟩ := (mem_vars_iff_mem_support u).1 (Finset.mem_coe.1 hu)
    rintro rfl
    exact Finsupp.mem_support_iff.1 hu (h a ha)
theorem pderivMemSupported_2 (h : Q ∈ supported K {u | u ≠ y}) (u : σ) :
    pderiv u Q ∈ supported K {u | u ≠ y} := by
  rw [supportedIffSupport] at h ⊢
  intro a ha
  rw [mem_support_iff, coeff_pderiv] at ha
  have := h _ (mem_support_iff.2 (left_ne_zero_of_mul ha))
  rw [Finsupp.add_apply] at this
  omega
theorem pderivEqZero_12 (h : Q ∈ supported K {u | u ≠ y}) : pderiv y Q = 0 :=
  pderiv_eq_zero_of_notMem_vars fun hy => mem_supported.1 h (Finset.mem_coe.2 hy) rfl
end supported
variable {y : inrE dep} {Q : psIdl K dep}
theorem finsuppMemSupported (hy : y.1.2 + 1 = dep y.1.1) (v : inrE dep) (h : Q ∈ supported K {u | u ≠ y}) :
    D p K (Finsupp.single v 1) Q ∈ supported K {u | u ≠ y} := by
  rw [finsuppEqInr]
  refine Subalgebra.sum_mem _ fun u _ => Subalgebra.mul_mem _ ?_ (pderivMemSupported_2 h u)
  refine supported_mono ?_ (finsupp18 v u).2.2
  rintro t ⟨ht, ht'⟩ rfl
  have := u.2
  rw [← ht] at this
  omega
theorem finsuppEqZero_7 (hy : y.1.2 + 1 = dep y.1.1) (h : Q ∈ supported K {u | u ≠ y}) :
    D p K (Finsupp.single y 1) Q = 0 := by
  rw [finsuppEqInr]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : u = y
  · rw [hu, pderivEqZero_12 h, mul_zero]
  · rw [(finsupp18 y u).2.1, zero_mul]
    by_contra hc
    rw [not_or, not_not, not_lt] at hc
    have := u.2
    rw [hc.1] at this
    exact hu (Subtype.ext (Prod.ext hc.1 (by omega)))
theorem powDistinct_7 {V : Type} [AddCommGroup V] [Module K V] {T : Module.End K V} {x : V} (hx : x ≠ 0) {n : ℕ}
    (hn : (T ^ n) x = 0) : ∃ i < n, (T ^ i) x ≠ 0 ∧ T ((T ^ i) x) = 0 := by
  induction n with
  | zero => exact absurd hn hx
  | succ n ih =>
    by_cases h : (T ^ n) x = 0
    · obtain ⟨i, hi, h'⟩ := ih h
      exact ⟨i, by omega, h'⟩
    · exact ⟨n, by omega, h, by rwa [pow_succ', mul_apply_eq_comp] at hn⟩
theorem pderivEqZero_8 [CharP K p] [Infinite K] (hy : y.1.2 + 1 = dep y.1.1) {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ smDep2 p dep K 1 γ) (hs : Q ∈ supported K {u | u ≠ y}) :
    ∃ (R : psIdl K dep) (γ' : ℝ), R ≠ 0 ∧ R ∈ smDep2 p dep K 1 γ' ∧ γ' ≤ γ ∧ R ∈ idealDep p 1 Q ∧
      R ∈ supported K {u | u ≠ y} ∧ ∀ v : inrE dep, v.1.1 = y.1.1 → pderiv v R = 0 := by
  have h0 : 0 < dep y.1.1 := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set I : ProjH dep := Finsupp.single (⟨(y.1.1, 0), h0⟩ : inrE dep) 1 with hI
  have htop : (D p K I ^ p ^ y.1.2) Q = 0 := by
    rw [hI, finsupp34 y.1.1 h0 y.1.2 y.2]
    exact finsuppEqZero_7 hy hs
  obtain ⟨i, hi, hNeA, hz⟩ := powDistinct_7 hQ htop
  have hdegAux : idlEqP p 1 I = 1 / (p : ℝ) ^ y.1.2 := by
    refine (finsuppEqMul _ 1).trans ?_
    change ((1 : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep y.1.1) = _
    rw [← hy, zero_add, pow_one, pow_succ, Nat.cast_one]
    field_simp
  have hi1 : i * idlEqP p 1 I ≤ 1 := by
    rw [hdegAux, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast hi.le
  refine ⟨(D p K I ^ i) Q, γ - i * idlEqP p 1 I, hNeA, powMemDep_7 I i hγ, ?_, idealBd hi1 Q (powMemIdealDep I i Q), ?_, ?_⟩
  · exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg i) (valNonneg32 I))
  · clear hi hNeA hz hi1
    induction i with
    | zero => exact hs
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact finsuppMemSupported hy _ ih
  · refine pderivEqZero5 (p := p) fun v hvAux => ?_
    obtain ⟨⟨l, j⟩, hj⟩ := v
    obtain rfl : l = y.1.1 := hvAux
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    rw [← finsupp34 y.1.1 h0 j hj, ← hI, hk, pow_succ, mul_apply_eq_comp, hz, map_zero]
end APF.PPM.WCP.FinsuppWt
end
end
/- P.M58801 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep natural37 : ι → ℕ} {K : Type} [Field K]
variable (p K dep natural37) in
def depAux_49 : psIdl K natural37 →ₐ[K] psIdl K dep := ev K natural37 (Pt.valBd3 (fun l => dep l - natural37 l) (aevalId p dep K))
theorem idealDepBound_2 {c c' : ℝ} {Q R : psIdl K dep} (h : R ∈ idealDep p c Q) : idealDep p c' R ≤ idealDep p (c + c') Q := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨I, hI, rfl⟩
  exact FinsuppWt.idealBd (by linarith) Q (idealDepMem2 h I)
omit [Fintype ι] [DecidableEq ι] in
private theorem depEq_82 [CharP K p] (h : ∀ l, natural37 l ≤ dep l) (v : inrE natural37) :
    depAux_49 p dep natural37 K (X v) = X (FinsuppWt.mvPId12 h v) ^ p ^ (dep v.1.1 - natural37 v.1.1) := by
  rw [depAux_49, depEqCoeff, Pt.valBd3, WittVector.iterate_frobenius_coeff, ← FinsuppWt.aevalIdEqZero (p := p) (FinsuppWt.mvPId12 h v)]
  rfl
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem grpEqDep (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    grpOver p dep K (X l) = X (FinsuppWt.numEqOne h0 l) ^ p ^ (dep l - 1) := by
  rw [grpOver, aeval_X, ← FinsuppWt.aevalIdEqZero (p := p) (FinsuppWt.numEqOne h0 l)]
  rfl
theorem depLiftMem [CharP K p] (h : ∀ l, natural37 l ≤ dep l) {c : ℝ} {Q R : psIdl K natural37} (hR : R ∈ idealDep p c Q) :
    depAux_49 p dep natural37 K R ∈ idealDep p c (depAux_49 p dep natural37 K Q) :=
  FinsuppWt.comapIdealMem (depEq_82 h) hR
theorem depEqGrpOver [CharP K p] (h : ∀ l, natural37 l ≤ dep l) (h0 : ∀ l, 1 ≤ natural37 l) (f : MvPolynomial ι K) :
    depAux_49 p dep natural37 K (grpOver p natural37 K f) = grpOver p dep K f := by
  have : (depAux_49 p dep natural37 K).comp (grpOver p natural37 K) = grpOver p dep K := by
    refine algHom_ext fun l => ?_
    have he : dep l - natural37 l + (natural37 l - 1) = dep l - 1 := by
      have := h l
      have := h0 l
      omega
    rw [AlgHom.comp_apply, grpEqDep h0, map_pow, depEq_82 h, grpEqDep fun l => (h0 l).trans (h l), ← pow_mul, ← pow_add]
    exact congrArg (fun k => X _ ^ p ^ k) he
  exact DFunLike.congr_fun this f
theorem submodDepDistinct [CharP K p] [Infinite K] {y : inrE dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : psIdl K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ smDep2 p dep K 1 γ) (hs : Q ∈ supported K {u : inrE dep | u ≠ y}) :
    ∃ (Q' : psIdl K (Function.update dep y.1.1 y.1.2)) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ smDep2 p _ K 1 γ' ∧ γ' ≤ γ ∧
      depAux_49 p dep _ K Q' ∈ idealDep p 1 Q := by
  obtain ⟨R, γ', hR, hSpanGtCone, hγ', ext16, hRs, hR0Aux⟩ := FinsuppWt.pderivEqZero_8 hy hQ hγ hs
  have hle : ∀ l, Function.update dep y.1.1 y.1.2 l ≤ dep l := fun l => by
    by_cases hl : l = y.1.1
    · rw [hl, Function.update_self]; omega
    · rw [Function.update_of_ne hl]
  obtain ⟨Q', hQ', hQR⟩ := FinsuppWt.existsBaseChangeToAffine (depEq_82 hle) hSpanGtCone
    (fun b hb w hw => by
      have hw2Aux := w.2
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self] at hw
        rw [hl] at hw2Aux
        obtain rfl : w = y := Subtype.ext (Prod.ext hl (by omega))
        exact FinsuppWt.supportedIffSupport.1 hRs b hb
      · rw [Function.update_of_ne hl] at hw
        omega)
    (fun b hb w => by
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self, ← hy, Nat.add_sub_cancel_left, pow_one]
        exact FinsuppWt.pDvd (hR0Aux w hl) hb
      · rw [Function.update_of_ne hl, Nat.sub_self, pow_zero]
        exact one_dvd _)
  refine ⟨Q', γ', ?_, hQ', hγ', hQR ▸ ext16⟩
  rintro rfl
  exact hR (by rw [← hQR, map_zero])
omit [DecidableEq ι] in
private theorem hNeIsHomog_2 (h1 : ∀ l, dep l = 1) {Q : psIdl K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ smDep2 p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ grpOver p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := FinsuppWt.supp3 (grpEqDep (p := p) h0) (R := Q) fun b _ =>
    FinsuppWt.neZeroLeLog (fun l l' hl => congrArg (fun w : inrE dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have hNeA : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have hdegAux : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← FinsuppWt.depFinsupp (p := p) h0]
    exact depIffSupp2.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 hNeA
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, hNeA, fun b hb => ?_, hdegAux a ha, hh⟩
  exact_mod_cast (hdegAux b (mem_support_iff.2 hb)).trans (hdegAux a ha).symm
private theorem elimEq_18 [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : psIdl K dep} {γ : ℝ} {N₁ : ℕ}
    (hQ : Q ≠ 0) (hγ : Q ∈ smDep2 p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : psIdl K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ smDep2 p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ depAux_49 p dep _ K Q' ∈ idealDep p 2 Q := by
  let y : inrE dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, hSymplecticGroupMembership, hle₁, hPowBd73, hs₁⟩ := depDistinct hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := submodDepDistinct hy hy0 hQ₁ hSymplecticGroupMembership hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := FinsuppWt.valNonneg67 hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact idealDepBound_2 hPowBd73 hD'
theorem mvPolyNeIsHomog_2 (S N₁ : ℕ) : ∃ κ : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : psIdl K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ smDep2 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ grpOver p dep K h ∈ idealDep p (2 * S) Q := by
  induction S generalizing N₁ with
  | zero =>
    refine ⟨N₁, fun p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := hNeIsHomog_2 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (hLe_74.trans_le hN), FinsuppWt.qMemIdealDep (by positivity) _⟩
  | succ S ih =>
    obtain ⟨κ, hκ⟩ := ih ((N₁ + 1) * N₁)
    refine ⟨max N₁ κ, fun p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := hNeIsHomog_2 h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (hLe_74.trans_le hN)), FinsuppWt.qMemIdealDep (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have hl2Aux : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := elimEq_18 hl2Aux hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, h0Aux, hS'⟩ := FinsuppWt.updateLeS h0 hl2Aux hS
    obtain ⟨h, δ, hh, hδ, hMulBound_30, hb⟩ := hκ p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' h0Aux hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right hMulBound_30, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← depEqGrpOver hle h0Aux h, h2]
    exact idealDepBound_2 hD (depLiftMem hle hb)
end APF.PPM.WCP
end
end
/- P.M19582 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
section count
variable {σ : Type} [Fintype σ] {w : σ → ℝ}
theorem finsuppLeCard (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 ≤ T) :
    ({a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.ncard : ℝ) ≤
      (T + ∑ v, w v) ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) := by
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := BinDeg3.weightedPointsUpperBound hw Finset.univ T hT
  rw [BinDeg3.ptsEqFinsupp, Finset.card_univ] at h
  rwa [le_div_iff₀' (by positivity)]
end count
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
omit [Fintype ι] [DecidableEq ι] in
private theorem depE72 (ω ω' : ι → ℝ) (P : ℝ → ℝ → Prop) :
    {a : ProjH dep | P (idlEqP p ω a) (idlEqP p ω' a)}.ncard = {a : ProjH dep | P (finsuppWt p ω a) (finsuppWt p ω' a)}.ncard := by
  have hinv : ∀ a : ProjH dep, (a.mapDomain evalEqZero8).mapDomain evalEqZero8 = a := fun a => by
    rw [← Finsupp.mapDomain_comp, show (evalEqZero8 ∘ evalEqZero8 : inrE dep → inrE dep) = id from funext vE10, Finsupp.mapDomain_id]
  refine Set.ncard_congr (fun a _ => a.mapDomain evalEqZero8) (fun a ha => ?_) (fun a b _ _ h => ?_) fun b hb => ?_
  · simpa only [Set.mem_ofPred_eq, mapDom2] using ha
  · rw [← hinv a, h, hinv]
  · refine ⟨b.mapDomain evalEqZero8, ?_, hinv b⟩
    simpa only [Set.mem_ofPred_eq, ← mapDom2, hinv] using hb
private theorem rkEqNcard2 {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)
private theorem finsuppUnion {σ : Type} (s t : Set (σ →₀ ℕ)) :
    restrictSupport K s ⊓ restrictSupport K t = restrictSupport K (s ∩ t) :=
  Submodule.ext fun _ => Set.subset_inter_iff.symm
omit [DecidableEq ι] in
private theorem depStrictBd (N : ℝ) : {a : ProjH dep | idlEqP p 1 a < N}.Finite :=
  (depBd4 (p := p) N).subset fun a (ha : idlEqP p 1 a < N) => ha.le
omit [DecidableEq ι] in
private theorem finrankEq_43 (N : ℝ) (M : Submodule K (psIdl K dep)) :
    Module.finrank K ↥(smDep5 p dep K N ⊓ M) + Module.finrank K (natEqPoly p dep K N M) = Module.finrank K (smDep5 p dep K N) := by
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _
omit [DecidableEq ι] in
private theorem finrankEqDep_5 {N : ℝ} {M : Submodule K (psIdl K dep)} {s : Set (ProjH dep)}
    (h : Module.finrank K ↥(smDep5 p dep K N ⊓ M) = Module.finrank K ↥(smDep5 p dep K N ⊓ restrictSupport K s)) :
    Module.finrank K (natEqPoly p dep K N M) = ({a : ProjH dep | idlEqP p 1 a < N} \ s).ncard := by
  have h₁ := finrankEq_43 (p := p) N M
  have h₂ := Set.ncard_inter_add_ncard_sdiff_eq_ncard _ s (depStrictBd (p := p) (dep := dep) N)
  have h₃ : smDep5 p dep K N ⊓ restrictSupport K s = restrictSupport K ({a : ProjH dep | idlEqP p 1 a < N} ∩ s) :=
    finsuppUnion _ _
  have h₄ : Module.finrank K (smDep5 p dep K N) = {a : ProjH dep | idlEqP p 1 a < N}.ncard := rkEqNcard2 _
  rw [h, h₃, h₄, rkEqNcard2] at h₁
  omega
private theorem finrankEq_50 {V : Type} [AddCommGroup V] [Module K V] {f g : V →ₗ[K] V}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) {U : Submodule K V} (hf : ∀ x ∈ U, f x ∈ U)
    (hg : ∀ x ∈ U, g x ∈ U) (M : Submodule K V) :
    Module.finrank K ↥(U ⊓ M.comap f) = Module.finrank K ↥(U ⊓ M) := by
  have h : (U ⊓ M.comap f).map f = U ⊓ M := by
    apply le_antisymm
    · rintro _ ⟨x, ⟨h₁, h₂⟩, rfl⟩
      exact ⟨hf x h₁, h₂⟩
    · rintro x ⟨h₁, h₂⟩
      exact ⟨g x, ⟨hg x h₁, show f (g x) ∈ M from (hfg x).symm ▸ h₂⟩, hfg x⟩
  rw [← h]
  exact (Submodule.equivMapOfInjective f (Function.LeftInverse.injective hgf) _).finrank_eq
private theorem finrankEq_35 (N : ℝ) (y : Pt p ι K) (M : Submodule K (psIdl K dep)) :
    Module.finrank K ↥(smDep5 p dep K N ⊓ M.comap (algIndepEqZero dep K y).toLinearMap) = Module.finrank K ↥(smDep5 p dep K N ⊓ M) := by
  have hinv : ∀ (z z' : Pt p ι K), z + z' = 0 → ∀ Q, algIndepEqZero dep K z (algIndepEqZero dep K z' Q) = Q := fun z z' h Q => by
    rw [← trdeg2, h, depEqHom, AlgHom.id_apply]
  exact finrankEq_50 (f := (algIndepEqZero dep K y).toLinearMap)
    (U := smDep5 p dep K N) (g := (algIndepEqZero dep K (-y)).toLinearMap) (hinv _ _ (add_neg_cancel y))
    (hinv _ _ (neg_add_cancel y)) (fun _ => depMem16 (ω := 1) (γ := N) (fun _ => zero_le_one) y)
    (fun _ => depMem16 (ω := 1) (γ := N) (fun _ => zero_le_one) (-y)) M
theorem finrankEqDep (N : ℝ) (y : Pt p ι K) {ω : ι → ℝ} (θ : ℝ) :
    Module.finrank K (natEqPoly p dep K N (smDep4 dep K y ω θ)) =
      {a : ProjH dep | finsuppWt p 1 a < N ∧ finsuppWt p ω a ≤ θ}.ncard := by
  refine (finrankEqDep_5 (s := {a | θ < idlEqP p ω a}) (finrankEq_35 N y _)).trans ?_
  rw [← depE72 1 ω fun x x' => x < N ∧ x' ≤ θ]
  congr 1
  ext a
  simp
theorem finrankEqDep_3 (N : ℝ) (τ : ι → ℝ) (γ : ℝ) :
    Module.finrank K (natEqPoly p dep K N (smDep6 p dep K τ γ)) =
      {a : ProjH dep | finsuppWt p 1 a < N ∧ γ ≤ finsuppWt p τ a}.ncard := by
  refine (finrankEqDep_5 (s := {a | idlEqP p τ a < γ}) rfl).trans ?_
  rw [← depE72 1 τ fun x x' => x < N ∧ γ ≤ x']
  congr 1
  ext a
  simp
theorem cardLeFinrank_2 {θ N : ℝ} (hθ : 0 < θ) (hN : 0 < N) (hb : (Fintype.card (inrE dep) : ℝ) ≤ N) :
    (θ / 2) ^ Fintype.card (inrE dep) * Module.finrank K (DualCarrier p dep K N) ≤
      Module.finrank K (smDep6 p dep K 1 (θ * N)) := by
  let w : inrE dep → ℝ := fun v => (1 : ι → ℝ) v.1.1 * natBd p v
  have hw : ∀ v, 0 < w v := fun v => mul_pos one_pos (valPos16 v)
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have hS : ∑ v, w v ≤ N := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_) (by simpa using hb)
    exact (one_mul _).trans_le (natBd_le_one v)
  have hS0 : 0 ≤ ∑ v, w v := Finset.sum_nonneg fun v _ => (hw v).le
  have up : ({a : ProjH dep | idlEqP p 1 a < N}.ncard : ℝ) ≤
      (2 * N) ^ Fintype.card (inrE dep) / ((Fintype.card (inrE dep)).factorial * ∏ v, w v) := by
    have h₁ : {a : ProjH dep | idlEqP p 1 a < N}.ncard ≤ {a : ProjH dep | Finsupp.weight w a ≤ N}.ncard :=
      Set.ncard_le_ncard (fun a (ha : idlEqP p 1 a < N) => ha.le) (finsuppBd2 hw N)
    refine (Nat.cast_le.mpr h₁).trans ((finsuppLeCard hw hN.le).trans ?_)
    gcongr
    linarith
  rw [Subspace.dual_finrank_eq, rkEqDep4, rkEqDep4]
  refine le_trans ?_ (cardLeFinsupp hw (mul_pos hθ hN))
  refine (mul_le_mul_of_nonneg_left up (by positivity)).trans_eq ?_
  rw [← mul_div_assoc, ← mul_pow]
  congr 2
  ring
end APF.PPM.WCP
end
end
/- P.M81211 -/
section
noncomputable section
namespace APF.PPM.WCP.SigDep
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {natural37 : κ → ℕ} {K : Type} [CommRing K]
variable {φ : κ → ι} (h : ∀ k, natural37 k = dep (φ k))
variable {ω : ι → ℝ} {γ γ' : ℝ} {Q : psIdl K dep}
theorem qMemSubmodDep_10 {v : inrE dep} {k : ℕ} (hQ : X v ^ k * Q ∈ smDep6 p dep K ω γ) :
    Q ∈ smDep6 p dep K ω (γ - k * (ω v.1.1 * natBd p v)) := by
  refine depIffSupp4.2 fun a ha => ?_
  have hm : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 ha
  have := depIffSupp4.1 hQ _ hm
  rw [mLeAdd, finsuppEqMul] at this
  linarith
variable [DecidableEq ι] {n : ℕ} {T : Finset ι}
theorem monotoneDep_2 (y : Pt p ι K) : Monotone (dep10 dep K n T y).F :=
  fun _ _ hx _ hQ => WVD.monotoneMvP (R := K) (fun v : inrE dep => -(dep3 p n T v : ℤ)) hx hQ
theorem algebraMapMemDep_2 (y : Pt p ι K) (c : K) : algebraMap K (psIdl K dep) c ∈ (dep10 dep K n T y).F 0 := by
  show algIndepEqZero dep K y (algebraMap K (psIdl K dep) c) ∈ (WVD.mvP14 K fun v : inrE dep => -(dep3 p n T v : ℤ)).F 0
  rw [AlgHom.commutes]
  exact WVD.mvPMem _ c
theorem depDep7 (hn : ∀ l, dep l ≤ n) {y : Pt p ι K} {s : ℕ} (hQ : Q ∈ (dep10 dep K n T y).F (-s)) :
    algIndepEqZero dep K y Q ∈ smDep3 p dep K (valLtOne2 T) (s * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine depIffSupp3.2 fun a ha => ?_
  have h1 : s ≤ Finsupp.weight (dep3 p n T) a := WVD.mvPolyIff_3.1 hQ a ha
  have h2 : (s : ℝ) ≤ (Finsupp.weight (dep3 p n T) a : ℕ) := by exact_mod_cast h1
  rw [div_le_iff₀ (by positivity), ← finsuppEqPow hn]
  gcongr
variable [Fintype ι] [Fintype κ] [DecidableEq κ] {m : ℕ}
omit [Fintype ι] in
theorem depMemSubmodDep_5 (hn : ∀ l, dep l ≤ m + 1) {y : Pt p ι K} {η : Pt p κ (psIdl K dep)}
    (hη : ∀ l, WVD.AnalyticAtH (dep10 dep K (m + 1) T y) (-1) m (η l)) (I : ProjH fun _ : κ => m + 1) :
    algIndepEqZero dep K y (ev K _ η (monomial I 1)) ∈ smDep3 p dep K (valLtOne2 T) (idlEqP p 1 I) := by
  classical
  rw [sum14]
  refine depDep7 hn (depMem7 _ (monotoneDep_2 y) (algebraMapMemDep_2 y) (g := fun _ => -1)
    (fun l j hj => hη l j (Nat.lt_succ_iff.1 hj)) fun a ha => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp
end APF.PPM.WCP.SigDep
end
end
/- P.M19792 -/
section
noncomputable section
namespace APF.PPM.WCP.ArFm
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {d n : ℕ}
variable {K : Type} [Field K]
theorem normLePow (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : psIdl K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ smDep p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ smDep4 _ K (wittVec2 p K ω) 1 θ) → Q = 0 := by
  obtain ⟨D, hD⟩ := WVD.constantCoeffEqZero_3 (n * d) M
  refine ⟨D, fun p _ hAdjoinMembership K _ _ _ N θ Q hθ hN hQ hω => ?_⟩
  by_contra hAevalGtElim
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have hNsImpl : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, hAevalEqAlgebraMap_4, hPeriodicEq_2⟩ := hD (WVD.dep37 (p := p) (n := d) (k := K)) (rename polyMvP3 Q) _ _
    (fun h => hAevalGtElim (rename_injective polyMvP3 injInr3 (by simpa using h))) (renameMemSupp Q) (renameA hQ)
    (Nat.succ_pos _) hNsImpl
  obtain ⟨H₀, rfl, hdegAux⟩ := WVD.LeNeZeroRenameEq.renameEqDeg hAdjoinMembership hAevalEqAlgebraMap_4
  refine hH ?_
  rw [gEqZero3 hAdjoinMembership hdegAux fun ω h => ?_, map_zero]
  have h2 := hPeriodicEq_2 (WVD.trans (wittVec2 p K ω)) (WVD.suppToSubr _) (WVD.shiftGt4 _) (by
    rw [rename4]
    exact rename2 hθ (hω ω h))
  rw [WVD.constCoeff3, WVD.ev, aeval_rename] at h2
  simpa [Function.comp_def, wittVecE8, aeval_eq_eval] using h2
end APF.PPM.WCP.ArFm
end
end
/- P.M27881 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
class MetricCone (X : Type*) extends MetricSpace X, Zero X, MulAction ℝ≥0 X where
  box : X → X → X
  matA : X → X → ℝ
  matE : ∀ x y, matA x y = matA y x
  distEqSm : ∀ x y, dist x y ^ 2 = matA x x + matA y y - 2 * matA x y
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  mat9 : ∀ (t : ℝ≥0) x y, matA (t • x) y = t * matA x y
  hMatrixBound_8 : ∀ z x y, matA z x + matA z y ≤ matA z (box x y)
  boxMidEqL : ∀ x y, box x y = box y x
  boxEqTop : ∀ x, box x 0 = x
  boxE : ∀ (t : ℝ≥0) x y, t • box x y = box (t • x) (t • y)
  addEqOneSmulGe : ∀ (s t : ℝ≥0) (x : X), box (s • x) (t • x) = (s + t) • x
  hMatrixEq : ∀ x y, matA (box x y) (box x y) = matA x x + matA y y + 2 * matA x y
  hDistBound_8 : ∀ x y y', dist (box x y) (box x y') ≤ dist y y'
export MetricCone (matA)
noncomputable abbrev idealEqLog {X : Type*} [MetricCone X] (x : X) : ℝ := dist x 0
section PtsBijOnCond
variable {Y : Type*} [MetricSpace Y] [RMA Y] [CAT0 Y]
theorem matrixEq_484 (x y : Y) : RMA.cPair x y = RMA.cPair y x := RMA.matE x y
theorem distEqMatrix (x y : Y) : dist x y ^ 2 = RMA.cPair x x + RMA.cPair y y - 2 * RMA.cPair x y := by
  rw [RMA.matEqPow, RMA.matEqPow, RMA.intIoi]
theorem matrixEq_543 (t : ℝ≥0) (x y : Y) : RMA.cPair (t • x) y = t * RMA.cPair x y := RMA.mat4 t x y
theorem boxEq_11 (x y : Y) : RMA.box x y = RMA.box y x := RMA.boxMidEqL x y
theorem boxEqX (x : Y) : RMA.box x 0 = x := RMA.boxEqTop x
theorem boxEq_7 (t : ℝ≥0) (x y : Y) : t • RMA.box x y = RMA.box (t • x) (t • y) :=
  RMA.boxE t x y
theorem boxEqAdd (s t : ℝ≥0) (x : Y) : RMA.box (s • x) (t • x) = (s + t) • x :=
  RMA.add5 s t x
theorem matrixEq_774 (x y : Y) : RMA.cPair (RMA.box x y) (RMA.box x y) =
    RMA.cPair x x + RMA.cPair y y + 2 * RMA.cPair x y := by
  rw [RMA.matEqPow, RMA.matEqPow, RMA.matEqPow, RMA.powEqMat]
theorem distBound_182 (x y y' : Y) : dist (RMA.box x y) (RMA.box x y') ≤ dist y y' := by
  simpa only [dist_self, zero_add] using RMA.distBd x y x y'
end PtsBijOnCond
noncomputable abbrev MetricCone.toMetricSpaceSubtype {Y : Type*} [MetricSpace Y] [RMA Y] [CAT0 Y] (S : Set Y)
    (h0 : (0 : Y) ∈ S) (hs : ∀ (t : ℝ≥0), ∀ x ∈ S, t • x ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, RMA.box x y ∈ S) :
    MetricCone S where
  toMetricSpace := Subtype.metricSpace
  zero := ⟨0, h0⟩
  smul t x := ⟨t • x.1, hs t x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul ℝ≥0 x.1)
  mul_smul s t x := Subtype.ext (mul_smul s t x.1)
  box x y := ⟨RMA.box x.1 y.1, hb _ x.2 _ y.2⟩
  matA x y := RMA.cPair x.1 y.1
  matE x y := matrixEq_484 x.1 y.1
  distEqSm x y := distEqMatrix x.1 y.1
  zero_smul' x := Subtype.ext (RMA.zero_smul' x.1)
  mat9 t x y := matrixEq_543 t x.1 y.1
  hMatrixBound_8 z x y := RMA.matBd z.1 x.1 y.1
  boxMidEqL x y := Subtype.ext (boxEq_11 x.1 y.1)
  boxEqTop x := Subtype.ext (boxEqX x.1)
  boxE t x y := Subtype.ext (boxEq_7 t x.1 y.1)
  addEqOneSmulGe s t x := Subtype.ext (boxEqAdd s t x.1)
  hMatrixEq x y := matrixEq_774 x.1 y.1
  hDistBound_8 x y y' := distBound_182 x.1 y.1 y'.1
namespace MetricCone
variable {X : Type*} [MetricCone X]
@[simp] theorem matrixEqZero_100 (x : X) : matA 0 x = 0 := by
  rw [← zero_smul' x, mat9, NNReal.coe_zero, zero_mul]
@[simp] theorem matrixEqZero_37 (x : X) : matA x 0 = 0 := by rw [matE, matrixEqZero_100]
theorem powEqRk (x : X) : idealEqLog x ^ 2 = matA x x := by
  rw [distEqSm, matrixEqZero_37, matrixEqZero_37, mul_zero, add_zero, sub_zero]
@[simp] theorem valueEqZero_655 (t : ℝ≥0) : t • (0 : X) = 0 := by
  rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]
theorem matrixEq_90 (t : ℝ≥0) (x y : X) : matA x (t • y) = t * matA x y := by rw [matE, mat9, matE]
theorem lowE (x y : X) : matA x y = (idealEqLog x ^ 2 + idealEqLog y ^ 2 - dist x y ^ 2) / 2 := by
  rw [powEqRk, powEqRk, distEqSm]
  ring
theorem matLeMul (x y : X) : |matA x y| ≤ idealEqLog x * idealEqLog y := by
  have h₁ : dist x y ≤ idealEqLog x + idealEqLog y := dist_triangle_right x y 0
  have h₂ : |idealEqLog x - idealEqLog y| ≤ dist x y := abs_dist_sub_le x y 0
  have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₄
  rw [lowE, abs_le]
  constructor <;> linarith
theorem distE (t : ℝ≥0) (x y : X) : dist (t • x) (t • y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, distEqSm, distEqSm]
  simp only [mat9, matrixEq_90]
  ring
theorem val3 (t : ℝ≥0) (x : X) : idealEqLog (t • x) = t * idealEqLog x := by
  rw [idealEqLog, idealEqLog, ← distE, valueEqZero_655]
theorem distEq_41 (s t : ℝ≥0) (x : X) : dist (s • x) (t • x) = |(s : ℝ) - t| * idealEqLog x := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs, distEqSm, powEqRk]
  simp only [mat9, matrixEq_90]
  ring
theorem matrixLeDist_5 (x y y' : X) : matA x y - matA x y' ≤ idealEqLog x * dist y y' := by
  have signE : ∀ t : ℝ≥0, t * (2 * (matA x y - matA x y' - idealEqLog x * dist y y')) ≤
      matA y y + 2 * idealEqLog y * dist y y' + dist y y' ^ 2 := fun t => by
    have h₁ := pow_le_pow_left₀ dist_nonneg (dist_triangle (t • x) y y') 2
    have h₂ : dist (t • x) y ≤ t * idealEqLog x + idealEqLog y := val3 t x ▸ dist_triangle_right (t • x) y 0
    have h₃ := mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := y) (y := y'))
    have h₄ : 0 ≤ matA y' y' := powEqRk y' ▸ sq_nonneg _
    rw [add_sq, distEqSm (t • x) y, distEqSm (t • x) y', mat9 t x y, mat9 t x y'] at h₁
    linarith
  by_contra h
  have hpos : 0 < 2 * (matA x y - matA x y' - idealEqLog x * dist y y') := by linarith
  obtain ⟨t, ht⟩ := exists_nat_gt
    ((matA y y + 2 * idealEqLog y * dist y y' + dist y y' ^ 2) / (2 * (matA x y - matA x y' - idealEqLog x * dist y y')))
  rw [div_lt_iff₀ hpos] at ht
  exact absurd (signE t) (not_le.2 ht)
theorem distBound_201 (x x' y y' : X) : dist (APF.Ultralimits.MetricCone.box x y) (APF.Ultralimits.MetricCone.box x' y') ≤ dist x x' + dist y y' := by
  refine (dist_triangle _ (APF.Ultralimits.MetricCone.box x' y) _).trans (add_le_add ?_ (hDistBound_8 x' y y'))
  rw [boxMidEqL x y, boxMidEqL x' y]
  exact hDistBound_8 y x x'
theorem distBound_71 (x y : X) : dist x (APF.Ultralimits.MetricCone.box x y) ≤ idealEqLog y := by
  simpa only [boxEqTop, dist_comm (0 : X) y] using hDistBound_8 x 0 y
theorem distBd5 (z x y : X) : dist z ((1 / 2 : ℝ≥0) • (APF.Ultralimits.MetricCone.box x y)) ^ 2 ≤
    (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have h := hMatrixBound_8 z x y
  simp only [distEqSm, mat9, matrixEq_90, hMatrixEq]
  push_cast
  linarith
theorem contGtMat : Continuous fun p : X × X => matA p.1 p.2 := by
  simp only [lowE]
  fun_prop
theorem contGt : Continuous fun p : X × X => (APF.Ultralimits.MetricCone.box p.1 p.2) := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => distBound_201 q.1 p.1 q.2 p.2) ?_
  exact (by fun_prop : Continuous fun q : X × X => dist q.1 p.1 + dist q.2 p.2).tendsto' p 0 (by simp)
theorem continuousGe_3 : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => dist_triangle _ (q.1 • p.2) _) ?_
  simp only [distE, distEq_41]
  exact (by fun_prop : Continuous fun q : ℝ≥0 × X =>
    q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * idealEqLog p.2).tendsto' p 0 (by simp)
end MetricCone
structure CombAddEqMatrixCombData (X : Type*) [MetricCone X] (ι : Type*) [Fintype ι] (Γ : ι → ι → ℝ) where
  comb : (ι → ℝ≥0) → X
  add7 : ∀ a b, comb (a + b) = (APF.Ultralimits.MetricCone.box (comb a) (comb b))
  spanEq : ∀ (t : ℝ≥0) a, comb (t • a) = t • comb a
  matE95 : ∀ a b, matA (comb a) (comb b) = ∑ i, ∑ j, (a i : ℝ) * Γ i j * b j
namespace CombAddEqMatrixCombData
variable {X : Type*} [MetricCone X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : CombAddEqMatrixCombData X ι Γ)
theorem combEqZero : c.comb 0 = 0 := by
  rw [← MetricCone.zero_smul' (c.comb 0), ← c.spanEq, smul_zero]
theorem distEqSum (a b : ι → ℝ≥0) :
    dist (c.comb a) (c.comb b) ^ 2 = ∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j) := by
  rw [MetricCone.distEqSm, two_mul]
  nth_rw 2 [MetricCone.matE (c.comb a) (c.comb b)]
  simp only [c.matE95, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem continuousComb : Continuous c.comb := by
  refine continuous_iff_continuousAt.2 fun b => tendsto_iff_dist_tendsto_zero.2 ?_
  have h : (fun a => dist (c.comb a) (c.comb b)) =
      fun a => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by
    funext a
    rw [← c.distEqSum, Real.sqrt_sq dist_nonneg]
  rw [h]
  exact (by fun_prop : Continuous fun a : ι → ℝ≥0 =>
    √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j))).tendsto' b 0 (by simp)
theorem matrixEq_293 {κ : Type*} [Fintype κ] (b : κ → ℝ≥0) (e : κ → ι → ℝ≥0) (a : ι → ℝ≥0) :
    matA (c.comb (∑ k, b k • e k)) (c.comb a) = ∑ k, b k * matA (c.comb (e k)) (c.comb a) := by
  simp only [c.matE95, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_sum, NNReal.coe_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
theorem combEq {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι → ℝ≥0) :
    ∃ c' : CombAddEqMatrixCombData X κ fun k l => matA (c.comb (e k)) (c.comb (e l)),
      (∀ b, c'.comb b = c.comb (∑ k, b k • e k)) ∧ ∀ k, c'.comb (Pi.single k 1) = c.comb (e k) := by
  refine ⟨⟨fun b => c.comb (∑ k, b k • e k), fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, fun _ => rfl, fun k => ?_⟩
  · simp only [← c.add7, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · simp only [← c.spanEq, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  · rw [c.matrixEq_293]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MetricCone.matE, c.matrixEq_293, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [MetricCone.matE]
    ring
  · simp [Pi.single_apply]
end CombAddEqMatrixCombData
end APF.Ultralimits
end
/- P.M69968 -/
section
open scoped NNReal BigOperators
namespace APF.Ultralimits.SumRangeAddCombTheory
theorem distLeD {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E'] [Module ℝ≥0 E']
    [MetricSpace B] [CAT0 B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = CAT0.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = CAT0.mid (f' a) (f' b)) {e : ℝ} (j : ℕ) (w : ℕ → E)
    (w' : ℕ → E') (h : ∀ l < 2 ^ j, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w l))
      (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w' l)) ≤ e := by
  induction j generalizing w w' with
  | zero => simpa using h 0 Nat.one_pos
  | succ j ih =>
    have low := ih w w' fun l hl => h l (by omega)
    have high := ih (fun l => w (2 ^ j + l)) (fun l => w' (2 ^ j + l)) fun l hl => h _ (by omega)
    rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by omega, Finset.sum_range_add, Finset.sum_range_add, pow_succ', mul_smul,
      mul_smul, smul_add ((1 / 2 : ℝ≥0) ^ j), smul_add ((1 / 2 : ℝ≥0) ^ j), hf, hf']
    refine (CAT0.distgeodesicle _ _ _ _ (by norm_num)).trans ?_
    linarith
theorem distLeE_4 {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E'] [Module ℝ≥0 E']
    [MetricSpace B] [CAT0 B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = CAT0.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = CAT0.mid (f' a) (f' b)) {e : ℝ} (j : ℕ) (w : Fin (2 ^ j) → E)
    (w' : Fin (2 ^ j) → E') (h : ∀ l, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l, w l)) (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l, w' l)) ≤ e := by
  have main := distLeD hf hf' j (fun l => if hl : l < 2 ^ j then w ⟨l, hl⟩ else 0)
    (fun l => if hl : l < 2 ^ j then w' ⟨l, hl⟩ else 0) fun l hl => by simpa only [dite_eq_left hl] using h ⟨l, hl⟩
  simpa only [Finset.sum_range, Fin.is_lt, dite_eq_left, Fin.eta] using main
variable {X : Type*} [MetricCone X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : CombAddEqMatrixCombData X ι Γ)
theorem combEq_9 {κ : Type*} [Fintype κ] (b : κ → ι → ℝ≥0)
    (suppE : Pairwise fun k l => matA (c.comb (b k)) (c.comb (b l)) = 0) :
    idealEqLog (c.comb (∑ k, b k)) ^ 2 = ∑ k, idealEqLog (c.comb (b k)) ^ 2 := by
  have lin : ∀ a, matA (c.comb (∑ k, b k)) (c.comb a) = ∑ k, matA (c.comb (b k)) (c.comb a) := fun a => by
    simpa using c.matrixEq_293 1 b a
  rw [MetricCone.powEqRk, lin]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MetricCone.matE, lin, MetricCone.powEqRk]
  exact Finset.sum_eq_single k (fun l _ hl => suppE hl) fun hk => absurd (Finset.mem_univ k) hk
theorem distLePow_18 (j : ℕ) (a : ι → ℝ≥0) (b : Fin (2 ^ j) → ι → ℝ≥0) {N : ℝ}
    (hN : ∀ l, idealEqLog (c.comb (b l)) ≤ N) (suppE : Pairwise fun k l => matA (c.comb (b k)) (c.comb (b l)) = 0) :
    dist (c.comb a) (c.comb ((1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l))) ≤ √((1 / 2) ^ j * N ^ 2) := by
  have one : (1 / 2 : ℝ≥0) ^ j * ((2 ^ j : ℕ) : ℝ≥0) = 1 := by
    rw [Nat.cast_pow, ← mul_pow]
    norm_num
  have split : (1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l) = a + (1 / 2 : ℝ≥0) ^ j • ∑ l, b l := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ≥0, ← mul_smul, one, one_smul]
  have sum : idealEqLog (c.comb (∑ l, b l)) ^ 2 ≤ 2 ^ j * N ^ 2 := by
    rw [combEq_9 c b suppE]
    refine (Finset.sum_le_sum fun l _ => pow_le_pow_left₀ dist_nonneg (hN l) 2).trans_eq ?_
    simp
  rw [split, c.add7, c.spanEq]
  refine (MetricCone.distBound_71 _ _).trans (Real.le_sqrt_of_sq_le ?_)
  rw [MetricCone.val3, mul_pow]
  refine (mul_le_mul_of_nonneg_left sum (sq_nonneg _)).trans_eq ?_
  push_cast
  rw [one_div, inv_pow]
  field_simp
end APF.Ultralimits.SumRangeAddCombTheory
end
/- P.M47344 -/
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace BinFm
namespace BiSupIoi
open RLat monEnd2
variable {K : Type} [Field K] {Λ : Frobenius K} {M : FMS.{0} K}
variable [Infinite K]
omit [Infinite K] in
private theorem eNNRealEqAdd {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal (a.toReal + b.toReal) = a + b := by
  rw [← ENNReal.toReal_add ha hb, ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ha, hb⟩)]
theorem monoInfLeLe (x y : monEnd2 Λ M) (s : OnePoint K) : val (x ⊓ y) ≤ val (x.1 s ⊓ y.1 s) :=
  (evalEqEval2 s _).ge.trans (strictMonotoneLe ((ev s).monotone.map_inf_le x y))
theorem drop (x y : monEnd2 (Frobenius.ackMem K) M) (T : Finset (OnePoint K)) :
    rHEqSupp (x ⊔ y) + rHEqSupp (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ rHEqSupp x + rHEqSupp y := by
  rcases eq_or_ne (rHEqSupp x + rHEqSupp y) ∞ with top | fin
  · exact le_top.trans_eq top.symm
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 fin
  have pos : ∀ s ∈ T, 0 ≤ val (x.1 s ⊓ y.1 s) - val (x ⊓ y) := fun s _ => sub_nonneg.2 (monoInfLeLe x y s)
  rw [← eNNRealEqAdd hx hy, ← ENNReal.ofReal_sum_of_nonneg pos]
  refine eNNRealBd25 (Finset.sum_nonneg pos) fun ε hε => ?_
  obtain ⟨η, hη, small⟩ : ∃ η > 0, 2 * η + T.card * (4 * η) = ε :=
    ⟨ε / (2 + T.card * 4), by positivity, by field_simp⟩
  have hT : 0 ≤ T.card * (4 * η) := by positivity
  obtain ⟨f, ⟨𝔞, ha, casesZero, derivationRatFunc_2⟩, 𝔟, hb, ny, valueEqZero_14⟩ := ((genEqEval x hx hη).and (genEqEval y hy hη)).exists
  obtain ⟨matrixCons, sr24⟩ := genBd7 casesZero ny
  have term : ∀ s ∈ T, val (x.1 s ⊓ y.1 s) - val (x ⊓ y) ≤
      (FMS.rank (M := M) (𝔞.fiber (homCoords s) ⊓ 𝔟.fiber (homCoords s)) - (𝔞.degLeN 𝔟).rank) + 4 * η := fun s _ => by
    have h₁ := (iffMonotone ..).1 casesZero s
    have h₂ := (iffMonotone ..).1 ny s
    simp only [gen, SatF.at, Frobenius.ackMembershipEqS] at h₁ h₂
    have h₃ := addBd35 (x.1 s) (𝔞.fiber (homCoords s)) (y.1 s) (𝔟.fiber (homCoords s))
    have h₄ := (abs_le.1 (subBd (x.1 s ⊓ y.1 s) (𝔞.fiber (homCoords s) ⊓ 𝔟.fiber (homCoords s)))).2
    have h₅ := (abs_le.1 ((subBd _ _).trans sr24)).1
    rw [gen7] at h₅
    rw [← FMS.subCardEq]
    linarith [valNonneg8 (x.1 s ⊔ y.1 s) (𝔞.fiber (homCoords s) ⊔ 𝔟.fiber (homCoords s))]
  have sum := Finset.sum_le_sum term
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at sum
  refine ⟨f, _, _, _, _, matrixCons.trans (by linarith), sr24.trans (by linarith), ?_⟩
  simp only [Frobenius.ackMembershipEqOne, NNReal.coe_one, div_one] at derivationRatFunc_2 valueEqZero_14 ⊢
  linarith [SatF.drop ha hb T]
end BiSupIoi
end BinFm
end APF
end
end
/- P.M24748 -/
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace BinFm
namespace BiSupIoi
open RLat monEnd2 RMA
variable {K : Type} [Field K] {Λ : Frobenius K} {M : FMS.{0} K}
variable [Infinite K]
section Level
omit [Infinite K]
variable (𝔟 : SatF M) (f : ℕ) (s : OnePoint K)
theorem ackMembershipEq_5 (z : M.F) : 𝔟.sMonMonomial (Frobenius.ackMem K) f s z = 𝔟.intSubr (toZeroMat s) z := by
  simp [SatF.sMonMonomial]
theorem negOneNegNeZeroEq : 𝔟.fiber (oneMat (toZeroMat s)) = 𝔟.fiber (homCoords s) := by
  rcases oneNegEqZeroEq s with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, SatF.matMatIdEq _ _ (neg_ne_zero.2 one_ne_zero)]
theorem ackMembershipEqMatrix {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.sMonMonomial (Frobenius.ackMem K) f s z = cPair (L2F.ofLatEl (𝔟.at (Frobenius.ackMem K) f s)) z := by
  rw [ackMembershipEq_5, SatF.matrixEq_154 (matNeZero4 _) _ h₀ h₁, negOneNegNeZeroEq, SatF.at, Frobenius.ackMembershipEqS]
end Level
namespace Gen4
variable {s : OnePoint K} {z z' : M.F} {c c' : monEnd2 Λ M → ℝ}
theorem matrixEq_59 {c : monEnd2 (Frobenius.ackMem K) M → ℝ} (h : Gen4 s z c) {a : ℝ} (h₀ : z.step a = ⊤)
    (h₁ : ∀ b > a + 1, z.step b = ⊥) (x : monEnd2 (Frobenius.ackMem K) M) : c x = cPair (L2F.ofLatEl (x.1 s)) z := by
  obtain ⟨f, 𝔞, ha, lim⟩ := evalEqGerm x
  have evalBd : ∀ S T : M.Sub Unit, cPair (L2F.ofLatEl S) z - cPair (L2F.ofLatEl T) z ≤ radius z * √(rkDist S T) := fun S T => by
    rw [matE _ z, matE _ z, ← L2F.dist19, Real.sqrt_sq dist_nonneg]
    exact matLeDist ..
  have fib : Tendsto (fun n => rkDist (x.1 s) ((𝔞 n).at (Frobenius.ackMem K) (f n) s)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => valNonneg8 _ _) (fun n => (iffMonotone x (gen _ (f n) (𝔞 n) (ha n)) _).1 le_rfl s) lim
  refine tendsto_nhds_unique (h.tendstoGtTop5 lim) ?_
  simpa only [ackMembershipEqMatrix _ _ _ h₀ h₁] using tendstoGtTop79 (c := fun S => cPair (L2F.ofLatEl S) z) evalBd fib
end Gen4
end BiSupIoi
end BinFm
end APF
end
end
/- P.M84529 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FMS.{0} K}
namespace monEnd2
private theorem genH6 (s : OnePoint K) (z : M.F) : BiSupIoi.Gen4 s z (intSubr (Λ := Λ) s z) := (genLeMul s z).choose_spec
theorem drop (x y : monEnd2 (Frobenius.ackMem K) M) (T : Finset (OnePoint K)) :
    rHEqSupp (x ⊔ y) + rHEqSupp (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ rHEqSupp x + rHEqSupp y :=
  BiSupIoi.drop x y T
theorem matrixEq_154 (s : OnePoint K) {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥)
    (x : monEnd2 (Frobenius.ackMem K) M) : intSubr s z x = cPair (L2F.ofLatEl (x.1 s)) z := (genH6 s z).matrixEq_59 h₀ h₁ x
end monEnd2
end BinFm
end APF
end
end
/- P.M14359 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FMS.{0} K}
namespace monEnd2
section Hom
variable {N : FMS.{0} K} (φ : M.toSMS.Hom N.toSMS)
  (hφ : ∀ A : M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A)
theorem monotoneMapInfLeEq (x y : monEnd2 Λ M) : hom φ hφ (x ⊓ y) = hom φ hφ x ⊓ hom φ hφ y := by
  refine RLat.aEqB3 ((hom φ hφ).monotone.map_inf_le x y) (le_of_eq ?_)
  rw [sMonAppEq]
  exact tendsto_nhds_unique (tendstoGt2 _ _)
    ((tendstoGt2 x y).congr fun s => ((congrArg val (φ.appE _ _)).symm.trans (hφ _)).symm)
theorem monotoneLeMapSupEq (x y : monEnd2 Λ M) : hom φ hφ (x ⊔ y) = hom φ hφ x ⊔ hom φ hφ y := by
  refine (RLat.aEqB3 ((hom φ hφ).monotone.le_map_sup x y) ?_).symm
  have := RLat.val_sup_add_val_inf (hom φ hφ x) (hom φ hφ y)
  rw [← monotoneMapInfLeEq, sMonAppEq, sMonAppEq, sMonAppEq] at this
  rw [sMonAppEq]
  linarith [RLat.val_sup_add_val_inf x y]
theorem genSubmonoidEndLe (x : monEnd2 Λ M) : rHEqSupp (hom φ hφ x) ≤ rHEqSupp x :=
  MulInfNeCofinite.curBd fun _ _ 𝔟 h => ⟨_, MulInfNeCofinite.appApp φ hφ h, (𝔟.iffSupCongr φ hφ).2.2.le⟩
end Hom
section monotone97
variable [DecidableEq K] (γ : GL (Fin 2) K)
end monotone97
section LaxHom
variable {N : FMS.{0} K} (d : FMS.LaxHom M N)
end LaxHom
end monEnd2
end BinFm
end APF
end
end
/- P.M74204 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
namespace OfLeInf
open monEnd
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FMS.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : monEnd Λ M}
theorem finToFinite {x : monEnd2 Λ M} (hx : x.rHEqSupp ≠ ∞) : SmCol (L2F.ofLatEl x) where
  fin := (Set.toFinite {⊤, x, ⊥}).subset (Set.range_subset_iff.2 fun a => by rw [L2F.stepEqBot2]; split_ifs <;> simp)
  dg a := by
    rw [L2F.stepEqBot2]
    split_ifs <;> simp [sMonEqZero2, bot7, hx]
theorem simpleEq {x : monEnd2 Λ M} (hx : x.rHEqSupp ≠ ∞) : TotalTop N z (L2F.ofLatEl x) = sMonReal N z x := by
  rw [(finToFinite hx).ioiDeg5, L2F.stepIocEq (sMonEqZero3 N z)]
end OfLeInf
end BinFm
end APF
end
end
/- P.M95702 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FMS.{0} K}
namespace monEnd
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : monEnd Λ M}
variable {N z} {h h' : monEnd Λ M}
theorem DegMat.submonoidEndLeMatrix_3 (H : DegMat N z h) {x : monEnd2 Λ M} (hx : x.rHEqSupp ≠ ∞) :
    ∑ v ∈ N, monEnd2.intSubr v (z v) x - x.rHEqSupp.toReal ≤ cPair (L2F.ofLatEl x) h :=
  (OfLeInf.simpleEq N z hx).ge.trans (H.le _ (OfLeInf.finToFinite hx).transNeReal)
end monEnd
end BinFm
end APF
end
end
/- P.M32707 -/
section
open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 SMS SMS.Sub
namespace BinFm.IntSub
variable {K : Type} [Field K] {M : FMS.{0} K}
variable {g : Matrix (Fin 2) (Fin 2) K}
section Cells
variable {c c' : TSmul M} {m : ℤ} (hz : c'.z = c.z.shift m) (hz' : c'.z' = c.z'.shift (-m))
include hz hz'
end Cells
theorem monEnd (hg : g.det ≠ 0) (𝔟 : SatF M) {c : TSmul M} (hz : c.z = 0) : 𝔟.sub12 g c = 𝔟.fiber (oneMat g) := by
  have hp : oneMat g ≠ 0 := fun h => hg (by
    have h₀ : g 0 0 = 0 := congrArg Prod.snd h
    have h₁ : g 0 1 = 0 := neg_eq_zero.1 (congrArg Prod.fst h)
    simp [Matrix.det_fin_two, h₀, h₁])
  refine FMS.aEqB4 ?_ (by rw [swapEq hg, 𝔟.tendstoUniqueEq hp])
  let c₀ : TSmul M := ⟨c.z, c.z', 0, c.topA, hz ▸ IntStep.aevalIff⟩
  rw [← hzEq2 hg 𝔟 (c := c) (c' := c₀) rfl rfl, add133, ← 𝔟.coordE hg]
  refine iSup_le fun j => inf_le_left.trans (uLeV fun w hw => ?_)
  obtain ⟨x, hx, -, h⟩ := stepIffAdd.1 hw
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [bot6 c₀.int (by simp), subIff11, sub_eq_zero] at h
  exact arActIff3.2 ⟨x, hx, (arAct23 (0 : Fin 1) x).trans h.symm⟩
section FromBlocksDetCondition
variable {e : ℕ} {T : Matrix (Fin e) (Fin e) K} (hT : ∀ i k, i < k → T i k = 0) {y : Fin e → M.W}
  {U : Submodule K M.W} {i : Fin e}
include hT
end FromBlocksDetCondition
end BinFm.IntSub
end APF
end
end
/- P.M90576 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] {M : FMS.{0} K}
namespace SatF
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SatF M) (c : TSmul M)
include hg
theorem monEnd (hz : c.z = 0) : 𝔟.sub12 g c = 𝔟.fiber (oneMat g) := IntSub.monEnd hg 𝔟 hz
end SatF
end BinFm
end APF
end
end
/- P.M68084 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 SMS SMS.Sub
namespace BinFm.OneHz
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FMS.{0} K}
section monotone97
variable [DecidableEq K] (γ : GL (Fin 2) K)
end monotone97
namespace OneGen
variable {j : ℕ} {s : OnePoint K} {c c' : TSmul M} {F F' : monEnd2 Λ M →o M.Sub Unit} (hF : OneGen j s c F)
include hF
theorem aevalIff (hz : c.z = 0) (x : monEnd2 Λ M) : F x = x.1 s := by
  refine xBdEq j F.mono (monEnd2.ev s).mono hF.val (monEnd2.evalEqEval2 s) (fun i 𝔟 h => ?_) x
  rw [hF.gen, sub82, 𝔟.monEnd (matNeZero3 _) _ (by rw [smul3, hz, RMA.valEqZero10])]
  change _ = 𝔟.fiber (homCoords (Λ.down (j + i) s))
  rcases oneNegEqZeroEq (Λ.down (j + i) s) with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, 𝔟.matMatIdEq _ (neg_ne_zero.2 one_ne_zero)]
end OneGen
end BinFm.OneHz
end APF
end
end
/- P.M18613 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FMS.{0} K}
namespace monEnd2
private theorem sMonEnd14 (j : ℕ) (s : OnePoint K) (c : TSmul M) : OneHz.OneGen j s c (sMonEndSub (Λ := Λ) j s c) :=
  ⟨oneEndEq j s c, genEqSmul j s c⟩
end monEnd2
namespace monEnd
variable (ξ η : monEnd Λ M) (j : ℕ) (s : OnePoint K) (c : TSmul M)
theorem monEnd (hz : c.z = 0) : ξ.sub12 j s c = ξ.rHBd s := L2F.ext (funext fun _ => (monEnd2.sMonEnd14 j s c).aevalIff hz _)
end monEnd
end BinFm
end APF
end
end
/- P.M25014 -/
section
open scoped NNReal BigOperators OnePoint
noncomputable section
namespace APF.ResGeo
namespace CoeffEval
open RMA BinFm Classical
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K}
abbrev onePt2 (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞}
section monotone97
variable {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem imageEqMemImageEq (γ : GL (Fin 2) K) {N : Finset (OnePoint K)} (hN : N.image (γ • ·) = N)
    {z w : OnePoint K → M.F} (h : ∀ v ∈ N, w (γ • v) = z v) (s : OnePoint K) :
    radius (frobLim p N w s) = radius (frobLim p N z s) := by
  rw [← imE p N z s γ, sqEqNonnegEq p N w s (γ • s), hN]
  refine congrArg radius (rangeOnePtEq p N _ _ _ fun v hvAux => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (hN.symm ▸ hvAux)
  rw [inv_smul_smul, h u hu]
variable {z w : OnePoint K → M.F}
theorem onePointEq_21 (h₀ : w (1 : K) = z (0 : K)) (h₁ : w (0 : K) = z (1 : K)) (h : w ∞ = z ∞) (s : OnePoint K) :
    radius (frobLim p (onePt2 K) w s) = radius (frobLim p (onePt2 K) z s) := by
  let γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)
  have e₀ : γ • ((0 : K) : OnePoint K) = (1 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : K) : OnePoint K) = (0 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint K) = ∞ := by simp [γ, OnePoint.smul_infty_eq_ite]
  refine imageEqMemImageEq γ ?_ ?_ s
  · simp only [Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    exact Finset.insert_comm ..
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e₀, e₁, e, h₀, h₁, h, and_self]
theorem onePointEq_23 (h₀ : w (0 : K) = z (0 : K)) (h₁ : w ∞ = z (1 : K)) (h : w (1 : K) = z ∞) (s : OnePoint K) :
    radius (frobLim p (onePt2 K) w s) = radius (frobLim p (onePt2 K) z s) := by
  let γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, -1] (by simp)
  have e₀ : γ • ((0 : K) : OnePoint K) = (0 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : K) : OnePoint K) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint K) = (1 : K) := by simp [γ, OnePoint.smul_infty_eq_ite]
  refine imageEqMemImageEq γ ?_ ?_ s
  · simp only [Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    rw [Finset.pair_comm]
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e₀, e₁, e, h₀, h₁, h, and_self]
end monotone97
section Two
variable [Algebra (ZMod 2) K]
omit [Infinite K] in
theorem zModEqOnePoint_3 : ptEmb 2 ((0 : ZMod 2) : OnePoint (ZMod 2)) = ((0 : K) : OnePoint K) ∧
    ptEmb 2 ((1 : ZMod 2) : OnePoint (ZMod 2)) = ((1 : K) : OnePoint K) ∧ ptEmb (K := K) 2 ∞ = ∞ :=
  ⟨congrArg _ (map_zero _), congrArg _ (map_one _), rfl⟩
omit [Infinite K] in
theorem onePointEq_35 : onePt7 2 K = onePt2 K := by
  have univ : (Finset.univ : Finset (OnePoint (ZMod 2))) =
      {((0 : ZMod 2) : OnePoint _), ((1 : ZMod 2) : OnePoint _), ∞} := by
    have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    ext t
    cases t with
    | infty => simp
    | coe a => simpa using two a
  rw [onePt7, univ, Finset.map_insert, Finset.map_insert, Finset.map_singleton, zModEqOnePoint_3.1, zModEqOnePoint_3.2.1, zModEqOnePoint_3.2.2]
variable [CharP K 2] [PerfectRing K 2]
theorem onePointEq_40 {y : OnePoint (ZMod 2) → M.F} {w : OnePoint K → M.F} (h₀ : w (0 : K) = y (0 : ZMod 2))
    (h₁ : w (1 : K) = y (1 : ZMod 2)) (h : w ∞ = y ∞) (s : OnePoint K) :
    frobLim 2 (onePt7 2 K) (onePt6 2 y) s = frobLim 2 (onePt2 K) w s := by
  rw [onePointEq_35]
  refine rangeOnePtEq 2 _ _ _ s ?_
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, h₀, h₁, h]
  exact ⟨zModEqOnePoint_3 (K := K).1 ▸ leftInvInj y _, zModEqOnePoint_3 (K := K).2.1 ▸ leftInvInj y _, leftInvInj y ∞⟩
theorem onePointElimEq (z : OnePoint (ZMod 2) → ZMod 2 → M.F) (j : OnePoint (ZMod 2)) (s : OnePoint K) :
    frobLim 2 (onePt7 2 K) (onePt12 0 z j) s = (APF.RMA.box (z j 0) (z j 1)) := by
  have ne : ((0 : K) : OnePoint K) ≠ (1 : K) := by simp
  rw [onePt12, onePointEq_40 (w := fun v => v.elim 0 fun a => if a = 0 then z j 0 else z j 1) (by simp) (by simp) rfl,
    offRangeEq 2 _ s (N := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K)}) (by simp [Finset.subset_iff])
      (by simp), injInjEq 2 _ s ne]
  simp
theorem zModBound_19 (T : M.F → M.F → M.F → M.F)
    (hT : ∀ x y u, ∃ w : OnePoint K → M.F, w (0 : K) = x ∧ w (1 : K) = y ∧ w ∞ = u ∧ T x y u = frobLim 2 (onePt2 K) w ∞)
    (z : OnePoint (ZMod 2) → ZMod 2 → M.F) :
    ∑ j, radius (APF.RMA.box (z j 0) (z j 1)) ^ 2 + ∑ a, ∑ b, radius (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) ^ 2 -
        2 * ∑ j, ∑ a, radius (z j a) ^ 2 ≤
      radius (T (APF.RMA.box (z (0 : ZMod 2) 0) (z (0 : ZMod 2) 1)) (APF.RMA.box (z (1 : ZMod 2) 0) (z (1 : ZMod 2) 1)) (APF.RMA.box (z ∞ 0) (z ∞ 1))) ^ 2 := by
  have three : ∀ y : OnePoint (ZMod 2) → M.F,
      frobLim 2 (onePt7 2 K) (onePt6 2 y) ∞ = T (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞) := fun y => by
    obtain ⟨w, h₀, h₁, h, e⟩ := hT (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞)
    rw [e, onePointEq_40 h₀ h₁ h]
  let c : TSmul M := ⟨0, 0, 0, boxEqTop 0, IntStep.aevalIff⟩
  have count := finsuppEqAdd (p := 2) 0 c z ∞
  simp only [c, RMA.valEqZero10, boxEqTop, valEqZero8, monEnd.monEnd _ _ _ c rfl, smId2, smId7 2 _ _ ∞, onePointElimEq,
    onePt13, three] at count
  simpa using count
end Two
end CoeffEval
end APF.ResGeo
end
end
/- P.M34333 -/
section
end
/- P.M49599 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
section onePoint_38
open APF.ResGeo RMA
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
open Classical in
theorem powLeMat8 (hM : M.mass = 1) (s t u : OnePoint K) (hst : s ≠ t) (hsuAux : s ≠ u) (htu : t ≠ u)
    (z : OnePoint K → OneFil M) : RMA.radius (frobLim p {s, t, u} z s) ^ 2 ≤
      RMA.cPair (z s) (frobLim p {s, t, u} z s) + RMA.cPair (APF.RMA.box (z t) (z u)) (frobLim p {s, t, u} z s) := by
  have hh := sm52 p {s, t, u} z
  have e := hh.eq
  unfold BinFm.monEnd.TotalTop at e
  rw [Finset.sum_insert (by simp [hst, hsuAux]), Finset.sum_pair htu] at e
  have h₁ := BinFm.monEnd.matBd3 (sm34 p {s, t, u} z) s (z s)
  have h₂ := addLeMat p htu (z t) (z u) hh.fin
  have h₃ := BinFm.monEnd.matBd5 (sm34 p {s, t, u} z) (BinFm.monEnd.coeffEqSupp _ (APF.RMA.box (z t) (z u))) s
  rw [BinFm.monEnd.zId3, smId2] at h₃
  rw [smId2] at h₁
  have comm : RMA.cPair (frobLim p {s, t, u} z s) (APF.RMA.box (z t) (z u)) = RMA.cPair (APF.RMA.box (z t) (z u)) (frobLim p {s, t, u} z s) := by
    unfold RMA.cPair; rw [dist_comm]; ring
  rw [← smId7]
  linarith
open Classical in
noncomputable def triA (x y z : OneFil M) : OneFil M :=
  frobLim p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty
theorem triEq_12 (x y z : OneFil M) : RMA.radius (triA p x y z) = RMA.radius (triA p y x z) :=
  CoeffEval.onePointEq_21 (by simp) (by simp) (by simp) _
theorem triEq_11 (x y z : OneFil M) : RMA.radius (triA p x y z) = RMA.radius (triA p x z y) :=
  CoeffEval.onePointEq_23 (by simp) (by simp) (by simp) _
end onePoint_38
open APF.ResGeo RMA in
theorem triBound {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] {M : FMS.{0} K} (hM : M.mass = 1)
    (z : Fin 4 → Fin 4 → OneFil M) (hz : ∀ i j, z i j = z j i) :
    RMA.radius (triA 2 (z 0 1) (z 0 2) (z 0 3)) ^ 2 + RMA.radius (triA 2 (z 1 0) (z 1 2) (z 1 3)) ^ 2 +
      RMA.radius (triA 2 (z 2 0) (z 2 1) (z 2 3)) ^ 2 + RMA.radius (triA 2 (z 3 0) (z 3 1) (z 3 2)) ^ 2 +
      (RMA.radius (APF.RMA.box (z 0 1) (z 2 3)) ^ 2 + RMA.radius (APF.RMA.box (z 0 2) (z 1 3)) ^ 2 + RMA.radius (APF.RMA.box (z 0 3) (z 1 2)) ^ 2) -
      2 * (RMA.radius (z 0 1) ^ 2 + RMA.radius (z 0 2) ^ 2 + RMA.radius (z 0 3) ^ 2 + RMA.radius (z 1 2) ^ 2 +
        RMA.radius (z 1 3) ^ 2 + RMA.radius (z 2 3) ^ 2) ≤
    RMA.radius (triA 2 (APF.RMA.box (z 0 1) (z 2 3)) (APF.RMA.box (z 0 2) (z 1 3)) (APF.RMA.box (z 0 3) (z 1 2))) ^ 2 := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  let ℓ : OnePoint (ZMod 2) → ZMod 2 → OneFil M := fun j a => j.elim (if a = 0 then z 0 3 else z 1 2) fun s =>
    if s = 0 then (if a = 0 then z 0 1 else z 2 3) else if a = 0 then z 0 2 else z 1 3
  have count := CoeffEval.zModBound_19 (triA 2) (fun x y u => ⟨_, by simp, by simp, by simp, rfl⟩) ℓ
  have sum : ∀ g : ZMod 2 → ℝ, ∑ a, g a = g 0 + g 1 := Fin.sum_univ_two
  have two : (1 + 1 : ZMod 2) = 0 := rfl
  simp only [CoeffEval.sumEqOnePt, sum, ℓ, OnePoint.elim_infty, OnePoint.elim_some, two, add_zero, zero_add, one_ne_zero,
    ↓reduceIte] at count
  rw [hz 1 0, hz 2 0, hz 2 1, hz 3 0, hz 3 1, hz 3 2, triEq_11 2 (z 0 1) (z 1 2), triEq_11 2 (z 0 2),
    triEq_12 2 (z 0 2) (z 2 3), triEq_12 2 (z 0 3), triEq_11 2 (z 1 3), triEq_12 2 (z 1 3)]
  linarith
end APF.Ultralimits
end
/- P.M84951 -/
section
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace APF.Ultralimits.GaussianRealMgfTheory
private theorem powLeExp_8 (z : ℝ) : z ^ 4 ≤ 3 / 2 * (Real.exp (2 * z) + Real.exp (-2 * z)) := by
  have rootIff := Real.pow_div_factorial_le_exp (2 * |z|) (by positivity) 4
  have even : (2 * |z|) ^ 4 = 16 * z ^ 4 := by rw [mul_pow, Even.pow_abs (by norm_num)]; norm_num
  have side : Real.exp (2 * |z|) ≤ Real.exp (2 * z) + Real.exp (-2 * z) := by
    rcases abs_cases z with h | h <;> rw [h.1]
    · linarith [Real.exp_pos (-2 * z)]
    · rw [mul_neg, ← neg_mul]
      linarith [Real.exp_pos (2 * z)]
  rw [even] at rootIff
  norm_num [Nat.factorial] at rootIff
  linarith
private theorem integrableGtGaussianReal_3 : Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 1) := by
  have := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (p := 4) (by norm_num)
  simpa [Even.pow_abs (show Even 4 by norm_num)] using this
private theorem gaussianRealBound_3 : ∫ z, z ^ 4 ∂gaussianReal 0 1 ≤ 64 := by
  have int := fun t : ℝ => integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
  have mgf : ∀ t : ℝ, ∫ z, Real.exp (t * z) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := fun t => by
    simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
  refine (integral_mono integrableGtGaussianReal_3 (((int 2).add (int (-2))).const_mul (3 / 2)) powLeExp_8).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (int 2) (int (-2)), mgf, mgf]
  have two : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  norm_num
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
private theorem maxLePow_4 {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) : max (|a| - ρ) 0 ^ 2 ≤ a ^ 4 / (16 * ρ ^ 2) := by
  have lin : max (|a| - ρ) 0 ≤ a ^ 2 / (4 * ρ) := by
    refine max_le ?_ (by positivity)
    rw [le_div_iff₀ (by positivity), ← sq_abs a]
    nlinarith [sq_nonneg (|a| - 2 * ρ)]
  refine (pow_le_pow_left₀ (le_max_right _ _) lin 2).trans_eq ?_
  field_simp
  norm_num
theorem distBound_41 {L : Type*} [CRL L] {x : L2F L} {σ : ℝ} (law : x.rankMes = (gaussianReal 0 1).map fun z => σ * z)
    {ρ : ℝ≥0} (hρ : 0 < ρ) : dist x (x.truncate ρ) ≤ 2 * σ ^ 2 / ρ := by
  have pos : (0 : ℝ) < ρ := hρ
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [L2F.distEqMax, law, integral_map (by fun_prop) (by fun_prop)]
  calc ∫ z, max (|σ * z| - ρ) 0 ^ 2 ∂gaussianReal 0 1
      ≤ ∫ z, σ ^ 4 / (16 * ρ ^ 2) * z ^ 4 ∂gaussianReal 0 1 :=
        integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrableGtGaussianReal_3.const_mul _)
          (.of_forall fun z => (maxLePow_4 pos _).trans_eq (by ring))
    _ ≤ σ ^ 4 / (16 * ρ ^ 2) * 64 := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left gaussianRealBound_3 (by positivity)
    _ = (2 * σ ^ 2 / ρ) ^ 2 := by ring
end APF.Ultralimits.GaussianRealMgfTheory
end
end
/- P.M62159 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
namespace Sc
def t (s : Sc) : ℝ := Real.log s.J
def srMem (s : Sc) : ℝ := (Real.log s.J)⁻¹ ^ 2
def erA (s : Sc) (a : ℕ) : ℝ := s.t⁻¹ ^ a
def IntLog (C : ℕ) (s : Sc) : Prop := (C : ℝ) ≤ s.t ∧ s.t ^ C ≤ s.lam ∧ s.lam ^ C ≤ s.J
end Sc
def subIff2 : Filter Sc := ⨅ C : ℕ, 𝓟 {s | s.IntLog C}
theorem Sc.IntLog.mono {C C' : ℕ} {s : Sc} (h : s.IntLog C) (hC : C' ≤ C) : s.IntLog C' := by
  rcases Nat.eq_zero_or_pos C with rfl | hpos
  · rwa [Nat.le_zero.1 hC]
  obtain ⟨h1, h2, h3⟩ := h
  have ht : 1 ≤ s.t := le_trans (by exact_mod_cast hpos) h1
  have hl : 1 ≤ s.lam := (one_le_pow₀ ht).trans h2
  exact ⟨le_trans (by exact_mod_cast hC) h1, (pow_le_pow_right₀ ht hC).trans h2, (pow_le_pow_right₀ hl hC).trans h3⟩
theorem iffIffSr {p : Sc → Prop} : (∀ᶠ s in subIff2, p s) ↔ ∃ C, ∀ s : Sc, s.IntLog C → p s := by
  have hanti : Antitone fun C : ℕ => {s : Sc | s.IntLog C} := fun _ _ hC _ hs => Sc.IntLog.mono hs hC
  simpa [subIff2] using (HasAntitoneBasis.iInf_principal hanti).1.eventually_iff (q := p)
theorem subIff_20 (C : ℕ) : ∀ᶠ s : Sc in subIff2, s.IntLog C := iffIffSr.2 ⟨C, fun _ h => h⟩
theorem evalEqDep (c : ℝ) : ∀ᶠ s : Sc in subIff2, c ≤ s.t :=
  (subIff_20 ⌈c⌉₊).mono fun _ h => (Nat.le_ceil c).trans h.1
theorem evalE9 (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.t ^ a ≤ s.lam := by
  filter_upwards [evalEqDep c, evalEqDep 0, subIff_20 (a + 1)] with s hc h0 h
  calc c * s.t ^ a ≤ s.t * s.t ^ a := by gcongr
    _ = s.t ^ (a + 1) := by ring
    _ ≤ s.lam := h.2.1
theorem cLeLam (c : ℝ) : ∀ᶠ s : Sc in subIff2, c ≤ s.lam := by simpa using evalE9 c 0
theorem lamBd (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.lam ^ a ≤ s.J := by
  filter_upwards [cLeLam c, cLeLam 0, subIff_20 (a + 1)] with s hc h0 h
  calc c * s.lam ^ a ≤ s.lam * s.lam ^ a := by gcongr
    _ = s.lam ^ (a + 1) := by ring
    _ ≤ s.J := h.2.2
theorem cBd (c : ℝ) : ∀ᶠ s : Sc in subIff2, c ≤ s.J := by simpa using lamBd c 0
theorem lamBd2 : ∀ᶠ s : Sc in subIff2, 2 ≤ s.t ∧ s.t ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [evalEqDep 2, subIff_20 1] with s h2 h
  exact ⟨h2, by simpa using h.2.1, by simpa using h.2.2⟩
private theorem powBd160 {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a :=
  calc c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x * x ^ b * x⁻¹ ^ (a + b + 1) := by gcongr
    _ = (x * x⁻¹) ^ (b + 1) * x⁻¹ ^ a := by ring
    _ = x⁻¹ ^ a := by rw [mul_inv_cancel₀ hx.ne', one_pow, one_mul]
theorem powBdA19 (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.t ^ b * s.erA (a + b + 1) ≤ s.erA a := by
  filter_upwards [evalEqDep c, evalEqDep 1] with s hc h1
  exact powBd160 (one_pos.trans_le h1) hc b a
theorem lamBd4 (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.lam ^ b * s.tiA (a + b + 1) ≤ s.tiA a := by
  filter_upwards [cLeLam c, cLeLam 1] with s hc h1
  exact powBd160 (one_pos.trans_le h1) hc b a
theorem mulBd7 (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.tiA 1 ≤ s.erA a := by
  filter_upwards [evalE9 c a, evalEqDep 1, cLeLam 1] with s hc ht hl
  have addBoundCls : 0 < s.t ^ a := by positivity
  rw [Sc.tiA, Sc.erA, pow_one, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) addBoundCls, one_mul]
  exact hc
theorem oneLeLam_2 (a : ℕ) : ∀ᶠ s : Sc in subIff2, 1 ≤ s.erA a * s.lam := by
  filter_upwards [evalE9 1 a, evalEqDep 1] with s hc ht
  rw [Sc.erA, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hc
theorem antitoneBd : ∀ᶠ s : Sc in subIff2, (∀ a, 0 < s.erA a) ∧ Antitone s.erA ∧ (∀ a, 0 < s.tiA a) ∧ Antitone s.tiA := by
  filter_upwards [evalEqDep 1, cLeLam 1] with s ht hl
  refine ⟨fun a => by unfold Sc.erA; positivity, fun a b hab => ?_, fun a => by unfold Sc.tiA; positivity,
    fun a b hab => ?_⟩
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hab
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hab
theorem mulLePow2 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, 20 * s.t ≤ s.logSubIff n C₀ ∧
    s.logSubIff n C₀ ≤ ((n + 4) * C₀ + 21) * s.t ∧ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.algMap n C₀ := by
  filter_upwards [cBd 2, cBd (2 ^ (n + 3)), evalEqDep 0] with s h2 hn ht
  set N := (n + 4) * C₀ + 20 with hN
  have hJA : 0 < s.J := by linarith
  have hJEqVolume : 1 ≤ s.J ^ N := one_le_pow₀ (by linarith)
  have hlowAux : s.J ^ N ≤ s.algMap n C₀ := Nat.le_ceil _
  have hupAux : (s.algMap n C₀ : ℝ) ≤ s.J ^ (N + 1) :=
    calc (s.algMap n C₀ : ℝ) ≤ s.J ^ N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ s.J ^ N * 2 := by linarith
      _ ≤ s.J ^ N * s.J := by gcongr
      _ = s.J ^ (N + 1) := (pow_succ _ _).symm
  refine ⟨?_, ?_, le_trans ?_ hlowAux⟩
  · calc 20 * s.t ≤ (N : ℝ) * s.t := by gcongr; exact_mod_cast Nat.le_add_left _ _
      _ = Real.log (s.J ^ N) := (Real.log_pow _ _).symm
      _ ≤ s.logSubIff n C₀ := Real.log_le_log (by positivity) hlowAux
  · calc s.logSubIff n C₀ ≤ Real.log (s.J ^ (N + 1)) := Real.log_le_log (by linarith) hupAux
      _ = ((n + 4) * C₀ + 21) * s.t := by rw [Real.log_pow, hN, Sc.t]; push_cast; ring
  · have hC : (2 : ℝ) ^ (n + 3) ≤ s.J ^ C₀ := hn.trans (le_self_pow₀ (by linarith) (by omega))
    calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by ring
      _ ≤ s.J ^ C₀ * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by gcongr
      _ = s.J ^ N := by rw [hN]; ring
theorem existsAtTopLog {p : Sc → Prop} (h : ∀ᶠ s in subIff2, p s) : ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ᶠ J : ℝ in atTop,
    ∀ l : ℝ, Real.log J ^ b / 2 ≤ l → l ≤ Real.log J ^ b → p ⟨J, l⟩ := by
  obtain ⟨C, hC⟩ := iffIffSr.1 h
  refine ⟨C + 1, fun b hb => ?_⟩
  have finsuppSingle_53 : ∀ᶠ J : ℝ in atTop, Real.log J ^ (b * C) ≤ J := by
    filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := b * C)).eventuallyLE, eventually_ge_atTop 0] with J hJA h0
    simpa [abs_of_nonneg h0] using (le_abs_self _).trans hJA
  filter_upwards [finsuppSingle_53, Real.tendsto_log_atTop.eventually_ge_atTop (C : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with J hJA hMulEqMulLeMulOfNonnegRight h2 l hl hl'
  have hpowA : Real.log J ^ C ≤ l :=
    calc Real.log J ^ C = Real.log J ^ C * 2 / 2 := by ring
      _ ≤ Real.log J ^ C * Real.log J / 2 := by gcongr
      _ ≤ Real.log J ^ b / 2 := by rw [← pow_succ]; gcongr; linarith
      _ ≤ l := hl
  refine hC _ ⟨hMulEqMulLeMulOfNonnegRight, hpowA, ?_⟩
  calc l ^ C ≤ (Real.log J ^ b) ^ C := pow_le_pow_left₀ (le_trans (by positivity) hpowA) hl' C
    _ ≤ J := by rwa [← pow_mul]
namespace EvalGtNcard
variable {C₀ : ℕ} {J ε ε' : ℝ} {Q Q' : sm12 C₀ J → Prop}
end EvalGtNcard
theorem powBd30 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, s.J ^ 9 ≤ instProperSpaceMat C₀ s.J := by
  filter_upwards [cBd (361 ^ 2)] with s hJA
  have h1 : 1 ≤ s.J := le_trans (by norm_num) hJA
  have hx : 1 ≤ s.J ^ C₀ := one_le_pow₀ h1
  set m := ⌊s.J ^ C₀⌋₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hlt : s.J ^ C₀ < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ s.J ^ C₀ := Nat.floor_le (by positivity)
  have hsub : UFRep.iocFilter m ⊆ (Finset.Icc ⌈s.J ^ C₀⌉₊ ⌊2 * s.J ^ C₀⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hq1Aux, hq2Aux⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast hq1Aux)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast hq2Aux
    linarith
  have hTendstoEqBy : s.J ^ 10 ≤ 2 * m := by linarith [pow_le_pow_right₀ h1 h]
  exact (UFRep.powLeFilter hJA hTendstoEqBy).trans (by exact_mod_cast Finset.card_le_card hsub)
theorem valPos13 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, 0 < instProperSpaceMat C₀ s.J := by
  filter_upwards [powBd30 h, cBd 1] with s hs h1
  exact_mod_cast (one_pos.trans_le (one_le_pow₀ h1)).trans_le hs
end APF.ResGeo
end
end
/- P.M27720 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
variable {ι : Type} [Fintype ι]
def mulExpect (f : ι → ℝ) : ℝ := √(𝔼 i, f i ^ 2)
theorem valueNonneg_81 (f : ι → ℝ) : 0 ≤ mulExpect f := Real.sqrt_nonneg _
theorem powEq_94 (f : ι → ℝ) : mulExpect f ^ 2 = 𝔼 i, f i ^ 2 :=
  Real.sq_sqrt (Finset.expect_nonneg fun _ _ => sq_nonneg _)
theorem aBound_2 {f : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : (𝔼 i, f i ^ 2) ≤ A ^ 2) : mulExpect f ≤ A :=
  Real.sqrt_le_iff.2 ⟨hA, h⟩
theorem sqrtLeSqrtExpectLeExpectLe {f g : ι → ℝ} (h₀ : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : mulExpect f ≤ mulExpect g :=
  Real.sqrt_le_sqrt (Finset.expect_le_expect fun i _ => pow_le_pow_left₀ (h₀ i) (h i) 2)
theorem cEq_9 [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) : mulExpect (fun _ : ι => c) = c := by
  rw [mulExpect, Fintype.expect_const, Real.sqrt_sq hc]
theorem mulEq_335 {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) : mulExpect (fun i => c * f i) = c * mulExpect f := by
  simp only [mulExpect, mul_pow, ← Finset.mul_expect]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
theorem addBound_235 (f g : ι → ℝ) : mulExpect (fun i => f i + g i) ≤ mulExpect f + mulExpect g := by
  refine aBound_2 (add_nonneg (valueNonneg_81 f) (valueNonneg_81 g)) ?_
  have cs : (𝔼 i, f i * g i) ≤ mulExpect f * mulExpect g := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (valueNonneg_81 f) (valueNonneg_81 g))).2
    rw [mul_pow, powEq_94, powEq_94]
    exact Finset.expect_mul_sq_le_sq_mul_sq _ f g
  simp only [add_sq, Finset.expect_add_distrib, mul_assoc, ← Finset.mul_expect, powEq_94]
  linarith
theorem addBound_106 [Nonempty ι] {f g e : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i + (c + e i)) : mulExpect f ≤ mulExpect g + (c + mulExpect e) :=
  calc mulExpect f ≤ mulExpect fun i => g i + (c + e i) := sqrtLeSqrtExpectLeExpectLe h₀ h
    _ ≤ mulExpect g + mulExpect fun i => c + e i := addBound_235 _ _
    _ ≤ mulExpect g + (mulExpect (fun _ : ι => c) + mulExpect e) := by gcongr; exact addBound_235 _ _
    _ = mulExpect g + (c + mulExpect e) := by rw [cEq_9 hc]
end APF.ResGeo.InjNat
end
end
/- P.M31764 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
section CoeffH
variable {B : Type} [Fintype B]
namespace BindD
variable (P : BindD)
def subringAux_55 (G : Set (B → ℝ)) : Set (srA B) := P.sr49 ∩ {ω | (fun β => (ω β).2) ∈ G}
def subringAux_124 (G : Set (B → ℝ)) : Set (srA B) := P.sr49 ∩ {ω | P.y ω ∈ G}
structure SrLam (j : B → ℕ) (κ : ℝ) : Prop where
  ε_pos : 0 < P.ε
  cardDepLe : 100 * (Fintype.card B + 1) * P.ε ≤ 1
  variableChangeEq : P.Δ = P.ε * P.N
  facBd : 8 ≤ P.ε * P.Δ
  cartanMatrixPosDef : 0 < P.A
  hMulBound_2 : 5 * P.N ≤ P.R
  r_pos : 0 < P.r
  hMulBound_9 : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(exCastSubmat j κ).real (P.subringAux_55 G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  hMulBound_18 : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(exCastSubmat j κ).real (P.subringAux_124 G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  tail : (exCastSubmat j κ).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  hValueNonneg_16 : 0 ≤ P.s
  completionE : ∀ β, P.s ≤ (P.A + P.Δ) / (j β + 1) - 5 * P.N - 15
  small : Real.exp (-P.s ^ 2 / (4 * κ)) * (3 * P.N) ^ Fintype.card B ≤ P.ε ^ 2 * P.Δ ^ Fintype.card B
end BindD
def CoeffEvalH (τ : B → ℝ) (c N : ℝ) : Set (B → ℝ) := {x | (∀ β, 0 ≤ x β) ∧ ∑ β, x β < N ∧ ∑ β, τ β * x β ≤ c}
def coeffCond (B : Type) [Fintype B] (N : ℝ) : Set (B → ℝ) := CoeffEvalH 0 0 N
end CoeffH
section Geometry
variable {B : Type} [Fintype B] [DecidableEq B] (p : ℕ) [Fact p.Prime]
variable {p} {j : B → ℕ}
namespace MatZeroLocus
variable {Ω : FMS.{0} (midCl p)} {κ : ℝ} (X : MatZeroLocus p Ω j κ)
def analyticAtA (P : BindD) : ℝ := RLat.rel (X.M P) (X.psIdl P)
end MatZeroLocus
structure LiftSubLiftInfCellData {M : FMS.{0} (midCl p)} {c : ℕ} (w : SubRead M j c) (s : ℕ) (η : ℝ) where
  N : FMS.{0} (midCl p)
  a : SAEndCell N j
  lift : M.Sub Unit → N.Sub Unit
  lift_inf : ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top : lift ⊤ = ⊤
  hLiftBound : ∀ S, rank S ≤ rank (lift S)
  logLePow : ∀ S, rank (lift S) ≤ (1 + η) * rank S
  liftBd : ∀ d, a.G.midFldGt {d} ≤ lift (w.G.midFldGt {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s})
  liftLePow : ∀ H : Set (B → ℕ),
    lift (w.G.midFldGt H) ≤ a.G.midFldGt {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s}
  move : ∀ ε d, (a.G.midFldGt {d}).sub3 (idealSpan a.T ε) ≤
    lift ((w.G.midFldGt {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).sub3 (w.U ε).1)
structure distLeAdd {Ω : FMS.{0} (midCl p)} {κ : ℝ} (X : MatZeroLocus p Ω j κ) (P : BindD) (D : ℕ) where
  N : FMS.{0} (midCl p)
  a : SAEndCell N j
  lift : Ω.Sub Unit → N.Sub Unit
  mono : Monotone lift
  lift_inf : ∀ S S', X.smMat5 P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  hLiftEq : ∀ S, lift (S ⊓ X.M P ⊔ X.smMat5 P) = lift S
  lift_top : lift ⊤ = ⊤
  hLiftBound : ∀ S, rank (S ⊓ X.M P) - rank (S ⊓ X.smMat5 P) ≤ rank (lift S)
  logLePow : ∀ S, rank (lift S) ≤ rank (S ⊓ X.M P) - rank (S ⊓ X.smMat5 P) + P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  top : ∀ d, a.G.π d ≠ 0 → ∀ β, comapA p j D d β ≤ P.R + P.Δ + 2
  liftBound_2 : ∀ d, a.G.midFldGt {d} ≤ lift (X.C.cell (P.srCl ∩ {ω | ∀ β, |P.y ω β - comapA p j D d β| ≤ 2}))
  liftLeComap : ∀ E, MeasurableSet E →
    lift (X.C.cell E) ≤ a.G.midFldGt {d | ∃ ω ∈ E ∩ P.srCl, ∀ β, |P.y ω β - comapA p j D d β| ≤ 2}
  move : ∀ (z : B → ℤ) (T : Finset B) d (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - comapA p j D d β) →
    (a.G.midFldGt {d}).sub3 (idealSpan a.T (WCP.wittVec2 p (midCl p) z)) ≤ lift (X.Y z (eval3 T) 0 c)
end Geometry
end APF.PPM.WittGeo
end
end
/- P.M89446 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {B : Type} [Fintype B]
theorem measurableSetAux_3 (τ : B → ℝ) (c N : ℝ) : MeasurableSet (CoeffEvalH τ c N) := by
  have h₁ : MeasurableSet {x : B → ℝ | ∀ β, 0 ≤ x β} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun β => measurableSet_le measurable_const (measurable_pi_apply β)
  have h₂ : MeasurableSet {x : B → ℝ | ∑ β, x β < N} := measurableSet_lt (by fun_prop) measurable_const
  have h₃ : MeasurableSet {x : B → ℝ | ∑ β, τ β * x β ≤ c} := measurableSet_le (by fun_prop) measurable_const
  exact h₁.inter (h₂.inter h₃)
theorem singleLeSumMemUnivMem (τ : B → ℝ) (c N : ℝ) : ∀ x ∈ CoeffEvalH τ c N, ∀ β, 0 ≤ x β ∧ x β ≤ N := fun _ hx β =>
  ⟨hx.1 β, (Finset.single_le_sum (fun β _ => hx.1 β) (Finset.mem_univ β)).trans hx.2.1.le⟩
theorem volumeNeTop (τ : B → ℝ) (c N : ℝ) : volume (CoeffEvalH τ c N) ≠ ⊤ := by
  have h : CoeffEvalH τ c N ⊆ Set.Icc 0 fun _ => N := fun x hx =>
    ⟨fun β => (singleLeSumMemUnivMem τ c N x hx β).1, fun β => (singleLeSumMemUnivMem τ c N x hx β).2⟩
  exact ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono h)
theorem volumeBound {τ : B → ℝ} {c c' N N' : ℝ} (hc : c ≤ c') (hN : N ≤ N') :
    volume.real (CoeffEvalH τ c N) ≤ volume.real (CoeffEvalH τ c' N') :=
  measureReal_mono (fun _ hx => ⟨hx.1, hx.2.1.trans_le hN, hx.2.2.trans hc⟩) (volumeNeTop τ c' N')
theorem cardLeVolume {N : ℝ} (hN : 0 < N) : (N / Fintype.card B) ^ Fintype.card B ≤ volume.real (coeffCond B N) := by
  have prodMulDistribHprod : volume.real (Set.univ.pi fun _ : B => Set.Ico (0 : ℝ) (N / Fintype.card B)) =
      (N / Fintype.card B) ^ Fintype.card B := by
    rw [measureReal_def, Real.volume_pi_Ico_toReal (a := fun _ => 0) fun _ => by positivity]
    simp only [sub_zero, Finset.prod_const, Finset.card_univ]
  rw [← prodMulDistribHprod]
  refine measureReal_mono (fun x hx => ⟨fun β => (hx β trivial).1, ?_, by simp⟩) (volumeNeTop _ _ _)
  rcases isEmpty_or_nonempty B with hB | hB
  · simpa using hN
  · have hb : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc ∑ β, x β < ∑ _β : B, N / Fintype.card B :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun β _ => (hx β trivial).2
      _ = N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
theorem volumePos {N : ℝ} (hN : 0 < N) : 0 < volume.real (coeffCond B N) := by
  refine lt_of_lt_of_le ?_ (cardLeVolume hN)
  rcases Nat.eq_zero_or_pos (Fintype.card B) with h | h
  · simp [h]
  · positivity
private theorem volumeBound_5 {τ : B → ℝ} {c c' N N' t : ℝ} (β : B) (ht : 0 ≤ t) (hN₀ : 0 ≤ N')
    (hc : c' ≤ c + τ β * t) (hN : N' ≤ N + t) :
    volume.real (CoeffEvalH τ c' N') ≤ volume.real (CoeffEvalH τ c N) + t * N' ^ (Fintype.card B - 1) := by
  classical
  let e : B → ℝ := Pi.single β (-t)
  let signE : Set (B → ℝ) := (fun x => x + e) ⁻¹' CoeffEvalH τ c N
  let thin : Set (B → ℝ) := Set.Icc 0 (Function.update (fun _ => N') β t)
  have hfarAux : volume signE = volume (CoeffEvalH τ c N) := measure_preimage_add_right _ _ _
  have consValFinOne : volume.real thin = t * N' ^ (Fintype.card B - 1) := by
    have hle : (0 : B → ℝ) ≤ Function.update (fun _ => N') β t := le_update_iff.mpr ⟨ht, fun _ _ => hN₀⟩
    rw [measureReal_def, Real.volume_Icc_pi_toReal hle]
    simp [Finset.prod_update_of_mem (Finset.mem_univ β), Finset.card_sdiff]
  have hsub : CoeffEvalH τ c' N' ⊆ signE ∪ thin := by
    intro x hx
    rcases le_total (x β) t with h | h
    · exact Or.inr ⟨hx.1, le_update_iff.mpr ⟨h, fun γ _ => (singleLeSumMemUnivMem τ c' N' x hx γ).2⟩⟩
    · refine Or.inl ⟨fun γ => ?_, ?_, ?_⟩
      · by_cases hγ : γ = β
        · subst hγ
          simpa [e] using h
        · simpa [e, hγ] using hx.1 γ
      · have h₁ : ∑ γ, (x + e) γ = ∑ γ, x γ - t := by
          simp [e, Finset.sum_add_distrib, sub_eq_add_neg]
        have := hx.2.1
        rw [h₁]
        linarith
      · have h₁ : ∑ γ, τ γ * (x + e) γ = ∑ γ, τ γ * x γ - τ β * t := by
          simp [e, mul_add, Finset.sum_add_distrib, sub_eq_add_neg, Pi.single_apply]
        have := hx.2.2
        rw [h₁]
        linarith
  have hfin : volume (signE ∪ thin) ≠ ⊤ :=
    measure_union_ne_top (hfarAux ▸ volumeNeTop τ c N) isCompact_Icc.measure_ne_top
  calc volume.real (CoeffEvalH τ c' N') ≤ volume.real (signE ∪ thin) := measureReal_mono hsub hfin
    _ ≤ volume.real signE + volume.real thin := measureReal_union_le _ _
    _ = _ := by rw [consValFinOne, measureReal_def, hfarAux, measureReal_def]
private theorem cardBound_179 [Nonempty B] {N s : ℝ} (hN : 0 < N) (hs : 0 ≤ s) (hsN : s ≤ N) :
    2 * s * (N + s) ^ (Fintype.card B - 1) ≤
      (2 * Fintype.card B) ^ Fintype.card B * (s / N) * volume.real (coeffCond B N) := by
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card B = b + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  have hvAux := cardLeVolume (B := B) hN
  have hb₀ : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc 2 * s * (N + s) ^ (Fintype.card B - 1) ≤ 2 * s * (2 * N) ^ (Fintype.card B - 1) := by
        gcongr
        linarith
    _ = s / N * (2 * N) ^ Fintype.card B := by
        rw [hb, Nat.add_sub_cancel, pow_succ]
        field_simp
    _ = (2 * Fintype.card B) ^ Fintype.card B * (s / N) * (N / Fintype.card B) ^ Fintype.card B := by
        rw [mul_right_comm, ← mul_pow, mul_comm (s / N)]
        congr 2
        field_simp
    _ ≤ _ := by gcongr
theorem volumeBound_2 (B : Type) [Fintype B] : ∃ C : ℝ, 0 ≤ C ∧ ∀ N s : ℝ, 0 < N → 0 ≤ s → s ≤ N →
    volume.real (coeffCond B (N + s)) ≤ (1 + C * (s / N)) * volume.real (coeffCond B N) ∧
    ∀ (τ : B → ℝ) (c : ℝ), (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) → (∃ β, 1 / 2 ≤ τ β) →
      volume.real (CoeffEvalH τ (c + s) (N + s)) ≤ volume.real (CoeffEvalH τ c N) + C * (s / N) * volume.real (coeffCond B N) := by
  refine ⟨(2 * Fintype.card B) ^ Fintype.card B, by positivity, fun N s hN hs hsN => ⟨?_, ?_⟩⟩
  · rw [add_mul, one_mul]
    rcases isEmpty_or_nonempty B with hB | hB
    · have h : coeffCond B (N + s) ⊆ coeffCond B N := fun x hx => ⟨hx.1, by simpa using hN, hx.2.2⟩
      exact (measureReal_mono h (volumeNeTop _ _ _)).trans (le_add_of_nonneg_right (by positivity))
    · have h := volumeBound_5 (τ := 0) (c := 0) (c' := 0) (N := N) (N' := N + s) (t := 2 * s) hB.some
        (by positivity) (by positivity) (by simp) (by linarith)
      exact h.trans (add_le_add le_rfl (cardBound_179 hN hs hsN))
  · rintro τ c - ⟨β, hβ⟩
    have : Nonempty B := ⟨β⟩
    have h := volumeBound_5 (τ := τ) (c := c) (c' := c + s) (N := N) (N' := N + s) (t := 2 * s) β
      (by positivity) (by positivity) (by nlinarith) (by linarith)
    exact h.trans (add_le_add le_rfl (cardBound_179 hN hs hsN))
private theorem ncardLeCard2 {σ : Type} [Fintype σ] (n : ℕ) : {a : σ →₀ ℕ | ∀ v, a v ≤ n}.Finite := by
  have h : {f : σ → ℕ | ∀ v, f v ≤ n}.Finite := Set.Finite.pi' fun _ => Set.finite_Iic n
  exact h.preimage DFunLike.coe_injective.injOn
def pts (w τ : B → ℝ) (c N : ℝ) : Set (B →₀ ℕ) := {a | (fun β => a β / w β) ∈ CoeffEvalH τ c N}
theorem pts_2 {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) (τ : B → ℝ) (c N : ℝ) : (pts w τ c N).Finite := by
  obtain ⟨n, hn⟩ := Finite.exists_le fun β => ⌈N * w β⌉₊
  refine (ncardLeCard2 n).subset fun a ha β => le_trans ?_ (hn β)
  have h : (a β : ℝ) / w β ≤ N := (singleLeSumMemUnivMem τ c N _ ha β).2
  rw [div_le_iff₀ (one_pos.trans_le (hw β))] at h
  exact_mod_cast h.trans (Nat.le_ceil _)
private def box (w : B → ℝ) (a : B →₀ ℕ) : Set (B → ℝ) :=
  Set.univ.pi fun β => Set.Ico (a β / w β) ((a β + 1) / w β)
omit [Fintype B] in
private theorem piGtIcc {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) {a : B →₀ ℕ} {x : B → ℝ} :
    x ∈ box w a ↔ ∀ β, (a β : ℝ) ≤ x β * w β ∧ x β * w β < a β + 1 := by
  refine Set.mem_univ_pi.trans (forall_congr' fun β => ?_)
  rw [Set.mem_Ico, div_le_iff₀ (one_pos.trans_le (hw β)), lt_div_iff₀ (one_pos.trans_le (hw β))]
private theorem volumeEqOne_2 {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) (a : B →₀ ℕ) : (∏ β, w β) * volume.real (box w a) = 1 := by
  have hw₀ : ∀ β, 0 < w β := fun β => one_pos.trans_le (hw β)
  have hle : (fun β => (a β : ℝ) / w β) ≤ fun β => (a β + 1) / w β := fun β =>
    div_le_div_of_nonneg_right (by linarith) (hw₀ β).le
  rw [measureReal_def, box, Real.volume_pi_Ico_toReal hle, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun β _ => ?_
  have := (hw₀ β).ne'
  field_simp
  ring
private theorem volumeNeTop_2 (w : B → ℝ) (a : B →₀ ℕ) : volume (box w a) ≠ ⊤ := by
  rw [box, Real.volume_pi_Ico]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
private theorem volumeEqCard {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) (S : Finset (B →₀ ℕ)) :
    (∏ β, w β) * volume.real (⋃ a ∈ S, box w a) = S.card := by
  have hdisj : (S : Set (B →₀ ℕ)).PairwiseDisjoint (box w) := by
    intro a _ a' _ hNeA
    refine Set.disjoint_left.mpr fun x hx hx' => hNeA (Finsupp.ext fun β => ?_)
    obtain ⟨h₁, h₂⟩ := (piGtIcc hw).mp hx β
    obtain ⟨h₃, h₄⟩ := (piGtIcc hw).mp hx' β
    have h₅ : a β < a' β + 1 := by exact_mod_cast h₁.trans_lt h₄
    have h₆ : a' β < a β + 1 := by exact_mod_cast h₃.trans_lt h₂
    omega
  rw [measureReal_biUnion_finset hdisj (fun a _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    fun a _ => volumeNeTop_2 w a, Finset.mul_sum, Finset.sum_congr rfl fun a _ => volumeEqOne_2 hw a]
  simp
theorem volumeLePts {w τ : B → ℝ} (hw : ∀ β, 1 ≤ w β) (hτ : ∀ β, 0 ≤ τ β) (c N : ℝ) :
    (∏ β, w β) * volume.real (CoeffEvalH τ c N) ≤ (pts w τ c N).ncard := by
  have hw₀ : ∀ β, 0 < w β := fun β => one_pos.trans_le (hw β)
  have hfin := pts_2 hw τ c N
  rw [Set.ncard_eq_toFinset_card _ hfin, ← volumeEqCard hw]
  refine mul_le_mul_of_nonneg_left (measureReal_mono (fun x hx => ?_) ?_) (Finset.prod_nonneg fun β _ => (hw₀ β).le)
  · let a : B →₀ ℕ := Finsupp.equivFunOnFinite.symm fun β => ⌊x β * w β⌋₊
    have ha : ∀ β, (a β : ℝ) ≤ x β * w β ∧ x β * w β < a β + 1 := fun β =>
      ⟨Nat.floor_le (mul_nonneg (hx.1 β) (hw₀ β).le), Nat.lt_floor_add_one _⟩
    have hle : ∀ β, (a β : ℝ) / w β ≤ x β := fun β => (div_le_iff₀ (hw₀ β)).mpr (ha β).1
    have hmem : a ∈ pts w τ c N :=
      ⟨fun β => div_nonneg (Nat.cast_nonneg _) (hw₀ β).le,
        (Finset.sum_le_sum fun β _ => hle β).trans_lt hx.2.1,
        (Finset.sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (hle β) (hτ β)).trans hx.2.2⟩
    exact Set.mem_biUnion (hfin.mem_toFinset.mpr hmem) ((piGtIcc hw).mpr ha)
  · exact (measure_biUnion_lt_top (Finset.finite_toSet _) fun a _ => (volumeNeTop_2 w a).lt_top).ne
theorem ptsLeVolume {w τ : B → ℝ} (hw : ∀ β, 1 ≤ w β) (hτ : ∀ β, 0 ≤ τ β ∧ τ β ≤ 1) (c N : ℝ) :
    ((pts w τ c N).ncard : ℝ) ≤ (∏ β, w β) * volume.real (CoeffEvalH τ (c + Fintype.card B) (N + Fintype.card B)) := by
  have hw₀ : ∀ β, 0 < w β := fun β => one_pos.trans_le (hw β)
  have hfin := pts_2 hw τ c N
  rw [Set.ncard_eq_toFinset_card _ hfin, ← volumeEqCard hw]
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_ (volumeNeTop _ _ _))
    (Finset.prod_nonneg fun β _ => (hw₀ β).le)
  refine Set.iUnion₂_subset fun a ha x hx => ?_
  have hmem : a ∈ pts w τ c N := hfin.mem_toFinset.mp ha
  have hle : ∀ β, x β ≤ a β / w β + 1 := fun β => by
    have h₁ : x β < (a β + 1) / w β := (hx β trivial).2
    have h₂ : 1 / w β ≤ 1 := (div_le_one (hw₀ β)).mpr (hw β)
    rw [add_div] at h₁
    linarith
  refine ⟨fun β => (hmem.1 β).trans (hx β trivial).1, ?_, ?_⟩
  · calc ∑ β, x β ≤ ∑ β, (a β / w β + 1) := Finset.sum_le_sum fun β _ => hle β
      _ = ∑ β, a β / w β + Fintype.card B := by simp [Finset.sum_add_distrib]
      _ < N + Fintype.card B := add_lt_add_of_lt_of_le hmem.2.1 le_rfl
  · calc ∑ β, τ β * x β ≤ ∑ β, (τ β * (a β / w β) + 1) := Finset.sum_le_sum fun β _ => by
          have h₁ := mul_le_mul_of_nonneg_left (hle β) (hτ β).1
          have h₂ := (hτ β).2
          linarith
      _ = ∑ β, τ β * (a β / w β) + Fintype.card B := by simp [Finset.sum_add_distrib]
      _ ≤ c + Fintype.card B := add_le_add hmem.2.2 le_rfl
end APF.PPM.WittGeo
end
end
/- P.M32309 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.IntgGeLe
theorem measureEq_40 {ι : Type} [Fintype ι] {E : Type} [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ]
    (f : ι → E → ℝ) (h₀ : ∀ i x, 0 ≤ f i x) (hf : ∀ i, Integrable (f i) μ) :
    (Measure.pi fun i => μ.withDensity fun x => ENNReal.ofReal (f i x)) =
      (Measure.pi fun _ : ι => μ).withDensity fun ω => ENNReal.ofReal (∏ i, f i (ω i)) := by
  have : ∀ i, IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (f i x)) := fun i =>
    isFiniteMeasure_withDensity_ofReal (hf i).2
  refine Measure.pi_eq fun s hs => ?_
  have hint : Integrable (fun ω : ι → E => ∏ i, f i (ω i)) (Measure.pi fun i => μ.restrict (s i)) :=
    Integrable.fintype_prod fun i => (hf i).restrict
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun ω => Finset.prod_nonneg fun i _ => h₀ i _),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (h₀ i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ofReal_integral_eq_lintegral_ofReal (hf i).restrict (.of_forall (h₀ i))]
variable {B : Type} [Fintype B]
def gaussianPDFRealToNNReal (i : ℕ) (κ : ℝ) (u : ℝ × ℝ) : ℝ :=
  gaussianPDFReal 0 ((i + 1) * κ).toNNReal u.1 * gaussianPDFReal 0 ((i + 1) * κ).toNNReal u.2
def charpolyE (j : B → ℕ) (κ : ℝ) (ω : srA B) : ℝ := ∏ β, gaussianPDFRealToNNReal (j β) κ (ω β)
theorem volumeEq_2 (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) :
    exCastSubmat j κ = (volume : Measure (srA B)).withDensity fun ω => ENNReal.ofReal (charpolyE j κ ω) := by
  have hNeA : ∀ i : ℕ, ((i + 1) * κ).toNNReal ≠ 0 := fun i => (Real.toNNReal_pos.2 (addPos9 i hκ)).ne'
  have h₁ : ∀ i : ℕ, (gaussianReal 0 ((i + 1) * κ).toNNReal).prod (gaussianReal 0 ((i + 1) * κ).toNNReal) =
      (volume : Measure (ℝ × ℝ)).withDensity fun u => ENNReal.ofReal (gaussianPDFRealToNNReal i κ u) := fun i => by
    rw [gaussianReal_of_var_ne_zero _ (hNeA i),
      prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _), Measure.volume_eq_prod]
    congr 1
    funext u
    rw [gaussianPDFRealToNNReal, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    rfl
  unfold exCastSubmat
  simp only [h₁]
  refine measureEq_40 volume (fun β => gaussianPDFRealToNNReal (j β) κ)
    (fun β u => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)) fun β => ?_
  exact (integrable_gaussianPDFReal _ _).mul_prod (integrable_gaussianPDFReal _ _)
theorem expEq_67 (i : ℕ) {κ : ℝ} (hκ : 0 < κ) (u : ℝ × ℝ) :
    gaussianPDFRealToNNReal i κ u = (2 * Real.pi * ((i + 1) * κ))⁻¹ * Real.exp (-(u.1 ^ 2 + u.2 ^ 2) / (2 * ((i + 1) * κ))) := by
  have hvAux := addPos9 i hκ
  have hpos : 0 ≤ 2 * Real.pi * ((i + 1) * κ) := by positivity
  simp only [gaussianPDFRealToNNReal, gaussianPDFReal, Real.coe_toNNReal _ hvAux.le, sub_zero]
  rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt hpos, ← Real.exp_add]
  congr 2
  ring
theorem valuePos_56 (i : ℕ) {κ : ℝ} (hκ : 0 < κ) (u : ℝ × ℝ) : 0 < gaussianPDFRealToNNReal i κ u := by
  rw [expEq_67 i hκ]
  positivity
theorem powEq_89 (i : ℕ) {σ : ℝ} (hσ : 0 < σ) (A : ℝ) :
    gaussianPDFRealToNNReal i (σ ^ 2) (A * σ, 0) = gaussianPDFRealToNNReal i 1 (A, 0) / σ ^ 2 := by
  rw [expEq_67 i (by positivity), expEq_67 i one_pos]
  have h : -((A * σ) ^ 2 + (0 : ℝ) ^ 2) / (2 * ((i + 1) * σ ^ 2)) = -(A ^ 2 + (0 : ℝ) ^ 2) / (2 * ((i + 1) * 1)) := by
    field_simp
    ring
  simp only [h]
  field_simp
theorem mulEqExp_2 (i : ℕ) {κ ε A N : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hε' : ε ≤ 1 / 100) (hA : 0 ≤ A)
    (hAN : A * N = ε * κ) (hN : N ^ 2 ≤ ε ^ 2 * κ) {u : ℝ × ℝ} (h₁ : |u.1 - A| ≤ 4 * N) (h₂ : |u.2| ≤ 4 * N) :
    ∃ t, |t| ≤ 5 * ε ∧ gaussianPDFRealToNNReal i κ u = gaussianPDFRealToNNReal i κ (A, 0) * Real.exp t := by
  have hvAux := addPos9 i hκ
  refine ⟨-(u.1 ^ 2 - A ^ 2 + u.2 ^ 2) / (2 * ((i + 1) * κ)), ?_, ?_⟩
  · have hN₀ : 0 ≤ 4 * N := (abs_nonneg _).trans h₁
    have e₁ : (u.1 - A) ^ 2 ≤ (4 * N) ^ 2 := sq_le_sq' (abs_le.1 h₁).1 (abs_le.1 h₁).2
    have e₂ : u.2 ^ 2 ≤ (4 * N) ^ 2 := sq_le_sq' (abs_le.1 h₂).1 (abs_le.1 h₂).2
    have e₃ : A * (u.1 - A) ≤ A * (4 * N) := mul_le_mul_of_nonneg_left (abs_le.1 h₁).2 hA
    have e₄ : A * -(4 * N) ≤ A * (u.1 - A) := mul_le_mul_of_nonneg_left (abs_le.1 h₁).1 hA
    have e₅ : ε ^ 2 * κ ≤ 1 / 100 * (ε * κ) := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_right hε' (by positivity)
    have e₆ : ε * κ ≤ ε * ((i + 1) * κ) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hκ.le (by simp)) hε.le
    have e₇ : 0 < ε * κ := by positivity
    rw [abs_div, abs_neg, abs_of_pos (mul_pos two_pos hvAux), div_le_iff₀ (mul_pos two_pos hvAux), abs_le]
    constructor
    · nlinarith [sq_nonneg (u.1 - A), sq_nonneg u.2]
    · nlinarith
  · rw [expEq_67 i hκ, expEq_67 i hκ, mul_assoc _ _ (Real.exp _), ← Real.exp_add]
    congr 2
    simp only
    ring
theorem charpolyEqCard (j : B → ℕ) {κ ε A N : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) (hA : 0 ≤ A) (hAN : A * N = ε * κ) (hN : N ^ 2 ≤ ε ^ 2 * κ)
    {ω : srA B} (h : ∀ β, |(ω β).1 - A| ≤ 4 * N ∧ |(ω β).2| ≤ 4 * N) :
    |charpolyE j κ ω - charpolyE j κ fun _ => (A, 0)| ≤ 10 * Fintype.card B * ε * charpolyE j κ fun _ => (A, 0) := by
  have hb : (0 : ℝ) ≤ Fintype.card B * ε := by positivity
  choose t ht hd using fun β => mulEqExp_2 (j β) hκ hε (by nlinarith) hA hAN hN (h β).1 (h β).2
  have hsum : |∑ β, t β| ≤ Fintype.card B * (5 * ε) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun β _ => ht β
  have hpos : 0 < charpolyE j κ fun _ => (A, 0) := Finset.prod_pos fun β _ => valuePos_56 _ hκ _
  have heq : charpolyE j κ ω = (charpolyE j κ fun _ => (A, 0)) * Real.exp (∑ β, t β) := by
    simp only [charpolyE, hd, Finset.prod_mul_distrib, Real.exp_sum]
  have hexpAux := Real.abs_exp_sub_one_le (x := ∑ β, t β) (by nlinarith)
  rw [heq, ← mul_sub_one, abs_mul, abs_of_pos hpos, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) hpos.le
theorem depLeCard (j : B → ℕ) {κ ϱ η : ℝ} (hκ : 0 < κ) {S : Set (srA B)} (hS : MeasurableSet S)
    (hfin : volume S ≠ ⊤) (h : ∀ ω ∈ S, |charpolyE j κ ω - ϱ| ≤ η) :
    |(exCastSubmat j κ).real S - ϱ * volume.real S| ≤ η * volume.real S := by
  have hmeas : Measurable (charpolyE j κ) := by
    unfold charpolyE gaussianPDFRealToNNReal
    fun_prop
  have h₀ : ∀ ω, 0 ≤ charpolyE j κ ω := fun ω => Finset.prod_nonneg fun β _ => (valuePos_56 _ hκ _).le
  have hc : ∀ c : ℝ, IntegrableOn (fun _ => c) S volume := fun c => integrableOn_const hfin
  have hint : IntegrableOn (charpolyE j κ) S volume :=
    Measure.integrableOn_of_bounded (M := η + |ϱ|) hfin hmeas.aestronglyMeasurable
      ((ae_restrict_iff' hS).2 (.of_forall fun ω hω => by
        have := abs_sub_abs_le_abs_sub (charpolyE j κ ω) ϱ
        have := h ω hω
        rw [Real.norm_eq_abs]
        linarith))
  have hRealEqTrue : (exCastSubmat j κ).real S = ∫ ω in S, charpolyE j κ ω := by
    rw [volumeEq_2 j hκ, Measure.real, withDensity_apply _ hS,
      ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall h₀), ENNReal.toReal_ofReal (integral_nonneg h₀)]
  have hsub : ∫ ω in S, (charpolyE j κ ω - ϱ) = (exCastSubmat j κ).real S - ϱ * volume.real S := by
    rw [integral_sub hint (hc ϱ), hRealEqTrue, setIntegral_const, smul_eq_mul, mul_comm]
  rw [← hsub]
  exact norm_setIntegral_le_of_norm_le_const (f := fun ω => charpolyE j κ ω - ϱ) hfin.lt_top h
end APF.PPM.WittGeo.IntgGeLe
end
end
/- P.M59107 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {B : Type} [Fintype B]
namespace BindD
variable (P : BindD)
theorem measurableSetSubring_6 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.subringAux_55 G) :=
  P.msSetSr4.inter ((by fun_prop : Measurable fun (ω : srA B) β => (ω β).2) h)
theorem measurableSetSubring_5 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.subringAux_124 G) :=
  P.msSetSr4.inter (P.msSr h)
private theorem volumeEqENNReal_10 (hΔ : 0 ≤ P.Δ) {g : ℝ × ℝ → ℝ}
    (hg : MeasurePreserving (fun u : ℝ × ℝ => (u.1 + u.2, g u)) volume volume)
    {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.sr49 ∩ {ω : srA B | (fun β => g (ω β)) ∈ G}) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  have hmp := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ B).comp
    (measurePreserving_pi (fun _ : B => volume) (fun _ : B => volume) fun _ => hg)
  have prodMulDistribHprod : MeasurableSet (Set.univ.pi fun _ : B => Set.Ico P.A (P.A + P.Δ)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hvol := hmp.measure_preimage (prodMulDistribHprod.prod h).nullMeasurableSet
  rw [Measure.volume_eq_prod (B → ℝ), Measure.prod_prod, Real.volume_pi_Ico] at hvol
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow hΔ] at hvol
  rw [← hvol]
  congr 1
  ext ω
  simp [sr49, morGt, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
theorem volumeEqENNReal_2 (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.subringAux_55 G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G :=
  P.volumeEqENNReal_10 hΔ (g := Prod.snd) (measurePreserving_add_prod volume volume) h
theorem volumeEqENNReal_5 (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.subringAux_124 G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  refine P.volumeEqENNReal_10 hΔ (g := fun u => P.A + P.Δ - u.1) ?_ h
  have h₁ : MeasurePreserving (fun u : ℝ × ℝ => (u.1, u.1 + u.2)) volume volume :=
    measurePreserving_prod_add volume volume
  have h₂ : MeasurePreserving (Prod.map (id : ℝ → ℝ) fun t : ℝ => P.A + P.Δ - t) volume volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume _)
  exact h₂.comp ((Measure.measurePreserving_swap).comp h₁)
private theorem flat (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
    (hε' : 100 * (Fintype.card B + 1) * P.ε ≤ 1) (hA : 0 ≤ P.A) (hΔ : 0 ≤ P.Δ) (hAN : P.A * P.N = P.ε * κ)
    (hN : P.N ^ 2 ≤ P.ε ^ 2 * κ) (hr : P.r = (IntgGeLe.charpolyE j κ fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B)
    {G : Set (B → ℝ)} (hG : ∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) {S : Set (srA B)} (hS : MeasurableSet S)
    (hvol : volume S = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G)
    (prodMulDistribHprod : ∀ ω ∈ S, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) :
    |(exCastSubmat j κ).real S - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G) := by
  have hFiniteRangeEq : volume G ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_Icc (a := 0) (b := fun _ => 4 * P.N)).measure_ne_top
      (measure_mono fun x hx => ⟨fun β => (hG x hx β).1, fun β => (hG x hx β).2⟩)
  have hfin : volume S ≠ ⊤ := hvol ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFiniteRangeEq
  have hRealEqTrue : volume.real S = P.Δ ^ Fintype.card B * volume.real G := by
    rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hΔ _), Measure.real]
  have h := IntgGeLe.depLeCard j hκ hS hfin fun ω hω => IntgGeLe.charpolyEqCard j hκ hε hε' hA hAN hN (prodMulDistribHprod ω hω)
  rw [hRealEqTrue] at h
  simpa only [hr, mul_assoc] using h
end BindD
private theorem oneLeExp_6 (b : ℕ) {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ 20 * n ≤ A ∧ Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have h₁ : Tendsto (fun A : ℝ => (A / (4 * n)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_id.atTop_div_const (by positivity))
  have h₂ : Tendsto (fun A : ℝ => Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b) atTop (𝓝 (0 * 3 ^ b)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp h₁).mul_const _
  rw [zero_mul] at h₂
  exact ((eventually_ge_atTop 1).and ((eventually_ge_atTop (20 * n)).and
    (h₂.eventually (eventually_le_nhds (by positivity))))).exists
private theorem powPos_11 (m a : ℝ) {c : ℝ} (hc : 0 < c) : ∃ ρ : ℝ, 0 < ρ ∧ a ≤ ρ ∧ m / ρ ^ 2 ≤ c := by
  have h : Tendsto (fun ρ : ℝ => m / ρ ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  exact ((eventually_gt_atTop 0).and ((eventually_ge_atTop a).and (h.eventually (eventually_le_nhds hc)))).exists
private theorem charpolyEqEq (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (IntgGeLe.charpolyE j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B * σ ^ Fintype.card B =
      (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [IntgGeLe.charpolyE, IntgGeLe.powEq_89 _ hσ, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, mul_pow]
  field_simp
  ring
theorem volumeEq (j : B → ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) :
    ∃ A ρ v₀ σ₀ : ℝ, 0 < A ∧ 0 < v₀ ∧ ∀ σ, σ₀ ≤ σ → ∃ P : BindD, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧
      P.ε = ε ∧ P.SrLam j (σ ^ 2) ∧ v₀ ≤ P.r * volume.real (coeffCond B P.N) := by
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  obtain ⟨n, hn, hjn⟩ : ∃ n : ℝ, 0 < n ∧ ∀ β, (j β : ℝ) + 1 ≤ n :=
    ⟨(Finset.univ.sup j : ℕ) + 1, by positivity, fun β =>
      (add_le_add_left) (Nat.cast_le.2 (Finset.le_sup (Finset.mem_univ β))) 1⟩
  obtain ⟨A, hA₁, hAn, finsuppSingle_53⟩ := oneLeExp_6 b hn hε
  have hA : 0 < A := one_pos.trans_le hA₁
  set ν := ε / A with hν
  have hDivPos3 : 0 < ν := by positivity
  have hDivLeSelfEq_2 : ν ≤ ε := div_le_self hε.le hA₁
  have hMulEqMulDivCancel : A * ν = ε := by rw [hν]; field_simp
  set c := (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hc₀ : 0 < c := mul_pos (Finset.prod_pos fun β _ => IntgGeLe.valuePos_56 _ one_pos _) (by positivity)
  obtain ⟨ρ, hρ, htailAux_3, htail⟩ := powPos_11 (∑ β, ((j β : ℝ) + 1)) (5 * ν)
    (c := ε ^ 2 * (c * (ε * ν) ^ b)) (by positivity)
  have hv₀ : 0 < (ν / b) ^ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · simp [h]
    · positivity
  refine ⟨A, ρ, c * (ν / b) ^ b, max 3 (8 / (ε * (ε * ν))), hA, mul_pos hc₀ hv₀, fun σ hValGt => ?_⟩
  have hLeMaxLeftEq_16 : 3 ≤ σ := (le_max_left _ _).trans hValGt
  have hσ : 0 < σ := by linarith
  have hbig : 8 ≤ σ * (ε * (ε * ν)) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hValGt)
  let P : BindD :=
    { A := A * σ, N := ν * σ, Δ := ε * (ν * σ), R := ρ * σ, ε := ε, s := A * σ / (2 * n)
      r := (IntgGeLe.charpolyE j (σ ^ 2) fun _ => (A * σ, 0)) * (ε * (ν * σ)) ^ b }
  have hr : P.r * σ ^ b = c := by simpa only [P, hc, hb, mul_assoc] using charpolyEqEq j A (ε * ν) hσ
  have hr₀ : 0 < P.r := (mul_pos_iff_of_pos_right (pow_pos hσ b)).1 (hr ▸ hc₀)
  have hN : 0 < P.N := mul_pos hDivPos3 hσ
  have hΔ : 0 < P.Δ := mul_pos hε hN
  have hNBound_11 : P.Δ ≤ P.N := mul_le_of_le_one_left hN.le hε₁
  have hflatA := @P.flat B _ j (σ ^ 2) (by positivity) hε hε' (mul_pos hA hσ).le hΔ.le
    (show A * σ * (ν * σ) = ε * σ ^ 2 by rw [← hMulEqMulDivCancel]; ring)
    (show (ν * σ) ^ 2 ≤ ε ^ 2 * σ ^ 2 by rw [mul_pow]; gcongr) rfl
  refine ⟨P, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine
      { ε_pos := hε, cardDepLe := hε', variableChangeEq := rfl, cartanMatrixPosDef := mul_pos hA hσ
        facBd := show 8 ≤ ε * (ε * (ν * σ)) by linarith
        hMulBound_2 := show 5 * (ν * σ) ≤ ρ * σ by nlinarith
        r_pos := hr₀
        hMulBound_9 := fun G hG hG' => hflatA hG' (P.measurableSetSubring_6 hG) (P.volumeEqENNReal_2 hΔ.le hG) ?_
        hMulBound_18 := fun G hG hG' => hflatA hG' (P.measurableSetSubring_5 hG) (P.volumeEqENNReal_5 hΔ.le hG) ?_
        tail := ?_
        hValueNonneg_16 := show 0 ≤ A * σ / (2 * n) by positivity
        completionE := fun β => ?_
        small := ?_ }
    · rintro ω ⟨hvAux, hx⟩ β
      have h₁ := hvAux β
      have h₂ := hG' _ hx β
      simp only [morGt, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · rintro ω ⟨hvAux, hx⟩ β
      have h₁ := hvAux β
      have h₂ := hG' _ hx β
      simp only [morGt, BindD.y, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · refine (IntgGeLe.realLeSum j (by positivity) (mul_pos hρ hσ)).trans ?_
      have h₁ : P.r * P.Δ ^ b = c * (ε * ν) ^ b := by
        rw [← hr]
        simp only [P, mul_pow]
        ring
      rw [h₁, mul_pow, mul_div_mul_right _ _ (by positivity)]
      exact htail
    ·
      have hq : 5 * σ ≤ A * σ / (4 * n) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h₁ : A * σ / n ≤ (P.A + P.Δ) / (j β + 1) :=
        div_le_div₀ (add_pos (mul_pos hA hσ) hΔ).le (le_add_of_nonneg_right hΔ.le) (by positivity) (hjn β)
      have h₂ : P.N ≤ σ := mul_le_of_le_one_left hσ.le (hDivLeSelfEq_2.trans hε₁)
      have h₃ : A * σ / n = 4 * (A * σ / (4 * n)) := by field_simp
      have h₄ : P.s = 2 * (A * σ / (4 * n)) := by
        simp only [P]
        field_simp
        norm_num
      linarith
    · have h₁ : -P.s ^ 2 / (4 * σ ^ 2) = -(A / (4 * n)) ^ 2 := by
        simp only [P]
        field_simp
        norm_num
      rw [h₁, show P.Δ = ε * P.N from rfl, mul_pow 3, mul_pow ε, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right finsuppSingle_53 (pow_nonneg hN.le _)
  · have h₁ : c * (ν / b) ^ b = P.r * (P.N / b) ^ b := by
      rw [← hr, mul_assoc, ← mul_pow]
      congr 2
      simp only [P]
      ring
    rw [h₁]
    exact mul_le_mul_of_nonneg_left (cardLeVolume hN) hr₀.le
end APF.PPM.WittGeo
end
end
