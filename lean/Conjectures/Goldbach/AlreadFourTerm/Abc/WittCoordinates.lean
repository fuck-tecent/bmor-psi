import Conjectures.Goldbach.AlreadRationalRadical.EliminationParameterBounds
import Conjectures.Goldbach.AlreadRationalRadical.ModularDegreeReduction
import Mathlib
import Conjectures.Goldbach.AlreadFieldsDiscriminant.CAT0Ultralimits
import Conjectures.Goldbach.AlreadFieldsDiscriminant.WittCoordinateBounds
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M36453 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable (p : ℕ) {ι : Type} {dep : ι → ℕ}
section dep152
variable (K : Type) [CommRing K] (dep)
end dep152
variable [Fact p.Prime]
section maps
variable {p} (K : Type) [CommRing K]
end maps
def depAux_17 (n : ℕ) : Fin 7 → ℕ := fun l => if l = 6 then 1 else n
def elimInr_10 {n : ℕ} (v : Fin 6 × Fin n) : inrE (depAux_17 n) :=
  ⟨(v.1.castSucc, v.2), by
    have : v.1.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last v.1).ne
    simp [depAux_17, this]⟩
def elimInr_5 (n : ℕ) : inrE (depAux_17 n) := ⟨(6, 0), by simp [depAux_17]⟩
end APF.PPM.WCP
end
end
/- P.M28137 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
private theorem castPosOutLt : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
omit [Fact p.Prime] in
private theorem supp6 (ω : ι → ℝ) (a : ProjH dep) :
    idlEqP p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * natBd p v) := by
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
omit [Fact p.Prime] in
private theorem addEq_111 (ω₁ ω₂ : ι → ℝ) (a : ProjH dep) :
    idlEqP p (fun l => ω₁ l + ω₂ l) a = idlEqP p ω₁ a + idlEqP p ω₂ a := by
  simp only [supp6, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring
theorem natBd_le_one (v : inrE dep) : natBd p v ≤ 1 := by
  rw [natBd, div_le_one (pow_pos castPosOutLt _)]
  exact pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) v.2
section ring
variable {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} {Q R : psIdl K dep}
theorem smDep_mul_smDepLt (h : Q ∈ smDep p dep K ω γ) (h' : R ∈ smDep6 p dep K ω γ') : Q * R ∈ smDep6 p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := suppEqAdd ha
  exact (mLeAdd ω b c).trans_lt (add_lt_add_of_le_of_lt (depIffSupp.1 h b hb) (depIffSupp4.1 h' c hc))
variable [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι] in
private theorem depIff7 {y : Pt p ι K} : Q ∈ smDep4 dep K y ω γ ↔ algIndepEqZero dep K y Q ∈ smDep7 p dep K ω γ := Iff.rfl
theorem qMemDep_10 {y : Pt p ι K} {ω₁ ω₂ : ι → ℝ} (h₂ : ∀ l, 0 ≤ ω₂ l) (hω : ∀ l, ω l ≤ ω₁ l + ω₂ l)
    (h : Q ∈ smDep4 dep K y ω (γ + γ')) (h' : Q ∈ smDep6 p dep K ω₂ γ') : Q ∈ smDep4 dep K y ω₁ γ := by
  refine depIff7.2 (depIffSupp5.2 fun a ha => ?_)
  have h1 : γ + γ' < idlEqP p ω a := depIffSupp5.1 (depIff7.1 h) a ha
  have h2 : idlEqP p ω₂ a < γ' := depIffSupp4.1 (depMem16 h₂ y h') a ha
  have h3 : idlEqP p ω a ≤ idlEqP p ω₁ a + idlEqP p ω₂ a := (suppLeSumLe hω a).trans_eq (addEq_111 ω₁ ω₂ a)
  linarith
end ring
section field
variable {K : Type} [Field K] [Finite ι] {N : ℝ}
variable (p dep K) in
def mvPolyIffAeval (N : ℝ) (b : Submodule K (DualCarrier p dep K N)) : Submodule K (psIdl K dep) :=
  b.dualCoannihilator.map (smDep5 p dep K N).subtype
theorem depEq_12 (M : Submodule K (psIdl K dep)) : mvPolyIffAeval p dep K N (natEqPoly p dep K N M) = M ⊓ smDep5 p dep K N := by
  rw [mvPolyIffAeval, natEqPoly, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.map_comap_subtype, inf_comm]
theorem depEq_34 (a b : Submodule K (DualCarrier p dep K N)) : mvPolyIffAeval p dep K N (a ⊔ b) = mvPolyIffAeval p dep K N a ⊓ mvPolyIffAeval p dep K N b := by
  rw [mvPolyIffAeval, Submodule.dualCoannihilator_sup_eq, Submodule.map_inf _ (smDep5 p dep K N).injective_subtype]
  rfl
private theorem dualCoannihilatorEq {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (a b : Submodule K (Module.Dual K V)) :
    (a ⊓ b).dualCoannihilator = a.dualCoannihilator ⊔ b.dualCoannihilator := by
  rw [← Subspace.dualAnnihilator_inj, Submodule.dualAnnihilator_sup_eq]
  simp only [Subspace.dualCoannihilator_dualAnnihilator_eq]
theorem depEq_53 (a b : Submodule K (DualCarrier p dep K N)) : mvPolyIffAeval p dep K N (a ⊓ b) = mvPolyIffAeval p dep K N a ⊔ mvPolyIffAeval p dep K N b := by
  rw [mvPolyIffAeval, dualCoannihilatorEq, Submodule.map_sup]
  rfl
theorem depIff {a b : Submodule K (DualCarrier p dep K N)} : a ≤ b ↔ mvPolyIffAeval p dep K N b ≤ mvPolyIffAeval p dep K N a := by
  rw [mvPolyIffAeval, mvPolyIffAeval, Submodule.map_le_map_iff_of_injective (smDep5 p dep K N).injective_subtype,
    ← Subspace.dualAnnihilator_le_dualAnnihilator_iff (W := a.dualCoannihilator), Subspace.dualCoannihilator_dualAnnihilator_eq,
    Subspace.dualCoannihilator_dualAnnihilator_eq]
private theorem depAux_87 (b : Submodule K (DualCarrier p dep K N)) : Module.Finite K (mvPolyIffAeval p dep K N b) :=
  Module.Finite.map _ _
private theorem finrankEq_60 (b : Submodule K (DualCarrier p dep K N)) :
    Module.finrank K b + Module.finrank K (mvPolyIffAeval p dep K N b) = Module.finrank K (smDep5 p dep K N) := by
  rw [mvPolyIffAeval, Submodule.finrank_map_subtype_eq, Subspace.finrank_add_finrank_dualCoannihilator_eq]
theorem finrankBound_25 {a b : Submodule K (DualCarrier p dep K N)} {M : Submodule K (psIdl K dep)} (hb : M ≤ mvPolyIffAeval p dep K N b)
    (ha : Disjoint M (mvPolyIffAeval p dep K N a)) :
    Module.finrank K M + Module.finrank K b ≤ Module.finrank K ↥(a ⊔ b) := by
  have := depAux_87 b
  have := depAux_87 (a ⊔ b)
  have : Module.Finite K M := Submodule.finiteDimensional_of_le hb
  have hle : M ⊔ mvPolyIffAeval p dep K N (a ⊔ b) ≤ mvPolyIffAeval p dep K N b := sup_le hb (depIff.1 le_sup_right)
  have hdis : M ⊓ mvPolyIffAeval p dep K N (a ⊔ b) = ⊥ := (ha.mono_right (depIff.1 le_sup_left)).eq_bot
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq M (mvPolyIffAeval p dep K N (a ⊔ b))
  rw [hdis, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_mono hle
  have h3 := finrankEq_60 b
  have h4 := finrankEq_60 (a ⊔ b)
  omega
private theorem depIff_6 [DecidableEq ι] (γ : ℝ) : ∃ (w : inrE dep → ℕ) (s : ℕ),
    ∀ Q : psIdl K dep, Q ∈ smDep7 p dep K 1 γ ↔ WVD.SuppFinsupp w s Q := by
  have := Fintype.ofFinite ι
  let n := Finset.univ.sup dep
  have hn : ∀ l, dep l ≤ n := fun l => Finset.le_sup (Finset.mem_univ l)
  have honeA : valLtOne2 (Finset.univ : Finset ι) = 1 := funext fun l => ite_eq_left (Finset.mem_univ l)
  refine ⟨dep3 p n Finset.univ, (⌊γ * (p : ℝ) ^ n / p⌋ + 1).toNat, fun Q => ?_⟩
  refine forall₂_congr fun a _ => ?_
  have hw := finsuppEqPow (p := p) hn Finset.univ a
  rw [honeA] at hw
  rw [Int.toNat_le, Int.add_one_le_iff, Int.floor_lt, Int.cast_natCast, div_lt_iff₀ castPosOutLt, hw,
    mul_lt_mul_iff_left₀ (pow_pos castPosOutLt n)]
  rfl
theorem qMemDep_7 [DecidableEq ι] {y : Pt p ι K} {F Q : psIdl K dep} {γ : ℝ} (hF : ev K dep y F ≠ 0)
    (h : F * Q ∈ smDep4 dep K y 1 γ) : Q ∈ smDep4 dep K y 1 γ := by
  obtain ⟨w, s, hw⟩ := depIff_6 (p := p) (dep := dep) (K := K) γ
  rw [depIff7, hw] at h ⊢
  rw [map_mul] at h
  refine h.aAux ?_
  have hc : constantCoeff (algIndepEqZero dep K y F) = ev K dep y F := by
    rw [constantCoeff_eq, dep14, depEqOne, one_apply_eq_self]
  rwa [hc]
end field
end APF.PPM.WCP
end
end
/- P.M90144 -/
section
noncomputable section
namespace APF.PPM.WCP.XNeZeroWt
open MvPolynomial
open scoped Polynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}
omit [Fact p.Prime] [CharP K p] in
theorem mvPolyEq_32 {d : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : Pt p (Fin d) S)
    (Q : psIdl K (fun _ : Fin d => m + 1)) :
    WVD.ev K z (rename (fun v : inrE (fun _ : Fin d => m + 1) => v.1) Q) = ev K _ z Q := by
  rw [WVD.ev, aeval_rename]
  rfl
theorem elimInrIffLab {d : ℕ} {P : MvPolynomial (WVD.V d) K} (hP : P ∈ supported K {v : WVD.V d | v.2 ≤ m}) :
    ∃ Q : psIdl K (fun _ : Fin d => m + 1), rename (fun v : inrE (fun _ : Fin d => m + 1) => v.1) Q = P := by
  refine exists_rename_eq_of_vars_subset_range P _ Subtype.val_injective fun v hvAux => ?_
  have hvm : v.2 ≤ m := mem_supported.1 hP hvAux
  exact ⟨⟨v, Nat.lt_succ_of_le hvm⟩, rfl⟩
variable {k : Type} [Field k] [Algebra K k] {β : Type} {B' : β → Matrix (Fin 2) (Fin 2) (WittVector p K)}
  {μ₁ μ₂ T : ℕ}
theorem polynomialDvdArithAction_2 {P : MvPolynomial (WVD.V 2) K} (hP : WVD.elim2 B' m μ₁ μ₂ T P) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) {ε : Fin 2 → WittVector p k[X]}
    (hε : ∀ i j, Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e)) ∣ WVD.ev K (WVD.arActA (B' b) ![u ^ e * u', l] + ε) P := by
  by_cases hM : μ₂ + 2 * T * e ≤ μ₁ * e
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]; exact one_dvd _
  obtain ⟨Φ, hΦ, aevalEqEvalEval, hunit, hdvd⟩ := WVD.algebraMapMemPoly (0 : k)
  simp only [map_zero, sub_zero] at hΦ hdvd
  apply hdvd
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  have hk : ∀ x : K, algebraMap K (RatFunc k) x ∈ Φ.F 0 := fun x => by
    rw [IsScalarTower.algebraMap_apply K k[X] (RatFunc k)]; exact aevalEqEvalEval _
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k) with hφ
  set W : WittVector p k[X] →+* WittVector p (RatFunc k) := WittVector.map (φ : k[X] →+* RatFunc k) with hW
  have hWcImpl : ∀ a j, (W a).coeff j = algebraMap k[X] (RatFunc k) (a.coeff j) := fun a j => rfl
  have dependsOnAux_14 : ∀ a, WVD.AnalyticAtH Φ 0 m (W a) := fun a j _ => by rw [hWcImpl, zero_mul]; exact aevalEqEvalEval _
  have hsum : ∑ i, (![e, 0] : Fin 2 → ℕ) i = e := by simp
  have hptAux : (fun i => W ((WVD.arActA (B' b) ![u ^ e * u', l] + ε) i)) = WVD.arActA (B' b)
      (fun i => W u ^ (![e, 0] : Fin 2 → ℕ) i * ![W u', W l] i + WVD.arActA B (fun i => W (ε i)) i) := by
    rw [WVD.arAct5, WVD.arAct4, hB, WVD.arEqEval]
    funext i
    rw [Pi.add_apply, map_add, hW, WVD.wittEqAct]
    congr 2
    funext i
    fin_cases i <;> simp
  have key := WVD.MemSupportedPole.centerInv (Z := W u) (S := ![W u', W l]) (η := WVD.arActA B fun i => W (ε i)) hΦ hk hP b
    (e := ![e, 0]) (i0 := 0) he (E := e + m + 1) (fun i => by fin_cases i <;> simp) (dependsOnAux_14 u) (by rw [hWcImpl, hu])
    (fun i => by fin_cases i <;> exact dependsOnAux_14 _)
    (fun i => by
      fin_cases i
      · exact hunit _ hu'
      · exact hunit _ hl)
    (fun i => WVD.AnalyticAtH.arActA hk B (fun i j _ => ?_) i) (by rwa [hsum])
  · rw [hsum, ← hptAux] at key
    have := WVD.sfE φ (WVD.arActA (B' b) ![u ^ e * u', l] + ε) P
    rw [← this] at key
    exact key
  · obtain ⟨c, hc⟩ := hε i j
    rw [hWcImpl, hc, map_mul, map_pow]
    have h := Φ.mul (Φ.pow hΦ.mem ((e + m + 1) * p ^ j)) (aevalEqEvalEval c)
    convert h using 2
    push_cast; ring
theorem polynomialDvdArithAction [Infinite k] {Q : psIdl K (fun _ : Fin 2 => m + 1)}
    (hP : WVD.elim2 B' m μ₁ μ₂ T (rename (fun v : inrE (fun _ : Fin 2 => m + 1) => v.1) Q)) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) (I : ProjH (fun _ : Fin 2 => m + 1)) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I) ∣
      ev K _ (WVD.arActA (B' b) ![u ^ e * u', l]) (D p K I Q) := by
  set x : Pt p (Fin 2) k[X] := WVD.arActA (B' b) ![u ^ e * u', l] with hx
  set w : inrE (fun _ : Fin 2 => m + 1) → ℕ := fun v => (e + m + 1) * p ^ v.1.2 with hw
  have hwt : Finsupp.weight w I = (e + m + 1) * wt p I := by
    simp [hw, wt, Finsupp.weight_apply, Finsupp.mul_sum, mul_left_comm]
  rw [← hwt]
  have hG : ev K _ x (D p K I Q) =
      (MvPolynomial.map (ev K (fun _ : Fin 2 => m + 1) x).toRingHom (isRelBind p _ K Q)).coeff I := by
    rw [coeff_map, pderiv2]; rfl
  rw [hG]
  refine WVD.finsuppDvdCoeff w Polynomial.X_ne_zero _ _ (fun ξ => ?_) I
  set ε : Pt p (Fin 2) k[X] := fun i => WittVector.mk p fun j =>
    if h : j < m + 1 then Polynomial.X ^ ((e + m + 1) * p ^ j) * Polynomial.C (ξ ⟨(i, j), h⟩) else 0 with hε
  have hValEqValUnit : ∀ v : inrE (fun _ : Fin 2 => m + 1),
      (ε v.1.1).coeff v.1.2 = Polynomial.X ^ w v * Polynomial.C (ξ v) := fun v => by
    rw [hε, WittVector.coeff_mk, dite_eq_left v.2]
    rfl
  have hdvd := polynomialDvdArithAction_2 hP b hB he hu hu' hl (ε := ε) fun i j => by
    rw [hε, WittVector.coeff_mk]
    split_ifs
    · exact dvd_mul_right _ _
    · exact dvd_zero _
  rw [mvPolyEq_32, eval10 x ε Q (subset_refl _)] at hdvd
  rw [eval_map, eval₂_eq]
  convert hdvd using 2 with J _
  congr 1
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact Finset.prod_congr rfl fun v _ => by rw [hValEqValUnit]
end APF.PPM.WCP.XNeZeroWt
end
end
/- P.M19226 -/
section
namespace APF.PPM.WCP.VarPderivCTheory
open Polynomial
section saturation
variable {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M]
def inrBd (W : Submodule A M) : Submodule A M :=
  { carrier := {x | ∃ a : A, a ≠ 0 ∧ a • x ∈ W}
    zero_mem' := ⟨1, one_ne_zero, by simp⟩
  , add_mem' := by
      rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
      refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
      have : (a * b) • (x + y) = b • a • x + a • b • y := by
        rw [smul_add, smul_smul, smul_smul, mul_comm b a]
      rw [this]
      exact W.add_mem (W.smul_mem _ hx) (W.smul_mem _ hy)
    smul_mem' := by
      rintro c x ⟨a, ha, hx⟩
      exact ⟨a, ha, by rw [smul_comm]; exact W.smul_mem _ hx⟩ }
theorem iLeInrBound (W : Submodule A M) : W ≤ inrBd W := fun x hx => ⟨1, one_ne_zero, by simpa using hx⟩
theorem xMemInrBound {W : Submodule A M} {a : A} {x : M} (ha : a ≠ 0) (h : a • x ∈ inrBd W) : x ∈ inrBd W := by
  obtain ⟨b, hb, hx⟩ := h
  exact ⟨b * a, mul_ne_zero hb ha, by rwa [mul_smul]⟩
theorem inrBoundMembership {n : ℕ} (v : ℕ → M) (h : ¬ LinearIndependent A fun i : Fin n => v i) :
    ∃ m < n, v m ∈ inrBd (Submodule.span A (Set.range fun i : Fin m => v i)) := by
  induction n with
  | zero => exact absurd linearIndependent_empty_type h
  | succ n ih =>
    by_cases hn : LinearIndependent A fun i : Fin n => v i
    · refine ⟨n, n.lt_succ_self, ?_⟩
      by_contra hvAux
      refine h ?_
      have hs : (fun i : Fin (n + 1) => v i) = Fin.snoc (fun i : Fin n => v i) (v n) := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      rw [hs]
      refine hn.finSnoc' _ _ fun c x hx hc => ?_
      by_contra hc0
      refine hvAux ⟨c, hc0, ?_⟩
      rw [eq_neg_of_add_eq_zero_left hc]
      exact Submodule.neg_mem _ hx
    · obtain ⟨m, hm, hvAux⟩ := ih hn
      exact ⟨m, hm.trans n.lt_succ_self, hvAux⟩
theorem powMemInrBound (T : M →+ M) (hT : ∀ a : A, ∃ b : A, ∀ x, T (a • x) = a • T x + b • x) {x : M} {m : ℕ}
    (hm : T^[m] x ∈ inrBd (Submodule.span A (Set.range fun i : Fin m => T^[i] x))) (k : ℕ) :
    T^[k] x ∈ inrBd (Submodule.span A (Set.range fun i : Fin m => T^[i] x)) := by
  set W := Submodule.span A (Set.range fun i : Fin m => T^[i] x) with hW
  have hle : ∀ i ≤ m, T^[i] x ∈ inrBd W := fun i hi => by
    rcases hi.lt_or_eq with hi | rfl
    · exact iLeInrBound W (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · exact hm
  have hspanA : ∀ z ∈ W, T z ∈ inrBd W := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      have := hle (i + 1) i.2
      rwa [Function.iterate_succ_apply'] at this
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact (inrBd W).add_mem hy hz
    | smul a z hz' hz =>
      obtain ⟨b, hb⟩ := hT a
      rw [hb]
      exact (inrBd W).add_mem ((inrBd W).smul_mem _ hz) ((inrBd W).smul_mem _ (iLeInrBound W hz'))
  have hsatAux : ∀ z ∈ inrBd W, T z ∈ inrBd W := fun z hz => by
    obtain ⟨a, ha, hHouseEqBy⟩ := id hz
    obtain ⟨b, hb⟩ := hT a
    have h1 := hspanA _ hHouseEqBy
    rw [hb] at h1
    exact xMemInrBound ha ((Submodule.add_mem_iff_left _ ((inrBd W).smul_mem b hz)).1 h1)
  induction k with
  | zero => exact hle 0 m.zero_le
  | succ k ih => rw [Function.iterate_succ_apply']; exact hsatAux _ ih
theorem nLeM {m n : ℕ} {v : Fin m → M} {w : Fin n → M} (hw : LinearIndependent A w)
    (h : ∀ i, w i ∈ inrBd (Submodule.span A (Set.range v))) : n ≤ m := by
  classical
  choose a ha haw using h
  have hli : LinearIndependent A fun i => a i • w i := by
    rw [Fintype.linearIndependent_iff] at hw ⊢
    intro g hg i
    have := hw (fun i => g i * a i) (by simpa [mul_smul] using hg) i
    exact (mul_eq_zero.1 this).resolve_right (ha i)
  have h1 := linearIndependent_le_span_aux' _ hli (Set.range v) (by rintro _ ⟨i, rfl⟩; exact haw i)
  have h2 := Fintype.card_range_le v
  simp only [Fintype.card_fin] at h1 h2
  exact h1.trans (by convert h2)
end saturation
section polynomial
variable {A : Type*} [CommRing A]
structure ConstSaturation (T : A[X] →+ A[X]) : Prop where
  mul : ∀ f g, T (f * g) = f * T g + g * T f
  const : ∀ a, ∃ b, T (C a) = C b
  var : ∃ c, T X = C c
variable {T : A[X] →+ A[X]}
theorem ConstSaturation.smul (h : ConstSaturation T) (a : A) : ∃ b : A, ∀ f, T (a • f) = a • T f + b • f := by
  obtain ⟨b, hb⟩ := h.const a
  exact ⟨b, fun f => by rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, h.mul, hb, mul_comm f]⟩
theorem ConstSaturation.natDegreeLeK (h : ConstSaturation T) (k : ℕ) : (T (X ^ k)).natDegree ≤ k := by
  induction k with
  | zero =>
    obtain ⟨b, hb⟩ := h.const 1
    rw [pow_zero, ← C_1, hb, natDegree_C]
  | succ k ih =>
    obtain ⟨c, hc⟩ := h.var
    rw [pow_succ, h.mul, hc]
    refine natDegree_add_le_of_degree_le ?_ ?_
    · exact (natDegree_mul_C_le _ _).trans ((natDegree_X_pow_le k).trans k.le_succ)
    · refine natDegree_mul_le.trans ?_
      have := natDegree_X_le (R := A)
      omega
theorem ConstSaturation.minpolyBd (h : ConstSaturation T) (f : A[X]) : (T f).natDegree ≤ f.natDegree := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' : k ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  obtain ⟨b, hb⟩ := h.smul (f.coeff k)
  rw [← smul_eq_C_mul, hb]
  refine natDegree_add_le_of_degree_le ?_ ?_
  · exact (natDegree_smul_le _ _).trans ((h.natDegreeLeK k).trans hk')
  · exact (natDegree_smul_le _ _).trans ((natDegree_X_pow_le k).trans hk')
theorem ConstSaturation.natDegreeBound_6 (h : ConstSaturation T) (f : A[X]) (i : ℕ) : (T^[i] f).natDegree ≤ f.natDegree := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact (h.minpolyBd _).trans ih
theorem sumEqMonom {d : ℕ} {v : Fin (d + 1) → A[X]} (hvAux : ∀ i, (v i).natDegree ≤ d) (g : Fin (d + 1) → A) :
    ∑ i, g i • v i =
      ∑ k : Fin (d + 1), monomial k (Matrix.vecMul g (Matrix.of fun i k : Fin (d + 1) => (v i).coeff k) k) := by
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [(v i).as_sum_range' (d + 1) (Nat.lt_succ_of_le (hvAux i)), Finset.sum_range, Finset.smul_sum]
  simp [smul_monomial]
theorem matrixEqSum_11 {d : ℕ} {v : Fin (d + 1) → A[X]} (hvAux : ∀ i, (v i).natDegree ≤ d) :
    ∃ g : Fin (d + 1) → A, C (Matrix.of fun i k : Fin (d + 1) => (v i).coeff k).det = ∑ i, g i • v i := by
  set M : Matrix (Fin (d + 1)) (Fin (d + 1)) A := Matrix.of fun i k : Fin (d + 1) => (v i).coeff k with hM
  refine ⟨M.adjugate 0, ?_⟩
  rw [sumEqMonom hvAux, ← hM]
  have h (k : Fin (d + 1)) : Matrix.vecMul (M.adjugate 0) M k = if 0 = k then M.det else 0 := by
    have := congrFun (congrFun (Matrix.adjugate_mul M) 0) k
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    exact this
  simp only [h]
  rw [Fin.sum_univ_succ]
  simp [(Fin.succ_ne_zero _).symm]
variable [IsDomain A] {p : ℕ} [Fact p.Prime] [CharP A p]
theorem linearIndependentGtDerivative {f : A[X]} (hf : f ≠ 0) (hp : f.natDegree < p) :
    LinearIndependent A fun i : Fin (f.natDegree + 1) => derivative^[i] f := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  induction i using Fin.strong_induction_on with
  | _ i ih =>
  have hi : (i : ℕ) ≤ f.natDegree := Nat.lt_succ_iff.1 i.2
  have h := congrArg (fun q : A[X] => q.coeff (f.natDegree - i)) hg
  simp only [finsetSum_coeff, Polynomial.coeff_smul, coeff_zero, coeff_iterate_derivative] at h
  rw [Finset.sum_eq_single i] at h
  · rw [Nat.sub_add_cancel hi, smul_eq_mul, nsmul_eq_mul, mul_eq_zero, mul_eq_zero] at h
    rcases h with h | h | h
    · exact h
    · rw [CharP.cast_eq_zero_iff A p] at h
      have hd := h.trans (Dvd.intro_left _ (Nat.factorial_mul_descFactorial hi))
      exact absurd (((Fact.out : p.Prime).dvd_factorial).1 hd) (not_le.2 hp)
    · exact absurd h (mt leadingCoeff_eq_zero.1 hf)
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · rw [ih j hj, zero_smul]
    · have hj' : (i : ℕ) < j := hj
      rw [coeff_eq_zero_of_natDegree_lt (by omega), smul_zero, smul_zero]
  · simp
theorem ConstSaturation.linearIndependentGtPow (h : ConstSaturation T) (hT : ∀ f, T^[p] f = derivative f) {f : A[X]} (hf : f ≠ 0)
    (hp : f.natDegree < p) : LinearIndependent A fun i : Fin (f.natDegree + 1) => T^[i] f := by
  by_contra hDepPos_3
  obtain ⟨m, hm, hvAux⟩ := inrBoundMembership (fun i => T^[i] f) hDepPos_3
  have hd : (T^[p] : A[X] → A[X]) = derivative := funext hT
  refine absurd (nLeM (v := fun i : Fin m => T^[i] f) (linearIndependentGtDerivative hf hp) fun i => ?_)
    (not_le.2 hm)
  rw [← hd, ← Function.iterate_mul]
  exact powMemInrBound T h.smul hvAux _
theorem ConstSaturation.matNeZero4 (h : ConstSaturation T) (hT : ∀ f, T^[p] f = derivative f) {f : A[X]} (hf : f ≠ 0)
    (hp : f.natDegree < p) :
    (Matrix.of fun i k : Fin (f.natDegree + 1) => (T^[i] f).coeff k).det ≠ 0 := by
  intro h0
  obtain ⟨g, hg, hGLeM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hg (funext (Fintype.linearIndependent_iff.1 (h.linearIndependentGtPow hT hf hp) g ?_))
  rw [sumEqMonom fun i => h.natDegreeBound_6 f i, hGLeM]
  simp
end polynomial
end APF.PPM.WCP.VarPderivCTheory
end
/- P.M21827 -/
section
noncomputable section
namespace APF.PPM.WCP.FinsuppWt
open MvPolynomial
variable {σ τ : Type} {f : σ → τ} {e : σ → ℕ}
variable (f e) in
theorem inj8 (hf : Function.Injective f) (he : ∀ v, e v ≠ 0) : Function.Injective (up f e) := by
  intro a b h
  ext v
  have := DFunLike.congr_fun h (f v)
  rw [mul229 hf, mul229 hf] at this
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (he v)) this
variable {K : Type} [CommRing K]
end APF.PPM.WCP.FinsuppWt
end
end
/- P.M07174 -/
section
open UniqueFactorizationMonoid
namespace APF
def RationalAbcWithUnspecifiedConstant : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε)
end APF
end
/- P.M71087 -/
section
section
namespace AbcStatement
open NumberField Height IsDedekindDomain Real Module
def QualitativeNaturalAbc : Prop := ∀ ε > 0, ∃ K, NaturalInequalityAt ε K
def ComputableNaturalAbc : Prop := ∃ K : ℕ → ℕ, Computable K ∧ ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (K n)
variable {F : Type} [Field F] [NumberField F]
noncomputable def ht (x : F) : ℝ := logHeight₁ x / finrank ℚ F
noncomputable def logarithmicRadical (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F
def RelativeAt (d : ℕ) (ε A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * logarithmicRadical x + A * (1 + log |(discr F : ℝ)|)
def RelativeInequalityAllDegreesAt (ε : ℝ) : Prop := ∀ d, ∃ A, RelativeAt d ε A
def Uniform : Prop := ∀ ε > 0, RelativeInequalityAllDegreesAt ε
def ComputableRelativeAbc : Prop := ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ d n : ℕ, RelativeAt d (1 / (n + 1)) (A d n)
def ComputableRelativeAbcFixedExponent : Prop := ∃ (ε : ℝ) (A : ℕ → ℕ), Computable A ∧ ∀ d, RelativeAt d ε (A d)
end AbcStatement
end
end
/- P.M26075 -/
section
section
namespace AbcStatement
def NaturalAbcWithCoarseTower : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 10 (2 ^ 15 * (n + 2)) : ℕ)
def RelativeAbcWithCoarseTower : Prop := ∀ d n : ℕ, RelativeAt d (1 / (n + 1)) (tower 9 (2 ^ (d + 14) * (n + 2)) : ℕ)
end AbcStatement
end
end
/- P.M11853 -/
section
noncomputable section
namespace APF.ElimPull
open SMS Function Set
universe u
variable {R : Type} [CommRing R]
variable {M : SMS.{u} R}
namespace SMSInrDepth
variable (g : SMSInrDepth M)
@[simp] theorem elimBoundEqG (j : Fin g.m) : (g.elimBd j).elimInr49 = g := rfl
variable {g} {h : SMSInrDepth M}
end SMSInrDepth
variable (c : M.RealZMODCond)
variable {c} {G H : Finset (SMSInrDepth M)} {A B : Submodule R (inrE M → M.W)}
end APF.ElimPull
end
end
/- P.M71062 -/
section
open Filter Topology
open scoped BigOperators
noncomputable section
namespace APF
namespace CAT0
variable {ι G : Type*} [Group G] {X : ι → Type*} [∀ a, MetricSpace (X a)] [∀ a, CAT0 (X a)]
  [∀ a, MulAction G (X a)] [∀ a, IsIsometricSMul G (X a)]
theorem distLeR_6 [Fintype ι] {w : ι → ℝ} (hw : ∀ a, 0 < w a) {K : ∀ a, Set (X a)} (hK : ∀ a, ClNonemp (K a))
    (x : ∀ a, X a) (hx : ∀ (g : G) a, g • x a ∈ K a) {r : ℝ}
    (hr : ∀ g : G, ∑ a, w a * dist (g • x a) (x a) ^ 2 ≤ r) :
    ∃ p : ∀ a, X a, (∀ a, p a ∈ K a) ∧ (∀ (g : G) a, g • p a = p a) ∧ ∑ a, w a * dist (p a) (x a) ^ 2 ≤ r := by
  let Y : ι → Type _ := fun a => metricSpaceDist ⟨√(w a), Real.sqrt_pos.2 (hw a)⟩ (X a)
  let c : PiLp 2 Y → ∀ a, X a := fun p a => p.ofLp a
  have distsub : ∀ p q : PiLp 2 Y, dist p q ^ 2 = ∑ a, w a * dist (c p a) (c q a) ^ 2 := fun p q => by
    have e : ∑ a, w a * dist (c p a) (c q a) ^ 2 = ∑ a, dist (p.ofLp a) (q.ofLp a) ^ (2 : ℝ) :=
      Finset.sum_congr rfl fun a _ => by
        change _ = (√(w a) * dist (c p a) (c q a)) ^ (2 : ℝ)
        rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hw a).le]
    rw [e, PiLp.dist_eq_sum (by norm_num), ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  let : MulAction G (PiLp 2 Y) :=
    { smul := fun g p => WithLp.toLp 2 fun a => (g • c p a : X a)
      one_smul := fun p => congrArg (WithLp.toLp 2) (funext fun a => one_smul G (c p a))
      mul_smul := fun g h p => congrArg (WithLp.toLp 2) (funext fun a => mul_smul g h (c p a)) }
  have smul_apply : ∀ (g : G) (p : PiLp 2 Y) a, c (g • p) a = g • c p a := fun _ _ _ => rfl
  have : IsIsometricSMul G (PiLp 2 Y) := ⟨fun g => Isometry.of_dist_eq fun p q => by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, distsub, distsub]
    simp only [smul_apply, dist_smul]⟩
  have cont : ∀ a, Continuous fun p => c p a := fun a => by
    refine (LipschitzWith.of_dist_le_mul (K := (√(w a)).toNNReal⁻¹) fun p q => ?_).continuous
    rw [NNReal.coe_inv, Real.coe_toNNReal _ (Real.sqrt_nonneg _), le_inv_mul_iff₀ (Real.sqrt_pos.2 (hw a))]
    exact PiLp.dist_apply_le p q a
  have conv : ClNonemp {p : PiLp 2 Y | ∀ a, c p a ∈ K a} := by
    refine ⟨?_, fun p hp q hq t ht a => ?_, WithLp.toLp 2 fun a => (hK a).ne.some, fun a => (hK a).ne.some_mem⟩
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun a => (hK a).closed.preimage (cont a)
    · have e : c (geodesicPt p q t) a = geodesicPt (c p a) (c q a) t :=
        (ofLpEq p q ht a).trans (pEqDist (X := X a) _ _ _ ht)
      exact e ▸ (hK a).convex _ (hp a) _ (hq a) t ht
  have tendstoGtAtTop : 0 ≤ r := le_trans (Finset.sum_nonneg fun a _ => mul_nonneg (hw a).le (sq_nonneg _)) (hr 1)
  obtain ⟨p, hp, fix, opTgt⟩ := distLeR2 (G := G) conv (WithLp.toLp 2 x) √r hx fun g =>
    Real.le_sqrt_of_sq_le ((distsub _ _).trans_le (hr g))
  exact ⟨c p, hp, fun g a => congrArg (fun q => c q a) (fix g),
    (distsub p (WithLp.toLp 2 x)).symm.trans_le ((Real.le_sqrt dist_nonneg tendstoGtAtTop).1 opTgt)⟩
theorem distBound_87 (s : Finset ι) {w : ι → ℝ} (hw : ∀ a ∈ s, 0 < w a) {K : ∀ a, Set (X a)}
    (hK : ∀ a, ClNonemp (K a)) (o : ∀ a, X a) (ho : ∀ (g : G) a, g • o a = o a) (x : ∀ a, X a)
    (hx : ∀ (g : G) a, g • x a ∈ K a) :
    ∃ (p : ∀ a, X a) (g₀ : G), (∀ a, p a ∈ K a) ∧ (∀ g : G, ∀ a ∈ s, g • p a = p a) ∧
      ∑ a ∈ s, w a * dist (p a) (x a) ^ 2 ≤ 2 * ∑ a ∈ s, w a * dist (g₀ • x a) (x a) ^ 2 := by
  classical
  let f : G → ℝ := fun g => ∑ a ∈ s, w a * dist (g • x a) (x a) ^ 2
  have bdd : BddAbove (Set.range f) := by
    refine ⟨∑ a ∈ s, w a * (2 * dist (x a) (o a)) ^ 2, Set.forall_mem_range.2 fun g => ?_⟩
    refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (hw a ha).le
    have h := dist_triangle_right (g • x a) (x a) (o a)
    rw [← ho g a, dist_smul, ho g a, ← two_mul] at h
    exact pow_le_pow_left₀ dist_nonneg h 2
  have opTgt : ∃ g₀, ∀ g, f g ≤ 2 * f g₀ := by
    have one : f 1 = 0 := by simp [f]
    rcases (one.ge.trans (le_ciSup bdd 1)).eq_or_lt with h | h
    · exact ⟨1, fun g => by rw [one, mul_zero, h]; exact le_ciSup bdd g⟩
    · obtain ⟨g₀, h₀⟩ := exists_lt_of_lt_ciSup (half_lt_self h)
      exact ⟨g₀, fun g => by linarith [le_ciSup bdd g]⟩
  obtain ⟨g₀, h₀⟩ := opTgt
  obtain ⟨p, mem, fix, le⟩ := distLeR_6 (G := G) (X := fun a : s => X a) (w := fun a => w a)
    (fun a => hw a a.2) (fun a => hK a) (fun a => x a) (fun g a => hx g a) (r := 2 * f g₀)
    fun g => (Finset.sum_coe_sort s fun a => w a * dist (g • x a) (x a) ^ 2).trans_le (h₀ g)
  refine ⟨fun a => if h : a ∈ s then p ⟨a, h⟩ else x a, g₀, fun a => ?_, fun g a ha => ?_, le_trans ?_ le⟩
  · dsimp only
    split_ifs with h
    exacts [mem ⟨a, h⟩, by simpa using hx 1 a]
  · simpa only [dite_eq_left ha] using fix g ⟨a, ha⟩
  · rw [← Finset.sum_coe_sort s]
    exact (Finset.sum_congr rfl fun a _ => by simp only [dite_eq_left a.2]).le
end CAT0
end APF
end
end
/- P.M96917 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.AemeasurableFst
universe u
open RMA L2F
section One
variable {L : Type*} [CRL L]
theorem distLeMul_22 (x : L2F L) (c d : ℝ) : dist (x.shift c) (x.shift d) ≤ |c - d| * √(totalRank L) :=
  distLeMul4 (abs_nonneg _) (fun a => x.anti (by linarith [le_abs_self (c - d)]))
    fun a => x.anti (by linarith [neg_abs_le (c - d)])
end One
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CRL (L i)] {N : Type u} [CRL N]
  {U : CRL.UFProd 𝒰 L N} {x y : ∀ i, L2F (L i)} {z w : L2F N}
namespace StepIci
theorem shift (hx : StepIci U x z) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    StepIci U (fun i => (x i).shift (c i)) (z.shift γ) := by
  have fixed : StepIci U (fun i => (x i).shift γ) (z.shift γ) := by
    simpa only [constEqAbs] using hx.box (const U γ)
  refine fixed.evalBd4 (squeeze_zero (fun _ => dist_nonneg) (fun i => distLeMul_22 _ _ _) ?_)
  simpa only [sub_self, abs_zero, zero_mul] using (hc.const_sub γ).abs.mul U.tendstoGtLam4.sqrt
end StepIci
end APF.AemeasurableFst
end
end
/- P.M33755 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
open RMA
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CRL (L i)] {N : Type u} [CRL N]
theorem L2F.FilterDist.lowInt {x : ∀ i, L2F (L i)} (A : ℝ≥0) (h : ∀ᶠ i in (𝒰 : Filter I), (x i).truncate A = x i) : L2F.FilterDist 𝒰 x :=
  fun _ hε => ⟨A, h.mono fun _ e => by rw [e, dist_self]; exact hε.le⟩
namespace CRL.UFProd
variable (U : CRL.UFProd 𝒰 L N)
variable {x y : ∀ i, L2F (L i)}
private theorem lamGtIsomorphic (h : L2F.FilterDist 𝒰 x) : AemeasurableFst.StepIci U x (U.mvPIffHyperfilter x) := ⟨h, U.stepEqIio h⟩
private theorem limsupReal {z : L2F N} (h : AemeasurableFst.StepIci U x z) : L2F.FilterDist 𝒰 x ∧ U.mvPIffHyperfilter x = z := ⟨h.lamGt, (U.lamGtIsomorphic h.lamGt).isomorphicA h⟩
theorem natAbsEq_18 (hx : L2F.FilterDist 𝒰 x) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    L2F.FilterDist 𝒰 (fun i => (x i).shift (c i)) ∧
      U.mvPIffHyperfilter (fun i => (x i).shift (c i)) = (U.mvPIffHyperfilter x).shift γ := U.limsupReal ((U.lamGtIsomorphic hx).shift hc)
end CRL.UFProd
end APF
end
end
/- P.M38654 -/
section
end
/- P.M18542 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace SMS
variable {R : Type} [CommRing R] {M : SMS.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
end SMS
namespace FMS
open RMA SMS
variable {R : Type} [CommRing R] {M N : FMS.{u} R} {ι : Type} [Fintype ι]
section genCl
variable {𝒰 𝒰' : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}
variable {φ : M.toSMS.Hom N.toSMS} (hφ : ∀ S : M.Sub ι, rank (M := N) (φ.app ι S) = rank S)
include hφ
end genCl
theorem appEqS_3 {𝒰 : Set (M.Sub Unit)} {φ : M.toSMS.Hom M.toSMS} (hφ : ∀ S : M.Sub ι, rank (φ.app ι S) = rank S)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U) {S : M.Sub ι} (hS : S ∈ M.genCl 𝒰 ι) : φ.app ι S = S := by
  refine RLat.aEqB5 (L := M.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (RLat.valNonneg8 _ _))
  obtain ⟨B, hB, hd⟩ := hS _ (half_pos hε)
  have fix : φ.app ι B = B := φ.app15 (ψ := Hom.idA _) h hB
  have h₁ := subApp hφ S B
  have h₂ := RLat.relBd4 (L := M.Sub ι) (φ.app ι S) B S
  rw [fix] at h₁
  rw [RLat.supInfCommEq B S] at h₂
  linarith
section stepCan
variable {x x' : M.F} (h : L2F.IsOpp x x') (hm : x.mom1 = 0)
include h hm
end stepCan
end FMS
end APF
end
end
/- P.M26866 -/
section
namespace APF
open Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι]
theorem mulEqFactorial_2 [Fintype κ] {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    ∃ (s : Matrix ι κ ℤ) (q : ℤ), q ≠ 0 ∧ s * t = q • (1 : Matrix ι ι ℤ) := by
  refine ⟨(tᵀ * t).adjugate * tᵀ, (tᵀ * t).det, fun h => ?_, by rw [Matrix.mul_assoc, adjugate_mul]⟩
  obtain ⟨v, hvAux, h0⟩ := exists_mulVec_eq_zero_iff.2 h
  refine hvAux (ht ?_)
  rw [mulVec_zero, ← dotProduct_self_eq_zero, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h0,
    zero_dotProduct]
theorem hdiagDiagonal (P : Matrix ι ι ℤ → Prop) (one : P 1)
    (diag : ∀ i q, q ≠ 0 → P (diagonal (Function.update 1 i q)))
    (trans : ∀ i j c, i ≠ j → P (transvection i j c))
    (mul : ∀ a b, a.det ≠ 0 → b.det ≠ 0 → P a → P b → P (a * b))
    (cancel : ∀ (c : ℤ) a, c ≠ 0 → a.det ≠ 0 → P (c • 1) → P (c • a) → P a)
    {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : P p := by
  have hdiag : ∀ d : ι → ℤ, (∀ i, d i ≠ 0) → P (diagonal d) := fun d hd => by
    have : ∀ s : Finset ι, P (diagonal fun i => if i ∈ s then d i else 1) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using one
      | insert i s hi ih =>
        have := mul _ _ ?_ ?_ (diag i (d i) (hd i)) ih
        · rw [diagonal_mul_diagonal] at this
          convert this using 3 with k
          by_cases hk : k = i <;> simp [hk, hi]
        · simp [Finset.prod_update_of_mem, hd]
        · rw [det_diagonal]
          exact Finset.prod_ne_zero_iff.2 fun k _ => by split_ifs <;> simp [hd]
    simpa using this Finset.univ
  have hdetAux : ∀ (a : Matrix ι ι ℤ) (c : ℤ) (m : Matrix ι ι ℚ), c ≠ 0 → m.det ≠ 0 →
      a.map (Int.castRingHom ℚ) = (c : ℚ) • m → a.det ≠ 0 := fun a c m hc hm e h => by
    have := (Int.castRingHom ℚ).map_det a
    rw [h, map_zero, RingHom.mapMatrix_apply, e, det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.2 hc)) hm this.symm
  have main := diagonal_transvection_induction_of_det_ne_zero
    (fun m : Matrix ι ι ℚ => ∃ (c : ℤ) (a : Matrix ι ι ℤ), c ≠ 0 ∧ a.map (Int.castRingHom ℚ) = (c : ℚ) • m ∧ P a)
    (p.map (Int.castRingHom ℚ)) (by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact Int.cast_ne_zero.2 hp) ?_ ?_ ?_
  · obtain ⟨c, a, hc, e, ha⟩ := main
    have : a = c • p := by
      ext i j
      have := congrFun (congrFun e i) j
      simp only [map_apply, Matrix.smul_apply, eq_intCast, smul_eq_mul] at this ⊢
      exact_mod_cast this
    exact cancel c p hc hp (by simpa [smul_one_eq_diagonal] using hdiag (fun _ => c) fun _ => hc) (this ▸ ha)
  · intro D hD
    obtain ⟨⟨c, hc⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) D
    choose d hd using hint
    have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
    refine ⟨c, diagonal d, hc0, ?_, hdiag d fun i h => ?_⟩
    · rw [diagonal_map (map_zero _), ← diagonal_smul]
      congr 1
      funext i
      simpa using hd i
    · have := hd i
      rw [det_diagonal, Finset.prod_ne_zero_iff] at hD
      simp [h, hc0, hD i] at this
  · rintro ⟨i, j, hij, x⟩
    have hb : (x.den : ℤ) ≠ 0 := Int.natCast_ne_zero.2 x.den_nz
    have h₁ : ∀ k, Function.update (fun _ => (x.den : ℤ)) i 1 k ≠ 0 := fun k => by
      by_cases hk : k = i <;> simp [hk]
    have h₂ : (diagonal (Function.update (1 : ι → ℤ) i x.den)).det ≠ 0 := by
      simp [Finset.prod_update_of_mem]
    have h₃ : (transvection i j x.num).det ≠ 0 := by simp [det_transvection_of_ne i j hij]
    refine ⟨x.den, _, hb, ?_, mul _ _ (by simpa [Finset.prod_ne_zero_iff] using h₁)
      (by rw [det_mul]; exact mul_ne_zero h₃ h₂)
      (hdiag _ h₁) (mul _ _ h₃ h₂ (trans i j x.num hij) (diag i x.den hb))⟩
    ext k l
    simp only [TransvectionStruct.toMatrix, transvection, map_apply, diagonal_mul, mul_diagonal, Matrix.add_apply,
      Matrix.one_apply, single_apply, Matrix.smul_apply, Function.update_apply, eq_intCast, smul_eq_mul, Pi.one_apply]
    by_cases hk : k = i <;> by_cases hl : l = i <;> by_cases hl' : l = j <;>
      simp [hk, hl, hl', hij, hij.symm, @eq_comm _ i, @eq_comm _ j, mul_comm, Rat.mul_den_eq_num]
  · rintro m m' hm hm' ⟨c, a, hc, e, ha⟩ ⟨c', a', hc', e', ha'⟩
    refine ⟨c * c', a * a', mul_ne_zero hc hc', ?_, mul _ _ (hdetAux a c m hc hm e) (hdetAux a' c' m' hc' hm' e') ha ha'⟩
    rw [Matrix.map_mul, e, e', smul_mul_smul_comm, Int.cast_mul]
end APF
end
/- P.M58324 -/
section
open Finset
namespace APF.Ultralimits.PrimesCard2
theorem filterLeMul_3 (S : Finset ℕ) (hS : ∀ P ∈ S, P.Prime) (f : ℕ → ℝ) (h0 : ∀ P ∈ S, 0 ≤ f P) {T ε : ℝ}
    (hε : 0 < ε) (h : ∑ P ∈ S, f P * Real.log P ≤ T) : ((S.filter fun P => ε < f P).card : ℝ) ≤ 2 * T / ε := by
  have hlowAux : ((S.filter fun P => ε < f P).card : ℝ) * (ε * (1 / 2)) ≤
      ∑ P ∈ S.filter fun P => ε < f P, f P * Real.log P := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun P hP => ?_
    obtain ⟨err14, hf⟩ := mem_filter.1 hP
    exact mul_le_mul hf.le (logBd26 (hS P err14)) (by norm_num) (h0 P err14)
  have hsub : ∑ P ∈ S.filter fun P => ε < f P, f P * Real.log P ≤ ∑ P ∈ S, f P * Real.log P :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun P hP _ =>
      mul_nonneg (h0 P hP) (Real.log_natCast_nonneg P)
  rw [le_div_iff₀ hε]
  linarith
theorem subLeRexp {α : Type*} [DecidableEq α] (f : α → ℝ) {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (S : Finset α)
    (hf : ∀ a ∈ S, f a ≤ L) (hS : T ≤ ∑ a ∈ S, f a) : ∃ B ⊆ S, T - L ≤ ∑ a ∈ B, f a ∧ ∑ a ∈ B, f a ≤ T := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, by simp at hS ⊢; exact ⟨by linarith, hT⟩⟩
  | insert a S ha ih =>
    by_cases h : T ≤ ∑ b ∈ S, f b
    · obtain ⟨B, hB, hENNRealGt⟩ := ih (fun b hb => hf b (mem_insert_of_mem hb)) h
      exact ⟨B, hB.trans (subset_insert _ _), hENNRealGt⟩
    · rw [sum_insert ha] at hS
      exact ⟨S, subset_insert _ _, by linarith [hf a (mem_insert_self _ _)], (not_le.1 h).le⟩
theorem pairwiseEqK {α : Type*} [DecidableEq α] (S : Finset α) {m k : ℕ} (h : m * k ≤ S.card) :
    ∃ Q : Fin m → Finset α, (∀ b, Q b ⊆ S) ∧ (Pairwise fun b b' => Disjoint (Q b) (Q b')) ∧ ∀ b, (Q b).card = k := by
  obtain ⟨e⟩ : Nonempty (Fin m × Fin k ↪ S) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  have hinj : Function.Injective fun p => (e p : α) := Subtype.val_injective.comp e.injective
  refine ⟨fun b => univ.image fun j => (e (b, j) : α), fun b a ha => ?_, fun b b' hNeA => ?_, fun b => ?_⟩
  · obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    exact (e (b, j)).2
  · refine disjoint_left.2 fun a ha ha' => ?_
    obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    obtain ⟨j', -, hj⟩ := mem_image.1 ha'
    exact hNeA (congrArg Prod.fst (hinj hj)).symm
  · rw [card_image_of_injective _ fun j j' hj => (Prod.ext_iff.1 (hinj hj)).2]
    simp
theorem pairwiseLeLog (S : Finset ℕ) (hS : ∀ P ∈ S, P.Prime) {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (diffExp : ∀ P ∈ S, Real.log P ≤ L) (m : ℕ) (hcard : m * (2 * T + 1) ≤ S.card) :
    ∃ B : Fin m → Finset ℕ, (∀ b, B b ⊆ S) ∧ (Pairwise fun b b' => Disjoint (B b) (B b')) ∧
      ∀ b, T - L ≤ Real.log (∏ P ∈ B b, P : ℕ) ∧ Real.log (∏ P ∈ B b, P : ℕ) ≤ T := by
  have hk : m * ⌈2 * T⌉₊ ≤ S.card := by
    have : ((m * ⌈2 * T⌉₊ : ℕ) : ℝ) ≤ m * (2 * T + 1) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by linarith)).le (Nat.cast_nonneg _)
    exact_mod_cast this.trans hcard
  obtain ⟨Q, hAddLeS, hdisj, hQ⟩ := pairwiseEqK S hk
  have hENNRealGt : ∀ b, T ≤ ∑ P ∈ Q b, Real.log P := fun b => by
    have h1 := card_nsmul_le_sum (Q b) (fun P => Real.log P) (1 / 2) fun P hP => logBd26 (hS P (hAddLeS b hP))
    rw [hQ b, nsmul_eq_mul] at h1
    linarith [Nat.le_ceil (2 * T)]
  choose B hIsCoprimeEqOfMulLeftRight hB using fun b =>
    subLeRexp (fun P : ℕ => Real.log P) hT hL (Q b) (fun P hP => diffExp P (hAddLeS b hP)) (hENNRealGt b)
  refine ⟨B, fun b => (hIsCoprimeEqOfMulLeftRight b).trans (hAddLeS b), fun b b' hNeA => (hdisj hNeA).mono (hIsCoprimeEqOfMulLeftRight b) (hIsCoprimeEqOfMulLeftRight b'), fun b => ?_⟩
  rw [Nat.cast_prod, Real.log_prod fun P hP => by exact_mod_cast (hS P (hAddLeS b (hIsCoprimeEqOfMulLeftRight b hP))).ne_zero]
  exact hB b
end APF.Ultralimits.PrimesCard2
end
/- P.M48689 -/
section
open UniqueFactorizationMonoid
namespace APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory
variable {r m : ℕ}
def idlInc (r v : ℕ) : Fin (r ^ 2 + 1) := if h : v ≤ r ^ 2 then ⟨v, Nat.lt_succ_of_le h⟩ else 0
def down (r v : ℕ) : ℕ := if v ≤ r ^ 2 then 1 else v / r
def ex (r : ℕ) (j : Fin (r ^ 2 + 1)) : ℕ := if j = 0 then r else j
def zRange (r m : ℕ) (j : Fin (r ^ 2 + 1)) : ℕ :=
  ∏ l ∈ m.primeFactors with idlInc r (m.factorization l) = j, l ^ down r (m.factorization l)
theorem mulMemBall (hr : 1 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j ∧ ex r j ≤ r ^ 2 := by
  unfold ex
  split_ifs with h
  · exact ⟨hr, Nat.le_self_pow two_ne_zero r⟩
  · exact ⟨Nat.pos_of_ne_zero fun e => h (Fin.ext e), Nat.le_of_lt_succ j.2⟩
private theorem idealInclusionEq_17 {v : ℕ} (hvAux : 0 < v) (h : v ≤ r ^ 2) : ex r (idlInc r v) = v ∧ down r v = 1 := by
  have : (⟨v, Nat.lt_succ_of_le h⟩ : Fin (r ^ 2 + 1)) ≠ 0 := fun e => hvAux.ne' (congrArg Fin.val e)
  simp only [ex, idlInc, down, h, ↓reduceDIte, ↓reduceIte, this, and_self]
private theorem idealInclusionEq_14 {v : ℕ} (h : r ^ 2 < v) : ex r (idlInc r v) = r ∧ down r v = v / r := by
  simp only [ex, idlInc, down, h.not_ge, ↓reduceDIte, ↓reduceIte, and_self]
private theorem idealInclusionLeV {v : ℕ} (hvAux : 0 < v) : ex r (idlInc r v) * down r v ≤ v := by
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(idealInclusionEq_17 hvAux h).2, (idealInclusionEq_17 hvAux h).1, mul_one]
  · rw [(idealInclusionEq_14 h).2, (idealInclusionEq_14 h).1]
    exact Nat.mul_div_le v r
private theorem mulLeIdealInclusion (hr : 1 ≤ r) {v : ℕ} (hvAux : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (idlInc r v) : ℝ) - 1) * down r v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(idealInclusionEq_17 hvAux h).2, (idealInclusionEq_17 hvAux h).1, Nat.cast_one, mul_one]
    exact sub_le_self _ (by positivity)
  · rw [(idealInclusionEq_14 h).2, (idealInclusionEq_14 h).1]
    have h₁ : (v : ℝ) ≤ r * (v / r : ℕ) + r := by exact_mod_cast (Nat.lt_mul_div_succ v hr).le
    have h₂ : ((v / r : ℕ) : ℝ) ≤ v / r := Nat.cast_div_le
    have h₃ : (r : ℝ) ≤ v / r := by
      rw [le_div_iff₀ hr', ← sq]
      exact_mod_cast h.le
    have h₄ : 2 / (r : ℝ) * v = 2 * (v / r) := by ring
    linarith
theorem clsPos (j : Fin (r ^ 2 + 1)) : 0 < zRange r m j :=
  Finset.prod_pos fun _ hl => pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hl).1) _
private theorem factorizationPos {l : ℕ} (hl : l ∈ m.primeFactors) : 0 < m.factorization l :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hl)
theorem powDvdM (hm : m ≠ 0) (j : Fin (r ^ 2 + 1)) : zRange r m j ^ ex r j ∣ m := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [zRange, ← Finset.prod_pow]
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ (fun l => l ^ m.factorization l) fun l hl => ?_)
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  obtain ⟨hl', e⟩ := Finset.mem_filter.1 hl
  rw [← pow_mul, mul_comm, ← e]
  exact pow_dvd_pow _ (idealInclusionLeV (factorizationPos hl'))
theorem clsDvdNatAbs (hr : 1 ≤ r) (hm : m ≠ 0) (j : Fin (r ^ 2 + 1)) : zRange r m j ∣ m :=
  (dvd_pow_self _ (Nat.ne_of_gt (mulMemBall hr j).1)).trans (powDvdM hm j)
theorem coprimeAux_4 {j j' : Fin (r ^ 2 + 1)} (h : j ≠ j') : Nat.Coprime (zRange r m j) (zRange r m j') := by
  refine Nat.Coprime.prod_left fun l hl => Nat.Coprime.prod_right fun l' hl' => ?_
  obtain ⟨hl, e⟩ := Finset.mem_filter.1 hl
  obtain ⟨hl', e'⟩ := Finset.mem_filter.1 hl'
  refine Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hl) (Nat.prime_of_mem_primeFactors hl') ?_
  rintro rfl
  exact h (e.symm.trans e')
private theorem logEqPrimeFactors_3 (g : Fin (r ^ 2 + 1) → ℝ) : ∑ j, Real.log (zRange r m j) * g j =
    ∑ l ∈ m.primeFactors, g (idlInc r (m.factorization l)) * down r (m.factorization l) * Real.log l := by
  rw [← Finset.sum_fiberwise m.primeFactors fun l => idlInc r (m.factorization l)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zRange, Nat.cast_prod, Real.log_prod fun l hl => ?_, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [(Finset.mem_filter.1 hl).2, Nat.cast_pow, Real.log_pow]
    ring
  · exact Nat.cast_ne_zero.2 (pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hl).1) _).ne'
private theorem logEqPrimeFactors (m : ℕ) : Real.log m = ∑ l ∈ m.primeFactors, m.factorization l * Real.log l :=
  Real.log_nat_eq_sum_factorization m
private theorem logEqPrimeFactors_2 (m : ℕ) : Real.log (radical m : ℕ) = ∑ l ∈ m.primeFactors, Real.log l := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod,
    Real.log_prod fun l hl => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors hl).ne']
theorem logBound_66 : ∑ j, Real.log (zRange r m j) * ex r j ≤ Real.log m := by
  rw [logEqPrimeFactors_3, logEqPrimeFactors]
  refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg l)
  exact_mod_cast idealInclusionLeV (factorizationPos hl)
theorem logBound_234 (hr : 1 ≤ r) : Real.log m - Real.log (radical m : ℕ) - 2 / r * Real.log m ≤
    ∑ j, Real.log (zRange r m j) * ((ex r j : ℝ) - 1) := by
  rw [logEqPrimeFactors_3, logEqPrimeFactors_2, logEqPrimeFactors, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun l hl => ?_
  have := mul_le_mul_of_nonneg_right (mulLeIdealInclusion hr (factorizationPos hl)) (Real.log_natCast_nonneg l)
  linarith
theorem logEq_55 {m n : ℕ} (h : Nat.Coprime m n) :
    Real.log (radical (m * n) : ℕ) = Real.log (radical m : ℕ) + Real.log (radical n : ℕ) := by
  rw [radical_mul (Nat.coprime_iff_isRelPrime.1 h), Nat.cast_mul,
    Real.log_mul (Nat.cast_pos.2 (Nat.radical_pos m)).ne' (Nat.cast_pos.2 (Nat.radical_pos n)).ne']
end APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory
end
/- P.M66337 -/
section
noncomputable section
namespace APF.PPM.WCP.BinDeg3
variable {σ : Type} {w : σ → ℝ}
theorem logNonneg5 (hw : ∀ v, 0 < w v) (a : σ →₀ ℕ) : 0 ≤ Finsupp.weight w a := by
  rw [Finsupp.weight_apply]
  exact Finset.sum_nonneg fun u _ => nsmul_nonneg (hw u).le _
variable [Finite σ]
theorem weightedPointsUpperBound (hw : ∀ v, 0 < w v) (s : Finset σ) : ∀ T : ℝ, 0 ≤ T →
    (s.card.factorial * ∏ v ∈ s, w v) * (pts w s (· ≤ T)).ncard ≤ (T + ∑ v ∈ s, w v) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => intro T hT; simp [pts4 (w := w) (P := (· ≤ T)) hT]
  | insert v s hvAux ih =>
    have hv0Aux := hw v
    have hS : 0 ≤ ∑ u ∈ s, w u := Finset.sum_nonneg fun u _ => (hw u).le
    rw [Finset.card_insert_of_notMem hvAux, Finset.prod_insert hvAux, Finset.sum_insert hvAux, Nat.factorial_succ]
    refine submFgIffFinDim hv0Aux fun T hrec hT => ?_
    rw [pts5 hw hvAux (T := T) fun _ hx => hx]
    simp only [← le_sub_iff_add_le]
    have h₁ := mul_le_mul_of_nonneg_left (ih T hT) (show (0 : ℝ) ≤ (s.card + 1) * w v by positivity)
    have h₂ : (((s.card + 1) * s.card.factorial : ℕ) * (w v * ∏ u ∈ s, w u)) *
        (pts w (insert v s) (· ≤ T - w v)).ncard ≤ (T + ∑ u ∈ s, w u) ^ (s.card + 1) := by
      rcases le_or_gt 0 (T - w v) with h | h
      · exact (hrec h h).trans_eq (by congr 1; ring)
      · have : pts w (insert v s) (· ≤ T - w v) = ∅ :=
          Set.eq_empty_of_forall_notMem fun a ha => absurd ((logNonneg5 hw a).trans ha.2) h.not_ge
        rw [this, Set.ncard_empty, Nat.cast_zero, mul_zero]
        positivity
    have h₃ := pow_add_mul_le_add_pow (add_nonneg hT hS) (b := w v) (by positivity) (s.card + 1)
    rw [Nat.add_sub_cancel, add_assoc, add_comm _ (w v)] at h₃
    push_cast at h₂ h₃ ⊢
    linarith
end APF.PPM.WCP.BinDeg3
end
end
/- P.M72677 -/
section
open scoped BigOperators
noncomputable section
namespace APF.PPM.WittGeo.RPosPiUnivIccTheory
theorem sizeBound_8 {x : ℝ} (hx : 0 ≤ x) : ∀ n : ℕ, 2 * n * x ≤ 1 → (1 + x) ^ n ≤ 1 + 2 * n * x
  | 0, _ => by simp
  | n + 1, h => by
    push_cast at h ⊢
    have hn : 2 * n * x ≤ 1 := by linarith
    have ih := mul_le_mul_of_nonneg_right (sizeBound_8 hx n hn) (by linarith : 0 ≤ 1 + x)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hn hx]
theorem powBoundAux_126 {Δ s ε : ℝ} {n : ℕ} (hΔ : 0 ≤ Δ) (hs : 0 ≤ s) (hε : 0 ≤ ε) (h : s ≤ ε * Δ) (hn : 2 * n * ε ≤ 1) :
    (Δ + s) ^ n ≤ (1 + 2 * n * ε) * Δ ^ n :=
  calc (Δ + s) ^ n ≤ ((1 + ε) * Δ) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    _ = (1 + ε) ^ n * Δ ^ n := mul_pow _ _ _
    _ ≤ (1 + 2 * n * ε) * Δ ^ n := mul_le_mul_of_nonneg_right (sizeBound_8 hε n hn) (pow_nonneg hΔ n)
theorem powBoundAux_143 {Δ s ε : ℝ} (n : ℕ) (hΔ : 0 ≤ Δ) (hε : ε ≤ 1) (h : s ≤ ε * Δ) :
    (1 - n * ε) * Δ ^ n ≤ (Δ - s) ^ n :=
  calc (1 - n * ε) * Δ ^ n ≤ (1 - ε) ^ n * Δ ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hΔ n)
        simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -ε) (by linarith) n
    _ = ((1 - ε) * Δ) ^ n := (mul_pow _ _ _).symm
    _ ≤ (Δ - s) ^ n := pow_le_pow_left₀ (mul_nonneg (by linarith) hΔ) (by linarith) n
section Cells
variable {B : Type} [Fintype B] [DecidableEq B]
def framePre (q : B → ℝ) (a Δ : ℝ) : Finset (B → ℕ) :=
  Fintype.piFinset fun β => Finset.Ico ⌈a * q β⌉₊ ⌈(a + Δ) * q β⌉₊
variable {q : B → ℝ} {a Δ : ℝ}
theorem frameIffMul (hq : ∀ β, 1 ≤ q β) {t : B → ℕ} :
    t ∈ framePre q a Δ ↔ ∀ β, a ≤ t β / q β ∧ t β / q β < a + Δ := by
  rw [framePre, Fintype.mem_piFinset]
  refine forall_congr' fun β => ?_
  have pos : 0 < q β := one_pos.trans_le (hq β)
  rw [Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil, le_div_iff₀ pos, div_lt_iff₀ pos]
theorem icoCard {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |((Finset.Ico ⌈x⌉₊ ⌈x + y⌉₊).card : ℝ) - y| ≤ 1 := by
  rw [Nat.card_Ico, Nat.cast_sub (Nat.ceil_mono (le_add_of_nonneg_right hy)), abs_le]
  have h₁ := Nat.le_ceil x
  have h₂ := Nat.ceil_lt_add_one hx
  have h₃ := Nat.le_ceil (x + y)
  have h₄ := Nat.ceil_lt_add_one (add_nonneg hx hy)
  constructor <;> linarith
theorem insertLeSubfield (hq : ∀ β, 1 ≤ q β) (ha : 0 ≤ a) (hΔ : 0 ≤ Δ) :
    ((framePre q a Δ).card : ℝ) ≤ (∏ β, q β) * (Δ + 1) ^ Fintype.card B := by
  rw [framePre, Fintype.card_piFinset, Nat.cast_prod, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun β _ => Nat.cast_nonneg _) fun β _ => ?_
  have pos : 0 ≤ q β := zero_le_one.trans (hq β)
  have h := (abs_le.1 (icoCard (mul_nonneg ha pos) (mul_nonneg hΔ pos))).2
  rw [add_mul]
  linarith [hq β]
theorem cardLeFramePre (hq : ∀ β, 1 ≤ q β) (ha : 0 ≤ a) (hΔ : 1 ≤ Δ) :
    (∏ β, q β) * (Δ - 1) ^ Fintype.card B ≤ ((framePre q a Δ).card : ℝ) := by
  rw [framePre, Fintype.card_piFinset, Nat.cast_prod, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  have pos : ∀ β, 0 ≤ q β := fun β => zero_le_one.trans (hq β)
  refine Finset.prod_le_prod₀ (fun β _ => mul_nonneg (pos β) (sub_nonneg.2 hΔ)) fun β _ => ?_
  have h := (abs_le.1 (icoCard (mul_nonneg ha (pos β)) (mul_nonneg (zero_le_one.trans hΔ) (pos β)))).1
  rw [add_mul]
  linarith [hq β]
end Cells
section CastMatrixCond
variable {α : Type} {T : Finset α} {f : α → ℝ} {V c : ℝ}
theorem sumBd12 (hV : 0 < V) (hT : V ≤ T.card) (hc : 0 ≤ c) (h : ∑ t ∈ T, f t ≤ V * c) : ∃ t ∈ T, f t ≤ c := by
  have ne : T.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 (hV.trans_le hT))
  refine Finset.exists_le_of_sum_le ne (h.trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hT hc
theorem cBound_31 (ne : T.Nonempty) (hT : T.card ≤ V) (hc : 0 ≤ c) (h : V * c ≤ ∑ t ∈ T, f t) :
    ∃ t ∈ T, c ≤ f t := by
  refine Finset.exists_le_of_sum_le ne (le_trans ?_ h)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hT hc
end CastMatrixCond
theorem jLeRk {α : Type} {T₁ T₂ : Finset α} {m k : α → ℝ} {V r η ε : ℝ} (hV : 0 < V) (hr : 0 < r)
    (hη : 0 ≤ η) (existsCongr : η ≤ 1 / 3) (hε : 0 < ε) (hε' : ε ≤ 1 / 15) (hk : ∀ t, 0 ≤ k t)
    (ne : T₁.Nonempty) (hCardLeExp_2 : T₁.card ≤ (1 + η) * V) (cellsAux_28 : (1 - η) * V ≤ T₂.card)
    (cells27 : (1 - η) * (V * r) ≤ ∑ t ∈ T₁, m t) (hSumLeAdd : ∑ t ∈ T₂, m t ≤ (1 + η) * (V * r))
    (hSumLeMul_2 : ∑ t ∈ T₁, k t ≤ η * ε * (V * r)) (step : ∀ t ∈ T₁, ∀ t' ∈ T₂, m t - k t ≤ m t') :
    ∃ t ∈ T₁, |m t - r| ≤ 5 * η * r ∧ k t ≤ 5 * η * r := by
  have hVr : 0 < V * r := mul_pos hV hr
  obtain ⟨t', ht', up⟩ : ∃ t' ∈ T₂, m t' ≤ (1 + 4 * η) * r := by
    refine sumBd12 (mul_pos (by linarith) hV) cellsAux_28 (by positivity) (hSumLeAdd.trans ?_)
    have : 1 + η ≤ (1 - η) * (1 + 4 * η) := by nlinarith
    nlinarith
  obtain ⟨t, ht, low⟩ : ∃ t ∈ T₁, ε * ((1 - 3 * η) * r) ≤ ε * m t - k t := by
    refine cBound_31 ne hCardLeExp_2 (mul_nonneg hε.le (mul_nonneg (by linarith) hr.le)) ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h₁ := mul_le_mul_of_nonneg_left cells27 hε.le
    have h₂ : 0 ≤ η ^ 2 * (ε * (V * r)) := by positivity
    nlinarith
  have mid := (step t ht t' ht').trans up
  have hMulEqMulNonneg_4 : 0 ≤ η * r := mul_nonneg hη hr.le
  have small : k t ≤ η * r := by
    have h₁ := mul_le_mul_of_nonneg_left mid hε.le
    have h₂ := mul_le_mul_of_nonneg_right hε' (hk t)
    have h₃ := mul_le_mul_of_nonneg_right hε' hMulEqMulNonneg_4
    nlinarith
  have facBd : (1 - 3 * η) * r ≤ m t := le_of_mul_le_mul_left (by linarith [hk t]) hε
  exact ⟨t, ht, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
end APF.PPM.WittGeo.RPosPiUnivIccTheory
end
end
/- Q.M96161 -/
section
namespace valSr
open Finset MvPolynomial
open scoped Polynomial
open Classical
noncomputable section
variable {R C D G K : Type} [CommRing R] [Fintype C] [Fintype D] [AddCommMonoid G] [Field K]
@[simp] lemma mvPolyMonomEq (J : C → ℕ) (c) : finAdj J c = J c := rfl
end
end valSr
end
/- P.M54149 -/
section
namespace APF.DCB.HtTransferA
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val]
variable {J : Type} [Fintype J]
namespace smMat23
variable {π : Equiv.Perm J} (C : smMat23 π) {k : ℕ}
variable {τ : ℕ} (e₁ : Bool × Fin k ↪ Fin τ)
end smMat23
variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) {π : Equiv.Perm J} (c : J → Option (Bool × Fin τ) → F)
variable {c}
omit [Val] [Fintype R] in
lemma leftCoordinateValue (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × sm75 R w → F) (y b) :
    cardLeN e₁ e₂ e₃ c u m ((y, .inl b), .inl (.inl true)) = c y none := rfl
end
end APF.DCB.HtTransferA
end
/- P.M17606 -/
section
namespace APF.DCB.LogA
variable {x y n m : ℕ}
theorem maxEq_28 (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by omega
theorem maxEq_27 (a b c : ℕ) : c + max a b = max (c + a) (c + b) := by omega
theorem maxEq_29 (a b c : ℕ) : c * max a b = max (c * a) (c * b) := (Nat.mul_max_mul_left ..).symm
end APF.DCB.LogA
end
/- P.M16704 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
namespace ShapeKind
variable {𝓛 : MatSrc} {p : ShapeKind 𝓛}
variable {c : Fin (𝓛.H + 1)} {g : zMod 𝓛.T} {n : 𝓛.mat2}
lemma leftSourceValue {s : 𝓛.TwoNeg × 𝓛.sm25} : p.sm110 c g (.inl s) = p.src (g, c, s.1) s.2 := rfl
end ShapeKind
end
end APF.DCB
end
/- P.M42501 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace L2F
variable {L : Type*} [CRL L]
open RMA
private theorem DegBot.degBoundAux_8 {deg : L → EReal} (hd : DegBot deg) : ∃ P : Sublattice L, (∀ S, S ∈ P ↔ deg S ≠ ⊥) ∧
    ∀ a ∈ P, ∀ b ∈ P, (deg a).toReal + (deg b).toReal ≤ (deg (a ⊔ b)).toReal + (deg (a ⊓ b)).toReal := by
  have fin : ∀ a b, deg a ≠ ⊥ → deg b ≠ ⊥ → deg (a ⊔ b) ≠ ⊥ ∧ deg (a ⊓ b) ≠ ⊥ := fun a b ha hb =>
    EReal.add_ne_bot_iff.1 (ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.2 ⟨ha, hb⟩) (hd.sup a b))
  refine ⟨⟨{S | deg S ≠ ⊥}, fun a ha b hb => (fin a b ha hb).1, fun a ha b hb => (fin a b ha hb).2⟩,
    fun _ => .rfl, fun a ha b hb => ?_⟩
  have := hd.sup a b
  rw [← EReal.coe_toReal (hd.ne_top a) ha, ← EReal.coe_toReal (hd.ne_top b) hb,
    ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).1, ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).2] at this
  exact_mod_cast this
private theorem DegBot.eLeDeg {deg : L → EReal} (hd : DegBot deg) {T : L} {c : ℝ}
    (h : ∀ ε > 0, ∃ S, RLat.rkDist S T < ε ∧ ((c - ε : ℝ) : EReal) < deg S) : (c : EReal) ≤ deg T := by
  let _ := RLat.metSpace (L := L)
  by_contra! lt
  obtain ⟨c', h₁, h₂⟩ := EReal.lt_iff_exists_real_btwn.1 lt
  obtain ⟨δ, hδ, opTgt⟩ := Metric.eventually_nhds_iff.1 (hd.existsIdealWellFoundedGt T c' h₁)
  obtain ⟨S, h₃, h₄⟩ := h (min δ (c - c')) (lt_min hδ (sub_pos.2 (EReal.coe_lt_coe_iff.1 h₂)))
  have := EReal.coe_lt_coe_iff.1 (h₄.trans (opTgt (h₃.trans_le (min_le_left _ _))))
  linarith [min_le_right δ (c - c')]
theorem DegBot.degBoundAux_10 {deg : L → EReal} (hd : DegBot deg) (B : ℝ) (hB : ∀ x : L2F L, (Set.range x.step).Finite →
    (∀ a, deg (x.step a) ≠ ⊥) → integratedDeg (fun S => (deg S).toReal) x ≤ B * radius x) :
    ∃ h : L2F L, DegMat deg h ∧ radius h ≤ |B| := by
  obtain ⟨P, mem, sup⟩ := hd.degBoundAux_8
  have coe : ∀ S ∈ P, ((deg S).toReal : EReal) = deg S := fun S hS => EReal.coe_toReal (hd.ne_top S) ((mem S).1 hS)
  have hB' : ∀ x : L2F L, (Set.range x.step).Finite → (∀ a, x.step a ∈ P) →
      integratedDeg (fun S => (deg S).toReal) x ≤ B * radius x := fun x hx hx' => hB x hx fun a => (mem _).1 (hx' a)
  have bot : ⊥ ∈ P := (mem _).2 (by simp [hd.bot])
  have top : ⊤ ∈ P := (mem _).2 hd.top
  have h0 : (deg ⊥).toReal = 0 := by simp [hd.bot]
  have real : ValBotLiminfLe.SublatticeBotMemTopMemIioData P fun S => (deg S).toReal := by
    refine ⟨bot, top, h0, sup, fun T c opTgt => ?_, |B| * √(totalRank L), fun S hS => ?_⟩
    · have le : (c : EReal) ≤ deg T := hd.eLeDeg fun ε hε =>
        let ⟨S, hS, h₁, h₂⟩ := opTgt ε hε
        ⟨S, h₁, (EReal.coe_lt_coe_iff.2 h₂).trans_eq (coe S hS)⟩
      have hT : T ∈ P := (mem T).2 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) le)
      exact ⟨hT, EReal.coe_le_coe_iff.1 (le.trans_eq (coe T hT).symm)⟩
    · exact (ValBotLiminfLe.mulBoundAux_101 h0 bot top hB' hS).trans (mul_le_mul (le_abs_self B)
        (Real.sqrt_le_sqrt (leTopNonnegLe S)) (Real.sqrt_nonneg _) (abs_nonneg B))
  obtain ⟨h, le, eq, norm⟩ := real.filterEqLim hB'
  refine ⟨h, ⟨fun S => ?_, fun a => by rw [← (eq a).2, coe _ (eq a).1]⟩, norm⟩
  rcases eq_or_ne (deg S) ⊥ with e | e
  · rw [e]; exact bot_le
  · exact (coe S ((mem S).2 e)).ge.trans (EReal.coe_le_coe_iff.2 (le S ((mem S).2 e)))
private theorem eRealEqSum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = (∑ i ∈ s, f i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, EReal.coe_add]
theorem degBoundAux_10 (deg : L → EReal) (h0 : deg ⊥ = 0) (h1 : deg ⊤ ≠ ⊥) (hT : ∀ a, deg a ≠ ⊤)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    (existsIdealWellFoundedGt : @UpperSemicontinuous L _ (RLat.metSpace (L := L)).toUniformSpace.toTopologicalSpace _ deg)
    (B : ℝ) (hB : ∀ (n : ℕ) (S : Fin n → L) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : L2F L), Antitone S →
      (∀ z, cPair z x = ∑ i, w i * cPair z (ofLatEl (S i)) - c * z.mom1) →
      ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ ≤ (B * radius x : ℝ)) :
    ∃ h : L2F L, DegMat deg h := by
  refine (DegBot.degBoundAux_10 ⟨h0, h1, hT, sup, existsIdealWellFoundedGt⟩ B fun x fin hx => ?_).imp fun _ => And.left
  obtain ⟨n, β, hβ, top, chain⟩ := strictEqStep fin
  let w : Fin (n + 1) → ℝ≥0 := Fin.cons (β 0).toNNReal fun i => (β i.succ - β i.castSucc).toNNReal
  have sum : ∀ f : L → ℝ, f ⊥ = 0 →
      integratedDeg f x = ∑ i, w i * f (x.step (β i)) - (-β 0).toNNReal * f ⊤ := fun f hf => by
    rw [ValBotLiminfLe.succEq_4 hβ top chain fin hf, Fin.sum_univ_succ, top]
    simp only [w, Fin.cons_zero, Fin.cons_succ, Real.coe_toNNReal',
      fun i : Fin n => max_eq_left (sub_nonneg.2 (hβ i.castSucc_lt_succ).le)]
    linear_combination -f ⊤ * max_zero_sub_max_neg_zero_eq_self (β 0)
  have key := hB (n + 1) (fun i => x.step (β i)) w (-β 0).toNNReal x (x.anti.comp_monotone hβ.monotone) fun z => by
    rw [matE, degTopGt, sum _ (ValBotLiminfLe.matEqZero16 z), top3]
    simp only [matE z]
  rw [sum _ (by simp [h0]), ← EReal.coe_le_coe_iff]
  refine le_of_eq_of_le ?_ key
  rw [EReal.coe_sub, ← eRealEqSum, EReal.coe_mul, EReal.coe_toReal (hT _) h1]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => by rw [EReal.coe_mul, EReal.coe_toReal (hT _) (hx _)])
variable {deg totalDegreeLeMul : L → EReal} {h h' : L2F L}
end L2F
end APF
end
end
/- P.M84332 -/
section
end
/- P.M87291 -/
section
open scoped BigOperators
noncomputable section
namespace APF.PPM.WittGeo.EvalQ
open FMS SMS Matrix
variable {K : Type} [Field K] {ι : Type} [Fintype ι]
structure IsFrame (b : Submodule K (ι → K)) {r : ℕ} (t : Matrix ι (Fin r) K) (s : Matrix (Fin r) ι K) : Prop where
  left_inv : s * t = 1
  wMembership_3 : ∀ j, (fun i => t i j) ∈ b
  fix : ∀ v ∈ b, t *ᵥ s *ᵥ v = v
theorem existsMatrixFinrank_2 (b : Submodule K (ι → K)) :
    ∃ (t : Matrix ι (Fin (Module.finrank K b)) K) (s : Matrix (Fin (Module.finrank K b)) ι K), IsFrame b t s := by
  classical
  let e := (Module.finBasis K b).equivFun.symm
  let T : (Fin (Module.finrank K b) → K) →ₗ[K] (ι → K) := b.subtype ∘ₗ e.toLinearMap
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (b.subtype_injective.comp e.injective))
  refine ⟨LinearMap.toMatrix' T, LinearMap.toMatrix' S, ?_, fun j => ?_, fun v hvAux => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hS, LinearMap.toMatrix'_id]
  · exact (e (Pi.single j 1)).2
  · obtain ⟨c, rfl⟩ : ∃ c, T c = v := ⟨e.symm ⟨v, hvAux⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ← LinearMap.comp_apply S, hS, LinearMap.id_apply]
section Action
variable {W : Type} [AddCommGroup W] [Module K W] {κ : Type}
theorem arithmeticActionEq_27 (t : Matrix κ ι K) (v : ι → K) (w : W) : arAct W t (fun i => v i • w) = fun k => (t *ᵥ v) k • w := by
  funext k
  simp [arEqSum, mulVec, dotProduct, Finset.sum_smul, mul_smul]
theorem arithmeticActionEqSum_5 (t : Matrix κ ι K) (y : ι → W) : arAct W t y = ∑ j, fun k => t k j • y j := by
  funext k
  simp [arEqSum]
theorem arithmeticActionEq_85 (l : Module.Dual K W) (t : Matrix κ ι K) (x : ι → W) :
    (fun k => l (arAct W t x k)) = t *ᵥ fun i => l (x i) := by
  funext k
  simp [arEqSum, mulVec, dotProduct]
end Action
variable {M : FMS.{0} K} {b : Submodule K (ι → K)} {r : ℕ} {t : Matrix ι (Fin r) K} {s : Matrix (Fin r) ι K}
abbrev submodPowerSeries (b : Submodule K (ι → K)) (U : M.Sub Unit) : Submodule K (ι → M.toSMS.W) :=
  Submodule.span K {x | ∃ v ∈ b, ∃ w : M.toSMS.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w}
theorem subSmulMemMem {κ : Type} [Fintype κ] {U : M.Sub Unit} (v : κ → K) {w : M.toSMS.W}
    (hw : (fun _ : Unit => w) ∈ U.1) : (fun i => v i • w) ∈ (U.pow κ).1 :=
  Sub.evalSm3.2 fun i => U.1.smul_mem (v i) hw
theorem IsFrame.leAntisymmSubmodEq (h : IsFrame b t s) (U : M.Sub Unit) : ((U.pow (Fin r)).map t).1 = submodPowerSeries b U := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [arithmeticActionEqSum_5]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨_, h.wMembership_3 j, y j, Sub.evalSm3.1 hy j, rfl⟩
  · rintro _ ⟨v, hvAux, w, hw, rfl⟩
    exact ⟨_, subSmulMemMem (s *ᵥ v) hw, by rw [arithmeticActionEq_27, h.fix v hvAux]⟩
theorem IsFrame.subEqMul_2 (h : IsFrame b t s) (U : M.Sub Unit) : rank ((U.pow (Fin r)).map t : M.Sub ι) = r * rank U := by
  have ker : (Sub.comap t ⊥ : M.Sub (Fin r)) = ⊥ := bot_unique fun y hy => by
    have e : arAct M.toSMS.W t y = 0 := hy
    have := congrArg (arAct M.toSMS.W s) e
    rwa [arAct4, h.left_inv, arEqEval, map_zero] at this
  have := rankMapKer t (U.pow (Fin r))
  rw [ker, inf_bot_eq, FMS.rank_bot, add_zero, subEqCard2, Fintype.card_fin] at this
  exact this.symm
theorem dualIff_2 {U : M.Sub Unit} {x : ι → M.toSMS.W} :
    x ∈ submodPowerSeries b U ↔ x ∈ (U.pow ι).1 ∧ ∀ l : Module.Dual K M.toSMS.W, (fun i => l (x i)) ∈ b := by
  obtain ⟨t, s, h⟩ := existsMatrixFinrank_2 b
  rw [← h.leAntisymmSubmodEq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sub.arMemLe t U ⟨y, hy, rfl⟩, fun l => ?_⟩
    have e : (t *ᵥ fun j => l (y j)) = ∑ j, l (y j) • fun i => t i j := by
      funext i
      simp [mulVec, dotProduct, mul_comm]
    rw [arithmeticActionEq_85, e]
    exact b.sum_mem fun j _ => b.smul_mem _ (h.wMembership_3 j)
  · rintro ⟨hx, hl⟩
    refine ⟨arAct _ s x, Sub.arMemLe s U ⟨x, hx, rfl⟩, funext fun i => ?_⟩
    refine Module.eval_apply_injective K (LinearMap.ext fun l => ?_)
    have e := arithmeticActionEq_85 l t (arAct _ s x)
    rw [arithmeticActionEq_85 l s, h.fix _ (hl l)] at e
    exact congrFun e i
end APF.PPM.WittGeo.EvalQ
end
end
/- P.M32817 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {K : Type} [Field K] {M : FMS.{0} K}
namespace SASupp
variable {ι : Type} (G : SASupp M ι)
theorem univEqTop : G.midFldGt Set.univ = ⊤ := by rw [midFldGt, univEqOne2, Sub.aId4]
end SASupp
section monotoneL
variable {ι : Type} [Fintype ι]
theorem subEqEval (b : Submodule K (ι → K)) (U : M.Sub Unit) : ∃ S : M.Sub ι,
    S.1 = Submodule.span K {x | ∃ v ∈ b, ∃ w : M.toSMS.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w} :=
  let ⟨_, _, h⟩ := EvalQ.existsMatrixFinrank_2 b
  ⟨_, h.leAntisymmSubmodEq U⟩
def single2 (b : Submodule K (ι → K)) (U : M.Sub Unit) : M.Sub ι := (subEqEval b U).choose
private theorem singleEqEq_11 (b : Submodule K (ι → K)) (U : M.Sub Unit) : (single2 b U).1 = EvalQ.submodPowerSeries b U :=
  (subEqEval b U).choose_spec
theorem singleEqIffScalarColumnImage {b : Submodule K (ι → K)} {U : M.Sub Unit} {S : M.Sub ι} :
    single2 b U ≤ S ↔ ∀ v ∈ b, U.colImage v ≤ S := by
  rw [Sub.iffIffConst, singleEqEq_11, Submodule.span_le]
  exact ⟨fun h v hvAux x hx => h ⟨v, hvAux, Sub.scalarImIff.1 hx⟩, fun h x ⟨v, hvAux, hx⟩ => h v hvAux (Sub.scalarImIff.2 hx)⟩
theorem singleEqEq_5 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) : single2 (b ⊔ b') U = single2 b U ⊔ single2 b' U := by
  refine le_antisymm (singleEqIffScalarColumnImage.2 fun v hvAux x hx => ?_) (sup_le
    (singleEqIffScalarColumnImage.2 fun v hvAux => singleEqIffScalarColumnImage.1 le_rfl v (Submodule.mem_sup_left hvAux))
    (singleEqIffScalarColumnImage.2 fun v hvAux => singleEqIffScalarColumnImage.1 le_rfl v (Submodule.mem_sup_right hvAux)))
  obtain ⟨c, hc, c', hc', rfl⟩ := Submodule.mem_sup.1 hvAux
  obtain ⟨w, hw, rfl⟩ := Sub.scalarImIff.1 hx
  exact Submodule.mem_sup.2 ⟨_, singleEqIffScalarColumnImage.1 le_rfl c hc (Sub.scalarImIff.2 ⟨w, hw, rfl⟩),
    _, singleEqIffScalarColumnImage.1 le_rfl c' hc' (Sub.scalarImIff.2 ⟨w, hw, rfl⟩), funext fun i => (add_smul _ _ _).symm⟩
theorem singleEqEq_3 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) : single2 (b ⊓ b') U = single2 b U ⊓ single2 b' U :=
  Sub.ext fun x => by
    simp only [Sub.subMatEq, Submodule.mem_inf, singleEqEq_11, EvalQ.dualIff_2, forall_and]
    exact and_and_left
theorem singleEqRk (b : Submodule K (ι → K)) (U : M.Sub Unit) : rank (single2 b U) = Module.finrank K b * rank U := by
  obtain ⟨t, s, h⟩ := EvalQ.existsMatrixFinrank_2 b
  rw [← h.subEqMul_2 U]
  exact congrArg rank (Subtype.ext ((singleEqEq_11 b U).trans (h.leAntisymmSubmodEq U).symm))
end monotoneL
section Matrix2g
variable {κ : Type} [Fintype κ] {A B : M.Sub κ}
end Matrix2g
end APF.PPM.WittGeo
end
end
/- P.M91773 -/
section
end
/- P.M93406 -/
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace APF.ZeroNeTopSupMem
open SMS SMS.Sub CSys
variable {T : CSys} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' X Y : T.toSMS.Sub ι} {n : T.toSMS.Sub Unit}
theorem valueNonneg_80 {φ : ℝ} (h : T.scale φ T.o ≤ T.scale (-φ) T.o) : 0 ≤ φ := by
  have := (T.toLatSys.strictGtInt Unit).monotone
    (show (⟨_, hSTendstoMem φ smsSubMem2⟩ : T.L Unit) ≤ ⟨_, hSTendstoMem (-φ) smsSubMem2⟩ from h)
  simp only [intE6 _ smsSubMem2, Fintype.card_unit, Nat.cast_one] at this
  linarith
theorem relLeENNReal_6 (hS : T.IsPure S) (hS' : T.IsPure S') (h : S ≤ S') {φ : ℝ} (hφ : 0 ≤ φ)
    (hn : T.scale φ T.o ≤ n) : T.rel (T.scale (-φ) S') (n.pow ι) ≤
      ENNReal.ofReal (2 * φ * (T.locRank S' - T.locRank S)) + T.rel (T.scale (-φ) S) (n.pow ι) := by
  have ho : T.scale φ (T.o.pow ι) ≤ n.pow ι := by
    rw [univSupEq _ (T.L_le_C _ smsSubMem2)]
    exact relLe hn
  refine (T.relBd2 _ (T.scale (-φ) S ⊔ n.pow ι) _).trans (add_le_add ?_ (T.relE _ _).le)
  have hw := hS'.relLeReal2 hS (by positivity : 0 ≤ 2 * φ)
  rw [inf_eq_right.2 h, subA, ← relEqReal (-φ) hS'.1 ((T.C ι).sup_mem hS.1 (T.scaleC _ _ hSSIdMem)),
    supMemHSEq _ hS.1 (T.scaleC _ _ hSSIdMem), ← CSys.singleEqMul _ _ hSSIdMem, show -φ + 2 * φ = φ by ring] at hw
  exact (T.relBd _ (sup_le_sup_left ho _)).trans hw
end APF.ZeroNeTopSupMem
end
end
/- P.M88024 -/
section
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace APF.ZeroNeTopSupMem
open SMS SMS.Sub CSys
variable {T : CSys} {n : T.toSMS.Sub Unit}
variable {A A' B B' : T.toSMS.Sub Unit}
theorem oneLeCard (x x' : T.toLatSys.X) {φ : ℝ} (h₁ : T.scale φ T.o ≤ x.pt.1) (h₂ : x.pt.1 ≤ T.scale (-φ) T.o)
    (h₁' : T.scale φ T.o ≤ x'.pt.1) (h₂' : x'.pt.1 ≤ T.scale (-φ) T.o) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) := by
  have hφ := valueNonneg_80 (h₁.trans h₂)
  set c := (T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal with hc
  have hpos : ∀ r, 0 ≤ drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r := fun r =>
    (add_nonneg) (dropNonneg _ _ r) (dropNonneg _ _ r)
  have hle : ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r) ≤
      ∫ r in Ioi (0 : ℝ), (Iic (2 * φ)).indicator (fun _ => c) r := by
    refine integral_mono_of_nonneg (.of_forall hpos) ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Ioi]
      exact integrableOn_const measure_Ioc_lt_top.ne
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      by_cases hr' : r ≤ 2 * φ
      · rw [indicator_of_mem (mem_Iic.2 hr'), hc, ← dropEqRel x'.pt.2, ← dropEqRel x.pt.2]
        exact add_le_add (antitoneDrop x.pt.2 x'.pt.2 (le_of_lt hr)) (antitoneDrop x'.pt.2 x.pt.2 (le_of_lt hr))
      · have rA3 : φ + φ ≤ r := by linarith [not_le.1 hr']
        simp only [indicator_of_notMem  (show r ∉ Iic (2 * φ) from hr'), dropEqZero x'.pt.2 h₂ h₁' rA3,
          dropEqZero x.pt.2 h₂' h₁         rA3, add_zero, le_refl]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
    setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), smul_eq_mul] at hle
  rw [dist11, Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg hpos))]
  linarith
end APF.ZeroNeTopSupMem
end
end
/- P.M58991 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 ZeroNeTopSupMem
namespace CSys
variable (T : CSys) {ι κ : Type} [Fintype ι] [Fintype κ]
variable {T} {S S' : T.toSMS.Sub ι} {n n' : T.toSMS.Sub Unit}
theorem subLeMul_2 (hS : T.IsPure S) (hS' : T.IsPure S') (h : S ≤ S') (hn : n ∈ T.L Unit) {φ : ℝ}
    (hb : T.BddDegA n φ) : |T.limTop2 S' n - T.limTop2 S n| ≤ φ * (T.locRank S' - T.locRank S) := by
  have hφ := valueNonneg_80 (hb.1.trans hb.2)
  have h₁ : (T.rel (T.scale (-φ) S) (n.pow ι)).toReal ≤ (T.rel (T.scale (-φ) S') (n.pow ι)).toReal :=
    ENNReal.toReal_mono (relNe14 hS' hn _) (T.relBd3 ((monotoneA _ hS.1 hS'.1).2 h) _)
  have h₂ := ENNReal.toReal_le_add (relLeENNReal_6 hS hS' h hφ hb.1) ENNReal.ofReal_ne_top
    (relNe14 hS hn _)
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.2 (hSLe hS' h)))] at h₂
  rw [comapNeE hS hn hb.2, comapNeE hS' hn hb.2, comapNeEqRel3 hS hn, comapNeEqRel3 hS' hn, abs_le]
  constructor <;> linarith
theorem distLeRel (x x' : T.toLatSys.X) {φ : ℝ} (h : T.BddDegA x.pt.1 φ) (h' : T.BddDegA x'.pt.1 φ) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) :=
  oneLeCard x x' h.1 h.2 h'.1 h'.2
end CSys
end APF
end
end
/- P.M75980 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] {M : FMS.{0} K}
section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
end Ring
namespace Frobenius
variable (Λ : Frobenius K)
@[simp] theorem ackMembershipEqOne (f : ℕ) : (ackMem K).Q f = 1 := by simp [Q, ackMem]
end Frobenius
end BinFm
end APF
end
end
/- P.M86677 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] {M : FMS.{0} K}
section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
end Ring
namespace Frobenius
variable (Λ : Frobenius K)
@[simp] theorem ackMembershipEqS (f : ℕ) (s : OnePoint K) : (ackMem K).down f s = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.iterate_fixed rfl f)
end Frobenius
end BinFm
end APF
end
end
/- P.M38925 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] {M : FMS.{0} K}
namespace SatF
variable (𝔟 : SatF M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg
theorem matrixEq_317 {z : M.F} (h₀ : ∀ a ≤ 0, z.step a = ⊤) (h₁ : ∀ a > 1, z.step a = ⊥) :
    𝔟.intSubr g z = cPair (L2F.ofLatEl (𝔟.fiber (oneMat g))) z := by
  have hz : z.LowS (1 : ℕ) := ⟨fun a ha => h₀ a (by simp at ha; linarith), fun a ha => h₁ a (by simpa using ha)⟩
  rw [𝔟.step47 hg hz, L2F.stepE3, Nat.cast_one, sub_self,
    intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => ?_)
  · rw [stepA5, 𝔟.add212 hg (q := 1) (h₀ _ (by simpa using ha.2)), 𝔟.arCoordEq hg,
      ite_eq_right ha.1.not_ge]
    simp [FMS.subCardEq]
  · rcases le_or_gt a 0 with h | h
    · rw [h₀ a h, inf_top_eq, ite_eq_left h, sub_self]
    · rw [h₁ a (not_le.1 fun h' => ha ⟨h, h'⟩), inf_bot_eq, ite_eq_right h.not_ge, CRL.val_bot, sub_zero]
end SatF
end BinFm
end APF
end
end
/- P.M75561 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] {M : FMS.{0} K}
section PadicPure
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 lim3 : SatF M) (c c' : SaturatedFil M)
theorem SaturatedFil.stepHpEq {p p' : K × K} (hp : p ≠ 0) (hp' : p' ≠ 0) : (c.fiber p).rankMes = (c.fiber p').rankMes :=
  L2F.mesIciEq _ fun a => (L2F.rankstep _ a).trans (((c.step a).tendstoUniqueEq hp').trans ((c.step a).tendstoUniqueEq hp).symm)
include hg
theorem SatF.matrixEq_154 {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.intSubr g z = cPair (L2F.ofLatEl (𝔟.fiber (oneMat g))) z := by
  have rk : FMS.rank (𝔟.fiber (oneMat g)) = 𝔟.rank := 𝔟.tendstoUniqueEq fun h => hg (by
    rw [oneMat, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])
  have mvPPoly4 := 𝔟.matrixEq_317 hg (z := z.shift (-a))
    (fun b hb => top_le_iff.1 (h₀ ▸ z.anti (by linarith))) fun b hb => h₁ _ (by linarith)
  rw [𝔟.natAbsEqAdd2 hg, L2F.matE26, L2F.matIdEq, FMS.subCardEq, rk] at mvPPoly4
  exact add_right_cancel mvPPoly4
end PadicPure
end BinFm
end APF
end
end
/- P.M21712 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
namespace CSys
namespace Action
variable {T : CSys} {Γ : Type} [Group Γ] (a : T.Action Γ) {ι κ : Type} [Fintype ι] [Fintype κ]
  {S S' : T.Sub ι}
theorem existsToFunInvFun : ∃ mv : Γ →* (T.X ≃ᵢ T.X), ∀ g n, mv g n = a.shiftBdSubty g n := by
  let e : Γ → (T.X ≃ᵢ T.X) := fun g =>
    { toFun := a.shiftBdSubty g
      invFun := a.shiftBdSubty g⁻¹
      left_inv := fun n => by rw [← mul475, inv_mul_cancel, nE21]
      right_inv := fun n => by rw [← mul475, mul_inv_cancel, nE21]
      isometry_toFun := a.iso3 g }
  exact ⟨MonoidHom.mk' e fun g h => IsometryEquiv.ext (a.mul475 g h), fun _ _ => rfl⟩
end Action
end CSys
end APF
end
end
/- P.M09174 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
theorem RLat.subStrictBound_5 {L : Type*} [Lattice L] [RLat L] {D : Set L} {x : L}
    (dir : DirectedOn (· ≤ ·) D) (ne : D.Nonempty) (h : IsLUB D x) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ∈ D, val x - val n < ε := by
  obtain ⟨b, hb, hvAux⟩ := RLat.exIsLUB dir ne
    ⟨val x, Set.forall_mem_image.2 fun a ha => RLat.strictMonotoneLe (h.1 ha)⟩
  obtain rfl : b = x := hb.unique h
  obtain ⟨_, ⟨n, hn, rfl⟩, lt, -⟩ := hvAux.exists_between (sub_lt_self _ hε)
  exact ⟨n, hn, sub_lt_comm.1 lt⟩
namespace CSys
variable {T : CSys}
structure DerMid (T : CSys) (P : Set (T.Sub Unit)) : Prop where
  mem : ∀ n ∈ P, n ∈ T.L Unit
  bdd : ∀ n ∈ P, ∃ φ, T.BddDegA n φ
  sup : ∀ n ∈ P, ∀ n' ∈ P, n ⊔ n' ∈ P
  inf : ∀ n ∈ P, ∀ n' ∈ P, n ⊓ n' ∈ P
  rkEqSm : ∀ n ∈ P, ∀ ϑ, T.scale ϑ n ∈ P
  ne : P.Nonempty
theorem nMem : T.o ∈ T.L Unit := nId T.o ▸ T.pow_mem Unit
theorem lubMem : T.o ∈ T.C Unit := T.L_le_C Unit nMem
theorem BddDegA.mono {n : T.Sub Unit} {φ φ' : ℝ} (h : T.BddDegA n φ) (le : φ ≤ φ') : T.BddDegA n φ' :=
  ⟨(subNonnegLe le lubMem).trans h.1, h.2.trans (subNonnegLe (neg_le_neg le) lubMem)⟩
theorem relEqIntegralEq {ι : Type} [Fintype ι] {S S' : T.Sub ι} (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι)
    (h : S' ≤ S) : (T.rel S S').toReal = T.toLatSys.logIdx S - T.toLatSys.logIdx S' := by
  rw [← comapNeEqInt hS hS', comapNe, T.rel_eq_zero_of_le h, ENNReal.toReal_zero, sub_zero]
theorem shiftE2 (s : ℝ) (x : T.X) : (x.shift s).pt.1 = T.scale (-s) x.pt.1 := by
  rw [T.scale_eq_shift_neg, neg_neg]
  rfl
namespace DerMid
variable {P : Set (T.Sub Unit)} (h : T.DerMid P)
include h
theorem xIndep {x : T.X} {φ : ℝ} (hφ : x.pt.1 ≤ T.scale (-φ) T.o) (ne : ∃ n ∈ P, n ≤ x.pt.1)
    (lub : ∀ b : T.L Unit, (∀ n ∈ P, n ≤ x.pt.1 → n ≤ b.1) → x.pt ≤ b) :
    x ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨n₀, h₀, hLe_70⟩ := ne
  obtain ⟨φ₀, hφ₀⟩ := h.bdd n₀ h₀
  obtain ⟨ψ, hLub, hψ, hEvalEqZero_2⟩ : ∃ ψ, 0 < ψ ∧ φ ≤ ψ ∧ φ₀ ≤ ψ :=
    ⟨max (max φ φ₀) 1, lt_max_of_lt_right one_pos, by simp, by simp⟩
  have bdd : ∀ n, n₀ ≤ n → n ≤ x.pt.1 → T.BddDegA n ψ := fun n h₁ h₂ =>
    ⟨(subNonnegLe hEvalEqZero_2 lubMem).trans (hφ₀.1.trans h₁), (h₂.trans hφ).trans (subNonnegLe (neg_le_neg hψ) lubMem)⟩
  let D : Set (T.L Unit) := {n | n.1 ∈ P ∧ n₀ ≤ n.1 ∧ n.1 ≤ x.pt.1}
  have dir : DirectedOn (· ≤ ·) D := fun a ha b hb =>
    ⟨a ⊔ b, ⟨h.sup _ ha.1 _ hb.1, ha.2.1.trans (le_sup_left : a.1 ≤ a.1 ⊔ b.1), sup_le ha.2.2 hb.2.2⟩,
      le_sup_left, le_sup_right⟩
  have isLUB : IsLUB D x.pt := by
    refine ⟨fun a ha => ha.2.2, fun b hb => lub b fun n hn le => ?_⟩
    have mem : (⟨n ⊔ n₀, h.mem _ (h.sup _ hn _ h₀)⟩ : T.L Unit) ∈ D := ⟨h.sup _ hn _ h₀, le_sup_right, sup_le le hLe_70⟩
    exact (le_sup_left : n ≤ n ⊔ n₀).trans (hb mem)
  have neZeroAux_7 : D.Nonempty := ⟨⟨n₀, h.mem _ h₀⟩, h₀, le_rfl, hLe_70⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨n, ⟨hn, low, up⟩, lt⟩ :=
    RLat.subStrictBound_5 dir neZeroAux_7 isLUB (by positivity : 0 < ε ^ 2 / (4 * ψ))
  obtain ⟨x', hx'⟩ := mvPId10 n.2 (bdd _ low up)
  rw [← hx'] at hn low up
  refine ⟨x', hn, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  refine (distLeRel x x' (bdd _ hLe_70 le_rfl) (bdd _ low up)).trans_lt ?_
  rw [T.rel_eq_zero_of_le up, relEqIntegralEq x.pt.2 x'.pt.2 up, ENNReal.toReal_zero, add_zero,
    ← lt_div_iff₀' (by positivity), hx']
  exact lt
theorem closureMembership_4 {x x' : T.X} (hx : x.pt.1 ∈ P) (hx' : x'.pt.1 ∈ P) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    geodesicPt x x' τ ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨φ, hφ⟩ := h.bdd _ hx
  obtain ⟨φ', hφ'⟩ := h.bdd _ hx'
  have lub := L2Pt.isLUBGtShift x x' hτ
  have mem : ∀ s : ℝ, (ShiftLat.shift (τ * s) x.pt ⊓ ShiftLat.shift (-(1 - τ) * s) x'.pt).1 ∈ P := fun s =>
    h.inf _ (shiftE2 (τ * s) x ▸ h.rkEqSm _ hx _) _ (shiftE2 (-(1 - τ) * s) x' ▸ h.rkEqSm _ hx' _)
  refine h.xIndep (φ := max φ φ') ?_ ⟨_, mem 0, lub.1 ⟨0, rfl⟩⟩ fun b hb => lub.2 ?_
  · refine @lub.2 ⟨_, hSTendstoMem _ nMem⟩ ?_
    rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with hs | hs
    · have := x.monotoneGtShift (mul_nonpos_of_nonneg_of_nonpos hτ.1 hs)
      simp only [ShiftLat.shiftEqA] at this
      exact (inf_le_left.trans this).trans (hφ.mono (le_max_left _ _)).2
    · have := x'.monotoneGtShift (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hτ.2)) hs)
      simp only [ShiftLat.shiftEqA] at this
      exact (inf_le_right.trans this).trans (hφ'.mono (le_max_right _ _)).2
  · rintro _ ⟨s, rfl⟩
    exact hb _ (mem s) (lub.1 ⟨s, rfl⟩)
theorem closureMembership_2 : ClNonemp (closure {x : T.X | x.pt.1 ∈ P}) := by
  refine ⟨isClosed_closure, ?_, ?_⟩
  · intro x hx x' hx' τ hτ
    obtain ⟨a, ha, hMemClosureIffSeqLimit_3⟩ := mem_closure_iff_seq_limit.1 hx
    obtain ⟨a', ha', hHaMemClosureIffSeqLimit⟩ := mem_closure_iff_seq_limit.1 hx'
    exact isClosed_closure.mem_of_tendsto (tendstoGt7 hMemClosureIffSeqLimit_3 hHaMemClosureIffSeqLimit tendsto_const_nhds (fun _ => hτ) hτ)
      (.of_forall fun i => h.closureMembership_4 (ha i) (ha' i) hτ)
  · obtain ⟨n, hn⟩ := h.ne
    obtain ⟨φ, hφ⟩ := h.bdd n hn
    obtain ⟨x, hx⟩ := mvPId10 (h.mem n hn) hφ
    exact ⟨x, subset_closure (hx ▸ hn :)⟩
theorem xMemClosure {x : T.X} (hx : x ∈ closure {x : T.X | x.pt.1 ∈ P}) (h0 : T.toLatSys.logIdx x.pt.1 = 0) :
    x ∈ closure {x' ∈ {x : T.X | x.pt.1 ∈ P} | T.toLatSys.logIdx x'.pt.1 = 0} := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 hx
  have rank : ShiftLat.rank (T.L Unit) = 1 := Nat.cast_one
  have intE : Tendsto (fun i => (a i).intE) atTop (𝓝 0) := h0 ▸ (L2Pt.contInt.tendsto x).comp lim
  refine mem_closure_of_tendsto (f := fun i => (a i).shift (-(a i).intE)) (b := atTop) ?_ (.of_forall fun i => ⟨?_, ?_⟩)
  · refine lim.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (by simpa using intE.abs))
    refine (sq_le_sq₀ dist_nonneg (abs_nonneg _)).1 ?_
    rw [dist_comm, L2Pt.dist43, rank]
    simp
  · exact (shiftE2 _ _ ▸ h.rkEqSm _ (ha i) _ :)
  · change ((a i).shift (-(a i).intE)).intE = 0
    rw [L2Pt.int9, rank, mul_one, add_neg_cancel]
end DerMid
end CSys
end APF
end
end
/- P.M88228 -/
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace APF.DepCondL
open SMS SMS.Sub
universe u
variable {R : Type} [CommRing R] {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']
section PP
variable {M : SMS.{u} R}
theorem matEqInl (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    isUnitGtElim (Matrix.fromCols v v') U = isUnitGtElim v (fun i => U (.inl i)) ⊔ isUnitGtElim v' fun i => U (.inr i) := by
  classical
  simp only [isUnitGtElim, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
end PP
variable {N : LatSys.{u} R}
end APF.DepCondL
end
end
/- P.M17746 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
namespace CSys
variable {C : CSys} {ι : Type} [Fintype ι] {S S' : C.Sub ι}
private theorem app8 (φ : ℝ) : C.scale φ (C.o.pow ι) = C.toLatSys.sub45 φ ι := C.scale_eq_shift_neg φ ⟨_, C.pow_mem ι⟩
private theorem sE16 (hS : S ∈ C.C ι) (hS' : S' ∈ C.C ι) (h : ∀ φ : ℕ, C.subA φ S = C.subA φ S') : S = S' :=
  le_antisymm (sBd hS hS' fun φ => h φ ▸ le_sup_left) (sBd hS' hS fun φ => h φ ▸ le_sup_left)
private theorem sub22 (t φ : ℝ) (hS : S ∈ C.C ι) : C.subA φ (C.scale t S) = C.scale t (C.subA (φ - t) S) :=
  C.scale_sup_scale t φ S hS
private theorem appEqSupEqLeftEq {φ : ℝ} (h : 0 ≤ φ) : C.subA φ C.o = C.o := by
  rw [subA, app8, sup_eq_left]
  simpa only [DepCondL.negZeroEq, SMS.Sub.nId] using DepCondL.antitoneGt (N := C.toLatSys) (ι := Unit) h
end CSys
namespace PreShift
variable {T : Type} [Preorder T] (τ : PreShift T)
namespace Real
variable {τ} (R : τ.Real)
private theorem leAntisymmMonoEq_2 {l l' : T} (h : AntisymmRel (· ≤ ·) l l') : R.U l = R.U l' :=
  le_antisymm (R.mono h.1) (R.mono h.2)
private theorem submodSystemEq_29 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) (φ : κ → ℝ)
    (l' : κ ⊕ κ → T) (h₁ : ∀ i, R.U (l' (.inl i)) = R.U (l i)) (h₂ : ∀ i, R.U (l' (.inr i)) = R.C.scale (φ i) R.C.o) :
    (SMS.Sub.isUnitGtElim v fun i => R.C.subA (φ i) (R.U (l i))) = SMS.Sub.isUnitGtElim (Matrix.fromCols v v) fun i => R.U (l' i) := by
  simp only [DepCondL.matEqInl, h₁, h₂, CSys.subA, DepCondL.unfoldUniv, SMS.Sub.nId]
private theorem int7 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l l' : κ → T}
    (hl : (SMS.Sub.isUnitGtElim v fun i => R.U (l i)) ∈ R.C.L ρ) (hl' : (SMS.Sub.isUnitGtElim v fun i => R.U (l' i)) ∈ R.C.L ρ)
    (h : ∀ φ, τ.r φ v l = τ.r φ v l') :
    R.C.toLatSys.logIdx (SMS.Sub.isUnitGtElim v fun i => R.U (l i)) = R.C.toLatSys.logIdx (SMS.Sub.isUnitGtElim v fun i => R.U (l' i)) :=
  tendsto_nhds_unique (CSys.tendstoGtInt hl)
    ((CSys.tendstoGtInt hl').congr fun φ => by rw [R.value, R.value, h])
end Real
theorem Real.subEqApp {τ : PreShift T} (R : τ.Real) {Γ : Type} [Group Γ] (ψ : Γ → T → T)
    (one : ∀ l, AntisymmRel (· ≤ ·) (ψ 1 l) l)
    (mul : ∀ g h l, AntisymmRel (· ≤ ·) (ψ (g * h) l) (ψ g (ψ h l)))
    (base : ∀ g, AntisymmRel (· ≤ ·) (ψ g τ.o) τ.o)
    (shift : ∀ g ϑ l, AntisymmRel (· ≤ ·) (ψ g (τ.sh ϑ l)) (τ.sh ϑ (ψ g l)))
    (val : ∀ g φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
      τ.r φ v (fun i => ψ g (l i)) = τ.r φ v l) :
    ∃ a : R.C.Action Γ, ∀ g l, a.app g (R.U l) = R.U (ψ g l) := by
  have hsh : ∀ g t l, R.U (ψ g (τ.sh (-t) l)) = R.C.scale t (R.U (ψ g l)) := fun g t l => by
    rw [R.leAntisymmMonoEq_2 (shift g _ l), R.hEq6, neg_neg]
  have hIcoInclusion : ∀ t φ l, R.C.subA (φ + t) (R.C.scale t (R.U l)) = R.C.scale t (R.C.subA φ (R.U l)) := fun t φ l => by
    rw [CSys.sub22 _ _ (R.mem l), add_sub_cancel_right]
  obtain ⟨a, ha⟩ := R.C.subEqApp (fun p : T × ℝ => R.C.subA p.2 (R.U p.1)) R.gen (fun g p => (ψ g p.1, p.2))
    (fun p => by simp only [R.leAntisymmMonoEq_2 (one p.1)]) (fun g h p => by simp only [R.leAntisymmMonoEq_2 (mul g h p.1)])
    (fun g ρ κ _ _ v α hvAux => by
      let l : κ ⊕ κ → T := Sum.elim (fun i => (α i).1) fun i => τ.sh (-(α i).2) τ.o
      have e₁ := R.submodSystemEq_29 v (fun i => (α i).1) (fun i => (α i).2) l (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, R.hEq6, neg_neg, R.unitA]
      have e₂ := R.submodSystemEq_29 v (fun i => ψ g (α i).1) (fun i => (α i).2) (fun i => ψ g (l i)) (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, hsh, R.leAntisymmMonoEq_2 (base g), R.unitA]
      rw [e₁, e₂]
      exact R.int7 _ (e₂ ▸ R.C.toLatSys.smsMem hvAux fun i => R.gen.1 (_, _))
        (e₁ ▸ R.C.toLatSys.smsMem hvAux fun i => R.gen.1 (_, _)) fun φ => val g φ _ l)
    ⟨(τ.o, 0), by rw [R.unitA, CSys.appEqSupEqLeftEq le_rfl], fun g => by
      simp only [R.leAntisymmMonoEq_2 (base g), R.unitA, CSys.appEqSupEqLeftEq le_rfl]⟩
    fun t p => ⟨(τ.sh (-t) p.1, p.2 + t), by simp only [R.hEq6, neg_neg, hIcoInclusion], fun g => by simp only [hsh, hIcoInclusion]⟩
  refine ⟨a, fun g l => CSys.sE16 (a.mem g _ (R.mem l)) (R.mem _) fun φ => ?_⟩
  rw [← ha g (l, φ), CSys.subA, CSys.subA, a.sup g _ (R.mem l) _ (R.C.scaleC _ _ CSys.hSSIdMem),
    a.scale g _ _ CSys.hSSIdMem, a.o]
end PreShift
end APF
end
end
/- P.M18843 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
namespace GeoPlace
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏)
def placeAux_4 (T : CSys) (hm : totalRank 𝔏 = 1) (grpOver : 𝔏 →o T.toSMS.Sub Unit)
    (pure : ∀ S, T.IsPure (grpOver S)) (hGrpOver4 : ∀ S, T.locRank (grpOver S) = val S) : GeoPlace 𝔏 where
  T := T
  totalRank_eq_one := hm
  realize := grpOver
  pure := pure
  rank_realize := hGrpOver4
  B := Set.univ
  closedConvex := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨L2Pt.o, trivial⟩⟩
  realizeFiltration := (T.contGtOver hm grpOver pure hGrpOver4).choose
  realizeFiltration_mem _ := trivial
  continuous_realizeFiltration := (T.contGtOver hm grpOver pure hGrpOver4).choose_spec.1
  isLUB_realizeFilt := (T.contGtOver hm grpOver pure hGrpOver4).choose_spec.2
open CSys.ClCmp
private def pre : v.T.ClCmp 𝔏 := ⟨v.totalRank_eq_one, v.realize, v.pure, v.rank_realize⟩
theorem subEqBot : v.realize ⊥ = ⊥ := v.pre.subEqBot
theorem intMem (y : L2F 𝔏) : v.isUnitIffEval y ∈ v.B := v.realizeFiltration_mem _
theorem integralEqEq_5 : ClNonemp {n ∈ v.B | v.intE n = 0} :=
  v.closedConvex.eval24 (L2Pt.integralEqEq_5 ⟨L2Pt.o, v.intEqZero⟩) ⟨v.isUnitIffEval 0, v.intMem 0, v.intEq ▸ v.intEqZero⟩
end GeoPlace
end APF
end
end
/- P.M98024 -/
section
end
/- P.M28359 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
theorem AGG.eEqMass (A : AGG) {k} (E E' E'' : BinFm.Data A.M k) (I I' : Finset MAI) (hI : Disjoint I I')
    (h : ∀ v a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) Unit ((E.z v).step a))
    (h' : ∀ v a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I') Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = (APF.RMA.box (E.z v) (E'.z v))) (p : ℚ × ℚ) (hp : p ≠ 0) :
    (E''.h A.mass).fiber p = (APF.RMA.box ((E.h A.mass).fiber p) ((E'.h A.mass).fiber p)) :=
  BinFm.add (fun S T hS hT => A.prod I I' hI S T hS hT) E E' E'' h h' hg hz p hp
end APF
end
end
/- P.M50673 -/
section
open scoped ENNReal
noncomputable section
namespace APF.EvalNeZero
open SMS SMS.Sub
variable (A : AGG) {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)
theorem comapSubmodEqBot_9 [DecidableEq ι] {q : ℤ} (hq : q ≠ 0) {X : (A.pl ℓ).T.toSMS.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) :
    X ⊓ comap (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  have hK := (A.pl ℓ).T.inf_comap_mem_C (q • (1 : Matrix ι ι ℤ)) X hX ⊥ ((A.pl ℓ).T.bot_mem' ι)
  refine le_bot_iff.1 ((iffStrictSub (padicValInt ℓ q) hK ((A.pl ℓ).T.bot_mem' ι)).1 ?_)
  rw [← A.map_smul_eq_scale_padicValInt ℓ _ hK q hq, subEqBot4]
  exact comapSmIff3.2 inf_le_right
theorem comapSubmodEqBot_6 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X : (A.pl ℓ).T.toSMS.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ comap t ⊥ = ⊥ := by
  classical
  obtain ⟨s, q, hq, e⟩ := mulEqFactorial_2 ht
  refine le_bot_iff.1 ((inf_le_inf_left X ?_).trans (comapSubmodEqBot_9 A ℓ hq hX).le)
  rw [← e, ← comapEqV]
  exact monotoneSetoid t bot_le
theorem relEq_60 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X Y : (A.pl ℓ).T.toSMS.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) (hY : Y ∈ (A.pl ℓ).T.C ι) :
    (A.pl ℓ).T.rel (X.map t) (Y.map t) = (A.pl ℓ).T.rel X Y :=
  (A.pl ℓ).T.rel31 t (comapSubmodEqBot_6 A ℓ ht (((A.pl ℓ).T.C ι).sup_mem hX hY))
variable [DecidableEq ι]
theorem injectiveMulVec_5 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : Function.Injective p.mulVec := fun v w h =>
  sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hp (by rw [Matrix.mulVec_sub, h, sub_self]))
theorem relEq_35 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {Y : (A.pl ℓ).T.toSMS.Sub ι} (hY : Y ∈ (A.pl ℓ).T.C ι)
    (h : Y ≤ (A.pl ℓ).T.o.pow ι) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (Y.map p) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) + (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) Y := by
  rw [(A.pl ℓ).T.rel_add (monoE p h) (arMemLe p _),
    relEq_60 A ℓ (injectiveMulVec_5 hp) (hSSIdMem _) hY]
theorem relEqPadicValInt_2 {q : ℤ} (hq : q ≠ 0) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow Unit)
    (((A.pl ℓ).T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ))) = (padicValInt ℓ q : ℕ) := by
  rw [A.map_smul_eq_scale_padicValInt ℓ _ (hSSIdMem _) q hq, relEqReal22 _ (Nat.cast_nonneg _)]
  simp
theorem matrixEq_650 {R : Type} [CommRing R] {M : SMS.{0} R} (U : M.Sub Unit) (i : ι) (q : R) :
    (pow ι U).map (Matrix.diagonal (Function.update 1 i q)) =
      pow ι U ⊓ ((pow Unit U).map (q • (1 : Matrix Unit Unit R))).comap (mat76 R fun _ => i) := by
  have hact : ∀ x : ι → M.W,
      arAct M.W (Matrix.diagonal (Function.update 1 i q)) x = Function.update x i (q • x i) := fun x => by
    funext k
    by_cases hk : k = i <;> simp [arEqSum, Matrix.diagonal_apply, hk]
  refine le_antisymm (le_inf (arMemLe _ _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun _ => x i, evalSm3.2 fun _ => evalSm3.1 hx i, ?_⟩
    funext u
    simp [actE, arAct19, hact]
  · rintro y ⟨hy, z, hz, e⟩
    refine ⟨Function.update y i (z ()), evalSm3.2 fun k => ?_, ?_⟩
    · by_cases hk : k = i
      · simpa [hk] using evalSm3.1 hz ()
      · simpa [hk] using evalSm3.1 hy k
    · have := congrFun e ()
      simp only [actE, arEqEval, arAct19, Pi.smul_apply] at this
      simp [hact, this]
theorem relEqPadicValInt {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) = (padicValInt ℓ p.det : ℕ) := by
  have := Fact.mk ℓ.2
  have hmul : ∀ a b : Matrix ι ι ℤ, a.det ≠ 0 →
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map (a * b)) =
        (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map a) +
          (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map b) := fun a b ha => by
    rw [← hIdL, relEq_35 A ℓ ha ((A.pl ℓ).T.map_mem_C b _ (hSSIdMem _)) (arMemLe b _)]
  refine hdiagDiagonal (fun p => (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) =
    (padicValInt ℓ p.det : ℕ)) ?_ (fun i q hq => ?_) (fun i j c hij => ?_) (fun a b ha hb h h' => ?_)
    (fun c a hc ha h h' => ?_) hp
  · simp [Sub.matEqS, MSys.relEqZero2]
  · have hsplit : mat76 ℤ (fun _ : Unit => i) * (mat76 ℤ fun _ : Unit => i).transpose = 1 :=
      matEqOne21 (Function.injective_of_subsingleton _)
    rw [matrixEq_650, MSys.rel_inf, ← MSys.rel6, powEqObj hsplit, relEqPadicValInt_2 A ℓ hq]
    simp [Finset.prod_update_of_mem]
  · have hinv : Matrix.transvection i j c * Matrix.transvection i j (-c) = 1 := by
      rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero]
    simp [powEqObj hinv, MSys.relEqZero2, Matrix.det_transvection_of_ne i j hij]
  · rw [hmul a b ha, h, h', Matrix.det_mul, padicValInt.mul ha hb, Nat.cast_add]
  · have hc' : (c • (1 : Matrix ι ι ℤ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ hc
    rw [← one_mul a, ← smul_mul_assoc, hmul _ a hc', h, Matrix.det_mul, padicValInt.mul hc' ha, Nat.cast_add] at h'
    exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).1 h'
end APF.EvalNeZero
end
end
/- P.M78089 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
variable {A : AGG} {ι κ : Type} [Fintype ι] [Fintype κ]
variable {y z : A.M.F}
theorem atTopSubmodSystem {S : A.M.Sub ι} (h : A.StepGen S) :
    ∀ᶠ I : Finset MAI in atTop, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) ι S := by
  induction h with
  | gen h =>
    obtain ⟨x, a, ⟨I, hx⟩, rfl⟩ := h
    filter_upwards [eventually_ge_atTop I] with I' hI' using .gen ⟨x, a, ⟨I, hx⟩, hx.elimFin hI', rfl⟩
  | bot ι => exact .of_forall fun _ => .bot ι
  | inf _ _ h h' => filter_upwards [h, h'] with I h h' using h.inf h'
  | sup _ _ h h' => filter_upwards [h, h'] with I h h' using h.sup h'
  | map t _ h => filter_upwards [h] with I h using h.map t
  | comap t _ h => filter_upwards [h] with I h using h.comap t
theorem IsFinGenerated.exElimInrSr (h : A.IsFinGenerated y) :
    ∃ I : Finset MAI, ∀ I' ⊇ I, ∀ a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I') Unit (y.step a) := by
  have all : ∀ᶠ I : Finset MAI in atTop, ∀ S ∈ Set.range y.step, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) Unit S :=
    (eventually_all_finite h.1).2 (Set.forall_mem_range.2 fun a => atTopSubmodSystem (h.2 a))
  obtain ⟨I, hI⟩ := eventually_atTop.1 all
  exact ⟨I, fun I' hI' a => hI I' hI' _ ⟨a, rfl⟩⟩
variable (P : Nat.Primes)
theorem resEq_24 (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.reduceFil P (y.discretize δ θ hδ) = (A.reduceFil P y).discretize δ θ hδ := rfl
theorem resEq_18 {x : PathP MAI} (h : x.FSF) : A.reduceFil P (A.F x) = (A.res P).F x :=
  L2F.ext (funext fun a => A.red_step_F P x a h)
theorem resEq_20 (y : A.M.F) : (A.reduceFil P y).rankMes = y.rankMes := L2F.stepIdEq _ _ _ y
end AGG
end APF
end
end
/- P.M69642 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
variable (A : AGG)
variable {A}
end AGG
def AGG.SmSmH2 (A : AGG) (lam : ℕ → ℕ) (c : ℕ) (y : ℕ → A.M.F) : Prop :=
  ∀ J, A.IsFinGenerated (y J) ∧ BinFm.IntStep (y J) (c * lam J)
namespace ArakDeg
open AGG
variable {A : AGG} (d : ArakDeg A) {ι κ : Type} [Fintype ι] [Fintype κ]
variable (C : ℝ)
structure UltrafilterLamPlaceClsData (𝒰 : Ultrafilter ℕ) (u lam : ℕ → ℕ) where
  𝔏 : Type
  [rk : CRL 𝔏]
  v : GeoPlace 𝔏
  cls : (ℕ → A.M.F) → L2F 𝔏
  mv : (ℕ → renamingGroup MAI) →* (v.T.toLatSys.X ≃ᵢ v.T.toLatSys.X)
  subsemiringDepMemOfEqOfMemMem : ∀ g, ∀ n ∈ v.B, mv g n ∈ v.B
  hIntegralEqEq : ∀ g n, v.intE (mv g n) = v.intE n
  oEq : ∀ g, mv g L2Pt.o = L2Pt.o
  tendstoGtMatrix_4 : ∀ c y z, A.SmSmH2 lam c y → A.SmSmH2 lam c z →
    Tendsto (fun J => cPair (y J) (z J) / (lam J : ℝ) ^ 2) 𝒰 (𝓝 (cPair (cls y) (cls z)))
  tendstoGtLam_10 : ∀ c y, A.SmSmH2 lam c y → Tendsto (fun J => (y J).mom1 / lam J) 𝒰 (𝓝 (cls y).mom1)
  idealInclusionEq_7 : ∀ c y z, A.SmSmH2 lam c y → A.SmSmH2 lam c z → cls (fun J => (APF.RMA.box (y J) (z J))) = (APF.RMA.box (cls y) (cls z))
  tendstoGtDist_4 : ∀ c y z (ξ : ℝ≥0), A.SmSmH2 lam c y → A.SmSmH2 lam c z →
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) 𝒰 (𝓝 (dist (ξ • cls y) (cls z)))
  artinLSeriesEq : ∀ c y (g : ℕ → renamingGroup MAI), A.SmSmH2 lam c y →
    v.isUnitIffEval (cls fun J => A.toGsGeo.actFil (g J) (y J)) = mv g (v.isUnitIffEval (cls y))
  sumCongrEq : ∀ c y (g : ℕ → renamingGroup MAI) n, A.SmSmH2 lam c y →
    v.b (cls fun J => A.toGsGeo.actFil (g J) (y J)) (mv g n) = v.b (cls y) n
  naturalAux_18 : ∀ (c : ℕ) (y z : ℕ → A.M.F) (R' R : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ≥0),
    (∀ J, A.IsFinGenerated (y J) ∧ A.IsFinGenerated (z J) ∧ BinFm.IntStep (y J) (R' J) ∧ BinFm.IntStep (z J) (R J) ∧
      R' J ≤ c * lam J ∧ R J ≤ c * lam J ∧ 1 ≤ |x J|) →
    Tendsto (fun J => Real.log |(x J : ℝ)| / Real.log (u J)) 𝒰 (𝓝 ξ) →
    Tendsto (fun J => d.logBd16 (y J) (z J) (R' J) (R J) (x J) / ((lam J : ℝ) ^ 2 * Real.log (u J))) 𝒰
      (𝓝 (v.b (cls y) (v.isUnitIffEval (ξ • cls z))))
  lamAux_30 : ∀ c y z (κ : ℝ), A.SmSmH2 lam c y → A.SmSmH2 lam c z →
    (∀ᶠ J in (𝒰 : Filter ℕ), d.primesLog (y J) (z J) ≤ κ * ((lam J : ℝ) ^ 2 * Real.log (u J))) →
    ∀ n ∈ v.B, v.intE n = 0 → v.b (cls y) n + v.b (cls z) n - κ ≤ v.b (APF.RMA.box (cls y) (cls z)) n
private abbrev fieldProjectionType69642 {T : Sort*} (_ : T) := T
instance fieldProjection69642Aux1Part0 : fieldProjectionType69642 @UltrafilterLamPlaceClsData.rk := @UltrafilterLamPlaceClsData.rk
end ArakDeg
end APF
end
end
/- P.M50779 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
variable {A : AGG} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (ℓ : Nat.Primes)
open SMS SMS.Sub
section Cast
variable (R : Type) [CommRing R]
omit [Fintype ι] [Fintype μ] in
private theorem cast3 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matZ R (s * t) = matZ R s * matZ R t :=
  Matrix.map_mul (f := Int.castRingHom R)
end Cast
private theorem evalNeE (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ratIm (s * t) S = ratIm s (ratIm t S) := by
  rw [ratIm, cast3, ← Sub.hIdL]
private theorem appE4 (S : A.M.Sub ι) : (A.pl ℓ).T.IsPure (A.realize ℓ S) := (A.isPurerank ℓ S).1
private theorem mvPNeIsHom (S : A.M.Sub ι) : A.realize ℓ S ∈ (A.pl ℓ).T.C ι := (appE4 ℓ S).1
private theorem stepLeN (S : A.M.Sub ι) : A.realize ℓ S ≤ (A.pl ℓ).T.o.pow ι := (appE4 ℓ S).2.1
theorem mulEqPadicValInt [DecidableEq ι] {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {t : Matrix ι κ ℤ} {S : A.M.Sub κ}
    (hS : ratIm t S = ⊤) :
    A.localReal ℓ (p * t) S = A.localReal ℓ t S + (padicValInt ℓ p.det : ℕ) := by
  have hq : IsUnit (matZ ℚ p).det := by
    rw [matZ, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have hS' : ratIm (p * t) S = ⊤ := by
    rw [evalNeE, hS]
    exact Sub.subEqTop5 (Matrix.mul_nonsing_inv _ hq)
  have hle : (A.realize ℓ S).map t ≤ (A.pl ℓ).T.o.pow ι := (A.map_realize_le ℓ t S).trans (stepLeN ℓ _)
  unfold ratIm at hS hS'
  rw [localReal, localReal, hS, hS', subE2, ← Sub.hIdL,
    EvalNeZero.relEq_35 A ℓ hp ((A.pl ℓ).T.map_mem_C t _ (mvPNeIsHom ℓ S)) hle, EvalNeZero.relEqPadicValInt A ℓ hp, add_comm]
variable (P : Nat.Primes)
end AGG
end APF
end
end
/- P.M66627 -/
section
open scoped BigOperators ENNReal
noncomputable section
namespace APF
namespace MatCalculus
open AGG SMS.Sub Matrix
variable {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  {A : AGG} {S : A.M.Sub ι} {S' : A.M.Sub ι'}
theorem logSumEqENNReal (q : ℤ) : logSumA (fun ℓ => (padicValInt ℓ q : ℕ)) = ENNReal.ofReal (Real.log |(q : ℝ)|) := by
  have hsum := hasInt q
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) hsum.summable]
  exact tsum_congr fun ℓ => by rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ENNReal.ofReal_natCast]
variable (d : ArakDeg A)
include d
theorem mulEqLog_3 [DecidableEq κ] (hS : A.StepGen S) {t : Matrix κ ι ℤ} (ht : ratIm t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : A.globalDefect (p * t) S = A.globalDefect t S + Real.log |(p.det : ℝ)| := by
  rw [primesReal (d.summable _ S hS), primesReal (d.summable t S hS), primesEqSum, funext fun ℓ => mulEqPadicValInt ℓ hp ht,
    logSumE, logSumEqENNReal, ← primesEqSum, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (logNonneg39 _)]
theorem integralEqEq_20 (g : renamingGroup MAI) (hS : A.StepGen S) (t : Matrix κ ι ℤ) :
    d.intDefect ((A.act.hom g).app ι S) t = d.intDefect S t := by
  have hkerAux : restrictedKernel t ((A.act.hom g).app ι S) = (A.act.hom g).app ι (restrictedKernel t S) := by
    rw [SMS.Hom.appE, (A.act.hom g).app_comap, SMS.Hom.appEqBot]
  rw [ArakDeg.intDefect, summEq fun ℓ => act5 ℓ g t S, hkerAux, ratIm, ← (A.act.hom g).app_map, d.act g _ hS,
    d.act g _ (subSubmSys t hS), d.act g _ (sub16 _ hS), ArakDeg.intDefect]
theorem integralEqEq_19 [DecidableEq κ] (hS : A.StepGen S) {t : Matrix κ ι ℤ} (ht : ratIm t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : d.intDefect S (p * t) = d.intDefect S t + Real.log |(p.det : ℝ)| := by
  have hu : IsUnit (matZ ℚ p).det := by
    rw [matZ, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have himgAux : ratIm (p * t) S = ratIm t S := by
    rw [evalNeE, ht]
    exact SMS.Sub.subEqTop5 (Matrix.mul_nonsing_inv _ hu)
  have hkerAux : restrictedKernel (p * t) S = restrictedKernel t S := by
    rw [restrictedKernel, cast3, ← comapEqV, comapSmEqBot (Matrix.nonsing_inv_mul _ hu)]
  rw [ArakDeg.intDefect, himgAux, hkerAux, mulEqLog_3 d hS ht hp, ArakDeg.intDefect, add_assoc]
end MatCalculus
end APF
end
end
/- P.M44989 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
open AGG MatCalculus
variable {A : AGG} (d : ArakDeg A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
  {S S' : A.M.Sub ι}
theorem actEq_9 (g : renamingGroup MAI) (hS : A.StepGen S) (t : Matrix κ ι ℚ) :
    d.ratDefect ((A.act.hom g).app ι S) t = d.ratDefect S t := by
  rw [ratDefect, ratDefect, integralEqEq_20 d g hS, ← (A.act.hom g).app_map, A.rank_act]
theorem mulEqLog [DecidableEq κ] (hS : A.StepGen S) {t : Matrix κ ι ℚ} (ht : (S.map t : A.M.Sub κ) = ⊤)
    {p : Matrix κ κ ℚ} (hp : p.det ≠ 0) : d.ratDefect S (p * t) = d.ratDefect S t + Real.log |(p.det : ℝ)| := by
  obtain ⟨q, u, v, hq, hu, hvAux⟩ := qNeMat t p
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h : matZ ℚ (v * u) = ((q * q : ℤ) : ℚ) • (p * t) := by
    rw [MatCalculus.cast3, hu, hvAux, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have hdetAux : (v.det : ℚ) = q ^ Fintype.card κ * p.det := by rw [Int.cast_det, ← matZ, hvAux, Matrix.det_smul]
  have hv₀ : v.det ≠ 0 := Int.cast_ne_zero.1 (hdetAux ▸ mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.2 hq)) hp)
  have hdet' : (v.det : ℝ) = q ^ Fintype.card κ * p.det := by
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow] using congrArg (Rat.cast : ℚ → ℝ) hdetAux
  have htop : (S.map (p * t) : A.M.Sub κ) = ⊤ := by
    rw [← SMS.Sub.hIdL, ht]
    exact SMS.Sub.subEqTop5 (Matrix.mul_nonsing_inv _ hp.isUnit)
  rw [d.int26 hS (mul_ne_zero hq hq) h, d.int26 hS hq hu,
    integralEqEq_19 d hS ((suppEqStep (Int.cast_ne_zero.2 hq) hu S).trans ht) hv₀, htop, ht, FMS.rankmass, A.mass, hdet',
    Int.cast_mul]
  simp only [Real.log_abs]
  rw [Real.log_mul hq' hq', Real.log_mul (pow_ne_zero _ hq') (Rat.cast_ne_zero.2 hp), Real.log_pow]
  ring
end ArakDeg
end APF
end
end
/- P.M53674 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace FromSum
open AGG SMS.Sub Matrix
variable {A : AGG} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
variable (d : ArakDeg A) {S : A.M.Sub ι} {S' : A.M.Sub ι'}
theorem fromColsLeCard [DecidableEq ι'] {X : A.M.Sub (ι ⊕ ι')} (hX : A.StepGen X) :
    d.ratDefect X (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) ≤ lamBinEnt (Fintype.card ι + Fintype.card ι') := by
  rw [← swapEqCols d hX, add_comm]
  exact matLeCard d (sub16 _ hX)
theorem fromColsEqZero_2 [DecidableEq ι] (hS : A.StepGen S) (hS' : A.StepGen S') :
    d.ratDefect (dirSp S S') (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) = 0 := by
  rw [← swapEqCols d (smsSubmodules hS hS'), swap2, fromEqZero d hS' hS]
theorem fromColsEq (hS : A.StepGen S) (hS' : A.StepGen S') (t' : Matrix κ ι' ℚ) :
    d.ratDefect (dirSp S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.ratDefect S' t' := by
  classical
  have := d.smsEqSub2 (smsSubmodules hS hS') t' (fromCols (0 : Matrix ι' ι ℚ) 1)
  have hkerAux : dirSp S S' ⊓ SMS.Sub.comap (fromCols (0 : Matrix κ ι ℚ) t') ⊥ = dirSp S (S' ⊓ SMS.Sub.comap t' ⊥) :=
    aEqB fun x => by
      simp only [iffIff, sysActIff, dirIffInl, arAct6, arEqZero, zero_add, and_assoc]
  have hmapAux : (dirSp S S').map (fromCols (0 : Matrix ι' ι ℚ) 1) = S' := by
    rw [directSumSubmsId, SMS.Sub.matEqS, sup_eq_right]
    exact comapSmIff3.2 (by rw [comapEqTop]; exact le_top)
  rwa [mul_fromCols, Matrix.mul_zero, Matrix.mul_one, hkerAux, hmapAux, fromEqZero d hS hS',
    fromEqZero d hS (smsSub6 hS' _), add_zero, zero_add] at this
theorem fromRowsEq_3 (hS : A.StepGen S) (t : Matrix κ ι ℚ) :
    d.ratDefect S (fromRows t (0 : Matrix κ' ι ℚ)) = d.ratDefect S t := by
  classical
  have := d.smsEqSub2 hS (fromCols (1 : Matrix κ κ ℚ) (0 : Matrix κ κ' ℚ)) (fromRows t 0)
  have hmapAux : S.map (fromRows t (0 : Matrix κ' ι ℚ)) = dirSp (S.map t) ⊥ := aEqB fun y => by
    simp only [specIffTop, dirIffInl, subIff3, arEqElim, arEqZero]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨⟨x, hx, e⟩, e'⟩
      exact ⟨x, hx, by rw [e, ← e', elimEqX]⟩
  have hzeroA : d.ratDefect (S ⊓ SMS.Sub.comap t ⊥) (fromRows t (0 : Matrix κ' ι ℚ)) = 0 :=
    d.valEqZero62 (smsSub6 hS t) <| le_bot_iff.1 <| comapSmIff3.2 fun x hx => by
      rw [sysActIff, subIff3, arEqElim, arEqZero, subIff3.1 (sysActIff.1 hx.2), Sum.elim_zero_zero]
  rw [fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_zero, add_zero, hzeroA, hmapAux,
    fromColsEqZero_2 d (sub16 t hS) sub21] at this
  linarith
end FromSum
end APF
end
end
/- P.M44771 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace FromSum
open AGG SMS.Sub Matrix
variable {A : AGG} (d : ArakDeg A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}
theorem triA (hS : A.StepGen S) (hS' : A.StepGen S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ : Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.ratDefect S t₁ + d.ratDefect S' t₂ - lamBinEnt (Fintype.card ι + Fintype.card ι') ≤
      d.ratDefect (dirSp S S') (fromBlocks t₁ t₃ 0 t₂) := by
  classical
  have hK := smsSub6 hS' t₂
  have gEqInl : (dirSp S S').map (fromBlocks t₁ t₃ 0 t₂) = dirSp ⊤ ⊤ := by
    refine le_antisymm (fun _ _ => ⟨xMemSub _, xMemSub _⟩) fun y _ => ?_
    obtain ⟨b, hb, e₂⟩ : (fun k => y (.inr k)) ∈ (S'.map t₂).1 := h₂ ▸ xMemSub _
    obtain ⟨a, ha, e₁⟩ : (fun k => y (.inl k)) - arAct A.M.W t₃ b ∈ (S.map t₁).1 := h₁ ▸ xMemSub _
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, ?_⟩
    rw [arEqElim2, arEqZero, zero_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [e₁, e₂, sub_add_cancel, elimEqX]
  have hkerAux : dirSp S S' ⊓ SMS.Sub.comap (fromCols (0 : Matrix κ' ι ℚ) t₂) ⊥ = dirSp S (S' ⊓ SMS.Sub.comap t₂ ⊥) :=
    aEqB fun x => by
      simp only [iffIff, sysActIff, dirIffInl, arAct6, arEqZero, zero_add, and_assoc]
  have top : d.ratDefect (dirSp S (S' ⊓ SMS.Sub.comap t₂ ⊥)) (fromBlocks t₁ t₃ 0 t₂) =
      d.ratDefect (dirSp S (S' ⊓ SMS.Sub.comap t₂ ⊥)) (fromCols t₁ t₃) := by
    rw [← fromRowsEq_3 d (κ' := κ') (smsSubmodules hS hK) (fromCols t₁ t₃)]
    refine d.huSubmSysEq (smsSubmodules hS hK) fun x hx => ?_
    rw [sysActIff, subIff3, arAct8, arEqElim2, arEqElim, arAct6, arEqZero, arEqZero,
      subIff3.1 (sysActIff.1 (dirIffInl.1 hx).2.2), add_zero, sub_self]
  have mul := d.smsEqSub2 (smsSubmodules hS hS') (fromCols (0 : Matrix κ' κ ℚ) 1) (fromBlocks t₁ t₃ 0 t₂)
  have plus := d.matEqSubmSys hS hK t₁ t₃ (h₁ ▸ le_top)
  have cut := fromColsLeCard d (smsSub6 (smsSubmodules hS hK) (fromCols t₁ t₃))
  simp only [fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.one_mul, zero_add] at mul
  rw [hkerAux, top, gEqInl, fromEqZero d sub24 sub24, fromColsEq d hS hS'] at mul
  linarith
end FromSum
end APF
end
end
/- P.M07929 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
theorem supEq_10 {α β L C : Type*} [SemilatticeSup L] [OrderBot L] [CompleteLattice C] (Φ : L → C)
    (f : β → L) {e : α → β} (he : Function.Surjective e) :
    ⨅ s : Finset α, Φ (s.sup fun a => f (e a)) = ⨅ s : Finset β, Φ (s.sup f) := by
  classical
  obtain ⟨e', heAux⟩ := he.hasRightInverse
  refine le_antisymm (le_iInf fun s => iInf_le_of_le (s.image e') (le_of_eq ?_))
    (le_iInf fun s => iInf_le_of_le (s.image e) (le_of_eq ?_))
  · simp only [Finset.sup_image, Function.comp_def, heAux _]
  · simp only [Finset.sup_image, Function.comp_def]
variable {L : Type} [CRL L] {y z : L2F L} {δ R R' : ℝ}
theorem L2F.stepEq_34 {y' z' : L2F L} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : (APF.RMA.box y' z').step c = (APF.RMA.box y z).step (θ c) := by
  rw [L2F.stepEqIcc, L2F.stepEqIcc]
  refine θ.surjective.iInf_congr θ fun c' => ?_
  simp only [Set.mem_Iio, θ.lt_iff_lt, hy, hz, h]
  exact iInf_congr fun _ => (hφ.iSup_comp fun a => y.step a ⊓ z.step (θ c' - a)).symm
namespace StepLog
theorem aevalIff : StepLog (0 : L2F L) 1 0 := by
  refine ⟨fun a => ?_, by simp [L2F.stepEqBot], fun a ha => by simp [L2F.stepEqBot, ha]⟩
  have : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [Int.cast_nonpos, Int.ceil_nonpos]
  simp [L2F.stepEqBot, this]
end StepLog
end APF
end
end
/- P.M62172 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
section comm
variable {A : Type} [CommRing A] {T : psIdl A dep}
end comm
variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E] {t : ProjH dep →₀ E}
theorem powMemSubmod_3 (I : ProjH dep) (k : ℕ) :
    D p K I ^ k ∈ Submodule.span K {x | ∃ J : ProjH dep, domDeg p J = k • domDeg p I ∧ x = D p K J} := by
  induction k with
  | zero => exact Submodule.subset_span ⟨0, by funext l; simp [domDeg], by rw [pow_zero, depEqOne]⟩
  | succ k ih =>
    rw [pow_succ]
    refine EndFunc.monoSm (s' := {D p K I}) ?_ ih (Submodule.subset_span rfl)
    rintro _ ⟨J, hJA, rfl⟩ _ rfl
    rw [mulEqDep]
    refine Submodule.sum_mem _ fun L hL => Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, ?_, rfl⟩)
    rw [succ_nsmul, ← hJA]
    simpa using hL
end APF.PPM.WCP
end
end
/- P.M64897 -/
section
noncomputable section
namespace APF.PPM.WCP.VarPderivCTheory
open MvPolynomial
section theta
variable {σ K : Type} [DecidableEq σ] [CommRing K]
variable (K) in
abbrev saMvP (y : σ) : Subalgebra K (MvPolynomial σ K) := supported K {u | u ≠ y}
omit [DecidableEq σ] in
theorem mvPolyMembership_33 {y u : σ} (h : u ≠ y) : (X u : MvPolynomial σ K) ∈ saMvP K y :=
  Algebra.subset_adjoin ⟨u, h, rfl⟩
variable (K) in
def θ (y : σ) : MvPolynomial σ K →ₐ[K] Polynomial (saMvP K y) :=
  aeval fun u => if h : u = y then Polynomial.X else Polynomial.C ⟨X u, mvPolyMembership_33 h⟩
variable (K) in
def ε (y : σ) : Polynomial (saMvP K y) →ₐ[saMvP K y] MvPolynomial σ K := Polynomial.aeval (X y)
variable {y : σ}
theorem polynomialEq_63 : θ K y (X y) = Polynomial.X := by simp [θ]
theorem polynomialEq_86 {u : σ} (h : u ≠ y) : θ K y (X u) = Polynomial.C ⟨X u, mvPolyMembership_33 h⟩ := by simp [θ, h]
theorem polynomialEq_34 (a : saMvP K y) : θ K y a = Polynomial.C a := by
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, hu, rfl⟩ := ha; exact polynomialEq_86 hu
  | algebraMap c => rw [AlgHom.commutes]; rfl
  | add a b ha hb iha ihb => rw [map_add, iha, ihb, ← map_add]; rfl
  | mul a b ha hb iha ihb => rw [map_mul, iha, ihb, ← map_mul]; rfl
omit [DecidableEq σ] in
theorem polynomialEq_31 : ε K y Polynomial.X = X y := Polynomial.aeval_X _
omit [DecidableEq σ] in
theorem polynomialEqA (a : saMvP K y) : ε K y (Polynomial.C a) = a := Polynomial.aeval_C _ _
theorem qEq_3 (Q : MvPolynomial σ K) : ε K y (θ K y Q) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact (congrArg (ε K y) (polynomialEq_34 (algebraMap K (saMvP K y) c))).trans (polynomialEqA _)
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
  | mul_X P u hP =>
    rw [map_mul, map_mul, hP]
    by_cases h : u = y
    · rw [h, polynomialEq_63, polynomialEq_31]
    · rw [polynomialEq_86 h, polynomialEqA]
theorem fEq_8 (f : Polynomial (saMvP K y)) : θ K y (ε K y f) = f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, polynomialEqA, polynomialEq_31, polynomialEq_34, polynomialEq_63]
theorem pderivEqPoly_4 (Q : MvPolynomial σ K) : θ K y (pderiv y Q) = Polynomial.derivative (θ K y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have : θ K y (C c) = Polynomial.C (algebraMap K (saMvP K y) c) := polynomialEq_34 (algebraMap K (saMvP K y) c)
    rw [pderiv_C, map_zero, this, Polynomial.derivative_C]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P u hP =>
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, hP, Polynomial.derivative_mul]
    by_cases h : u = y
    · rw [h, polynomialEq_63, pderiv_X_self, map_one, Polynomial.derivative_X]
    · rw [polynomialEq_86 h, pderiv_X_of_ne h, map_zero, Polynomial.derivative_C]
theorem monomialMembership_2 (a : σ →₀ ℕ) (c : K) : monomial (a.erase y) c ∈ saMvP K y := by
  rw [monomial_eq]
  refine mul_mem (Subalgebra.algebraMap_mem _ c) (prod_mem fun u hu => pow_mem (mvPolyMembership_33 ?_) _)
  rw [Finsupp.support_erase] at hu
  exact (Finset.mem_erase.1 hu).1
theorem monomialEqPoly_2 (a : σ →₀ ℕ) (c : K) :
    θ K y (monomial a c) = Polynomial.monomial (a y) ⟨monomial (a.erase y) c, monomialMembership_2 a c⟩ := by
  have : monomial a c = monomial (a.erase y) c * X y ^ a y := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
  rw [this, map_mul, map_pow, polynomialEq_63, ← Polynomial.C_mul_X_pow_eq_monomial]
  congr 1
  exact polynomialEq_34 ⟨_, monomialMembership_2 a c⟩
end theta
section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
omit [Fact p.Prime] [DecidableEq ι] in
theorem finsuppEqMul (v : inrE dep) (k : ℕ) : idlEqP p ω (Finsupp.single v k) = k * (ω v.1.1 * natBd p v) := by
  rw [idlEqP, Finsupp.weight_single, nsmul_eq_mul]
omit [DecidableEq ι] in
theorem monomialDep3 {a : ProjH dep} {γ : ℝ} (h : idlEqP p ω a = γ) (c : K) : monomial a c ∈ smDep2 p dep K ω γ := by
  classical
  refine depIffSupp2.2 fun b hb => ?_
  rwa [Finset.mem_singleton.1 (support_monomial_subset hb)]
omit [DecidableEq ι] in
theorem prodMemSubmodDep_5 {κ : Type} (s : Finset κ) {f : κ → psIdl K dep} {g : κ → ℝ}
    (h : ∀ i ∈ s, f i ∈ smDep2 p dep K ω (g i)) : ∏ i ∈ s, f i ∈ smDep2 p dep K ω (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact monomialDep3 (a := 0) (map_zero _) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulDep3 (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
omit [DecidableEq ι] in
theorem detMemSubmodDep {n : ℕ} {M : Matrix (Fin n) (Fin n) (psIdl K dep)} {r c : Fin n → ℝ}
    (h : ∀ i k, M i k ∈ smDep2 p dep K ω (r i - c k)) : M.det ∈ smDep2 p dep K ω (∑ i, (r i - c i)) := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  have hs : ∑ i, (r i - c i) = ∑ i, (r (s i) - c i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp s r]
  rw [hs, Units.smul_def]
  exact zsmul_mem (prodMemSubmodDep_5 _ fun i _ => h (s i) i) _
theorem coeffMemSubmodDep_3 {y : inrE dep} {Q : psIdl K dep} {γ : ℝ} (h : Q ∈ smDep2 p dep K ω γ) (k : ℕ) :
    ((θ K y Q).coeff k : psIdl K dep) ∈ smDep2 p dep K ω (γ - k * (ω y.1.1 * natBd p y)) := by
  rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [monomialEqPoly_2, Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with hk
  · refine monomialDep3 ?_ _
    rw [← depIffSupp2.1 h a ha, ← hk, ← finsuppEqMul, eq_sub_iff_add_eq, ← mLeAdd, Finsupp.erase_add_single]
  · exact zero_mem _
end degree
end APF.PPM.WCP.VarPderivCTheory
end
end
/- P.M67268 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace APF.ResGeo
variable {Γ Δ Θ : Type}
namespace ExpDep
end ExpDep
theorem subLeBinEntropy {Z Z' : MSS → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ} (hN : (Set.range Z).ncard ≤ N) :
    H (pairV Z Z') - H Z' ≤ Real.binEntropy (eventProb fun ω => Z ω ≠ Z' ω) + (eventProb fun ω => Z ω ≠ Z' ω) * Real.log N := by
  obtain ⟨I, hI, hI'⟩ := ExpDep.exDependsOn h h'
  have binBd := ContDifferentiable.binBd4 (fun x : ExpDep.SzCarrier2 I => Z (extendZero I x)) (fun x => Z' (extendZero I x)) id h.finFldRange.toFinset
    fun x => by simp
  have log : Real.log h.finFldRange.toFinset.card ≤ Real.log N :=
    Real.log_le_log (Nat.cast_pos.2 (Finset.card_pos.2 ⟨Z 0, by simp⟩))
      (Nat.cast_le.2 (Set.ncard_eq_toFinset_card _ h.finFldRange ▸ hN))
  rw [ExpDep.szCarrier hI', ExpDep.szCarrier (ExpDep.dependsOn9 hI hI'),
    ExpDep.szCarrier2 (ExpDep.dependsOn9 hI hI') fun x => x.1 ≠ x.2]
  exact binBd.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left log (ContDifferentiable.valNonneg6 _)))
end APF.ResGeo
end
end
/- P.M98568 -/
section
end
