import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.ResidueModules2
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.WittExponentials

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：依据第十三项目的原证明和可读版重排依赖，迁移至 4.36.0 并补充中文说明。
-/

/-! 逐层提升数域上的相依关系，以坐标和系数的大小控制高度转移的误差。 在维特向量和模素数幂的模上实现剩余几何，核对纤维与作用的相容性。 把模素数幂的滤过延拓到维特系数，检验线性运算与行变换的相容性。 -/

/- P.M04382 -/
section
section

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open APF APF.Ultralimits RMA APF.PPM APF.ResGeo

namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil.OmegaMulInvOfUnitTheory

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ)

private theorem torEqY_4 {n : MatMod Ω} {y : Ω.F} (h : n.DifferentiableIcc y) (D : ℕ) (t : (PFC p)ˣ) :
    sgSub (n.tor p D t) • y = y :=
  sgEqX fun a => MatMod.stabA (h a) _

theorem isHomogEq_4 {M : FMS.{0} (PFC p)} {φ : Ω.toSMS.Hom M.toSMS} (h : FMS.SubAppH φ) (D : ℕ)
    (x : WittVectorSubfieldCarrier p) (y : Ω.F) :
    isHomA h (sgSub (ofFnUnits X.finsuppEqAdd D x) • y) =
        sgSub (ofFnUnits (fun z => (X.finsuppEqAdd z).map h) D x) • isHomA h y := by
  rw [isHomEqSgSub]
  congr 2
  rw [ofFnUnits, ofFnUnits, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => unitsEqTorUnits X.finsuppEqAdd D h _ _)

private theorem wittVectorEq_136 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : PFC p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : PFC p) * WittVector.teichmuller p (-1 : PFC p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have h2 : (WittVector.teichmuller p (-1 : PFC p) - 1) *
      (WittVector.teichmuller p (-1 : PFC p) + 1) = 0 := by
    rw [mul_add, sub_mul, sub_mul, sq]; ring
  rcases mul_eq_zero.1 h2 with h | h
  · exfalso
    have c := congrArg (fun x : WittVectorSubfieldCarrier p => x.coeff 0) (sub_eq_zero.1 h)
    simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at c
    have two : (2 : PFC p) = 0 := by linear_combination -c
    have vId2 : ((2 : ℕ) : PFC p) = 0 := by exact_mod_cast two
    rw [CharP.cast_eq_zero_iff (PFC p) p] at vId2
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 vId2)
  · exact eq_neg_of_add_eq_zero_left h

theorem wittVectorEq_126 (hp : p ≠ 2) (t : PFC p) :
    WittVector.teichmuller p (-t) = -WittVector.teichmuller p t := by
  rw [← neg_one_mul, map_mul, wittVectorEq_136 hp, neg_one_mul]

theorem powEq_214 (D k : ℕ) (t : PFC p) : subfieldAux_7 (D + k) t ^ p ^ k = subfieldAux_7 D t := by
  apply (iterateFrobeniusEquiv (PFC p) p D).injective
  rw [subfieldAux_7, subfieldAux_7, RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_apply,
      iterateFrobenius_def,
    ← pow_mul, ← pow_add, add_comm k D, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem powEqT (D : ℕ) (t : PFC p) : subfieldAux_7 D t ^ p ^ D = t := by
  rw [subfieldAux_7, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]

theorem wittVectorEq_114 (D : ℕ) (t : PFC p) :
    ofFnUnits X.finsuppEqAdd D (WittVector.teichmuller p (subfieldAux_7 (D + m) t)) =
            torUnits X.finsuppEqAdd D 1 (subfieldAux_7 D t) := by
  rw [ofFnUnits, List.ofFn_succ, List.prod_cons, List.prod_eq_one, mul_one]
  · simp only [Fin.val_zero, pow_zero, WittVector.teichmuller_coeff_zero, Nat.add_sub_cancel,
        Nat.sub_zero,
      powEq_214]
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    rw [Fin.val_succ, WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos _),
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), torEqOne]

theorem zModEqAevalEq (D : ℕ) (τ : PFC p) :
    X.rkEqSm D [((2⁻¹ : ZMod (p ^ (m + 1))) • bVec 1, τ), (-((2⁻¹ : ZMod (p ^ (m + 1))) • bVec 1), -τ)] =
      sgSub (torUnits X.finsuppEqAdd D 1 τ) • X.ζ (eval2 (bVec 0)) := by
  rw [SFModules.torEqTor, one_mul, SFModules.rkEqSm, SFModules.subA6]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem subfieldEqTor (D : ℕ) (t : (PFC p)ˣ) :
    X.rkEqSm D [(bVec 1, (t : PFC p))] = sgSub ((X.nlA 0).tor p D t)⁻¹ • X.ζ (eval2 (bVec 0 + bVec 1)) := by
  have hk : (X.nlA 0).DifferentiableIcc (X.nlA 0).up := (X.powBd86 _ _).1
  rw [SFModules.rkEqSm, SFModules.subA6]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [SFModules.gam, dite_eq_right t.ne_zero]
  simp only [Units.mk0_val, mul_smul]
  rw [← X.aevalId2L, torEqY_4 hk, X.aevalId2L, X.zModSubfldEq _ (.inl (Submodule.fg_span_singleton _)), aevalId3L,
      smEqErase]
  congr 3
  simp

private theorem powDvdZMod {k : ℕ} {x y z : ZMod (p ^ k)} (h : x - y - z = 0) :
    (p : WittVectorSubfieldCarrier p) ^ k ∣ (x.val : WittVectorSubfieldCarrier p) - y.val - z.val := by
  have hz : (((x.val : ℤ) - y.val - z.val : ℤ) : ZMod (p ^ k)) = 0 := by
    push_cast
    simpa only [ZMod.natCast_val, ZMod.cast_id', id] using h
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).1 hz
  refine ⟨(c : WittVectorSubfieldCarrier p), ?_⟩
  have e := congrArg (Int.cast : ℤ → WittVectorSubfieldCarrier p) hc
  push_cast at e
  exact e

/-- 化简后得到关于模整数环的断言。 -/
theorem zModRealZMODCond (hp : p ≠ 2) (t : PFC p) :
    (wittVectorTeichmuller [((2⁻¹ : ZMod (p ^ (m + 1))) • (bVec 1 : VecPow p m), t),
        (-((2⁻¹ : ZMod (p ^ (m + 1))) • bVec 1), -t)]).RealZMODCond
      (m + 1) (wittVectorTeichmuller [((bVec 1 : VecPow p m), t)]) := by
  have two : (2 : ZMod (p ^ (m + 1))) * 2⁻¹ = 1 := by
    have isRelBind : Nat.Coprime 2 (p ^ (m + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp))
    exact ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime 2 isRelBind).isUnit
  intro l
  simp only [wittVectorTeichmuller, mvPolyAux_30, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.mapRange_apply,
        smul_eq_mul,
    wittVectorEq_126 hp, neg_mul]
  have d := powDvdZMod (p := p) (x := ((2⁻¹ : ZMod (p ^ (m + 1))) • bVec 1 : VecPow p m) l)
    (y := (-((2⁻¹ : ZMod (p ^ (m + 1))) • bVec 1) : VecPow p m) l) (z := (bVec 1 : VecPow p m) l) (by
      simp only [Finsupp.smul_apply, Finsupp.coe_neg, Pi.neg_apply, smul_eq_mul, sub_neg_eq_add]
      linear_combination (bVec 1 : VecPow p m) l * two)
  convert dvd_mul_of_dvd_right d (WittVector.teichmuller p t) using 1
  simp only [Finsupp.smul_apply, smul_eq_mul]
  ring

omit [Fact p.Prime] in
private theorem aevalEqEqBot_2 {u v : VecPow p m} {i : ℕ} (hu : u i = 1) (hvAux : v i = 0) :
    eval2 u ⊓ eval2 v = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hx, hx'⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx'
  have e := congrArg (· i) hd
  simp only [Finsupp.smul_apply, hu, hvAux, smul_eq_mul, mul_zero, mul_one] at e
  rw [← e, zero_smul]

private theorem eval11 {u v : VecPow p m} {i : ℕ} (hu : u i = 1) (hvAux : v i = 0) :
    X.ζ (eval2 u ⊔ eval2 v) = (APF.RMA.box (X.ζ (eval2 u)) (X.ζ (eval2 v))) := by
  rw [X.bGt.mod _ _ (.inl (Submodule.fg_span_singleton _)) (.inl (Submodule.fg_span_singleton _)),
    aevalEqEqBot_2 hu hvAux, X.bGt.bot, boxEqTop]

theorem dist55 {a b : ℕ} (h : a ≠ b) (s : ZMod (p ^ (m + 1))) :
    ValNegSingleton.poly2 X a b s = (APF.RMA.box (X.ζ (eval2 (bVec a + s • bVec b))) (X.ζ
        (eval2 ((p : ZMod (p ^ (m + 1))) • bVec b)))) := by
  rw [ValNegSingleton.poly2, primrecGtUnpair2, pow_zero, one_smul, zero_add, pow_one,
      ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact eval11 X (i := a) (by simp [h.symm]) (by simp [h.symm])

private theorem subfieldEqPoly {a b : ℕ} (h : a ≠ b) :
    ValNegSingleton.relIdx X a b ((0 : PFC p) : OnePoint (PFC p)) =
    (APF.RMA.box (ValNegSingleton.poly2 X a b 0) ((ValNegSingleton.mat152 X a b).up)) := by
  obtain ⟨g, h₀, h₁⟩ := rk6 (p := p) (m := m) h
  have fib := X.bGt.zMod_43 g 0
  rw [ValNegSingleton.sr7 h₀ h₁, ValNegSingleton.sr7 h₀ h₁, h₀, h₁, ZMod.val_zero,
      Nat.cast_zero, boxMidEqL,
    ← ValNegSingleton.matEqSpan2 X h] at fib
  have zero : ptEmb (K := PFC p) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : PFC p) :=
    congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (PFC p)))
  rwa [zero] at fib

theorem subfieldEqAevalEq : ValNegSingleton.wfDvdComap X 0 1 ((0 : PFC p) : OnePoint (PFC p)) =
    (APF.RMA.box (X.ζ (eval2 (bVec 0))) (X.ζ (eval2 ((p : ZMod (p ^ (m + 1))) • bVec 1)))) := by
  have e := (ValNegSingleton.mat152 X 0 1).topA.equivEqZero (ValNegSingleton.mat415 X zero_ne_one _)
    (ValNegSingleton.matPoly2 X zero_ne_one 0)
        ((ValNegSingleton.mat215 X zero_ne_one _).symm.trans (subfieldEqPoly X zero_ne_one))
  rw [e, dist55 X zero_ne_one, zero_smul, add_zero]

omit [Fact p.Prime] in
private theorem subringEq_17 : (primrecGtUnpair2 0 0 1 1 : sr5 p m) = primrecGtUnpair2 0 1 0 1 := by
  have key : ∀ a b : ℕ, (primrecGtUnpair2 0 a b 1 : sr5 p m) ≤ primrecGtUnpair2 0 b a 1 := fun a b => by
    simp only [primrecGtUnpair2, pow_zero, one_smul, zero_add, pow_one]
    have e : (bVec a + bVec b : VecPow p m) = bVec b + bVec a := add_comm _ _
    have hm : (p • bVec b : VecPow p m) = p • (bVec b + bVec a) + -(p • bVec a) := by rw [smul_add]; abel
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup_left
      (e ▸ Submodule.mem_span_singleton_self _)))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (hm ▸ Submodule.add_mem _
        (Submodule.mem_sup_left (nsmul_mem (Submodule.mem_span_singleton_self _) p))
        (Submodule.mem_sup_right (neg_mem (Submodule.mem_span_singleton_self _)))))
  exact le_antisymm (key 0 1) (key 1 0)

private theorem equiv9 : ValNegSingleton.poly2 X 0 1 1 = ValNegSingleton.poly2 X 1 0 1 := by
  rw [ValNegSingleton.poly2, ValNegSingleton.poly2, subringEq_17]

private theorem subfieldEq_23 : ValNegSingleton.relIdx X 0 1 ∞ =
    ValNegSingleton.relIdx X 1 0 ((0 : PFC p) : OnePoint (PFC p)) := by
  classical
  let γ : GL (Fin 2) (PFC p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)
  have e₀ : γ • ((0 : PFC p) : OnePoint (PFC p)) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : PFC p) : OnePoint (PFC p)) = (1 : PFC p) := by
    simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint (PFC p)) = (0 : PFC p) := by simp [γ, OnePoint.smul_infty_eq_ite]
  have nodes : (oneMod3 p).image (γ • ·) = oneMod3 p := by
    simp only [oneMod3, Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [ValNegSingleton.relIdx, ValNegSingleton.relIdx, ValNegSingleton.elimBdMem, ValNegSingleton.elimBdMem,
    ← imE p _ (oneMod8 _ _ _) ∞ γ, nodes, e]
  refine rangeOnePtEq p _ _ _ _ (ValNegSingleton.sfIff4.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 e.symm, ValNegSingleton.oneEqC, ValNegSingleton.sfEqA]
  · rw [inv_smul_eq_iff.2 e₁.symm, ValNegSingleton.sfEqB, ValNegSingleton.sfEqB, equiv9]
  · rw [inv_smul_eq_iff.2 e₀.symm, ValNegSingleton.sfEqA, ValNegSingleton.oneEqC]

theorem aevalEqEq_35 : ValNegSingleton.wfDvdComap X 0 1 ∞ =
    (APF.RMA.box (X.ζ (eval2 (bVec 1))) (X.ζ (eval2 ((p : ZMod (p ^ (m + 1))) • bVec 0)))) := by
  have hvAux : ValNegSingleton.mat152 X 1 0 = ValNegSingleton.mat152 X 0 1 := by
    simp only [ValNegSingleton.mat152, ValNegSingleton.submatEqMul, add_comm]
  have keep := ValNegSingleton.matPoly2 X one_ne_zero 0
  have equivPerm := subfieldEqPoly X one_ne_zero
  rw [hvAux] at keep equivPerm
  have e := (ValNegSingleton.mat152 X 0 1).topA.equivEqZero (ValNegSingleton.mat415 X zero_ne_one _) keep
    ((ValNegSingleton.mat215 X zero_ne_one _).symm.trans ((subfieldEq_23 X).trans equivPerm))
  rw [e, dist55 X one_ne_zero, zero_smul, add_zero]

private theorem torEqY_3 {n : MatMod Ω} {y : Ω.F} (h : n.DifferentiableIcc y) (D : ℕ) (t : (PFC p)ˣ) :
    sgSub (n.tor p D t)⁻¹ • y = y := by
  rw [map_inv, inv_smul_eq_iff, torEqY_4 h]

/-- 逐步推得维特向量的等式。 -/
theorem wittVectorGt_4 (hp : p ≠ 2) (hX : SubmodSubfieldSubfieldCond_2 X) (t : (PFC p)ˣ) :
    AtTopCond_2 p (fun D => (APF.RMA.box (sgSub (ofFnUnits X.finsuppEqAdd D
        (WittVector.teichmuller p (subfieldAux_7 (D + m) (t : PFC p)))) •
        X.ζ (eval2 (bVec 0))) (X.ζ (eval2 ((p : ZMod (p ^ (m + 1))) • bVec 1)))))
            (ValNegSingleton.wfDvdComap X 0 1 (t : PFC p)) := by
  have hKLePow : (X.nlA 0).DifferentiableIcc (X.ζ (eval2 ((p : ZMod (p ^ (m + 1))) • bVec 1))) := by
    rw [← X.mvP33]
    exact X.mvP196 0 (.inl (Submodule.fg_span_singleton _))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (sgModIff.2 (by simp)))
  obtain ⟨c, hc⟩ := hX [((2⁻¹ : ZMod (p ^ (m + 1))) • (bVec 1 : VecPow p m), (t : PFC p)),
    (-((2⁻¹ : ZMod (p ^ (m + 1))) • bVec 1), -(t : PFC p))] [((bVec 1 : VecPow p m), (t : PFC p))] (by simp)
        (by simp)
    (zModRealZMODCond hp t)
  refine ⟨c + 3, hc.mono fun D hD => ?_⟩
  have opTgt := sfTor (ValNegSingleton.valEqZero306 X 0) (ValNegSingleton.poly27 X zero_ne_one) D
      (adjoinRoot D t)
  have e : ((adjoinRoot D t : (PFC p)ˣ) : PFC p) = subfieldAux_7 D t := rfl
  have hR : sgSub ((X.nlA 0).tor p D (adjoinRoot D t))⁻¹ • ValNegSingleton.poly2 X 0 1 1 =
      (APF.RMA.box (X.rkEqSm D [((bVec 1 : VecPow p m), ((adjoinRoot D t : (PFC p)ˣ) : PFC p))]) (X.ζ
          (eval2 ((p : ZMod (p ^ (m + 1))) • bVec 1)))) := by
    rw [dist55 X zero_ne_one, one_smul, sg17.boxE, torEqY_3 hKLePow, subfieldEqTor]
  rw [e, powEqT, hR] at opTgt
  have hw : X.rkEqSm D (submodSubfieldSubfield D [((2⁻¹ : ZMod (p ^ (m + 1))) • (bVec 1 : VecPow p m), (t : PFC p)),
      (-((2⁻¹ : ZMod (p ^ (m + 1))) • bVec 1), -(t : PFC p))]) =
      sgSub (ofFnUnits X.finsuppEqAdd D (WittVector.teichmuller p (subfieldAux_7 (D + m) (t : PFC p)))) • X.ζ
          (eval2 (bVec 0)) := by
    rw [wittVectorEq_114, ← zModEqAevalEq]
    simp [submodSubfieldSubfield, subfieldAux_7]
  rw [hw] at hD
  have key := (hD.box (SuccH.reflA (X.ζ (eval2 ((p : ZMod (p ^ (m + 1))) • bVec 1))) le_rfl)).trans
      opTgt.symm
  refine key.mono (le_of_eq ?_)
  simp only [add_zero, add_div]

end Omega
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil.OmegaMulInvOfUnitTheory

end

end

section

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open APF APF.Ultralimits RMA APF.PPM APF.ResGeo

namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil.OmegaSpanSingletonSmulEqTheory

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ)

abbrev evalEqMap : ResGeo.MonotoneZero p Ω :=
  sm34 p (oneMod3 p) (oneMod8 (X.nlA 0).up (ValNegSingleton.poly2 X 0 1 1) (X.nlA 0).degEv)

theorem star7 (s : OnePoint (PFC p)) : (evalEqMap X).rHBd s = ValNegSingleton.wfDvdComap X 0 1 s := smId2 p _ _ s

private theorem cardEq_85 : (oneMod3 p).card = 3 := by
  classical
  simp [oneMod3]

private theorem sumEqInc (f : OnePoint (PFC p) → ℝ) :
    ∑ v ∈ oneMod3 p, f v = f ((0 : PFC p) : OnePoint (PFC p)) + f
        ((1 : PFC p) : OnePoint (PFC p)) + f ∞ := by
  classical
  simp [oneMod3, Finset.sum_insert, add_assoc]

theorem powLeSubfield (t : PFC p) (ht0Aux : t ≠ 0) (ht1Aux : t ≠ 1) :
    radius (evalEqMap X) ^ 2 ≤ (evalEqMap X).intSubr (t : PFC p) ((evalEqMap X).rHBd (t : PFC p)) := by
  have hs : ((t : PFC p) : OnePoint (PFC p)) ∉ oneMod3 p := by simp [oneMod3, ht0Aux, ht1Aux]
  have := matBd19 p (oneMod3 p) (oneMod8 (X.nlA 0).up (ValNegSingleton.poly2 X 0 1 1) (X.nlA 0).degEv)
      (by rw [cardEq_85]; norm_num)
    hs 1 (by rw [cardEq_85]; norm_num) one_ne_zero (evalEqMap X)
  rw [matEqPow, NNReal.coe_one, div_one, inv_one, one_smul, ← smId2] at this
  exact this

private theorem subfieldEqPow :
    (evalEqMap X).intSubr ((0 : PFC p) : OnePoint (PFC p)) (X.nlA 0).up + (evalEqMap X).intSubr
        ((1 : PFC p) : OnePoint (PFC p))
        (ValNegSingleton.poly2 X 0 1 1) + (evalEqMap X).intSubr ∞ (X.nlA 0).degEv - (evalEqMap X).rHEqSupp =
            radius (evalEqMap X) ^ 2 := by
  have H := (sm52 p (oneMod3 p) (oneMod8 (X.nlA 0).up (ValNegSingleton.poly2 X 0 1 1) (X.nlA 0).degEv)).eq
  rw [BinFm.monEnd.TotalTop, sumEqInc, ValNegSingleton.sfEqA, ValNegSingleton.sfEqB,
      ValNegSingleton.oneEqC] at H
  exact H

private theorem subfieldLePow :
    (evalEqMap X).intSubr ((1 : PFC p) : OnePoint (PFC p)) (ValNegSingleton.poly2 X 0 1 1) ≤ radius (evalEqMap X) ^ 2 := by
  have h := BinFm.monEnd.matBd3 (evalEqMap X) ((1 : PFC p) : OnePoint (PFC p)) (ValNegSingleton.poly2 X 0 1 1)
  have fib : (evalEqMap X).rHBd ((1 : PFC p) : OnePoint (PFC p)) = ValNegSingleton.poly2 X 0 1 1 := by
    rw [star7]; exact ValNegSingleton.poly27 X zero_ne_one
  have n := BinFm.monEnd.matMatEq (evalEqMap X) ((1 : PFC p) : OnePoint (PFC p))
  rw [fib] at h n
  rwa [matEqPow, n] at h

theorem supportMonomMatrixBoundLe (hsum : cPair (X.nlA 0).up (ValNegSingleton.wfDvdComap X 0 1 ((0 : PFC p) : OnePoint (PFC p))) +
      cPair (X.nlA 0).degEv (ValNegSingleton.wfDvdComap X 0 1 ∞) ≤ κ) : (evalEqMap X).rHEqSupp ≤ κ := by
  have e := subfieldEqPow X
  have h0 := BinFm.monEnd.matBd3 (evalEqMap X) ((0 : PFC p) : OnePoint (PFC p)) (X.nlA 0).up
  have hinf := BinFm.monEnd.matBd3 (evalEqMap X) ∞ (X.nlA 0).degEv
  rw [star7] at h0 hinf
  linarith [subfieldLePow X]

/-- 用线性估计证明 κ ≤ (evalEqMap X).rHEqSupp。 -/
theorem finPolyLe (hgen : ∃ a b : PFC p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ radius (evalEqMap X) ^ 2 - cPair (ValNegSingleton.wfDvdComap X 0 1 (a : PFC p))
          (ValNegSingleton.wfDvdComap X 0 1 (b : PFC p))) :
    κ ≤ (evalEqMap X).rHEqSupp := by
  obtain ⟨a, b, hab, ha0, ha1Aux, hb0Aux, hb1, hk⟩ := hgen
  have fin : (evalEqMap X).MatEnd :=
    (sm52 p (oneMod3 p) (oneMod8 (X.nlA 0).up (ValNegSingleton.poly2 X 0 1 1) (X.nlA 0).degEv)).fin
  rw [← star7, ← star7] at hk
  have mat26 := addLeMat p (a := ((a : PFC p) : OnePoint (PFC p))) (b := ((b : PFC p) : OnePoint (PFC p)))
    (by simpa using hab) ((evalEqMap X).rHBd (a : PFC p)) ((evalEqMap X).rHBd (b : PFC p)) fin
  have caA := powLeSubfield X a ha0 ha1Aux
  have cbA := powLeSubfield X b hb0Aux hb1
  have box := BinFm.monEnd.addBd8 (evalEqMap X) ((a : PFC p) : OnePoint (PFC p)) 0
    (APF.RMA.box ((evalEqMap X).rHBd (a : PFC p)) ((evalEqMap X).rHBd (b : PFC p)))
  rw [BinFm.monEnd.valEqZero29, zero_add, boxMidEqL 0, boxEqTop] at box
  have hSupportMonomEq_12 := BinFm.monEnd.matBd3 (evalEqMap X) ((a : PFC p) : OnePoint (PFC p))
    (APF.RMA.box ((evalEqMap X).rHBd (a : PFC p)) ((evalEqMap X).rHBd (b : PFC p)))
  have self := ZeroSpace.mat31 ((evalEqMap X).rHBd (a : PFC p)) ((evalEqMap X).rHBd (b : PFC p))
  have casesZero : radius ((evalEqMap X).rHBd (a : PFC p)) = radius (evalEqMap X) := BinFm.monEnd.matMatEq _ _
  have c1 := matE (evalEqMap X) (BinFm.monEnd.coeffEqSupp (BinFm.Frobenius.ofPerfectRing (PFC p) p)
    (APF.RMA.box ((evalEqMap X).rHBd (a : PFC p)) ((evalEqMap X).rHBd (b : PFC p))))
  have c2 := matE (APF.RMA.box ((evalEqMap X).rHBd (a : PFC p)) ((evalEqMap X).rHBd (b : PFC p)))
      ((evalEqMap X).rHBd (a : PFC p))
  have hDivNeZeroDistinct_4 : radius ((evalEqMap X).rHBd (a : PFC p)) ^ 2 = radius (evalEqMap X) ^ 2 := by rw [casesZero]
  linarith

theorem powLeSubfield_2 (hsum : cPair (X.nlA 0).up (ValNegSingleton.wfDvdComap X 0 1 ((0 : PFC p) : OnePoint (PFC p))) +
      cPair (X.nlA 0).degEv (ValNegSingleton.wfDvdComap X 0 1 ∞) ≤ κ) (torsionPoints : κ ≤ (evalEqMap X).rHEqSupp) :
    radius (evalEqMap X) ^ 2 ≤
      (evalEqMap X).intSubr ((1 : PFC p) : OnePoint (PFC p))
          ((evalEqMap X).rHBd ((1 : PFC p) : OnePoint (PFC p))) := by
  have e := subfieldEqPow X
  have h0 := BinFm.monEnd.matBd3 (evalEqMap X) ((0 : PFC p) : OnePoint (PFC p)) (X.nlA 0).up
  have hinf := BinFm.monEnd.matBd3 (evalEqMap X) ∞ (X.nlA 0).degEv
  rw [star7] at h0 hinf
  rw [star7, ValNegSingleton.poly27 X zero_ne_one]
  linarith

open Classical in
private def matGroup : GL (Fin 2) (PFC p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1]
    (by simp)

open Classical in
private theorem oneEqMod2 (t : PFC p) : (matGroup : GL (Fin 2) (PFC p)) • ((t : PFC p) : OnePoint (PFC p)) =
    ((1 - t : PFC p) : OnePoint (PFC p)) := by
  simp [matGroup, OnePoint.smul_some_eq_ite, neg_add_eq_sub]

open Classical in
private theorem onePtEqMod : (matGroup : GL (Fin 2) (PFC p)) • (∞ : OnePoint (PFC p)) = ∞ := by
  simp [matGroup, OnePoint.smul_infty_eq_ite]

open Classical in
private theorem algebraMapEqAct
    (hinf : X.a (ValNegSingleton.sgZMod26 p m 0 1) • ValNegSingleton.wfDvdComap X 0 1 ∞ = ValNegSingleton.wfDvdComap X 0 1 ∞) :
    (evalEqMap X).algMap7 matGroup =
      (evalEqMap X).hom (X.act.hom (ValNegSingleton.sgZMod26 p m 0 1))
          (X.act.logAbs (ValNegSingleton.sgZMod26 p m 0 1) Unit) := by
  refine BinFm.monEnd.sMonStepEq _ _ fun s => ?_
  induction s using OnePoint.rec with
  | infty => rw [BinFm.monEnd.algEqAdd, onePtEqMod, BinFm.monEnd.app5, star7]; exact hinf.symm
  | coe t =>
    rw [BinFm.monEnd.algEqAdd, oneEqMod2, BinFm.monEnd.app5, star7, star7]
    exact (ValNegSingleton.sub77 X zero_ne_one t).symm

open Classical in
/-- 逐步推得evalEqMap的等式。 -/
private theorem subfieldEq_33
    (hinf : X.a (ValNegSingleton.sgZMod26 p m 0 1) • ValNegSingleton.wfDvdComap X 0 1 ∞ = ValNegSingleton.wfDvdComap X 0 1 ∞) :
    (evalEqMap X).intSubr ((0 : PFC p) : OnePoint (PFC p)) ((evalEqMap X).rHBd ((0 : PFC p) : OnePoint (PFC p))) =
      (evalEqMap X).intSubr ((1 : PFC p) : OnePoint (PFC p))
          ((evalEqMap X).rHBd ((1 : PFC p) : OnePoint (PFC p))) := by
  have e := algebraMapEqAct X hinf
  have pairIdentity : (matGroup (p := p)) • ((0 : PFC p) : OnePoint (PFC p)) = ((1 : PFC p) : OnePoint (PFC p)) := by
    rw [oneEqMod2, sub_zero]
  have ms := (BinFm.monEnd.matE137 (evalEqMap X) (evalEqMap X) ((0 : PFC p) : OnePoint (PFC p))
    ((evalEqMap X).rHBd ((1 : PFC p) : OnePoint (PFC p))) (matGroup (p := p))).2.2
  have fib : (evalEqMap X).rHBd ((1 : PFC p) : OnePoint (PFC p)) =
      FMS.mapF (X.act.hom (ValNegSingleton.sgZMod26 p m 0 1)) (X.act.logAbs (ValNegSingleton.sgZMod26 p m 0 1) Unit)
        ((evalEqMap X).rHBd ((0 : PFC p) : OnePoint (PFC p))) := by
    rw [← BinFm.monEnd.app5, ← e, BinFm.monEnd.algEqAdd, pairIdentity]
  rw [pairIdentity, e] at ms
  have key : BinFm.monEnd.intSubr ((0 : PFC p) : OnePoint (PFC p))
      (FMS.mapF (X.act.hom (ValNegSingleton.sgZMod26 p m 0 1)) (X.act.logAbs (ValNegSingleton.sgZMod26 p m 0 1) Unit)
        ((evalEqMap X).rHBd ((0 : PFC p) : OnePoint (PFC p))))
      ((evalEqMap X).hom (X.act.hom (ValNegSingleton.sgZMod26 p m 0 1))
          (X.act.logAbs (ValNegSingleton.sgZMod26 p m 0 1) Unit)) =
      (evalEqMap X).intSubr ((0 : PFC p) : OnePoint (PFC p)) ((evalEqMap X).rHBd ((0 : PFC p) : OnePoint (PFC p))) :=
    BinFm.monEnd.monotoneZeroLeOneEq _ _ _ _ _
  rw [← fib] at key
  exact key.symm.trans ms

omit [Fact p.Prime] in
private theorem aevalEqEqBot_3 : eval2 (bVec 1 : VecPow p m) ⊓ eval2 ((p : ZMod (p ^ (m + 1))) • bVec 0) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro
      (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h1 := congrArg (fun v : VecPow p m => v 1) hd
  simp at h1
  simp [← h1]

omit [Fact p.Prime] in
private theorem aevalEqEqBot_4 : eval2 (bVec 1 : VecPow p m) ⊓ eval2
    ((p : ZMod (p ^ (m + 1))) • (bVec 0 + bVec 1)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro
      (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h0 := congrArg (fun v : VecPow p m => v 0) hd
  simp at h0
  rw [← hd, smul_smul, h0, zero_smul]

omit [Fact p.Prime] in
private theorem aevalEqEq_72 : eval2 (bVec 1 : VecPow p m) ⊔ eval2 ((p : ZMod (p ^ (m + 1))) • (bVec 0 + bVec 1)) =
    eval2 (bVec 1 : VecPow p m) ⊔ eval2 ((p : ZMod (p ^ (m + 1))) • bVec 0) := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup.2 ?_)
  · exact ⟨(p : ZMod (p ^ (m + 1))) • bVec 1,
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      (p : ZMod (p ^ (m + 1))) • bVec 0, Submodule.mem_span_singleton_self _, by
        rw [smul_add, add_comm]⟩
  · exact ⟨-((p : ZMod (p ^ (m + 1))) • bVec 1), Submodule.neg_mem _ (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _)), (p : ZMod (p ^ (m + 1))) • (bVec 0 + bVec 1),
      Submodule.mem_span_singleton_self _, by rw [smul_add]; abel⟩

theorem submodSubfieldInlEq
    (hinf : ValNegSingleton.wfDvdComap X 0 1 ∞ = (APF.RMA.box (X.ζ (eval2 (bVec 1))) (X.ζ
        (eval2 ((p : ZMod (p ^ (m + 1))) • bVec 0))))) :
    X.a (ValNegSingleton.sgZMod26 p m 0 1) • ValNegSingleton.wfDvdComap X 0 1 ∞ = ValNegSingleton.wfDvdComap X 0 1 ∞ := by
  have fg := fun v : VecPow p m => (Or.inl (Submodule.fg_span_singleton v) : ModulesH (eval2 v))
  rw [hinf, sg17.boxE, X.zModSubfldEq _ (fg _), X.zModSubfldEq _ (fg _), aevalId3L, aevalId3L, map_smul,
    ValNegSingleton.sgEqSF2 zero_ne_one, ValNegSingleton.sgEqSF zero_ne_one]
  have neg : eval2 (-bVec 1 : VecPow p m) = eval2 (bVec 1) := by
    rw [← neg_one_smul (ZMod (p ^ (m + 1))) (bVec 1 : VecPow p m)]
    exact Submodule.span_singleton_smul_eq isUnit_one.neg _
  rw [neg, X.bGt.mod _ _ (fg _) (fg _), X.bGt.mod _ _ (fg _) (fg _), aevalEqEqBot_3, aevalEqEqBot_4,
      aevalEqEq_72]

/-- 分情况证明 (evalEqMap X).MatEnd 等条件。 -/
theorem subfieldBound
    (hinf : ValNegSingleton.wfDvdComap X 0 1 ∞ = (APF.RMA.box (X.ζ (eval2 (bVec 1))) (X.ζ (eval2 ((p : ZMod (p ^ (m + 1))) • bVec 0)))))
    (hsum : cPair (X.nlA 0).up (ValNegSingleton.wfDvdComap X 0 1 ((0 : PFC p) : OnePoint (PFC p))) +
      cPair (X.nlA 0).degEv (ValNegSingleton.wfDvdComap X 0 1 ∞) ≤ κ)
    (hgen : ∃ a b : PFC p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ radius (evalEqMap X) ^ 2 - cPair (ValNegSingleton.wfDvdComap X 0 1 (a : PFC p))
          (ValNegSingleton.wfDvdComap X 0 1 (b : PFC p))) :
    (evalEqMap X).MatEnd ∧ (evalEqMap X).rHEqSupp ≤ κ ∧
      ∀ t : PFC p, radius (evalEqMap X) ^ 2 ≤ (evalEqMap X).intSubr (t : PFC p) ((evalEqMap X).rHBd (t : PFC p)) := by
  have torsionPoints := finPolyLe X hgen
  refine ⟨(sm52 p (oneMod3 p) (oneMod8 (X.nlA 0).up (ValNegSingleton.poly2 X 0 1 1) (X.nlA 0).degEv)).fin,
    supportMonomMatrixBoundLe X hsum, fun t => ?_⟩
  by_cases h0 : t = 0
  · subst h0
    rw [subfieldEq_33 X (submodSubfieldInlEq X hinf)]
    exact powLeSubfield_2 X hsum torsionPoints
  by_cases h1 : t = 1
  · subst h1
    exact powLeSubfield_2 X hsum torsionPoints
  exact powLeSubfield X t h0 h1

end Omega
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil.OmegaSpanSingletonSmulEqTheory

end

end
end

/- P.M43746 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm

namespace SubmodZModCond_24

variable {p : ℕ} [Fact p.Prime]

theorem countableAux_15 : Countable (ResGeo.PFC p) := by
  have h := Algebra.IsAlgebraic.cardinalMk_le_max (ZMod p) (ResGeo.PFC p)
  rw [max_eq_right Cardinal.mk_le_aleph0] at h
  exact Cardinal.mk_le_aleph0_iff.1 h

theorem matrixAux_136 {σ : Type} [Fintype σ] [DecidableEq σ] : IsFrame (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) := by
  rw [IsFrame, Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrFun hg i
  simpa [Matrix.one_apply, apply_ite (fun x : WittVectorSubfieldCarrier p => x.coeff 0), Finset.sum_apply] using h

/-- 分情况证明 IsFrame (matrixAux_163 α γ t w)。 -/
theorem matrixAux_409 {A σ : Type} [Fintype σ] [DecidableEq σ] {w : Matrix σ A (WittVectorSubfieldCarrier p)} {α γ : σ} (hαγ : α ≠ γ)
    (t : WittVectorSubfieldCarrier p) (hw : IsFrame w) : IsFrame (matrixAux_163 α γ t w) := by
  rw [IsFrame, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ x l, (matrixAux_163 α γ t w x l).coeff 0 =
      (w x l).coeff 0 + if x = α then t.coeff 0 * (w γ l).coeff 0 else 0 := fun x l => by
    simp [matrixAux_163, matrixAux_83, WittVector.add_coeff_zero, apply_ite (fun x : WittVectorSubfieldCarrier p => x.coeff 0),
      WittVector.mul_coeff_zero, eq_comm]
  have key := hw (g + Pi.single γ (g α * t.coeff 0)) (by
    rw [← hg]
    funext l
    simp only [row, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.single_apply,
      ite_mul, zero_mul]
    ring)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using key α
  intro x
  by_cases hx : x = γ
  · subst hx; simpa [hα] using key x
  · simpa [Pi.single_apply, hx] using key x

theorem matrixEq_811 {A σ : Type} [Fintype σ] [DecidableEq σ] (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α γ : σ) (t : WittVectorSubfieldCarrier p) :
    matrixAux_163 α γ t (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) * w = matrixAux_163 α γ t w := by
  ext x l
  simp [matrixAux_163, matrixAux_83, Matrix.mul_apply, add_mul, Finset.sum_add_distrib, Matrix.one_apply, ite_mul]

theorem actBound {K : Type} [Field K] [Infinite K] {Λ : BinFm.Frobenius K} {M N : FMS.{0} K} (φ : M.toSMS.Hom N.toSMS)
    (hφ : ∀ A : M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A) (c : BinFm.monEnd Λ M) :
    (c.hom φ hφ).mat16 ≤ c.mat16 :=
  MeasureTheory.lintegral_mono fun a => BinFm.monEnd2.genSubmonoidEndLe φ hφ (c.step a)

def elimAux_94 {X : Type} [Zero X] (y : ResGeo.PFC p → X) (v : OnePoint (ResGeo.PFC p)) : X := v.elim 0 y

/-- 以 2 * δ + 2 * D / T.card 为上界。 -/
theorem oneLeCard {M : FMS.{0} (ResGeo.PFC p)} (T : Finset (ResGeo.PFC p)) (hT : T.Nonempty)
    (y : ResGeo.PFC p → M.F) {r δ D : ℝ} (hr : 0 ≤ r) (hy : ∀ t ∈ T, radius (y t) = r)
    {c : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) M} (hc : c.MatEnd) (torsionPoints : c.rHEqSupp ≤ D) (hn : radius c = r)
    (hcon : ∀ t ∈ T, r ^ 2 - δ ≤ BinFm.monEnd.intSubr (t : OnePoint (ResGeo.PFC p)) (y t) c) :
    dist c (((T.card : ℝ≥0)⁻¹) • ResGeo.sm34 p (T.map ⟨((↑) : ResGeo.PFC p → OnePoint (ResGeo.PFC p)),
      OnePoint.coe_injective⟩) (elimAux_94 y)) ^ 2 ≤ 2 * δ + 2 * D / T.card := by
  set N := T.map ⟨((↑) : ResGeo.PFC p → OnePoint (ResGeo.PFC p)), OnePoint.coe_injective⟩
  set h := ResGeo.sm34 p N (elimAux_94 y)
  have H := ResGeo.sm52 p N (elimAux_94 y)
  have hm : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hsum : ∀ ξ : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) M,
      BinFm.monEnd.TotalTop N (elimAux_94 y) ξ = ∑ t ∈ T, BinFm.monEnd.intSubr (t : OnePoint (ResGeo.PFC p)) (y t) ξ - ξ.rHEqSupp := fun ξ => by
    simp only [BinFm.monEnd.TotalTop, N, Finset.sum_map]
    rfl
  have low : T.card * (r ^ 2 - δ) - D ≤ cPair c h := by
    have le := H.le c hc
    rw [hsum] at le
    have s := Finset.sum_le_sum hcon
    rw [Finset.sum_const, nsmul_eq_mul] at s
    linarith
  have up : radius h ≤ T.card * r := by
    have e := H.eq
    rw [hsum] at e
    have powNeZero : ∀ t ∈ T, BinFm.monEnd.intSubr (t : OnePoint (ResGeo.PFC p)) (y t) h ≤ r * radius h := fun t ht => by
      have l := BinFm.monEnd.subLeDist h (t : OnePoint (ResGeo.PFC p)) (y t) 0
      rw [BinFm.monEnd.valEqZero29, show dist (y t) 0 = radius (y t) from rfl, hy t ht] at l
      linarith
    have s := Finset.sum_le_sum powNeZero
    rw [Finset.sum_const, nsmul_eq_mul] at s
    have uniformPoints_18 : 0 ≤ h.rHEqSupp := ENNReal.toReal_nonneg
    have n0 := valNN h
    nlinarith [mul_nonneg hm.le hr]
  set u := ((T.card : ℝ≥0)⁻¹) • h
  have nu : radius u ≤ r := by
    rw [val3, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hm]
    exact up
  have valuationEqOne_8 : cPair c u = (T.card : ℝ)⁻¹ * cPair c h := by
    rw [matE, mat4, NNReal.coe_inv, NNReal.coe_natCast, matE]
  have hCardEqBy_91 : r ^ 2 - δ - D / T.card ≤ cPair c u := by
    rw [valuationEqOne_8, le_inv_mul_iff₀ hm]
    have : (T.card : ℝ) * (r ^ 2 - δ - D / T.card) = T.card * (r ^ 2 - δ) - D := by field_simp
    linarith
  rw [intIoi, hn]
  have := pow_le_pow_left₀ (valNN u) nu 2
  have two : 2 * D / T.card = 2 * (D / T.card) := by ring
  linarith

section Rule
variable [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ : ℝ}

def SubmodZModCond_31 (ξ : SubmodZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (α γ : A) (j : Fin n)
    (F : Finset (ResGeo.PFC p)), α ≠ γ → LocU (fun ω α => Z α ω) →
    ∃ c, IsUnitRelativeInequalityAtCond ξ κ Z (1 : Matrix A A (WittVectorSubfieldCarrier p)) α γ (arithmeticAllDegreesForm_8 α γ j) F c

theorem amEqSupp (hR : BaseSubmodZModBotData ζ ξ κ) {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype σ] [DecidableEq σ] (Z : A → MSS → ZMod (p ^ n)) (Z' : A' → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (w' : Matrix σ A' (WittVectorSubfieldCarrier p)) (a : σ × Fin n → ℝ≥0) (hZImpl : LocU (fun ω α => Z α ω)) (hZ' : LocU (fun ω α => Z' α ω))
    (hw : IsFrame w) (hw' : IsFrame w') : radius (ξ Z w a) = radius (ξ Z' w' a) := by
  have e := (hR.gram Z w a a hZImpl hw).trans (hR.gram Z' w' a a hZ' hw').symm
  rw [matEqPow, matEqPow] at e
  exact (pow_left_inj₀ (valNN _) (valNN _) two_ne_zero).1 e

omit [NeZero p] in
theorem distBd35 (lim : PrimeSubfieldCond_2) {x y : W.M.F} {ε : ℝ} (hε : 0 ≤ ε) (h : PPM.SuccH x y ε) :
    dist x y ≤ ε :=
  (lim p W.M fun _ => x).2.2 x y ε W.mass hε h

/-- 逐步推得维特向量的等式。 -/
theorem wittVectorEq_108 (lim : PrimeSubfieldCond_2) (htrAux : SubmodZModCond_4 ξ) (hasFDerivAtEq : SubmodZModCond_31 ξ κ) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) {α γ : σ}
    (j : Fin n) (hαγ : α ≠ γ) (hZImpl : LocU (fun ω α => Z α ω)) (hw : IsFrame w) (t : ResGeo.PFC p) (t' : WittVectorSubfieldCarrier p)
    (ht : t'.coeff 0 = t) :
    ξ Z (matrixAux_163 α γ t' w) (arithmeticAllDegreesForm_8 α γ j) =
      ξ Z (matrixAux_163 α γ (WittVector.teichmuller p t) w) (arithmeticAllDegreesForm_8 α γ j) := by
  obtain ⟨E, hE, opTgt⟩ := htrAux (I := Bool) (τ := fun _ => σ) Z w
    (fun b => matrixAux_163 α γ (if b then t' else WittVector.teichmuller p t) 1) (fun _ => arithmeticAllDegreesForm_8 α γ j) hZImpl hw
    (fun _ => matrixAux_409 hαγ _ matrixAux_136)
  obtain ⟨c, -, -, B, hB, fib⟩ := hasFDerivAtEq E α γ j {t} hαγ hE
  have htBImpl : t ∉ B := Finset.disjoint_singleton_right.1 hB
  have statement_eq_proof_type : ξ E (matrixAux_163 α γ t' 1) (arithmeticAllDegreesForm_8 α γ j) =
      ξ E (matrixAux_163 α γ (WittVector.teichmuller p t) 1) (arithmeticAllDegreesForm_8 α γ j) :=
    (fib t htBImpl t' ht).1.symm.trans (fib t htBImpl _ (WittVector.teichmuller_coeff_zero p t)).1
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨Φ, -, hΦ, -, -, h⟩ := opTgt (ε / 2) (half_pos hε)
  have h₁ := distBd35 lim (half_pos hε).le (h true)
  have h₂ := distBd35 lim (half_pos hε).le (h false)
  simp only [ite_true, ite_false, Bool.false_eq_true, matrixEq_811, statement_eq_proof_type] at h₁ h₂
  linarith [dist_triangle_left (ξ Z (matrixAux_163 α γ t' w) (arithmeticAllDegreesForm_8 α γ j))
    (ξ Z (matrixAux_163 α γ (WittVector.teichmuller p t) w) (arithmeticAllDegreesForm_8 α γ j))
    (PPM.isHomA hΦ (ξ E (matrixAux_163 α γ (WittVector.teichmuller p t) 1) (arithmeticAllDegreesForm_8 α γ j)))]

/-- 选取 c 使 c.MatEnd。 -/
theorem tendstoE (lim : PrimeSubfieldCond_2) (htrAux : SubmodZModCond_4 ξ) (hR : BaseSubmodZModBotData ζ ξ κ) (hasFDerivAtEq : SubmodZModCond_31 ξ κ)
    {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MSS → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) {α γ : σ} (j : Fin n) (hαγ : α ≠ γ) (hZImpl : LocU (fun ω α => Z α ω)) (hw : IsFrame w)
    (T : Finset (ResGeo.PFC p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M, c.MatEnd ∧
      c.rHEqSupp ≤ eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_8 α γ j (α, i)) - eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_8 α γ j (γ, i)) ∧
      radius c = radius (ξ Z w (arithmeticAllDegreesForm_8 α γ j)) ∧ ∀ t ∈ T,
        dist (c.rHBd t) (ξ Z (matrixAux_163 α γ (WittVector.teichmuller p t) w) (arithmeticAllDegreesForm_8 α γ j)) ≤ ε ∧
        radius (ξ Z w (arithmeticAllDegreesForm_8 α γ j)) ^ 2 ≤ c.intSubr t (c.rHBd t) := by
  obtain ⟨E, hE, opTgt⟩ := htrAux (I := T) (τ := fun _ => σ) Z w
    (fun t => matrixAux_163 α γ (WittVector.teichmuller p t.1) 1) (fun _ => arithmeticAllDegreesForm_8 α γ j) hZImpl hw
    (fun _ => matrixAux_409 hαγ _ matrixAux_136)
  obtain ⟨c, fin, dg, B, hB, fib⟩ := hasFDerivAtEq E α γ j T hαγ hE
  obtain ⟨Φ, -, hΦ, -, -, h⟩ := opTgt ε hε
  have matrixEqEval_2 : ∀ t ∉ B, c.rHBd t = ξ E (matrixAux_163 α γ (WittVector.teichmuller p t) 1) (arithmeticAllDegreesForm_8 α γ j) ∧
      radius (ξ E 1 (arithmeticAllDegreesForm_8 α γ j)) ^ 2 ≤
        c.intSubr t (ξ E (matrixAux_163 α γ (WittVector.teichmuller p t) 1) (arithmeticAllDegreesForm_8 α γ j)) :=
    fun t ht => fib t ht _ (WittVector.teichmuller_coeff_zero p t)
  have hMvPolyEq_56 : radius (ξ E 1 (arithmeticAllDegreesForm_8 α γ j)) = radius (ξ Z w (arithmeticAllDegreesForm_8 α γ j)) :=
    amEqSupp hR E Z 1 w _ hE hZImpl matrixAux_136 hw
  have Dg := actBound Φ (hΦ Unit) c
  refine ⟨c.hom Φ (hΦ Unit), ne_top_of_le_ne_top fin Dg, (ENNReal.toReal_mono fin Dg).trans dg, ?_,
    fun t ht => ⟨?_, ?_⟩⟩
  · obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset B
    have iso : ∀ x : W.M.F, radius (FMS.mapF Φ (hΦ Unit) x) = radius x := fun x => by
      have d := (FMS.isoCone Φ (hΦ Unit)).dist_eq x 0
      rw [FMS.coneEqZero] at d
      exact d
    rw [← BinFm.monEnd.matMatEq _ (t₀ : OnePoint (ResGeo.PFC p)), BinFm.monEnd.app5, iso, (matrixEqEval_2 t₀ ht₀).1]
    exact amEqSupp hR E Z _ w _ hE hZImpl (matrixAux_409 hαγ _ matrixAux_136) hw
  · have d := distBd35 lim hε.le (h ⟨t, ht⟩)
    rw [BinFm.monEnd.app5, (matrixEqEval_2 t (Finset.disjoint_right.1 hB ht)).1]
    simpa only [matrixEq_811] using d
  · rw [BinFm.monEnd.app5, BinFm.monEnd.monotoneZeroLeOneEq, ← hMvPolyEq_56]
    have f := matrixEqEval_2 t (Finset.disjoint_right.1 hB ht)
    rw [f.1]
    exact f.2

theorem tendstoGtAtTop_73 (C : ℝ) : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat C)
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- 逐步推得与c有关的存在性结论。 -/
theorem admEqRange (lim : PrimeSubfieldCond_2) (htrAux : SubmodZModCond_4 ξ) (hR : BaseSubmodZModBotData ζ ξ κ) (hasFDerivAtEq : SubmodZModCond_31 ξ κ)
    {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MSS → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) {α γ : σ} (j : Fin n) (F : Finset (ResGeo.PFC p)) (hαγ : α ≠ γ)
    (hZImpl : LocU (fun ω α => Z α ω)) (hw : IsFrame w) : ∃ c, IsUnitRelativeInequalityAtCond ξ κ Z w α γ (arithmeticAllDegreesForm_8 α γ j) F c := by
  have := countableAux_15 (p := p)
  have : Denumerable (ResGeo.PFC p) := (nonempty_denumerable _).some
  have := L2F.completeSpace (L := BinFm.monEnd2 (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M)
  set q : ℕ ≃ ResGeo.PFC p := (Denumerable.eqv (ResGeo.PFC p)).symm
  set e := arithmeticAllDegreesForm_8 α γ j
  set D := eNNRealLeMetric n κ (fun i => e (α, i)) - eNNRealLeMetric n κ (fun i => e (γ, i))
  set r := radius (ξ Z w e)
  set z : ResGeo.PFC p → W.M.F := fun t => ξ Z (matrixAux_163 α γ (WittVector.teichmuller p t) w) e
  set T : ℕ → Finset (ResGeo.PFC p) := fun k => (Finset.range (k + 1)).map q.toEmbedding
  have hr : 0 ≤ r := valNN _
  have hz : ∀ t, radius (z t) = r := fun t => amEqSupp hR Z Z _ w e hZImpl hZImpl (matrixAux_409 hαγ _ hw) hw
  have yMemT : ∀ t k, q.symm t ≤ k → t ∈ T k := fun t k h =>
    Finset.mem_map.2 ⟨q.symm t, Finset.mem_range.2 (by omega), q.apply_symm_apply t⟩
  choose c fin dg norm opTgt using fun k : ℕ =>
    tendstoE lim htrAux hR hasFDerivAtEq Z w j hαγ hZImpl hw (T k) (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  have con : ∀ k, ∀ t ∈ T k, r ^ 2 - r / ((k : ℝ) + 1) ≤ (c k).intSubr t (z t) := fun k t ht => by
    have l := BinFm.monEnd.subLeDist (c k) (t : OnePoint (ResGeo.PFC p)) ((c k).rHBd t) (z t)
    have d := mul_le_mul_of_nonneg_right (opTgt k t ht).1 (valNN (c k))
    rw [norm k] at d l
    have : 1 / ((k : ℝ) + 1) * r = r / ((k : ℝ) + 1) := by ring
    linarith [(opTgt k t ht).2]
  have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans (dg 0)
  have rangeBd2 : CauchySeq c := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * √((2 * r + 2 * D) / ((N : ℝ) + 1))) (fun k l N hk hl => ?_) ?_
    · have card : ((T N).card : ℝ) = (N : ℝ) + 1 := by simp [T]
      have bound : ∀ m, N ≤ m → dist (c m) (((T N).card : ℝ≥0)⁻¹ • ResGeo.sm34 p ((T N).map
          ⟨((↑) : ResGeo.PFC p → OnePoint (ResGeo.PFC p)), OnePoint.coe_injective⟩) (elimAux_94 z)) ≤
            √((2 * r + 2 * D) / ((N : ℝ) + 1)) := fun m hm => by
        refine Real.le_sqrt_of_sq_le ?_
        have le := oneLeCard (T N) ⟨q 0, yMemT _ N (by simp)⟩ z hr (fun t _ => hz t) (fin m) (dg m) (norm m)
          (δ := r / ((N : ℝ) + 1)) fun t ht => by
            have mono : r / ((m : ℝ) + 1) ≤ r / ((N : ℝ) + 1) :=
              div_le_div_of_nonneg_left hr (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
            have sub : T N ⊆ T m := Finset.map_subset_map.2 fun x hx => by
              simp only [Finset.mem_range] at hx ⊢; omega
            linarith [con m t (sub ht)]
        rw [card] at le
        have : 2 * (r / ((N : ℝ) + 1)) + 2 * D / ((N : ℝ) + 1) = (2 * r + 2 * D) / ((N : ℝ) + 1) := by ring
        linarith
      linarith [dist_triangle_right (c k) (c l) (((T N).card : ℝ≥0)⁻¹ • ResGeo.sm34 p ((T N).map
          ⟨((↑) : ResGeo.PFC p → OnePoint (ResGeo.PFC p)), OnePoint.coe_injective⟩) (elimAux_94 z)), bound k hk,
        bound l hl]
    · have h := ((Real.continuous_sqrt.tendsto 0).comp (tendstoGtAtTop_73 (2 * r + 2 * D))).const_mul 2
      simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using h
  obtain ⟨c', lim'⟩ := cauchySeq_tendsto_of_complete rangeBd2
  have Dg : c'.mat16 ≤ ENNReal.ofReal D := by
    refine (BinFm.monEnd.matLeLiminf c' c lim').trans (Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_))
    rw [← ENNReal.ofReal_toReal (fin k)]
    exact ENNReal.ofReal_le_ofReal (dg k)
  have powLeAck : c'.MatEnd := ne_top_of_le_ne_top ENNReal.ofReal_ne_top Dg
  have hTendstoIffDistTendstoZeroEq := tendsto_iff_dist_tendsto_zero.1 lim'
  have hTendstoEq_13 : ∀ s : OnePoint (ResGeo.PFC p), Tendsto (fun k => (c k).rHBd s) atTop (𝓝 (c'.rHBd s)) := fun s =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => BinFm.monEnd.distBd21 _ _ s) hTendstoIffDistTendstoZeroEq)
  have hSubfield : ∀ t : ResGeo.PFC p, c'.rHBd t = z t := fun t => by
    refine dist_le_zero.1 (le_of_tendsto_of_tendsto ((hTendstoEq_13 t).dist tendsto_const_nhds) (tendstoGtAtTop_73 1)
      (eventually_atTop.2 ⟨q.symm t, fun k hk => (opTgt k t (yMemT t k hk)).1⟩))
  have hPowEq_266 : ∀ t : ResGeo.PFC p, r ^ 2 ≤ c'.intSubr t (z t) := fun t => by
    have addBound_87 : Tendsto (fun k : ℕ => r ^ 2 - r / ((k : ℝ) + 1) - r * dist (c k) c') atTop (𝓝 (r ^ 2 - 0 - r * 0)) :=
      (tendsto_const_nhds.sub (tendstoGtAtTop_73 r)).sub (hTendstoIffDistTendstoZeroEq.const_mul r)
    rw [sub_zero, mul_zero, sub_zero] at addBound_87
    refine le_of_tendsto addBound_87 (eventually_atTop.2 ⟨q.symm t, fun k hk => ?_⟩)
    have l := BinFm.monEnd.subLeDist5 (c k) c' (t : OnePoint (ResGeo.PFC p)) (z t)
    rw [hz] at l
    linarith [con k t (yMemT t k hk)]
  refine ⟨c', powLeAck, ENNReal.toReal_le_of_le_ofReal hD Dg, ∅, Finset.disjoint_empty_left F, fun t _ t' ht => ?_⟩
  rw [wittVectorEq_108 lim htrAux hasFDerivAtEq Z w j hαγ hZImpl hw t t' ht]
  exact ⟨hSubfield t, hPowEq_266 t⟩

end Rule

end SubmodZModCond_24
theorem limAux_2 : SubmodZModCond_24 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ _ htrAux hR hasFDerivAtEq A σ _ _ _ _ Z w α γ j F hαγ hZImpl hw
  exact SubmodZModCond_24.admEqRange lim htrAux hR hasFDerivAtEq Z w j F hαγ hZImpl hw

end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

/- P.M36519 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm RMA

variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private def matrixDep_17 (n : ℕ) (β : WCP.inrE dep) : G.mat2 dep × Fin n → ℝ≥0 := fun q =>
  if q.1 = (β, false) ∧ (q.2 : ℕ) = β.1.2 then 1 else 0

private theorem depAux_108 (n : ℕ) :
    G.wt dep (n := n) (eval3 (∅ : Finset (WCP.inrE dep))) 0 = 0 := by
  funext q
  simp [G.wt, eval3]

private theorem depAux_101 (n : ℕ) {β : WCP.inrE dep} {T : Finset (WCP.inrE dep)}
    (hβ : β ∉ T) : G.wt dep (n := n) (eval3 (insert β T)) 0 = matrixDep_17 n β + G.wt dep (eval3 T) 0 := by
  funext q
  rcases q with ⟨⟨γ, b⟩, k⟩
  by_cases hγ : γ = β
  · subst hγ
    cases b <;> simp [G.wt, eval3, matrixDep_17, hβ, G.InrD.matDep]
  · cases b <;> simp [G.wt, eval3, matrixDep_17, hγ, G.InrD.matDep]

private theorem matrixEq_1202 {p : ℕ} [Fact p.Prime] (y : ι → WittVectorSubfieldCarrier p) (β : WCP.inrE dep) :
    (Matrix.of (G.rkE dep y fun α : G.mat2 dep => Pi.single α (1 : WittVectorSubfieldCarrier p))).submatrix
      (fun _ : Unit => (β, false)) id = matrixAux_177 β (y β.1.1) := by
  ext _ x
  rcases x with ⟨γ, b⟩
  by_cases hγ : γ = β
  · subst hγ
    cases b <;> simp [G.rkE, matrixAux_177, G.InrD.submatId]
  · cases b <;> simp [G.rkE, matrixAux_177, G.InrD.submatId, hγ]

private theorem matrixDepEqSingle (n : ℕ) (β : WCP.inrE dep) (hβ : β.1.2 < n) :
    (fun q : Unit × Fin n => matrixDep_17 n β ((β, false), q.2)) = Pi.single ((), ⟨β.1.2, hβ⟩) 1 := by
  funext ⟨⟨⟩, k⟩
  simp [matrixDep_17, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

/-- 分情况证明条件 PrimeNeZeroCond_78。 -/
theorem depCone : PrimeNeZeroCond_78 := by
  intro p _ _ W n ζ ξ κ ι _ _ dep E y hj matNeZero hE hw
  have cone : ∀ T, matrixFinrankEq ξ E y T =
      ξ E (Matrix.of (G.rkE dep y fun α : G.mat2 dep => Pi.single α (1 : WittVectorSubfieldCarrier p))) (G.wt dep (eval3 T) 0) := fun _ => rfl
  refine ⟨?_, fun β T hβ => ?_⟩
  · rw [cone, depAux_108]
    calc _ = ξ E _ ((0 : ℝ≥0) • (0 : G.mat2 dep × Fin n → ℝ≥0)) := by rw [zero_smul]
      _ = 0 := by rw [matNeZero.smul E _ 0 0 hE hw, RMA.valEqZero3]
  · rw [cone, cone, depAux_101 n hβ, matNeZero.add E _ _ _ hE hw]
    congr 1
    let i : Unit ↪ G.mat2 dep := ⟨fun _ => (β, false), fun _ _ _ => rfl⟩
    rw [matNeZero.sub E _ i _ hE hw]
    · rw [← matrixEq_1202 y β, ← matrixDepEqSingle n β (hj β)]
      rfl
    · rintro ⟨γ, k⟩ hγ
      rw [matrixDep_17]
      split_ifs with h
      · exact absurd ⟨(), h.1.symm⟩ hγ
      · rfl

end Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
end
end

/- P.M16313 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
open APF APF.PPM Arithmetic.AllDegreesForm

namespace PrimeDepCond_16

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

theorem singleMatrix_3 [DecidableEq ι] (a l : G.mat2 dep) :
    ((Pi.single a (1 : WittVectorSubfieldCarrier p) : G.mat2 dep → WittVectorSubfieldCarrier p) l).coeff 0 = (Pi.single a (1 : ResGeo.PFC p) : G.mat2 dep → _) l := by
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp [WittVector.one_coeff_zero, WittVector.zero_coeff]

def wittShear (c : ι → ResGeo.PFC p) : (G.mat2 dep → ResGeo.PFC p) →ₗ[ResGeo.PFC p] (G.mat2 dep → ResGeo.PFC p) where
  toFun x α := x α + if α.2 then c α.1.submatId * x (α.1, false) else 0
  map_add' x x' := by
    funext α
    rcases α with ⟨β, _ | _⟩ <;> simp; ring
  map_smul' a x := by
    funext α
    rcases α with ⟨β, _ | _⟩ <;> simp; ring

theorem linearMapKer_8 (c : ι → ResGeo.PFC p) : LinearMap.ker (wittShear (dep := dep) c) = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr fun x h => ?_
  have hf : ∀ β, x (β, false) = 0 := fun β => by simpa [wittShear] using congrFun h (β, false)
  funext ⟨β, b⟩
  cases b
  · exact hf β
  · simpa [wittShear, hf] using congrFun h (β, true)

end PrimeDepCond_16

open PrimeDepCond_16 in
theorem depKey_2 : PrimeDepCond_16 := by
  intro p _ ι _ _ dep y
  have key : (fun α l => (Matrix.of (G.rkE dep y fun α : G.mat2 dep => Pi.single α (1 : WittVectorSubfieldCarrier p)) α l).coeff 0) =
      wittShear (dep := dep) (fun i => (y i).coeff 0) ∘ Pi.basisFun (ResGeo.PFC p) (G.mat2 dep) := by
    funext α l
    rcases α with ⟨β, _ | _⟩ <;>
      simp only [Matrix.of_apply, G.rkE, Pi.add_apply, Pi.smul_apply, smul_eq_mul, WittVector.add_coeff_zero,
        WittVector.mul_coeff_zero, singleMatrix_3] <;>
      rcases l with ⟨γ, _ | _⟩ <;> simp [wittShear, Pi.single_apply] <;> split_ifs <;> simp_all
  have h := (Pi.basisFun (ResGeo.PFC p) (G.mat2 dep)).linearIndependent.map'
    (wittShear (dep := dep) fun i => (y i).coeff 0) (linearMapKer_8 _)
  rw [← key] at h
  exact h

end Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
end
end

/- P.M09936 -/
section
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
open APF APF.PPM APF.ResGeo RMA

variable {p : ℕ} [Fact p.Prime] {Ω M : FMS.{0} (PFC p)}

private theorem existsIsHomogUnits {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → MatMod Ω) (hL : ∀ z, (L z).degEv = (L 0).degEv)
    {Φ : Ω.toSMS.Hom M.toSMS} (h : FMS.SubAppH Φ)
    (castGtNe : ∀ ξ ε, SuccH (sgSub ((ofFnUnits L D ε)⁻¹ * (ofFnUnits L D ξ)⁻¹ * ofFnUnits L D (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, SuccH (sgSub (ofFnUnits L D z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)) :
    ∃ u : PrStab (fun z => (L z).map h) D c, ∀ ξ, u.U ξ = ofFnUnits (fun z => (L z).map h) D ξ := by
  obtain ⟨co, optionEquivLeftCoeff, g, g', mvPNeEval, adjLeSm⟩ := exCommuteStab (fun z => (L z).map h) D fun z => congrArg (isHomA h) (hL z)
  refine ⟨⟨ofFnUnits _ D, one35 _ D, co, optionEquivLeftCoeff, g, g', mvPNeEval, adjLeSm, fun ξ ε => ?_, fun z => ?_⟩, fun _ => rfl⟩
  · have := (isHomIff h).2 (castGtNe ξ ε)
    have inv : ∀ η, Units.map (appIdSub Φ).toMonoidHom (ofFnUnits L D η)⁻¹ = (ofFnUnits (fun z => (L z).map h) D η)⁻¹ :=
      fun η => (map_inv _ _).trans (congrArg _ (unitsE L D h η))
    rwa [isHomEqSgSub, (Units.map _).map_mul, (Units.map _).map_mul, inv, inv, unitsE L D h] at this
  · have := (isHomIff h).2 (pt z)
    rwa [isHomEqSgSub, unitsE L D h] at this

theorem maxFilterUpwards : PrimeSubfieldCond_29 := by
  intro p _ m Ω M κ X Φ h hp
  obtain ⟨c₁, castGtNe⟩ := X.wittSF3 hp
  obtain ⟨c₂, pt⟩ := X.neZeroNeZero hp
  refine ⟨max c₁ c₂, ?_⟩
  filter_upwards [castGtNe, pt] with D castGtNe pt
  refine existsIsHomogUnits X.finsuppEqAdd (fun z => (X.stabEq2 z).trans (X.stabEq2 0).symm) h (fun ξ ε => ?_) fun z => ?_
  · exact (castGtNe (ξ, ε)).mono (by gcongr; exact le_max_left _ _)
  · exact (pt z).mono (by gcongr; exact le_max_right _ _)

end Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
end
end

/- P.M79757 -/
section
namespace Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2

theorem arithmeticAllDegreesForm_49 : Arithmetic.AllDegreesForm.PrimeNeZeroCond_57 :=
  arithmeticAllDegreesForm_55 depElimInr_2 maxFilterUpwards castNonnegConst depKey_2 depCone coneShift

end Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
end

/- P.M12978 -/
section
namespace Arithmetic.AllDegreesForm.CMProps

theorem depMax_2 :
    PrimeDepCond_14 ∧ PrimeSubfieldCond_20 ∧ PrimeNeZeroCond_58 ∧ PrimeNeZeroCond_57 ∧ ComparisonConstantDiagonalCond ∧ ComparisonConstantDiagonalCond_2 ∧
      ArithCond_53 :=
  ⟨DepWittVectorTheory_2.depSubfieldGoalOf, MatAlg.mulPosIffOfPosLeftPos, depHZDepTransport, DepFactTheory_2.arithmeticAllDegreesForm_49, arithmeticAllDegreesForm_61,
    depMax_3, DepFrobeniusTheory.hzeroDepDepHcont⟩

end Arithmetic.AllDegreesForm.CMProps
end

/- P.M59375 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.SlopeReduction
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo CMProps CMProps.DepFrobeniusTheory

open E.ConstantFamily in
theorem cardBoundCount : DepConstantFamilyCond :=
  have cardBd2 : DepElimInrCond := evalBoundDep_3 unfoldAddMul
  have count : DepGeneralPositionCond := cardBoundDep cardBd2
  have total : DepDepCondCond_4 := depCount_2 (evalBoundDep unfoldAddMul)
  have existsAlgIndepOnInjective : DepMaxCond_2 := totDep total (depCount (evalBoundDep_2 unfoldAddMul))
  let ⟨h₁, h₂, h₃, h₄, h₅, h₆, _⟩ := depMax_2
  depHmarked h₃ (hzeroDep (depHcont_2 h₁ h₂ h₃ h₄ depRep depHcont depValEq depElimInr)
    depKey depWeight depMemFilter
    (h₆ depGeneralPosition (h₅ existsAlgIndepOnInjective cardBd2 count) (depWide existsAlgIndepOnInjective cardBd2 count) (depSubmod_3 existsAlgIndepOnInjective total count) existsAlgIndepOnInjective total))

/-- 构造满足维特向量条件的 s。 -/
theorem addBound_198 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n a k : ℕ) (hNeA : Nonempty ι)
    (hDepPos_3 : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι ≤ a) (hn : n ≤ a) (hk : 1 ≤ k) :
    ∃ s : UFRep, s.A ≤ E.ConstantFamily.comparisonConstant (a ^ 2) a k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ E.ConstantFamily.comparisonConstant (a ^ 2) a k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (σ : ℝ) (l : ℝ≥0)
      {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (w : G.mat2 dep → A → WittVectorSubfieldCarrier p) {V : Type}
      (y : V → ι → WittVectorSubfieldCarrier p), ModuleRealization ζ ξ (σ ^ 2) l → LocU (fun ω α => Z α ω) → IsFrame (Matrix.of w) → E.ConstantFamily.comparisonConstant (a ^ 2) a k ≤ σ →
      σ ^ 3 ≤ p → 1 ≤ E.ConstantFamily.comparisonConstant (a ^ 2) a k * relDep_2 ξ Z w σ s ∧ ∀ x x' : sm6 (IhCases ι V), x.ForAllA (IhCases.SrLam k) → x'.ForAllA (IhCases.SrLam k) →
        saMvP2 x + saMvP2 x' ≤ k →
        |RLat.rel (subAux_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
            (subAux_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
          relDep_2 ξ Z w σ s * evalSubmodSubfield p dep (s.N * σ) y x x'| ≤ 1 / k * relDep_2 ξ Z w σ s := by
  have hnum : E.ConstantFamily.ComparisonConstantMaxCond := E.ConstantFamily.oneLeMulOfOneLeOfOneLe_4 E.ConstantFamily.maxNonneg
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hNeA
    exact le_trans (hDepPos_3 l).1 (hDepPos_3 l).2
  have : Nonempty (WCP.inrE dep) := by
    obtain ⟨l⟩ := hNeA
    exact ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩
  have hb1 : 1 ≤ E.ConstantFamily.sgEval dep := Fintype.card_pos
  have hbkAux : E.ConstantFamily.sgEval dep ≤ a ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : WCP.inrE dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc E.ConstantFamily.sgEval dep ≤ Fintype.card ι * n := h
      _ ≤ a * a := Nat.mul_le_mul hι hn
      _ = a ^ 2 := (sq a).symm
  have hordAux : ∀ β : WCP.inrE dep, fIff dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨hε0, hSubMemPow, hDep_5, poly120⟩ := E.ConstantFamily.maxNonneg.2 (E.ConstantFamily.sgEval dep) k hk
  obtain ⟨hA1, hN, hAF, hFAux_2, hIntermediateFieldEq_2⟩ := hnum (E.ConstantFamily.sgEval dep) n k hb1 hn1 hk
  obtain ⟨hA, hvAux, par⟩ := E.ConstantFamily.cardMulNonneg (WCP.inrE dep) (fIff dep) n
    (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k) hε0 hDep_5 hn1 hordAux
  have core := cardBoundCount dep n k hNeA hDepPos_3 hk (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k) hε0 hSubMemPow hDep_5 poly120
    (E.ConstantFamily.maxSqrt (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k))
    (E.ConstantFamily.maxSqrt_2 (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k))
    (E.ConstantFamily.maxMaxSqrt (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k))
    (E.ConstantFamily.maxMaxSqrt_2 (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k)) hA hvAux par
  have hmono : (E.ConstantFamily.comparisonConstant (E.ConstantFamily.sgEval dep) n k : ℝ) ≤ E.ConstantFamily.comparisonConstant (a ^ 2) a k := by
    exact_mod_cast E.ConstantFamily.leAddLeftPosOfNeZero _ _ _ _ _ _ hbkAux hn le_rfl
  refine ⟨⟨E.ConstantFamily.maxSqrt (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k), E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k, hA, hε0⟩,
    hAF.trans hmono, hSubMemPow, ?_, ?_, ?_⟩
  · show E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k / E.ConstantFamily.maxSqrt (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (E.ConstantFamily.comparisonConstant (a ^ 2) a k : ℝ) *
      (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k / E.ConstantFamily.maxSqrt (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ ξ σ l A _ _ Z w V y hC hU hw hσ hp
    obtain ⟨hl, hZModEq_6⟩ := core p W ζ ξ σ l Z w y hC hU hw ((hIntermediateFieldEq_2.trans hmono).trans hσ) hp
    refine ⟨?_, hZModEq_6⟩
    calc (1 : ℝ) ≤ E.ConstantFamily.comparisonConstant (E.ConstantFamily.sgEval dep) n k *
          (E.ConstantFamily.maxMaxSqrt (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k) / 2) := hFAux_2
      _ ≤ E.ConstantFamily.comparisonConstant (a ^ 2) a k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end Arithmetic.AllDegreesForm.SlopeReduction
end
end

/- P.M69856 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open NumberField modularCard

/-- 利用单调性证明基数的比较关系。 -/
private theorem univLePow_2 (r : ℕ) : ∀ j : ℕ,
    (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j).card ≤ (r + 1) ^ j
  | 0 => by
    calc _ ≤ ({∅} : Finset (Finset (Fin r))).card := by
          apply Finset.card_le_card
          intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero,
            Finset.card_eq_zero] at hI
          simp [hI]
      _ = (r + 1) ^ 0 := by simp
  | j + 1 => by
    have hsub : (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j + 1) ⊆
        (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j) ∪
          Finset.powersetCard (j + 1) Finset.univ := by
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rcases Nat.lt_or_ge I.card (j + 1) with h | h
      · apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Finset.mem_union_right
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (r + 1) ^ j + r ^ (j + 1) := by
          gcongr
          · exact univLePow_2 r j
          · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow _ _
      _ ≤ (r + 1) ^ (j + 1) := by
          calc (r + 1) ^ j + r ^ (j + 1) = (r + 1) ^ j + r * r ^ j := by ring
            _ ≤ (r + 1) ^ j + r * (r + 1) ^ j := by gcongr; omega
            _ = (r + 1) ^ (j + 1) := by ring

private theorem cardLePow_22 (m r : ℕ) : Fintype.card (CardCarrier_2 m r) ≤ (r + 1) ^ m := by
  calc Fintype.card (CardCarrier_2 m r)
        ≤ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ m).card := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    _ ≤ _ := univLePow_2 r m

private theorem updateEqSum_2 {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (f : ι → ℕ) (i : ι) (k : ℕ) (φ : ℕ → ι → M) :
    ∑ x, φ (Function.update f i k x) x + φ (f i) i = ∑ x, φ (f x) x + φ k i := by
  have h : ∑ x ∈ Finset.univ.erase i, φ (Function.update f i k x) x =
      ∑ x ∈ Finset.univ.erase i, φ (f x) x :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h, Function.update_self]
  abel

private theorem sumBound_71 {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℕ) : ∑ x : {x // p x}, f x.1 ≤ ∑ x, f x := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) f]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

set_option maxHeartbeats 1000000 in
/-- 用归纳法证明条件 CardCondHeightTransferCond_2。 -/
theorem sizeAux_8 : CardCondHeightTransferCond_2 := by
  intro dualCond_7 cardFinset_2 cardFinset_3 A n L hL H T G c₀ hF j hj
  have hSigma : 100 ≤ L.U := hL.arithmeticAllDegreesFormLe.1
  have hn : 0 < n := hL.arithmeticAllDegreesFormLe.2.1
  have hxU : (L.U : ℝ) ≤ L.x := hL.size.2.2.2
  have logDiscr_22 : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have hJU : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J := hL.size.1
  have hHJ : 4 * H ≤ L.J := hF.size.1
  have hValueNonneg_25 : 0 ≤ G.ℓ := G.weight.1
  have hMulBound_27 : G.ℓ * G.r ≤ H := G.weight.2
  have hcnt : 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n ≤ L.U := hF.count.2
  have hN : 2 * 2 ^ G.r + 2 ≤ L.N := hF.count.1
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hSigma
  have extAux : (1 : ℝ) ≤ L.U := by linarith
  have hx0 : 0 ≤ L.x := by linarith
  have hH0 : 0 ≤ H := le_trans (mul_nonneg hValueNonneg_25 (Nat.cast_nonneg _)) hMulBound_27
  have hP1 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have asIdealAux_4 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn.ne' _
  have hValEqBy_3 : (G.r + 1) ^ j ≤ (G.r + 1) ^ n := Nat.pow_le_pow_right (by omega) hj
  have hK : Fintype.card (CardCarrier_2 j G.r) ≤ (G.r + 1) ^ n :=
    (cardLePow_22 j G.r).trans hValEqBy_3
  have hrUImpl_2 : G.r + 1 ≤ L.U :=
    calc G.r + 1 ≤ (G.r + 1) ^ n := asIdealAux_4
      _ ≤ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ L.U := hcnt
  have hrUImpl : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast hrUImpl_2
  have hnPAux : 24 * n * (G.r + 1) ^ n ≤ L.U := by
    refine le_trans ?_ hcnt
    have h1 : n ≤ n ^ 2 * (c₀ + 1) := by nlinarith
    nlinarith
  have hPowEqBy_27 : 100 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := by
    calc 100 * (L.U : ℝ) ≤ L.U * L.U := by nlinarith
      _ = (L.U : ℝ) ^ 2 := by ring
      _ ≤ (L.U : ℝ) ^ 15 := pow_le_pow_right₀ extAux (by norm_num)
  have hPowEqBy_125 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 30 := by
    calc 100 * (L.U : ℝ) ^ 15 ≤ L.U * (L.U : ℝ) ^ 15 := by gcongr
      _ = (L.U : ℝ) ^ 16 := by ring
      _ ≤ (L.U : ℝ) ^ 30 := pow_le_pow_right₀ extAux (by norm_num)
  have hPowEqBy_104 : 100 * (L.U : ℝ) ^ 30 ≤ (L.U : ℝ) ^ 36 := by
    calc 100 * (L.U : ℝ) ^ 30 ≤ L.U * (L.U : ℝ) ^ 30 := by gcongr
      _ = (L.U : ℝ) ^ 31 := by ring
      _ ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ extAux (by norm_num)
  have hJx : (L.U : ℝ) ^ 36 * L.x ≤ L.J := by
    have h1 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := by positivity
    have h2 : (L.U : ℝ) ^ 36 * (L.H + L.x) = (L.U : ℝ) ^ 36 * L.H + (L.U : ℝ) ^ 36 * L.x := by
      ring
    linarith
  have realAux_118 : 100 * (L.U * L.x) ≤ (L.U : ℝ) ^ 15 * L.x := by
    have := mul_le_mul_of_nonneg_right hPowEqBy_27 hx0; linarith
  have hPowEqPowNonneg_5 : 100 * ((L.U : ℝ) ^ 15 * L.x) ≤ (L.U : ℝ) ^ 30 * L.x := by
    have := mul_le_mul_of_nonneg_right hPowEqBy_125 hx0; linarith
  have hPowEqBy_110 : 100 * ((L.U : ℝ) ^ 30 * L.x) ≤ (L.U : ℝ) ^ 36 * L.x := by
    have := mul_le_mul_of_nonneg_right hPowEqBy_104 hx0; linarith
  have hrx : (4 * (G.r : ℝ) + 6) * L.x ≤ 5 * (L.U * L.x) := by
    have := mul_le_mul_of_nonneg_right (by linarith : 4 * (G.r : ℝ) + 6 ≤ 5 * L.U) hx0
    linarith
  have isPreconnected12 : (Finset.univ : Finset (Fin G.r)).card = G.r := by simp
  have tree := dualCond_7 L hL G c₀ hF Finset.univ 0 j (by rw [isPreconnected12]; omega) hj
  rw [isPreconnected12] at tree
  simp only [Nat.cast_zero, mul_zero, sub_zero] at tree

  let mvPIffEval : Unit ⊕ CardCarrier_2 j G.r → {I : Finset (Fin G.r) // I ⊆ Finset.univ} :=
    Sum.elim (fun _ => ⟨∅, Finset.empty_subset _⟩) fun B => ⟨B.1, Finset.subset_univ _⟩
  have hrows : Function.Injective mvPIffEval := by
    rintro (⟨⟩ | B) (⟨⟩ | B') h
    · rfl
    · have h' := congrArg (fun I => I.1.card) h
      have := B'.2.1
      simp only [mvPIffEval, Sum.elim_inl, Sum.elim_inr, Finset.card_empty] at h'
      omega
    · have h' := congrArg (fun I => I.1.card) h
      have := B.2.1
      simp only [mvPIffEval, Sum.elim_inl, Sum.elim_inr, Finset.card_empty] at h'
      omega
    · have h' : B.1 = B'.1 :=
        congrArg (fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => I.1) h
      exact congrArg Sum.inr (Subtype.ext h')
  have hzeroA : ∀ I : {I : Finset (Fin G.r) // I ⊆ Finset.univ}, I ∉ Set.range mvPIffEval →
      j - I.1.card = 0 := by
    intro I hI
    by_contra h
    apply hI
    by_cases h0 : I.1.card = 0
    · refine ⟨Sum.inl (), Subtype.ext ?_⟩
      simp [mvPIffEval, Finset.card_eq_zero.1 h0]
    · exact ⟨Sum.inr ⟨I.1, by omega, by omega⟩, rfl⟩
  have mulLeAdd := ((cardFinset_3 L hL _ _ _ _ _).2 tree).2.2.2.1 mvPIffEval hrows hzeroA
  let vars : Finset (Fin G.r) → {I : Finset (Fin G.r) // I ⊆ Finset.univ} :=
    fun I => ⟨I, Finset.subset_univ I⟩
  let w2A : Unit ⊕ CardCarrier_2 j G.r → Finset (Fin G.r) → A.psIdl := fun β J => phaseAux G.s (mvPIffEval β).1 J
  let S₀ : ℕ := ∑ I : CardCarrier_2 j G.r, (j - I.1.card)
  have hCard4 : S₀ ≤ n * (G.r + 1) ^ n := by
    calc S₀ ≤ ∑ _I : CardCarrier_2 j G.r, j := Finset.sum_le_sum fun I _ => Nat.sub_le _ _
      _ = Fintype.card (CardCarrier_2 j G.r) * j := by simp
      _ ≤ (G.r + 1) ^ n * n := Nat.mul_le_mul hK hj
      _ = n * (G.r + 1) ^ n := Nat.mul_comm _ _
  have hsum2 : ∑ β, ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ mvPIffEval) β
      = j + S₀ := by
    simp [Fintype.sum_sum_type, mvPIffEval, S₀]
  have hcard : Fintype.card {I : Finset (Fin G.r) // I ⊆ Finset.univ} ≤ L.N := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_finset, Fintype.card_fin]
    omega
  have hbig : ∀ I : Finset (Fin G.r), L.x ≤ smE L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have hI : (I.card : ℝ) ≤ G.r := by
      have := Finset.card_le_univ I
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h1 : G.ℓ * I.card ≤ H := le_trans (mul_le_mul_of_nonneg_left hI hValueNonneg_25) hMulBound_27
    have h2 : L.x * I.card ≤ L.U * L.x := by nlinarith
    unfold smE
    nlinarith
  have hvar := ((cardFinset_3 L hL _ _ _ _ _).2 mulLeAdd).2.2.2.2.1 vars w2A
    (fun I I' h => congrArg Subtype.val h)
    (fun β v => by
      unfold natDeg
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun I => Finset.subset_univ I) _ _
        fun _ => rfl)
    (fun I => hbig I.1) hcard (fun β => (Nat.sub_le _ _).trans hj)
    (by rw [hsum2]; nlinarith)

  let fl := G.flag j hj
  let sa8 : Matrix (Unit ⊕ CardCarrier_2 j G.r) (Unit ⊕ CardCarrier_2 j G.r) A.psIdl :=
    Matrix.fromBlocks 1 0 0 fl.g
  have hdetAux : sa8.det = fl.g.det := by
    simp [sa8, Matrix.det_fromBlocks_zero₂₁]
  have hdet0 : sa8.det ≠ 0 := by rw [hdetAux]; exact fl.unit.ne_zero
  have hJ0Aux : 0 ≤ L.J := by linarith
  have hDetEq_7 : logNorm sa8.det ≤ L.J := by
    rw [hdetAux]
    have hu : IsUnit (Algebra.norm ℤ fl.g.det) := fl.unit.map _
    have h1 : intHt (Algebra.norm ℤ fl.g.det) = 0 := by
      rcases Int.isUnit_iff.1 hu with h | h <;> simp [intHt, h]
    simp only [logNorm, h1, zero_div]
    exact hJ0Aux
  have hSubalgebraDistinct : ∀ β β', sa8 β β' ≠ 0 →
      ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ mvPIffEval) β ≤
        ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ mvPIffEval) β' := by
    rintro (⟨⟩ | I) (⟨⟩ | I') h
    · exact le_rfl
    · simp [sa8] at h
    · simp [sa8] at h
    · have := fl.adapted I I' (by simpa [sa8] using h)
      simp only [Function.comp, mvPIffEval, Sum.elim_inr]
      omega
  have hSubmodEq_9 := ((cardFinset_3 L hL _ _ _ _ _).2 hvar).2.2.1 sa8 (fun β => (Nat.sub_le _ _).trans hj)
    hdet0 hDetEq_7 hSubalgebraDistinct hbig (by rw [Fintype.card_finset, Fintype.card_fin]; omega)

  let W := sa8 * Matrix.of w2A
  let zzA : Finset (Fin G.r) → ℝ := smE L.J (G.ℓ + 4 * L.x)
  have hPolyGtMap : ∀ J, W (Sum.inl ()) J = phaseAux G.s ∅ J := by
    intro J
    simp [W, sa8, w2A, mvPIffEval, Matrix.mul_apply, Fintype.sum_sum_type]
  have hWl : ∀ v, natDeg W (Sum.inl ()) v = valueAux G.s v := by
    intro v
    simp only [natDeg, valueAux, hPolyGtMap]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hWr : ∀ I v, natDeg W (Sum.inr I) v = phaseAux_6 G.s fl.g I v := by
    intro I v
    simp only [natDeg, phaseAux_6, W, sa8, w2A, mvPIffEval, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Matrix.of_apply, Sum.elim_inr, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

  let M : ℕ := Finset.univ.sup fl.rank + 1
  have hM : ∀ I, fl.rank I < M := fun I =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fl.rank) (Finset.mem_univ I))
  let rk : Unit ⊕ CardCarrier_2 j G.r → ℕ := Sum.elim (fun _ => M) fl.rank
  let ord : (CardCarrier_2 j G.r → ℕ) → Unit ⊕ CardCarrier_2 j G.r → ℕ := fun o => Sum.elim (fun _ => j) o
  let E₀ : ℝ := ∑ I : CardCarrier_2 j G.r, ((j : ℝ) - I.1.card) * (fl.wt I - G.ℓ * I.1.card)
  let cardCarrier_3 : (CardCarrier_2 j G.r → ℕ) → ℝ :=
    fun o => j * L.J + E₀ + ∑ I, (o I : ℝ) * (L.J - fl.wt I)
  let c₁ : ℕ := (c₀ + 3) * (G.r + 1) ^ j - 3 + 1 + 1
  let padicAlgCl_3 : (CardCarrier_2 j G.r → ℕ) → ℕ := fun o => c₁ + 8 * (S₀ - ∑ I, o I)
  have hcard0 : ∀ I : CardCarrier_2 j G.r, (I.1.card : ℝ) ≤ G.r := by
    intro I
    have := Finset.card_le_univ I.1
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hPowEqBy_216 : 24 * ((n * (G.r + 1) ^ n : ℕ) : ℝ) ≤ L.U := by
    exact_mod_cast (by nlinarith : 24 * (n * (G.r + 1) ^ n) ≤ L.U)
  have hMulEqLeMulOfPosRight_2 : (n : ℝ) ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right _ (by omega)
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj
  have dist12 : |E₀| ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (2 * H) := by
    calc |E₀| ≤ ∑ I : CardCarrier_2 j G.r, |((j : ℝ) - I.1.card) * (fl.wt I - G.ℓ * I.1.card)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _I : CardCarrier_2 j G.r, (n : ℝ) * (2 * H) := by
          refine Finset.sum_le_sum fun I _ => ?_
          have hI : (I.1.card : ℝ) < j := by exact_mod_cast I.2.2
          have h1 : |(j : ℝ) - I.1.card| ≤ n := abs_le.2 ⟨by linarith, by linarith⟩
          have hw := abs_le.1 (fl.eNNRealLeMul I)
          have h3 : G.ℓ * I.1.card ≤ H := le_trans (mul_le_mul_of_nonneg_left (hcard0 I) hValueNonneg_25) hMulBound_27
          have h4 : 0 ≤ G.ℓ * I.1.card := mul_nonneg hValueNonneg_25 (Nat.cast_nonneg _)
          have h2 : |fl.wt I - G.ℓ * I.1.card| ≤ 2 * H := abs_le.2 ⟨by linarith, by linarith⟩
          rw [abs_mul]
          exact mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _)
      _ = (Fintype.card (CardCarrier_2 j G.r) : ℝ) * ((n : ℝ) * (2 * H)) := by simp
      _ ≤ ((G.r + 1) ^ n : ℕ) * ((n : ℝ) * (2 * H)) := by gcongr
      _ = ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (2 * H) := by push_cast; ring
  have hMulEqBy_51 : ∀ o : CardCarrier_2 j G.r → ℕ, ∑ I, o I ≤ S₀ → 4 * |cardCarrier_3 o| ≤ L.U * L.J := by
    intro o ho
    have hAevalGtElim : 0 ≤ ∑ I, (o I : ℝ) * (L.J - fl.wt I) := Finset.sum_nonneg fun I _ =>
      mul_nonneg (Nat.cast_nonneg _) (by linarith [(abs_le.1 (fl.eNNRealLeMul I)).2])
    have hQ1Aux : ∑ I, (o I : ℝ) * (L.J - fl.wt I) ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (L.J + H) := by
      calc ∑ I, (o I : ℝ) * (L.J - fl.wt I) ≤ ∑ I, (o I : ℝ) * (L.J + H) :=
            Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
              (by linarith [(abs_le.1 (fl.eNNRealLeMul I)).1]) (Nat.cast_nonneg _)
        _ = ((∑ I, o I : ℕ) : ℝ) * (L.J + H) := by push_cast; rw [Finset.sum_mul]
        _ ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (L.J + H) := by
            gcongr
            exact_mod_cast ho.trans hCard4
    have hE := abs_le.1 dist12
    have hJ1 : (j : ℝ) * L.J ≤ n * L.J := mul_le_mul_of_nonneg_right hjn hJ0Aux
    have hj0 : 0 ≤ (j : ℝ) * L.J := mul_nonneg (Nat.cast_nonneg _) hJ0Aux
    have hk : ((n * (G.r + 1) ^ n : ℕ) : ℝ) * H ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (L.J / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hk2Aux : (n : ℝ) * L.J ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J :=
      mul_le_mul_of_nonneg_right hMulEqLeMulOfPosRight_2 hJ0Aux
    have hk3 : 24 * ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J ≤ L.U * L.J :=
      mul_le_mul_of_nonneg_right hPowEqBy_216 hJ0Aux
    have hupAux : cardCarrier_3 o ≤ L.U * L.J / 4 := by simp only [cardCarrier_3]; linarith
    have hlo : -(L.U * L.J / 4) ≤ cardCarrier_3 o := by simp only [cardCarrier_3]; linarith
    have := abs_le.2 ⟨hlo, hupAux⟩
    linarith

  have hFieldEqPow : ∀ (a : ℕ) (o : CardCarrier_2 j G.r → ℕ), ∑ I, o I ≤ S₀ →
      ∑ β : {β // a ≤ rk β}, ord o β.1 ≤ j + S₀ := by
    intro a o ho
    refine (sumBound_71 (fun β => a ≤ rk β) (ord o)).trans ?_
    simp only [Fintype.sum_sum_type, ord, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton]
    omega
  have hq1Aux : (c₀ + 3) * (G.r + 1) ^ j ≤ 3 * ((c₀ + 1) * (G.r + 1) ^ n) := by nlinarith
  have hq2Aux : 3 ≤ (c₀ + 3) * (G.r + 1) ^ j := by
    have : 1 ≤ (G.r + 1) ^ j := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hq3 : n * (G.r + 1) ^ n ≤ n * ((c₀ + 1) * (G.r + 1) ^ n) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  have hq4 : (c₀ + 1) * (G.r + 1) ^ n ≤ n * ((c₀ + 1) * (G.r + 1) ^ n) :=
    Nat.le_mul_of_pos_left _ hn
  have hAddEqBy_85 : c₁ + 8 * S₀ + 10 ≤ L.U := by
    have h2 : 1 ≤ (c₀ + 1) * (G.r + 1) ^ n := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h5 : 100 * (n * (n * ((c₀ + 1) * (G.r + 1) ^ n))) ≤ L.U := by
      refine le_trans (le_of_eq ?_) hcnt; ring
    have h6Aux : n * ((c₀ + 1) * (G.r + 1) ^ n) ≤ n * (n * ((c₀ + 1) * (G.r + 1) ^ n)) :=
      Nat.le_mul_of_pos_left _ hn
    simp only [c₁]
    omega
  have hAddLeFoldl : ∀ (a : ℕ) (o : CardCarrier_2 j G.r → ℕ), (∀ I, o I ≤ j) → ∑ I, o I ≤ S₀ →
      L.ParTest zzA (fun β : {β // a ≤ rk β} => ord o β.1) (cardCarrier_3 o) (padicAlgCl_3 o) := by
    intro a o hle ho
    refine ⟨?_, hbig, ?_, ?_, hMulEqBy_51 o ho, ?_⟩
    · rw [Fintype.card_finset, Fintype.card_fin]; omega
    · rintro ⟨⟨⟩ | I, _⟩
      · exact hj
      · exact (hle I).trans hj
    · have := hFieldEqPow a o ho
      nlinarith
    · have : padicAlgCl_3 o ≤ c₁ + 8 * S₀ := by simp only [padicAlgCl_3]; omega
      omega

  have hstepA : ∀ (a : ℕ) (I : CardCarrier_2 j G.r) (o : CardCarrier_2 j G.r → ℕ), fl.rank I = a → o I ≠ 0 →
      (∀ I', fl.rank I' < a → o I' = 0) → (∀ I', o I' ≤ j) → ∑ I', o I' ≤ S₀ →
      L.CosDist zzA (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord o β.1) (cardCarrier_3 o) (padicAlgCl_3 o) →
      L.CosDist zzA (fun β : {β // a ≤ rk β} => W β.1)
        (fun β => ord (Function.update o I (o I - 1)) β.1)
        (cardCarrier_3 (Function.update o I (o I - 1))) (padicAlgCl_3 (Function.update o I (o I - 1))) := by
    intro a I o hIntegrableGt hI0 hlowAux hle hsum hS
    let α : {β // a ≤ rk β} := ⟨Sum.inr I, show a ≤ fl.rank I by omega⟩
    have hw := abs_le.1 (fl.eNNRealLeMul I)
    have hHahnSeriesEq : (L.U : ℝ) ^ 15 * L.x ≤ L.J - fl.wt I - (4 * G.r + 6) * L.x := by linarith
    have hAddEqMulNonneg_2 : 0 ≤ (4 * (G.r : ℝ) + 6) * L.x := by positivity
    have hOneEq_12 : L.J - fl.wt I - (4 * G.r + 6) * L.x ≤ 2 * L.J := by linarith
    have hlh : varLocalHeight (fl.step I) ≤ L.J := by
      have h1 : varLocalHeight (fl.step I) ≤ H := by
        unfold modularCard.varLocalHeight
        rw [Real.log_le_iff_le_exp (by positivity)]
        exact max_le (Real.one_le_exp hH0) (fl.finsuppDistinct I).2
      linarith
    have dirAux_11 : ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp (L.J - fl.wt I - (4 * G.r + 6) * L.x) →
        ∃ F : Finset (Fin G.r) → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (zzA l)) ∧
          ∀ β : {β // a ≤ rk β}, natDeg (fun β : {β // a ≤ rk β} => W β.1) β F =
            if α = β then N * fl.step I else 0 := by
      intro N hN
      obtain ⟨c, hvalAux, hform, hAddBd17, hHformShift⟩ := fl.shift I N
      refine ⟨c, fun l => ?_, fun β => ?_⟩
      · have hB : |(N : ℝ)| * Real.exp (fl.wt I) + Real.exp H ≤
            Real.exp (L.J - (4 * G.r + 5) * L.x) := by
          have h1 : |(N : ℝ)| * Real.exp (fl.wt I) ≤ Real.exp (L.J - (4 * G.r + 6) * L.x) := by
            calc |(N : ℝ)| * Real.exp (fl.wt I)
                ≤ Real.exp (L.J - fl.wt I - (4 * G.r + 6) * L.x) * Real.exp (fl.wt I) := by
                  gcongr
              _ = Real.exp (L.J - (4 * G.r + 6) * L.x) := by rw [← Real.exp_add]; ring_nf
          have h2 : Real.exp H ≤ Real.exp (L.J - (4 * G.r + 6) * L.x) :=
            Real.exp_le_exp.2 (by linarith)
          have h3 : (2 : ℝ) ≤ Real.exp L.x := by linarith [Real.add_one_le_exp L.x]
          calc |(N : ℝ)| * Real.exp (fl.wt I) + Real.exp H
              ≤ 2 * Real.exp (L.J - (4 * G.r + 6) * L.x) := by linarith
            _ ≤ Real.exp L.x * Real.exp (L.J - (4 * G.r + 6) * L.x) := by gcongr
            _ = Real.exp (L.J - (4 * G.r + 5) * L.x) := by rw [← Real.exp_add]; ring_nf
        have hl : (l.card : ℝ) ≤ G.r := by
          have := Finset.card_le_univ l
          rw [Fintype.card_fin] at this
          exact_mod_cast this
        have hLogLeLx : L.x * l.card ≤ L.x * G.r := mul_le_mul_of_nonneg_left hl hx0
        calc |(c l : ℝ)| * Real.exp (5 * L.x)
            = |(c l : ℝ)| * Real.exp (G.ℓ * l.card) * Real.exp (5 * L.x - G.ℓ * l.card) := by
              rw [mul_assoc, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp (L.J - (4 * G.r + 5) * L.x) * Real.exp (5 * L.x - G.ℓ * l.card) := by
              gcongr
              exact (hHformShift l).trans hB
          _ = Real.exp (L.J - (4 * G.r + 5) * L.x + (5 * L.x - G.ℓ * l.card)) :=
              (Real.exp_add _ _).symm
          _ ≤ Real.exp (zzA l) := by
              refine Real.exp_le_exp.2 ?_
              simp only [zzA, smE]
              nlinarith
      · rcases β with ⟨⟨⟩ | I', hβ⟩
        · have hNeA : α ≠ ⟨Sum.inl (), hβ⟩ := fun h => by
            have := congrArg Subtype.val h
            simp [α] at this
          simp only [hNeA, ↓reduceIte]
          change natDeg W (Sum.inl ()) c = 0
          rw [hWl, hvalAux]
        · change natDeg W (Sum.inr I') c = _
          rw [hWr]
          by_cases hIooEq : I' = I
          · subst hIooEq
            simp [α, hform]
          · have hNeA : α ≠ ⟨Sum.inr I', hβ⟩ := fun h => by
              have := congrArg Subtype.val h
              simp only [α, Sum.inr.injEq] at this
              exact hIooEq this.symm
            simp only [hNeA, ↓reduceIte]
            refine hAddBd17 I' (lt_of_le_of_ne ?_ fun h => hIooEq (fl.rank_inj h).symm)
            have : a ≤ fl.rank I' := hβ
            omega
    have hBaseEq_5 := cardFinset_2 L hL hF.base.1 zzA (fun β : {β // a ≤ rk β} => W β.1)
      (fun β => ord o β.1) α (fl.step I) (L.J - fl.wt I - (4 * G.r + 6) * L.x) (cardCarrier_3 o) (padicAlgCl_3 o)
      (hAddLeFoldl a o hle hsum) (by rw [Fintype.card_finset, Fintype.card_fin]; omega)
      (by have := hFieldEqPow a o hsum; nlinarith) hI0 (fl.finsuppDistinct I).1 hlh hHahnSeriesEq hOneEq_12 dirAux_11 hS
    have hsh := ((cardFinset_3 L hL _ _ _ _ _).2 hBaseEq_5).2.1
    have hordAux : Function.update (fun β : {β // a ≤ rk β} => ord o β.1) α
        ((fun β : {β // a ≤ rk β} => ord o β.1) α - 1) =
        fun β => ord (Function.update o I (o I - 1)) β.1 := by
      funext ⟨β, hβ⟩
      rcases β with ⟨⟩ | I'
      · have hNeA : (⟨Sum.inl (), hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
          have := congrArg Subtype.val h
          simp [α] at this
        rw [Function.update_of_ne hNeA]
        rfl
      · by_cases hIooEq : I' = I
        · subst hIooEq
          simp [α, ord]
        · have hNeA : (⟨Sum.inr I', hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
            have := congrArg Subtype.val h
            simp only [α, Sum.inr.injEq] at this
            exact hIooEq this
          rw [Function.update_of_ne hNeA]
          simp [ord, Function.update_of_ne hIooEq]
    rw [hordAux] at hsh
    have hs1 := updateEqSum_2 o I (o I - 1) (fun k _ => k)
    have hs2Aux := updateEqSum_2 o I (o I - 1) (fun k I' => (k : ℝ) * (L.J - fl.wt I'))
    have hcast : ((o I - 1 : ℕ) : ℝ) = (o I : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast] at hs2Aux
    refine ((cardFinset_3 L hL _ _ _ _ _).2 hsh).1 _ _ ?_ ?_
    · simp only [cardCarrier_3]
      linarith
    · simp only [padicAlgCl_3]
      omega
  let Inv : ℕ → (CardCarrier_2 j G.r → ℕ) → Prop := fun a o =>
    (∀ I', fl.rank I' < a → o I' = 0) ∧ (∀ I', o I' ≤ j) ∧ ∑ I', o I' ≤ S₀ ∧
      L.CosDist zzA (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord o β.1) (cardCarrier_3 o) (padicAlgCl_3 o)
  have hCutRank : ∀ a I o, fl.rank I = a → o I ≠ 0 → Inv a o →
      Inv a (Function.update o I (o I - 1)) := by
    rintro a I o hIntegrableGt hI0 ⟨hlowAux, hle, hsum, hS⟩
    refine ⟨fun I' hI' => ?_, fun I' => ?_, ?_, hstepA a I o hIntegrableGt hI0 hlowAux hle hsum hS⟩
    · by_cases h : I' = I
      · subst h
        omega
      · rw [Function.update_of_ne h]
        exact hlowAux I' hI'
    · by_cases h : I' = I
      · subst h
        rw [Function.update_self]
        exact (Nat.sub_le _ _).trans (hle _)
      · rw [Function.update_of_ne h]
        exact hle I'
    · have := updateEqSum_2 o I (o I - 1) (fun k _ => k)
      omega
  have hiterImpl : ∀ a I (k : ℕ) o, fl.rank I = a → o I = k → Inv a o →
      Inv a (Function.update o I 0) := by
    intro a I k
    induction k with
    | zero =>
      intro o _ hk h
      rwa [Function.update_eq_self_iff.2 hk.symm]
    | succ k ih =>
      intro o hIntegrableGt hk h
      have h1 := hCutRank a I o hIntegrableGt (by omega) h
      have h2 := ih _ hIntegrableGt (by simp [hk]) h1
      rwa [Function.update_idem] at h2

  let cardAux_144 : CardCarrier_2 j G.r → ℕ := fun I => j - I.1.card
  have hD0 : ∑ x : {I : Finset (Fin G.r) // I ⊆ Finset.univ},
      ((j - x.1.card : ℕ) : ℝ) * smE L.J (G.ℓ + 4 * L.x) x.1 ≤ cardCarrier_3 cardAux_144 := by
    rw [← Fintype.sum_of_injective mvPIffEval hrows
      (fun β => ((j - (mvPIffEval β).1.card : ℕ) : ℝ) * smE L.J (G.ℓ + 4 * L.x) (mvPIffEval β).1) _
      (fun x hx => by simp [hzeroA x hx]) (fun _ => rfl)]
    have hinl : ∑ u : Unit, ((j - (mvPIffEval (Sum.inl u)).1.card : ℕ) : ℝ) *
        smE L.J (G.ℓ + 4 * L.x) (mvPIffEval (Sum.inl u)).1 = j * L.J := by
      simp [mvPIffEval, smE]
    rw [Fintype.sum_sum_type, hinl]
    simp only [cardCarrier_3, E₀, cardAux_144]
    rw [add_assoc, ← Finset.sum_add_distrib]
    refine add_le_add le_rfl (Finset.sum_le_sum fun I _ => ?_)
    have hI : I.1.card ≤ j := I.2.2.le
    have hI' : (I.1.card : ℝ) ≤ j := by exact_mod_cast hI
    have h0 : 0 ≤ ((j : ℝ) - I.1.card) * (L.x * I.1.card) :=
      mul_nonneg (by linarith) (mul_nonneg hx0 (Nat.cast_nonneg _))
    simp only [mvPIffEval, Sum.elim_inr, smE]
    rw [Nat.cast_sub hI]
    nlinarith
  have init : Inv 0 cardAux_144 := by
    refine ⟨fun I h => absurd h (Nat.not_lt_zero _), fun I => Nat.sub_le _ _, le_rfl, ?_⟩
    have h0 := ((cardFinset_3 L hL _ _ _ _ _).2 hSubmodEq_9).2.2.2.1 (Subtype.val : {β // 0 ≤ rk β} → _)
      Subtype.val_injective (fun β hβ => absurd ⟨⟨β, Nat.zero_le _⟩, rfl⟩ hβ)
    have hordAux : ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ mvPIffEval) ∘
        (Subtype.val : {β // 0 ≤ rk β} → _) = fun β => ord cardAux_144 β.1 := by
      funext ⟨β, _⟩
      rcases β with ⟨⟩ | I <;> simp [mvPIffEval, ord, cardAux_144]
    rw [hordAux] at h0
    refine ((cardFinset_3 L hL _ _ _ _ _).2 h0).1 _ _ hD0 ?_
    change _ ≤ c₁ + 8 * (S₀ - S₀)
    rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  have hout : ∀ a, a ≤ M → ∃ o, Inv a o := by
    intro a
    induction a with
    | zero => exact fun _ => ⟨cardAux_144, init⟩
    | succ a ih =>
      intro ha
      obtain ⟨o, ho⟩ := ih (by omega)
      obtain ⟨o', ho', hzero'⟩ : ∃ o', Inv a o' ∧ ∀ I, fl.rank I = a → o' I = 0 := by
        by_cases hex : ∃ I, fl.rank I = a
        · obtain ⟨I, hI⟩ := hex
          refine ⟨_, hiterImpl a I _ o hI rfl ho, fun I' hI' => ?_⟩
          have : I' = I := fl.rank_inj (hI'.trans hI.symm)
          subst this
          simp
        · exact ⟨o, ho, fun I hI => absurd ⟨I, hI⟩ hex⟩
      obtain ⟨hlowAux, hle, hsum, hS⟩ := ho'
      refine ⟨o', fun I hI => ?_, hle, hsum, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hI with h | h
        · exact hlowAux I h
        · exact hzero' I h
      · let f : {β // a + 1 ≤ rk β} → {β // a ≤ rk β} := fun β => ⟨β.1, by have := β.2; omega⟩
        have hf : Function.Injective f := fun β β' h => Subtype.ext (congrArg Subtype.val h :)
        refine ((cardFinset_3 L hL _ _ _ _ _).2 hS).2.2.2.1 f hf ?_
        rintro ⟨⟨⟩ | I, hβ⟩ hn
        · exact absurd ⟨⟨Sum.inl (), show a + 1 ≤ M by omega⟩, rfl⟩ hn
        · by_cases h : a + 1 ≤ fl.rank I
          · exact absurd ⟨⟨Sum.inr I, h⟩, rfl⟩ hn
          · have : a ≤ fl.rank I := hβ
            exact hzero' I (by omega)
  obtain ⟨o, hlowAux, hle, hsum, hS⟩ := hout M le_rfl
  have hONonneg_2 : ∀ I, o I = 0 := fun I => hlowAux I (hM I)
  let f : Unit → {β // M ≤ rk β} := fun _ => ⟨Sum.inl (), le_rfl⟩
  have hfin := ((cardFinset_3 L hL _ _ _ _ _).2 hS).2.2.2.1 f (fun _ _ _ => rfl) (by
    rintro ⟨⟨⟩ | I, hβ⟩ hn
    · exact absurd ⟨(), rfl⟩ hn
    · exact hONonneg_2 I)
  have hPhaseEq_2 : (fun β : {β // M ≤ rk β} => W β.1) ∘ f = fun _ : Unit => phaseAux G.s ∅ := by
    funext _ J
    exact hPolyGtMap J
  rw [hPhaseEq_2] at hfin
  refine ((cardFinset_3 L hL _ _ _ _ _).2 hfin).1 _ _ ?_ ?_
  · simp only [cardCarrier_3, hONonneg_2, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    linarith [fl.total]
  · have h1 : padicAlgCl_3 o ≤ c₁ + 8 * S₀ := by simp only [padicAlgCl_3]; omega
    have h2 : 12 * n * (c₀ + 1) * (G.r +     1) ^ n = 12 * (n * ((c₀ + 1) * (G.r + 1) ^ n)) := by
      ring
    simp only [c₁] at h1
    omega

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M36571 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA

namespace DepPrimesCond_3

theorem powBoundAux_442 {Q : ℝ} {j : ℕ} (hQ : 0 ≤ Q) (h : Q ^ 42 ≤ 2 ^ j) :
    Q ^ 21 ≤ √2 ^ j := by
  have e : (√2 ^ j) ^ 2 = 2 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h' : (Q ^ 21) ^ 2 ≤ (√2 ^ j) ^ 2 := by
    rw [e, ← pow_mul]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h'

end DepPrimesCond_3

open DepPrimesCond_3 in
set_option maxRecDepth 4096 in
/-- 清除分母后证明条件 DepCondCond_4。 -/
theorem depUnfold : DepCondCond_4 := by
  intro finishAux_2 finishAux_7 arithmeticCond liouvilleAux_15 liouvilleAux_11 liouvilleAux_16 A n ι _ _ K dep τ
    hN hS R q m hG
  unfold LamMatrixCond_2
  intro y e separableAux_20 he mainAux_3
  have hML : LowMidMonoBotData K := arithmeticCond K hN
  obtain ⟨psumAux, -, -⟩ := liouvilleAux_15 K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := psumAux
  have withTopAux_4 : K.S.SmBd2 R.I (g • y) (2 * (radius y.negShift + e)) e ((K.Q : ℝ) ^ 10 * K.μ + 1) :=
    (finishAux_2 K.S R.F).sym R.I g y e (10 * K.π) _ 1 mainAux_3
      (liouvilleAux_11 K dep τ hN hS R q m g hoff)
  obtain ⟨hd1Aux, hd2Impl, hD3EqAdd⟩ := hN.depth
  have hFinrankEqFinrankPos : (K.Q : ℝ) ^ 42 ≤ 2 ^ K.j₀ := by exact_mod_cast hd1Aux
  have hAevalNeRightNeZeroOfMul : (2 : ℝ) ^ K.j₀ ≤ 2 * (K.Q : ℝ) ^ 42 := by exact_mod_cast hd2Impl
  have hNormEqMulLeMulOfNonnegRight : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hD3EqAdd
  have hs : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := powBoundAux_442 hN.starPos.le hFinrankEqFinrankPos
  have hs0 : 0 < √2 ^ K.j₀ := (hN.powBd2 21).trans_le hs
  have hZAux := hML.mv g y separableAux_20.1
  have hMain_2 : K.SubmodSubmodCondCond (g • y) := hZAux.2.2.2.2 separableAux_20
  have hY : 0 ≤ radius y.negShift := valNN _
  have hδ : 0 ≤ 2 * (radius y.negShift + e) := by positivity
  have isLtAux_6 : 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.S.ratFuncSubmodule := by
    have h2 : 2 * K.Q ^ 42 ≤ K.Q ^ 43 :=
      calc 2 * K.Q ^ 42 ≤ K.Q * K.Q ^ 42 := Nat.mul_le_mul_right _ (by have := hN.hLe_4; omega)
        _ = K.Q ^ 43 := by ring
    calc 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 43 * (K.Q ^ 10 * K.ρ) :=
          Nat.mul_le_mul_right _ (hd2Impl.trans h2)
      _ = K.Q ^ 53 * K.ρ := by ring
      _ ≤ K.Q ^ 200 * K.ρ :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hN.hLe_4; omega) (by norm_num))
      _ ≤ K.S.ratFuncSubmodule := hN.low.1
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.matrixZModEqPow
  have hX : K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left hN.valuePos_12.le (one_le_mul_of_one_le_of_one_le (hN.oneLeLam 10) hρ)
  have hmgAux : K.S.lamBinEnt ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    ((hN.lamBinEnt.trans (div_le_self hN.valuePos_3.le (hN.oneLeLam 60))).trans hN.low.2.2.1).trans hX
  have hLeTransEq_16 : 0 ≤ K.S.lamBinEnt := by
    have := K.S.bGt.nonneg
    unfold SubRead.lamBinEnt
    positivity
  have hMaxBound_2 : (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.lamBinEnt) ≤ K.S.TrdegOverCondition := by
    have hClBallMem : 0 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := hN.valuePos_12.le.trans hX
    have h4 : 4 * (K.Q : ℝ) ^ 42 ≤ (K.Q : ℝ) ^ 190 :=
      le_trans (by linarith [hN.powBd2 42]) (hN.powLeF (i := 42) (j := 190) (by norm_num))
    calc (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.lamBinEnt)
        ≤ (2 * (K.Q : ℝ) ^ 42) * (2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀)) :=
          mul_le_mul hAevalNeRightNeZeroOfMul (by linarith) (by linarith) (by positivity)
      _ = (4 * (K.Q : ℝ) ^ 42) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 190 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := mul_le_mul_of_nonneg_right h4 hClBallMem
      _ = (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.TrdegOverCondition := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + ((K.j₀ : ℝ) + 1) * K.S.lamBinEntropy_2 < K.S.card := by
    apply hN.xLtCard
    have e1 : (K.Q : ℝ) ^ 10 + 1 + ((K.Q : ℝ) ^ 2 + 1) ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.powLeF (i := 2) (j := 10) (by norm_num)
      have a2 := hN.powLeF (i := 10) (j := 60) (by norm_num)
      have a3 := hN.oneLeLam 2
      linarith
    have e2 : ((K.j₀ : ℝ) + 1) * K.S.lamBinEntropy_2 ≤ ((K.Q : ℝ) ^ 2 + 1) * K.μ :=
      mul_le_mul (by linarith) hN.leMulOfOneLeLeftMulLeMulOfNonnegLe hN.lamBinEntropy_2.1 (by positivity)
    have e3A := mul_le_mul_of_nonneg_right e1 hN.valueNonneg_10
    linarith [hN.oneBound_22]
  have ha0 : 0 ≤ K.erA 11 * K.J := mul_nonneg (hN.valPos4 11).le hN.valuePos_3.le
  have ha1Aux : 0 ≤ (K.Q : ℝ) ^ 10 * K.lam * K.J :=
    mul_nonneg (mul_nonneg (hN.powBd2 10).le hN.lamStrictBd.le) hN.valuePos_3.le
  have ha' : 0 ≤ K.erA 60 * K.J := mul_nonneg (hN.valPos4 60).le hN.valuePos_3.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.valuePos_3.le (hN.powBd2 60).le
  have main := finishAux_7 K.S R.I _ _ _ _ _ _ (liouvilleAux_16 K dep τ hN hS R q m hG) ha0 ha1Aux ha' hμ
    K.j₀ (g • y) (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) (2 * (radius y.negShift + e)) e _
    hMain_2 isLtAux_6 hMaxBound_2 withTopAux_4 hδ he hcard
  simp only [hZAux.2.1] at main
  have hvol : (A.natNeEval2 q).intE (R.mvPEqEval q m) = 0 :=
    ((A.natNeEval2 q).intgIdL ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have hIntegralEqEq_2 : (A.natNeEval2 q).intE (g • R.mvPEqEval q m) = 0 := (A.intE3 q g _).1.trans hvol
  have cofNorm : A.logAux_2 q (g • R.mvPEqEval q m) (g • y) = A.logAux_2 q (R.mvPEqEval q m) y :=
    (K.S.bGt.twist.inv q g (R.mvPEqEval q m)).2 y separableAux_20.1
  have hT2Impl := (K.S.bGt.twist.evalBd q (g • R.mvPEqEval q m) (R.mvPEqEval q m) hIntegralEqEq_2 hvol).2.1 (g • y)
  rw [hZAux.2.1, cofNorm] at hT2Impl
  have diffExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hLogLeL : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.logDetEqMax.1])
  have hLe : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.erA 11 * K.J := by
    have h1 := RealDep.LamLowDepData.mulEqAdd_2 (K := K) 0
    have h2 := hN.powEq_4 (a := 2) (i := 11) (j := 13) rfl
    rw [RealDep.LamLowDepData.lamEq_3] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.erA 13) * K.J := by rw [h1]; ring
      _ = 2 * K.erA 11 * K.J := by rw [h2]
  have homMove : Real.log (q : ℕ) * (radius y.negShift * dist (g • R.mvPEqEval q m) (R.mvPEqEval q m)) ≤
      2 * K.erA 11 * K.J * radius y.negShift :=
    calc Real.log (q : ℕ) * (radius y.negShift * dist (g • R.mvPEqEval q m) (R.mvPEqEval q m))
        ≤ Real.log (q : ℕ) * (radius y.negShift * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) diffExp
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * radius y.negShift := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * radius y.negShift :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLogLeL
            (mul_nonneg (by positivity) hN.lamStrictBd.le)) hY
      _ = 2 * K.erA 11 * K.J * radius y.negShift := by rw [hLe]
  have s1 : -A.logAux_2 q (R.mvPEqEval q m) y ≤
      -A.logAux_2 q (R.mvPEqEval q m) (g • y) + 2 * K.erA 11 * K.J * radius y.negShift := by
    have := (abs_le.1 hT2Impl).1
    linarith
  set P := (K.Q : ℝ) ^ 10 * K.lam * K.J with hP
  set s := √2 ^ K.j₀ with hs_defImpl
  have hJY : 0 ≤ K.J * radius y.negShift := mul_nonneg hN.valuePos_3.le hY
  have c0 : P / s ≤ K.erA 11 * K.J :=
    calc P / s ≤ P / (K.Q : ℝ) ^ 21 := div_le_div_of_nonneg_left ha1Aux (hN.powBd2 21) hs
      _ = K.erA 11 * K.J := by
          rw [hP, RealDep.LamLowDepData.lamEq_4]
          field_simp
  have c1 : (K.j₀ : ℝ) * (K.erA 60 * K.J) * radius y.negShift ≤ K.erA 11 * K.J * radius y.negShift := by
    have g1 : (K.j₀ : ℝ) * K.erA 60 ≤ K.erA 11 :=
      calc (K.j₀ : ℝ) * K.erA 60 ≤ (K.Q : ℝ) ^ 2 * K.erA 60 :=
            mul_le_mul_of_nonneg_right hNormEqMulLeMulOfNonnegRight (hN.valPos4 60).le
        _ = K.erA 58 := hN.powEq_4 rfl
        _ ≤ K.erA 11 := hN.powLeLeOneInvPosLe (by norm_num)
    calc (K.j₀ : ℝ) * (K.erA 60 * K.J) * radius y.negShift = ((K.j₀ : ℝ) * K.erA 60) * (K.J * radius y.negShift) := by
          ring
      _ ≤ K.erA 11 * (K.J * radius y.negShift) := mul_le_mul_of_nonneg_right g1 hJY
      _ = K.erA 11 * K.J * radius y.negShift := by ring
  have c2 : P * (2 * (2 * (radius y.negShift + e)) / s + 2 * (e + K.S.algIndepEqZero)) =
      4 * (P / s) * radius y.negShift + (4 * (P / s) + 2 * P) * e + 2 * (P * K.S.algIndepEqZero) := by ring
  have c3A : 4 * (P / s) * radius y.negShift ≤ 4 * (K.erA 11 * K.J) * radius y.negShift :=
    mul_le_mul_of_nonneg_right (by linarith) hY
  have hMulEqBy_57 : K.erA 11 * K.J ≤ P := by
    rw [hP, RealDep.LamLowDepData.lamEq_4, div_mul_eq_mul_div]
    exact (div_le_self (mul_nonneg hN.lamStrictBd.le hN.valuePos_3.le) (hN.oneLeLam 11)).trans
      (by nlinarith [hN.oneLeLam 10, mul_pos hN.lamStrictBd hN.valuePos_3])
  have ofNatH : (4 * (P / s) + 2 * P) * e ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J * e := by
    apply mul_le_mul_of_nonneg_right _ he
    have b1A := hN.powLeF (i := 10) (j := 11) (by norm_num)
    have b2A : 100 * P ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J := by
      rw [hP]
      have := mul_le_mul_of_nonneg_right b1A (mul_nonneg hN.lamStrictBd.le hN.valuePos_3.le)
      linarith
    linarith
  have ofNat2 : P * K.S.algIndepEqZero ≤ K.erA 50 * K.J :=
    calc P * K.S.algIndepEqZero ≤ P * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hN.tr.1 ha1Aux
      _ = K.erA 50 * K.J := by
          rw [hP, RealDep.LamLowDepData.lamEq_4]
          field_simp
  have dvdRflAlg : 8 * (K.erA 11 * K.J) * radius y.negShift ≤ K.erA 10 * K.J * radius y.negShift := by
    apply mul_le_mul_of_nonneg_right _ hY
    have := mul_le_mul_of_nonneg_right (hN.mulBoundAux_6 (i := 10) (j := 11) (by norm_num)) hN.valuePos_3.le
    linarith [ha0]
  have dvdRflMk : 2 * (K.erA 50 * K.J) + K.J / (K.Q : ℝ) ^ 60 ≤ K.erA 40 * K.J := by
    have f1 : K.J / (K.Q : ℝ) ^ 60 ≤ K.erA 60 * K.J := by
      rw [RealDep.LamLowDepData.lamEq_4, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN.valuePos_3.le hN.lamBound_3)
        (hN.powBd2 60).le
    have f2 : K.erA 50 * K.J ≤ K.erA 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.powLeLeOneInvPosLe (by norm_num)) hN.valuePos_3.le
    have f3A : K.erA 60 * K.J ≤ K.erA 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.powLeLeOneInvPosLe (by norm_num)) hN.valuePos_3.le
    have f4 : 100 * (K.erA 41 * K.J) ≤ K.erA 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.mulBoundAux_6 (by norm_num)) hN.valuePos_3.le
    have f5 : 0 ≤ K.erA 41 * K.J := mul_nonneg (hN.valPos4 41).le hN.valuePos_3.le
    linarith
  rw [c2] at main
  linarith [main, s1, c1, c3A, ofNatH, ofNat2, dvdRflAlg, dvdRflMk]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes)
open Arithmetic.G (InrD mat2)

section
variable {A : SmMask} {n : ℕ} {K : RealDep A n}

set_option maxRecDepth 4096 in
/-- 以 N * ((K.erA 9 - 2 * K.erA 10) * K.lam * K.J) 为上界。 -/
private theorem addLeLam (h : K.LamLowDepData) {ℓ N X₀ dstAux : ℝ} (hN : 1 ≤ N) (hℓ : 0 ≤ ℓ)
    (hLe_97 : ℓ ≤ K.L) (hValEq_3 : 0 ≤ X₀) (hMulBound_39 : K.L * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2)
    (hValueNonneg_97 : 0 ≤ dstAux) (hLamBound_9 : dstAux ≤ N * (K.Q * K.lam)) :
    ℓ * (N * K.erA 50 * X₀ + K.erA 60 * (dstAux + 2 * (N * K.erA 50)) + 1) ≤
      N * ((K.erA 9 - 2 * K.erA 10) * K.lam * K.J) := by
  have hJA := h.valuePos_3
  have hlam := h.lamStrictBd
  have hQ := h.starPos
  have hL := h.valuePos_8
  have inlInr : 0 ≤ N := zero_le_one.trans hN
  have hP : 0 ≤ N * (K.lam * K.J) := mul_nonneg inlInr (mul_nonneg hlam.le hJA.le)
  have hPowEqPowEq_2 : (K.Q : ℝ) ^ 8 * K.erA 50 = K.erA 42 :=
    h.powEq_4 (a := 8) (i := 42) (j := 50) (by norm_num)
  have hPowEqPowEq : (K.Q : ℝ) ^ 31 * K.erA 73 = K.erA 42 :=
    h.powEq_4 (a := 31) (i := 42) (j := 73) (by norm_num)
  have eL : K.L * K.erA 60 = K.erA 73 * K.J := RealDep.LamLowDepData.mulEqAdd_2 60
  have b₁ : ℓ * (N * K.erA 50 * X₀) ≤ K.erA 42 * (N * (K.lam * K.J)) / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 :=
      (mul_le_mul_of_nonneg_right hLe_97 hValEq_3).trans hMulBound_39
    calc ℓ * (N * K.erA 50 * X₀) = (N * K.erA 50) * (ℓ * X₀) := by ring
      _ ≤ (N * K.erA 50) * ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg inlInr (h.valPos4 50).le)
      _ = K.erA 42 * (N * (K.lam * K.J)) / 2 := by rw [← hPowEqPowEq_2]; ring
  have b₂ : ℓ * (K.erA 60 * (dstAux + 2 * (N * K.erA 50))) ≤ K.erA 42 * (N * (K.lam * K.J)) := by
    have hLamEqZeroLe : K.erA 50 ≤ K.lam := (h.powLeLeOneInvPosLe (Nat.zero_le 50)).trans_eq RealDep.LamLowDepData.lamEq_3
    have hinAux : dstAux + 2 * (N * K.erA 50) ≤ N * (K.Q * K.lam) + 2 * (N * K.lam) := by
      have := mul_le_mul_of_nonneg_left hLamEqZeroLe inlInr
      linarith
    have hQ2Aux : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have h1 := h.powLeF (i := 1) (j := 31) (by norm_num)
      rw [pow_one] at h1
      linarith [h.leTransOnePosLe_2]
    have relIndexAux_2 := (h.valPos4 60).le
    have hLamEq_6 := (h.valPos4 73).le
    calc ℓ * (K.erA 60 * (dstAux + 2 * (N * K.erA 50)))
        ≤ K.L * (K.erA 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) :=
          mul_le_mul hLe_97 (mul_le_mul_of_nonneg_left hinAux relIndexAux_2)
            (mul_nonneg relIndexAux_2 (add_nonneg hValueNonneg_97
              (mul_nonneg zero_le_two (mul_nonneg inlInr (h.valPos4 50).le)))) hL.le
      _ = (K.erA 73 * ((K.Q : ℝ) + 2)) * (N * (K.lam * K.J)) := by
          rw [show K.L * (K.erA 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) =
            (K.L * K.erA 60) * ((K.Q : ℝ) + 2) * (N * K.lam) by ring, eL]; ring
      _ ≤ (K.erA 73 * (K.Q : ℝ) ^ 31) * (N * (K.lam * K.J)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ2Aux hLamEq_6) hP
      _ = K.erA 42 * (N * (K.lam * K.J)) := by rw [← hPowEqPowEq]; ring
  have b₃ : ℓ ≤ K.erA 42 * (N * (K.lam * K.J)) := by
    have fieldRangeAux_3 : K.L ≤ K.J := div_le_self hJA.le (h.oneLeLam 13)
    have h1 : 1 ≤ K.erA 42 * N * K.lam :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.oneBound_7 (by norm_num)) hN) h.lamBound_3
    calc ℓ ≤ K.J := hLe_97.trans fieldRangeAux_3
      _ ≤ (K.erA 42 * N * K.lam) * K.J := le_mul_of_one_le_left hJA.le h1
      _ = K.erA 42 * (N * (K.lam * K.J)) := by ring
  have hm : 2 * K.erA 10 + 3 * K.erA 42 ≤ K.erA 9 := by
    have c₁ := h.mulBoundAux_6 (i := 9) (j := 10) (by norm_num)
    have c₂ := h.mulBoundAux_6 (i := 41) (j := 42) (by norm_num)
    have c₃ := h.powLeLeOneInvPosLe (i := 9) (j := 41) (by norm_num)
    linarith [h.valPos4 9, h.valPos4 10, h.valPos4 42]
  have hMStrictBound_2 := mul_le_mul_of_nonneg_right hm hP
  have hLamEqMulNonneg : 0 ≤ K.erA 42 * (N * (K.lam * K.J)) := mul_nonneg (h.valPos4 42).le hP
  have hsplit : ℓ * (N * K.erA 50 * X₀ + K.erA 60 * (dstAux + 2 * (N * K.erA 50)) + 1) =
      ℓ * (N * K.erA 50 * X₀) + ℓ * (K.erA 60 * (dstAux + 2 * (N * K.erA 50))) + ℓ := by ring
  have hgoal : N * ((K.erA 9 - 2 * K.erA 10) * K.lam * K.J) =
      K.erA 9 * (N * (K.lam * K.J)) - 2 * (K.erA 10 * (N * (K.lam * K.J))) := by ring
  have hResEq_2 : 2 * (K.erA 10 * (N * (K.lam * K.J))) + 3 * (K.erA 42 * (N * (K.lam * K.J))) ≤
      K.erA 9 * (N * (K.lam * K.J)) := by
    have : (2 * K.erA 10 + 3 * K.erA 42) * (N * (K.lam * K.J)) =
        2 * (K.erA 10 * (N * (K.lam * K.J))) + 3 * (K.erA 42 * (N * (K.lam * K.J))) := by ring
    linarith
  rw [hsplit, hgoal]
  linarith
end

/-- 逐步推得条件 DepCondCond_7。 -/
theorem depOneLt : DepCondCond_7 := by
  intro liouvilleAux liouvilleAux_4 liouvilleAux_12 liouvilleAux_26 liouvilleAux_5 liouvilleAux_3 A n ι _ _ K dep τ h hs R q m hg N s t y
    hN hst hy
  have ratFuncEqTop := liouvilleAux K dep τ h hs
  have sub11 := liouvilleAux_4 K dep τ h hs
  have hq : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
  have diffExp : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg hq
  have hValueNonneg_25 : 0 ≤ (m : ℝ) * Real.log ((q : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) diffExp
  have hLe_97 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hg.hi.trans (by linarith [h.logDetEqMax.1])
  obtain ⟨a, hDst_5, hDst_2, hDst_4, hDst_3⟩ :=
    liouvilleAux_12 K dep τ h hs N s t ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) hst hg.lo
  have hDepEq_9 : K.ssrMvP R.Z (K.mvPIffEval (toLexA K dep)) a y (N * K.erA 50) 10 (K.Q ^ 10) :=
    liouvilleAux_26 K h (algMap K dep τ) R.Z a ((N : ℝ≥0) • G.wt dep s t) y _ _ _ R.hElimGt.1 ratFuncEqTop.injectiveAux_2 ratFuncEqTop.kind.2
      hDst_5 hDst_2 hy
  have evalEqZero_3 : K.S.FamA R.Z ((10 : ℕ) * K.π) :=
    ((liouvilleAux_5 K h).2 R.Z (logLeRk2 K dep) R.hElimGt ratFuncEqTop.card.1).1 (fun α => (ratFuncEqTop.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have h1 := h.powBoundAux_13 (i := 10) (j := 59) (by norm_num)
    have h2 := h.oneLePow 10
    omega
  have dst := (liouvilleAux_3 K h R.Z (K.mvPIffEval (toLexA K dep)) a (aevalEqCoeff K dep τ) y R.y₀ (N * K.erA 50) (K.erA 60)
    10 100 (K.Q ^ 10) 1 evalEqZero_3 hDepEq_9 R.depAux_9 le_rfl (by norm_num) hc).2.1
  have limTop := ((A.natNeEval2 q).matEqDist y ((m : ℝ≥0) • R.y₀)).1
  rw [L2F.eqNeSimpEq, RMA.matE2, NNReal.coe_natCast] at limTop
  have hb : Real.log ((q : ℕ) : ℝ) * ((m : ℝ) * cPair y.negShift R.y₀.negShift) ≤
      Real.log ((q : ℕ) : ℝ) * (A.natNeEval2 q).b y (R.mvPEqEval q m) :=
    mul_le_mul_of_nonneg_left limTop diffExp
  have hValEq_3 : 0 ≤ valLtOne K.S (aevalEqCoeff K dep τ) 0 := by unfold valLtOne; exact Real.sqrt_nonneg _
  have hValueNonneg_97 : 0 ≤ valLtOne K.S a 0 := by unfold valLtOne; exact Real.sqrt_nonneg _
  have hI : (m : ℝ) * Real.log ((q : ℕ) : ℝ) * (singleLe K.S (fun x => (a x : ℝ))
      (fun x => (aevalEqCoeff K dep τ x : ℝ)) - (N * K.erA 50 * valLtOne K.S (aevalEqCoeff K dep τ) 0 +
        K.erA 60 * (valLtOne K.S a 0 + 2 * (N * K.erA 50)) + 1)) ≤
      (m : ℝ) * Real.log ((q : ℕ) : ℝ) * cPair y.negShift R.y₀.negShift :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 dst).1]) hValueNonneg_25
  have hErrBd := addLeLam h (N := N) (Nat.one_le_cast.2 hN) hValueNonneg_25 hLe_97 hValEq_3 sub11.all hValueNonneg_97 hDst_4
  linarith [hDst_3, hI, hb, hErrBd]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21)
open Arithmetic.E.UFRep (eNNRealId SmLiftH)
open Arithmetic.G (InrD mat2)

private theorem locGt_3 {σ : Type} [Finite σ] (Z : σ → sm16) (hZImpl : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (ResGeo.Loc.prodSubms hZImpl).comp f

private theorem submodEq_100 {σ τ : Type} (g : sgEquiv) (φ : (σ → ℤ) → τ → ℤ) (Z : σ → sm16) :
    submodAux_21 g (eNNRealId φ Z) = eNNRealId φ (submodAux_21 g Z) :=
  rfl

set_option maxRecDepth 4096 in
/-- 逐点验证条件 DepCondCond_2。 -/
theorem depHComp : DepCondCond_2 := by
  intro hDepEq_6 coeUnitOfCoprime shift6 arithmeticCond_170 A n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, hzAux_2, -, -, -, -, hHComp_2, hComp, -, -, -, -, -, -, -, -, -, -, -, -, liftCond_216,
    dvdTrans_2, -, -, -, -, -⟩ := Arithmetic.E.arithmeticElimInr
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨continuousLinearMapProj_3, hDep_6, hDifferentiableOnStrictBound⟩, spanCond_9, -⟩ := arithmeticCond_170 K dep τ hN hS R q m hG
  have injectiveAlgebraMap_25 := hDepEq_6 K dep τ hN hS
  have hSLImpl := coeUnitOfCoprime K dep τ hN hS
  have hZImpl : ∀ α, Loc (R.Z α) := R.hElimGt.1
  have hπ := hN.arithmeticOrder.1
  have iSupConstZero : SmLiftH (fun β : InrD dep => (Sum.inr (β, false) : toLexA K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have modelCond_11 : ∀ (β : InrD dep) (I : K.C), |((y (G.InrD.submatId β) I : ℤ) : ℝ)| *
      Real.exp (logLeRk2 K dep (.inr (β, true)) + 2 * K.x * K.r + K.realAux_2) ≤
        Real.exp (logLeRk2 K dep (.inr (β, false))) := by
    intro β I
    simp only [logLeRk2]
    calc |((y (G.InrD.submatId β) I : ℤ) : ℝ)| * Real.exp (K.realAux_2 + 2 * K.x * K.r + K.realAux_2)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.realAux_2 + 2 * K.x * K.r + K.realAux_2) :=
          mul_le_mul_of_nonneg_right (hy _ _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.realAux_2 + 2 * K.x * K.r) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K.realAux_5 := Real.exp_le_exp.2 (by linarith [hN.logDetEqMax.1, hN.logDetEqMax.2.2.2.1])
  obtain ⟨subalgebraEqTop, hIntegralLtIndicator⟩ := ((shift6 K hN).2 R.Z (logLeRk2 K dep) R.hElimGt injectiveAlgebraMap_25.card.1).2.2
    (fun β : InrD dep => (Sum.inr (β, false) : toLexA K dep)) (fun β => .inr (β, true))
    (fun β => y (G.InrD.submatId β)) iSupConstZero modelCond_11
  have hW : saMvP (submodAux_21 subalgebraEqTop R.Z) (eNNRealId (depAux_21 K dep y) R.Z) (K.π / 4) := hIntegralLtIndicator
  have hSubmodGtDep : saMvP (submodAux_21 subalgebraEqTop (R.Z ∘ Prod.map Sum.inl id))
      (fun (x : DepMatrixCarrier K dep × K.C) (ω : MSS) => eNNRealId (depAux_21 K dep y) R.Z (.inl x.1, x.2) ω) (K.π / 4) :=
    hzAux_2 _ _ _ hW fun (x : DepMatrixCarrier K dep × K.C) v => v (.inl x.1, x.2)
  have hDepEqInl_4 : (fun (x : DepMatrixCarrier K dep × K.C) (ω : MSS) => eNNRealId (depAux_21 K dep y) R.Z (.inl x.1, x.2) ω) =
      R.Z ∘ Prod.map Sum.inl id := by
    funext x ω
    exact hSLImpl.hDepEqInl_2 y _ x.1 x.2
  rw [hDepEqInl_4] at hSubmodGtDep
  have hWEqPoly : dist (subalgebraEqTop • R.mvPEqEval q m) (R.mvPEqEval q m) ≤ m * (3 * K.erA 60) :=
    spanCond_9 subalgebraEqTop (le_trans hSubmodGtDep (by linarith))
  refine ⟨continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3, ?_, ?_⟩
  ·
    have hdist : dist ((continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) • R.mvPEqEval q m) (R.mvPEqEval q m) ≤
        2 * dist (continuousLinearMapProj_3 • R.mvPEqEval q m) (R.mvPEqEval q m) + dist (subalgebraEqTop • R.mvPEqEval q m) (R.mvPEqEval q m) := by
      calc dist ((continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) • R.mvPEqEval q m) (R.mvPEqEval q m)
          = dist (subalgebraEqTop • continuousLinearMapProj_3 • R.mvPEqEval q m) (continuousLinearMapProj_3 • R.mvPEqEval q m) := by
            rw [mul_smul, mul_smul, ← dist_smul continuousLinearMapProj_3, smul_inv_smul]
        _ ≤ dist (subalgebraEqTop • continuousLinearMapProj_3 • R.mvPEqEval q m) (subalgebraEqTop • R.mvPEqEval q m) + dist (subalgebraEqTop • R.mvPEqEval q m) (R.mvPEqEval q m) +
            dist (R.mvPEqEval q m) (continuousLinearMapProj_3 • R.mvPEqEval q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (continuousLinearMapProj_3 • R.mvPEqEval q m) (R.mvPEqEval q m) + dist (subalgebraEqTop • R.mvPEqEval q m) (R.mvPEqEval q m) := by
            rw [dist_smul, dist_comm (R.mvPEqEval q m)]; ring
    have diffExp : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hLogBound_54 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.logDetEqMax.1])
    have hJA := hN.valuePos_3
    have e11 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.erA 11 * K.J := by
      have h1 : K.L * K.erA 0 = K.erA 13 * K.J := RealDep.LamLowDepData.mulEqAdd_2 0
      have h2 : (K.Q : ℝ) ^ 2 * K.erA 13 = K.erA 11 := hN.powEq_4 rfl
      rw [RealDep.LamLowDepData.lamEq_3] at h1
      calc K.L * ((K.Q : ℝ) ^ 2 * K.lam) = (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
        _ = K.erA 11 * K.J := by rw [h1, ← mul_assoc, h2]
    have hPowEqPowEq : K.L * K.erA 60 = K.erA 73 * K.J := RealDep.LamLowDepData.mulEqAdd_2 60
    have hLamEq_6 : K.erA 73 ≤ K.erA 11 := hN.powLeLeOneInvPosLe (by norm_num)
    have h11Aux : 100 * K.erA 11 ≤ K.erA 10 := hN.mulBoundAux_6 (by norm_num)
    have hValuePosEq_4 := hN.valPos4 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.erA 60 :=
      (add_nonneg) (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.starPos.le 2) hN.lamStrictBd.le))
        (mul_nonneg (by norm_num) (hN.valPos4 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) • R.mvPEqEval q m) (R.mvPEqEval q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.erA 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) diffExp
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.erA 60) := by
          ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.erA 60) := mul_le_mul_of_nonneg_right hLogBound_54 hB
      _ = (4 * K.erA 11 + 3 * K.erA 73) * K.J := by
          linear_combination 4 * e11 + 3 * hPowEqPowEq
      _ ≤ K.erA 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) hJA.le
  ·
    have E1Impl : saMvP (submodAux_21 continuousLinearMapProj_3 R.F) (fun (x : mat2 dep × K.C) (ω : MSS) =>
        powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (algMap K dep τ x.1, x.2))
        (K.π / 4) :=
      hzAux_2 _ _ _ hDep_6 fun (x : mat2 dep × K.C) v => v (algMap K dep τ x.1, x.2)
    have hLocEq_4 : ∀ x, Loc (submodAux_21 continuousLinearMapProj_3 R.F x) := fun x => (hZImpl _).locA continuousLinearMapProj_3
    have hLocGt_3 : ∀ x : mat2 dep × K.C, Loc (fun ω : MSS =>
        powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (algMap K dep τ x.1, x.2)) :=
      fun x => locGt_3 R.Z hZImpl fun v =>
        powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) v (algMap K dep τ x.1, x.2)
    have E2 := hHComp_2 _ _ _ subalgebraEqTop hLocEq_4 hLocGt_3 E1Impl
    have AdicIndexBounds : saMvP (submodAux_21 subalgebraEqTop (fun (x : mat2 dep × K.C) (ω : MSS) =>
          powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (algMap K dep τ x.1, x.2)))
        (fun (x : mat2 dep × K.C) (ω : MSS) =>
          powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (depAux_21 K dep y fun α => R.Z α ω)
            (algMap K dep τ x.1, x.2)) (K.π / 4) :=
      hzAux_2 _ _ _ hW fun (x : mat2 dep × K.C) v =>
        powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) v (algMap K dep τ x.1, x.2)
    have GaloisRepresentations : (fun (x : mat2 dep × K.C) (ω : MSS) =>
          powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (depAux_21 K dep y fun α => R.Z α ω)
            (algMap K dep τ x.1, x.2)) =
        eNNRealId (matrixDep_3 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l))
          (fun (x : mat2 dep × K.C) (ω : MSS) =>
            powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (algMap K dep τ x.1, x.2)) := by
      funext x ω
      have h := congrFun (hSLImpl.hDepEq_4 (((q : ℕ) : ℤ) ^ m) y fun α => R.Z α ω) x
      simp only [pow_mul]
      exact h
    rw [GaloisRepresentations] at AdicIndexBounds
    have E6 := hzAux_2 _ _ _ (liftCond_216 _ _ _ E1Impl) fun (x : mat2 dep × K.C) v =>
      matrixDep_3 K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l)) v x
    have T : saMvP (submodAux_21 subalgebraEqTop (submodAux_21 continuousLinearMapProj_3 R.F))
        (eNNRealId (matrixDep_3 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l)) (submodAux_21 continuousLinearMapProj_3 R.F))
        (K.π / 4 + K.π / 4 + K.π / 4) :=
      dvdTrans_2 _ _ _ _ _ (dvdTrans_2 _ _ _ _ _ E2 AdicIndexBounds) E6
    have hLocEqBy : ∀ x, Loc (submodAux_21 subalgebraEqTop (submodAux_21 continuousLinearMapProj_3 R.F) x) := fun x => ((hZImpl _).locA continuousLinearMapProj_3).locA subalgebraEqTop
    have hLocGtRangeInclusion : ∀ x, Loc (eNNRealId (matrixDep_3 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l))
        (submodAux_21 continuousLinearMapProj_3 R.F) x) := fun x =>
      locGt_3 (submodAux_21 continuousLinearMapProj_3 R.F) hLocEq_4 fun v =>
        matrixDep_3 K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l)) v x
    have E7 := hHComp_2 _ _ _ continuousLinearMapProj_3⁻¹ hLocEqBy hLocGtRangeInclusion T
    have hInv : submodAux_21 continuousLinearMapProj_3⁻¹ (submodAux_21 continuousLinearMapProj_3 R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : submodAux_21 (continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) R.F = submodAux_21 continuousLinearMapProj_3⁻¹ (submodAux_21 subalgebraEqTop (submodAux_21 continuousLinearMapProj_3 R.F)) := by
      rw [hComp, hComp]
    rw [submodEq_100, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end
end
