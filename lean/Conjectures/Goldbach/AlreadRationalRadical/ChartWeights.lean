import Conjectures.Goldbach.AlreadRationalRadical.MatrixProductBounds
import Conjectures.Goldbach.AlreadRationalRadical.FilteredCoordinateTranslations
import Conjectures.Goldbach.AlreadRationalRadical.WittMonomialDegrees

/-! 估计坐标图中维特多项式代入后的滤过层，并从乘积界推出加权对数和的上界。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M71116 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA APF.ResGeo
variable {K:Type} [Field K] {M M':FMS.{0} K} {p n:ℕ} (L:ZMod (p^n) → MatMod M) (D:ℕ)
/-- 用积定义torZMod -/
def torZMod (w:ZMod (p^n)):(mvMat M)ˣ := (L (w*2⁻¹)).tor p D (-1)*(L 0).tor p D (-1)
open Classical in
/-- 按条件分段定义torUnits -/
def torUnits (w:ZMod (p^n)) (τ:K):(mvMat M)ˣ :=
  if h:τ = 0 then 1 else ((L 0).tor p D (Units.mk0 τ h))⁻¹*torZMod L D w*(L 0).tor p D (Units.mk0 τ h)
/-- 用积定义ofFnUnits -/
def ofFnUnits (ξ:WittVector p K):(mvMat M)ˣ :=
  (List.ofFn fun j:Fin n => torUnits L D ((p:ZMod (p^n))^(j:ℕ)) (ξ.coeff j^p^(n-1-j))).prod
/-- 按定义得torUnits L D w 0=1 -/
theorem torEqOne (w:ZMod (p^n)):torUnits L D w 0 = 1 := dite_eq_left rfl
/-- 分类，把映射化为torUnits -/
theorem unitsEqTorUnits {Φ:M.toSMS.Hom M'.toSMS} (h:FMS.SubAppH Φ) (w:ZMod (p^n)) (τ:K) :
    Units.map (appIdSub Φ).toMonoidHom (torUnits L D w τ) = torUnits (fun z => (L z).map h) D w τ := by
  unfold torUnits torZMod
  split_ifs
  · exact map_one _
  · simp only [map_mul, map_inv, MatMod.unitsEqTor _ h]
/-- 用条件集定义sa144 -/
private def sa144:Subalgebra K (mvMat M) := {
  carrier := {x | (∀ φ, (∀ z, (L z).CommuteIsHom φ) → Commute φ x) ∧ ∀ T, (∀ z, (L z).MsSetCell T) → Stab x T}
  mul_mem' hx hy := ⟨fun φ h => (hx.1 φ h).mul_right (hy.1 φ h), fun T h => (hx.2 T h).mul (hy.2 T h)⟩, add_mem' hx hy := ⟨fun φ h => (hx.1 φ h).add_right (hy.1 φ h), fun T h => (hx.2 T h).add (hy.2 T h)⟩
  algebraMap_mem' a := ⟨fun φ _ => Algebra.commute_algebraMap_right a φ, fun T _ => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.ackMem T).smul a⟩ }
/-- 推出(L z).instMulIdCard f∈sa144 L -/
private theorem saMem6 (z:ZMod (p^n)) (f:ℝ → K):(L z).instMulIdCard f ∈ sa144 L :=
  ⟨fun _ h => (h z f).symm, fun _ h => MatMod.stabA (h z) f⟩
/-- 改写得x∈sa144 L -/
private theorem xMemSA {G:SASupp2 M} (hπ: ∀ a, G.π a ∈ sa144 L) (x:mvMat M)
    (h: ∀ a b, G.π a*x*G.π b ∈ sa144 L):x ∈ sa144 L := by
  refine ⟨fun φ hφ => IdemStab.fEqG3 G fun a b => ?_, fun T hT => G.stab6 fun a b => (h a b).2 T hT⟩
  calc G.π a*(φ*x)*G.π b = φ*(G.π a*x*G.π b) := by
        rw [← mul_assoc, ← ((hπ a).1 φ hφ).eq, mul_assoc φ, mul_assoc φ]
    _ = G.π a*(x*φ)*G.π b := by
        rw [((h a b).1 φ hφ).eq, mul_assoc _ _ φ, ← ((hπ b).1 φ hφ).eq, ← mul_assoc, mul_assoc _ x]
variable [Fact p.Prime]
/-- 化简证使G.π i与degMinpoly相等 -/
private theorem zMod125 (hL: ∀ z, (L z).degEv = (L 0).degEv): ∃ G:SASupp2 M, (∀ i, G.π i = (L 0).degMinpoly p D i) ∧
    ∀ (w:ZMod (p^n)) (j:Fin n), (∃ c, CoeffZeroOneCoeffMem.sr51 G (sa144 L) (fun τ => (torUnits L D w (τ j)).1) c) ∧
      ∃ c, CoeffZeroOneCoeffMem.sr51 G (sa144 L) (fun τ => (torUnits L D w (τ j))⁻¹.1) c := by
  have hp:p ≠ 0 := (Fact.out:p.Prime).ne_zero
  obtain ⟨G, π, fn, -, lt⟩ := (L 0).exStepStab hp D
  refine ⟨G, π, fun w j => ?_⟩
  obtain ⟨G', -, submoduleIntermediateField, -, nonnegativeLtOne⟩ := (L (w*2⁻¹)).exStepStab hp D
  have statement_eq_proof_type: ∀ i, G'.valStrictBd2 i = G.valStrictBd2 i := fun i => by rw [lt, nonnegativeLtOne, hL]
  have hπ: ∀ a, G.π a ∈ sa144 L := fun a => π a ▸ saMem6 L 0 _
  have tor: ∀ t:Kˣ, ((L 0).tor p D t).1 = G.instMulIdCard fun i => (t:K)^i := fun t => (fn _).symm
  have pSEqTeichmuller: ∀ (u:(mvMat M)ˣ) (f:K → (mvMat M)ˣ), u.1 ∈ sa144 L → (∀ a b, b < a → G.π a*u.1*G.π b = 0) →
      (∀ a, G.π a*u.1*G.π a = G.π a) → f 0 = 1 →
      (∀ t (h:t ≠ 0), f t = ((L 0).tor p D (Units.mk0 t h))⁻¹*u*(L 0).tor p D (Units.mk0 t h)) →
      ∃ c, CoeffZeroOneCoeffMem.sr51 G (sa144 L) (fun τ => (f (τ j)).1) c := fun u f mem up diag f₀ f₁ => by
    refine CoeffZeroOneCoeffMem.exSr6 (f := fun t => (f t).1) (xMemSA L hπ) hπ mem up diag (fun t a b => ?_) j
    rcases eq_or_ne t 0 with rfl | ht
    · rw [f₀]
      exact CoeffZeroOneCoeffMem.mulEqNat up diag a b
    · rw [f₁ t ht, ← map_inv, Units.val_mul, Units.val_mul, tor, tor, Units.val_inv_eq_inv_val]
      exact CoeffZeroOneCoeffMem.powEqNat up ht a b
  let s:ℤ → K := fun i => ((-1:Kˣ):K)^i
  have ssAux: ∀ i, s i*s i = 1 := fun i => by simp [s, ← mul_zpow]
  have hTor2:((L 0).tor p D (-1)).1 = G.instMulIdCard s := by simp only [tor, s]
  have hTor3:((L (w*2⁻¹)).tor p D (-1)).1 = G'.instMulIdCard s := by
    simp only [MatMod.torEqPow, submoduleIntermediateField, s]
  have val:(torZMod L D w).1 = G'.instMulIdCard s*G.instMulIdCard s := by rw [torZMod, Units.val_mul, hTor2, hTor3]
  have val':(torZMod L D w)⁻¹.1 = G.instMulIdCard s*G'.instMulIdCard s := by
    rw [torZMod, mul_inv_rev, ← map_inv, ← map_inv, inv_neg_one, Units.val_mul, hTor2, hTor3]
  have mem₀:G.instMulIdCard s ∈ sa144 L := fn s ▸ saMem6 L 0 _
  have mem₁:G'.instMulIdCard s ∈ sa144 L := submoduleIntermediateField s ▸ saMem6 L _ _
  have block: ∀ a b, G.π a*(torZMod L D w).1*G.π b = s b • (G.π a*G'.instMulIdCard s*G.π b) := fun a b => by
    rw [val, ← mul_assoc, mul_assoc _ (G.instMulIdCard s), G.mul39, mul_smul_comm]
  have hTorZModEqMul: ∀ a b, G.π a*(torZMod L D w)⁻¹.1*G.π b = s a • (G.π a*G'.instMulIdCard s*G.π b) := fun a b => by
    rw [val', ← mul_assoc, G.mul78, smul_mul_assoc, smul_mul_assoc]
  constructor
  · refine pSEqTeichmuller (torZMod L D w) (torUnits L D w) (val ▸ mul_mem mem₁ mem₀) (fun a b h => ?_) (fun a => ?_) (torEqOne L D w)
      fun t ht => dite_eq_right ht
    · rw [block, CoeffZeroOneCoeffMem.mulEqZero19 statement_eq_proof_type s h, smul_zero]
    · rw [block, CoeffZeroOneCoeffMem.mul325 statement_eq_proof_type, smul_smul, ssAux, one_smul]
  · refine pSEqTeichmuller (torZMod L D w)⁻¹ (fun t => (torUnits L D w t)⁻¹) (val' ▸ mul_mem mem₀ mem₁) (fun a b h => ?_) (fun a => ?_)
      (by rw [torEqOne, inv_one]) fun t ht => ?_
    · rw [hTorZModEqMul, CoeffZeroOneCoeffMem.mulEqZero19 statement_eq_proof_type s h, smul_zero]
    · rw [hTorZModEqMul, CoeffZeroOneCoeffMem.mul325 statement_eq_proof_type, smul_smul, ssAux, one_smul]
    · rw [torUnits, dite_eq_right ht, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
omit [Fact p.Prime] in
/-- 化简验证IsLocalIdeal -/
private theorem mvPSGt {N:MatMod M} {G:SASupp2 M} (π: ∀ i, G.π i = N.degMinpoly p D i) {A:Subalgebra K (mvMat M)}
    {F:(Fin n → K) → mvMat M} {c:MvPowerSeries (Fin n) (mvMat M)} (h:CoeffZeroOneCoeffMem.sr51 G A F c)
    {f:WittVector p K → mvMat M} (hf: ∀ ξ, f ξ = F fun j => ξ.coeff j^p^(n-1-j)) :
    IsLocalIdeal N D f fun I => MvPowerSeries.coeff I c where
  zero := h.zero
  deg I a := by simpa only [π] using h.deg I a
  up ξ a b hab := by simpa only [π, hf] using h.up _ a b hab
  poly ξ a k := by
    simpa only [π, hf, CoeffZeroOneCoeffMem.hom, Finset.sum_mul, smul_mul_assoc, coeff9] using h.poly _ a k
/-- 改写得ofFnUnits L D 0=1 -/
theorem one35:ofFnUnits L D 0 = 1 := by
  refine List.prod_eq_one fun u hu => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
  rw [WittVector.zero_coeff, zero_pow (pow_ne_zero _ (Fact.out:p.Prime).ne_zero), torEqOne]
omit [Fact (Nat.Prime p)] in
/-- ξ换成finIdx不改变ofFnUnits -/
theorem ofFnProdEq {ξ finIdx:WittVector p K} (h: ∀ j < n, ξ.coeff j = finIdx.coeff j):ofFnUnits L D ξ = ofFnUnits L D finIdx :=
  congrArg (fun f => (List.ofFn f).prod) (funext fun j => by rw [h j j.2])
omit [Fact (Nat.Prime p)] in
/-- 逐点，把映射化为ofFnUnits -/
theorem unitsE {Φ:M.toSMS.Hom M'.toSMS} (h:FMS.SubAppH Φ) (ξ:WittVector p K) :
    Units.map (appIdSub Φ).toMonoidHom (ofFnUnits L D ξ) = ofFnUnits (fun z => (L z).map h) D ξ := by
  rw [ofFnUnits, ofFnUnits, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => unitsEqTorUnits L D h _ _)
/-- 选取co满足IsLocalIdeal -/
theorem exCommuteStab (hL: ∀ z, (L z).degEv = (L 0).degEv): ∃ co optionEquivLeftCoeff:(Fin n →₀ ℕ) → mvMat M,
    IsLocalIdeal (L 0) D (fun ξ => (ofFnUnits L D ξ).1) co ∧ IsLocalIdeal (L 0) D (fun ξ => (ofFnUnits L D ξ)⁻¹.1) optionEquivLeftCoeff ∧
    (∀ φ, (∀ z, (L z).CommuteIsHom φ) → (∀ ξ, Commute φ (ofFnUnits L D ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (optionEquivLeftCoeff I)) ∧
    ∀ T, (∀ z, (L z).MsSetCell T) →
      (∀ ξ, Stab (ofFnUnits L D ξ).1 T ∧ Stab (ofFnUnits L D ξ)⁻¹.1 T) ∧ ∀ I, Stab (co I) T ∧ Stab (optionEquivLeftCoeff I) T := by
  obtain ⟨G, π, pSEqTeichmuller⟩ := zMod125 L D hL
  let l := List.ofFn fun (j:Fin n) (τ:Fin n → K) => (torUnits L D ((p:ZMod (p^n))^(j:ℕ)) (τ j)).1
  let l' := List.ofFn fun (j:Fin n) (τ:Fin n → K) => (torUnits L D ((p:ZMod (p^n))^(j:ℕ)) (τ j))⁻¹.1
  obtain ⟨c, hc⟩ := CoeffZeroOneCoeffMem.exSrProd (G := G) (A := sa144 L) l fun f hf => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
    exact (pSEqTeichmuller _ j).1
  obtain ⟨c', hc'⟩ := CoeffZeroOneCoeffMem.exSrProd (G := G) (A := sa144 L) l'.reverse fun f hf => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hf)
    exact (pSEqTeichmuller _ j).2
  have val: ∀ ξ, (ofFnUnits L D ξ).1 = l.prod fun j => ξ.coeff j^p^(n-1-j) := fun ξ => by
    rw [ofFnUnits, ← Units.coeHom_apply, map_list_prod, Pi.list_prod_apply, List.map_ofFn, List.map_ofFn]
    rfl
  have val': ∀ ξ, (ofFnUnits L D ξ)⁻¹.1 = l'.reverse.prod fun j => ξ.coeff j^p^(n-1-j) := fun ξ => by
    rw [ofFnUnits, List.prod_inv_reverse, ← Units.coeHom_apply, map_list_prod, Pi.list_prod_apply, List.map_reverse,
      List.map_reverse, List.map_ofFn, List.map_ofFn, List.map_ofFn]
    rfl
  refine ⟨_, _, mvPSGt D π hc val, mvPSGt D π hc' val', fun φ hφ => ⟨fun ξ => ?_, fun I => ?_⟩,
    fun T hT => ⟨fun ξ => ?_, fun I => ?_⟩⟩
  · exact val ξ ▸ (hc.mem _).1 φ hφ
  · exact ⟨(hc.coeff_mem I).1 φ hφ, (hc'.coeff_mem I).1 φ hφ⟩
  · exact ⟨val ξ ▸ (hc.mem _).2 T hT, val' ξ ▸ (hc'.mem _).2 T hT⟩
  · exact ⟨(hc.coeff_mem I).2 T hT, (hc'.coeff_mem I).2 T hT⟩
end APF.PPM
end
end

/- P.M25686 -/
section
noncomputable section
namespace APF.PPM
section
namespace WittGeo
end WittGeo
open APF.PPM.WittGeo
open APF.ResGeo
variable {K:Type} [Field K] {M:FMS.{0} K}
section Over
variable {Z Z':Type} {L:Z → MatMod M} {L':Z' → MatMod M} {φ φ':mvMat M}
/-- 要求Commute ψ φ -/
def WittGeo.Over (L:Z → MatMod M) (φ:mvMat M):Prop := ∀ ψ, (∀ z, (L z).CommuteIsHom ψ) → Commute ψ φ
/-- 推出Over L ((L z).instMulIdCard f) -/
theorem WittGeo.Over.instMulIdCard (z:Z) (f:ℝ → K):Over L ((L z).instMulIdCard f) := fun _ h => (h z f).symm
/-- 分次算子中有Over L (φ*φ') -/
theorem WittGeo.Over.mul (h:Over L φ) (h':Over L φ'):Over L (φ*φ') := fun ψ hψ => (h ψ hψ).mul_right (h' ψ hψ)
/-- 分次算子中有Over L u⁻¹.1 -/
theorem WittGeo.Over.fderivE {u:(mvMat M)ˣ} (h:Over L u.1):Over L u⁻¹.1 := fun ψ hψ => (h ψ hψ).units_inv_right
/-- 分次算子中有Commute φ φ' -/
theorem WittGeo.Over.commute6 (keep: ∀ z z', (L z).DifferentiableIcc (L' z').up ∧ (L z).DifferentiableIcc (L' z').degEv) (h:Over L φ)
    (h':Over L' φ'):Commute φ φ' :=
  h' φ fun z' f => h _ fun z => MatMod.topStabIff (keep z z').1 (keep z z').2 f
end Over
section Action
variable {p n D:ℕ} [Fact p.Prime] {L:ZMod (p^n) → MatMod M} {c c':ℝ}
/-- 推出Over L (u.U ξ).1 -/
theorem PrStab.over (u:PrStab L D c) (ξ:WittVector p K):Over L (u.U ξ).1 :=
  fun ψ h => (u.mvPNeEval ψ h).1 ξ
/-- 推出Stab (u.U ξ).1 T -/
theorem PrStab.stab10 (u:PrStab L D c) (ξ:WittVector p K) {T:M.Sub Unit}
    (h: ∀ z, (L z).MsSetCell T):Stab (u.U ξ).1 T := ((u.adjLeSm T h).1 ξ).1
/-- 推出Stab (u.U ξ)⁻¹.1 T -/
theorem PrStab.stab3 (u:PrStab L D c) (ξ:WittVector p K) {T:M.Sub Unit}
    (h: ∀ z, (L z).MsSetCell T):Stab (u.U ξ)⁻¹.1 T := ((u.adjLeSm T h).1 ξ).2
/-- 定义mono -/
def PrStab.mono (u:PrStab L D c) (h:c ≤ c'):PrStab L D c' :=
  { u with
    castGtNe := fun ξ ε => (u.castGtNe ξ ε).mono (by gcongr)
    pt := fun z => (u.pt z).mono (by gcongr) }
end Action
/-- 改写得Commute φ e -/
theorem WittGeo.commute8 {φ e:mvMat M} (he:e*e = e) (h:Stab φ (intgGtNorm e)) (h':Stab φ (intgGtNorm (1-e))) :
    Commute φ e := by
  have h₁:e*(φ*e) = φ*e := (mulIff he).1 ((mul48 φ e).trans_le h)
  have h₂:(1-e)*(φ*(1-e)) = φ*(1-e) :=
    (mulIff (IsIdempotentElem.one_sub he)).1 ((mul48 φ _).trans_le h')
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, mul_sub, h₁, sub_eq_zero] at h₂
  exact h₂.symm
section Prod
variable {σ:Type}
/-- 由mul_assoc推得prod80 -/
theorem WittGeo.prod80 {A:Type} [Monoid A] {f g:σ → A} (h: ∀ β β', β ≠ β' → Commute (g β) (f β'))
    {l:List σ} (hl:l.Nodup):(l.map fun β => f β*g β).prod = (l.map f).prod*(l.map g).prod := by
  induction l with
  | nil => simp
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have mvPNeEval:Commute (g β) (l.map f).prod := Commute.list_prod_right _ _ fun x hx => by
      obtain ⟨β', hβ', rfl⟩ := List.mem_map.1 hx
      exact h β β' fun e => hβ (e ▸ hβ')
    simp only [List.map_cons, List.prod_cons, ih hl]
    rw [mul_assoc, ← mul_assoc (g β), mvPNeEval.eq, mul_assoc, mul_assoc]
/-- 对l归纳证映射保持Stab -/
theorem WittGeo.stabProd {f:σ → mvMat M} {S:M.Sub Unit} (h: ∀ β, Stab (f β) S) (l:List σ) :
    Stab (l.map f).prod S := by
  induction l with
  | nil => exact .ackMem S
  | cons β l ih => exact (h β).mul ih
/-- 对l归纳证映射保持LocSm2 -/
theorem WittGeo.prodA3 {f:σ → mvMat M} {x:M.F} {c:ℝ} (h: ∀ β, LocSm2 (f β) x x c) (l:List σ) :
    LocSm2 (l.map f).prod x x (l.length*c) := by
  induction l with
  | nil => simpa using LocSm2.subZeroSubmSys fun a => Stab.ackMem (x.step a)
  | cons β l ih => simpa [add_mul, add_comm] using (h β).mul ih
variable [Fintype σ]
/-- 用积定义univList -/
def WittGeo.univList {A:Type} [Monoid A] (f:σ → A):A := (Finset.univ.toList.map f).prod
/-- 化简证univList为一 -/
theorem WittGeo.one48 {A:Type} [Monoid A]:univList (fun _:σ => (1:A)) = 1 := by simp [univList]
variable {Z:σ → Type} {L: ∀ β, Z β → MatMod M}
  (keep: ∀ β β', β ≠ β' → ∀ z z', (L β z).DifferentiableIcc (L β' z').up ∧ (L β z).DifferentiableIcc (L β' z').degEv)
include keep
/-- 核验分次算子中的univList -/
theorem WittGeo.mul210 {f g:σ → mvMat M} (hf: ∀ β, Over (L β) (f β)) (hg: ∀ β, Over (L β) (g β)) :
    univList f*univList g = univList fun β => f β*g β :=
  (prod80 (fun β β' h => (hg β).commute6 (keep β β' h) (hf β')) (Finset.nodup_toList _)).symm
/-- 由val和inv构造valInvMulE -/
def WittGeo.valInvMulE (u:σ → (mvMat M)ˣ) (hu: ∀ β, Over (L β) (u β).1):(mvMat M)ˣ where
  val := univList fun β => (u β).1
  inv := univList fun β => (u β)⁻¹.1
  val_inv := by simp only [mul210 keep hu fun β => (hu β).fderivE, Units.mul_inv, one48]
  inv_val := by simp only [mul210 keep (fun β => (hu β).fderivE) hu, Units.inv_mul, one48]
end Prod
end
end APF.PPM
end
end

/- P.M50209 -/
section
open MeasureTheory ProbabilityTheory
noncomputable section
namespace APF.PPM.WittGeo
open APF.ResGeo
variable {B:Type} [Fintype B] [DecidableEq B] {p:ℕ} [Fact p.Prime] {j:B → ℕ} {Ω:FMS.{0} (midCl p)} {κ:ℝ}
namespace MatZeroLocus
variable (X:MatZeroLocus p Ω j κ) {E:Set (srA B)}
/-- 改写得X.e E*X.e E=X.e E -/
theorem mul393 (hE:MeasurableSet E):X.e E*X.e E = X.e E := by
  rw [← X.subLeS.2.1 E E hE hE, Set.inter_self]
/-- 推出intgGtNorm (X.e E)=X.C.cell E -/
theorem cell16 (hE:MeasurableSet E):intgGtNorm (X.e E) = X.C.cell E := X.subLeS.2.2.2.1 E hE
/-- 将intgGtNorm值化为X.C.cell Eᶜ -/
theorem subEqCell (hE:MeasurableSet E):intgGtNorm (1-X.e E) = X.C.cell Eᶜ := by
  rw [← X.subLeS.1, ← Set.union_compl_self E, X.subLeS.2.2.1 E _ hE hE.compl disjoint_compl_right,
    (add_sub_cancel_left), X.cell16 hE.compl]
/-- 推出Commute φ (X.e E) -/
theorem commute16 (hE:MeasurableSet E) {φ:mvMat Ω} (h:Stab φ (X.C.cell E)) (h':Stab φ (X.C.cell Eᶜ)) :
    Commute φ (X.e E) :=
  commute8 (X.mul393 hE) (X.cell16 hE ▸ h) (X.subEqCell hE ▸ h')
/-- 推出X.e E=add57 X.C (E.indicator 1) -/
theorem indicator25 (hE:MeasurableSet E):X.e E = add57 X.C (E.indicator 1) := by
  have hIndicatorEqCell: ∀ F:Set (srA B), MeasurableSet F → intgGtNorm (add57 X.C (F.indicator 1)) = X.C.cell F := fun F hF => by
    rw [cell8 (.indicatorA hF)]
    exact congrArg _ (Set.ext fun ω => by simp)
  have compl:1-add57 X.C (E.indicator 1) = add57 X.C (Eᶜ.indicator 1) := by
    rw [sub_eq_iff_eq_add, ← add89 (.indicatorA hE.compl) (.indicatorA hE), Set.indicator_compl_add_self, addEqOne]
  refine SMS.eId7 (X.mul393 hE) ?_ ((X.cell16 hE).trans (hIndicatorEqCell E hE).symm) ?_
  · rw [← addIdL (.indicatorA hE) (.indicatorA hE), ← Set.inter_indicator_one, Set.inter_self]
  · rw [compl]
    exact (X.subEqCell hE).trans (hIndicatorEqCell _ hE.compl).symm
/-- 对l归纳，将X.e化为积 -/
theorem prod57 {σ:Type} {F:σ → Set (srA B)} (hF: ∀ β, MeasurableSet (F β)) (l:List σ) :
    X.e {ω | ∀ β ∈ l, ω ∈ F β} = (l.map fun β => X.e (F β)).prod := by
  induction l with
  | nil => simpa using X.subLeS.1
  | cons β l ih =>
    have measGt:MeasurableSet {ω | ∀ β ∈ l, ω ∈ F β} := by
      convert MeasurableSet.biInter (List.finite_toSet l).countable fun β _ => hF β using 1
      ext ω
      simp
    rw [List.map_cons, List.prod_cons, ← ih, ← X.subLeS.2.1 _ _ (hF β) measGt]
    exact congrArg _ (Set.ext fun ω => by simp)
/-- 改写验证SubCell -/
theorem funMemGt (β:B):SubCell X.C fun ω => (ω β).1 where
  measGt := by fun_prop
  mem := by
    rw [X.law, exCastSubmat]
    exact (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_fst.comp (measurePreserving_eval _ β))
/-- 用外延性，把X.e化为univList -/
theorem max11 {N:B → MatMod Ω} (up: ∀ β a, X.C.cell {ω | a ≤ (ω β).1} = (N β).up.step a)
    (degEv: ∀ β a, X.C.cell {ω | a ≤ -(ω β).1} = (N β).degEv.step a) (D:ℕ) (k:B → ℤ) :
    X.e (maxE (p := p) D k) = univList fun β => (N β).degMinpoly p D (k β) := by
  have line: ∀ i, MeasurableSet {a | coeffMs p D a = i} := fun i =>
    (measurable_id.mul_const _).floor (measurableSet_singleton i)
  have measGt: ∀ β, MeasurableSet {ω:srA B | coeffMs p D (ω β).1 = k β} := fun β => (X.funMemGt β).measGt (line _)
  have one: ∀ β, (N β).degMinpoly p D (k β) = X.e {ω | coeffMs p D (ω β).1 = k β} := fun β => by
    rw [← nId8 (X.funMemGt β) (up β) (degEv β), MatMod.degMinpoly, comapCellEq _ (.indicatorA (line _)), X.indicator25 (measGt β)]
    rfl
  simp only [one]
  rw [univList, ← X.prod57 measGt]
  exact congrArg _ (Set.ext fun ω => by simp [maxE, coeffMs])
end MatZeroLocus
end APF.PPM.WittGeo
end
end

/- P.M13836 -/
section
open scoped BigOperators
noncomputable section
namespace APF.PPM
section
namespace WittGeo
end WittGeo
open APF.PPM.WittGeo
variable {B:Type} [DecidableEq B] {p:ℕ} [Fact p.Prime] {j:B → ℕ}
section Algebra
variable {A:Type} [Ring A] [Algebra (midCl p) A]
variable (p j A) in
/-- 用条件集定义addSMon -/
def WittGeo.addSMon (w:B → ℤ):AddSubmonoid (WCP.Pt p B (midCl p) → A) := {
  carrier := {F | ∃ co:WCP.ProjH (elimInrDep j) →₀ A, (∀ I ∈ co.support, ∀ β, (WCP.domDeg p I β:ℤ) = w β) ∧ ∀ ξ, F ξ = idealSpan co ξ}
  zero_mem' := ⟨0, by simp, fun ξ => by simp [WCP.val]⟩, add_mem' := by
    classical
    rintro F F' ⟨co, hw, hF⟩ ⟨optionEquivLeftCoeff, hw', hF'⟩
    refine ⟨co+optionEquivLeftCoeff, fun I hI => (Finset.mem_union.1 (Finsupp.support_add hI)).elim (hw I) (hw' I), fun ξ => ?_⟩
    rw [Pi.add_apply, hF, hF']
    exact (Finsupp.sum_add_index' (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _).symm }
/-- 改写证数乘属于addSMon -/
theorem WittGeo.mvPMemSMon {w:B → ℤ} {I:WCP.ProjH (elimInrDep j)} (hI: ∀ β, (WCP.domDeg p I β:ℤ) = w β) (a:A) :
    (fun ξ => WCP.ev (midCl p) (elimInrDep j) ξ (MvPolynomial.monomial I 1) • a) ∈ addSMon p j A w := by
  refine ⟨Finsupp.single I a, fun J hJA => ?_, fun ξ => ?_⟩
  · rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hJA)]
  · rw [idealSpan, WCP.val, Finsupp.sum_single_index (by exact smul_zero _)]
/-- 化简得1∈addSMon p j A 0 -/
theorem WittGeo.oneSMon:1 ∈ addSMon p j A 0 := by
  have := mvPMemSMon (p := p) (j := j) (w := 0) (I := 0) (fun β => by simp [WCP.domDeg]) (1:A)
  simpa [Pi.one_def] using this
/-- 化简得F*F'∈addSMon p j A (w+w') -/
theorem WittGeo.mulSMon2 {w w':B → ℤ} {F F':WCP.Pt p B (midCl p) → A} (h:F ∈ addSMon p j A w) (h':F' ∈ addSMon p j A w') :
    F*F' ∈ addSMon p j A (w+w') := by
  obtain ⟨co, hw, hF⟩ := h
  obtain ⟨optionEquivLeftCoeff, hw', hF'⟩ := h'
  have expand:F*F' = ∑ I ∈ co.support, ∑ J ∈ optionEquivLeftCoeff.support,
      fun ξ => WCP.ev (midCl p) (elimInrDep j) ξ (MvPolynomial.monomial (I+J) 1) • (co I*optionEquivLeftCoeff J) := by
    ext ξ
    simp only [Pi.mul_apply, hF, hF', WCP.val, Finsupp.sum, Finset.sum_mul_sum, Finset.sum_apply, smul_mul_smul_comm,
      ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [expand]
  refine sum_mem fun I hI => sum_mem fun J hJA => mvPMemSMon (fun β => ?_) _
  rw [Pi.add_apply, ← hw I hI, ← hw' J hJA, WCP.domDeg, map_add, Nat.cast_add]
  rfl
/-- 对l归纳证函数属于addSMon -/
theorem WittGeo.prodMemSMon {w:B → B → ℤ} {F:B → WCP.Pt p B (midCl p) → A} (h: ∀ β, F β ∈ addSMon p j A (w β))
    (l:List B):(fun ξ => (l.map fun β => F β ξ).prod) ∈ addSMon p j A (l.map w).sum := by
  induction l with
  | nil => exact oneSMon
  | cons β l ih => exact mulSMon2 (h β) ih
end Algebra
/-- 以(β为首项构造elimInr50 -/
def WittGeo.elimInr50 (β:B) (i:Fin (j β+1)):WCP.inrE (elimInrDep j) := ⟨(β, i), i.2⟩
variable (p) in
/-- 取分次算子中的求和 -/
def WittGeo.finsuppSingle34 (β:B) (I:Fin (j β+1) →₀ ℕ):WCP.ProjH (elimInrDep j) :=
  ∑ i, Finsupp.single (elimInr50 β i) (p^(j β-i)*I i)
omit [DecidableEq B] in
/-- 逐项，把WCP.ev化为coeff9 -/
theorem WittGeo.mvPId215 (ξ:WCP.Pt p B (midCl p)) (β:B) (I:Fin (j β+1) →₀ ℕ) :
    WCP.ev (midCl p) (elimInrDep j) ξ (MvPolynomial.monomial (finsuppSingle34 p β I) 1) = coeff9 (ξ β) I := by
  rw [finsuppSingle34, MvPolynomial.monomial_sum_one, map_prod, coeff9]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← MvPolynomial.X_pow_eq_monomial, map_pow, WCP.ev, MvPolynomial.aeval_X, pow_mul]
  rfl
omit [Fact p.Prime] in
/-- 逐项，把WCP.domDeg化为和式 -/
theorem WittGeo.finsuppSingleEqSum (β β':B) (I:Fin (j β+1) →₀ ℕ) :
    WCP.domDeg p (finsuppSingle34 p β I) β' = if β = β' then (∑ i, I i)*p^j β else 0 := by
  have term: ∀ (i:Fin (j β+1)) (m:ℕ),
      WCP.domDeg p (Finsupp.single (elimInr50 β i) m) β' = m*if β = β' then p^(i:ℕ) else 0 :=
    fun i m => Finsupp.weight_single _ _ _
  rw [WCP.domDeg, finsuppSingle34, map_sum]
  simp only [← WCP.domDeg.eq_1, term]
  split_ifs
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.2), mul_comm]
  · simp
/-- 分情形证积属于addSMon -/
theorem IsLocalIdeal.mulMemSMon {M:FMS.{0} (midCl p)} {β:B} {N:MatMod M} {D:ℕ}
    {f:WittVector p (midCl p) → mvMat M} {co:(Fin (j β+1) →₀ ℕ) → mvMat M} (h:IsLocalIdeal N D f co) (a b:ℤ) :
    (fun ξ => N.degMinpoly p D a*f (ξ β)*N.degMinpoly p D b) ∈ addSMon p j (mvMat M) (Pi.single β ((b-a)*p^j β)) := by
  rcases lt_or_ge b a with hab | hab
  · simp only [h.up _ a b hab]
    exact zero_mem _
  obtain ⟨k, rfl⟩ := Int.le.dest hab
  simp only [h.poly, ← mvPId215]
  rw [← Finset.sum_fn]
  refine sum_mem fun I hI => mvPMemSMon (fun β' => ?_) _
  rw [finsuppSingleEqSum, (Finset.mem_finsuppAntidiag.1 hI).1]
  by_cases e:β = β'
  · subst e
    simp
  · simp [e]
end
end APF.PPM
end
end

/- P.M16955 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
open RMA APF.ResGeo
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} {n:ℕ} {ζ:Ultralimits.BotCases W n} {κ:ℝ}
  {σ:Type} [Fintype σ] [DecidableEq σ] {j:σ → ℕ} {E:σ × Bool → MSS → ZMod (p^n)}
/-- 线性组合得C.MsSetCell (x.step c) -/
private theorem stepA16 {Ω L:Type} [MeasurableSpace Ω] [CRL L] (C:MsSpaceCell Ω L) {x x':L2F L}
    (o:L2F.IsOpp x x') (h: ∀ F, MeasurableSet F → L2F.PairingsAt x x' (C.cell F)) (c:ℝ):C.MsSetCell (x.step c) := by
  refine (C.sEqStep2 _).2 fun f => ((C.subMem10 f).sEqStep x).2 ?_ c
  have comapBdL: ∀ g, cPair x (C.subMemL g)+cPair x' (C.subMemL g) = 0 := fun g => by
    rw [matE x, matE x']
    exact (o.sEqStep _).1 fun a => h _ ((Lp.aestronglyMeasurable g).measurable_mk measurableSet_Ici)
  linarith [comapBdL f, comapBdL (-f), (C.subMem10 f).matNonpos x, (C.subMem10 f).matNonpos x']
namespace CardSubMemH
open MesGeLeDual
variable (d:CardSubMemH ζ κ j E)
/-- 分情形求isHomA的值 -/
private theorem isHom7 (β:σ) {i:ℕ} (hi:i ≤ j β+1) :
    isHomA (d.b.logAbs β) ((d.b.X β).ζ (isHomMap (bVec 0) i)) = ζ E (inrEqPow n (β, false) i) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [bot11, (d.b.X β).bGt.bot, valEqZero186, valEqZero87 h d.valE2, isHomA, FMS.coneEqZero]
  · have lt:i < n := (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)
    simpa [addEqSingle h d.valE2 _ ⟨i, lt⟩, lowDigits] using d.b.zMod_27 β 0 ⟨i, lt⟩ (Nat.le_of_succ_le_succ hi)
/-- 核对isHomA与ζ相等 -/
private theorem isHomEqAdd2 (β:σ) {i:ℕ} (hi:i ≤ j β) :
    isHomA (d.b.logAbs β) ((d.b.X β).ζ (isHomMap (bVec 1) (i+1))) = ζ E (inrEqPow n (β, true) (i+1)) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  exact (d.b.pairA β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans (addEqSingle h d.valE2 (β, true) ⟨i, _⟩).symm
/-- 把up化为isHomA -/
private theorem prodIdentityEqSpanP121 (β:σ) (z:ZMod (p^(j β+1))) :
    (d.prod5 β z).up = isHomA (d.b.logAbs β) ((d.b.X β).ζ (isHomMap (bVec 0+z • bVec 1) (j β+1))) :=
  congrArg (isHomA (d.b.logAbs β)) ((d.b.X β).algEqRk z)
/-- 把up化为isHomA -/
private theorem prodIdentityEqSpan_2P121 (β:σ):(d.prod5 β 0).up = isHomA (d.b.logAbs β) ((d.b.X β).ζ (isHomMap (bVec 0) (j β+1))) := by
  rw [prodIdentityEqSpanP121, zero_smul, add_zero]
/-- 逐分支定义mvP3 -/
private def mvP3:σ × Bool → MatMod W.M
  | (β, false) => d.prod5 β 0
  | (β, true) => d.uEqLex β
/-- 将up写作ζ值 -/
private theorem srToVal: ∀ q, (d.mvP3 q).up = ζ E (inrEqPow n q (j q.1+1))
  | (β, false) => (d.prodIdentityEqSpan_2P121 β).trans (d.isHom7 β le_rfl)
  | (β, true) => d.isHomEqAdd2 β le_rfl
/-- 由d.C.comapSm构造srMvP2 -/
private def srMvP2:MsSpaceCell (σ × Bool → ℝ) (W.M.Sub Unit) := d.C.comapSm (flat σ) (flat σ).measurable
/-- 使f q与几乎处处相等 -/
private theorem univLeAdd: ∃ f:σ × Bool → Lp ℝ 2 d.srMvP2.ν,
    (∀ q, f q =ᵐ[d.srMvP2.ν] fun x => x q) ∧ ∀ q, d.srMvP2.subMemL (f q) = ζ E (inrEqPow n q (j q.1+1)) := by
  have cells: ∀ q a, d.srMvP2.cell {x | a ≤ x q} = (d.mvP3 q).up.step a ∧ d.srMvP2.cell {x | a ≤ -x q} = (d.mvP3 q).degEv.step a := by
    rintro ⟨β, _ | _⟩ a
    · exact ⟨d.cellIff2.hCellEqProd β a, d.cellIff2.hCellEqProd2 β a⟩
    · exact ⟨d.cellIff2.hCellEqStep β a, d.cellIff2.hCellEqStep_2 β a⟩
  choose f hf subMemL _ using L2F.univLeAdd d.srMvP2 cells
  exact ⟨f, hf, fun q => (subMemL q).trans (d.srToVal q)⟩
include d in
/-- 用normal推出SubEqCases -/
private theorem spanGtAdd2 (w:(σ × Bool) × Fin n → ℝ≥0) (a:σ × Bool → ℝ≥0) (b:ℝ≥0) :
    SubEqCases (APF.RMA.box (b • ζ E w) (boxSum Finset.univ fun q => a q • ζ E (inrEqPow n q (j q.1+1)))) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  simp only [← h.smul E _ _ d.valE2, ← sumEqSpan2 h d.valE2, ← h.add E _ _ d.valE2]
  exact d.ex.normal E _ d.valE2
include d in
/-- 按定义求cPair的值 -/
private theorem matEqAdd18 (q q':σ × Bool):cPair (ζ E (inrEqPow n q (j q.1+1))) (ζ E (inrEqPow n q' (j q'.1+1))) =
    if q = q' then (j q.1+1)*κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [matEqMin7 h d.valE2 _ _ (d.lt _) (d.lt _)]
  split_ifs with e
  · simp [e]
  · rfl
/-- 把d.srMvP2.ν化为Measure.pi -/
private theorem mes48:d.srMvP2.ν = Measure.pi fun q => gaussianReal 0 ((j q.1+1)*κ).toNNReal := by
  obtain ⟨f, hf, subMemL⟩ := d.univLeAdd
  rw [mes21 d.srMvP2 hf subMemL (fun a => by simpa using d.spanGtAdd2 0 a 0) fun q q' ne => by simp [d.matEqAdd18, ne]]
  simp only [← matEqPow, d.matEqAdd18, ite_true]
/-- 推出d.C.ν=exCastSubmat j κ -/
theorem castGtNeSec:d.C.ν = exCastSubmat j κ := (flat σ).map_measurableEquiv_injective (d.mes48.trans (flatEqMes j κ).symm)
/-- 把fractionSr化为up -/
private theorem singleEqProd3 (β:σ):fractionSr ζ j E (Pi.single β (p^j β)) (Pi.single β 1) 0 = (d.prod5 β (p^j β)).up := by
  rw [d.singleEqProd2, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast]
/-- 用交与并展开阶梯值 -/
theorem single26 (β:σ) (c:ℝ) (F:Set (σ → ℝ)) (hF:MeasurableSet F) :
    (fractionSr ζ j E (Pi.single β (p^j β)) (Pi.single β 1) 0).step c =
      (fractionSr ζ j E (Pi.single β (p^j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (morGt ⁻¹' F) ⊔
        (fractionSr ζ j E (Pi.single β (p^j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (morGt ⁻¹' F)ᶜ := by
  rw [d.singleEqProd3]
  exact stepA16 (d.C.comapSm morGt msMorGt) (d.prod5 β _).topA (fun _ => d.prodCell β _) c F hF
/-- 由isHomA构造addGerm -/
def addGerm (β:σ):W.M.F := isHomA (d.b.logAbs β) (APF.RMA.box ((d.b.X β).ζ (isHomMap (bVec 0) (j β))) ((d.b.X β).ζ (isHomMap (bVec 1) 1)))
/-- 把d.addGerm化为isHomA -/
private theorem isHom10 (β:σ):d.addGerm β = isHomA (d.b.logAbs β) ((d.b.X β).ζ (sr141 p (j β))) :=
  congrArg (isHomA (d.b.logAbs β)) (sr16 (d.b.X β).bGt.toSFSrModules)
/-- 改写证核对matE5的box变换 -/
theorem matE5 (β:σ):(APF.RMA.box ((d.prod5 β 0).up) ((d.prod5 β (p^j β)).up)) = (APF.RMA.box (d.addGerm β) ((d.prod5 β 0).up)) := by
  rw [prodIdentityEqSpan_2P121, prodIdentityEqSpanP121, isHom10, ← FMS.coneE, ← FMS.coneE, zEqSr (d.b.X β).bGt.toSFSrModules]
/-- 用cone4推出L2F.stepCan -/
private theorem isHom42 (β β':σ) {l:ℕ} (hl:l = 0 ∨ l = 1) :
    L2F.stepCan (isHomA (d.b.logAbs β') ((d.b.X β').ζ (isHomMap (bVec l) (j β'+1)))) (isHomA (d.b.logAbs β') ((d.b.X β').ζ (hyp 1 l)))
      (d.addGerm β) := by
  have topA:L2F.IsOpp ((d.b.X β').ζ (isHomMap (bVec l) (j β'+1))) ((d.b.X β').ζ (hyp 1 l)) :=
    (d.b.X β').bGt.toSFSrModules.topA (.inl (smSingleton _ _)) (.inr (filterNeTop 1 l)) (addEqSpan (bVec l:VecPow p (j β')) ▸ isComplSpan 1 l)
  rw [isHom10]
  rcases eq_or_ne β β' with rfl | ne
  · exact cone4 _ _ topA (sr149 (d.b.X β).bGt.toSFSrModules hl)
  · rw [(cone5 _ _ topA).sEqStep, d.b.suppE _ _ _ _ ne (.inl sr167) (.inl (smSingleton _ _)),
      d.b.suppE _ _ _ _ ne (.inl sr167) (.inr (filterNeTop 1 l)), add_zero]
/-- 验证阶梯值满足d.C.MsSetCell -/
theorem stepA10 (β:σ) (a:ℝ):d.C.MsSetCell ((d.addGerm β).step a) :=
  d.cellIff2.comapBdL _ fun β' => ⟨by
    rw [MatMod.MsSetCell, prodIdentityEqSpan_2P121]
    exact d.isHom42 β β' (.inl rfl) a, d.isHom42 β β' (.inr rfl) a⟩
/-- 用和定义cell4 -/
private def cell4 (n:ℕ) (j:σ → ℕ) (β:σ):(σ × Bool) × Fin n → ℝ≥0 :=
  inrEqPow n (β, false) (j β)+inrEqPow n (β, true) 1+inrEqPow n (β, false) (j β+1)
/-- 改写求APF.RMA.box的值 -/
private theorem prodE2 (β:σ):(APF.RMA.box (d.addGerm β) ((d.prod5 β 0).up)) = ζ E (cell4 n j β) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [addGerm, isHomA, FMS.coneE, cell4, h.add E _ _ d.valE2, h.add E _ _ d.valE2, ← d.isHom7 β (j β).le_succ,
    ← d.isHomEqAdd2 β (Nat.zero_le _), ← d.isHom7 β le_rfl, prodIdentityEqSpan_2P121]
/-- 由prodE2推得stepA -/
private theorem stepA (β:σ) (a:ℝ):d.srMvP2.MsSetCell ((ζ E (cell4 n j β)).step a) := fun F hF => by
  obtain ⟨f, -, subMemL⟩ := d.univLeAdd
  rw [← d.prodE2, show (d.prod5 β 0).up = _ from d.srToVal (β, false), ← subMemL]
  exact (d.srMvP2.subMem9 (fun b G hG => d.stepA10 β b _ ((flat σ).measurable hG)) _ 0).2 a F hF
/-- 用和定义single12 -/
private def single12 (j:σ → ℕ) (β:σ):σ × Bool → ℝ :=
  Pi.single (β, false) ((2*j β+1)/(j β+1):ℝ)+Pi.single (β, true) (1/(j β+1):ℝ)
/-- 清分母，把求和化为和 -/
private theorem singleEqAdd5 (β:σ) (x:σ × Bool → ℝ) :
    ∑ q, single12 j β q*x q = x (β, false)+(j β*x (β, false)+x (β, true))/(j β+1) := by
  simp only [single12, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring
include d in
/-- 将cPair化为和 -/
private theorem matEqMin11 (β:σ) (q:σ × Bool) {i:ℕ} (hi:i ≤ n):cPair (ζ E (inrEqPow n q i)) (ζ E (cell4 n j β)) =
    (if q = (β, false) then (min i (j β):ℕ)*κ else 0)+(if q = (β, true) then (min i 1:ℕ)*κ else 0) +
      if q = (β, false) then (min i (j β+1):ℕ)*κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [cell4, mat232 h d.valE2, mat232 h d.valE2, matEqMin7 h d.valE2 _ _ hi (d.lt β).le,
    matEqMin7 h d.valE2 _ _ hi ((Nat.zero_le _).trans_lt (d.lt β)), matEqMin7 h d.valE2 _ _ hi (d.lt β)]
include d in
/-- 清分母，将cPair化为积 -/
private theorem matEqSingle2 (β:σ) (q:σ × Bool) :
    cPair (ζ E (inrEqPow n q (j q.1+1))) (ζ E (cell4 n j β)) = single12 j β q*((j q.1+1)*κ) := by
  rw [d.matEqMin11 β q (d.lt _), single12, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  by_cases h₁:q = (β, false)
  · simp [h₁]
    field_simp
    ring
  · by_cases h₂:q = (β, true)
    · simp [h₂]
      field_simp
    · simp [h₁, h₂]
include d in
/-- 环化简，把幂化为积 -/
private theorem powEqAdd12 (β:σ):radius (ζ E (cell4 n j β))^2 = (4*j β+2)*κ := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [← matEqPow]
  nth_rw 2 [cell4]
  rw [mat232 h d.valE2, mat232 h d.valE2]
  simp only [matE (ζ E (cell4 n j β))]
  rw [d.matEqMin11 β _ (d.lt β).le, d.matEqMin11 β _ ((Nat.zero_le _).trans_lt (d.lt β)), d.matEqMin11 β _ (d.lt β)]
  simp
  ring
/-- 清分母，把求和化为差 -/
private theorem singleEqAdd3 (β:σ) :
    ∑ q, single12 j β q^2*((j q.1+1)*κ) = (4*j β+2)*κ-2*κ*(j β/(j β+1)) := by
  simp only [pow_two, mul_assoc, singleEqAdd5]
  simp [single12]
  field_simp
  ring
/-- 用指数控制秩 -/
theorem cellLeExp (β:σ) (A:Set (srA σ)) (a a' s:ℝ) (hA:MeasurableSet A) (hs:0 ≤ s)
    (h: ∀ ω ∈ A, a ≤ (ω β).1 ∧ (ω β).1+(j β*(ω β).1+(ω β).2)/(j β+1)+s ≤ a+a') :
    rank (d.C.cell A ⊓ (fractionSr ζ j E (Pi.single β (p^j β)) (Pi.single β 1) 0).step a') ≤
      Real.exp (-s^2/(4*κ))*d.C.ν.real A := by
  obtain ⟨f, hf, subMemL⟩ := d.univLeAdd
  obtain ⟨μ, _, fst, measurableSetReal, law⟩ := sumEqReal d.srMvP2 hf subMemL (d.stepA β) (d.spanGtAdd2 _)
  have pos := d.ex.pos
  have back:flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have hA' := (flat σ).symm.measurable hA
  have mvPolyEqEval:0 ≤ (j β:ℝ)/(j β+1) ∧ (j β:ℝ)/(j β+1) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have inside:d.C.cell A ⊓ (d.prod5 β (p^j β)).up.step a' ≤ d.C.cell A ⊓ (ζ E (cell4 n j β)).step (a+a') := by
    have low:d.C.cell A ≤ (d.prod5 β 0).up.step a := by
      rw [← d.cellIff2.hCellEqProd]
      exact d.C.cellBd hA (measurableSet_le measurable_const (by fun_prop)) (.of_forall fun ω hω => (h ω hω).1)
    rw [← d.prodE2, ← d.matE5]
    exact le_inf inf_le_left ((inf_le_inf_right _ low).trans (L2F.stepBd3 _ _ a a'))
  have tail := realLeExp μ (v := fun q => (j q.1+1)*κ) (r := single12 j β) (N := (4*j β+2)*κ) (w := 2*κ)
    (fun q => by positivity) (by rw [singleEqAdd3]; nlinarith [mvPolyEqEval.1]) (by positivity)
    (by rw [singleEqAdd3]; nlinarith [mvPolyEqEval.2])
    (fun c b => by simpa only [d.matEqAdd18, d.matEqSingle2, d.powEqAdd12, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← pow_two] using law c b)
    hA' hs (a := a+a') fun x hx => by rw [singleEqAdd5]; exact (h _ hx).2
  rw [measurableSetReal _ _ hA', fst, show d.srMvP2.ν = d.C.ν.map (flat σ) from rfl, map_measureReal_apply (flat σ).measurable hA',
    show d.srMvP2.cell _ = d.C.cell (flat σ ⁻¹' _) from rfl, back, show 2*(2*κ) = 4*κ by ring] at tail
  rw [d.singleEqProd3]
  exact (RLat.strictMonotoneLe inside).trans tail
/-- 由C和law构造midMem -/
def midMem:MatZeroLocus p W.M j κ where
  C := d.C
  law := d.castGtNeSec
  Y z s t := (fractionSr ζ j E z s t).step
  one7 := d.stepEqCell
  fix z _ _ c h := congrArg (fun x:W.M.F => x.step c) (d.evalEqU z h)
  move := d.move
  single26 := d.single26
  meet := d.cellLeExp
end CardSubMemH
end APF.PPM.WittGeo
end
end

/- P.M53904 -/
section
namespace Arithmetic.ChartPoly
/-- 取szFac为2^(l-3) -/
def szFac (l:ℕ):ℕ := 2^(l-3)
/-- 用积定义szDepth -/
def szDepth (l:ℕ):ℕ := (16*l+34)*(szFac l+1)^2
/-- 由WittVan.fac5构造facDepth -/
def facDepth (l:ℕ):ℕ := WittVan.fac5 2 (szFac l) (szDepth l)
end Arithmetic.ChartPoly
open MvPolynomial
noncomputable section
namespace Arithmetic.ChartPoly
open APF.PPM.WCP
section Defs
variable (p:ℕ) [Fact p.Prime] (K:Type) [Field K] (m:ℕ)
/-- 由ev构造arEval -/
def arEval (B':Matrix (Fin 2) (Fin 2) (WittVector p K)):psIdl K (depA 2 (m+1)) →ₐ[K] psIdl K (depA 2 (m+1)) :=
  ev K _ (WVD.arActA B' (aevalId p (depA 2 (m+1)) K))
/-- 由ev构造chartA -/
def chartA (e:ℕ):psIdl K (depA 2 (m+1)) →ₐ[K] psIdl K (depA 2 (m+1)) :=
  ev K _ ![WittVector.teichmuller p ((aevalId p (depA 2 (m+1)) K 0).coeff 0) *
      WVD.wittVec7 p (aevalId p (depA 2 (m+1)) K 0).coeff^e, aevalId p (depA 2 (m+1)) K 1]
/-- 用向量定义suppMat -/
def suppMat (e:ℕ):Pt p (Fin 2) (psIdl K (depA 3 (m+1))) :=
  ![aevalId p (depA 3 (m+1)) K 1^e*aevalId p (depA 3 (m+1)) K 2, aevalId p (depA 3 (m+1)) K 0]
/-- 用积控制g+domDeg p a 0 -/
def ChartSupp (e g:ℕ) (Q:psIdl K (depA 2 (m+1))):Prop :=
  ∀ a ∈ (chartA p K m e Q).support, g+domDeg p a 0 ≤ (e+1)*a ⟨(0, 0), Nat.succ_pos m⟩
end Defs
/-- 用权重定义finsuppWt5 -/
def finsuppWt5 (p m:ℕ) (a:ProjH (depA 2 (m+1))):ℕ :=
  Finsupp.weight (fun v:inrE (depA 2 (m+1)) => v.1.2*p^v.1.2) a
/-- 验证和满足domDeg -/
def PrP98:Prop := ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] [CharP K p] (m:ℕ) (B':Matrix (Fin 2) (Fin 2) (WittVector p K))
  (a:ProjH (depA 2 (m+1))), ∀ b ∈ (arEval p K m B' (monomial a 1)).support,
    domDeg p b 0+domDeg p b 1 = domDeg p a 0+domDeg p a 1 ∧ finsuppWt5 p m b ≤ finsuppWt5 p m a
/-- 定义PrP97 -/
def PrP97:Prop := ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] [CharP K p] (m:ℕ) (e:ℕ) (a:ProjH (depA 2 (m+1))),
  (∀ b ∈ (chartA p K m e (monomial a 1)).support, b ⟨(0, 0), Nat.succ_pos m⟩ = domDeg p a 0 ∧ domDeg p b 1 = domDeg p a 1 ∧
    finsuppWt5 p m b ≤ finsuppWt5 p m a) ∧ ChartSupp p K m 1 0 (monomial a 1)
/-- 要求存在P满足有界条件 -/
def PrP141:Prop := ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] [CharP K p] (m:ℕ) (q D i N:ℕ) (T:ℝ)
  (B':Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K)), 2 ≤ q → 0 < T → 1 ≤ m → 1 ≤ i → ParTest q m D i N T →
  ∃ P:psIdl K (depA 2 (m+1)), P ≠ 0 ∧ P ∈ smDep2 p _ K 1 N ∧ ∀ v, arEval p K m (B' v) P ∈ smDep3 p _ K (valLtOne2 {0}) (D+i) ∧
    ∀ e, 1 ≤ e → ChartSupp p K m e ((e-1)*(D*p^m)) (arEval p K m (B' v) P)
/-- 要求X (succPos m)^g整除ev -/
def PrP126:Prop := ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] [CharP K p] (m:ℕ) (e g:ℕ) (Q:psIdl K (depA 2 (m+1))),
  ¬ p ∣ e → ChartSupp p K m e g Q → X (succPos m)^g ∣ ev K _ (suppMat p K m e) Q
/-- 要求X (succPos m)^g整除积 -/
def PrP78:Prop := ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] [CharP K p] (m:ℕ) (B B':Matrix (Fin 2) (Fin 2) (WittVector p K))
  (e g:ℕ) (P:psIdl K (depA 2 (m+1))) (I:ProjH (depA 2 (m+1))), B'*B = 1 →
  X (succPos m)^g ∣ ev K _ (WVD.arActA B' (suppMat p K m e)) P →
  X (succPos m)^g ∣ X (succPos m)^((e+m)*(domDeg p I 0+domDeg p I 1))*ev K _ (WVD.arActA B' (suppMat p K m e)) (D p K I P)
/-- 要求存在P满足各项条件 -/
def PrP6:Prop := ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] [CharP K p] (m:ℕ) (D i N:ℕ) (T:ℝ), 0 < T → 1 ≤ m →
  1 ≤ i → ParTest 3 m D i N T → ∃ P:psIdl K (depA 2 (m+1)), P ≠ 0 ∧ P ∈ smDep2 p _ K 1 N ∧
    (∀ j:Fin 2, P ∈ smDep p _ K (valLtOne2 {j}) (N-D-i)) ∧
    ∀ (v:Fin 3) (e:ℕ), ¬ p ∣ e → P ∈ sm122 p K m v e ((e-1)*D)
/-- 验证辅助二元型的PrP141 -/
def Log9:Prop := MatVal2 → PrP98 → PrP97 → PrP141
/-- 要求PrP141→PrP126→PrP78→PrP6 -/
def LogH8:Prop := PrP141 → PrP126 → PrP78 → PrP6
/-- 要求MvPMonic 4 szFac facDepth -/
def FacMonic3:Prop := Log15 → PrP6 → WittVan.MvPIsHom → MvPMonic 4 szFac facDepth
/-- 构造PrP6所需见证 -/
theorem detRem (mean:DisjointHarmonic) (tail:MatVal) (pole:ArCard2) (count:ArCard)
    (logBd:Log15) (frame:PrP98) (chartA:PrP97) (ex:Log9) (suppMat:PrP126)
    (deriv:PrP78) (aux:LogH8) (cert:FacMonic3) :
    PrP6 ∧ (WittVan.MvPIsHom → MvPMonic 4 szFac facDepth) :=
  have h := aux (ex (count mean (pole tail)) frame chartA) suppMat deriv
  ⟨h, cert logBd h⟩
end Arithmetic.ChartPoly
end
end

/- P.M66244 -/
section
open MvPolynomial
noncomputable section
namespace Arithmetic.ChartPoly
open APF.PPM.WCP
namespace PrP141
variable {m:ℕ}
/-- 以(l为首项构造coordA -/
def coordA (l:Fin 2) (j:Fin (m+1)):inrE (depA 2 (m+1)) := ⟨(l, j), j.2⟩
/-- 取coord15为b (coordA l j) -/
def coord15 (b:ProjH (depA 2 (m+1))) (l:Fin 2) (j:Fin (m+1)):ℕ := b (coordA l j)
/-- 把函数写成有限支撑形式 -/
def finsuppFin15 (c:ℕ) (α:Fin m → ℕ) (c':ℕ) (α':Fin m → ℕ):ProjH (depA 2 (m+1)) :=
  Finsupp.equivFunOnFinite.symm fun v =>
    (![(Fin.cons c α:Fin (m+1) → ℕ), (Fin.cons c' α':Fin (m+1) → ℕ)] v.1.1) ⟨v.1.2, v.2⟩
/-- 将coord15值化为Fin.cons c α -/
theorem coordEqCons (c:ℕ) (α:Fin m → ℕ) (c':ℕ) (α':Fin m → ℕ) :
    coord15 (finsuppFin15 c α c' α') 0 = Fin.cons c α := rfl
/-- 按定义，把coord15化为Fin.cons -/
theorem coordEqCons2 (c:ℕ) (α:Fin m → ℕ) (c':ℕ) (α':Fin m → ℕ) :
    coord15 (finsuppFin15 c α c' α') 1 = Fin.cons c' α' := rfl
/-- 按定义求coord15的值 -/
theorem coordEqPos (b:ProjH (depA 2 (m+1))) :
    coord15 b 0 0 = b ⟨(0, 0), Nat.succ_pos m⟩ := rfl
/-- 用外延性得b=b' -/
theorem bE27 {b b':ProjH (depA 2 (m+1))} (h: ∀ l, coord15 b l = coord15 b' l) :
    b = b' := by
  ext ⟨⟨l, j⟩, hj⟩
  exact congrFun (h l) ⟨j, hj⟩
/-- 分类，把b化为finsuppFin15 -/
theorem bEqCoord (b:ProjH (depA 2 (m+1))) :
    b = finsuppFin15 (coord15 b 0 0) (Fin.tail (coord15 b 0))
      (coord15 b 1 0) (Fin.tail (coord15 b 1)) := by
  refine bE27 fun l => ?_
  fin_cases l
  · exact (Fin.cons_self_tail (coord15 b 0)).symm
  · exact (Fin.cons_self_tail (coord15 b 1)).symm
/-- 将finsuppFin15值化为b -/
theorem tailEqB (b:ProjH (depA 2 (m+1))) {c c':ℕ} (hc:c = coord15 b 0 0)
    (hc':c' = coord15 b 1 0) :
    finsuppFin15 c (Fin.tail (coord15 b 0)) c' (Fin.tail (coord15 b 1)) = b := by
  subst hc hc'
  exact (bEqCoord b).symm
/-- 将权重展开为二重和 -/
theorem expEqIci {M:Type*} [AddCommMonoid M] (w:inrE (depA 2 (m+1)) → M)
    (b:ProjH (depA 2 (m+1))) :
    Finsupp.weight w b = ∑ l:Fin 2, ∑ j:Fin (m+1), coord15 b l j • w (coordA l j) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl
/-- 将domDeg p b l展开为有限和 -/
theorem coord12 (p:ℕ) (b:ProjH (depA 2 (m+1))) (l:Fin 2) :
    domDeg p b l = ∑ j:Fin (m+1), coord15 b l j*p^(j:ℕ) := by
  rw [domDeg, expEqIci]
  fin_cases l <;> simp [coordA]
/-- 将domDeg化为和 -/
theorem tailE (p:ℕ) (b:ProjH (depA 2 (m+1))) (l:Fin 2) :
    domDeg p b l = coord15 b l 0+logLeRk3 p (Fin.tail (coord15 b l)) := by
  rw [coord12, Fin.sum_univ_succ, logLeRk3]
  simp [Fin.tail, mul_comm]
/-- 验证和满足domDeg -/
theorem add590 (p:ℕ) (c:ℕ) (α:Fin m → ℕ) (c':ℕ) (α':Fin m → ℕ) :
    domDeg p (finsuppFin15 c α c' α') 0 = c+logLeRk3 p α ∧
      domDeg p (finsuppFin15 c α c' α') 1 = c'+logLeRk3 p α' := by
  refine ⟨?_, ?_⟩ <;>
    simp only [tailE, coordEqCons, coordEqCons2, Fin.cons_zero,
      Fin.tail_cons]
/-- 将finsuppWt5化为和 -/
theorem finsuppEqVal (p:ℕ) (b:ProjH (depA 2 (m+1))) :
    finsuppWt5 p m b = val5 p (Fin.tail (coord15 b 0))+val5 p (Fin.tail (coord15 b 1)) := by
  rw [finsuppWt5, expEqIci, Fin.sum_univ_two, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [val5, Fin.tail, coordA, mul_comm]
/-- 将finsuppWt5化为和 -/
theorem finsuppEqVal2 (p:ℕ) (c:ℕ) (α:Fin m → ℕ) (c':ℕ) (α':Fin m → ℕ) :
    finsuppWt5 p m (finsuppFin15 c α c' α') = val5 p α+val5 p α' := by
  rw [finsuppEqVal, coordEqCons, coordEqCons2, Fin.tail_cons,
    Fin.tail_cons]
/-- 清分母，将idlEqP化为商 -/
theorem finsupp4 (p:ℕ) (hp:p ≠ 0) (ω:Fin 2 → ℝ) (b:ProjH (depA 2 (m+1))) :
    idlEqP p ω b = (ω 0*domDeg p b 0+ω 1*domDeg p b 1)/(p:ℝ)^m := by
  have hp':(p:ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rw [idlEqP, expEqIci, coord12, coord12, Fin.sum_univ_two]
  simp only [natBd, depA, coordA, nsmul_eq_mul]
  push_cast
  rw [add_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> field_simp <;> ring
/-- 化简得polyA4+(e0+2)*(matA+s)<u -/
theorem polyLtU {polyA4 matA c s u e0:ℕ} (hcs:c = polyA4+matA+s)
    (h:(e0+2+1)*c < (e0+2-1)*polyA4+(c+u)):polyA4+(e0+2)*(matA+s) < u := by
  subst hcs
  simp only [Nat.add_succ_sub_one] at h
  nlinarith
section Linear
variable {K:Type} [Field K] {ι:Type} {dep:ι → ℕ}
/-- 推出monomial a t=t•monomial a 1 -/
private theorem monomial62 (a:ProjH dep) (t:K):monomial a t = t • monomial a 1 := by
  rw [smul_monomial, smul_eq_mul, mul_one]
/-- 逐项，把系数化为积 -/
theorem sum425 {A:Type*} (f:psIdl K dep →ₗ[K] psIdl K dep) (u:A →₀ K) (g:A → ProjH dep)
    (b:ProjH dep) :
    (f (u.sum fun a t => monomial (g a) t)).coeff b =
      u.sum fun a t => t*(f (monomial (g a) 1)).coeff b := by
  simp only [Finsupp.sum, map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [monomial62, map_smul, coeff_smul, smul_eq_mul]
/-- 选取a满足归属条件 -/
theorem bMonomial (f:psIdl K dep →ₗ[K] psIdl K dep) (Q:psIdl K dep) {b:ProjH dep}
    (hb:b ∈ (f Q).support): ∃ a ∈ Q.support, b ∈ (f (monomial a 1)).support := by
  rw [mem_support_iff, Q.as_sum, map_sum, coeff_sum] at hb
  obtain ⟨a, ha, hNeA⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [monomial62, map_smul, coeff_smul, smul_eq_mul] at hNeA
  exact ⟨a, ha, mem_support_iff.2 (right_ne_zero_of_mul hNeA)⟩
end Linear
/-- 由finsuppFin15构造dep117 -/
private def dep117 (p N:ℕ) (x:ℕ × (Fin m → ℕ) × (Fin m → ℕ)):ProjH (depA 2 (m+1)) :=
  finsuppFin15 x.1 x.2.1 (N*p^m-x.1-logLeRk3 p x.2.1-logLeRk3 p x.2.2) x.2.2
/-- 由finsuppFin15构造dep111 -/
private def dep111 (p D i N:ℕ) (x:(ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ)) :
    ProjH (depA 2 (m+1)) :=
  finsuppFin15 (D*p^m+i*p^m+x.1.2) x.2.1
    (N*p^m-(D*p^m+i*p^m+x.1.2)-logLeRk3 p x.2.2) x.2.2
/-- 按左右分支定义exLogCard -/
private def exLogCard (p m D i:ℕ) {q:ℕ} (c:Fin q × (SmH p m D i ⊕ ArCarrier p m D i)):ℕ :=
  Sum.elim (fun x => val5 p x.1.2.1+val5 p x.1.2.2) (fun x => val5 p x.1.2.1+val5 p x.1.2.2)
    c.2
/-- 按左右分支定义elimMonomial -/
private def elimMonomial (p:ℕ) [Fact p.Prime] (K:Type) [Field K] (m D i N:ℕ) {q:ℕ}
    (B':Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K))
    (c:Fin q × (SmH p m D i ⊕ ArCarrier p m D i)) (a:PlaceCarrier p m N):K :=
  Sum.elim
    (fun x => (arEval p K m (B' c.1) (monomial (dep117 p N a.1) 1)).coeff (dep117 p N x.1))
    (fun x => (chartA p K m (x.1.1.1+2) (arEval p K m (B' c.1)
      (monomial (dep117 p N a.1) 1))).coeff (dep111 p D i N x.1)) c.2
/-- 由tsum_prod'推得matLtCarrier -/
private theorem matLtCarrier (hcountA:MatVal2) {p m q D i N:ℕ} {T:ℝ} (hp:2 ≤ p)
    (hq:2 ≤ q) (hT:0 < T) (hm:1 ≤ m) (hi:1 ≤ i) (hAddLeFoldl:ParTest q m D i N T) :
    ∑' c:Fin q × (SmH p m D i ⊕ ArCarrier p m D i), mat3 p m T^exLogCard p m D i c <
      ∑' a:PlaceCarrier p m N, mat3 p m T^(val5 p a.1.2.1+val5 p a.1.2.2) := by
  refine lt_of_eq_of_lt ?_ (hcountA q p m D i N T hq hp hT hm hi hAddLeFoldl)
  rw [tsum_prod', tsum_congr fun _ => Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  simp only [exLogCard, Sum.elim_inl, Sum.elim_inr, tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
/-- 用和控制exLogCard -/
private theorem valIdBd12 (hframe:PrP98) (hchart:PrP97) {p:ℕ}
    [Fact p.Prime] {K:Type} [Field K] [CharP K p] {D i N q:ℕ}
    (B':Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K))
    (c:Fin q × (SmH p m D i ⊕ ArCarrier p m D i)) (a:PlaceCarrier p m N)
    (h:elimMonomial p K m D i N B' c a ≠ 0) :
    exLogCard p m D i c ≤ val5 p a.1.2.1+val5 p a.1.2.2 := by
  obtain ⟨v, x | x⟩ := c
  · have hx := (hframe p K m (B' v) _ _ (mem_support_iff.2 h)).2
    simpa only [exLogCard, Sum.elim_inl, dep117, finsuppEqVal2] using hx
  · obtain ⟨b, hb, hx⟩ :=
      bMonomial (chartA p K m (x.1.1.1+2)).toLinearMap _ (mem_support_iff.2 h)
    have hx' := ((hchart p K m (x.1.1.1+2) b).1 _ hx).2.2.trans (hframe p K m (B' v) _ b hb).2
    simpa only [exLogCard, Sum.elim_inr, dep117, dep111, finsuppEqVal2] using hx'
section Poly
variable {K:Type} [Field K] {p N:ℕ}
/-- 用和定义mvP349 -/
private def mvP349 (p N:ℕ) (u:PlaceCarrier p m N →₀ K):psIdl K (depA 2 (m+1)) :=
  u.sum fun a t => monomial (dep117 p N a.1) t
/-- 用外延性证函数为单射 -/
private theorem injGt34 :
    Function.Injective fun a:PlaceCarrier p m N => dep117 p N a.1 := by
  intro a a' h
  have h0 := congrArg (fun b => coord15 b 0) h
  have h1 := congrArg (fun b => coord15 b 1) h
  simp only [dep117, coordEqCons, coordEqCons2, Fin.cons_inj]
    at h0 h1
  exact Subtype.ext (Prod.ext h0.1 (Prod.ext h0.2 h1.2))
/-- 把系数化为u a -/
private theorem mvP321 (u:PlaceCarrier p m N →₀ K) (a:PlaceCarrier p m N) :
    (mvP349 p N u).coeff (dep117 p N a.1) = u a := by
  rw [mvP349, Finsupp.sum, coeff_sum, Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · exact fun a' _ hNeA => by simp [coeff_monomial, injGt34.ne hNeA]
  · exact fun ha => by simp [Finsupp.notMem_support_iff.1 ha]
/-- 化简证mvP349 p N u非零 -/
private theorem mvPNeZero54 {u:PlaceCarrier p m N →₀ K} (hu:u ≠ 0):mvP349 p N u ≠ 0 := by
  obtain ⟨a, ha⟩: ∃ a, u a ≠ 0 := by simpa using DFunLike.ne_iff.1 hu
  intro h
  exact ha (by simpa [h] using (mvP321 u a).symm)
/-- 推出domDeg p b 0+domDeg p b 1=N*p^m -/
private theorem addEqPow62 {u:PlaceCarrier p m N →₀ K} {b:ProjH (depA 2 (m+1))}
    (hb:b ∈ (mvP349 p N u).support):domDeg p b 0+domDeg p b 1 = N*p^m := by
  rw [mem_support_iff, mvP349, Finsupp.sum, coeff_sum] at hb
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  obtain rfl:dep117 p N a.1 = b := by
    by_contra hNeA
    exact ha (by simp [coeff_monomial, hNeA])
  obtain ⟨h0, h1⟩ := add590 p a.1.1 a.1.2.1
    (N*p^m-a.1.1-logLeRk3 p a.1.2.1-logLeRk3 p a.1.2.2) a.1.2.2
  rw [dep117, h0, h1]
  have := a.2
  omega
end Poly
section Bounds
variable {K:Type} [Field K] {p D i N:ℕ} {Q:psIdl K (depA 2 (m+1))}
/-- 转换数域证Q属于smDep2 -/
private theorem qDep20 [Fact p.Prime]
    (hiso: ∀ b ∈ Q.support, domDeg p b 0+domDeg p b 1 = N*p^m):Q ∈ smDep2 p _ K 1 N := by
  have hp:p ≠ 0 := (Fact.out:p.Prime).ne_zero
  refine depIffSupp2.2 fun b hb => ?_
  have h:(domDeg p b 0:ℝ)+domDeg p b 1 = N*(p:ℝ)^m := by exact_mod_cast hiso b hb
  have hp':(p:ℝ)^m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  rw [finsupp4 p hp, Pi.one_apply, Pi.one_apply, one_mul, one_mul, h, mul_div_cancel_right₀ _ hp']
/-- 反证得(D+i)*p^m≤domDeg p b 0 -/
private theorem powBd1270 (hiso: ∀ b ∈ Q.support, domDeg p b 0+domDeg p b 1 = N*p^m)
    (hlowAux: ∀ x:SmH p m D i, Q.coeff (dep117 p N x.1) = 0) :
    ∀ b ∈ Q.support, (D+i)*p^m ≤ domDeg p b 0 := by
  intro b hb
  by_contra hlt
  push Not at hlt
  have hbt := hiso b hb
  rw [tailE] at hlt
  have h0 := hlowAux ⟨(coord15 b 0 0, Fin.tail (coord15 b 0), Fin.tail (coord15 b 1)), hlt⟩
  have hc':N*p^m-coord15 b 0 0-logLeRk3 p (Fin.tail (coord15 b 0)) -
      logLeRk3 p (Fin.tail (coord15 b 1)) = coord15 b 1 0 := by
    rw [tailE, tailE] at hbt
    omega
  rw [dep117, tailEqB b rfl hc'] at h0
  exact (mem_support_iff.1 hb) h0
/-- 转换数域证Q属于smDep3 -/
private theorem qDep22 [Fact p.Prime]
    (hlowAux: ∀ b ∈ Q.support, (D+i)*p^m ≤ domDeg p b 0):Q ∈ smDep3 p _ K (valLtOne2 {0}) (D+i) := by
  have hp:p.Prime := Fact.out
  refine depIffSupp3.2 fun b hb => ?_
  rw [finsupp4 p hp.ne_zero, le_div_iff₀ (pow_pos (Nat.cast_pos.2 hp.pos) m)]
  simp only [valLtOne2, Fin.isValue, Finset.mem_singleton, ↓reduceIte, one_mul, one_ne_zero, zero_mul,
    (add_zero)]
  exact_mod_cast hlowAux b hb
/-- 用hlowAux推出ChartSupp -/
private theorem hbChart (hchart:PrP97) [Fact p.Prime] [CharP K p]
    (hiso: ∀ b ∈ Q.support, domDeg p b 0+domDeg p b 1 = N*p^m)
    (hlowAux: ∀ b ∈ Q.support, (D+i)*p^m ≤ domDeg p b 0)
    (valuationWithZero_4: ∀ x:ArCarrier p m D i, (chartA p K m (x.1.1.1+2) Q).coeff (dep111 p D i N x.1) = 0)
    {e:ℕ} (he:1 ≤ e):ChartSupp p K m e ((e-1)*(D*p^m)) Q := by
  intro b hb
  obtain ⟨a, ha, hb'⟩ := bMonomial (chartA p K m e).toLinearMap _ hb
  obtain ⟨hc, h1, -⟩ := (hchart p K m e a).1 b hb'
  rcases Nat.lt_or_ge e 2 with he2Aux | he2Aux
  · obtain rfl:e = 1 := by omega
    simpa using (hchart p K m 1 a).2 b hb'
  · obtain ⟨e0, rfl⟩: ∃ e0, e = e0+2 := ⟨e-2, by omega⟩
    have hlo:D*p^m+i*p^m ≤ domDeg p a 0 := by
      rw [← add_mul]
      exact hlowAux a ha
    have hia := hiso a ha
    rw [← coordEqPos] at hc ⊢
    obtain ⟨s, hs⟩: ∃ s, coord15 b 0 0 = D*p^m+i*p^m+s :=
      ⟨domDeg p a 0-(D*p^m+i*p^m), by rw [hc]; omega⟩
    by_contra hlt
    push Not at hlt
    rw [tailE p b 0] at hlt
    have h0 := valuationWithZero_4 ⟨((e0, s), Fin.tail (coord15 b 0), Fin.tail (coord15 b 1)), polyLtU hs hlt⟩
    have hb1 := tailE p b 1
    have hc':N*p^m-(D*p^m+i*p^m+s)-logLeRk3 p (Fin.tail (coord15 b 1)) =
        coord15 b 1 0 := by
      omega
    rw [dep111, tailEqB b hs.symm hc'] at h0
    exact (mem_support_iff.1 hb) h0
end Bounds
end PrP141
open PrP141
/-- 用addEqPow62推出PrP141 -/
theorem countFrame:Log9 := by
  intro hcountA hframe hchart p _ K _ _ m q D i N T B' hq hT hm hi hAddLeFoldl
  have hp:p.Prime := Fact.out
  obtain ⟨u, hu0, hu⟩ := WVD.actEqY (k := K)
    (fun a:PlaceCarrier p m N => val5 p a.1.2.1+val5 p a.1.2.2) (exLogCard p m D i)
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)) (matLtOne hp.two_le hT)
    (matLtCarrier hcountA hp.two_le hq hT hm hi hAddLeFoldl) (elimMonomial p K m D i N B')
    (valIdBd12 hframe hchart B')
  have hiso: ∀ v, ∀ b ∈ (arEval p K m (B' v) (mvP349 p N u)).support,
      domDeg p b 0+domDeg p b 1 = N*p^m := by
    intro v b hb
    obtain ⟨a, ha, hb⟩ := bMonomial (arEval p K m (B' v)).toLinearMap _ hb
    rw [(hframe p K m (B' v) a b hb).1]
    exact addEqPow62 ha
  have hlowAux v := powBd1270 (hiso v) fun x =>
    (sum425 (arEval p K m (B' v)).toLinearMap u _ _).trans (hu (v, .inl x))
  refine ⟨mvP349 p N u, mvPNeZero54 hu0,
    qDep20 fun b => addEqPow62,
    fun v => ⟨qDep22 (hlowAux v), fun e he => ?_⟩⟩
  refine hbChart hchart (hiso v) (hlowAux v) (fun x => ?_) he
  exact (sum425 ((chartA p K m (x.1.1.1+2)).comp (arEval p K m (B' v))).toLinearMap u _
    _).trans (hu (v, .inr x))
end Arithmetic.ChartPoly
end
end

/- P.M55483 -/
section
open MvPolynomial
namespace Arithmetic.ChartPoly
open APF.PPM.WCP
variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K] {m:ℕ}
/-- 推出P∈sm122 p K m v e g' -/
private theorem pMemSm11 {P:psIdl K (depA 2 (m+1))} {v:Fin 3} {e:ℕ} {g g':ℝ}
    (hP:P ∈ sm122 p K m v e g) (hg:g' ≤ g):P ∈ sm122 p K m v e g' :=
  smIffSig.2 fun I => (mem_restrictSupport_iff _).2 fun _ ha =>
    (sub_le_sub_right hg _).trans ((mem_restrictSupport_iff _).1 (smIffSig.1 hP I) ha)
/-- 推出P∈sm122 p K m v e g -/
private theorem pMemSm9 (P:psIdl K (depA 2 (m+1))) {v:Fin 3} {e:ℕ} {g:ℝ}
    (hg:g ≤ 0):P ∈ sm122 p K m v e g :=
  smIffSig.2 fun I => (mem_restrictSupport_iff _).2 fun _ _ =>
    (sub_nonpos.2 (hg.trans (mul_nonneg (by positivity)
      (degNonneg (fun _ => zero_le_one) I)))).trans (by positivity)
omit [Fact (Nat.Prime p)] in
/-- 化简证psIdl属于smDep -/
private theorem depMem15 {ω:Fin 2 → ℝ} {γ:ℝ} (hγ:0 ≤ γ) :
    (1:psIdl K (depA 2 (m+1))) ∈ smDep p _ K ω γ := by
  refine depIffSupp.2 fun a ha => ?_
  rw [support_one, Finset.mem_singleton] at ha
  subst ha
  simpa [idlEqP] using hγ
/-- 多项式估算核对l条件 -/
private theorem oneNeZeroIsOne2 {l:ℕ} (hl:l < 3) (k:ℕ) :
    modularCard.IsDomIsUnit 4 l k (facDepth l) := by
  intro p _ K _ _ _ r _ _
  refine ⟨1, 0, one_ne_zero, isHomogeneous_one _ _, Nat.zero_le _, ?_⟩
  rw [map_one]
  refine Submodule.subset_span ⟨1, pMemSm.2 ⟨fun i => depMem15 (by positivity),
    fun v e he _ => pMemSm9 _ ?_⟩, 1, depMem15 (by simp), (mul_one 1).symm⟩
  have hl':(l:ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hl
  have heAux:(1:ℝ) ≤ e := by exact_mod_cast he
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  push_cast
  nlinarith
/-- 分类得MvPMonic 4 szFac facDepth -/
theorem monicInl:FacMonic3 := by
  intro logBd aux elim l
  by_cases hl:l < 3
  · exact oneNeZeroIsOne2 hl _
  obtain ⟨h, rfl⟩: ∃ h, l = h+3 := ⟨l-3, by omega⟩
  have pr24:szFac (h+3) = 2^h := by simp [szFac]
  intro p _ K _ _ _ r hr hκ
  unfold facDepth at hκ
  rw [pr24] at hκ ⊢
  generalize ht:2*(2^h+1)^2 = t
  have hpowA:1 ≤ 2^h := Nat.one_le_two_pow
  have hAuxL:5 ≤ t := by rw [← ht]; nlinarith
  have hAddLeFoldl := logBd h t hAuxL
  have evalEqNatDegree:(0:ℝ) < 4*t/Real.log 2 := by
    have:(0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    exact div_pos (by positivity) (Real.log_pos one_lt_two)
  obtain ⟨P, hP0, hPN, hPdeg, hPinfEqMax⟩ := aux p K (2^h) _ _ _ _ evalEqNatDegree hpowA (by omega) hAddLeFoldl
  have hN:8*t*(h+3)+17*t = szDepth (h+3) := by
    rw [szDepth, pr24, ← ht]; ring
  rw [hN] at hPN
  obtain ⟨f, δ, rEqZero, hf, hδ, hideal_2⟩ := elim p K 2 (2^h) (szDepth (h+3)) P _
    (Nat.succ_le_of_lt (by unfold szDepth; positivity)) hκ hP0 hPN le_rfl
  refine ⟨f, δ, rEqZero, hf, hδ, Submodule.span_mono ?_
    (rMemSm hPN (grpDep (fun _ => Nat.succ_pos _) hf) hideal_2)⟩
  rintro _ ⟨I, memRestrictSupportIff_2, A, hA, rfl⟩
  refine ⟨_, pMemSm.2 ⟨fun j => ?_, fun v e he torsionPoints_2 => ?_⟩, A, hA, rfl⟩
  ·
    have valSr116 := depMem I (hPdeg j)
    have hI0:0 ≤ idlEqP p (valLtOne2 {j}) I :=
      degNonneg (fun l => by unfold valLtOne2; split_ifs <;> norm_num) I
    refine depIffSupp.2 fun a ha => (depIffSupp.1 valSr116 a ha).trans ?_
    have hsub:((8*t*(h+3)+17*t:ℕ):ℝ)-((4*t*(h+3):ℕ):ℝ)-(t:ℝ) =
        ((8*(2^h+1)^2:ℕ):ℝ)*(((h+3:ℕ):ℝ)+((4:ℕ):ℝ)) := by
      subst ht; push_cast; ring
    linarith
  · have hp: ¬ p ∣ e := Nat.not_dvd_of_pos_of_lt he (torsionPoints_2.trans_lt hr)
    refine pMemSm11 (smMem31 (hPinfEqMax v e hp) I) ?_
    have hD:((4*t*(h+3):ℕ):ℝ) =
        ((8*(2^h+1)^2:ℕ):ℝ)*((h+3:ℕ):ℝ) := by
      subst ht; push_cast; ring
    have hderivPowAt:((8*(2^h+1)^2:ℕ):ℝ) = 8*(((2^h:ℕ):ℝ)+1)^2 := by
      push_cast; ring
    have hx:(1:ℝ) ≤ ((2^h:ℕ):ℝ) := by exact_mod_cast hpowA
    have hI0:0 ≤ idlEqP p 1 I := degNonneg (fun _ => zero_le_one) I
    have hBy12:idlEqP p 1 I ≤ 4*((2^h:ℕ):ℝ)+3 := by
      push_cast at memRestrictSupportIff_2 ⊢
      linarith
    have heAux:(1:ℝ) ≤ e := by exact_mod_cast he
    rw [hD, hderivPowAt, Nat.cast_ofNat]
    set x:ℝ := ((2^h:ℕ):ℝ)
    have hPowLeJ_5:((e:ℝ)+x+1)*idlEqP p 1 I ≤ ((e:ℝ)*(x+2))*(4*(x+1)) :=
      mul_le_mul (by nlinarith) (by linarith) hI0 (by positivity)
    have hrestA:0 ≤ (e:ℝ)*((x+1)*(7*x+6)) := by positivity
    linarith
end Arithmetic.ChartPoly
end

/- P.M09440 -/
section
open MvPolynomial APF.PPM.WCP
namespace Arithmetic.ChartPoly
/-- 将Finsupp.weight化为积 -/
theorem finsupp42 {σ:Type*} (s:ℤ) (w:σ → ℕ) (a:σ →₀ ℕ) :
    Finsupp.weight (fun v => s*(w v:ℤ)) a = s*Finsupp.weight w a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
/-- 逐项，把和化为权重 -/
theorem add237 (p:ℕ) {m:ℕ} (b:ProjH (depA 2 (m+1))) :
    domDeg p b 0+domDeg p b 1 = XNeZeroWt.wt p b := by
  simp only [domDeg, XNeZeroWt.wt, Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_add_distrib,
    ← smul_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rcases Fin.exists_fin_two.mp ⟨v.1.1, rfl⟩ with h | h <;> simp [h]
variable {p:ℕ} {K:Type} [Field K] {m:ℕ}
/-- 用Finsupp.weight控制权重 -/
theorem finsuppBd9 {u ω:inrE (depA 2 (m+1)) → ℤ}
    {z:Pt p (Fin 2) (psIdl K (depA 2 (m+1)))}
    (hz: ∀ v:inrE (depA 2 (m+1)), (z v.1.1).coeff v.1.2 ∈ (WVD.mvP14 K u).F (ω v))
    (a:ProjH (depA 2 (m+1))) :
    ∀ b ∈ (ev K _ z (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  refine WVD.mvPIffSupp.1 (WVD.MulSubgroups.mvPEqMap2 _ (fun r => ?_) ω _ _ _ (fun v _ => hz v) fun b hb => ?_)
  · rw [algebraMap_eq]
    exact WVD.mvPMem u r
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
/-- 分类证系数属于F -/
theorem wittMvP {ι:Type} {dep:ι → ℕ} (l:ι) {u:inrE dep → ℤ} {c:ℕ → ℤ}
    (hc:0 ≤ c 0) (hle: ∀ j (hj:j < dep l), 0 < j → u ⟨(l, j), hj⟩ ≤ c j) (j:ℕ) :
    (WVD.wittVec7 p (aevalId p dep K l).coeff).coeff j ∈ (WVD.mvP14 K u).F (c j) := by
  simp only [WVD.wittVec7, aevalId, WittVector.coeff_mk]
  split_ifs with hMulLeAdd hj
  · subst hMulLeAdd
    exact WVD.monotoneMvP u hc (WVD.mvP14 K u).one
  · exact WVD.monotoneMvP u (hle j hj (Nat.pos_of_ne_zero hMulLeAdd)) (WVD.mvPMem2 u _)
  · exact zero_mem _
end Arithmetic.ChartPoly
end

/- P.M68349 -/
section
open MvPolynomial
namespace Arithmetic.ChartPoly
open APF.PPM.WCP
section Witt
variable {p:ℕ} [Fact p.Prime] {S:Type} [CommRing S]
/-- 选取y实现w^k等式 -/
private theorem powEqVec [CharP S p] {w:WittVector p S}
    (hw:w.coeff 0 = 0) (k:ℕ): ∃ y, w^k = WittVector.verschiebung^[k] y := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    have hWEqVec:w = WittVector.verschiebung^[1] (w.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact hw
    have h := WittVector.iterate_verschiebung_mul y (w.shift 1) k 1
    rw [← hWEqVec, ← hy, ← pow_succ] at h
    exact ⟨_, h⟩
/-- 改写证truncate为零 -/
private theorem wittEqZero5 (n:ℕ) (y d:WittVector p S) :
    WittVector.truncate n (WittVector.verschiebung^[n] y*d) = 0 :=
  RingHom.mem_ker.1 <| (WittVector.mem_ker_truncate n _).2 fun j hj => by
    rw [WittVector.iterate_verschiebung_mul_left,
      WittVector.iterate_verschiebung_coeff_eq_zero _ hj]
/-- 核对teichmuller对truncate的影响 -/
private theorem wittVec109 [CharP S p] (u:WittVector p S) (e m:ℕ) :
    ∃ c, WittVector.truncate (m+1) (WittVector.teichmuller p (u.coeff 0)^(e+m)) =
      WittVector.truncate (m+1) (u^e*c) := by
  have hw:(WittVector.teichmuller p (u.coeff 0)-u).coeff 0 = 0 := by
    have h := WittVector.add_coeff_zero u (WittVector.teichmuller p (u.coeff 0)-u)
    rw [add_sub_cancel, WittVector.teichmuller_coeff_zero] at h
    linear_combination -h
  obtain ⟨y, hy⟩ := powEqVec hw (m+1)
  have hmem:(u+(WittVector.teichmuller p (u.coeff 0)-u))^(e+m) ∈
      Ideal.span {u^e, (WittVector.teichmuller p (u.coeff 0)-u)^(m+1)} :=
    Ideal.add_pow_mem_of_pow_mem_of_le (m := e) (n := m+1) _ (Ideal.subset_span (by simp))
      (Ideal.subset_span (by simp)) (by omega)
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hmem
  refine ⟨c, ?_⟩
  rw [add_sub_cancel] at hcd
  rw [← hcd, map_add, hy, mul_comm d, wittEqZero5, add_zero, mul_comm c]
/-- 核对map对truncate的影响 -/
private theorem wittVec25 {S':Type} [CommRing S'] (f:S →+* S') {n:ℕ}
    {a b:WittVector p S} (h:WittVector.truncate n a = WittVector.truncate n b) :
    WittVector.truncate n (WittVector.map f a) = WittVector.truncate n (WittVector.map f b) :=
  DepVec.wittIffCoeff.2 fun j hj => by
    rw [WittVector.map_coeff, WittVector.map_coeff, DepVec.wittIffCoeff.1 h j hj]
end Witt
section UFRep
variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K] {S:Type} [CommRing S] [Algebra K S]
/-- 把ev化为单项式 -/
private theorem depEqMonomial3 {ι:Type} {dep:ι → ℕ} (a:S) (J:ProjH dep) :
    ev K dep (fun l => WittVector.teichmuller p (C a)*aevalId p dep S l) (monomial J 1) =
      monomial J (a^XNeZeroWt.wt p J) := by
  have h: ∀ v:inrE dep, (WittVector.teichmuller p (C a)*aevalId p dep S v.1.1).coeff v.1.2 =
      C a^p^v.1.2*X v := fun v => by
    rw [WVD.wittEqCoeff, DepVec.aevalIdEqZero]
  rw [ev, aeval_monomial, map_one, one_mul, monomial_eq]
  simp only [h, mul_pow, ← pow_mul, Finsupp.prod_mul, map_pow]
  congr 1
  rw [Finsupp.prod, XNeZeroWt.wt, Finsupp.weight_apply, Finsupp.sum,
    Finset.prod_pow_eq_pow_sum]
  simp only [smul_eq_mul, mul_comm]
/-- 把WVD.arActA化为乘t的积 -/
private theorem arAct177 {n:ℕ} (B:Matrix (Fin n) (Fin n) (WittVector p K))
    (t:WittVector p S) (z:Fin n → WittVector p S) :
    WVD.arActA B (fun i => t*z i) = fun i => t*WVD.arActA B z i :=
  Matrix.mulVec_smul _ t z
end UFRep
section Subst
variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K] [CharP K p] {m:ℕ}
/-- 取值为psIdl K (depA 3 (m+1)) -/
private abbrev MvPolySubfldCarrier (K:Type) [Field K] (m:ℕ):Type := psIdl K (depA 3 (m+1))
/-- 由psIdl构造DepCarrier3 -/
private abbrev DepCarrier3 (K:Type) [Field K] (m:ℕ):Type :=
  psIdl (MvPolySubfldCarrier K m) (depA 2 (m+1))
/-- 在辅助二元型中选取φ -/
private theorem succPos3 (B B':Matrix (Fin 2) (Fin 2) (WittVector p K))
    (hB:B'*B = 1) (e:ℕ) :
    ∃ φ:MvPolySubfldCarrier K m →ₐ[K] DepCarrier3 K m,
      φ (X (succPos m)) = C (X (succPos m)) ∧ ∀ Q:psIdl K (depA 2 (m+1)),
        φ (ev K _ (WVD.arActA B' (suppMat p K m e)) Q) =
          ev K _ (Pt.map (IsScalarTower.toAlgHom K (MvPolySubfldCarrier K m) (DepCarrier3 K m):_ →+* _)
                (WVD.arActA B' (suppMat p K m e)) +
            fun l => WittVector.teichmuller p (C (X (succPos m)^(e+m)):DepCarrier3 K m) *
              aevalId p (depA 2 (m+1)) (MvPolySubfldCarrier K m) l) Q := by
  obtain ⟨c, hc⟩ := wittVec109 (aevalId p (depA 3 (m+1)) K 1) e m
  have hu:(aevalId p (depA 3 (m+1)) K 1).coeff 0 = X (succPos m) := DepVec.aevalIdEqZero (succPos m)
  rw [hu] at hc
  set incl:MvPolySubfldCarrier K m →+* DepCarrier3 K m :=
    ↑(IsScalarTower.toAlgHom K (MvPolySubfldCarrier K m) (DepCarrier3 K m)) with hincl
  set ε := aevalId p (depA 2 (m+1)) (MvPolySubfldCarrier K m)
  set t := WittVector.teichmuller p (C (X (succPos m)^(e+m)):DepCarrier3 K m) with ht
  have htrunc:WittVector.truncate (m+1) t = WittVector.truncate (m+1)
      (WittVector.map incl (aevalId p _ K 1)^e*WittVector.map incl c) := by
    have h := wittVec25 incl hc
    simp only [map_mul, map_pow, WittVector.map_teichmuller] at h
    rw [map_mul, map_pow, ← h, ht]
    simp [hincl, algebraMap_eq]
  set z:Pt p (Fin 3) (DepCarrier3 K m) :=
    ![WittVector.map incl (aevalId p _ K 0)+t*WVD.arActA B ε 1,
      WittVector.map incl (aevalId p _ K 1),
      WittVector.map incl (aevalId p _ K 2)+WittVector.map incl c*WVD.arActA B ε 0] with hz
  have hWittTruncate: ∀ l, WittVector.truncate (m+1)
      (WittVector.map (ev K (depA 3 (m+1)) z:MvPolySubfldCarrier K m →+* _) (aevalId p _ K l)) =
        WittVector.truncate (m+1) (z l) := wittVecE2 z
  refine ⟨ev K _ z, ?_, fun Q => ?_⟩
  · rw [depEqCoeff]
    simp [succPos, hz, WittVector.map_coeff, hu, hincl]
  rw [sfE]
  refine DFunLike.congr_fun (evalId5L fun l => ?_) Q
  simp only [Pt.map, Pi.add_apply, depA]
  have hshift:t*ε l = WVD.arActA B' (fun i => t*WVD.arActA B ε i) l := by
    rw [arAct177, WVD.arAct4, hB, WVD.arEqEval]
  rw [WVD.wittEqAct, WVD.wittEqAct, hshift, ← congrFun (WVD.arAct5 B' _ _) l]
  refine WVD.wittVecE7 B' (fun i => ?_) l
  fin_cases i
  · simp only [Fin.zero_eta, suppMat, Matrix.cons_val_zero, map_mul, map_pow, map_add, hWittTruncate,
      htrunc]
    rw [hz]
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val_zero, map_add, map_mul]
    ring
  · simp only [Fin.mk_one, suppMat, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hWittTruncate, hz]
    rfl
end Subst
/-- 分类证X (succPos m)^g整除积 -/
theorem mapDvdPow:PrP78 := by
  intro p _ K _ _ m B B' e g P I hB hP
  obtain ⟨φ, hMvPEqQ, hφ⟩ := succPos3 (m := m) B B' hB e
  have hdvd := map_dvd φ hP
  rw [map_pow, hMvPEqQ, hφ P, eval10 _ _ P subset_rfl, ← map_pow, C_dvd_iff_dvd_coeff] at hdvd
  have h := hdvd I
  simp only [← sfE, depEqMonomial3, IsScalarTower.toAlgHom_apply, algebraMap_eq,
    C_mul_monomial, coeff_sum, coeff_monomial, Finset.sum_ite_eq'] at h
  split_ifs at h with hI
  · rwa [← add237, ← pow_mul, mul_comm] at h
  · rw [pderiv2, notMem_support_iff.1 hI, map_zero, mul_zero]
    exact dvd_zero _
end Arithmetic.ChartPoly
end

/- P.M03202 -/
section
open MvPolynomial APF.PPM.WCP
namespace Arithmetic.ChartPoly
variable {p:ℕ} {K:Type} [Field K] {m:ℕ}
/-- 反证，将权重写作b值 -/
private theorem finsuppEqPos3 (b:ProjH (depA 2 (m+1))) :
    Finsupp.weight (fun v:inrE (depA 2 (m+1)) => if v.1 = (0, 0) then 1 else 0) b =
      b ⟨(0, 0), Nat.succ_pos m⟩ := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_single ⟨(0, 0), Nat.succ_pos m⟩]
  · simp
  · intro v _ hvAux
    rw [ite_eq_right_iff.2 fun h => absurd (Subtype.ext h) hvAux]
    simp
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]
/-- 分类证系数属于F -/
private theorem evalMem14 {u:inrE (depA 2 (m+1)) → ℤ} {c:ℕ → ℤ}
    (hle: ∀ j (hj:j < m+1), u ⟨(1, j), hj⟩ ≤ c j) (j:ℕ) :
    (aevalId p (depA 2 (m+1)) K 1).coeff j ∈ (WVD.mvP14 K u).F (c j) := by
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs with hj
  · exact WVD.monotoneMvP u (hle j hj) (WVD.mvPMem2 u _)
  · exact zero_mem _
/-- 化简验证WVD.AnalyticAtH -/
private theorem mvPPos [Fact p.Prime] (e:ℕ) {u:inrE (depA 2 (m+1)) → ℤ} {δ:ℤ}
    (hδ:0 ≤ δ)
    (hle: ∀ j (hj:j < m+1), 0 < j → u ⟨(0, j), hj⟩ ≤ δ*(p:ℤ)^j) :
    WVD.AnalyticAtH (WVD.mvP14 K u) (u ⟨(0, 0), Nat.succ_pos m⟩+e*δ) m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩:psIdl K (depA 2 (m+1))) *
        WVD.wittVec7 p (aevalId p (depA 2 (m+1)) K 0).coeff^e) :=
  have honeA:WVD.AnalyticAtH (WVD.mvP14 K u) δ m (WVD.wittVec7 p (aevalId p (depA 2 (m+1)) K 0).coeff) :=
    fun j _ => wittMvP 0 (c := fun j => δ*(p:ℤ)^j) (by simpa using hδ) hle j
  (WVD.AnalyticAtH.lamVec (WVD.mvPMem2 u _)).mul (honeA.pow e)
/-- 用Finsupp.weight控制权重 -/
private theorem finsuppBd15 [Fact p.Prime] (e:ℕ) {u ω:inrE (depA 2 (m+1)) → ℤ}
    (hOneBd24: ∀ j (hj:j < m+1),
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩:psIdl K (depA 2 (m+1))) *
        WVD.wittVec7 p (aevalId p (depA 2 (m+1)) K 0).coeff^e).coeff j ∈
        (WVD.mvP14 K u).F (ω ⟨(0, j), hj⟩))
    (hOneBd31: ∀ j (hj:j < m+1),
      (aevalId p (depA 2 (m+1)) K 1).coeff j ∈ (WVD.mvP14 K u).F (ω ⟨(1, j), hj⟩))
    (a:ProjH (depA 2 (m+1))) :
    ∀ b ∈ (chartA p K m e (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  rw [chartA, DepVec.aevalIdL (dep := depA 2 (m+1)) (l := 0) (Nat.succ_pos m)]
  refine finsuppBd9 (fun v => ?_) a
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l
  · exact hOneBd24 j hj
  · exact hOneBd31 j hj
/-- 用s*domDeg p a 0控制积 -/
private theorem succPosLeMul [Fact p.Prime] (s:ℤ) (e:ℕ)
    (a:ProjH (depA 2 (m+1))) :
    ∀ b ∈ (chartA p K m e (monomial a 1)).support,
      s*b ⟨(0, 0), Nat.succ_pos m⟩ ≤ s*domDeg p a 0 := by
  intro b hb
  let u:inrE (depA 2 (m+1)) → ℤ := fun v => s*((if v.1 = (0, 0) then 1 else 0:ℕ):ℤ)
  have hOneBd24 := mvPPos (p := p) (K := K) e (u := u) le_rfl fun j _ hMulLeAdd => by
    simp [u, hMulLeAdd.ne']
  have rk23 := finsuppBd15 (u := u)
    (ω := fun v => s*((if v.1.1 = 0 then p^v.1.2 else 0:ℕ):ℤ)) e
    (fun j hj => by simpa [u] using hOneBd24 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        evalMem14 (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rwa [finsupp42, finsupp42, finsuppEqPos3] at rk23
/-- 推出s*domDeg p b 1≤s*domDeg p a 1 -/
private theorem mulBd276 [Fact p.Prime] (s:ℤ) (e:ℕ)
    (a:ProjH (depA 2 (m+1))) :
    ∀ b ∈ (chartA p K m e (monomial a 1)).support, s*domDeg p b 1 ≤ s*domDeg p a 1 := by
  intro b hb
  let u:inrE (depA 2 (m+1)) → ℤ := fun v => s*((if v.1.1 = 1 then p^v.1.2 else 0:ℕ):ℤ)
  have hOneBd24 := mvPPos (p := p) (K := K) e (u := u) le_rfl fun j _ _ => by simp [u]
  have rk23 := finsuppBd15 (u := u) (ω := u) e
    (fun j hj => by simpa [u] using hOneBd24 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using evalMem14 (m := m) (u := u) (c := fun j => s*(p:ℤ)^j)
        (fun j hj => by simp [u]) j) a b hb
  rwa [finsupp42, finsupp42] at rk23
/-- 推出domDeg p b 0≤2*domDeg p a 0 -/
private theorem mulBd373 [Fact p.Prime] (a:ProjH (depA 2 (m+1))) :
    ∀ b ∈ (chartA p K m 1 (monomial a 1)).support, domDeg p b 0 ≤ 2*domDeg p a 0 := by
  intro b hb
  let u:inrE (depA 2 (m+1)) → ℤ := fun v => ((if v.1.1 = 0 then p^v.1.2 else 0:ℕ):ℤ)
  have hOneBd24 := mvPPos (p := p) (K := K) 1 (u := u) zero_le_one fun j _ _ => by simp [u]
  have rk23 := finsuppBd15 (u := u)
    (ω := fun v => 2*((if v.1.1 = 0 then p^v.1.2 else 0:ℕ):ℤ)) 1
    (fun j hj => by simpa [u] using hOneBd24 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        evalMem14 (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rw [finsupp42, WVD.finsupp2] at rk23
  unfold domDeg
  exact_mod_cast rk23
/-- 比较finsuppWt5在b和a处 -/
private theorem finsuppWtBd2 [Fact p.Prime] [CharP K p] (e:ℕ) (a:ProjH (depA 2 (m+1))) :
    ∀ b ∈ (chartA p K m e (monomial a 1)).support, finsuppWt5 p m b ≤ finsuppWt5 p m a := by
  intro b hb
  let u:inrE (depA 2 (m+1)) → ℤ := fun v => ((v.1.2*p^v.1.2:ℕ):ℤ)
  have hm := WVD.monotoneMvP (R := K) u
  have honeA:WVD.Coeff3 (WVD.mvP14 K u) 0 m (WVD.wittVec7 p (aevalId p (depA 2 (m+1)) K 0).coeff) :=
    fun j _ => by
      simpa using wittMvP (dep := depA 2 (m+1)) 0 (c := fun j => j*(p:ℤ)^j)
        (by simp) (fun j hj _ => by simp [u]) j
  have hWittVec3:WVD.Coeff3 (WVD.mvP14 K u) 0 m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩:psIdl K (depA 2 (m+1)))) :=
    WVD.AnalyticAtH.toR hm
      (WVD.AnalyticAtH.lamVec (by simpa [u] using WVD.mvPMem2 (R := K) u ⟨(0, 0), Nat.succ_pos m⟩))
  have hOneBd24 := WVD.Coeff3.mul hm hWittVec3 (WVD.Coeff3.pow hm honeA e)
  have rk23 := finsuppBd15 (u := u) (ω := u) e
    (fun j hj => by simpa [u] using hOneBd24 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => evalMem14 (m := m) (u := u) (c := fun j => ((j*p^j:ℕ):ℤ))
      (fun j hj => le_rfl) j) a b hb
  rw [WVD.finsupp2, WVD.finsupp2] at rk23
  exact_mod_cast rk23
/-- 整数运算证明chartBd -/
theorem chartBd:PrP97 := by
  intro p _ K _ _ m e a
  refine ⟨fun b hb => ⟨?_, ?_, finsuppWtBd2 e a b hb⟩, fun b hb => ?_⟩
  · have hle := succPosLeMul 1 e a b hb
    have hgeAux := succPosLeMul (-1) e a b hb
    omega
  · have hle := mulBd276 1 e a b hb
    have hgeAux := mulBd276 (-1) e a b hb
    omega
  ·
    have hgeAux := succPosLeMul (-1) 1 a b hb
    have htwAux := mulBd373 a b hb
    omega
end Arithmetic.ChartPoly
end

/- P.M48633 -/
section
namespace Arithmetic.ChartPoly
open APF.PPM.WCP
section
variable {p:ℕ} {K:Type} [Field K] {m:ℕ}
/-- 改写证系数属于F -/
private theorem evalMvP (g:ℕ → ℤ) {u:inrE (depA 2 (m+1)) → ℤ}
    (hu: ∀ v:inrE (depA 2 (m+1)), u v = g v.1.2) (l:Fin 2) {j:ℕ} (hj:j ≤ m) :
    (aevalId p (depA 2 (m+1)) K l).coeff j ∈ (WVD.mvP14 K u).F (g j) := by
  rw [DepVec.aevalIdL (dep := depA 2 (m+1)) (l := l) (Nat.lt_succ_of_le hj)]
  convert WVD.mvPMem2 (R := K) u (DepVec.elimInrDep4 l j (Nat.lt_succ_of_le hj)) using 2
  exact (hu (DepVec.elimInrDep4 l j (Nat.lt_succ_of_le hj))).symm
/-- 改写证系数属于F -/
private theorem arMvP2 [Fact p.Prime]
    (B':Matrix (Fin 2) (Fin 2) (WittVector p K)) (u:inrE (depA 2 (m+1)) → ℤ) (γ:ℤ)
    (hu: ∀ v:inrE (depA 2 (m+1)), u v = γ*(p:ℤ)^v.1.2) (v:inrE (depA 2 (m+1))) :
    (WVD.arActA B' (aevalId p (depA 2 (m+1)) K) v.1.1).coeff v.1.2 ∈ (WVD.mvP14 K u).F (u v) := by
  rw [hu v]
  exact WVD.AnalyticAtH.arActA (fun c => WVD.mvPMem u c) B'
    (fun l j hj => evalMvP (fun j => γ*(p:ℤ)^j) hu l hj) v.1.1 v.1.2
    (Nat.lt_succ_iff.mp v.2)
/-- 化简证系数属于F -/
private theorem arMvP [Fact p.Prime] [CharP K p]
    (B':Matrix (Fin 2) (Fin 2) (WittVector p K)) (u:inrE (depA 2 (m+1)) → ℤ)
    (hu: ∀ v:inrE (depA 2 (m+1)), u v = v.1.2*(p:ℤ)^v.1.2) (v:inrE (depA 2 (m+1))) :
    (WVD.arActA B' (aevalId p (depA 2 (m+1)) K) v.1.1).coeff v.1.2 ∈ (WVD.mvP14 K u).F (u v) := by
  have h := WVD.Coeff3.arActA (S := psIdl K (depA 2 (m+1))) (γ := 0) (WVD.monotoneMvP u)
    (fun c => WVD.mvPMem u c) B'
    (fun l j hj => by simpa only [zero_add] using
      evalMvP          (p := p) (fun j:ℕ => (j:ℤ)*(p:ℤ)^j) hu l hj) v.1.1 v.1.2
    (Nat.lt_succ_iff.mp v.2)
  rwa [zero_add, ← hu] at h
end
/-- 验证和满足domDeg -/
theorem elimInrFinsupp2:PrP98 := by
  intro p _ K _ _ m B' a b hb
  have hle (u:inrE (depA 2 (m+1)) → ℤ) (γ:ℤ)
      (hu: ∀ v:inrE (depA 2 (m+1)), u v = γ*(p:ℤ)^v.1.2) :
      Finsupp.weight u b ≤ Finsupp.weight u a :=
    finsuppBd9 (arMvP2 B' u γ hu) a b hb
  have hupAux := hle (fun v => ((p^v.1.2:ℕ):ℤ)) 1 fun v => by push_cast; ring
  have hdownA := hle (fun v => -1*((p^v.1.2:ℕ):ℤ)) (-1) fun v => by push_cast; ring
  rw [WVD.finsupp2 (w := fun v:inrE (depA 2 (m+1)) => p^v.1.2),
    WVD.finsupp2 (w := fun v:inrE (depA 2 (m+1)) => p^v.1.2)] at hupAux
  rw [finsupp42, finsupp42] at hdownA
  refine ⟨?_, ?_⟩
  · rw [add237, add237, XNeZeroWt.wt, XNeZeroWt.wt]
    omega
  · have hu (v:inrE (depA 2 (m+1))) :
        ((v.1.2*p^v.1.2:ℕ):ℤ) = v.1.2*(p:ℤ)^v.1.2 := by push_cast; ring
    have h := finsuppBd9 (arMvP B' _ hu) a b hb
    rwa [WVD.finsupp2, WVD.finsupp2, Nat.cast_le] at h
end Arithmetic.ChartPoly
end

/- P.M84377 -/
section
open MvPolynomial APF.PPM.WCP
noncomputable section
namespace Arithmetic.ChartPoly
namespace MapLocus
section Lift
variable (p m:ℕ)
/-- 以(2为首项构造elimInr66 -/
def elimInr66:inrE (depA 3 (m+1)) := ⟨(2, 0), Nat.succ_pos m⟩
/-- 按条件分段定义diteTrue -/
def diteTrue (l:Fin 3) (v:inrE (depA 3 (m+1))):ℕ :=
  if v.1.1 = l ∧ v.1.2 ≠ 0 then p^v.1.2 else 0
/-- 以映射复合构造lift -/
def lift:ProjH (depA 3 (m+1)) →+ ProjH (depA 3 (m+1)) :=
  AddMonoidHom.id _+(Finsupp.singleAddHom (succPos m)).comp (Finsupp.weight (diteTrue p m 1)) +
    (Finsupp.singleAddHom (elimInr66 m)).comp (Finsupp.weight (diteTrue p m 2))
/-- 按定义，将lift化为和 -/
theorem liftEqFinsupp (a:ProjH (depA 3 (m+1))) :
    lift p m a = a+Finsupp.single (succPos m) (Finsupp.weight (diteTrue p m 1) a) +
      Finsupp.single (elimInr66 m) (Finsupp.weight (diteTrue p m 2) a) := rfl
/-- 化简得diteTrue p m l (succPos m)=0 -/
theorem succPosEqZero (l:Fin 3):diteTrue p m l (succPos m) = 0 := by simp [diteTrue, succPos]
/-- 化简证diteTrue为零 -/
theorem elimInrEqZero (l:Fin 3):diteTrue p m l (elimInr66 m) = 0 := by
  simp [diteTrue, elimInr66]
/-- 化简得succPos m≠elimInr66 m -/
theorem succPosNeInr:succPos m ≠ elimInr66 m := by
  intro h
  have := congrArg (fun v:inrE (depA 3 (m+1)) => v.1.1) h
  simp [succPos, elimInr66] at this
/-- 化简证提升保持权重 -/
theorem finsupp57 (l:Fin 3) (a:ProjH (depA 3 (m+1))) :
    Finsupp.weight (diteTrue p m l) (lift p m a) = Finsupp.weight (diteTrue p m l) a := by
  simp [liftEqFinsupp, Finsupp.weight_single, succPosEqZero, elimInrEqZero]
/-- 化简证lift p m为单射 -/
theorem injGtCommute:Function.Injective (lift p m) := by
  refine Function.LeftInverse.injective (g := fun b => b -
    Finsupp.single (elimInr66 m) (Finsupp.weight (diteTrue p m 2) b) -
      Finsupp.single (succPos m) (Finsupp.weight (diteTrue p m 1) b)) ?_
  intro a
  simp only [finsupp57]
  rw [liftEqFinsupp, add_tsub_cancel_right, add_tsub_cancel_right]
variable (K:Type) [Field K]
/-- 给出amHom的取值规则 -/
def amHom:psIdl K (depA 3 (m+1)) →ₐ[K] psIdl K (depA 3 (m+1)) :=
  AddMonoidAlgebra.mapDomainAlgHom K K (lift p m)
/-- 把amHom化为单项式 -/
theorem monomial27 (a:ProjH (depA 3 (m+1))) (c:K) :
    amHom p m K (monomial a c) = monomial (lift p m a) c :=
  AddMonoidAlgebra.mapDomain_single
/-- 归纳，把系数化为F.coeff a -/
theorem coeff206 (F:psIdl K (depA 3 (m+1))) (a:ProjH (depA 3 (m+1))) :
    (amHom p m K F).coeff (lift p m a) = F.coeff a := by
  induction F using MvPolynomial.induction_on' with
  | monomial b r =>
    rw [monomial27, coeff_monomial, coeff_monomial]
    simp only [(injGtCommute p m).eq_iff]
  | add F G hF hG => simp [hF, hG]
/-- 将amHom化为积 -/
theorem succPos2 (v:inrE (depA 3 (m+1))):amHom p m K (X v) =
    X v*X (succPos m)^diteTrue p m 1 v*X (elimInr66 m)^diteTrue p m 2 v := by
  rw [X, monomial27, liftEqFinsupp, Finsupp.weight_single, Finsupp.weight_single]
  simp only [smul_eq_mul, one_mul, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
/-- 核对系数与分段式相等 -/
theorem aevalIdEqZero {ι:Type} (dep:ι → ℕ) (l:ι) (j:ℕ) :
    (aevalId p dep K l).coeff j =
      (if h:j < dep l then X (σ := inrE dep) ⟨(l, j), h⟩ else 0:psIdl K dep) := rfl
end Lift
section Weight
variable (p m:ℕ)
/-- 将Finsupp.weight化为差 -/
theorem finsupp80 {σ:Type} [Fintype σ] [DecidableEq σ] (w:σ → ℕ) (v0:σ) (c:ℤ)
    (a:σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v:ℤ)-if v = v0 then c else 0) a =
      (Finsupp.weight w a:ℤ)-a v0*c := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp)]
  simp [mul_sub, Finset.sum_sub_distrib, Nat.cast_sum]
/-- 用差定义elimInr65 -/
def elimInr65:inrE (depA 3 (m+1)) → ℤ := fun v =>
  (diteTrue p m 1 v:ℤ)-if v = succPos m then 1 else 0
/-- 用外延性求elimInr65的值 -/
theorem elimInrEqPow3 (v:inrE (depA 3 (m+1))) :
    elimInr65 p m v =
      if v.1.1 = 1 then (if v.1.2 = 0 then -1 else (p:ℤ)^v.1.2) else 0 := by
  have hvAux:v = succPos m ↔ v.1.1 = 1 ∧ v.1.2 = 0 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [elimInr65, diteTrue, hvAux]
  split_ifs <;> simp_all
/-- 将Finsupp.weight化为相反数 -/
theorem finsuppEqPos (a:ProjH (depA 3 (m+1))) :
    Finsupp.weight (elimInr65 p m) (lift p m a) = -(a (succPos m):ℤ) := by
  unfold elimInr65
  rw [finsupp80, finsupp57, liftEqFinsupp]
  simp [(succPosNeInr m).symm]
/-- 以(0为首项构造elimInr35 -/
def elimInr35:inrE (depA 2 (m+1)) := ⟨(0, 0), Nat.succ_pos m⟩
/-- 用差定义natNonneg -/
def natNonneg (e:ℕ):inrE (depA 2 (m+1)) → ℤ := fun v =>
  ((if v.1.1 = 0 then p^v.1.2 else 0:ℕ):ℤ)-if v = elimInr35 m then (e+1:ℤ) else 0
/-- 用外延性求natNonneg的值 -/
theorem pow216 (e:ℕ) (v:inrE (depA 2 (m+1))) :
    natNonneg p m e v =
      if v.1.1 = 0 then (if v.1.2 = 0 then -(e:ℤ) else (p:ℤ)^v.1.2) else 0 := by
  have hvAux:v = elimInr35 m ↔ v.1.1 = 0 ∧ v.1.2 = 0 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [natNonneg, hvAux]
  split_ifs <;> simp_all
/-- 将Finsupp.weight化为差 -/
theorem finsuppEqInr2 (e:ℕ) (a:ProjH (depA 2 (m+1))) :
    Finsupp.weight (natNonneg p m e) a = (domDeg p a 0:ℤ)-a (elimInr35 m)*(e+1) := by
  unfold natNonneg
  rw [finsupp80]
  rfl
end Weight
section Locus
variable (p m:ℕ) [Fact p.Prime] (K:Type) [Field K]
/-- 分类，将WittVector.map化为积 -/
private theorem wittVec141 (l:Fin 3) (v:inrE (depA 3 (m+1)))
    (hvAux:v = ⟨(l, 0), Nat.succ_pos m⟩)
    (hX: ∀ j (hj:j < m+1), amHom p m K (X (DepVec.elimInrDep4 l j hj)) =
      X v^(if j = 0 then 0 else p^j)*X (DepVec.elimInrDep4 l j hj)) :
    WittVector.map (amHom p m K:psIdl K (depA 3 (m+1)) →+* psIdl K (depA 3 (m+1)))
      (aevalId p (depA 3 (m+1)) K l) =
      WittVector.teichmuller p (X v)*WVD.wittVec7 p (aevalId p (depA 3 (m+1)) K l).coeff := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WVD.wittEqCoeff]
  simp only [aevalIdEqZero, WVD.wittVec7, WittVector.coeff_mk]
  by_cases h:j < m+1
  · simp only [h, dite_true, RingHom.coe_coe]
    refine (hX j h).trans ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · subst hvAux
      simp [DepVec.elimInrDep4]
    · simp [DepVec.elimInrDep4, hj.ne']
  · simp [h, show j ≠ 0 by omega]
/-- 分类，将WittVector.map化为积 -/
theorem wittVec85 :
    WittVector.map (amHom p m K:psIdl K (depA 3 (m+1)) →+* psIdl K (depA 3 (m+1)))
      (aevalId p (depA 3 (m+1)) K 1) =
      WittVector.teichmuller p (X (succPos m))*WVD.wittVec7 p (aevalId p (depA 3 (m+1)) K 1).coeff :=
  wittVec141 p m K 1 (succPos m) rfl fun j hj => by
    rw [succPos2]
    split_ifs with h0 <;> simp [diteTrue, DepVec.elimInrDep4, h0, succPos, mul_comm]
/-- 分类，将WittVector.map化为积 -/
theorem wittVec133 :
    WittVector.map (amHom p m K:psIdl K (depA 3 (m+1)) →+* psIdl K (depA 3 (m+1)))
      (aevalId p (depA 3 (m+1)) K 2) =
      WittVector.teichmuller p (X (elimInr66 m)) *
        WVD.wittVec7 p (aevalId p (depA 3 (m+1)) K 2).coeff :=
  wittVec141 p m K 2 (elimInr66 m) rfl fun j hj => by
    rw [succPos2]
    split_ifs with h0 <;> simp [diteTrue, DepVec.elimInrDep4, h0, elimInr66, mul_comm]
/-- 用积定义wittVec94 -/
def wittVec94 (f:ℕ):WittVector p (psIdl K (depA 3 (m+1))) :=
  WVD.wittVec7 p (aevalId p (depA 3 (m+1)) K 1).coeff *
    WVD.wittVec7 p (aevalId p (depA 3 (m+1)) K 2).coeff^f
/-- 按条件分段定义succPosInr -/
def succPosInr (e f:ℕ) (v:inrE (depA 2 (m+1))):psIdl K (depA 3 (m+1)) :=
  if v.1.1 = 0 then
    (if v.1.2 = 0 then X (succPos m)^e*X (elimInr66 m) else (wittVec94 p m K f).coeff v.1.2)
  else X ⟨(0, v.1.2), v.2⟩
/-- 化简证系数为一 -/
theorem wittEqOne3 (f:ℕ):(wittVec94 p m K f).coeff 0 = 1 := by
  simp [wittVec94, WittVector.mul_coeff_zero, WVD.ToIZero.coeff24, WVD.wittVec7]
/-- 核对wittVec7对truncate的影响 -/
theorem wittVec98 (e f:ℕ) :
    WittVector.truncate (m+1) (WVD.wittVec7 p fun i =>
      aeval (succPosInr p m K e f) ((aevalId p (depA 2 (m+1)) K 0).coeff i)) =
      WittVector.truncate (m+1) (wittVec94 p m K f) := by
  refine DepVec.wittIffCoeff.2 fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi0Aux
  · simp [WVD.wittVec7, wittEqOne3]
  · simp only [WVD.wittVec7, WittVector.coeff_mk, hi0Aux.ne', ite_false, aevalIdEqZero, hi, dite_true]
    refine (aeval_X _ _).trans ?_
    simp [succPosInr, hi0Aux.ne']
/-- 比较truncate第2个输入 -/
theorem wittVec131 [CharP K p] (e f:ℕ) (hef:e*f % p^m = 1 % p^m) :
    WittVector.truncate (m+1) ((WittVector.teichmuller p (X (succPos m)) *
      WVD.wittVec7 p (aevalId p (depA 3 (m+1)) K 1).coeff)^e *
        (WittVector.teichmuller p (X (elimInr66 m)) *
          WVD.wittVec7 p (aevalId p (depA 3 (m+1)) K 2).coeff)) =
      WittVector.truncate (m+1) (WittVector.teichmuller p (X (succPos m)^e*X (elimInr66 m)) *
        wittVec94 p m K f^e) := by
  set a := WittVector.truncate (m+1)
    (WittVector.teichmuller p (X (succPos m):psIdl K (depA 3 (m+1))))
  set b := WittVector.truncate (m+1)
    (WittVector.teichmuller p (X (elimInr66 m):psIdl K (depA 3 (m+1))))
  set c := WittVector.truncate (m+1) (WVD.wittVec7 p (aevalId p (depA 3 (m+1)) K 1).coeff)
  set d := WittVector.truncate (m+1) (WVD.wittVec7 p (aevalId p (depA 3 (m+1)) K 2).coeff)
  have hcoeff:(WVD.wittVec7 p (aevalId p (depA 3 (m+1)) K 2).coeff).coeff 0 = 1 := by
    simp [WVD.wittVec7]
  have hpowA:d^(e*f) = d := by
    simp only [d, ← map_pow]
    rw [WVD.ToIZero.wittVec9 hcoeff, hef, ← WVD.ToIZero.wittVec9 hcoeff 1, pow_one]
  calc _ = a^e*b*c^e*d := by simp only [a, b, c, d, map_mul, map_pow]; ring
    _ = a^e*b*c^e*d^(e*f) := by rw [hpowA]
    _ = _ := by simp only [a, b, c, d, wittVec94, map_mul, map_pow]; ring
/-- 将φ化为系数 -/
private theorem coeffEqVec6 {R S:Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (φ:R →ₐ[K] S) (x:WittVector p R) (j:ℕ) :
    φ (x.coeff j) = (WittVector.map (φ:R →+* S) x).coeff j :=
  (WittVector.map_coeff _ _ _).symm
/-- 由algHom_ext推得suppEqEval -/
theorem suppEqEval [CharP K p] (e f:ℕ) (hef:e*f % p^m = 1 % p^m) :
    (amHom p m K).comp (ev K _ (suppMat p K m e)) =
      (aeval (succPosInr p m K e f)).comp (chartA p K m e) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [AlgHom.comp_apply, ev, chartA, suppMat, aeval_X]
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hjm:j < m+1 := hj
  fin_cases l
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    have hzeroA:aeval (succPosInr p m K e f) ((aevalId p (depA 2 (m+1)) K 0).coeff 0) =
        X (succPos m)^e*X (elimInr66 m) := by
      simp only [aevalIdEqZero, show 0 < depA 2 (m+1) 0 from Nat.succ_pos m, dite_true]
      refine (aeval_X _ _).trans ?_
      simp [succPosInr]
    rw [coeffEqVec6, coeffEqVec6, map_mul, map_pow, wittVec85, wittVec133, map_mul, map_pow,
      WittVector.map_teichmuller, WVD.wittVec36]
    refine DepVec.wittIffCoeff.1 ?_ j hjm
    rw [wittVec131 p m K e f hef]
    simp only [RingHom.coe_coe, hzeroA, map_mul, map_pow, wittVec98]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, aevalIdEqZero,
      show j < depA 3 (m+1) 0 from hjm, dite_true]
    refine (succPos2 p m K _).trans (Eq.trans ?_ (aeval_X _ _).symm)
    simp [diteTrue, succPosInr]
/-- 构造WVD.AnalyticAtH所需见证 -/
theorem elimInrVec (f:ℕ) :
    WVD.AnalyticAtH (WVD.mvP14 K (elimInr65 p m)) 1 m (wittVec94 p m K f) := by
  have hu:WVD.AnalyticAtH (WVD.mvP14 K (elimInr65 p m)) 1 m
      (WVD.wittVec7 p (aevalId p (depA 3 (m+1)) K 1).coeff) := fun j _ =>
    wittMvP (dep := depA 3 (m+1)) 1 (c := fun j => 1*(p:ℤ)^j) (by norm_num)
      (fun j hj hj0 => by rw [elimInrEqPow3 p m ⟨(1, j), hj⟩]; simp [hj0.ne']) j
  have hu':WVD.AnalyticAtH (WVD.mvP14 K (elimInr65 p m)) 0 m
      (WVD.wittVec7 p (aevalId p (depA 3 (m+1)) K 2).coeff) := fun j _ =>
    wittMvP (dep := depA 3 (m+1)) 2 (c := fun j => 0*(p:ℤ)^j) (by norm_num)
      (fun j hj _ => by rw [elimInrEqPow3 p m ⟨(2, j), hj⟩]; simp) j
  exact (hu.mul (hu'.pow f)).ofeqA (by ring)
/-- 分类证succPosInr属于F -/
theorem elimInrMem (e f:ℕ) (v:inrE (depA 2 (m+1))) :
    succPosInr p m K e f v ∈ (WVD.mvP14 K (elimInr65 p m)).F (natNonneg p m e v) := by
  rw [pow216]
  by_cases h0:v.1.1 = 0
  · by_cases hj:v.1.2 = 0
    · have h := (WVD.mvP14 K (elimInr65 p m)).mul
        (WVD.MulSubgroups.pow _ (WVD.mvPMem2 (R := K) (elimInr65 p m) (succPos m)) e)
        (WVD.mvPMem2 (R := K) (elimInr65 p m) (elimInr66 m))
      convert h using 2
      · rw [elimInrEqPow3 p m (succPos m), elimInrEqPow3 p m (elimInr66 m)]
        simp [h0, hj, succPos, elimInr66]
      · simp [succPosInr, h0, hj]
    · convert elimInrVec p m K f v.1.2 (Nat.lt_succ_iff.mp v.2) using 2
      · simp [h0, hj]
      · simp [succPosInr, h0, hj]
  · convert WVD.mvPMem2 (R := K) (elimInr65 p m)
      (⟨(0, v.1.2), v.2⟩:inrE (depA 3 (m+1))) using 2
    · rw [elimInrEqPow3 p m ⟨(0, v.1.2), v.2⟩]
      simp [h0]
    · simp [succPosInr, h0]
/-- 线性组合证代数求值属于F -/
theorem presheafA (e f g:ℕ) (Q:psIdl K (depA 2 (m+1))) (hQ:ChartSupp p K m e g Q) :
    aeval (succPosInr p m K e f) (chartA p K m e Q) ∈
      (WVD.mvP14 K (elimInr65 p m)).F (-(g:ℤ)) := by
  refine WVD.MulSubgroups.mvPLeSupp _ (WVD.monotoneMvP _) (fun c => ?_) (natNonneg p m e) _ _ _
    (fun v _ => elimInrMem p m K e f v) (fun a ha => ?_)
  · simpa [MvPolynomial.algebraMap_eq] using WVD.mvPMem (R := K) (elimInr65 p m) c
  · have h := hQ a ha
    rw [finsuppEqInr2, elimInr35]
    zify at h
    linarith
end Locus
end MapLocus
open MapLocus in
/-- 化简证X (succPos m)^g整除ev -/
theorem prOut4:PrP126 := by
  intro p _ K _ _ m e g Q hpe hQ
  have hp:p.Prime := Fact.out
  have hcop:Nat.Coprime e (p^m) :=
    Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 hpe).symm
  obtain ⟨f, -, hef⟩ := Nat.exists_mul_mod_eq_of_coprime 1 hcop (pow_ne_zero _ hp.ne_zero)
  set F := ev K _ (suppMat p K m e) Q
  have hmem:amHom p m K F ∈ (WVD.mvP14 K (elimInr65 p m)).F (-(g:ℤ)) := by
    have h := AlgHom.congr_fun (suppEqEval p m K e f hef) Q
    simp only [AlgHom.comp_apply] at h
    rw [h]
    exact presheafA p m K e f g Q hQ
  refine SigDep.powDvdA2 fun a ha => ?_
  have hlift:lift p m a ∈ (amHom p m K F).support := by
    rwa [mem_support_iff, coeff206, ← mem_support_iff]
  have rk23 := WVD.mvPIffSupp.1 hmem _ hlift
  rw [finsuppEqPos] at rk23
  omega
end Arithmetic.ChartPoly
end
end

/- P.M42692 -/
section
open MvPolynomial
open APF.PPM.WCP APF.PPM.WCP.XNeZeroWt
namespace Arithmetic.ChartPoly
variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K] {m:ℕ}
omit [Fact (Nat.Prime p)] in
/-- 将N化为和 -/
private theorem add689 {P:psIdl K (depA 2 (m+1))} {N:ℕ}
    (hPN:P ∈ smDep2 p _ K 1 N) {a:ProjH (depA 2 (m+1))} (ha:a ∈ P.support) :
    (N:ℝ) = idlEqP p (valLtOne2 {0}) a+idlEqP p (valLtOne2 {1}) a := by
  rw [← depIffSupp2.1 hPN a ha]
  simp [depE, valLtOne2, Fin.sum_univ_two]
/-- 按定义，将arEval值化为P -/
private theorem matEqP2 (P:psIdl K (depA 2 (m+1))) :
    arEval p K m (mat227 (WittVector p K) 0) P = P := by
  rw [arEval, show mat227 (WittVector p K) 0 = 1 from rfl, WVD.arEqEval, depEqQ]
/-- 逐点，把arEval化为重标号 -/
private theorem matEqRename3 (P:psIdl K (depA 2 (m+1))) :
    arEval p K m (mat227 (WittVector p K) 1) P =
      rename (SigDep.elimInrDep2 (dep := depA 2 (m+1)) Fin.rev fun _ => rfl) P := by
  have huni:aevalId p (depA 2 (m+1)) K =
      ![aevalId p (depA 2 (m+1)) K 0, aevalId p (depA 2 (m+1)) K 1] := by
    funext l; fin_cases l <;> rfl
  have hact:WVD.arActA (mat227 (WittVector p K) 1) (aevalId p (depA 2 (m+1)) K) =
      fun k => aevalId p (depA 2 (m+1)) K (Fin.rev k) := by
    rw [huni, arEqSub]
    funext k; fin_cases k <;> rfl
  rw [arEval, hact, SigDep.evalEqRename]
/-- 用idlEqP控制γ -/
private theorem injDepLe2 {P:psIdl K (depA 2 (m+1))} {γ:ℝ}
    (hP:arEval p K m (mat227 (WittVector p K) 1) P ∈ smDep3 p _ K (valLtOne2 {0}) γ)
    {a:ProjH (depA 2 (m+1))} (ha:a ∈ P.support):γ ≤ idlEqP p (valLtOne2 {1}) a := by
  have hinj :
      Function.Injective (SigDep.elimInrDep2 (dep := depA 2 (m+1)) Fin.rev fun _ => rfl) := by
    intro v w hvw
    have h1 := congrArg (fun x:inrE (depA 2 (m+1)) => x.1) hvw
    simp only [SigDep.elimInrDep2, Prod.mk.injEq] at h1
    exact Subtype.ext (Prod.ext (Fin.rev_injective h1.1) h1.2)
  rw [matEqRename3] at hP
  have hmem := depIffSupp3.1 hP _
    (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
  rw [SigDep.finsupp5] at hmem
  have hω:(fun k => valLtOne2 {(0:Fin 2)} (Fin.rev k)) = valLtOne2 {1} := by
    funext k; fin_cases k <;> simp [valLtOne2]
  rwa [hω] at hmem
/-- 改写核对ev的等式 -/
private theorem arAct102 (B':Matrix (Fin 2) (Fin 2) (WittVector p K)) (e:ℕ)
    (Q:psIdl K (depA 2 (m+1))) :
    ev K _ (suppMat p K m e) (arEval p K m B' Q) = ev K _ (WVD.arActA B' (suppMat p K m e)) Q := by
  rw [arEval, sfE (ev K _ (suppMat p K m e))]
  refine DFunLike.congr_fun (evalId5L fun l => ?_) Q
  rw [Pt.map, WVD.wittEqAct]
  exact WVD.wittVecE7 B' (fun i => wittVecE2 (suppMat p K m e) i) l
/-- 逐点，把sigA化为WVD.arActA -/
private theorem sigEqAct2 (v:Fin 3) (e:ℕ) :
    sigA p K m v e = WVD.arActA (mat227 (WittVector p K) v) (suppMat p K m e) := by
  have hidAux: ∀ {ι:Type} (z:Pt p ι (psIdl K (depA 3 (m+1)))), Pt.map (RingHom.id _) z = z :=
    fun z => by funext l; simp [Pt.map, WittVector.map_id]
  have h := sigEqAct (p := p) (K := K) (m := m) (RingHom.id _) v e
  rwa [hidAux, hidAux] at h
/-- 反证得g≤k+b u -/
private theorem gLeAdd {σ:Type} {R:MvPolynomial σ K} {u:σ} {g k:ℕ}
    (hdvd:X u^g ∣ X u^k*R) {b:σ →₀ ℕ} (hb:b ∈ R.support):g ≤ k+b u := by
  obtain ⟨S, hS⟩ := hdvd
  have hc:(X u^k*R).coeff (Finsupp.single u k+b) = R.coeff b := by
    rw [X_pow_eq_monomial, coeff_monomial_mul', ite_eq_left le_self_add, add_tsub_cancel_left,
      one_mul]
  rw [hS, X_pow_eq_monomial, coeff_monomial_mul'] at hc
  split_ifs at hc with hle
  · simpa using Finsupp.single_le_iff.1 hle
  · exact absurd hc.symm (mem_support_iff.1 hb)
/-- 构造PrP6所需见证 -/
theorem matVec7:LogH8 := by
  intro hex hloc hderAux p _ K _ _ m D i N T hT hm hi hAddLeFoldl
  obtain ⟨P, hP0, hPN, hPv⟩ :=
    hex p K m 3 D i N T (mat227 (WittVector p K)) (by norm_num) hT hm hi hAddLeFoldl
  refine ⟨P, hP0, hPN, Fin.forall_fin_two.2 ⟨depIffSupp.2 fun a ha => ?_, depIffSupp.2 fun a ha => ?_⟩,
    fun v e hpe => ?_⟩
  · linarith [add689 hPN ha, injDepLe2 (hPv 1).1 ha]
  · linarith [add689 hPN ha,
      depIffSupp3.1 (hPv 0).1 a (by rwa [matEqP2])]
  ·
    have he:1 ≤ e := Nat.one_le_iff_ne_zero.2 fun h => hpe (h ▸ dvd_zero p)
    have supportMatrix_5 := hloc p K m e _ _ hpe ((hPv v).2 e he)
    rw [arAct102] at supportMatrix_5
    refine smIffSig.2 fun I b hb => ?_
    have hd := hderAux p K m (fldE (WittVector p K) v) (mat227 (WittVector p K) v) e _ P I
      (matEqOne39 _ v) supportMatrix_5
    rw [sigEqAct2] at hb
    have hle := (Nat.cast_le (α := ℝ)).2 (gLeAdd hd hb)
    have hp:(0:ℝ) < p := Nat.cast_pos.2 (Fact.out:p.Prime).pos
    have hq:(0:ℝ) < (p:ℝ)^m := pow_pos hp m
    have hdegAux:idlEqP p 1 I = ((domDeg p I 0:ℝ)+domDeg p I 1)/(p:ℝ)^m := by
      rw [sum14, ← add237, Nat.cast_add]
    rw [Set.mem_ofPred_eq]
    show ((e:ℝ)-1)*D-(e+m+1)*idlEqP p 1 I ≤ (b (succPos m):ℝ)/(p:ℝ)^m
    rw [le_div_iff₀ hq, sub_mul, hdegAux, mul_assoc _ (_/_), div_mul_cancel₀ _ hq.ne']
    push_cast [Nat.cast_sub he] at hle
    nlinarith
end Arithmetic.ChartPoly
end

/- P.M29792 -/
section
namespace Arithmetic.ChartPoly
/-- 验证辅助二元型的PrP6 -/
private theorem facMonic :
    PrP6 ∧ (WittVan.MvPIsHom → MvPMonic 4 szFac facDepth) :=
  detRem mat385 val43 tailReal hZtopMat logLogPos4 elimInrFinsupp2 chartBd
    countFrame prOut4 mapDvdPow matVec7 monicInl
/-- 选取P使P≠0 -/
theorem prCharP7:PrP6 :=
  facMonic.1
end Arithmetic.ChartPoly
end

/- P.M41697 -/
section
open MvPolynomial
open scoped BigOperators
noncomputable section
namespace Arithmetic.RationalAbc
open APF.PPM.WCP
open APF.ResGeo (PFC)
/-- 按两类分支定义EncodingVar -/
abbrev EncodingVar (r:ℕ):Type := Fin 2 ⊕ Fin 3 ⊕ Fin 3 × Fin r
/-- 取值为Fin 3×Fin r ⊕ Fin 2 -/
abbrev Place (r:ℕ):Type := Fin 3 × Fin r ⊕ Fin 2
/-- 用向量定义abcFm -/
def abcFm (r:ℕ):Fin 3 → MvPolynomial (EncodingVar r) ℤ := ![X (.inl 0), X (.inl 1), X (.inl 0)+X (.inl 1)]
/-- 由差构造多元式 -/
def factorizationRelation (r:ℕ) (v:Fin 3):MvPolynomial (EncodingVar r) ℤ :=
  abcFm r v-X (.inr (.inl v)) * ∏ e:Fin r, X (.inr (.inr (v, e)))^((e:ℕ)+1)
/-- 逐分支定义stageFac -/
def stageFac (r:ℕ):ℕ → Place r → MvPolynomial (EncodingVar r) ℤ
  | 0, .inl x => X (.inr (.inr x))
  | _+1, .inr i => abcFm r i.succ
  | _, _ => 1
/-- 逐分支定义stageMult -/
def stageMult (r m D κ:ℕ):ℕ → Place r → ℕ
  | 0, .inl x => (x.2:ℕ)*D-4*(m+1)^2*((x.2:ℕ)+1)
  | _+1, .inr _ => 3*κ+2
  | _, _ => 0
/-- 逐分支定义stageBd -/
def stageBd {r:ℕ} (D N κ:ℕ) (τ:EncodingVar r → ℝ):ℕ → ℝ
  | 0 => (τ (.inl 0)+τ (.inl 1))*D+((N:ℝ)-2*D)/4
  | _+1 => (2*κ+1)/2
/-- 取值为(r+2)^3*(N+1)+4*κ+2 -/
def minSize (r N κ:ℕ):ℕ := (r+2)^3*(N+1)+4*κ+2
section Prime
variable (p:ℕ) [Fact p.Prime] (K:Type) [Field K] (r m:ℕ)
/-- 用交定义sm171 -/
def sm171 (D N:ℕ):Submodule K (psIdl K (depA 2 (m+1))) :=
  smDep p _ K 1 N ⊓ (⨅ i:Fin 2, smDep p _ K (valLtOne2 {i}) ((N:ℝ)-D)) ⊓
    ⨅ (v:Fin 3) (e:ℕ) (_:1 ≤ e) (_:e ≤ r), sm122 p K m v e (((e:ℝ)-1)*D-(e+m+1)*(4*m+3))
/-- 由ev构造mvP118 -/
def mvP118:psIdl K (depA 2 (m+1)) →ₐ[K] psIdl K fun _:EncodingVar r => m+1 :=
  ev K _ fun i => aevalId p (fun _:EncodingVar r => m+1) K (.inl i)
/-- 指定变量的代数求值 -/
def placeCarrier:Pt p (Fin 3) (psIdl K fun _:EncodingVar r => m+1) :=
  fun v => aeval (aevalId p (fun _:EncodingVar r => m+1) K) (factorizationRelation r v)
/-- 用幂定义sm89 -/
def sm89 (D N κ k:ℕ) (τ:EncodingVar r → ℝ):ℕ → Submodule K (psIdl K fun _:EncodingVar r => m+1) :=
  null p K (m+1) k (placeCarrier p K r m) τ (stageBd D N κ τ)
    fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom K) (stageFac r j f))^stageMult r m D κ j f
end Prime
/-- 要求存在h满足有界条件 -/
def SpacePts (r m D N κ:ℕ):Prop :=
  ∀ (p:ℕ) [Fact p.Prime], r < p → κ < p → ∃ (h:MvPolynomial (Fin 2) (PFC p)) (δ:ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
    δ ≤ κ ∧ grpOver p _ (PFC p) h ∈ sm171 p (PFC p) r m D N*smDep p _ (PFC p) 1 δ
/-- 验证有理数域的SpacePts -/
def CardFac:Prop := ∀ (r m D i N:ℕ) (T:ℝ), 0 < T → 1 ≤ m → 1 ≤ i → 1 ≤ N →
  ChartPoly.ParTest 3 m D i N T → SpacePts r m D N (WittVan.fac5 2 m N)
/-- 定义PrCarrier2 -/
def PrCarrier2:Prop := ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] (r m:ℕ),
  (∀ (τ:EncodingVar r → ℝ) (γ:ℝ) (P:psIdl K (depA 2 (m+1))), P ∈ smDep p _ K (fun i => τ (.inl i)) γ →
    mvP118 p K r m P ∈ smDep p _ K τ γ) ∧
  ∀ f:MvPolynomial (Fin 2) K, mvP118 p K r m (grpOver p _ K f) = grpOver p _ K (rename Sum.inl f)
/-- 要求存在ψ满足有界条件 -/
def PrCarrier:Prop := ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] (r m:ℕ) (v:Fin 3) (e:Fin r),
  ∃ ψ:psIdl K (depA 3 (m+1)) →ₐ[K] psIdl K fun _:EncodingVar r => m+1,
    ψ (X (succPos m)) = X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ ∧
    (∀ (γ:ℝ) (Q:psIdl K (depA 3 (m+1))), 0 ≤ γ → Q ∈ smDep p _ K 1 γ → ψ Q ∈ smDep p _ K 1 ((r^2+1)*γ)) ∧
    ∀ P:psIdl K (depA 2 (m+1)), mvP118 p K r m P =
      ev K _ (Pt.map (ψ:_ →+* _) (sigA p K m v (e+1))+Pi.single (![0, 1, 0] v) (placeCarrier p K r m v)) P
/-- 要求ev属于smDep -/
def PrDep4:Prop := ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] (r m:ℕ),
  (∀ (v:Fin 3) (e:ℕ) (γ:ℝ) (P:psIdl K (depA 2 (m+1))), 0 ≤ γ → P ∈ smDep p _ K 1 γ →
    ev K _ (sigA p K m v e) P ∈ smDep p _ K 1 ((e+1)*γ)) ∧
  ∀ (γ:ℝ) (Q:psIdl K fun _:Fin 3 => m+1), 0 ≤ γ → Q ∈ smDep p _ K 1 γ →
    ev K _ (placeCarrier p K r m) Q ∈ smDep p _ K 1 ((r^2+1)*γ)
/-- 要求mvP118 p K r m P属于积 -/
def PrDep3:Prop := ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] (r m N G k:ℕ) (v:Fin 3) (e:Fin r) (g:ℝ)
  (P:psIdl K (depA 2 (m+1))), (r+2)^3*(N+1) ≤ k → P ∈ smDep p _ K 1 N → P ∈ sm122 p K m v (e+1) g →
  (G:ℝ)+(e+m+2) ≤ g → mvP118 p K r m P ∈
    (Submodule.span K {grpOver p _ K (X (.inr (.inr (v, e))))^G} ⊔ sm15 p K (m+1) k (placeCarrier p K r m)) *
      smDep p _ K 1 k
/-- 要求mvP118 p K r m P属于sm89 -/
def PrResolution:Prop := ∀ (p:ℕ) [Fact p.Prime] (K:Type) [Field K] (r m D N κ k:ℕ) (τ:EncodingVar r → ℝ), 1 ≤ m →
  2*D ≤ N → minSize r N κ ≤ k → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1/4) → ∀ P ∈ sm171 p K r m D N,
    mvP118 p K r m P ∈ sm89 p K r m D N κ k τ 1
/-- 要求grpOver属于sm89 -/
def PrCarrier3:Prop := ∀ (p:ℕ) [Fact p.Prime] (r m D N κ k:ℕ) (τ:EncodingVar r → ℝ), SpacePts r m D N κ →
  1 ≤ m → 2*D ≤ N → minSize r N κ ≤ k → k < p → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1/4) →
  grpOver p _ (PFC p) ((X (.inl 1)*(X (.inl 0)+X (.inl 1)))^(2*κ+1)) ∈ sm89 p (PFC p) r m D N κ k τ 2
/-- 要求存在w满足有界条件 -/
def PrBd:Prop := ∀ x r:ℕ, 0 < x → 0 < r → ∃ (w:ℕ) (u:Fin r → ℕ), x = w * ∏ e, u e^((e:ℕ)+1) ∧
  Pairwise (fun e e' => (u e).Coprime (u e')) ∧
  (1-2/r)*Real.log x-Real.log (AbcStatement.naturalRadical x) ≤ ∑ e:Fin r, (e:ℕ)*Real.log (u e)
/-- 定义Ar62 -/
def Ar62:Prop := ∀ (r k Q:ℕ) (J:ℝ), r^2+1 ≤ k → 2*Q ≤ J →
  (∀ v, CharZeroH k Q J (factorizationRelation r v)) ∧ ∀ j f, CharZeroH k Q J (stageFac r j f)
/-- 用r*D+2*D*(j*r)控制和 -/
def IsFirstAdmissible (j r m D N:ℕ):Prop := (N+12*(m+1)^2+1)*(j*r)+6*j*D ≤ r*D+2*D*(j*r)
/-- 要求存在z满足有界条件 -/
def SmallEncoding:Prop := ∀ (j r m D N κ k a b c:ℕ), 0 < j → 0 < r → 2*D ≤ N → IsFirstAdmissible j r m D N → minSize r N κ ≤ k →
  0 < a → a ≤ b → a.Coprime b → a+b = c → 4 ≤ c → Real.log (AbcStatement.naturalRadical (a*b*c)) ≤ (1-1/j)*Real.log c →
  ∃ (z:EncodingVar r → ℤ) (τ:EncodingVar r → ℝ), z (.inl 0) = a ∧ z (.inl 1) = b ∧
    (∀ l, 0 ≤ τ l ∧ Arithmetic.intHt (z l) ≤ τ l*(4*Real.log c) ∧ τ l ≤ 1/4) ∧ (∀ v, eval z (factorizationRelation r v) = 0) ∧
    ∀ s < 2, (∀ f, stageMult r m D κ s f ≤ k ∧ 0 < eval z (stageFac r s f) ∧ Arithmetic.intHt (eval z (stageFac r s f)) ≤ Real.log c) ∧
      Pairwise (fun f f' => IsCoprime (eval z (stageFac r s f)) (eval z (stageFac r s f'))) ∧ 0 ≤ stageBd D N κ τ s ∧
      stageBd D N κ τ s+1/k ≤ ∑ f, stageMult r m D κ s f*(Arithmetic.intHt (eval z (stageFac r s f))/(4*Real.log c))
/-- 用对数控制(1-1/j)*Real.log c -/
def LogAbove (j B:ℕ):Prop := ∀ a b c:ℕ, 0 < a → 0 < b → a.Coprime b → a+b = c → B ≤ Real.log c →
  (1-1/j)*Real.log c < Real.log (AbcStatement.naturalRadical (a*b*c))
/-- 要求LogAbove j B -/
def PlacePlace:Prop := ∀ j r m D N κ k B:ℕ, 0 < j → 0 < r → 1 ≤ m → 2*D ≤ N → IsFirstAdmissible j r m D N → minSize r N κ ≤ k →
  2 ≤ B → SpacePts r m D N κ → IntegerPrimeVanishingCriterion (EncodingVar r) (Fin 3) (Place r) (m+1) 2 k B B → LogAbove j B
/-- 验证有理数域的CardFac -/
def CardH:Prop := ChartPoly.PrP6 → WittVan.MvPIsHom → CardFac
/-- 要求PrCarrier→PrDep4→PrDep3 -/
def Ar16:Prop := PrCarrier → PrDep4 → PrDep3
/-- 验证有理数域的PrResolution -/
def Ar3:Prop := PrCarrier2 → PrDep3 → PrResolution
/-- 验证有理数域的PrCarrier3 -/
def Ar11:Prop := PrCarrier2 → PrResolution → PrCarrier3
/-- 要求PrBd→SmallEncoding -/
def SmallGrouping:Prop := PrBd → SmallEncoding
/-- 验证有理数域的PlacePlace -/
def Ar8:Prop := Ar62 → SmallEncoding → PrCarrier3 → PlacePlace
end Arithmetic.RationalAbc
end
end

/- P.M53227 -/
section
open MvPolynomial
open scoped BigOperators
namespace ExpBd.EffIneq.RationalAbc
open Arithmetic Arithmetic.RationalAbc
/-- 展开证naturalRadical保持乘法 -/
private lemma abcStmt9 {x y:ℕ} (h:x.Coprime y) :
    AbcStatement.naturalRadical (x*y) = AbcStatement.naturalRadical x*AbcStatement.naturalRadical y := by
  unfold AbcStatement.naturalRadical
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]
/-- 推出0<AbcStatement.naturalRadical x -/
private lemma naturalPos (x:ℕ):0 < AbcStatement.naturalRadical x :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
/-- 将intHt值化为Real.log x -/
private lemma logE3 {x:ℕ} (hx:0 < x):Arithmetic.intHt (x:ℤ) = Real.log x := by
  have:(1:ℝ) ≤ x := by exact_mod_cast hx
  simp [Arithmetic.intHt, max_eq_right this]
/-- 推出0≤Real.log x≤Real.log c -/
private lemma logNonneg55 {x c:ℕ} (hx:0 < x) (hxc:x ≤ c) :
    0 ≤ Real.log x ∧ Real.log x ≤ Real.log c := by
  have h1:(1:ℝ) ≤ x := by exact_mod_cast hx
  exact ⟨Real.log_nonneg h1, Real.log_le_log (by linarith) (by exact_mod_cast hxc)⟩
/-- 用Real.log x控制对数和 -/
private lemma infLeC {r x w:ℕ} {u:Fin r → ℕ} (hx:0 < x)
    (h:x = w * ∏ e, u e^((e:ℕ)+1)) :
    ∑ e:Fin r, (((e:ℕ):ℝ)+1)*Real.log (u e) ≤ Real.log x := by
  have hw:0 < w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h; omega
  have hu: ∀ e, 0 < u e := fun e => Nat.pos_of_ne_zero fun h0 => by
    have: ∏ e, u e^((e:ℕ)+1) = 0 := Finset.prod_eq_zero (Finset.mem_univ e) (by simp [h0])
    rw [this, mul_zero] at h; omega
  have hx':(x:ℝ) = w * ∏ e, (u e:ℝ)^((e:ℕ)+1) := by exact_mod_cast h
  have hu': ∀ e, (u e:ℝ)^((e:ℕ)+1) ≠ 0 := fun e => pow_ne_zero _
      (by exact_mod_cast (hu e).ne')
  rw [hx', Real.log_mul (by exact_mod_cast hw.ne') (Finset.prod_ne_zero_iff.mpr fun e _ => hu' e),
    Real.log_prod fun e _ => hu' e]
  simp only [Real.log_pow]
  push_cast
  have:0 ≤ Real.log w := Real.log_nonneg (by exact_mod_cast hw)
  linarith
/-- 用mpr推出SmallEncoding -/
theorem smallGrouping:SmallGrouping := by
  intro hS j r m D N κ k a b c hj hr hDN hMatBd hk ha hab hcop habc hc hradAux
  let x:Fin 3 → ℕ := ![a, b, c]
  have hx0:x 0 = a := rfl
  have hx1:x 1 = b := rfl
  have hx2:x 2 = c := rfl
  have hb:0 < b := lt_of_lt_of_le ha hab
  have hxpos: ∀ v, 0 < x v := by
    intro v; fin_cases v <;> simp [x] <;> omega
  have hxc: ∀ v, x v ≤ c := by
    intro v; fin_cases v <;> simp [x] <;> omega
  have hac:a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hbc:b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hPairwiseEqBy_2:Pairwise fun v v' => (x v).Coprime (x v') := by
    intro v v' hvv'
    fin_cases v <;> fin_cases v' <;> simp [x] at hvv' ⊢ <;>
      first | exact hcop | exact hcop.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
  choose W U hWU hxposA hLogBd59 using fun v => hS (x v) r (hxpos v) hr
  have hUniv13: ∀ v e, U v e ∣ x v := fun v e => by
    rw [hWU v]
    exact Dvd.dvd.mul_left ((dvd_pow_self (U v e) (Nat.succ_ne_zero _)).trans
      (Finset.dvd_prod_of_mem (fun e:Fin r => U v e^((e:ℕ)+1)) (Finset.mem_univ e))) _
  have hDvdRight2: ∀ v, W v ∣ x v := fun v => by rw [hWU v]; exact dvd_mul_right _ _
  let subringExt:EncodingVar r → ℕ := Sum.elim ![a, b] (Sum.elim W fun p => U p.1 p.2)
  have integer16: ∀ l, 0 < subringExt l ∧ subringExt l ≤ c := by
    rintro (i | v | ⟨v, e⟩)
    · fin_cases i
      · exact ⟨ha, show a ≤ c by omega⟩
      · exact ⟨hb, show b ≤ c by omega⟩
    · exact ⟨Nat.pos_of_dvd_of_pos (hDvdRight2 v) (hxpos v),
        (Nat.le_of_dvd (hxpos v) (hDvdRight2 v)).trans (hxc v)⟩
    · exact ⟨Nat.pos_of_dvd_of_pos (hUniv13 v e) (hxpos v),
        (Nat.le_of_dvd (hxpos v) (hUniv13 v e)).trans (hxc v)⟩
  have hlpAux: ∀ l, Arithmetic.intHt (subringExt l:ℤ) = Real.log (subringExt l) := fun l => logE3 (integer16 l).1
  have diffExp: ∀ l, 0 ≤ Real.log (subringExt l) ∧ Real.log (subringExt l) ≤ Real.log c :=
    fun l => logNonneg55 (integer16 l).1 (integer16 l).2
  have hInfPlace2: ∀ v e, 0 < U v e := fun v e => (integer16 (.inr (.inr (v, e)))).1
  have hLogEqFilter: ∀ v e, 0 ≤ Real.log (U v e) ∧ Real.log (U v e) ≤ Real.log c :=
    fun v e => diffExp (.inr (.inr (v, e)))
  have hL0Aux:0 < Real.log c := Real.log_pos (by exact_mod_cast (by omega:1 < c))
  have hLog131:0 < 4*Real.log c := by linarith
  have h8Aux:8 ≤ (r+2)^3*(N+1) := calc
    8 = 2^3 := by norm_num
    _ ≤ (r+2)^3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
  have hPowLeT_2:(4:ℝ) ≤ k := by unfold minSize at hk; exact_mod_cast (by omega:4 ≤ k)
  let τ:EncodingVar r → ℝ := Sum.elim (fun i => Real.log (subringExt (.inl i))/(4*Real.log c))
      fun _ => 1/4
  have hτ: ∀ l, 0 ≤ τ l ∧ Arithmetic.intHt (subringExt l:ℤ) ≤ τ l*(4*Real.log c) ∧ τ l ≤ 1/4 := by
    intro l
    rw [hlpAux]
    rcases l with i | l
    · simp only [τ, Sum.elim_inl]
      refine ⟨div_nonneg (diffExp _).1 hLog131.le, (div_mul_cancel₀ _ hLog131.ne').ge, ?_⟩
      rw [div_le_iff₀ hLog131]; linarith [(diffExp (.inl i)).2]
    · simp only [τ, Sum.elim_inr]
      exact ⟨by norm_num, by linarith [(diffExp (.inr l)).2], le_rfl⟩
  have hform: ∀ v, eval (fun l => (subringExt l:ℤ)) (abcFm r v) = x v := by
    intro v; fin_cases v <;> simp [abcFm, subringExt, x, ← habc]
  refine ⟨fun l => (subringExt l:ℤ), τ, rfl, rfl, hτ, ?_, ?_⟩
  · intro v
    rw [factorizationRelation, map_sub, hform v, hWU v]
    simp [subringExt]
  intro s hs
  obtain rfl | rfl:s = 0 ∨ s = 1 := by omega
  ·
    have hp0: ∀ (v:Fin 3) (e:Fin r),
        eval (fun l => (subringExt l:ℤ)) (stageFac r 0 (.inl (v, e))) = (U v e:ℤ) := by
      intro v e; simp [stageFac, subringExt]
    have hConstEqZero3: ∀ i:Fin 2, eval (fun l => (subringExt l:ℤ)) (stageFac r 0 (.inr i)) = 1 := by
      intro i; rw [show stageFac r 0 (.inr i) = 1 from rfl]; simp
    have hAlgNeFunc: ∀ i:Fin 2, stageMult r m D κ 0 (.inr i) = 0 := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (⟨v, e⟩ | i)
      · rw [hp0, logE3 (hInfPlace2 v e)]
        refine ⟨?_, by exact_mod_cast hInfPlace2 v e, (hLogEqFilter v e).2⟩
        show (e:ℕ)*D-4*(m+1)^2*((e:ℕ)+1) ≤ k
        have h1:(e:ℕ)*D ≤ r*(N+1) := Nat.mul_le_mul e.2.le (by omega)
        have h2:r ≤ (r+2)^3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
        have h3 := Nat.mul_le_mul_right (N+1) h2
        unfold minSize at hk
        omega
      · rw [hConstEqZero3, hAlgNeFunc]
        exact ⟨Nat.zero_le _, one_pos, by simpa [Arithmetic.intHt] using hL0Aux.le⟩
    · rintro (⟨v, e⟩ | i) (⟨v', e'⟩ | i') hff'
      · rw [hp0, hp0, Nat.isCoprime_iff_coprime]
        by_cases hvAux:v = v'
        · subst hvAux
          exact hxposA v fun h => hff' (by rw [h])
        · exact Nat.Coprime.coprime_dvd_right (hUniv13 v' e')
            (Nat.Coprime.coprime_dvd_left (hUniv13 v e) (hPairwiseEqBy_2 hvAux))
      · rw [hConstEqZero3]; exact isCoprime_one_right
      · rw [hConstEqZero3]; exact isCoprime_one_left
      · rw [hConstEqZero3]; exact isCoprime_one_left
    · show 0 ≤ (τ (.inl 0)+τ (.inl 1))*D+((N:ℝ)-2*D)/4
      have hMul148:(2*D:ℝ) ≤ N := by exact_mod_cast hDN
      exact add_nonneg (mul_nonneg (add_nonneg (hτ _).1 (hτ _).1) (Nat.cast_nonneg _))
        (div_nonneg (by linarith) (by norm_num))
    · show (Real.log (a:ℕ)/(4*Real.log c)+Real.log (b:ℕ)/(4*Real.log c))*D
          + ((N:ℝ)-2*D)/4+1/k ≤ _
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [hAlgNeFunc, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have htermA: ∀ (v:Fin 3) (e:Fin r),
          (((e:ℕ):ℝ)*D-4*((m:ℝ)+1)^2*(((e:ℕ):ℝ)+1))*Real.log (U v e) /
              (4*Real.log c)
            ≤ (stageMult r m D κ 0 (.inl (v, e)):ℝ) *
              (Arithmetic.intHt (eval (fun l => (subringExt l:ℤ)) (stageFac r 0 (.inl (v, e)))) /
                  (4*Real.log c)) := by
        intro v e
        rw [hp0, logE3 (hInfPlace2 v e)]
        have h':(e:ℕ)*D ≤ ((e:ℕ)*D-4*(m+1)^2*((e:ℕ)+1))+4*(m+1)^2 *
            ((e:ℕ)+1) :=
          le_tsub_add
        have h'':((e:ℕ):ℝ)*D ≤ (((e:ℕ)*D-4*(m+1)^2*((e:ℕ)+1):ℕ):ℝ)
            + 4*((m:ℝ)+1)^2*(((e:ℕ):ℝ)+1) := by exact_mod_cast h'
        have hE:((e:ℕ):ℝ)*D-4*((m:ℝ)+1)^2*(((e:ℕ):ℝ)+1)
            ≤ (stageMult r m D κ 0 (.inl (v, e)):ℝ) := by
          show _ ≤ (((e:ℕ)*D-4*(m+1)^2*((e:ℕ)+1):ℕ):ℝ)
          linarith
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hE (div_nonneg (hLogEqFilter v e).1 hLog131.le)
      refine le_trans ?_ (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun e _ => htermA v e)
      have hident: ∑ v, ∑ e:Fin r, (((e:ℕ):ℝ)*D-4*((m:ℝ)+1)^2 *
          (((e:ℕ):ℝ)+1))
            * Real.log (U v e)/(4*Real.log c)
          = (D * ∑ v, ∑ e:Fin r, ((e:ℕ):ℝ)*Real.log (U v e)
            - 4*((m:ℝ)+1)^2 * ∑ v, ∑ e:Fin r, (((e:ℕ):ℝ)+1)*Real.log (U v e))
            / (4*Real.log c) := by
        simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => by ring
      rw [hident, le_div_iff₀ hLog131]
      have hLog150:Real.log (AbcStatement.naturalRadical (a*b*c)) = Real.log (AbcStatement.naturalRadical a)+Real.log
          (AbcStatement.naturalRadical b)
          + Real.log (AbcStatement.naturalRadical c) := by
        have h := fun y => (Nat.cast_pos.mpr (naturalPos y):(0:ℝ) < AbcStatement.naturalRadical y)
        rw [abcStmt9 (Nat.Coprime.mul_right hac.symm hbc.symm).symm,
            abcStmt9 hcop]
        push_cast
        rw [Real.log_mul (mul_pos (h a) (h b)).ne' (h c).ne', Real.log_mul (h a).ne' (h b).ne']
      have hS1:(1-2/(r:ℝ))*(Real.log a+Real.log b+Real.log c)-Real.log
          (AbcStatement.naturalRadical (a*b*c))
          ≤ ∑ v, ∑ e:Fin r, ((e:ℕ):ℝ)*Real.log (U v e) := by
        have := Finset.sum_le_sum fun v (_:v ∈ Finset.univ) => hLogBd59 v
        rw [hLog150]
        simp only [Fin.sum_univ_three, hx0, hx1, hx2] at this ⊢
        linarith
      have hS2: ∑ v, ∑ e:Fin r, (((e:ℕ):ℝ)+1)*Real.log (U v e)
          ≤ Real.log a+Real.log b+Real.log c := by
        have := Finset.sum_le_sum fun v (_:v ∈ Finset.univ) => infLeC (hxpos v) (hWU v)
        simp only [Fin.sum_univ_three, hx0, hx1, hx2] at this ⊢
        linarith
      have hla := logNonneg55 ha (by omega:a ≤ c)
      have hlb := logNonneg55 hb (by omega:b ≤ c)
      have hj0:(0:ℝ) < j := by exact_mod_cast hj
      have hr0:(0:ℝ) < r := by exact_mod_cast hr
      have hPowEqBy_227:((N:ℝ)+12*((m:ℝ)+1)^2+1) *
          (j*r)+6*j*D ≤ r*D+2*D*(j*r) := by
        exact_mod_cast hMatBd
      have e1:((N:ℝ)+12*((m:ℝ)+1)^2+1+6*D/r)*(j*r)
          = ((N:ℝ)+12*((m:ℝ)+1)^2+1)*(j*r)+6*j*D := by
        field_simp
      have e2:((D:ℝ)/j+2*D)*(j*r) = r*D+2*D*(j*r) := by
        field_simp
      have hG:(N:ℝ)+12*((m:ℝ)+1)^2+1+6*D/r ≤ D/j+2*D :=
        le_of_mul_le_mul_right (by rw [e1, e2]; exact hPowEqBy_227) (mul_pos hj0 hr0)
      have hD0:(0:ℝ) ≤ D := Nat.cast_nonneg D
      have hn0Aux:(0:ℝ) ≤ ((m:ℝ)+1)^2 := by positivity
      have p1 := mul_le_mul_of_nonneg_left hS1 hD0
      have p2 := mul_le_mul_of_nonneg_left hradAux hD0
      have p3A := mul_le_mul_of_nonneg_left hS2 hn0Aux
      have primrecGtPair := mul_le_mul_of_nonneg_left (add_le_add hla.2 hlb.2) hn0Aux
      have primrecGt := mul_le_mul_of_nonneg_left (add_le_add hla.2 hlb.2) (div_nonneg hD0 hr0.le)
      have mulVecAddMulVecSmul := mul_le_mul_of_nonneg_left hG hL0Aux.le
      have baseA:4*(Real.log c*(k:ℝ)⁻¹) ≤ Real.log c := calc
        4*(Real.log c*(k:ℝ)⁻¹) ≤ k*(Real.log c*(k:ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right hPowLeT_2 (mul_nonneg hL0Aux.le (inv_nonneg.mpr (Nat.cast_nonneg _)))
        _ = Real.log c := by field_simp
      have eL:((Real.log (a:ℕ)/(4*Real.log c)+Real.log (b:ℕ)/(4*Real.log c))*D
          + ((N:ℝ)-2*D)/4+1/k)*(4*Real.log c)
          = (Real.log a+Real.log b)*D+((N:ℝ)-2*D)*Real.log c+4 *
              (Real.log c*(k:ℝ)⁻¹) := by
        field_simp
      rw [eL]
      simp only [div_eq_mul_inv] at p1 p2 primrecGt mulVecAddMulVecSmul
      linarith [p1, p2, p3A, primrecGtPair, primrecGt, mulVecAddMulVecSmul, baseA]
  ·
    have hp1: ∀ i:Fin 2, eval (fun l => (subringExt l:ℤ)) (stageFac r 1 (.inr i)) = (x i.succ:ℤ) := by
      intro i; exact hform _
    have hEval7: ∀ p:Fin 3 × Fin r, eval (fun l => (subringExt l:ℤ)) (stageFac r 1 (.inl p)) = 1 := by
      intro p; rw [show stageFac r 1 (.inl p) = 1 from rfl]; simp
    have hE1: ∀ p:Fin 3 × Fin r, stageMult r m D κ 1 (.inl p) = 0 := fun _ => rfl
    have hPowEqZero: ∀ i:Fin 2, stageMult r m D κ 1 (.inr i) = 3*κ+2 := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (p | i)
      · rw [hEval7, hE1]
        exact ⟨Nat.zero_le _, one_pos, by simpa [Arithmetic.intHt] using hL0Aux.le⟩
      · rw [hp1, hPowEqZero, logE3 (hxpos _)]
        refine ⟨?_, by exact_mod_cast hxpos _, (logNonneg55 (hxpos _) (hxc _)).2⟩
        unfold minSize at hk; omega
    · rintro (p | i) (p' | i') hff'
      · rw [hEval7]; exact isCoprime_one_left
      · rw [hEval7]; exact isCoprime_one_left
      · rw [hEval7]; exact isCoprime_one_right
      · rw [hp1, hp1, Nat.isCoprime_iff_coprime]
        exact hPairwiseEqBy_2 fun h => hff' (by rw [Fin.succ_injective _ h])
    · show (0:ℝ) ≤ (2*κ+1)/2
      positivity
    · show ((2:ℝ)*κ+1)/2+1/k ≤ _
      rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      simp only [hE1, hPowEqZero, hp1, Nat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
      rw [logE3 (hxpos _), logE3 (hxpos _)]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hx1, hx2]
      have hbbAux:c ≤ b*b := by nlinarith
      have hLogEqBy_78:Real.log c ≤ 2*Real.log b := by
        have:Real.log c ≤ Real.log ((b:ℝ)*b) :=
          Real.log_le_log (by exact_mod_cast (by omega:0 < c)) (by exact_mod_cast hbbAux)
        rw [Real.log_mul (by exact_mod_cast hb.ne') (by exact_mod_cast hb.ne')] at this
        linarith
      have e3A:((3*κ+2:ℕ):ℝ)*(Real.log b/(4*Real.log c))
          + ((3*κ+2:ℕ):ℝ)*(Real.log c/(4*Real.log c))
          = ((3:ℝ)*κ+2)*(Real.log b+Real.log c)/(4*Real.log c) := by
        push_cast; ring
      rw [e3A, le_div_iff₀ hLog131]
      have q1A:0 ≤ ((3:ℝ)*κ+2)*(2*Real.log b-Real.log c) := mul_nonneg
          (by positivity) (by linarith)
      have q2A:Real.log c*(1/k) ≤ Real.log c*(1/4) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) hPowLeT_2) hL0Aux.le
      have q3A:0 ≤ (κ:ℝ)*Real.log c := mul_nonneg (Nat.cast_nonneg _) hL0Aux.le
      nlinarith [q1A, q2A, q3A]
end ExpBd.EffIneq.RationalAbc
end

/- P.M03901 -/
section
open MvPolynomial
namespace ExpBd.EffIneq.RationalAbc
open Arithmetic Arithmetic.RationalAbc
open APF.PPM.WCP
/-- 把ev化为代数求值 -/
private theorem wittVecEqEval2 {ι:Type} (p:ℕ) [Fact p.Prime] (K:Type) [Field K]
    (m:ℕ) (z:ι → ℤ)
    (f:MvPolynomial ι K) :
    ev K (fun _:ι => m+1) (wittVec2 p K z) (grpOver p _ K f) = aeval (fun l => (z l:K)^p^m) f := by
  have h:(ev K (fun _:ι => m+1) (wittVec2 p K z)).comp (grpOver p _ K) = aeval
      (fun l => (z l:K)^p^m) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, grpOver, aeval_X, aeval_X, map_pow, Nat.add_sub_cancel]
    congr 1
    simp only [aevalId, WittVector.coeff_mk, Nat.zero_lt_succ, ↓reduceDIte]
    exact (depEqCoeff (wittVec2 p K z) _).trans (wittVecE8 z l)
  exact DFunLike.congr_fun h f
/-- 构造False所需见证 -/
private theorem logLeTrans2 (hS:Ar62) (hT:SmallEncoding) (hIooE:PrCarrier3)
    {j r m D N κ k B a b c:ℕ} (hj:0 < j) (hr:0 < r) (hm:1 ≤ m) (hDN:2*D ≤ N)
        (hG:IsFirstAdmissible j r m D N)
    (hk:minSize r N κ ≤ k) (hB:2 ≤ B) (hC:SpacePts r m D N κ)
    (placeCarrier_2:IntegerPrimeVanishingCriterion (EncodingVar r) (Fin 3) (Place r) (m+1) 2 k B B)
    (ha:0 < a) (hab:a ≤ b) (hcoAux:a.Coprime b) (hc:a+b = c) (hBc:(B:ℝ) ≤ Real.log c)
    (hradAux:Real.log (AbcStatement.naturalRadical (a*b*c)) ≤ (1-1/j)*Real.log c):False := by
  have hL:2 ≤ Real.log c := le_trans (by exact_mod_cast hB) hBc
  have hc0:(0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hc4Aux:4 ≤ c := by
    have h1:Real.exp 2 ≤ c := by
      rw [← Real.exp_log hc0]
      exact Real.exp_le_exp.2 hL
    have h2:(2:ℝ)+1 < Real.exp 2 := Real.add_one_lt_exp (by norm_num)
    have h3:(3:ℝ) < c := by linarith
    have h4:3 < c := by exact_mod_cast h3
    omega
  obtain ⟨z, τ, hza, hzb, hτ, hrel, hst⟩ := hT j r m D N κ k a b c hj hr hDN hG hk ha hab
      hcoAux hc hc4Aux hradAux
  have hk1Aux:r^2+1 ≤ k := by
    have h1:r^2+1 ≤ (r+2)^3 := by nlinarith [Nat.zero_le r]
    have h2:(r+2)^3 ≤ (r+2)^3*(N+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    unfold minSize at hk
    linarith
  have hValueEqZero_15:(1:ℝ) ≤ k := by exact_mod_cast le_trans (Nat.le_add_left 1 _) hk1Aux
  have toBlocks2 := hS r k B (4*Real.log c) hk1Aux (by linarith)
  have hb1:(1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hbc:(b:ℝ) ≤ c := by exact_mod_cast (show b ≤ c by omega)
  have hM0Aux:((b:ℤ)*c) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show b ≠ 0 by omega)) (by exact_mod_cast (show c ≠ 0 by omega))
  have hNormBd4:Arithmetic.intHt ((b:ℤ)*c) ≤ k*(4*Real.log c) := by
    have e:max 1 |(((b:ℤ)*c:ℤ):ℝ)| = (b:ℝ)*c := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact max_eq_right (by nlinarith)
    have hlb:Real.log b ≤ Real.log c := Real.log_le_log (by linarith) hbc
    unfold Arithmetic.intHt
    rw [e, Real.log_mul (by positivity) (by positivity)]
    nlinarith
  obtain ⟨p, hp, hPDvdM, hkp, hF⟩ := placeCarrier_2 (4*Real.log c) z (factorizationRelation r) (stageFac r)
      (stageMult r m D κ) τ
    (stageBd D N κ τ) ((b:ℤ)*c) (by linarith) (fun l => ⟨(hτ l).2.1, (hτ l).2.2⟩)
    (fun i => ⟨toBlocks2.1 i, hrel i⟩)
    (fun s hs => by
      obtain ⟨h1, h2, h3, h4⟩ := hst s hs
      exact ⟨fun f => ⟨toBlocks2.2 s f, (h1 f).1, (h1 f).2.1, by linarith [(h1 f).2.2]⟩, h2, h3, h4⟩)
    hM0Aux hNormBd4
  have hK := hIooE p r m D N κ k τ hC hm hDN hk hkp (fun l => ⟨(hτ l).1, (hτ l).2.2⟩)
  have h0 := hF _ hK
  rw [wittVecEqEval2] at h0
  simp only [map_pow, map_mul, map_add, aeval_X, hza, hzb] at h0
  have hpb: ¬ (p:ℤ) ∣ b := fun h => hPDvdM (dvd_mul_of_dvd_left h _)
  have hpc: ¬ (p:ℤ) ∣ c := fun h => hPDvdM (dvd_mul_of_dvd_right h _)
  have hValueEqZero_18:((b:ℤ):APF.ResGeo.PFC p) ≠ 0 := mt
      (CharP.intCast_eq_zero_iff (APF.ResGeo.PFC p) p _).1 hpb
  have hcKAux:((a:ℤ):APF.ResGeo.PFC p)^p^m +
      ((b:ℤ):APF.ResGeo.PFC p)^p^m ≠ 0 := by
    have e:(a:ℤ)+b = c := by exact_mod_cast hc
    rw [← add_pow_char_pow, ← Int.cast_add, e]
    exact pow_ne_zero _ (mt (CharP.intCast_eq_zero_iff (APF.ResGeo.PFC p) p _).1 hpc)
  exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hValueEqZero_18) hcKAux) h0
/-- 用logLeTrans2推出PlacePlace -/
theorem logcertificate:Ar8 := by
  intro hS hT hIooE j r m D N κ k B hj hr hm hDN hG hk hB hC placeCarrier_2 a b c ha hb hcoAux hc hBc
  by_contra hrad'
  have hradAux := not_lt.1 hrad'
  rcases le_total a b with hab | hba
  · exact logLeTrans2 hS hT hIooE hj hr hm hDN hG hk hB hC placeCarrier_2 ha hab hcoAux hc hBc hradAux
  · refine logLeTrans2 hS hT hIooE hj hr hm hDN hG hk hB hC placeCarrier_2 hb hba hcoAux.symm (by omega) hBc ?_
    rwa [mul_comm b a]
end ExpBd.EffIneq.RationalAbc
end
