import Conjectures.Goldbach.AlreadRothThreshold.MatrixProductBounds
import Conjectures.Goldbach.AlreadRothThreshold.FilteredCoordinateTranslations
import Conjectures.Goldbach.AlreadRothThreshold.WittMonomialDegrees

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


/- 二元型与有理近似的系数界。 -/
/- P.M97282 -/
section
section
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial
/-- 取二元型值中的求值 -/
def optionLeftEqEval2 (Φ: MvPolynomial (Fin 2) ℤ) (x y: ℤ): ℤ := eval ![x, y] Φ
/-- 取二元型值中的绝对值和 -/
def IsOpenIsConnected (Φ: MvPolynomial (Fin 2) ℤ): ℝ := ∑ m ∈ Φ.support, |(Φ.coeff m: ℝ)|
/-- 用绝对值和定义coeffNorm -/
def coeffNorm (f: Polynomial ℤ): ℝ := ∑ i ∈ f.support, |(f.coeff i: ℝ)|
end Arithmetic.Roth
end
end
end

/- P.M05058 -/
section
section
namespace Arithmetic.Roth
end Arithmetic.Roth
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial
/-- 用差定义mvPAux116 -/
def mvPAux116 (Φ: MvPolynomial (Fin 2) ℤ): Unit → MvPolynomial (Fin 3) ℤ :=
  fun _ => X 2 - rename (Fin.castSucc: Fin 2 → Fin 3) Φ
/-- 用向量定义matA65 -/
def matA65 (Φ: MvPolynomial (Fin 2) ℤ) (x y: ℤ): Fin 3 → ℤ := ![x, y, optionLeftEqEval2 Φ x y]
end Arithmetic.Roth
end
end
end

/- P.M21204 -/
section
section
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial
/-- 用最大值定义max14 -/
def max14 (x y: ℤ): ℝ := max |(x: ℝ)| |(y: ℝ)|
/-- 要求二元型值中F齐次 -/
def IsHomSquarefree (d: ℕ) (F: MvPolynomial (Fin 2) ℤ): Prop :=
  F.IsHomogeneous d ∧ Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)
/-- 用对数控制积 -/
def DerLam2 (d: ℕ) (κ β C: ℝ) (F: MvPolynomial (Fin 2) ℤ): Prop :=
  ∀ x y: ℤ, IsCoprime x y → optionLeftEqEval2 F x y ≠ 0 → C * (1 + Real.log (IsOpenIsConnected F)) ≤ Real.log (max14 x y) →
    ((d: ℝ) - κ - β) * Real.log (max14 x y) < Real.log |(optionLeftEqEval2 F x y: ℝ)|
/-- 给出二元型值条件 -/
def IsRothAdmissible (n d: ℕ) (κ: ℝ): Prop := 2 ≤ κ ∧ (d: ℝ) * (4 * (κ - 1))^n ≤ κ^(2 * n)
/-- 验证二元型值的DerLam2 -/
def BinFmBd (C: ℕ → ℕ → ℕ → ℕ): Prop :=
  ∀ n d t: ℕ, 2 ≤ n → 3 ≤ d → ∀ κ: ℝ, IsRothAdmissible n d κ → 1 / ((t: ℝ) + 1) ≤ d - κ →
    ∀ F: MvPolynomial (Fin 2) ℤ, IsHomSquarefree d F → DerLam2 d κ (1 / ((t: ℝ) + 1)) (C n d t) F
/-- 用绝对值控制(y:ℝ)^(-2-ε) -/
def RothAt (d: ℕ) (ε C: ℝ): Prop :=
  ∀ f: Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α: ℝ, Polynomial.aeval α f = 0 → ∀ x y: ℤ, 0 < y → C * (1 + Real.log (coeffNorm f)) ≤ Real.log y →
      (y: ℝ)^(-2 - ε) < |α - x / y|
/-- 验证二元型值的RothAt -/
def RothThresholds (C: ℕ → ℕ → ℕ): Prop := ∀ d t: ℕ, 2 ≤ d → RothAt d (1 / ((t: ℝ) + 1)) (C d t)
end Arithmetic.Roth
end
end
end

/- P.M40701 -/
section
section
noncomputable section
namespace ExpBd.OneLeAbsAbs
open Arithmetic Arithmetic.Roth
open MvPolynomial
/-- 用系数和定义mvP191 -/
def mvP191 (d: ℕ) (f: Polynomial ℤ): MvPolynomial (Fin 2) ℤ :=
  ∑ i ∈ f.support, C (f.coeff i) * X 0^i * X 1^(d - i)
/-- 取mvPPoly16为finSuccEquiv ℚ 1 -/
def mvPPoly16: MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 1) ℚ) :=
  finSuccEquiv ℚ 1
/-- 化简证明mvPEqSupp13 -/
theorem mvPEqSupp13 (d: ℕ) (f: Polynomial ℤ) (x y: ℤ) :
    optionLeftEqEval2 (mvP191 d f) x y = ∑ i ∈ f.support, f.coeff i * x^i * y^(d - i) := by
  simp [optionLeftEqEval2, mvP191, map_sum, Matrix.cons_val_zero, Matrix.cons_val_one]
/-- 由mvPEqSupp13推得mvPEqHom2 -/
theorem mvPEqHom2 {K: Type*} [Field K] {d: ℕ} {f: Polynomial ℤ}
    (hd: f.natDegree ≤ d)
    (x y: ℤ) (hy: (y: K) ≠ 0) :
    ((optionLeftEqEval2 (mvP191 d f) x y: ℤ): K) = (y: K)^d * (f.map (Int.castRingHom K)).eval
        ((x: K) / y) := by
  rw [mvPEqSupp13, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
      Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have hi2Aux: i ≤ d := (Polynomial.le_natDegree_of_mem_supp i hi).trans hd
  have distA13: (y: K)^d = (y: K)^i * (y: K)^(d - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi2Aux]
  rw [distA13, div_pow]
  simp only [eq_intCast]
  field_simp
/-- 逐项，将mvP191 d f展开为系数和 -/
theorem mvPEqSupp10 (d: ℕ) (f: Polynomial ℤ) :
    mvP191 d f =
      ∑ i ∈ f.support, monomial (Finsupp.single 0 i + Finsupp.single 1 (d - i)) (f.coeff i) := by
  unfold mvP191
  apply Finset.sum_congr rfl
  intro i _

  rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial, mul_one, mul_one]

/-- 反证，把系数化为f.coeff k -/
theorem mvPEqCoeff16 (d: ℕ) (f: Polynomial ℤ) (k: ℕ) :
    (mvP191 d f).coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) = f.coeff k := by
  rw [mvPEqSupp10, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    rw [ite_eq_right]
    intro h
    apply hik
    have := congrArg (fun m: Fin 2 →₀ ℕ => m 0) h
    simpa using this
  · intro hk
    have: f.coeff k = 0 := by
      by_contra h
      exact hk (Polynomial.mem_support_iff.mpr h)
    simp [this]
/-- 由sum_subset推得mvPEqNorm -/
theorem mvPEqNorm (d: ℕ) (f: Polynomial ℤ): IsOpenIsConnected (mvP191 d f) = coeffNorm f := by
  have hinj: ∀ i ∈ f.support, ∀ j ∈ f.support,
      (Finsupp.single (0: Fin 2) i + Finsupp.single 1 (d - i)) =
        Finsupp.single (0: Fin 2) j + Finsupp.single 1 (d - j) → i = j := by
    intro i _ j _ h
    have := congrArg (fun m: Fin 2 →₀ ℕ => m 0) h
    simpa using this
  have hsub: (mvP191 d f).support ⊆
      f.support.image (fun i => Finsupp.single (0: Fin 2) i + Finsupp.single 1 (d - i)) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, mvPEqSupp10, coeff_sum] at hm
    obtain ⟨i, hi, hNeA⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [coeff_monomial] at hNeA
    split_ifs at hNeA with h
    · exact Finset.mem_image.mpr ⟨i, hi, h⟩
    · exact absurd rfl hNeA
  unfold IsOpenIsConnected coeffNorm
  rw [Finset.sum_subset hsub (fun m _ hm => by
    rw [MvPolynomial.mem_support_iff, not_not] at hm
    simp [hm])]
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro i _
  rw [mvPEqCoeff16]
/-- 整数运算得(mvP191 d f).IsHomogeneous d -/
theorem mvPIsHom12 {d: ℕ} {f: Polynomial ℤ} (hd: f.natDegree ≤ d) :
    (mvP191 d f).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro i hi
  have hi2Aux: i ≤ d := (Polynomial.le_natDegree_of_mem_supp i hi).trans hd
  have h := ((isHomogeneous_C (σ := Fin 2) (f.coeff i)).mul
      (isHomogeneous_X_pow (R := ℤ) (0: Fin 2) i)).mul
    (isHomogeneous_X_pow (R := ℤ) (1: Fin 2) (d - i))
  have e: 0 + i + (d - i) = d := by omega
  rwa [e] at h
/-- 将映射展开为系数和 -/
theorem mvPEqSupp6 (d: ℕ) (f: Polynomial ℤ) :
    MvPolynomial.map (Int.castRingHom ℚ) (mvP191 d f) =
      ∑ i ∈ f.support, C (f.coeff i: ℚ) * X 0^i * X 1^(d - i) := by
  simp [mvP191, map_sum]
/-- 环化简，将mvPPoly16化为积 -/
theorem powEqPoly (a: ℚ) (i j: ℕ) :
    mvPPoly16 (C a * X 0^i * X 1^j) = Polynomial.C (C a * X 0^j) * Polynomial.X^i := by
  have h0: mvPPoly16 (X 0) = Polynomial.X := finSuccEquiv_X_zero
  have h1: mvPPoly16 (X 1) = Polynomial.C (X 0) := by
    rw [show (1: Fin 2) = Fin.succ 0 from rfl]
    exact finSuccEquiv_X_succ
  have hc: mvPPoly16 (C a) = Polynomial.C (C a) := by


    have h := mvPPoly16.commutes a
    rw [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] at h
    exact h

  rw [map_mul, map_mul, map_pow, map_pow, h0, h1, hc, Polynomial.C_mul, Polynomial.C_pow]
  ring
/-- 反证证映射无平方因子 -/
theorem squarefreeMvP {d: ℕ} {f: Polynomial ℤ} (hd: f.natDegree = d)
    (hirr: Irreducible (f.map (Int.castRingHom ℚ))) :
    Squarefree (MvPolynomial.map (Int.castRingHom ℚ) (mvP191 d f)) := by
  have rEqZero: f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  obtain ⟨P, hPdef⟩: ∃ P, P = mvPPoly16
      (MvPolynomial.map (Int.castRingHom ℚ) (mvP191 d f)) :=
    ⟨_, rfl⟩
  have hP: P = ∑ i ∈ f.support, Polynomial.C
      (C (f.coeff i: ℚ) * X 0^(d - i)) * Polynomial.X^i := by
    rw [hPdef, mvPEqSupp6, map_sum]
    simp only [powEqPoly]
  have hPc: ∀ k, P.coeff k = C (f.coeff k: ℚ) * X 0^(d - k) := by
    intro k
    rw [hP, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hk: k ∈ f.support
    · simp [hk]
    · have: f.coeff k = 0 := by
        by_contra h
        exact hk (Polynomial.mem_support_iff.mpr h)
      simp [hk, this]
  have hfd: (f.coeff d: ℚ) ≠ 0 := by
    have: f.coeff d ≠ 0 := by
      rw [← hd]
      exact Polynomial.leadingCoeff_ne_zero.mpr rEqZero
    exact_mod_cast this
  have hNatLeN: P.natDegree = d := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      have: f.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [hd]; exact_mod_cast hk)
      rw [hPc, this]
      simp
    · rw [hPc, Nat.sub_self, pow_zero, mul_one]
      simpa using hfd
  have hLeadingCoeffEqCoeff_2: P.leadingCoeff = C (f.coeff d: ℚ) := by
    rw [Polynomial.leadingCoeff, hNatLeN, hPc, Nat.sub_self, pow_zero, mul_one]
  have hAsIdealIff: IsUnit P.leadingCoeff := by
    rw [hLeadingCoeffEqCoeff_2]
    exact (isUnit_iff_ne_zero.mpr hfd).map C
  have hSrGtMvP: P.map (MvPolynomial.eval fun _: Fin 1 => (1: ℚ)) = f.map (Int.castRingHom ℚ) := by
    ext k
    rw [Polynomial.coeff_map, hPc, Polynomial.coeff_map]
    simp
  intro a ha
  obtain ⟨b, hb⟩ := ha
  obtain ⟨A, hAEqAdd⟩: ∃ A, A = mvPPoly16 a := ⟨_, rfl⟩
  have hA: P = A * A * mvPPoly16 b := by
    rw [hPdef, hb, map_mul, map_mul, hAEqAdd]
  have hYMem: IsUnit A.leadingCoeff := by
    apply isUnit_of_dvd_unit _ hAsIdealIff
    exact ⟨A.leadingCoeff * (mvPPoly16 b).leadingCoeff, by
      rw [hA, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul]
      ring⟩
  have hm: (A.map (MvPolynomial.eval fun _: Fin 1 => (1: ℚ))) *
      (A.map (MvPolynomial.eval fun _: Fin 1 => (1: ℚ)))
      ∣ f.map (Int.castRingHom ℚ) :=
    ⟨(mvPPoly16 b).map (MvPolynomial.eval fun _: Fin 1 => (1: ℚ)), by
      rw [← hSrGtMvP, hA, Polynomial.map_mul, Polynomial.map_mul]⟩
  have hu := hirr.squarefree _ hm
  have hdegAux: (A.map (MvPolynomial.eval fun _: Fin 1 => (1: ℚ))).natDegree = A.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _
        (hYMem.map (MvPolynomial.eval fun _: Fin 1 => (1: ℚ))).ne_zero
  have h0: A.natDegree = 0 := by
    rw [← hdegAux]
    exact Polynomial.natDegree_eq_zero_of_isUnit hu
  have hIsUnitEqBy_12: IsUnit A := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    apply Polynomial.isUnit_C.mpr
    have: A.leadingCoeff = A.coeff 0 := by rw [Polynomial.leadingCoeff, h0]
    rwa [← this]
  rw [hAEqAdd] at hIsUnitEqBy_12
  simpa using hIsUnitEqBy_12.map mvPPoly16.symm
/-- 由h0推得mvPNeZero10 -/
theorem mvPNeZero10 {d: ℕ} {f: Polynomial ℤ} (hd: f.natDegree = d) (h2: 2 ≤ d)
    (hirr: Irreducible (f.map (Int.castRingHom ℚ))) (x y: ℤ) (hy: y ≠ 0) :
    optionLeftEqEval2 (mvP191 d f) x y ≠ 0 := by
  intro h0
  have hyqAux: (y: ℚ) ≠ 0 := by exact_mod_cast hy
  have h := mvPEqHom2 (K := ℚ) hd.le x y hyqAux
  rw [h0, Int.cast_zero] at h
  have oneLeExpExp: (f.map (Int.castRingHom ℚ)).IsRoot ((x: ℚ) / y) :=
    (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hyqAux)
  have h1 := Polynomial.degree_eq_one_of_irreducible_of_root hirr oneLeExpExp
  have hdegAux: (f.map (Int.castRingHom ℚ)).natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ))]
    exact hd
  rw [Polynomial.degree_eq_natDegree hirr.ne_zero, hdegAux] at h1
  have: d = 1 := by exact_mod_cast h1
  omega
/-- 将求值展开为系数和 -/
theorem castEqSupp (f: Polynomial ℤ) (z: ℝ) :
    (f.map (Int.castRingHom ℝ)).eval z = ∑ i ∈ f.support, (f.coeff i: ℝ) * z^i := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simp
/-- 分类得|α|≤coeffNorm f -/
theorem cofBd {f: Polynomial ℤ} {d: ℕ} (hd: f.natDegree = d) (hd1Aux: 1 ≤ d) (hf: f ≠ 0)
    (hL: 1 ≤ coeffNorm f) {α: ℝ} (hα: (f.map (Int.castRingHom ℝ)).eval α = 0): |α| ≤ coeffNorm f := by
  by_cases h1: |α| ≤ 1
  · linarith
  push Not at h1
  have hdm: d ∈ f.support := by
    rw [← hd]
    exact Polynomial.natDegree_mem_support_of_ne_zero hf
  rw [castEqSupp, ← Finset.add_sum_erase _ _ hdm] at hα
  have hcd: f.coeff d ≠ 0 := by
    rw [← hd]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf
  have hfd: 1 ≤ |(f.coeff d: ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hcd
  have key: |α| ^ d ≤ (∑ i ∈ f.support.erase d, |(f.coeff i: ℝ)|) * |α| ^ (d - 1) := by
    calc |α| ^ d ≤ |(f.coeff d: ℝ)| * |α| ^ d := le_mul_of_one_le_left
           (pow_nonneg (abs_nonneg _) _) hfd
      _ = |(f.coeff d: ℝ) * α^d| := by rw [abs_mul, abs_pow]
      _ = |∑ i ∈ f.support.erase d, (f.coeff i: ℝ) * α^i| := by
          rw [eq_neg_of_add_eq_zero_left hα, abs_neg]
      _ ≤ ∑ i ∈ f.support.erase d, |(f.coeff i: ℝ) * α^i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ f.support.erase d, |(f.coeff i: ℝ)| * |α| ^ (d - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul, abs_pow]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have hi1: i ≠ d := Finset.ne_of_mem_erase hi
          have hi2Aux: i ≤ d := by
            have := Polynomial.le_natDegree_of_mem_supp i (Finset.mem_of_mem_erase hi)
            omega
          exact pow_le_pow_right₀ h1.le (by omega)
      _ = _ := by rw [Finset.sum_mul]
  have hsum: ∑ i ∈ f.support.erase d, |(f.coeff i: ℝ)| ≤ coeffNorm f := by
    unfold coeffNorm
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ => abs_nonneg _)
  have hpos: 0 < |α| ^ (d - 1) := pow_pos (by linarith) _
  have hsplit: |α| ^ d = |α| * |α| ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h3: |α| * |α| ^ (d - 1) ≤ coeffNorm f * |α| ^ (d - 1) := by
    rw [← hsplit]
    exact key.trans (mul_le_mul_of_nonneg_right hsum hpos.le)
  exact le_of_mul_le_mul_right h3 hpos
/-- 线性组合得|u^i-v^i|≤i*R^i*|u-v| -/
theorem powBd515 {u v R: ℝ} (hR: 1 ≤ R) (hu: |u| ≤ R) (hvAux: |v| ≤ R) :
    ∀ i: ℕ, |u^i - v^i| ≤ i * R^i * |u - v|
  | 0 => by simp
  | i + 1 => by
    have ih := powBd515 hR hu hvAux i
    have e: u^(i + 1) - v^(i + 1) = u * (u^i - v^i) + v^i * (u - v) := by ring
    have hviAux: |v^i| ≤ R^i := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hvAux i
    have hCastSucc2: 0 ≤ R^i * |u - v| := mul_nonneg (pow_nonneg (by linarith) _) (abs_nonneg _)
    have h3: R^i * |u - v| ≤ R^i * |u - v| * R := le_mul_of_one_le_right hCastSucc2 hR
    rw [e]
    calc |u * (u^i - v^i) + v^i * (u - v)| ≤ |u| * |u^i - v^i| + |v^i| * |u - v| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ R * (i * R^i * |u - v|) + R^i * |u - v| := add_le_add (mul_le_mul hu ih (abs_nonneg _) (by linarith))
            (mul_le_mul_of_nonneg_right hviAux (abs_nonneg _))
      _ ≤ ((i + 1: ℕ): ℝ) * R^(i + 1) * |u - v| := by
          push_cast
          rw [pow_succ]
          nlinarith [h3]
/-- 用差控制两项之差 -/
theorem castRHEval {f: Polynomial ℤ} {d: ℕ} (hd: f.natDegree = d) {u v R: ℝ} (hR: 1 ≤ R)
    (hu: |u| ≤ R) (hvAux: |v| ≤ R) :
    |(f.map (Int.castRingHom ℝ)).eval u - (f.map (Int.castRingHom ℝ)).eval v| ≤
      d * coeffNorm f * R^d * |u - v| := by
  rw [castEqSupp, castEqSupp, ← Finset.sum_sub_distrib]
  calc |∑ i ∈ f.support, ((f.coeff i: ℝ) * u^i - (f.coeff i: ℝ) * v^i)|
      ≤ ∑ i ∈ f.support, |(f.coeff i: ℝ) * u^i - (f.coeff i: ℝ) * v^i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ f.support, |(f.coeff i: ℝ)| * (d * R^d * |u - v|) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← mul_sub, abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hi2Aux: i ≤ d := by
          have := Polynomial.le_natDegree_of_mem_supp i hi
          omega
        calc |u^i - v^i| ≤ i * R^i * |u - v| := powBd515 hR hu hvAux i
          _ ≤ d * R^d * |u - v| := by
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact mul_le_mul (by exact_mod_cast hi2Aux) (pow_le_pow_right₀ hR hi2Aux)
              (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
    _ = d * coeffNorm f * R^d * |u - v| := by
        rw [← Finset.sum_mul]
        unfold coeffNorm
        ring
end ExpBd.OneLeAbsAbs
end
end
end

/- P.M94612 -/
section
section
namespace ExpBd.OneLeAbsAbs
open Arithmetic Arithmetic.Roth
/-- 转换数域得1≤IsOpenIsConnected F -/
theorem oneBd28 {F: MvPolynomial (Fin 2) ℤ} (hF: F ≠ 0): 1 ≤ IsOpenIsConnected F := by
  obtain ⟨m, hm⟩: F.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hF (MvPolynomial.support_eq_empty.mp h)
  have hc: F.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have h1: (1: ℝ) ≤ |(F.coeff m: ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hc
  unfold IsOpenIsConnected
  exact h1.trans
      (Finset.single_le_sum (f := fun m => |(F.coeff m: ℝ)|) (fun _ _ => abs_nonneg _) hm)
end ExpBd.OneLeAbsAbs
end
end

/- P.M13979 -/
section
section
noncomputable section
namespace ExpBd.RothTheorem
open Arithmetic Arithmetic.Roth MvPolynomial
/-- 用积控制绝对值 -/
theorem mvPNorm {d: ℕ} {f: Polynomial ℤ} (hfd: f.natDegree = d) (hd: 2 ≤ d)
    (hirr: Irreducible (f.map (Int.castRingHom ℚ))) {α: ℝ} (hα: Polynomial.aeval α f = 0) {x y :
        ℤ}
    (hy: 0 < y) (h1: |α - x / y| ≤ 1) :
    |((optionLeftEqEval2 (OneLeAbsAbs.mvP191 d f) x y: ℤ): ℝ)| ≤
      (y: ℝ)^d * (d * coeffNorm f * (coeffNorm f + 1)^d * |α - x / y|) := by
  have rEqZero: f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY: (0: ℝ) < y := by exact_mod_cast hy
  have hF0: optionLeftEqEval2 (OneLeAbsAbs.mvP191 d f) x y ≠ 0 :=
      OneLeAbsAbs.mvPNeZero10 hfd hd hirr x y hy.ne'
  have hL1Aux: 1 ≤ coeffNorm f := by
    rw [← OneLeAbsAbs.mvPEqNorm d f]
    apply OneLeAbsAbs.oneBd28
    intro h
    apply hF0
    rw [h]
    simp [optionLeftEqEval2]
  have hCastHom3: (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have eNNRealOfReal_10: |α| ≤ coeffNorm f := OneLeAbsAbs.cofBd hfd (by omega) rEqZero hL1Aux hCastHom3
  have hrR: |(x: ℝ) / y| ≤ coeffNorm f + 1 := by
    have h := abs_add_le α ((x: ℝ) / y - α)
    rw [show α + ((x: ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
    linarith
  have hlip := OneLeAbsAbs.castRHEval hfd
      (by linarith: (1: ℝ) ≤ coeffNorm f + 1) hrR (by linarith: |α| ≤ coeffNorm f
      + 1)
  rw [hCastHom3, sub_zero, abs_sub_comm ((x: ℝ) / y) α] at hlip
  have hvAux := OneLeAbsAbs.mvPEqHom2 (K := ℝ) hfd.le x y hY.ne'
  rw [hvAux, abs_mul, abs_pow, abs_of_pos hY]
  exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le _)
/-- 用两项之差控制商 -/
theorem cofLeSub {d: ℕ} {f: Polynomial ℤ} (hfd: f.natDegree = d) (hd: 2 ≤ d)
    (hirr: Irreducible (f.map (Int.castRingHom ℚ))) {α: ℝ} (hα: Polynomial.aeval α f = 0) {x y :
        ℤ}
    (hy: 0 < y) (h1: |α - x / y| ≤ 1) :
    1 / ((d: ℝ) * coeffNorm f * (coeffNorm f + 1)^d * (y: ℝ)^d) ≤ |α - x / y| := by
  have hY: (0: ℝ) < y := by exact_mod_cast hy
  have hF0: optionLeftEqEval2 (OneLeAbsAbs.mvP191 d f) x y ≠ 0 :=
      OneLeAbsAbs.mvPNeZero10 hfd hd hirr x y hy.ne'
  have hL1Aux: 1 ≤ coeffNorm f := by
    rw [← OneLeAbsAbs.mvPEqNorm d f]
    apply OneLeAbsAbs.oneBd28
    intro h
    apply hF0
    rw [h]
    simp [optionLeftEqEval2]
  have hDPos: (0: ℝ) < d := by exact_mod_cast (by omega: 0 < d)
  have hCofEqPos: 0 < (d: ℝ) * coeffNorm f * (coeffNorm f + 1)^d * (y: ℝ)^d := by
    have: (0: ℝ) < coeffNorm f + 1 := by linarith
    have: (0: ℝ) < coeffNorm f := by linarith
    positivity
  have honeA: (1: ℝ) ≤ |((optionLeftEqEval2 (OneLeAbsAbs.mvP191 d f) x y: ℤ): ℝ)| := by
    have := Int.one_le_abs hF0
    rw [← Int.cast_abs]
    exact_mod_cast this
  rw [div_le_iff₀ hCofEqPos]
  calc (1: ℝ) ≤ |((optionLeftEqEval2 (OneLeAbsAbs.mvP191 d f) x y: ℤ): ℝ)| := honeA
    _ ≤ (y: ℝ)^d * (d * coeffNorm f * (coeffNorm f + 1)^d * |α - x / y|) :=
        mvPNorm hfd hd hirr hα hy h1
    _ = |α - x / y| * ((d: ℝ) * coeffNorm f * (coeffNorm f + 1)^d * (y: ℝ)^d) := by ring
end ExpBd.RothTheorem
end
end
end

/- P.M30137 -/
section
section
noncomputable section
namespace ExpBd.RothTheorem
open Arithmetic Arithmetic.Roth
namespace IsHomSquarefree
open Polynomial
/-- 推出Finsupp.cons k m 1=m 0 -/
theorem finsupp83 (k: ℕ) (m: Fin 1 →₀ ℕ): Finsupp.cons k m 1 = m 0 :=
    Finsupp.cons_succ 0 k m
/-- 将weight值化为μ 0+μ 1 -/
theorem add587 (μ: Fin 2 →₀ ℕ): Finsupp.weight (1: Fin 2 → ℕ) μ = μ 0 + μ 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
/-- 将weight值化为k+m 0 -/
theorem finsuppEqAdd9 (k: ℕ) (m: Fin 1 →₀ ℕ) :
    Finsupp.weight (1: Fin 2 → ℕ) (Finsupp.cons k m) = k + m 0 := by
  rw [add587, Finsupp.cons_zero, finsupp83]
/-- 将weight值化为m 0:ℤ -/
theorem finsupp54 (m: Fin 1 →₀ ℕ): Finsupp.weight (fun _: Fin 1 => (1: ℤ)) m =
    (m 0: ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp
/-- 由finsuppEqAdd9推得mvPGtSub -/
theorem mvPGtSub {R: Type*} [CommRing R] {d: ℕ} {F: MvPolynomial (Fin 2) R}
    (hF: F.IsHomogeneous d) (k: ℕ) :
    ((MvPolynomial.finSuccEquiv R 1 F).coeff k).IsWeightedHomogeneous (fun _: Fin 1 => (1: ℤ))
      ((d: ℤ) - k) := by
  intro m hm
  rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hm
  have h: Finsupp.weight (1: Fin 2 → ℕ) (Finsupp.cons k m) = d := hF hm
  rw [finsuppEqAdd9] at h
  rw [finsupp54]
  omega
/-- 反证证系数为零 -/
theorem mvPEqZero12 {R: Type*} [CommRing R] {d: ℕ} {F: MvPolynomial (Fin 2) R}
    (hF: F.IsHomogeneous d) {k: ℕ} (hk: d < k) :
        (MvPolynomial.finSuccEquiv R 1 F).coeff k = 0 := by
  by_contra hNeA
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hNeA
  rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hm
  have h: Finsupp.weight (1: Fin 2 → ℕ) (Finsupp.cons k m) = d := hF hm
  rw [finsuppEqAdd9] at h
  omega
/-- 反证，将系数写作MvPolynomial.C值 -/
theorem mvP124 {R: Type*} [CommRing R] {d: ℕ} {F: MvPolynomial (Fin 2) R}
    (hF: F.IsHomogeneous d) :
    (MvPolynomial.finSuccEquiv R 1 F).coeff d = MvPolynomial.C (F.coeff (Finsupp.cons d 0)) := by
  ext m
  rw [MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_C]
  split_ifs with h
  · subst h; rfl
  · by_contra hm
    have hw: Finsupp.weight (1: Fin 2 → ℕ) (Finsupp.cons d m) = d := hF hm
    rw [finsuppEqAdd9] at hw
    apply h
    refine Finsupp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
/-- 由prod_univ_two推得coeff90 -/
theorem coeff90 {d: ℕ} {F: MvPolynomial (Fin 2) ℤ} (hF: F.IsHomogeneous d) :
    optionLeftEqEval2 F 1 0 = F.coeff (Finsupp.cons d 0) := by
  have h0: Finsupp.cons d (0: Fin 1 →₀ ℕ) 0 = d := Finsupp.cons_zero d 0
  have h1: Finsupp.cons d (0: Fin 1 →₀ ℕ) 1 = 0 := finsupp83 d 0
  unfold optionLeftEqEval2
  rw [MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.cons d 0)]
  · simp [Fin.prod_univ_two, h0, h1]
  · intro μ hμ hNeA
    have hw: μ 0 + μ 1 = d := by
      have h := hF (MvPolynomial.mem_support_iff.mp hμ)
      rwa [add587] at h
    have hμ1: μ 1 ≠ 0 := by
      intro hμ1
      apply hNeA
      refine Finsupp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · rw [h0]; omega
      · rw [h1]; exact hμ1
    simp [Fin.prod_univ_two, hμ1]
  · intro h
    rw [MvPolynomial.mem_support_iff, not_not] at h
    simp [h]
/-- 反证证使求值与q.coeff m相等 -/
theorem mId5 {R: Type*} [CommRing R] (q: MvPolynomial (Fin 1) R) (W: ℤ)
    (hq: q.IsWeightedHomogeneous (fun _ => (1: ℤ)) W) :
    ∃ m, MvPolynomial.eval (fun _ => (1: R)) q = q.coeff m ∧ ∀ m', q.coeff m' ≠ 0 → m' = m := by
  have huniq: ∀ m m', q.coeff m ≠ 0 → q.coeff m' ≠ 0 → m' = m := by
    intro m m' h h'
    have e1 := hq h
    have e2 := hq h'
    rw [finsupp54] at e1 e2
    have e3A: m' 0 = m 0 := by omega
    refine Finsupp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    exact e3A
  by_cases hq0Aux: q = 0
  · exact ⟨0, by simp [hq0Aux], fun m' h => by simp [hq0Aux] at h⟩
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hq0Aux
  refine ⟨m, ?_, fun m' h' => huniq m m' hm h'⟩
  rw [MvPolynomial.eval_eq]
  simp only [one_pow, Finset.prod_const_one, mul_one]
  refine Finset.sum_eq_single m (fun m' hm' hNeA => ?_) (fun hm' => ?_)
  · exact absurd (huniq m m' hm (MvPolynomial.mem_support_iff.mp hm')) hNeA
  · exact absurd (MvPolynomial.mem_support_iff.mpr hm) hm'
/-- 由nsmul_mem推得derGtSub -/
theorem derGtSub {R: Type*} [CommRing R] {D: ℤ}
    {P: (MvPolynomial (Fin 1) R)[X]}
    (hP: ∀ k: ℕ, (P.coeff k).IsWeightedHomogeneous (fun _: Fin 1 => (1: ℤ)) (D - k)) (k: ℕ) :
    ((derivative P).coeff k).IsWeightedHomogeneous (fun _: Fin 1 => (1: ℤ)) (D - 1 - k) := by
  have e: (derivative P).coeff k = (k + 1) • P.coeff (k + 1) := by
    rw [coeff_derivative, nsmul_eq_mul]; push_cast; ring
  have h := hP (k + 1)
  have hw: D - ((k + 1: ℕ): ℤ) = D - 1 - k := by push_cast; ring
  rw [hw] at h
  have hm: P.coeff (k + 1) ∈
      MvPolynomial.weightedHomogeneousSubmodule R (fun _: Fin 1 => (1: ℤ)) (D - 1 - k) := h
  rw [e]
  exact nsmul_mem hm (k + 1)
/-- 对j归纳核对sylvester条件 -/
theorem sylvesterGtCases {R: Type*} [CommRing R] {D₁ D₂: ℤ}
    {f g: (MvPolynomial (Fin 1) R)[X]} (m n: ℕ)
    (hf: ∀ k: ℕ, (f.coeff k).IsWeightedHomogeneous (fun _: Fin 1 => (1: ℤ)) (D₁ - k))
    (hg: ∀ k: ℕ, (g.coeff k).IsWeightedHomogeneous (fun _: Fin 1 => (1: ℤ)) (D₂ - k))
    (i j: Fin (m + n)) :
    (sylvester f g m n i j).IsWeightedHomogeneous (fun _: Fin 1 => (1: ℤ))
      (Fin.addCases (fun j: Fin m => D₂ + ((j: ℕ): ℤ)) (fun j: Fin n => D₁ + ((j: ℕ): ℤ)) j -
        ((i: ℕ): ℤ)) := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs with h
    · have h1: (j: ℕ) ≤ i := h.1
      convert hg ((i: ℕ) - j) using 1
      omega
    · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs with h
    · have h1: (j: ℕ) ≤ i := h.1
      convert hf ((i: ℕ) - j) using 1
      omega
    · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
/-- 换指标证M.det加权齐次 -/
theorem detIsHom {R σ: Type*} [CommRing R] {n: ℕ}
    (M: Matrix (Fin n) (Fin n) (MvPolynomial σ R)) (w: σ → ℤ) (c: Fin n → ℤ)
    (h: ∀ i j, (M i j).IsWeightedHomogeneous w (c j - ((i: ℕ): ℤ))) :
    M.det.IsWeightedHomogeneous w (∑ j, c j - ∑ i: Fin n, ((i: ℕ): ℤ)) := by
  have hmem: ∀ τ: Equiv.Perm (Fin n), (∏ i, M (τ i) i).IsWeightedHomogeneous w
      (∑ j, c j - ∑ i: Fin n, ((i: ℕ): ℤ)) := by
    intro τ
    have hp := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ (fun i => M (τ i) i)
      (fun i => c i - ((τ i: ℕ): ℤ)) (fun i _ => h (τ i) i)
    have hs: ∑ i: Fin n, (c i - ((τ i: ℕ): ℤ)) = ∑ j, c j - ∑ i: Fin n, ((i: ℕ): ℤ) := by
      rw [Finset.sum_sub_distrib]
      congr 1
      exact Equiv.sum_comp τ (fun i: Fin n => ((i: ℕ): ℤ))
    rw [hs] at hp
    exact hp
  rw [Matrix.det_apply]
  have hsum: (∑ τ: Equiv.Perm (Fin n), Equiv.Perm.sign τ • ∏ i, M (τ i) i) ∈
      MvPolynomial.weightedHomogeneousSubmodule R w (∑ j, c j - ∑ i: Fin n, ((i: ℕ): ℤ)) := by
    refine Submodule.sum_mem _ fun τ _ => ?_
    rw [Units.smul_def]
    exact zsmul_mem (hmem τ) _
  exact hsum
/-- 双向比较，把次数化为差 -/
theorem derEqDeg2 {B: Type*} [CommRing B] [IsDomain B] [CharZero B]
    (f: B[X]) :
    (derivative f).natDegree = f.natDegree - 1 := by
  refine le_antisymm (natDegree_derivative_le f) ?_
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  have hf: f ≠ 0 := by rintro rfl; simp at hpos
  apply le_natDegree_of_ne_zero
  rw [coeff_derivative, Nat.sub_add_cancel hpos]
  refine mul_ne_zero (leadingCoeff_ne_zero.mpr hf) ?_
  exact Nat.cast_add_one_ne_zero _
/-- 对f归纳得f.natDegree≤A.natDegree -/
theorem natBd7 {B: Type*} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    (f: B[X]): ∀ g A C': B[X], g * A = f * C' → A ≠ 0 → f ≠ 0 →
      (∀ h: B[X], Prime h → 0 < h.natDegree → h ∣ f → h ∣ g → False) →
          f.natDegree ≤ A.natDegree := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro g A C' _ _ hf; exact absurd rfl hf
  | h₂ u hu => intro g A C' _ _ _ _; rw [natDegree_eq_zero_of_isUnit hu]; exact Nat.zero_le _
  | h₃ a q ha hq ih =>
    intro g A C' hgA hA hf hpr
    have hq0Aux: q ≠ 0 := hq.ne_zero
    have hdvd: q ∣ g * A := ⟨a * C', by rw [hgA]; ring⟩
    rcases hq.dvd_or_dvd hdvd with ⟨g1, rfl⟩ | ⟨A1, rfl⟩
    · rcases Nat.eq_zero_or_pos q.natDegree with hq1Aux | hq1Aux
      · have e: g1 * A = a * C' := by
          apply mul_left_cancel₀ hq0Aux
          calc q * (g1 * A) = q * g1 * A := by ring
            _ = q * a * C' := hgA
            _ = q * (a * C') := by ring
        have := ih g1 A C' e hA ha (fun h hh h1 ha' hg => hpr h hh h1 (dvd_mul_of_dvd_right ha' q)
          (dvd_mul_of_dvd_right hg q))
        rw [natDegree_mul hq0Aux ha, hq1Aux, zero_add]
        exact this
      · exact (hpr q hq hq1Aux (dvd_mul_right q a) (dvd_mul_right q g1)).elim
    · have hA1: A1 ≠ 0 := by rintro rfl; simp at hA
      have e: g * A1 = a * C' := by
        apply mul_left_cancel₀ hq0Aux
        calc q * (g * A1) = g * (q * A1) := by ring
          _ = q * a * C' := hgA
          _ = q * (a * C') := by ring
      have := ih g A1 C' e hA1 ha
          (fun h hh h1 ha' hg => hpr h hh h1 (dvd_mul_of_dvd_right ha' q) hg)
      rw [natDegree_mul hq0Aux ha, natDegree_mul hq0Aux hA1]
      omega
/-- 用ne_zero推出False -/
theorem derHdf {B: Type*} [CommRing B] [IsDomain B] [CharZero B] (f: B[X])
    (hf: Squarefree f) (h: B[X]) (hh: Prime h) (h1: 0 < h.natDegree) (hdfAux: h ∣ f)
    (hdf2: h ∣ derivative f): False := by
  obtain ⟨q, rfl⟩ := hdfAux
  rw [derivative_mul] at hdf2
  have h2: h ∣ derivative h * q := (dvd_add_left (dvd_mul_right h (derivative q))).mp hdf2
  rcases hh.dvd_or_dvd h2 with h3 | h3
  · have hd0Aux: derivative h ≠ 0 := by
      intro h0
      have hc := congrArg (fun t => t.coeff (h.natDegree - 1)) h0
      simp only [coeff_derivative, coeff_zero, Nat.sub_add_cancel h1] at hc
      rcases mul_eq_zero.mp hc with hc | hc
      · exact hh.ne_zero (leadingCoeff_eq_zero.mp hc)
      · exact Nat.cast_add_one_ne_zero _ hc
    have := natDegree_le_of_dvd h3 hd0Aux
    rw [derEqDeg2] at this
    omega
  · obtain ⟨s, rfl⟩ := h3
    exact hh.not_isUnit (hf h ⟨s, by ring⟩)
/-- 反证证resultant非零 -/
theorem resultantNeZero4 {B: Type*} [CommRing B] [IsDomain B]
    [UniqueFactorizationMonoid B]
    {f g: B[X]} (hf: f ≠ 0)
        (hfg: ∀ h: B[X], Prime h → 0 < h.natDegree → h ∣ f → h ∣ g → False) :
    resultant f g ≠ 0 := by
  classical
  intro h0
  set K := FractionRing B
  set ι := algebraMap B K
  have inj: Function.Injective ι := IsFractionRing.injective B K
  have e1: (f.map ι).natDegree = f.natDegree := natDegree_map_eq_of_injective inj f
  have e2: (g.map ι).natDegree = g.natDegree := natDegree_map_eq_of_injective inj g
  have h1: resultant (f.map ι) (g.map ι) = 0 := by
    have := congrArg ι h0
    rw [map_zero, ← resultant_map_map, ← e1, ← e2] at this
    exact this
  rw [resultant_eq_zero_iff, ← isRelPrime_iff_isCoprime] at h1
  obtain ⟨-, h1⟩ := h1
  simp only [IsRelPrime, not_forall] at h1
  obtain ⟨d, ⟨a', ha'⟩, ⟨b', hb'⟩, hdu⟩ := h1
  have hfK: f.map ι ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr hf
  have hd0Aux: d ≠ 0 := by rintro rfl; simp at ha'; exact hfK ha'
  have ha0: a' ≠ 0 := by rintro rfl; simp at ha'; exact hfK ha'
  have hdegAux: 0 < d.natDegree := by
    by_contra hc
    apply hdu
    rw [eq_C_of_natDegree_eq_zero (by omega: d.natDegree = 0)]
    apply isUnit_C.mpr
    apply Ne.isUnit
    intro hc0
    apply hd0Aux
    rw [eq_C_of_natDegree_eq_zero (by omega: d.natDegree = 0), hc0, map_zero]
  have hNatDegEqBy: a'.natDegree < f.natDegree := by
    rw [← e1, ha', natDegree_mul hd0Aux ha0]; omega
  have hrel: g.map ι * a' = f.map ι * b' := by rw [ha', hb']; ring
  obtain ⟨c1, hc1, singleIdentity⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) a'
  obtain ⟨c2, hc2Aux, evalIdentity⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) b'
  set a0 := IsLocalization.integerNormalization (nonZeroDivisors B) a'
  set b0A := IsLocalization.integerNormalization (nonZeroDivisors B) b'
  have hOneLeC_3: c1 ≠ 0 := nonZeroDivisors.ne_zero hc1
  have hC2NeNonZeroDivisors: c2 ≠ 0 := nonZeroDivisors.ne_zero hc2Aux
  have ea': map ι a0 = C (ι c1) * a' := by
    rw [singleIdentity]; simp [Algebra.smul_def, Polynomial.algebraMap_apply, ι]
  have eb': map ι b0A = C (ι c2) * b' := by
    rw [evalIdentity]; simp [Algebra.smul_def, Polynomial.algebraMap_apply, ι]
  have key: g * (C c2 * a0) = f * (C c1 * b0A) := by
    apply map_injective ι inj
    simp only [Polynomial.map_mul, map_C, ea', eb']
    linear_combination (C (ι c1) * C (ι c2)) * hrel
  have hOneLeInv: ι c1 ≠ 0 := fun h => hOneLeC_3 (inj (h.trans (map_zero ι).symm))
  have hSrNeRoot: a0 ≠ 0 := by
    intro h; rw [h, Polynomial.map_zero] at ea'
    exact mul_ne_zero (C_ne_zero.mpr hOneLeInv) ha0 ea'.symm
  have hα: C c2 * a0 ≠ 0 := mul_ne_zero (C_ne_zero.mpr hC2NeNonZeroDivisors) hSrNeRoot
  have hle := natBd7 f g (C c2 * a0) (C c1 * b0A) key hα hf hfg
  rw [natDegree_C_mul hC2NeNonZeroDivisors, ← natDegree_map_eq_of_injective inj a0, ea',
    natDegree_C_mul hOneLeInv] at hle
  omega
end IsHomSquarefree
end ExpBd.RothTheorem
end
end
end

/- P.M69746 -/
section
section
noncomputable section
namespace ExpBd.RothTheorem
open Arithmetic Arithmetic.Roth MvPolynomial
/-- 指定变量的代数求值 -/
def mvP108 (a b c e: ℤ) (F: MvPolynomial (Fin 2) ℤ): MvPolynomial (Fin 2) ℤ :=
  aeval (![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1]: Fin 2 → MvPolynomial (Fin 2) ℤ) F
/-- 用向量定义mvP572 -/
private def mvP572 (a b c e: ℤ): Fin 2 → MvPolynomial (Fin 2) ℤ :=
  ![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1]
/-- 用向量定义mvP492 -/
private def mvP492 (a b c e: ℤ): Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![C (a: ℚ) * X 0 + C (b: ℚ) * X 1, C (c: ℚ) * X 0 + C (e: ℚ) * X 1]
/-- 用向量定义mvP527 -/
private def mvP527 (a b c e: ℤ): Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![(C (a: ℚ) * C (e: ℚ) - C (b: ℚ) * C (c: ℚ)) * (C (e: ℚ) * X 0 - C (b: ℚ) * X 1),
    (C (a: ℚ) * C (e: ℚ) - C (b: ℚ) * C (c: ℚ)) * (C (a: ℚ) * X 1 - C (c: ℚ) * X 0)]
/-- 按定义，把mvP108化为代数求值 -/
private theorem mvPEqEval21 (a b c e: ℤ) (F: MvPolynomial (Fin 2) ℤ) :
    mvP108 a b c e F = aeval (mvP572 a b c e) F := rfl
/-- 对P归纳，将eval化为求值 -/
private theorem eval256 (g: Fin 2 → ℤ) (h: Fin 2 → MvPolynomial (Fin 2) ℤ)
    (P: MvPolynomial (Fin 2) ℤ): eval g (aeval h P) = eval (fun l => eval g (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all
/-- 由mvPEqEval21推得mvPEqAdd -/
theorem mvPEqAdd (a b c e: ℤ) (F: MvPolynomial (Fin 2) ℤ) (x y: ℤ) :
    optionLeftEqEval2 (mvP108 a b c e F) x y = optionLeftEqEval2 F (a * x + b * y) (c * x + e * y) := by
  unfold optionLeftEqEval2
  have hvAux: (fun l => eval ![x, y] (mvP572 a b c e l)) = ![a * x + b * y, c * x + e * y] := by
    funext i
    fin_cases i <;> simp [mvP572]
  rw [mvPEqEval21, eval256, hvAux]
/-- 改写证展开证f P无平方因子 -/
private theorem squarefree5 {R G: Type*} [CommRing R] [FunLike G R R] [RingHomClass G
    R R]
    (f g: G) (hfg: ∀ p, f (g p) = p) (hgf: ∀ p, g (f p) = p) {P: R} (hP: Squarefree P) :
    Squarefree (f P) := by
  unfold Squarefree at hP ⊢
  intro y hy
  have h1: g y * g y ∣ P := by
    obtain ⟨z, hz⟩ := hy
    exact ⟨g z, by rw [← map_mul, ← map_mul, ← hz, hgf]⟩
  have h2 := (hP _ h1).map f
  rwa [hfg] at h2
/-- 归纳，把映射化为代数求值 -/
private theorem castEqEval (a b c e: ℤ) (F: MvPolynomial (Fin 2) ℤ) :
    map (Int.castRingHom ℚ) (mvP108 a b c e F) = aeval (mvP492 a b c e) (map (Int.castRingHom ℚ)
        F) := by
  have hvw: ∀ i, map (Int.castRingHom ℚ) (mvP572 a b c e i) = mvP492 a b c e i := by
    intro i
    fin_cases i <;> simp [mvP572, mvP492]
  rw [mvPEqEval21]
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, map_X, hp, hvw]
/-- 推出IsHomSquarefree d (mvP108 a b c e F) -/
theorem mvP267 {d: ℕ} {a b c e: ℤ} {F: MvPolynomial (Fin 2) ℤ}
    (hdetAux: a * e - b * c = 1 ∨ a * e - b * c = -1) (hF: IsHomSquarefree d F): IsHomSquarefree d (mvP108 a
        b c e F) := by
  refine ⟨?_, ?_⟩
  · have hvAux: ∀ i, (mvP572 a b c e i).IsHomogeneous 1 := by
      intro i
      fin_cases i
      · exact (isHomogeneous_C_mul_X a 0).add (isHomogeneous_C_mul_X b 1)
      · exact (isHomogeneous_C_mul_X c 0).add (isHomogeneous_C_mul_X e 1)
    have h := hF.1.eval₂ (algebraMap ℤ (MvPolynomial (Fin 2) ℤ)) (mvP572 a b c e)
      (fun r => by rw [MvPolynomial.algebraMap_eq]; exact isHomogeneous_C _ _) hvAux
    rw [one_mul] at h
    rw [mvPEqEval21, aeval_def]
    exact h
  · have hz: (a * e - b * c)^2 = 1 := by
      rcases hdetAux with h | h <;> rw [h] <;> norm_num
    have hq: ((a: ℚ) * e - b * c)^2 = 1 := by exact_mod_cast hz
    have hD: (C (a: ℚ) * C (e: ℚ) - C (b: ℚ) * C (c: ℚ): MvPolynomial (Fin 2) ℚ)^2 = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub, ← map_pow, hq, map_one]
    have e1: ∀ p, aeval (mvP492 a b c e) (aeval (mvP527 a b c e) p) = p := by
      have h: (aeval (mvP492 a b c e)).comp (aeval (mvP527 a b c e)) = AlgHom.id ℚ _ := by
        refine MvPolynomial.algHom_ext fun i => ?_
        have h0: aeval (mvP492 a b c e) (aeval (mvP527 a b c e) (X 0: MvPolynomial (Fin 2) ℚ))
            = X 0 := by
          simp only [mvP492, mvP527, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 0: MvPolynomial (Fin 2) ℚ) * hD
        have h1: aeval (mvP492 a b c e) (aeval (mvP527 a b c e) (X 1: MvPolynomial (Fin 2) ℚ))
            = X 1 := by
          simp only [mvP492, mvP527, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 1: MvPolynomial (Fin 2) ℚ) * hD
        fin_cases i
        · exact h0
        · exact h1
      exact fun p => AlgHom.congr_fun h p
    have e2: ∀ p, aeval (mvP527 a b c e) (aeval (mvP492 a b c e) p) = p := by
      have h: (aeval (mvP527 a b c e)).comp (aeval (mvP492 a b c e)) = AlgHom.id ℚ _ := by
        refine MvPolynomial.algHom_ext fun i => ?_
        have h0: aeval (mvP527 a b c e) (aeval (mvP492 a b c e) (X 0: MvPolynomial (Fin 2) ℚ))
            = X 0 := by
          simp only [mvP492, mvP527, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              map_add,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 0: MvPolynomial (Fin 2) ℚ) * hD
        have h1: aeval (mvP527 a b c e) (aeval (mvP492 a b c e) (X 1: MvPolynomial (Fin 2) ℚ))
            = X 1 := by
          simp only [mvP492, mvP527, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              map_add,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 1: MvPolynomial (Fin 2) ℚ) * hD
        fin_cases i
        · exact h0
        · exact h1
      exact fun p => AlgHom.congr_fun h p
    rw [castEqEval]
    exact squarefree5 (aeval (mvP492 a b c e)) (aeval (mvP527 a b c e))
      e1 e2 hF.2
/-- 推出0≤IsOpenIsConnected p -/
private theorem valNonneg122 (p: MvPolynomial (Fin 2) ℤ): 0 ≤ IsOpenIsConnected p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _
/-- 由sum_subset推得coeff124 -/
private theorem coeff124 {p: MvPolynomial (Fin 2) ℤ} {S: Finset (Fin 2 →₀ ℕ)}
    (h: p.support ⊆ S): IsOpenIsConnected p = ∑ m ∈ S, |(p.coeff m: ℝ)| := by
  unfold IsOpenIsConnected
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff] at hm
  simp [hm]
/-- 逐项比较估计和的下界 -/
private theorem addBd350 (p q: MvPolynomial (Fin 2) ℤ): IsOpenIsConnected (p + q) ≤ IsOpenIsConnected p + IsOpenIsConnected q := by
  rw [coeff124 (MvPolynomial.support_add: (p + q).support ⊆ p.support ∪ q.support),
    coeff124 (Finset.subset_union_left: p.support ⊆ p.support ∪ q.support),
    coeff124 (Finset.subset_union_right: q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add]
  exact abs_add_le _ _
/-- 对s归纳估计有限和的下界 -/
private theorem sumBd91 {ι: Type*} (s: Finset ι) (f: ι → MvPolynomial (Fin 2) ℤ) :
    IsOpenIsConnected (∑ i ∈ s, f i) ≤ ∑ i ∈ s, IsOpenIsConnected (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsOpenIsConnected]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (addBd350 _ _).trans (add_le_add le_rfl ih)
/-- 化简估计绝对值的下界 -/
private theorem monomialBd2 (s: Fin 2 →₀ ℕ) (c: ℤ): IsOpenIsConnected (monomial s c) ≤ |(c: ℝ)| := by
  rw [coeff124 MvPolynomial.support_monomial_subset]
  simp
/-- 逐项比较估计积的下界 -/
private theorem mulBd205 (p q: MvPolynomial (Fin 2) ℤ): IsOpenIsConnected (p * q) ≤ IsOpenIsConnected p * IsOpenIsConnected q := by
  have hpq: p * q = ∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j) :=
      by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  rw [hpq]
  calc IsOpenIsConnected (∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j))
      ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, IsOpenIsConnected (monomial (i + j) (p.coeff i * q.coeff j)) :=
        (sumBd91 _ _).trans (Finset.sum_le_sum fun i _ => sumBd91 _ _)
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, |(p.coeff i: ℝ)| * |(q.coeff j: ℝ)| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        refine (monomialBd2 _ _).trans (le_of_eq ?_)
        rw [Int.cast_mul, abs_mul]
    _ = IsOpenIsConnected p * IsOpenIsConnected q := by simp only [IsOpenIsConnected, Finset.sum_mul_sum]
/-- 化简估计1的下界 -/
private theorem mvPLeOne15: IsOpenIsConnected (1: MvPolynomial (Fin 2) ℤ) ≤ 1 := by
  have h: (1: MvPolynomial (Fin 2) ℤ) = monomial 0 1 := by rw [← C_1, C_apply]
  rw [h]
  exact (monomialBd2 _ _).trans (by simp)
/-- 对k归纳估计幂的下界 -/
private theorem powBd894 (p: MvPolynomial (Fin 2) ℤ) (k: ℕ): IsOpenIsConnected (p^k) ≤ IsOpenIsConnected p^k := by
  induction k with
  | zero => simpa using mvPLeOne15
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (mulBd205 _ _).trans (mul_le_mul_of_nonneg_right ih (valNonneg122 _))
/-- 对s归纳估计连乘的下界 -/
private theorem prodBd19 {ι: Type*} (s: Finset ι) (f: ι → MvPolynomial (Fin 2) ℤ) :
    IsOpenIsConnected (∏ i ∈ s, f i) ≤ ∏ i ∈ s, IsOpenIsConnected (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPLeOne15
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (mulBd205 _ _).trans (mul_le_mul_of_nonneg_left ih (valNonneg122 _))
/-- 改写推导多项式法界 -/
private theorem mulBd187 (c: ℤ) (p: MvPolynomial (Fin 2) ℤ): IsOpenIsConnected (C c * p) ≤ |(c: ℝ)| * IsOpenIsConnected p
    :=
  (mulBd205 _ _).trans (mul_le_mul_of_nonneg_right (by rw [C_apply]; exact monomialBd2 _ _)
      (valNonneg122 _))
/-- 改写估计绝对值的下界 -/
private theorem mvPLeAdd7 (a b: ℤ) :
    IsOpenIsConnected (C a * X 0 + C b * X 1: MvPolynomial (Fin 2) ℤ) ≤ |(a: ℝ)| + |(b: ℝ)| := by
  refine (addBd350 _ _).trans (add_le_add ?_ ?_) <;>
  · rw [C_mul_X_eq_monomial]
    exact monomialBd2 _ _
/-- 分类估计积的下界 -/
theorem mvPLeMax2 {d: ℕ} (a b c e: ℤ) {F: MvPolynomial (Fin 2) ℤ} (hF: F.IsHomogeneous d) :
    IsOpenIsConnected (mvP108 a b c e F) ≤ ((max (|a| + |b|) (|c| + |e|): ℤ): ℝ)^d * IsOpenIsConnected F := by
  set M: ℝ := ((max (|a| + |b|) (|c| + |e|): ℤ): ℝ) with hM
  have hvAux: ∀ i, IsOpenIsConnected (mvP572 a b c e i) ≤ M := by
    intro i
    fin_cases i
    · refine (mvPLeAdd7 a b).trans ?_
      rw [hM]
      push_cast
      exact le_max_left _ _
    · refine (mvPLeAdd7 c e).trans ?_
      rw [hM]
      push_cast
      exact le_max_right _ _
  have hsum: mvP108 a b c e F =
      ∑ m ∈ F.support, aeval (mvP572 a b c e) (monomial m (F.coeff m)) := by
    rw [mvPEqEval21]
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine (sumBd91 _ _).trans ?_
  rw [IsOpenIsConnected, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hdegAux: ∑ i ∈ m.support, m i = d := by
    have h := hF (MvPolynomial.mem_support_iff.mp hm)
    have h2: Finsupp.degree m = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact h
    exact h2
  have hprodA: IsOpenIsConnected (m.prod fun i k => mvP572 a b c e i^k) ≤ M^d := by
    rw [Finsupp.prod]
    refine (prodBd19 _ _).trans ?_
    refine (Finset.prod_le_prod₀ (fun i _ => valNonneg122 _)
      (fun i _ => (powBd894 _ _).trans (pow_le_pow_left₀ (valNonneg122 _) (hvAux i) _))).trans (le_of_eq
          ?_)
    rw [Finset.prod_pow_eq_pow_sum, hdegAux]
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (mulBd187 _ _).trans ?_
  rw [mul_comm (M^d)]
  exact mul_le_mul_of_nonneg_left hprodA (abs_nonneg _)
end ExpBd.RothTheorem
end
end
end

/- P.M38082 -/
section
section
noncomputable section
namespace ExpBd.RothTheorem
open Arithmetic Arithmetic.Roth MvPolynomial
/-- 用系数和定义polyA63 -/
def polyA63 (F: MvPolynomial (Fin 2) ℤ): Polynomial ℤ :=
  ∑ m ∈ F.support, Polynomial.C (F.coeff m) * Polynomial.X^(m 0)
/-- 由sum_congr推得poly81 -/
theorem poly81 (F: MvPolynomial (Fin 2) ℤ) (t: ℤ) :
    (polyA63 F).eval t = optionLeftEqEval2 F t 1 := by
  unfold polyA63 optionLeftEqEval2
  rw [MvPolynomial.eval_eq', Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]
/-- 化简得m 0+m 1=d -/
theorem addEq2 {d: ℕ} {F: MvPolynomial (Fin 2) ℤ} (hF: F.IsHomogeneous d)
    {m: Fin 2 →₀ ℕ} (hm: m ∈ F.support): m 0 + m 1 = d := by
  have h := hF (mem_support_iff.mp hm)
  rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]
/-- 整数运算得(polyA63 F).natDegree≤d -/
theorem polyLe2 {d: ℕ} {F: MvPolynomial (Fin 2) ℤ} (hF: F.IsHomogeneous d) :
    (polyA63 F).natDegree ≤ d := by
  unfold polyA63
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have := addEq2 hF hm
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
/-- 反证得(polyA63 F).coeff (m 0)=F.coeff m -/
theorem polyEqCoeff5 {d: ℕ} {F: MvPolynomial (Fin 2) ℤ} (hF: F.IsHomogeneous d)
    {m: Fin 2 →₀ ℕ} (hm: m ∈ F.support): (polyA63 F).coeff (m 0) = F.coeff m := by
  unfold polyA63
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
  · simp
  · intro m' hm' hNeA
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · exfalso
      apply hNeA
      have h1 := addEq2 hF hm
      have h2 := addEq2 hF hm'
      ext i
      fin_cases i
      · exact h.symm
      · simp only [Fin.mk_one, Fin.isValue]
        omega
    · rfl
  · intro h
    exact absurd hm h
/-- 改写证polyA63 F非零 -/
theorem polyNeZero9 {d: ℕ} {F: MvPolynomial (Fin 2) ℤ} (hF: F.IsHomogeneous d)
    (h0: F ≠ 0): polyA63 F ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h0
  have hm': m ∈ F.support := mem_support_iff.mpr hm
  intro hp
  have := polyEqCoeff5 hF hm'
  rw [hp, Polynomial.coeff_zero] at this
  exact hm this.symm
/-- 选取j控制1 -/
theorem addNeZero {d: ℕ} {F: MvPolynomial (Fin 2) ℤ} (hF: IsHomSquarefree d F) :
    ∃ j: ℕ, 1 ≤ j ∧ j ≤ d + 1 ∧ optionLeftEqEval2 F (-(j: ℤ)) 1 ≠ 0 := by
  have h0: F ≠ 0 := by
    rintro rfl
    have h2 := hF.2
    rw [map_zero] at h2
    exact not_squarefree_zero h2
  by_contra hallAux
  push Not at hallAux
  apply polyNeZero9 hF.1 h0
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (polyA63 F)
    (f := fun i: Fin (d + 1) => -((i: ℕ) + 1: ℤ)) ?_ ?_ ?_
  · intro a b hab
    simp only [neg_inj] at hab
    exact Fin.ext (by exact_mod_cast (add_right_cancel hab))
  · intro i
    rw [poly81]
    have := hallAux ((i: ℕ) + 1) (by omega) (by omega)
    simpa using this
  · simpa using Nat.lt_succ_of_le (polyLe2 hF.1)
end ExpBd.RothTheorem
end
end
end
/- P.M41817 -/
section
noncomputable section
namespace ExpBd.RothTheorem.SumWittMul
open APF APF.PPM.WCP MvPolynomial
section wittMulA
variable (p: ℕ) [Fact p.Prime]
/-- 按条件分段定义ar79 -/
def ar79 (b: Fin 2): Fin 2 × ℕ → ℕ := fun x => if x.1 = b then p^x.2 else 0
omit [Fact p.Prime] in
/-- 用幂律证w加权齐次 -/
theorem isWtHom7 {σ: Type} (w: σ → ℕ) (f: MvPolynomial σ ℤ) (e i m: ℕ)
    (hi: i ≤ m)
    (hf: IsWeightedHomogeneous w f (e * p^i)) :
    IsWeightedHomogeneous w (C ((p: ℤ)^i) * f^p^(m - i)) (e * p^m) := by
  have h := (isWeightedHomogeneous_C w ((p: ℤ)^i)).mul (hf.pow (p^(m - i)))
  convert h using 1
  rw [smul_eq_mul, zero_add, ← mul_assoc, mul_comm (p^(m - i)) e, mul_assoc, ← pow_add,
      Nat.sub_add_cancel hi]
omit [Fact p.Prime] in
/-- 多项式法中w加权齐次 -/
theorem isWtRange2 {σ: Type} (w: σ → ℕ) (f: ℕ → MvPolynomial σ ℤ) (e m: ℕ)
    (hf: ∀ i ≤ m, IsWeightedHomogeneous w (f i) (e * p^i)) :
    IsWeightedHomogeneous w (∑ i ∈ Finset.range (m + 1), C ((p: ℤ)^i) * f i^p^(m - i))
        (e * p^m) := by
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi': i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact isWtHom7 p w (f i) e i m hi' (hf i hi')
omit [Fact p.Prime] in
/-- 分类证ar79加权齐次 -/
theorem isWtEqPow2 (b c: Fin 2) (m: ℕ) :
    IsWeightedHomogeneous (ar79 p b) (rename (Prod.mk c) (wittPolynomial p ℤ m))
      ((if c = b then 1 else 0) * p^m) := by
  have h := isWtRange2 p (ar79 p b) (fun i => X (c, i))
      (if c = b then 1 else 0) m
    (fun i _ => by
      convert isWeightedHomogeneous_X ℤ (ar79 p b) (c, i) using 1
      simp only [ar79]
      split_ifs <;> simp)
  convert h using 1
  simp [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_mul, map_pow]
/-- 对m归纳证ar79加权齐次 -/
theorem isWtVec (b: Fin 2) (m: ℕ) :
    IsWeightedHomogeneous (ar79 p b) (WittVector.wittMul p m) (p^m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have hprop := wittStructureInt_prop p (X 0 * X 1: MvPolynomial (Fin 2) ℤ) m
  conv at hprop => lhs; rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, Finset.sum_range_succ]
  simp only [map_mul, bind₁_C_right, bind₁_X_right, map_pow, Nat.sub_self, pow_zero, pow_one]
      at hprop
  have hA := isWtEqPow2 p b 0 m
  have hB := isWtEqPow2 p b 1 m
  have hAB: IsWeightedHomogeneous (ar79 p b)
      (rename (Prod.mk 0) (wittPolynomial p ℤ m) * rename (Prod.mk 1) (wittPolynomial p ℤ m))
          (p^m) := by
    convert hA.mul hB using 1
    fin_cases b <;> simp
  have hS: IsWeightedHomogeneous (ar79 p b)
      (∑ i ∈ Finset.range m, C ((p: ℤ)^i) * WittVector.wittMul p i^p^(m - i)) (p^m) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have := isWtHom7 p (ar79 p b) (WittVector.wittMul p i) 1 i m hi'.le
      (by rw [one_mul]; exact ih i hi')
    rwa [one_mul] at this
  have hT: IsWeightedHomogeneous (ar79 p b) (C ((p: ℤ)^m) * WittVector.wittMul p m)
      (p^m) := by
    have heq: C ((p: ℤ)^m) * WittVector.wittMul p m =
        rename (Prod.mk 0) (wittPolynomial p ℤ m) * rename (Prod.mk 1) (wittPolynomial p ℤ m) -
          ∑ i ∈ Finset.range m, C ((p: ℤ)^i) * WittVector.wittMul p i^p^(m - i) := by
      rw [← hprop]
      simp [WittVector.wittMul]
    rw [heq, ← mem_weightedHomogeneousSubmodule] at *
    exact Submodule.sub_mem _ hAB hS
  intro a ha
  apply hT
  rw [coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out: p.Prime).ne_zero)) ha
/-- 将有限和化为p^j -/
theorem suppEqPow {j: ℕ} {a: Fin 2 × ℕ →₀ ℕ} (ha: a ∈ (WittVector.wittMul p j).support) :
    ∑ x ∈ a.support, a x * ar79 p 0 x = p^j := by
  have h := isWtVec p 0 j (mem_support_iff.mp ha)
  rw [Finsupp.weight_apply, Finsupp.sum] at h
  simpa only [smul_eq_mul] using h
/-- 化简得a (0,i)*p^i≤p^j -/
theorem powBd419 {j: ℕ} {a: Fin 2 × ℕ →₀ ℕ}
    (ha: a ∈ (WittVector.wittMul p j).support) {i: ℕ}
    (hi: a (0, i) ≠ 0): a (0, i) * p^i ≤ p^j := by
  rw [← suppEqPow p ha]
  have hmem: ((0: Fin 2), i) ∈ a.support := Finsupp.mem_support_iff.mpr hi
  have := Finset.single_le_sum (f := fun x => a x * ar79 p 0 x)
      (fun _ _ => Nat.zero_le _) hmem
  simpa [ar79] using this
/-- 反证得i≤j -/
theorem iLeJ {i j: ℕ} (h: p^i ≤ p^j): i ≤ j := by
  by_contra hij
  have hp: 2 ≤ p := (Fact.out: p.Prime).two_le
  have h1: p^(j + 1) ≤ p^i := Nat.pow_le_pow_right (by omega) (by omega)
  have h3: 0 < p^j := pow_pos (by omega) j
  have h5: p^j < p^(j + 1) := by rw [pow_succ]; nlinarith
  omega
end wittMulA
section Product
variable {p: ℕ} [Fact p.Prime] {S: Type} [CommRing S]
/-- 用支撑定义wittWittMul -/
def wittWittMul (p: ℕ) [Fact p.Prime] (j: ℕ): Finset (Fin 2 × ℕ →₀ ℕ) :=
  (WittVector.wittMul p j).support.filter fun a => a (0, j) = 0
/-- 指定变量的代数求值 -/
def evalUncurry (l U: WittVector p S) (a: Fin 2 × ℕ →₀ ℕ) (c: ℤ): S :=
  aeval (Function.uncurry ![l.coeff, U.coeff]) (monomial a c)
/-- 反证，将evalUncurry化为积 -/
theorem evalUncurryEqCoeff {j: ℕ} {a: Fin 2 × ℕ →₀ ℕ} (ha: a ∈ (WittVector.wittMul p j).support)
    (hj: a (0, j) ≠ 0) (c: ℤ) (l l' U: WittVector p S) :
    evalUncurry l U a c = l.coeff j * evalUncurry l' U (a - Finsupp.single (0, j) 1) c := by
  have hp := (Fact.out: p.Prime).two_le
  have hpj: 0 < p^j := pow_pos (by omega) j
  have hle := powBd419 p ha hj
  have h1: a (0, j) = 1 := by
    have: a (0, j) * p^j ≤ 1 * p^j := by rw [one_mul]; exact hle
    have := Nat.le_of_mul_le_mul_right this hpj
    omega
  have h0: ∀ i, i ≠ j → a (0, i) = 0 := by
    intro i hij
    by_contra hi
    have hsub: ({((0: Fin 2), j), (0, i)}: Finset (Fin 2 × ℕ)) ⊆ a.support := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finsupp.mem_support_iff.mpr hj
      · exact Finsupp.mem_support_iff.mpr hi
    have hNeA: ((0: Fin 2), j) ≠ (0, i) := fun h => hij (congrArg Prod.snd h).symm
    have := Finset.sum_le_sum_of_subset (f := fun x => a x * ar79 p 0 x) hsub
    rw [Finset.sum_pair hNeA, suppEqPow p ha] at this
    simp only [ar79, ite_true, h1, one_mul] at this
    have: 1 ≤ a (0, i) * p^i := Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero hi (pow_pos (by omega) i).ne')
    omega
  have hsplit: a = Finsupp.single (0, j) 1 + (a - Finsupp.single (0, j) 1) := by
    ext x
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · omega
  have hmonAux: monomial a c = X ((0: Fin 2), j) * monomial (a - Finsupp.single (0, j) 1) c := by
    rw [X, monomial_mul_monomial, one_mul, ← hsplit]
  rw [evalUncurry, evalUncurry, hmonAux, map_mul, aeval_X, aeval_monomial, aeval_monomial]
  congr 1
  refine congrArg _ (Finsupp.prod_congr fun x hx => ?_)
  obtain ⟨b, i⟩ := x
  have hb: b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases hb with rfl | rfl
  · exfalso
    rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply] at hx
    by_cases hij: i = j
    · subst hij; simp [h1] at hx
    · rw [h0 i hij] at hx; simp at hx
  · rfl
/-- 反证得evalUncurry l U a c=0 -/
theorem evalUncurryEqZero {j: ℕ} {a: Fin 2 × ℕ →₀ ℕ} (ha: a ∈ (WittVector.wittMul p j).support)
    (hj: a (0, j) = 0) (c: ℤ) (l U: WittVector p S)
        (hl: ∀ i < j, l.coeff i = 0): evalUncurry l U a c = 0 := by
  have hp := (Fact.out: p.Prime).two_le
  obtain ⟨x, hx, hx0⟩: ∃ x ∈ a.support, x.1 = 0 := by
    by_contra h
    push Not at h
    have hw := suppEqPow p ha
    rw [Finset.sum_eq_zero (fun x hx => by simp [ar79, h x hx])] at hw
    exact (pow_pos (by omega: 0 < p) j).ne' hw.symm
  obtain ⟨b, i⟩ := x
  simp only at hx0
  subst hx0
  have hai: a (0, i) ≠ 0 := Finsupp.mem_support_iff.mp hx
  have hpi: p^i ≤ a (0, i) * p^i := by
    simpa using Nat.mul_le_mul_right (p^i) (Nat.one_le_iff_ne_zero.mpr hai)
  have hij: i ≤ j := iLeJ p (le_trans hpi (powBd419 p ha hai))
  have hij': i < j := lt_of_le_of_ne hij (fun h => hai (h ▸ hj))
  rw [evalUncurry, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero hx, mul_zero]
  show l.coeff i^a (0, i) = 0
  rw [hl i hij', zero_pow hai]
/-- 归纳证核对系数与分段式相等 -/
theorem wittVec93 (j i: ℕ) :
    ((⇑(WittVector.verschiebung: WittVector p S →+ WittVector p S))^[j] 1).coeff i = if i = j then
        1 else 0 := by
  induction j generalizing i with
  | zero =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · have h1 := WittVector.one_coeff_eq_of_pos (p := p) (R := S) i hi
      simp [h1, hi.ne']
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases i with _ | i
    · simp [WittVector.verschiebung_coeff_zero]
    · rw [WittVector.verschiebung_coeff_succ, ih]
      simp
/-- 对j归纳，把系数化为幂 -/
theorem wittEqCoeff25 [CharP S p] (j: ℕ) (U: WittVector p S) :
    ((⇑(WittVector.verschiebung: WittVector p S →+ WittVector p S))^[j] 1 * U).coeff j = U.coeff 0
        ^ p^j := by
  induction j generalizing U with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← WittVector.verschiebung_mul_frobenius,
        WittVector.verschiebung_coeff_succ,
      ih, WittVector.coeff_frobenius_charP, ← pow_mul, ← pow_succ']
/-- 逐项，把系数化为和 -/
theorem coeff103 [CharP S p] (l U: WittVector p S) (j: ℕ) :
    (l * U).coeff j = l.coeff j * U.coeff 0^p^j +
      ∑ a ∈ wittWittMul p j, evalUncurry l U a ((WittVector.wittMul p j).coeff a) := by
  classical
  set c: S := ∑ a ∈ (WittVector.wittMul p j).support.filter (fun a => ¬ a (0, j) = 0),
    evalUncurry 0 U (a - Finsupp.single (0, j) 1) ((WittVector.wittMul p j).coeff a) with hc
  have key: ∀ l': WittVector p S, (l' * U).coeff j = l'.coeff j * c +
      ∑ a ∈ wittWittMul p j, evalUncurry l' U a ((WittVector.wittMul p j).coeff a) := by
    intro l'
    rw [WittVector.mul_coeff, WittVector.peval]
    conv_lhs => rw [MvPolynomial.as_sum (WittVector.wittMul p j), map_sum,
      ← Finset.sum_filter_add_sum_filter_not _ (fun a => a (0, j) = 0)]
    rw [add_comm, hc, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a ha => ?_) rfl
    rw [Finset.mem_filter] at ha
    exact evalUncurryEqCoeff ha.1 ha.2 _ l' 0 U
  have h0: ∑ a ∈ wittWittMul p j, evalUncurry
      ((⇑(WittVector.verschiebung: WittVector p S →+ WittVector p S))^[j] 1)
      U a ((WittVector.wittMul p j).coeff a) = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [wittWittMul, Finset.mem_filter] at ha
    exact evalUncurryEqZero ha.1 ha.2 _ _ U
      (fun i hi => by rw [wittVec93, ite_eq_right hi.ne])
  have hV := key ((⇑(WittVector.verschiebung: WittVector p S →+ WittVector p S))^[j] 1)
  rw [h0, add_zero, wittEqCoeff25, wittVec93, ite_eq_left rfl,
      one_mul] at hV
  rw [key l, ← hV]
end Product
end ExpBd.RothTheorem.SumWittMul
end
end

/- P.M95651 -/
section
noncomputable section
namespace ExpBd.RothTheorem
namespace PrP82
open Polynomial
variable (p: ℕ) [hp: Fact p.Prime] {k: Type} [Field k] [CharP k p]
/-- 对n归纳证明wittEqCoeff33 -/
theorem wittEqCoeff33 (y: WittVector p k): ∀ n: ℕ,
    (∀ i < n, (y * (p: WittVector p k)^n).coeff i = 0) ∧
      ∀ i, (y * (p: WittVector p k)^n).coeff (i + n) = y.coeff i^p^n := by
  intro n
  induction n with
  | zero => exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun i => by simp⟩
  | succ n ih =>
    have e: y * (p: WittVector p k)^(n + 1) =
        WittVector.verschiebung (WittVector.frobenius (y * (p: WittVector p k)^n)) := by
      rw [WittVector.verschiebung_frobenius, pow_succ, mul_assoc]
    rw [e]
    refine ⟨fun i hi => ?_, fun i => ?_⟩
    · cases i with
      | zero => exact WittVector.verschiebung_coeff_zero _
      | succ j =>
        rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_frobenius_charP, ih.1 j (by omega),
          zero_pow hp.out.ne_zero]
    · rw [show i + (n + 1) = (i + n) + 1 by omega, WittVector.verschiebung_coeff_succ,
        WittVector.coeff_frobenius_charP, ih.2 i, ← pow_mul, ← pow_succ]
variable [PerfectRing k p]
/-- 用量化式刻画幂 -/
theorem wittIffCoeff3 (n: ℕ) (x: WittVector p k) :
    (p: WittVector p k)^n ∣ x ↔ ∀ i < n, x.coeff i = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ i hi
    rw [mul_comm]
    exact (wittEqCoeff33 p y n).1 i hi
  · intro h
    by_cases hx: x = 0
    · rw [hx]; exact dvd_zero _
    obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx
    by_cases hmn: n ≤ m
    · exact (pow_dvd_pow _ hmn).mul_right _
    · exfalso
      have h1 := h m (by omega)
      have h2 := (wittEqCoeff33 p b m).2 0
      rw [zero_add, mul_comm] at h2
      rw [h2] at h1
      exact hb (pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero) |>.mp h1)
/-- 改写证属于数乘的判据 -/
theorem idealIffCoeff3 (n: ℕ) (x: WittVector p k) :
    x ∈ ((Ideal.span {(p: WittVector p k)})^n • ⊤ : Submodule (WittVector p k)
        (WittVector p k)) ↔
      ∀ i < n, x.coeff i = 0 := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact wittIffCoeff3 p n x
omit [CharP k p] [PerfectRing k p] in
/-- 用量化式刻画truncate -/
theorem wittIffCoeff (n: ℕ) (x y: WittVector p k) :
    WittVector.truncate n x = WittVector.truncate n y ↔ ∀ i < n, x.coeff i = y.coeff i := by
  constructor
  · intro h i hi
    have := congrArg (fun t => TruncatedWittVector.coeff ⟨i, hi⟩ t) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    ext i
    simp [WittVector.coeff_truncate, h i i.2]
omit [CharP k p] [PerfectRing k p] in
/-- 用x.coeff刻画量化式 -/
theorem coeffIff22 (n: ℕ) (x y: WittVector p k) :
    (∀ i < n, (x - y).coeff i = 0) ↔ ∀ i < n, x.coeff i = y.coeff i := by
  rw [← wittIffCoeff p n x y, ← sub_eq_zero, ← map_sub, ← (WittVector.truncate n).map_zero,
    wittIffCoeff p n (x - y) 0]
  simp
/-- 改写证x的等价判据 -/
theorem sIffCoeff (n: ℕ) (x y: WittVector p k) :
    x ≡ y [SMOD
        ((Ideal.span {(p: WittVector p k)})^n • ⊤ : Submodule (WittVector p k)
        (WittVector p k))] ↔
      ∀ i < n, x.coeff i = y.coeff i := by
  rw [SModEq.sub_mem, idealIffCoeff3, coeffIff22]
/-- 构造IsAdicComplete所需见证 -/
theorem isAdicIdeal7: IsAdicComplete (Ideal.span {(p: WittVector p k)}) (WittVector p k) where
  haus' x hx := by
    ext i
    have := (sIffCoeff p (i + 1) x 0).1 (hx (i + 1)) i (Nat.lt_succ_self i)
    simpa using this
  prec' f hf := by
    refine ⟨WittVector.mk p (fun i => (f (i + 1)).coeff i), fun n => ?_⟩
    rw [sIffCoeff]
    intro i hi
    exact ((sIffCoeff p (i + 1) _ _).1 (hf (Nat.succ_le_of_lt hi)) i
        (Nat.lt_succ_self i)).symm
/-- 改写证使ρ.coeff 0与a相等 -/
theorem evalEqCoeff5 (f: Polynomial (WittVector p k))
    (hf: IsUnit f.leadingCoeff)
    (a: k) (ha: (f.map WittVector.constantCoeff).eval a = 0)
    (hd: (f.map WittVector.constantCoeff).derivative.eval a ≠ 0) :
    ∃ ρ: WittVector p k, f.eval ρ = 0 ∧ ρ.coeff 0 = a := by
  have := isAdicIdeal7 p (k := k)
  have := IsAdicComplete.henselianRing (WittVector p k) (Ideal.span {(p: WittVector p k)})
  have hφ: ∀ x: WittVector p k, WittVector.constantCoeff x = x.coeff 0 := fun _ => rfl
  have c0: ∀ (g: Polynomial (WittVector p k)) (x: WittVector p k),
      (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
    intro g x
    rw [← hφ, ← hφ, Polynomial.eval_map, Polynomial.eval₂_hom]
  have h1: ∀ z: WittVector p k, z ∈ Ideal.span {(p: WittVector p k)} ↔ z.coeff 0 = 0 := by
    intro z
    rw [Ideal.mem_span_singleton, ← pow_one (p: WittVector p k), wittIffCoeff3]
    exact ⟨fun h => h 0 Nat.one_pos, fun h i hi => by rw [Nat.lt_one_iff.mp hi]; exact h⟩
  obtain ⟨u, hu⟩ := hf
  have hmonAux: (Polynomial.C (↑u⁻¹: WittVector p k) * f).Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  have hgm: (Polynomial.C (↑u⁻¹: WittVector p k) * f).map WittVector.constantCoeff =
      Polynomial.C (WittVector.constantCoeff (↑u⁻¹: WittVector p k))
          * f.map WittVector.constantCoeff := by
    rw [Polynomial.map_mul, Polynomial.map_C]
  have hcu: WittVector.constantCoeff (↑u⁻¹: WittVector p k) ≠ 0 :=
    (u⁻¹.isUnit.map WittVector.constantCoeff).ne_zero
  obtain ⟨ρ, hρ, hTsupportEqBall⟩ := HenselianRing.is_henselian _ hmonAux (WittVector.teichmuller p a) (by
      rw [h1, c0, WittVector.teichmuller_coeff_zero, hgm, Polynomial.eval_mul,
          Polynomial.eval_C, ha,
        mul_zero]) (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := k) _ ?_)
      rw [c0, WittVector.teichmuller_coeff_zero, ← Polynomial.derivative_map, hgm,
        Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
      exact mul_ne_zero hcu hd)
  refine ⟨ρ, ?_, ?_⟩
  · have e: (Polynomial.C (↑u⁻¹: WittVector p k) * f).eval ρ = 0 := hρ
    rw [Polynomial.eval_mul, Polynomial.eval_C] at e
    exact (u⁻¹.isUnit.mul_right_eq_zero).1 e
  · have e := (h1 _).1 hTsupportEqBall
    rw [← hφ, map_sub, hφ, hφ, WittVector.teichmuller_coeff_zero, sub_eq_zero] at e
    exact e
end PrP82
end ExpBd.RothTheorem
end
end

/- P.M29167 -/
section
section
noncomputable section
namespace ExpBd.RothTheorem
open MvPolynomial
/-- 指定变量的代数求值 -/
def mvPPoly10 (R: Type) [CommRing R]: MvPolynomial (Fin 2) R →ₐ[R] Polynomial R :=
  aeval ![Polynomial.X, 1]
variable {R: Type} [CommRing R]
/-- 按定义得(mvPPoly10 R F).homogenize d=F -/
theorem homogenizeEqF {F: MvPolynomial (Fin 2) R} {d: ℕ} (hF: F.IsHomogeneous d) :
    (mvPPoly10 R F).homogenize d = F :=
  Polynomial.homogenize_eq_of_isHomogeneous hF rfl
/-- 化简得m 0+m 1=d -/
theorem addEqD {F: MvPolynomial (Fin 2) R} {d: ℕ}
    (hF: F.IsHomogeneous d) {m: Fin 2 →₀ ℕ} (hm: m ∈ F.support): m 0 + m 1 = d := by
  have h := hF (mem_support_iff.mp hm)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h
/-- 逐项，将系数展开为系数和 -/
theorem coeffEqSupp9 (F: MvPolynomial (Fin 2) R) (k: ℕ) :
    (mvPPoly10 R F).coeff k = ∑ m ∈ F.support, if m 0 = k then F.coeff m else 0 := by
  rw [mvPPoly10, aeval_def, eval₂_eq', Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rcases eq_or_ne (m 0) k with h | h
  · subst h
    simp [Fin.prod_univ_two, Polynomial.algebraMap_eq]
  · simp [Fin.prod_univ_two, Polynomial.algebraMap_eq, h, h.symm]
/-- 将系数写作F.coeff值 -/
theorem coeff72 {F: MvPolynomial (Fin 2) R} {d: ℕ}
    (hF: F.IsHomogeneous d)
    {k: ℕ} (hk: k ≤ d) :
    (mvPPoly10 R F).coeff k = F.coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) := by
  have h := Polynomial.coeff_homogenize (mvPPoly10 R F) d
    (Finsupp.single 0 k + Finsupp.single 1 (d - k))
  rw [homogenizeEqF hF] at h
  rw [h]
  simp [Nat.add_sub_cancel' hk]
/-- 改写得(mvPPoly10 R F).natDegree≤d -/
theorem natDegLe4 {F: MvPolynomial (Fin 2) R} {d: ℕ} (hF: F.IsHomogeneous d) :
    (mvPPoly10 R F).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeffEqSupp9]
  refine Finset.sum_eq_zero fun m hm => ?_
  have h := addEqD hF hm
  rw [ite_eq_right_iff]
  intro
  omega
/-- 改写得F=G -/
theorem fEqG10 {F G: MvPolynomial (Fin 2) R} {d: ℕ} (hF: F.IsHomogeneous d)
    (hG: G.IsHomogeneous d) (h: mvPPoly10 R F = mvPPoly10 R G): F = G := by
  rw [← homogenizeEqF hF, ← homogenizeEqF hG, h]
/-- 分类，把求值化为系数 -/
theorem evalEqCoeff_4 {F: MvPolynomial (Fin 2) R} {d: ℕ}
    (hF: F.IsHomogeneous d) :
    eval ![1, 0] F = F.coeff (Finsupp.single 0 d) := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 0 d)]
  · simp [Fin.prod_univ_two]
  · intro m hm hNeA
    have h := addEqD hF hm
    have h1: m 1 ≠ 0 := by
      intro h1
      apply hNeA
      ext i
      fin_cases i <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h1]
  · intro hm
    simp [notMem_support_iff.mp hm]
/-- 分类，把mvPPoly10化为映射 -/
theorem mvP89 {S: Type} [CommRing S] (φ: R →+* S) (F: MvPolynomial (Fin 2) R) :
    mvPPoly10 S (MvPolynomial.map φ F) = (mvPPoly10 R F).map φ := by
  have h: (mvPPoly10 S).toRingHom.comp (MvPolynomial.map φ) =
      (Polynomial.mapRingHom φ).comp (mvPPoly10 R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [mvPPoly10]
    · intro i
      fin_cases i <;> simp [mvPPoly10]
  exact RingHom.congr_fun h F
/-- 整数运算证mvPPoly10无平方因子 -/
theorem squarefree2 {K: Type} [Field K] {F: MvPolynomial (Fin 2) K} {d: ℕ}
    (hF: F.IsHomogeneous d) (hsq: Squarefree F): Squarefree (mvPPoly10 K F) := by
  have hF' := homogenizeEqF hF
  have rEqZero: mvPPoly10 K F ≠ 0 := by
    intro h0
    apply hsq.ne_zero
    rw [← hF', h0, Polynomial.homogenize_zero]
  intro g ⟨h, hgh⟩
  have hg0: g ≠ 0 := by
    rintro rfl
    exact rEqZero (by simpa using hgh)
  have listLog: h ≠ 0 := by
    rintro rfl
    exact rEqZero (by simpa using hgh)
  have hdegAux: g.natDegree + g.natDegree + h.natDegree ≤ d := by
    have := natDegLe4 hF
    rwa [hgh, Polynomial.natDegree_mul (mul_ne_zero hg0 hg0) listLog,
      Polynomial.natDegree_mul hg0 hg0] at this
  obtain ⟨k, hdk, hk⟩: ∃ k, d = g.natDegree + g.natDegree + k ∧ h.natDegree ≤ k :=
    ⟨d - (g.natDegree + g.natDegree), by omega, by omega⟩
  have hprodA: F = g.homogenize g.natDegree * g.homogenize g.natDegree * h.homogenize k := by
    rw [← hF', hgh, hdk, Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le hk,
      Polynomial.homogenize_mul _ _ le_rfl le_rfl]
  have hu := (hsq _ ⟨_, hprodA⟩).map (mvPPoly10 K)
  rwa [show mvPPoly10 K (g.homogenize g.natDegree) = g from
    Polynomial.aeval_homogenize_X_one g le_rfl] at hu
end ExpBd.RothTheorem
end
end
end

/- P.M66337 -/
section
noncomputable section
namespace APF.PPM.WCP.BinDeg3
variable {σ: Type} {w: σ → ℝ}
/-- 改写得0≤Finsupp.weight w a -/
theorem logNonneg5 (hw: ∀ v, 0 < w v) (a: σ →₀ ℕ): 0 ≤ Finsupp.weight w a := by
  rw [Finsupp.weight_apply]
  exact Finset.sum_nonneg fun u _ => nsmul_nonneg (hw u).le _
variable [Finite σ]
/-- 用和式控制连乘 -/
theorem cardNonneg2 (hw: ∀ v, 0 < w v) (s: Finset σ): ∀ T: ℝ, 0 ≤ T →
    (s.card.factorial * ∏ v ∈ s, w v) * (pts w s (· ≤ T)).ncard ≤ (T + ∑ v ∈ s, w v)^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => intro T hT; simp [pts4 (w := w) (P := (· ≤ T)) hT]
  | insert v s hvAux ih =>
    have hv0Aux := hw v
    have hS: 0 ≤ ∑ u ∈ s, w u := Finset.sum_nonneg fun u _ => (hw u).le
    rw [Finset.card_insert_of_notMem hvAux, Finset.prod_insert hvAux, Finset.sum_insert hvAux, Nat.factorial_succ]
    refine submFgIffFinDim hv0Aux fun T hrec hT => ?_
    rw [pts5 hw hvAux (T := T) fun _ hx => hx]
    simp only [← le_sub_iff_add_le]
    have h₁ := mul_le_mul_of_nonneg_left (ih T hT) (show (0: ℝ) ≤ (s.card + 1) * w v by positivity)
    have h₂: (((s.card + 1) * s.card.factorial: ℕ) * (w v * ∏ u ∈ s, w u)) *
        (pts w (insert v s) (· ≤ T - w v)).ncard ≤ (T + ∑ u ∈ s, w u)^(s.card + 1) := by
      rcases le_or_gt 0 (T - w v) with h | h
      · exact (hrec h h).trans_eq (by congr 1; ring)
      · have: pts w (insert v s) (· ≤ T - w v) = ∅ :=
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

/- P.M19582 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
section count
variable {σ: Type} [Fintype σ] {w: σ → ℝ}
/-- 用商控制条件集 -/
theorem finsuppLeCard (hw: ∀ v, 0 < w v) {T: ℝ} (hT: 0 ≤ T) :
    ({a: σ →₀ ℕ | Finsupp.weight w a ≤ T}.ncard: ℝ) ≤
      (T + ∑ v, w v)^Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) := by
  have hP: 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := BinDeg3.cardNonneg2 hw Finset.univ T hT
  rw [BinDeg3.ptsEqFinsupp, Finset.card_univ] at h
  rwa [le_div_iff₀' (by positivity)]
end count
variable {p: ℕ} [Fact p.Prime] {ι: Type} [Fintype ι] [DecidableEq ι] {dep: ι → ℕ} {K: Type} [Field K]
end APF.PPM.WCP
end
end

/- P.M06306 -/
section
section
noncomputable section
namespace ExpBd.RothTheorem
open APF APF.PPM.WCP MvPolynomial
/-- 要求系数属于smDep2 -/
def PrMvP17: Prop :=
  ∀ (p: ℕ) [Fact p.Prime] (ι: Type) [Fintype ι] [DecidableEq ι] (w: ι → ℕ) (n d j: ℕ)
      (G: MvPolynomial ι ℤ),
    G.IsWeightedHomogeneous w d → j < n →
    (aeval (aevalId p (fun _: ι => n) (ResGeo.PFC p)) G).coeff j ∈
      smDep2 p (fun _: ι => n) (ResGeo.PFC p) (fun l => (w l: ℝ))
              ((d: ℝ) * (p: ℝ)^(j + 1) / (p: ℝ)^n)
end ExpBd.RothTheorem
end
end
end

