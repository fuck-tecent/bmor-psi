import Conjectures.Goldbach.AlreadRationalRadical.ChartWeights
import Conjectures.Goldbach.AlreadRationalRadical.ResidueLogarithms
import Conjectures.Goldbach.AlreadRationalRadical.IntegerCoordinateReduction

/-! 比较整数坐标的多项式取值与维特坐标的代入，并控制归一化后的对数误差。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M90351 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA APF.ResGeo
variable {p m:ℕ} [Fact p.Prime] {Ω:FMS.{0} (PFC p)} {κ:ℝ} (X:SFModules m Ω κ) {ι:Type}
/-- 改写证在维特扩张中选取h -/
private theorem appBd (hp:p ≠ 2) (n:ℕ): ∃ h:ℤ, 2*h ≡ 1 [ZMOD (p:ℤ)^n] := by
  obtain ⟨k, hk⟩:Odd ((p:ℤ)^n) := ((Fact.out:p.Prime).odd_of_ne_two hp).natCast.pow
  refine ⟨k+1, (Int.modEq_iff_dvd.2 ⟨-1, ?_⟩)⟩
  rw [hk]; ring
omit [Fact p.Prime] in
/-- 核对2⁻¹:ZMod (p^n)与h相等 -/
private theorem zMod117 {n:ℕ} {h:ℤ} (hh:2*h ≡ 1 [ZMOD (p:ℤ)^n]) :
    (2⁻¹:ZMod (p^n)) = (h:ZMod (p^n)) := by
  have e:((2*h:ℤ):ZMod (p^n)) = ((1:ℤ):ZMod (p^n)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).2 (by exact_mod_cast hh)
  exact ZMod.inv_eq_of_mul_eq_one _ _ _ (by exact_mod_cast e)
/-- 推出PerfectRing (ι→PFC p) p -/
private theorem perfectSF2 (ι:Type):PerfectRing (ι → PFC p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := PFC p) (p := p)).comp_left⟩
/-- 由cast_sub推得wittVec130 -/
private theorem wittVec130 {n:ℕ} {z r:ℤ} (h:(z:ZMod (p^n)) = (r:ZMod (p^n))) :
    ∀ j < n, (z:WittVector p (PFC p)).coeff j = (r:WittVector p (PFC p)).coeff j := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.symm
  have e:(z:WittVector p (PFC p))-r = (k:WittVector p (PFC p))*(p:WittVector p (PFC p))^n := by
    rw [← Int.cast_sub, hk]; push_cast; ring
  rw [WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero, e]
  exact fun j hj => WittVector.mul_pow_charP_coeff_zero _ hj
omit [Fact p.Prime] in
/-- 将valStrictBd值化为hyp 1 a -/
private theorem submoduleIdentity_31P342 (a:ℕ) (u:VecPow p m):valStrictBd (sm42 a u) (hyp 1 a) = hyp 1 a := by
  have fix: ∀ v ∈ hyp (1:stabPow p m) a, (sm42 a u).1 v = v := fun v hvAux => by
    rw [smEqErase, sgModIff.1 hvAux, zero_smul, add_zero]
  refine le_antisymm ?_ fun v hvAux => ⟨v, hvAux, fix v hvAux⟩
  rintro _ ⟨v, hvAux, rfl⟩
  exact (fix v hvAux).symm ▸ hvAux
/-- 用映射定义wittVec22 -/
private abbrev wittVec22 (ξ:WittVector p (ι → PFC p)) (i:ι):WittVector p (PFC p) :=
  WittVector.map (Pi.evalRingHom (fun _ => PFC p) i) ξ
/-- 定义smSF38 -/
private def smSF38 (p m:ℕ) [Fact p.Prime] (c:ℤ) (τ:ι → PFC p):submSubfldSubfld2 p m ι := [(c • bVec 1, τ), (-(c • bVec 1), -τ)]
/-- 用flatten定义ofFnSF -/
private def ofFnSF (m:ℕ) (h:ℤ) (ξ:WittVector p (ι → PFC p)):submSubfldSubfld2 p m ι :=
  (List.ofFn fun j:Fin (m+1) => smSF38 p m ((p:ℤ)^(j:ℕ)*h) (ξ.coeff j^p^(m+1-1-j))).flatten
/-- 把finAdj化为smA -/
private theorem smEqCol (c:ℤ) (τ:ι → PFC p):finAdj (smSF38 p m c τ) = smA (c • (colId τ-colId (-τ))) (bVec 1) := by
  rw [smul_sub, sub_eq_add_neg, ← neg_smul, add37, colEqFinsupp, colEqFinsupp, neg_smul]
  simp [finAdj, smSF38]
/-- 对l归纳，将finAdj化为和 -/
private theorem flattenEqSum (l:List (submSubfldSubfld2 p m ι)):finAdj l.flatten = (l.map finAdj).sum := by
  induction l with
  | nil => simp [finAdj]
  | cons 𝔴 l ih => rw [List.flatten_cons, add112, ih, List.map_cons, List.sum_cons]
/-- 对s归纳，将smA展开为有限和 -/
private theorem contDiffGtSum {J:Type} (s:Finset J) (χ:J → monCol (ι → PFC p)) (w:VecPow p m) :
    smA (∑ j ∈ s, χ j) w = ∑ j ∈ s, smA (χ j) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using srMvPS3 w
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, add37, ih]
/-- 逐项，把finAdj化为smA -/
private theorem smSF12 [CharP (ι → PFC p) p] [PerfectRing (ι → PFC p) p] (h:ℤ) (ξ:WittVector p (ι → PFC p)) :
    finAdj (ofFnSF m h ξ) = smA (colCoeff (m+1) h ξ) (bVec 1) := by
  rw [ofFnSF, flattenEqSum, List.map_ofFn, List.sum_ofFn, colCoeff, contDiffGtSum]
  exact Finset.sum_congr rfl fun j _ => smEqCol _ _
namespace SFModules
/-- 改写得X.finsuppEqAdd 0=X.nlA 0 -/
private theorem zeroSmulEq:X.finsuppEqAdd 0 = X.nlA 0 := by rw [finsuppEqAdd, zero_smul, mvP33]
/-- 将积写作sgSub值 -/
private theorem smEqMvP2 (u:VecPow p m) (D:ℕ) (t:(PFC p)ˣ) :
    X.a (sm42 0 u)*sgSub ((X.nlA 0).tor p D t)*X.a (sm42 0 (-u)) = sgSub ((X.mvP3 u).tor p D t) := by
  have lv:X.sf8 (sm42 0 u) (X.mvP3 0) = X.mvP3 u := by
    rw [X.sfEqMvP2 (submoduleIdentity_31P342 0 u) (u := u) (by rw [smEqErase]; simp)]
    simp
  rw [torEqSF, ← mvP33, lv, mul_assoc, ← map_mul, ← sm21, add_neg_cancel, smEqZ, map_one, mul_one]
/-- 用外延性，将sgSub化为积 -/
theorem torEqTor (D:ℕ) (w:ZMod (p^(m+1))) (τ:PFC p):sgSub (torUnits X.finsuppEqAdd D w τ) =
    X.gam 0 ((w*2⁻¹) • bVec 1) D τ*X.gam 0 (-((w*2⁻¹) • bVec 1)) D (-τ) := by
  by_cases h:τ = 0
  · simp [torUnits, h, gamEqOne]
  have h': -τ ≠ 0 := neg_ne_zero.2 h
  have neg:Units.mk0 (-τ) h' = -1*Units.mk0 τ h := by ext; simp
  have quot:sgSub ((X.nlA 0).tor p D (Units.mk0 τ h))*sgSub ((X.nlA 0).tor p D (Units.mk0 (-τ) h'))⁻¹ =
      sgSub ((X.nlA 0).tor p D (-1)) := by
    rw [← map_mul, ← map_inv, ← map_mul]
    congr 2
    ext; simp [h]
  have prod:sgSub ((X.nlA 0).tor p D (Units.mk0 (-τ) h')) =
      sgSub ((X.nlA 0).tor p D (-1))*sgSub ((X.nlA 0).tor p D (Units.mk0 τ h)) := by
    rw [neg, map_mul, map_mul]
  rw [torUnits, dite_eq_right h, torZMod, zeroSmulEq, finsuppEqAdd, gam, gam, dite_eq_right h, dite_eq_right h', prod, map_mul,
    map_mul, map_mul, ← smEqMvP2]
  simp only [mul_assoc]
  rw [← mul_assoc (sgSub ((X.nlA 0).tor p D (Units.mk0 τ h))), quot]
/-- 把X.sub11化为sgSub -/
private theorem smEqUnits {c:ℤ} {w:ZMod (p^(m+1))} (hc:w*2⁻¹ = c) (τ:ι → PFC p) (D:ℕ) (i:ι) :
    X.sub11 (smSF38 p m c τ) D i = sgSub (torUnits X.finsuppEqAdd D w (τ i)) := by
  rw [torEqTor, hc, Int.cast_smul_eq_zsmul]
  simp [sub11, subA6, submSubfldSubfld2.at, smSF38]
/-- 对l归纳，将X.sub11化为积 -/
private theorem flattenEqProd (l:List (submSubfldSubfld2 p m ι)) (D:ℕ) (i:ι) :
    X.sub11 l.flatten D i = (l.map fun 𝔴 => X.sub11 𝔴 D i).prod := by
  induction l with
  | nil => simp [sub11, subA6, submSubfldSubfld2.at]
  | cons 𝔴 l ih => rw [List.flatten_cons, mul337, ih, List.map_cons, List.prod_cons]
variable {h:ℤ} (hh:2*h ≡ 1 [ZMOD (p:ℤ)^(m+1)])
include hh in
/-- 逐点，把X.sub11化为sgSub -/
private theorem wittVec83 (ξ:WittVector p (ι → PFC p)) (D:ℕ) (i:ι) :
    X.sub11 (ofFnSF m h ξ) D i = sgSub (ofFnUnits X.finsuppEqAdd D (wittVec22 ξ i)) := by
  rw [ofFnSF, flattenEqProd, ofFnUnits, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun j => ?_)
  exact X.smEqUnits (w := (p:ZMod (p^(m+1)))^(j:ℕ)) (by rw [zMod117 hh]; push_cast; rfl) _ D i
section ConeClosedBallCondition
variable [CharP (ι → PFC p) p] [PerfectRing (ι → PFC p) p]
include hh
/-- 化简验证AtTopH -/
private theorem wittVecGt7 (ξ:WittVector p (ι → PFC p)) (χ:monCol (ι → PFC p)) :
    AtTopH p (fun D i => sgSub (ofFnUnits X.finsuppEqAdd D (wittVec22 ξ i)) • X.pxA (smA χ (bVec 1)) D i)
      (X.pxA (smA (colCoeff (m+1) h ξ+χ) (bVec 1))) := by
  simpa only [X.wittVec83 hh, smSF12, add37] using X.addGt32 (ofFnSF m h ξ) (smA χ (bVec 1))
/-- 化简验证AtTopH -/
private theorem wittVecGt8 (ξ:WittVector p (ι → PFC p)) :
    AtTopH p (fun D i => sgSub (ofFnUnits X.finsuppEqAdd D (wittVec22 ξ i)) • (X.finsuppEqAdd 0).up) (X.pxA (smA (colCoeff (m+1) h ξ) (bVec 1))) := by
  simpa only [srMvPS3, evalE18, add_zero, zeroSmulEq, aevalId2L] using X.wittVecGt7 hh ξ 0
/-- 验证数乘满足AtTopH -/
private theorem wittVecGt10 (hp:p ≠ 2) (ξ ε:WittVector p (ι → PFC p)) :
    AtTopH p (fun D i => sgSub (ofFnUnits X.finsuppEqAdd D (wittVec22 (ξ+ε) i)) • (X.finsuppEqAdd 0).up)
      fun D i => sgSub (ofFnUnits X.finsuppEqAdd D (wittVec22 ξ i)) • sgSub (ofFnUnits X.finsuppEqAdd D (wittVec22 ε i)) • (X.finsuppEqAdd 0).up :=
  ((X.wittVecGt8 hh (ξ+ε)).trans (X.smSF15 (addPow hp hh ξ ε))).trans
    ((((X.wittVecGt8 hh ε).smul _).trans (X.wittVecGt7 hh ξ _)).symm)
end ConeClosedBallCondition
variable (hp:p ≠ 2)
include hp
/-- 用map_add推出AtTopH -/
theorem wittSF3:AtTopH p (ι := WittVector p (PFC p) × WittVector p (PFC p))
    (fun D q => sgSub ((ofFnUnits X.finsuppEqAdd D q.2)⁻¹*(ofFnUnits X.finsuppEqAdd D q.1)⁻¹*ofFnUnits X.finsuppEqAdd D (q.1+q.2)) • (X.finsuppEqAdd 0).up)
    fun _ _ => (X.finsuppEqAdd 0).up := by
  obtain ⟨h, hh⟩ := appBd hp (m+1)
  have := perfectSF2 (p := p) (WittVector p (PFC p) × WittVector p (PFC p))
  let ξ:WittVector p (WittVector p (PFC p) × WittVector p (PFC p) → PFC p) := WittVector.mk p fun j q => q.1.coeff j
  let ε:WittVector p (WittVector p (PFC p) × WittVector p (PFC p) → PFC p) := WittVector.mk p fun j q => q.2.coeff j
  have hξ: ∀ q, wittVec22 ξ q = q.1 := fun q => WittVector.ext fun _ => rfl
  have hε: ∀ q, wittVec22 ε q = q.2 := fun q => WittVector.ext fun _ => rfl
  have haddAux: ∀ q, wittVec22 (ξ+ε) q = q.1+q.2 := fun q => by rw [← hξ, ← hε]; exact map_add _ _ _
  have key := (X.wittVecGt10 hh hp ξ ε).smul fun D q => sgSub ((ofFnUnits X.finsuppEqAdd D q.2)⁻¹*(ofFnUnits X.finsuppEqAdd D q.1)⁻¹)
  simp only [hξ, hε, haddAux, ← mul_smul, ← map_mul] at key
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, map_one, one_smul] using key
/-- 构造AtTopH所需见证 -/
private theorem valEqOne20 (r:ℤ) :
    AtTopH p (ι := Unit) (fun D _ => sgSub (ofFnUnits X.finsuppEqAdd D r) • (X.finsuppEqAdd 0).up) fun _ _ => (X.finsuppEqAdd r).up := by
  obtain ⟨h, hh⟩ := appBd hp (m+1)
  have := perfectSF2 (p := p) Unit
  have key := (X.wittVecGt8 hh (r:WittVector p (Unit → PFC p))).trans (X.smSF15 (wittVecPow hp hh r))
  rw [colEqFinsupp] at key
  simpa only [map_intCast, finsuppEqAdd, Int.cast_smul_eq_zsmul] using key.trans (X.sfGtMvP _)
/-- 构造AtTopH所需见证 -/
theorem neZeroNeZero:AtTopH p (ι := ℤ) (fun D z => sgSub (ofFnUnits X.finsuppEqAdd D z) • (X.finsuppEqAdd 0).up) fun _ z => (X.finsuppEqAdd z).up := by
  have:NeZero (p^(m+1)) := ⟨pow_ne_zero _ (Fact.out:p.Prime).ne_zero⟩
  refine AtTopH.finAbove (fun z:ℤ => (z:ZMod (p^(m+1)))) fun j => ?_
  have res: ∀ z:{z:ℤ // (z:ZMod (p^(m+1))) = j},
      ((z:ℤ):ZMod (p^(m+1))) = ((j.val:ℤ):ZMod (p^(m+1))) := fun z => by simp [z.2]
  refine (AtTopH.ofeqA fun D z => ?_).trans (((X.valEqOne20 hp j.val).comp fun _ _ => ()).trans (AtTopH.ofeqA fun D z => ?_))
  · rw [ofFnProdEq X.finsuppEqAdd D (wittVec130 (res z))]
  · rw [res z]
end SFModules
end APF.PPM
end
end

/- P.M64368 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA APF.ResGeo
variable {p m:ℕ} [Fact p.Prime] {Ω M:FMS.{0} (PFC p)} {κ:ℝ}
/-- 由同余性证PrStab非空 -/
private theorem isHomUnitsGt {n D:ℕ} {c:ℝ} (L:ZMod (p^n) → MatMod Ω) (hL: ∀ z, (L z).degEv = (L 0).degEv)
    {Φ:Ω.toSMS.Hom M.toSMS} (h:FMS.SubAppH Φ)
    (castGtNe: ∀ ξ ε, SuccH (sgSub ((ofFnUnits L D ε)⁻¹*(ofFnUnits L D ξ)⁻¹*ofFnUnits L D (ξ+ε)) • (L 0).up) (L 0).up (c/(p:ℝ)^D))
    (pt: ∀ z:ℤ, SuccH (sgSub (ofFnUnits L D z) • (L 0).up) (L z).up (c/(p:ℝ)^D)) :
    Nonempty (PrStab (fun z => (L z).map h) D c) := by
  obtain ⟨co, optionEquivLeftCoeff, g, g', mvPNeEval, adjLeSm⟩ := exCommuteStab (fun z => (L z).map h) D fun z => congrArg (isHomA h) (hL z)
  refine ⟨⟨ofFnUnits _ D, one35 _ D, co, optionEquivLeftCoeff, g, g', mvPNeEval, adjLeSm, fun ξ ε => ?_, fun z => ?_⟩⟩
  · have := (isHomIff h).2 (castGtNe ξ ε)
    have inv: ∀ η, Units.map (appIdSub Φ).toMonoidHom (ofFnUnits L D η)⁻¹ = (ofFnUnits (fun z => (L z).map h) D η)⁻¹ :=
      fun η => (map_inv _ _).trans (congrArg _ (unitsE L D h η))
    rwa [isHomEqSgSub, (Units.map _).map_mul, (Units.map _).map_mul, inv, inv, unitsE L D h] at this
  · have := (isHomIff h).2 (pt z)
    rwa [isHomEqSgSub, unitsE L D h] at this
/-- 选取c满足Nonempty -/
theorem exAtTop2 (hp:p ≠ 2) (X:SFModules m Ω κ) {Φ:Ω.toSMS.Hom M.toSMS} (h:FMS.SubAppH Φ) :
    ∃ c:ℝ, ∀ᶠ D in atTop, Nonempty (PrStab (n := m+1) (fun z => (X.finsuppEqAdd z).map h) D c) := by
  obtain ⟨c₁, castGtNe⟩ := X.wittSF3 hp
  obtain ⟨c₂, pt⟩ := X.neZeroNeZero hp
  refine ⟨max c₁ c₂, ?_⟩
  filter_upwards [castGtNe, pt] with D castGtNe pt
  refine isHomUnitsGt X.finsuppEqAdd (fun z => (X.stabEq2 z).trans (X.stabEq2 0).symm) h (fun ξ ε => ?_) fun z => ?_
  · exact (castGtNe (ξ, ε)).mono (by gcongr; exact le_max_left _ _)
  · exact (pt z).mono (by gcongr; exact le_max_right _ _)
end APF.PPM
end
end

/- P.M83425 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
open RMA APF.ResGeo
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} {n:ℕ} {ζ:Ultralimits.BotCases W n} {κ:ℝ}
  {σ:Type} [Fintype σ] [DecidableEq σ] {j:σ → ℕ} {E:σ × Bool → MSS → ZMod (p^n)}
omit [Fintype σ] in
/-- 用外延性，将eval3化为和 -/
private theorem insertEqSingle {β:σ} {T:Finset σ} (h:β ∉ T):eval3 (insert β T) = Pi.single β 1+eval3 T := by
  ext β':1
  by_cases e:β' = β
  · simp [eval3, e, h]
  · simp [eval3, e]
namespace CardSubMemH
variable (d:CardSubMemH ζ κ j E)
/-- 把fractionSr化为APF.RMA.box -/
private theorem insert4 (z:σ → ℤ) {β:σ} {T:Finset σ} (h:β ∉ T) :
    fractionSr ζ j E z (eval3 (insert β T)) 0 = (APF.RMA.box ((d.prod5 β (z β)).up) (fractionSr ζ j E z (eval3 T) 0)) := by
  rw [← d.singleEqProd2, ← d.add143, insertEqSingle h, add_zero]
include d in
/-- z换成z'不改变fractionSr -/
private theorem indOnEmptyEq2 {z z':σ → ℤ} {T:Finset σ} (h: ∀ β ∈ T, z β = z' β) :
    fractionSr ζ j E z (eval3 T) 0 = fractionSr ζ j E z' (eval3 T) 0 := by
  induction T using Finset.induction_on with
  | empty => exact (d.evalEqU z fun _ => le_rfl).trans (d.evalEqU z' fun _ => le_rfl).symm
  | insert β T hβ ih =>
    rw [d.insert4 z hβ, d.insert4 z' hβ, h β (Finset.mem_insert_self β T),
      ih fun β' hβ' => h β' (Finset.mem_insert_of_mem hβ')]
/-- 核验分次算子中的prod5 -/
private theorem mvPIffMat (β β':σ) (h:β ≠ β') (w w') :
    (d.prod5 β w).DifferentiableIcc (d.prod5 β' w').up ∧ (d.prod5 β w).DifferentiableIcc (d.prod5 β' w').degEv := d.prod15 h w w'
variable {d} {D:ℕ} {c:ℝ} (u: ∀ β, PrStab (d.prod5 β) D c)
/-- 由valInvMulE构造over8 -/
private def over8 (ξ:PPM.WCP.Pt p σ (midCl p)):(mvMat W.M)ˣ :=
  valInvMulE d.mvPIffMat (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)
/-- 核对(over8 u ξ).1与univList相等 -/
private theorem over5 (ξ:PPM.WCP.Pt p σ (midCl p)):(over8 u ξ).1 = univList fun β => ((u β).U (ξ β)).1 := rfl
/-- 展开证核对over8与univList相等 -/
private theorem over4 (ξ:PPM.WCP.Pt p σ (midCl p)):(over8 u ξ)⁻¹.1 = univList fun β => ((u β).U (ξ β))⁻¹.1 := rfl
/-- 用外延性得over8 u 0=1 -/
private theorem overEqOne:over8 u 0 = 1 := Units.ext (by simp only [over5, Pi.zero_apply, PrStab.U_zero]; exact one48)
/-- 由cell推得cellOverGt -/
private theorem cellOverGt {f:σ → WittVector p (midCl p) → mvMat W.M} {co: ∀ β, (Fin (j β+1) →₀ ℕ) → mvMat W.M}
    (hf: ∀ β ξ, Over (d.prod5 β) (f β ξ)) (grA: ∀ β, IsLocalIdeal (d.prod5 β 0) D (f β) (co β)) :
    d.midMem.SAEndSupp D fun ξ => univList fun β => f β (ξ β) := fun k k' => by
  have cell := d.midMem.max11 d.cellIff2.hCellEqProd d.cellIff2.hCellEqProd2 D
  have pr: ∀ (k:σ → ℤ) β, Over (d.prod5 β) ((d.prod5 β 0).degMinpoly p D (k β)) := fun _ _ => .instMulIdCard 0 _
  obtain ⟨x, wt, val⟩ := prodMemSMon (fun β => (grA β).mulMemSMon (k' β) (k β)) Finset.univ.toList
  refine ⟨x, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [wt I hI, Finset.sum_map_toList, Finset.univ_sum_single]
  · rw [cell, cell, mul210 d.mvPIffMat (pr k') fun β => hf β _,
      mul210 d.mvPIffMat (fun β => (pr k' β).mul (hf β _)) (pr k)]
    exact val ξ
/-- 推出Stab (over8 u ξ).1 S -/
private theorem stabOver {S:W.M.Sub Unit} (h: ∀ β w, (d.prod5 β w).MsSetCell S) (ξ:PPM.WCP.Pt p σ (midCl p)) :
    Stab (over8 u ξ).1 S := stabProd (fun β => (u β).stab10 _ (h β)) _
/-- 验证分次算子的Commute -/
private theorem commuteOver (ξ:PPM.WCP.Pt p σ (midCl p)) {F:Set (σ → ℝ)} (hF:MeasurableSet F) :
    Commute (over8 u ξ).1 (d.midMem.e (morGt ⁻¹' F)) :=
  d.midMem.commute16 (msMorGt hF) (stabOver u (fun β w => d.prodCell β w hF) ξ)
    (stabOver u (fun β w => d.prodCell β w hF.compl) ξ)
/-- 按定义，把sub3化为d.C.cell -/
private theorem cell14 (ξ:PPM.WCP.Pt p σ (midCl p)) (β:σ) (a:ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).sub3 (over8 u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  rw [d.cellIff2.hCellEqStep, ← d.single38 0]
  exact aEqB4 (stabOver u (fun β' w => d.lam4 β' w 0 rfl a) ξ) (appEnd _ _).ge
variable (hc:0 ≤ c)
include hc
/-- 由单调性验证LocSm2 -/
private theorem overProd (ξ ε:PPM.WCP.Pt p σ (midCl p)) (β:σ) :
    LocSm2 ((over8 u ε)⁻¹*(over8 u ξ)⁻¹*over8 u (ξ+ε)).1 (d.prod5 β 0).up (d.prod5 β 0).up
      (Fintype.card σ*(c/(p:ℝ)^D)) := by
  have inv: ∀ (ξ:PPM.WCP.Pt p σ (midCl p)) β, Over (d.prod5 β) ((u β).U (ξ β))⁻¹.1 := fun ξ β => ((u β).over _).fderivE
  rw [Units.val_mul, Units.val_mul, over4, over4, over5, mul210 d.mvPIffMat (inv ε) (inv ξ),
    mul210 d.mvPIffMat (fun β => (inv ε β).mul (inv ξ β)) fun β => (u β).over _, ← Finset.card_univ,
    ← Finset.length_toList]
  refine prodA3 (fun β' => ?_) _
  by_cases h:β' = β
  · subst h
    exact (sgSubIff.1 ((u β').castGtNe (ξ β') (ε β'))).1
  · have comapBd := fun a w => (d.prod15 h w 0).1 a
    refine (LocSm2.subZeroSubmSys fun a => ?_).mono (by positivity)
    exact (((u β').stab3 _ (comapBd a)).mul ((u β').stab3 _ (comapBd a))).mul ((u β').stab10 _ (comapBd a))
/-- 由单调性验证LocSm2 -/
private theorem offEqRight {z z':σ → ℤ} {β:σ} (h₀:z β = 0) (off: ∀ β', β' ≠ β → z' β' = z β')
    (T:Finset σ):LocSm2 ((u β).U (z' β)).1 (fractionSr ζ j E z (eval3 T) 0) (fractionSr ζ j E z' (eval3 T) 0) (c/(p:ℝ)^D) := by
  have sumSm2: ∀ T:Finset σ, β ∉ T → LocSm2 ((u β).U (z' β)).1 (fractionSr ζ j E z (eval3 T) 0) (fractionSr ζ j E z' (eval3 T) 0) 0 :=
    fun T hT => by
    rw [d.indOnEmptyEq2 (z := z') (z' := z) fun β' hβ' => off β' fun e => hT (e ▸ hβ')]
    exact .subZeroSubmSys fun a => (u β).stab10 _ fun w => d.lam4 β w z (ite_eq_right hT) a
  by_cases hβ:β ∈ T
  · rw [← Finset.insert_erase hβ, d.insert4 z (T.notMem_erase β), d.insert4 z' (T.notMem_erase β), h₀,
      Int.cast_zero]
    simpa only [add_zero] using (sgSubIff.1 ((u β).pt (z' β))).1.box (sumSm2 _ (T.notMem_erase β))
  · exact (sumSm2 T hβ).mono (by positivity)
/-- 验证积满足LocSm2 -/
private theorem prodGt25 (z:σ → ℤ) (T:Finset σ) {l:List σ} (hl:l.Nodup) :
    LocSm2 (l.map fun β => ((u β).U (z β)).1).prod (fractionSr ζ j E 0 (eval3 T) 0)
      (fractionSr ζ j E (fun β => if β ∈ l then z β else 0) (eval3 T) 0) (l.length*(c/(p:ℝ)^D)) := by
  induction l with
  | nil => simpa [Pi.zero_def] using LocSm2.subZeroSubmSys fun a => Stab.ackMem ((fractionSr ζ j E 0 (eval3 T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have step := offEqRight u hc (z := fun β => if β ∈ l then z β else 0)
      (z' := fun β' => if β' ∈ β :: l then z β' else 0) (ite_eq_right hβ) (fun β' h => by simp [h]) T
    rw [ite_eq_left List.mem_cons_self] at step
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (step.mul (ih hl)).mono (add_comm _ _).le
/-- 用all推出LocSm2 -/
private theorem overVec (z:σ → ℤ) (T:Finset σ):LocSm2 (over8 u (PPM.WCP.wittVec2 p (midCl p) z)).1 (fractionSr ζ j E 0 (eval3 T) 0)
    (fractionSr ζ j E z (eval3 T) 0) (Fintype.card σ*(c/(p:ℝ)^D)) := by
  have all := prodGt25 u hc z T Finset.univ.nodup_toList
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, Finset.length_toList, Finset.card_univ] at all
  exact all
end CardSubMemH
/-- 选取c满足Nonempty -/
theorem CardSubMemH.exAtTop (d:CardSubMemH ζ κ j E) (hp:p ≠ 2): ∃ c:ℕ, ∀ᶠ D in atTop, Nonempty (SACell d.midMem D c) := by
  choose c hc using fun β => exAtTop2 hp (d.b.X β) (d.b.logAbs β)
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨Fintype.card σ * ⌈C⌉₊, (eventually_all.2 hc).mono fun D hD => ?_⟩
  let u: ∀ β, PrStab (d.prod5 β) D ⌈C⌉₊ := fun β => (hD β).some.mono ((hC ⟨β, rfl⟩).trans (Nat.le_ceil C))
  have const:((Fintype.card σ * ⌈C⌉₊ : ℕ):ℝ)/(p:ℝ)^D = Fintype.card σ*(⌈C⌉₊ / (p:ℝ)^D) := by
    rw [Nat.cast_mul, mul_div_assoc]
  refine ⟨{ U := over8 u
            zero := overEqOne u
            poly := cellOverGt (fun β => (u β).over) fun β => (u β).smE
            hGt_5 := cellOverGt (fun β ξ => ((u β).over ξ).fderivE) fun β => (u β).hGt_6
            measurableSetCommute := fun ξ _ => commuteOver u ξ
            hCell3 := cell14 u
            castGtNe := fun ξ ε β a => ?_
            pt := fun z T a => const ▸ overVec u (Nat.cast_nonneg _) z T a }⟩
  rw [const]
  exact (congrArg _ (d.cellIff2.hCellEqProd β a)).trans_le
    ((overProd u (Nat.cast_nonneg _) ξ ε β a).trans_eq (d.cellIff2.hCellEqProd β _).symm)
end APF.PPM.WittGeo
end
end

/- P.M60705 -/
section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace Arithmetic.G
open APF
open APF.PPM (UFRep)
open APF.PPM.WittGeo (CardSubMemH BindD fIff evalEqZero3 eval3)
/-- 要求DepNeZeroDep含dep25及dep24 -/
structure DepNeZeroDep:Prop where
  dep25: ∀ {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ} {p:ℕ} [Fact p.Prime]
    [NeZero p] {W:ResGeo.ResGG p} {n:ℕ} {ζ:Ultralimits.BotCases W n} {κ:ℝ}
    {E:mat2 dep → ResGeo.MSS → ZMod (p^n)} (d:CardSubMemH ζ κ (fIff dep) E) {σ:ℝ} {s:UFRep}
    {P:BindD}, Nonempty (InrD dep) → P.A = s.A*σ →
      (UFRep.M dep s (V := ι → ZMod (p^n))).eval (prodGt2 ζ E σ) = d.midMem.M P
  dep24: ∀ {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ} {p:ℕ} [Fact p.Prime]
    [NeZero p] {W:ResGeo.ResGG p} {n:ℕ} {ζ:Ultralimits.BotCases W n} {κ:ℝ}
    {E:mat2 dep → ResGeo.MSS → ZMod (p^n)} (d:CardSubMemH ζ κ (fIff dep) E) {σ:ℝ} {s:UFRep}
    {P:BindD}, Nonempty (InrD dep) → P.A = s.A*σ → P.N = s.N*σ → P.Δ = s.ε*P.N →
      (UFRep.psIdl dep s (V := ι → ZMod (p^n))).eval (prodGt2 ζ E σ) = d.midMem.psIdl P
  depE7: ∀ {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ} {p:ℕ} [Fact p.Prime]
    [NeZero p] {W:ResGeo.ResGG p} {n:ℕ} {ζ:Ultralimits.BotCases W n} {κ:ℝ}
    {E:mat2 dep → ResGeo.MSS → ZMod (p^n)} (d:CardSubMemH ζ κ (fIff dep) E) {σ:ℝ} {s:UFRep}
    {P:BindD}, Nonempty (InrD dep) → P.A = s.A*σ → P.N = s.N*σ → P.Δ = s.ε*P.N →
    ∀ (z:ι → ZMod (p^n)) (T:Finset ι) (θ:ℝ),
      (UFRep.S dep s (.t z T θ)).eval (prodGt2 ζ E σ) =
        d.midMem.M P ⊓ d.midMem.Y (fun β => ((z β.1.1).val:ℤ)) (eval3 (evalEqZero3 dep T)) 0
          ((evalEqZero3 dep T).card*P.A-θ*P.N) ⊔ d.midMem.psIdl P
  valMap: ∀ {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ} {p:ℕ} [Fact p.Prime]
    [NeZero p] {W:ResGeo.ResGG p} {n:ℕ} {ζ:Ultralimits.BotCases W n} {κ:ℝ}
    {E:mat2 dep → ResGeo.MSS → ZMod (p^n)} (d:CardSubMemH ζ κ (fIff dep) E) {σ:ℝ} {s:UFRep}
    {P:BindD}, Nonempty (InrD dep) → P.A = s.A*σ → P.N = s.N*σ → P.Δ = s.ε*P.N →
    ∀ (ω:ι → ℝ≥0) (γ:ℝ),
      (UFRep.S dep s (V := ι → ZMod (p^n)) (.c ω γ)).eval (prodGt2 ζ E σ) =
        d.midMem.M P ⊓ d.midMem.Y 0 0 (fun β => ω β.1.1) (γ*P.N) ⊔ d.midMem.psIdl P
  depE15: ∀ {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ} {p:ℕ} [Fact p.Prime] {n:ℕ},
    (∀ l, dep l ≤ n) → ∀ (y:ι → ℤ) (w:ι → ℝ) (θ:ℝ),
      PPM.WCP.smDep4 dep (ResGeo.PFC p)
          (PPM.WCP.wittVec2 p (ResGeo.PFC p) y) w θ =
        PPM.WCP.smDep4 dep (ResGeo.PFC p)
          (PPM.WCP.wittVec2 p (ResGeo.PFC p)
            fun l => ((y l:ZMod (p^n)).val:ℤ)) w θ
end Arithmetic.G
end
end

/- P.M04007 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.G
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (CardSubMemH smZMod57 smZMod56 fIff degNeEval morGt srA eval3 evalEqZero3 BindD MatZeroLocus msMorGt)
namespace AtomsInter
section Finite
variable {Ω L B:Type} [MeasurableSpace Ω] [CRL L] (C:MsSpaceCell Ω L) {F:B → Set Ω}
/-- 对t归纳，把C.cell化为下确界 -/
theorem cellEqInf (hF: ∀ β, MeasurableSet (F β)) (t:Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.hCellEqTop
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert,
      C.hCellE _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih, Finset.inf_insert]
/-- 对t归纳，把C.cell化为上确界 -/
theorem cellEqSup (hF: ∀ β, MeasurableSet (F β)) (t:Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cellEqBot
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert,
      C.hCell2 _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih, Finset.sup_insert]
variable [Fintype B]
/-- 用外延性证S的等价判据 -/
theorem cellIff5 (hF: ∀ β, MeasurableSet (F β)) {S:L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e:{ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cellEqInf C hF]
  simp
/-- 用量化式刻画C.cell -/
theorem cellIff4 (hF: ∀ β, MeasurableSet (F β)) {S:L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e:{ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cellEqSup C hF]
  simp
end Finite
section SubgroupCoreConditionCondition
variable {B:Type} [Fintype B] [DecidableEq B] (β:B) (ω:srA B)
/-- 将degNeEval值化为morGt ω β -/
theorem single37:degNeEval (Pi.single β 1) (Pi.single β 1) ω = morGt ω β := by
  simp [degNeEval, morGt, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]
/-- 将degNeEval值化为(ω β).2 -/
theorem single35:degNeEval 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [degNeEval, Pi.single_apply, apply_ite NNReal.toReal]
omit [Fintype B] [DecidableEq B] in
/-- 验证条件集满足MeasurableSet -/
theorem msSetBd3 (a:ℝ):MeasurableSet {ω:srA B | a ≤ morGt ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp msMorGt)
omit [Fintype B] [DecidableEq B] in
/-- 验证条件集满足MeasurableSet -/
theorem msSetBd4:MeasurableSet {ω:srA B | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)
end SubgroupCoreConditionCondition
section Blocks
variable {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ}
/-- 把sgEval化为基数 -/
theorem depE3 (T:Finset ι):sgEval dep T = (evalEqZero3 dep T).card := by
  unfold sgEval evalEqZero3 InrD.submatId
  congr 1
  exact Finset.filter_congr_decidable _ _ _
/-- 用UFRep.dep7刻画S -/
theorem sLeDep {L:Type} [Lattice L] (s:UFRep) {V:Type} [Zero V] (f:DepTight dep V → L)
    (hB:Nonempty (InrD dep)) (S:L) :
    S ≤ (UFRep.M dep s (V := V)).eval f ↔ ∀ β, S ≤ (UFRep.dep7 dep s β).eval f := by
  have hmem: ∀ β:InrD dep, β ∈ (Finset.univ:Finset (InrD dep)).toList :=
    fun β => Finset.mem_toList.2 (Finset.mem_univ β)
  unfold UFRep.M
  split
  next h =>
    have := hmem hB.some
    rw [h] at this
    exact absurd this List.not_mem_nil
  next β₀ l h =>
    rw [sm6.smIffEval2]
    simp only [List.forall_mem_map]
    constructor
    · rintro ⟨h0, hl⟩ β
      have hβ := hmem β
      rw [h] at hβ
      rcases List.mem_cons.1 hβ with rfl | hβ
      exacts [h0, hl β hβ]
    · intro H
      exact ⟨H β₀, fun β _ => H β⟩
end Blocks
section Atoms
variable {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ} {p:ℕ} [Fact p.Prime] [NeZero p]
  {W:ResGeo.ResGG p} {n:ℕ} {ζ:Ultralimits.BotCases W n} {κ:ℝ}
omit [Fact p.Prime] in
omit [Fintype ι] [DecidableEq ι] in
/-- 逐点，把rkE dep y E化为smZMod57 -/
theorem depE6 (y:ι → ZMod (p^n)) (E:mat2 dep → ResGeo.MSS → ZMod (p^n)) :
    rkE dep y E = smZMod57 (fun β:InrD dep => ((y β.1.1).val:ℤ)) E := by
  funext ⟨β, b⟩
  cases b
  · change E (β, false)+y β.1.1 • E (β, true) =
      E (β, false)+(((y β.1.1).val:ℤ):ZMod (p^n)) • E (β, true)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rfl
omit [Fintype ι] [DecidableEq ι] in
/-- 按定义，把权重化为smZMod56 -/
theorem finsuppEqSum (s t:InrD dep → ℝ≥0):wt dep (n := n) s t = smZMod56 n (fIff dep) s t := rfl
variable {E:mat2 dep → ResGeo.MSS → ZMod (p^n)} (d:CardSubMemH ζ κ (fIff dep) E) (σ:ℝ)
include d in
/-- 把prodGt2化为d.midMem.Y -/
theorem mul166 (x:DepTight dep (ι → ZMod (p^n))):prodGt2 ζ E σ x =
    d.midMem.Y (fun β => ((x.y β.1.1).val:ℤ)) x.s x.t (x.β*σ) := by
  unfold prodGt2
  rw [depE6, finsuppEqSum]
  rfl
/-- 由同余性求prodGt2的值 -/
theorem cell3 (s t:InrD dep → ℝ≥0) (c:ℝ) :
    prodGt2 ζ E σ ⟨0, s, t, c⟩ = d.midMem.C.cell {ω | c*σ ≤ degNeEval s t ω} := by
  rw [mul166 d, ← d.midMem.one7]
  congr 1
  funext β
  simp
/-- 化简求prodGt2的值 -/
theorem intEqCell (β:InrD dep) (α:ℝ) :
    prodGt2 ζ E σ (UFRep.intE dep β α) = d.midMem.C.cell {ω | α*σ ≤ morGt ω β} := by
  simp only [UFRep.intE, cell3 d, single37]
/-- 化简求prodGt2的值 -/
theorem singleEqCell (β:InrD dep) :
    prodGt2 ζ E σ ⟨0, 0, Pi.single β 1, 0⟩ = d.midMem.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [cell3 d, single35, zero_mul]
variable {σ} {s:UFRep} {P:BindD} (hB:Nonempty (InrD dep)) (hA:P.A = s.A*σ)
  (hN:P.N = s.N*σ) (hΔ:P.Δ = s.ε*P.N)
include hB hA in
/-- 把求值化为d.midMem.M -/
theorem dep25:(UFRep.M dep s (V := ι → ZMod (p^n))).eval (prodGt2 ζ E σ) = d.midMem.M P := by
  refine eq_of_forall_le_iff fun S => ?_
  have cell := cellIff5 d.midMem.C (S := S)
    fun β => (msSetBd3 (B := InrD dep) β P.A).inter (msSetBd4 β)
  simp only [d.midMem.C.hCellE _ _ (msSetBd3 _ _) (msSetBd4 _), le_inf_iff] at cell
  refine Iff.trans ?_ cell.symm
  rw [sLeDep s _ hB]
  simp only [UFRep.dep7, sm6.eval20, sm6.atomE, le_inf_iff, intEqCell d, singleEqCell d, hA]
include hB hA hN hΔ
/-- 将求值写作d.midMem.psIdl值 -/
theorem dep24:(UFRep.psIdl dep s (V := ι → ZMod (p^n))).eval (prodGt2 ζ E σ) = d.midMem.psIdl P := by
  have hMsSetEqBy:MeasurableSet {ω:srA (InrD dep) | ∃ β, P.A+P.Δ ≤ morGt ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => msSetBd3 β _
  have hMsSet3:MeasurableSet {ω:srA (InrD dep) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
  have cut:prodGt2 ζ E σ (UFRep.evRange dep s 1 1) = d.midMem.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [UFRep.evRange, cell3 d, one_mul, hN]
    congr 1
    ext ω
    simp [degNeEval]
  have scale:(s.A+s.ε*s.N)*σ = P.A+P.Δ := by rw [hΔ, hA, hN]; ring
  rw [UFRep.psIdl, sm6.eval20, dep25 d hB hA, MatZeroLocus.psIdl, BindD.sr50,
    d.midMem.C.hCellE _ _ P.msSetSr (hMsSetEqBy.union hMsSet3),
    d.midMem.C.hCell2 _ _ hMsSetEqBy hMsSet3]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right'
    (cellIff4 d.midMem.C fun β => msSetBd3 (B := InrD dep) β (P.A+P.Δ)).symm)
  simp only [sm6.smIffEval, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ,
    forall_const, sm6.atomE, intEqCell d, cut, scale]
/-- 用交与并展开求值 -/
theorem depE7 (z:ι → ZMod (p^n)) (T:Finset ι) (θ:ℝ) :
    (UFRep.S dep s (.t z T θ)).eval (prodGt2 ζ E σ) =
      d.midMem.M P ⊓ d.midMem.Y (fun β => ((z β.1.1).val:ℤ)) (eval3 (evalEqZero3 dep T)) 0
        ((evalEqZero3 dep T).card*P.A-θ*P.N) ⊔ d.midMem.psIdl P := by
  have weight :
      (fun β:InrD dep => if InrD.submatId β ∈ T then (1:ℝ≥0) else 0) = eval3 (evalEqZero3 dep T) := by
    funext β
    by_cases h:β.1.1 ∈ T <;> simp [eval3, evalEqZero3, InrD.submatId, h]
  have scale:(sgEval dep T*s.A-θ*s.N)*σ = (evalEqZero3 dep T).card*P.A-θ*P.N := by
    rw [depE3, hA, hN]; ring
  simp only [UFRep.S, sm6.eval23, sm6.eval20, sm6.atomE, dep25 d hB hA,
    dep24 d hB hA hN hΔ, mul166 d, UFRep.opTgt, weight, scale]
/-- 用交与并展开求值 -/
theorem valMap (ω:ι → ℝ≥0) (γ:ℝ) :
    (UFRep.S dep s (V := ι → ZMod (p^n)) (.c ω γ)).eval (prodGt2 ζ E σ) =
      d.midMem.M P ⊓ d.midMem.Y 0 0 (fun β => ω β.1.1) (γ*P.N) ⊔ d.midMem.psIdl P := by
  simp only [UFRep.S, sm6.eval23, sm6.eval20, sm6.atomE, dep25 d hB hA,
    dep24 d hB hA hN hΔ, UFRep.evRange, cell3 d, d.midMem.one7, InrD.submatId, hN, mul_assoc]
end Atoms
section Mirror
variable {ι:Type} [Fintype ι] [DecidableEq ι] {p:ℕ} [Fact p.Prime] {dep:ι → ℕ} {n:ℕ}
/-- 由val_intCast推得zModZMOD -/
theorem zModZMOD {m:ℕ} (hm:m ≤ n) (y:ℤ) :
    ((y:ZMod (p^n)).val:ℤ) ≡ y [ZMOD (p:ℤ)^m] := by
  unfold Int.ModEq
  rw [ZMod.val_intCast]
  push_cast
  exact Int.emod_emod_of_dvd y (pow_dvd_pow _ hm)
/-- 核对wittVec2对smDep4的影响 -/
theorem depE15 (hDepPos_3: ∀ l, dep l ≤ n) (y:ι → ℤ) (w:ι → ℝ) (θ:ℝ) :
    PPM.WCP.smDep4 dep (ResGeo.PFC p)
        (PPM.WCP.wittVec2 p (ResGeo.PFC p) y) w θ =
      PPM.WCP.smDep4 dep (ResGeo.PFC p)
        (PPM.WCP.wittVec2 p (ResGeo.PFC p)
          fun l => ((y l:ZMod (p^n)).val:ℤ)) w θ :=
  PPM.WCP.depE11 fun l _ =>
    PPM.WCP.wittVecE5 (zModZMOD (hDepPos_3 l) _).symm
variable (p dep) {V:Type} (N:ℝ)
end Mirror
end AtomsInter
/-- 构造DepNeZeroDep所需见证 -/
theorem depDepE:DepNeZeroDep :=
  ⟨fun d => AtomsInter.dep25 d, fun d => AtomsInter.dep24 d, fun d => AtomsInter.depE7 d,
    fun d => AtomsInter.valMap d, AtomsInter.depE15⟩
end Arithmetic.G
end
end

/- P.M86572 -/
section
noncomputable section
namespace ExpBd.IntegerRed
open APF APF.PPM.WCP MvPolynomial
section FilterH
variable {σ:Type} {p:ℕ} [Fact p.Prime] {dep:σ → ℕ} {K:Type} [CommRing K]
omit [Fact (Nat.Prime p)] in
/-- 推出Q∈smDep p dep K 1 γ' -/
private theorem qMemDep {Q:psIdl K dep} {γ γ':ℝ} (h:Q ∈ smDep p dep K 1 γ) (hγ:γ ≤ γ') :
    Q ∈ smDep p dep K 1 γ' :=
  (depIffSupp (p := p)).2 fun a ha => ((depIffSupp (p := p)).1 h a ha).trans hγ
omit [Fact (Nat.Prime p)] in
/-- 化简证1:psIdl K dep属于smDep -/
private theorem depMem8:(1:psIdl K dep) ∈ smDep p dep K 1 0 := by
  simpa using powDep (p := p) (ω := 1) (γ := 0) (Q := (0:psIdl K dep)) (zero_mem _) 0
omit [Fact (Nat.Prime p)] in
/-- 选取α满足β -/
private theorem depEqPow2 {S T C V:psIdl K dep} (hS:S ∈ smDep p dep K 1 1)
    (hT:T ∈ smDep p dep K 1 1) (hC:C ∈ smDep p dep K 1 1) (hV:V ∈ smDep p dep K 1 1) (a G:ℕ) :
    ∃ α β:psIdl K dep, α ∈ smDep p dep K 1 (2*((a:ℝ)+G)) ∧
      β ∈ smDep p dep K 1 (2*((a:ℝ)+G)) ∧
      (S*T+C*V)^(a+G) = T^a*α+V^G*β := by
  have hST:S*T ∈ smDep p dep K 1 2 := qMemDep (mulDep hS hT) (by norm_num)
  have hCV:C*V ∈ smDep p dep K 1 2 := qMemDep (mulDep hC hV) (by norm_num)
  have hx := Submodule.add_mem _ hST hCV
  induction a generalizing G with
  | zero =>
    exact ⟨_, 0, qMemDep (powDep hx G) (by push_cast; linarith), zero_mem _, by simp⟩
  | succ a iha =>
    induction G with
    | zero =>
      exact ⟨0, _, zero_mem _, qMemDep (powDep hx (a+1)) (by push_cast; linarith),
        by simp⟩
    | succ G hQuot =>
      obtain ⟨α₁, β₁, hα₁, hβ₁, e₁⟩ := iha (G+1)
      obtain ⟨α₂, β₂, hα₂, hOneBd49, e₂⟩ := hQuot
      refine ⟨S*α₁+C*V*α₂, S*T*β₁+C*β₂,
        Submodule.add_mem _ (qMemDep (mulDep hS hα₁) ?_)
          (qMemDep (mulDep hCV hα₂) ?_),
        Submodule.add_mem _ (qMemDep (mulDep hST hβ₁) ?_)
          (qMemDep (mulDep hC hOneBd49) ?_),
        ?_⟩
      iterate 4 (push_cast; linarith)
      rw [show a+(G+1) = a+G+1 by omega] at e₁
      rw [show a+1+G = a+G+1 by omega] at e₂
      rw [show a+1+(G+1) = a+G+1+1 by omega]
      linear_combination (S*T)*e₁+(C*V)*e₂
omit [Fact (Nat.Prime p)] in
/-- 使(1+B)的幂与1+B*γ相等 -/
private theorem smDepEqAdd {B:psIdl K dep} (hB:B ∈ smDep p dep K 1 2) (N:ℕ) :
    ∃ γ:psIdl K dep, γ ∈ smDep p dep K 1 (2*(N:ℝ)) ∧ (1+B)^N = 1+B*γ := by
  have h1B:1+B ∈ smDep p dep K 1 2 :=
    Submodule.add_mem _ (qMemDep depMem8 (by norm_num)) hB
  induction N with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨γ, hγ, e⟩ := ih
    refine ⟨γ+(1+B)^N, Submodule.add_mem _ (qMemDep hγ (by push_cast; linarith))
      (qMemDep (powDep h1B N) (by push_cast; linarith)), ?_⟩
    linear_combination e
omit [Fact (Nat.Prime p)] in
/-- 选取α满足β -/
private theorem smEqPow2 {S T C V:psIdl K dep} (hS:S ∈ smDep p dep K 1 1)
    (hT:T ∈ smDep p dep K 1 1) (hC:C ∈ smDep p dep K 1 1) (hV:V ∈ smDep p dep K 1 1) (a G:ℕ) :
    ∃ α β γ:psIdl K dep, α ∈ smDep p dep K 1 (2*((a:ℝ)+G)) ∧
      β ∈ smDep p dep K 1 (2*((a:ℝ)+G)) ∧ γ ∈ smDep p dep K 1 (2*((a:ℝ)+G)) ∧
      1 = T^a*α+V^G*β+(S*T+C*V-1)*γ := by
  have hB:S*T+C*V-1 ∈ smDep p dep K 1 2 :=
    Submodule.sub_mem _ (Submodule.add_mem _ (qMemDep (mulDep hS hT) (by norm_num))
      (qMemDep (mulDep hC hV) (by norm_num))) (qMemDep depMem8 (by norm_num))
  obtain ⟨α, β, hα, hβ, e₁⟩ := depEqPow2 hS hT hC hV a G
  obtain ⟨γ, hγ, e₂⟩ := smDepEqAdd hB (a+G)
  refine ⟨α, β, -γ, hα, hβ, Submodule.neg_mem _ (qMemDep hγ (by push_cast; linarith)), ?_⟩
  rw [add_sub_cancel] at e₂
  linear_combination e₁-e₂
/-- 按定义，将幂写作grpOver值 -/
private theorem evalEqOver (K:Type) [Field K] [CharP K p] (n:ℕ)
    (P:MvPolynomial σ ℤ) :
    ((aeval (aevalId p (fun _:σ => n) K) P).coeff 0)^p^(n-1) =
      grpOver p (fun _:σ => n) K (map (Int.castRingHom K) P) := by
  have:CharP (psIdl K fun _:σ => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have:ExpChar (psIdl K fun _:σ => n) p := ExpChar.prime Fact.out
  have h:(grpOver p (fun _:σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (psIdl K fun _:σ => n) p (n-1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (aevalId p (fun _:σ => n) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun _ => by simp) fun _ => by
      simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, grpOver]
      rfl
  exact (RingHom.congr_fun h P).symm
/-- 清分母证idlEqP为一 -/
private theorem finsuppEqOne4 {n:ℕ} (hn:0 < n) (v:inrE fun _:σ => n)
    (hvAux:v.1.2 = 0):idlEqP p 1 (Finsupp.single v (p^(n-1))) = 1 := by
  obtain ⟨m, rfl⟩: ∃ m, n = m+1 := ⟨n-1, by omega⟩
  have hp:(p:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero
  simp only [idlEqP, Finsupp.weight_single, Pi.one_apply, one_mul, natBd, hvAux, nsmul_eq_mul]
  push_cast
  field_simp
  ring
omit [Fact p.Prime] in
/-- 化简证明suppEqFinsupp6 -/
private theorem suppEqFinsupp6 [Nontrivial K] {n:ℕ} (v:inrE fun _:σ => n) :
    (X v^p^(n-1):psIdl K fun _:σ => n).support = {Finsupp.single v (p^(n-1))} := by
  classical
  simp [X_pow_eq_monomial, support_monomial]
/-- 改写证幂属于smDep -/
private theorem powDep8 [Nontrivial K] {n:ℕ} (hn:0 < n)
    (v:inrE fun _:σ => n) (hvAux:v.1.2 = 0) :
    (X v^p^(n-1):psIdl K fun _:σ => n) ∈ smDep p (fun _:σ => n) K 1 1 :=
  (depIffSupp (p := p)).2 fun b hb => by
    rw [suppEqFinsupp6, Finset.mem_singleton] at hb
    rw [hb, finsuppEqOne4 hn v hvAux]
end FilterH
variable {ι κ φ:Type} {n s k:ℕ}
/-- 将幂写作grpOver值 -/
theorem sf98 (_hn:0 < n) (τ:ι → ℝ) (ρ:κ → MvPolynomial ι ℤ)
    (u:ℕ → φ → MvPolynomial ι ℤ) (p:ℕ) [Fact p.Prime] (i:ExpCarrier4 κ φ s) :
    ((sf35 (s := s) p n k τ ρ u i).coeff 0)^p^(n-1) =
      grpOver p _ (ResGeo.PFC p) (MvPolynomial.map (Int.castRingHom _)
        (mvP147 n k τ ρ u i)) :=
  evalEqOver _ n _
/-- 展开证幂属于Arithmetic.sm15 -/
theorem sf85 (hn:0 < n) (hk:1 ≤ k) (τ:ι → ℝ)
    (ρ:κ → MvPolynomial ι ℤ) (u:ℕ → φ → MvPolynomial ι ℤ) (p:ℕ) [Fact p.Prime]
    (i:ExpCarrier4 κ φ s) :
    ((sf35 (s := s) p n k τ ρ u i).coeff 0)^p^(n-1) ∈
      Arithmetic.sm15 p (ResGeo.PFC p) n (explBds17 k) (sf35 (s := s) p n k τ ρ u) :=
          by
  let v:inrE fun _:ExpCarrier4 κ φ s => n := ⟨(i, 0), hn⟩
  have hdegAux := finsuppEqOne4 (p := p) hn v rfl
  have hsupp := suppEqFinsupp6 (p := p) (K := ResGeo.PFC p) v
  have hk':(1:ℝ) ≤ explBds17 k := by
    unfold explBds17
    exact_mod_cast Nat.mul_pos (by norm_num) (pow_pos hk 8)
  refine Submodule.mem_map.2 ⟨X v^p^(n-1), Submodule.mem_inf.2 ⟨(depIffSupp3 (p := p)).2 ?_,
    (depIffSupp (p := p)).2 ?_⟩, ?_⟩
  · simp [hsupp, hdegAux]
  · simpa [hsupp, hdegAux] using hk'
  · simp only [AlgHom.toLinearMap_apply, map_pow, depEqCoeff]
    rfl
/-- 选取α满足β -/
theorem smDepEqPow (hn:0 < n) (τ:ι → ℝ) (ρ:κ → MvPolynomial ι ℤ)
    (u:ℕ → φ → MvPolynomial ι ℤ) (p:ℕ) [Fact p.Prime] (j:Fin s) (f:φ) (a G:ℕ) :
    ∃ α β γ:psIdl (ResGeo.PFC p) (fun _:ExpCarrier3 ι φ s => n),
      α ∈ smDep p _ _ 1 (2*(a+G)) ∧ β ∈ smDep p _ _ 1 (2*(a+G)) ∧
      γ ∈ smDep p _ _ 1 (2*(a+G)) ∧
      1 = inlInr70 p _ n hn^a*α+grpOver p _ _ (X (arFm6 j f 0))^G*β +
        ((sf35 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0)^p^(n-1)
          * γ := by
  have:CharP (psIdl (ResGeo.PFC p) fun _:ExpCarrier3 ι φ s => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ (ResGeo.PFC p)) p
  have:ExpChar (psIdl (ResGeo.PFC p) fun _:ExpCarrier3 ι φ s => n) p := ExpChar.prime Fact.out
  have hc: ∀ l, (aevalId p (fun _:ExpCarrier3 ι φ s => n) (ResGeo.PFC p) l).coeff 0 =
      X (σ := inrE fun _:ExpCarrier3 ι φ s => n) ⟨(l, 0), hn⟩ := fun _ => by
    simp [aevalId, hn]
  let x:ExpCarrier3 ι φ s → psIdl (ResGeo.PFC p) fun _:ExpCarrier3 ι φ s => n :=
    fun l => (aevalId p _ (ResGeo.PFC p) l).coeff 0^p^(n-1)
  have hx: ∀ l, x l ∈ smDep p (fun _:ExpCarrier3 ι φ s => n) (ResGeo.PFC p) 1 1 := fun l => by
    simp only [x, hc]
    exact powDep8 hn _ rfl
  have hB:((sf35 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0)^p^(n-1) =
      x (arFm6 j f 2)*x inrInl7+x (arFm6 j f 3)*x (arFm6 j f 0)-1 := by
    change (WittVector.constantCoeff (aeval (aevalId p _ (ResGeo.PFC p))
      (X (arFm6 j f 2)*X inrInl7+X (arFm6 j f 3)*X (arFm6 j f 0)-1 :
        MvPolynomial (ExpCarrier3 ι φ s) ℤ)))^p^(n-1) = _
    simp only [map_sub, map_add, map_mul, map_one, aeval_X, sub_pow_char_pow, add_pow_char_pow,
      mul_pow, one_pow]
    rfl
  have hT:inlInr70 p _ n hn = x inrInl7 := by
    rw [show x inrInl7 = _ from congrArg (· ^ p^(n-1)) (hc inrInl7)]
    rfl
  have hV:grpOver p _ (ResGeo.PFC p) (X (arFm6 j f 0)) = x (arFm6 j f 0) := by
    simp only [grpOver, aeval_X, x]
  rw [hV, hB, hT]
  exact smEqPow2 (hx _) (hx _) (hx _) (hx _) a G
end ExpBd.IntegerRed
end
end

/- P.M35661 -/
section
open scoped BigOperators Pointwise
noncomputable section
namespace ExpBd.IntegerRed
open APF APF.PPM.WCP MvPolynomial
variable {ι κ φ:Type} {s:ℕ} {p:ℕ} [Fact p.Prime]
section WittVector
variable {S:Type} [CommRing S] {Φ:WVD.MulSubgroups S} {m:ℕ}
/-- 对c归纳验证WVD.AnalyticAtH -/
private theorem wittVec34 (c:ℤ):WVD.AnalyticAtH Φ 0 m (c:WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using WVD.AnalyticAtH.aevalIff
  | succ i ih => simpa using ih.add WVD.AnalyticAtH.ackMem
  | pred i ih => simpa [sub_eq_add_neg] using ih.add WVD.AnalyticAtH.ackMem.exAlgClos
/-- 求和保持WVD.AnalyticAtH -/
private theorem finsuppGtPow {σ:Type} (t:Finset σ) (f:σ → WittVector p S) (e:σ → ℕ)
    (γ:σ → ℤ) (h: ∀ v ∈ t, WVD.AnalyticAtH Φ (γ v) m (f v)) :
    WVD.AnalyticAtH Φ (∑ v ∈ t, (e v:ℤ)*γ v) m (∏ v ∈ t, f v^e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using WVD.AnalyticAtH.ackMem
  | insert v t hvAux ih =>
    rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
end WittVector
section AbsMat7
variable (p) (K:Type) [CommRing K] (n k:ℕ) (τ:ι → ℝ)
/-- 用条件集定义prodInrInl -/
private def prodInrInl (N:ℤ):Set (ProjH (fun _:ExpCarrier3 ι φ s => n)) :=
  {a | (prodA p n k τ a:ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = inrInl7 ∧ 0 < v.1.2}
/-- 用积定义restrictSg2 -/
private def restrictSg2:WVD.MulSubgroups (psIdl K (fun _:ExpCarrier3 ι φ s => n)) where
  F N := (restrictSupport K (prodInrInl (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    have h:(1:psIdl K (fun _:ExpCarrier3 ι φ s => n)) ∈ restrictSupport K 0 := by
      rw [restrictSupport_zero]
      exact Submodule.one_le.1 le_rfl
    refine restrictSupport_mono (R := K) ?_ h
    rintro _ rfl
    simp [prodInrInl, prodA]
  mul {x y f g} hf hg := by
    have hfg:f*g ∈ restrictSupport K (prodInrInl (ι := ι) (φ := φ) (s := s) p n k τ x +
        prodInrInl p n k τ y) := by
      rw [restrictSupport_add]
      exact Submodule.mul_mem_mul hf hg
    refine restrictSupport_mono (R := K) ?_ hfg
    rintro _ ⟨a, ⟨ha₁, ha₂⟩, b, ⟨hb₁, hb₂⟩, rfl⟩
    refine ⟨by simpa [prodA] using add_le_add ha₁ hb₁, fun v hvAux => ?_⟩
    by_cases h:a v = 0
    · exact hb₂ v (by simpa [h] using hvAux)
    · exact ha₂ v h
variable {p K n k τ}
omit [Fact p.Prime] in
/-- 用量化式刻画F -/
private theorem suppIff9 {N:ℤ} {F:psIdl K (fun _:ExpCarrier3 ι φ s => n)} :
    F ∈ (restrictSg2 p K n k τ).F N ↔
      ∀ a ∈ F.support, a ∈ prodInrInl (ι := ι) (φ := φ) (s := s) p n k τ N :=
  (mem_restrictSupport_iff _).trans ⟨fun h _ ha => h ha, fun h a ha => h a ha⟩
omit [Fact p.Prime] in
/-- 改写证F单调 -/
private theorem monotone85 :
    Monotone (restrictSg2 (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy F hF
  rw [suppIff9] at hF ⊢
  exact fun a ha => ⟨(hF a ha).1.trans hxy, (hF a ha).2⟩
omit [Fact p.Prime] in
/-- 用zero_mem推出WVD.AnalyticAtH -/
private theorem wittMk (m:ℕ) :
    WVD.AnalyticAtH (restrictSg2 (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m (wittVec53 p K n) := by
  classical
  intro j _
  rw [wittVec53, WittVector.coeff_mk]
  split_ifs with h
  · rw [suppIff9]
    intro a ha
    obtain rfl:a =
        Finsupp.single (⟨(inrInl7, j), h.2⟩:inrE (fun _:ExpCarrier3 ι φ s => n)) 1 :=
      Finset.mem_singleton.1 (support_monomial_subset ha)
    refine ⟨?_, fun v hvAux => ?_⟩
    · change (prodA p n k τ (Finsupp.single _ 1):ℤ) ≤ 1*(p:ℤ)^j
      rw [prodA]
      erw [Finsupp.weight_single]
      simp [inlInr45, inrInl7]
    obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.1 hvAux
    exact ⟨rfl, h.1⟩
  · exact zero_mem _
/-- 由单调性证系数属于交 -/
theorem coeffSupp (K:Type) [Field K] (n k:ℕ)
    (τ:ι → ℝ) (m:ℕ) {j:ℕ} (_hj:j < n) :
    (wittVec48 (ι := ι) (φ := φ) (s := s) p K n m).coeff j ∈
      addMvP2 p K n k τ ((n-1)*p^j) ⊓
        restrictSupport K {a:ProjH (fun _:ExpCarrier3 ι φ s => n) |
          ∀ v, a v ≠ 0 → v.1.1 = inrInl7 ∧ 0 < v.1.2} := by
  have hb:WVD.AnalyticAtH (restrictSg2 (ι := ι) (φ := φ) (s := s) p K n k τ) ((n-1:ℕ):ℤ) j
      (wittVec48 p K n m) := by
    refine WVD.AnalyticAtH.mprA fun i hi => ?_
    have hi':(i:ℤ) ≤ ((n-1:ℕ):ℤ) := by
      have := Finset.mem_range.1 hi
      omega
    exact ((wittVec34 _).mul (((wittMk j).pow i).mono monotone85
      (by simpa using hi'))).ofeqA (zero_add _)
  have h := suppIff9.1 (hb j le_rfl)
  refine Submodule.mem_inf.2 ⟨(mem_restrictSupport_iff _).2 fun a ha => ?_,
    (mem_restrictSupport_iff _).2 fun a ha => (h a ha).2⟩
  exact_mod_cast (h a ha).1
end AbsMat7
section Relation
variable (p) (K:Type) [Field K] (n k:ℕ) (τ:ι → ℝ)
/-- 用积定义inlInr46 -/
private def inlInr46 (v:inrE (fun _:ExpCarrier3 ι φ s => n)):ℤ :=
  (inlInr45 n k τ v.1.1*p^v.1.2:ℕ)
/-- 由x和one构造wtInlInr -/
private def wtInlInr:WVD.MulSubgroups (psIdl K (fun _:ExpCarrier3 ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K
    (inlInr46 (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := isWeightedHomogeneous_one _ _
  mul ha hb := IsWeightedHomogeneous.mul ha hb
variable {p K n k τ}
omit [Fact p.Prime] in
/-- 转换数域得F∈sm237 p K n k τ N -/
private theorem fMem45 {F:psIdl K (fun _:ExpCarrier3 ι φ s => n)}
    {N:ℕ} (h:F ∈ (wtInlInr p K n k τ).F N):F ∈ sm237 p K n k τ N :=
  (mem_restrictSupport_iff _).2 fun a ha => by
    have h' := h (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Finsupp.sum, inlInr46, nsmul_eq_mul] at h'
    change Finsupp.weight _ a = N
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    exact_mod_cast h'
omit [Fact p.Prime] in
/-- 用zero_mem推出WVD.AnalyticAtH -/
private theorem univGt (l:ExpCarrier3 ι φ s) (m:ℕ) :
    WVD.AnalyticAtH (wtInlInr p K n k τ) (inlInr45 n k τ l) m
      (aevalId p (fun _:ExpCarrier3 ι φ s => n) K l) := by
  intro j _
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs with h
  · change IsWeightedHomogeneous (inlInr46 p n k τ) _ _
    convert isWeightedHomogeneous_X K (inlInr46 p n k τ)
      (⟨(l, j), h⟩:inrE (fun _:ExpCarrier3 ι φ s => n)) using 1
    simp [inlInr46]
  · exact zero_mem _
end Relation
/-- 整数运算证系数属于sm237 -/
theorem inlCoeff3 (n k:ℕ)
    (τ:ι → ℝ) (ρ:κ → MvPolynomial ι ℤ) (u:ℕ → φ → MvPolynomial ι ℤ) (i:κ) {j:ℕ}
    (_hj:j < n) :
    (sf35 (s := s) p n k τ ρ u (Sum.inl i)).coeff j ∈
      sm237 p (ResGeo.PFC p) n k τ (suppSup4 (explBds20 n k τ) (ρ i)*p^j) := by
  classical
  refine fMem45 ?_
  have key:WVD.AnalyticAtH (wtInlInr p (ResGeo.PFC p) n k τ)
      (suppSup4 (explBds20 n k τ) (ρ i):ℤ) j
      (sf35 (s := s) p n k τ ρ u (Sum.inl i)) := by
    simp only [sf35, mvP147, eval19, map_sum]
    refine WVD.AnalyticAtH.mprA fun a ha => ?_
    have hwt:Finsupp.weight (explBds20 n k τ) a ≤ suppSup4 (explBds20 n k τ) (ρ i) :=
      Finset.le_sup (f := fun a => Finsupp.weight (explBds20 n k τ) a) ha
    rw [aeval_monomial, eq_intCast, Finsupp.prod]
    refine ((wittVec34 _).mul (finsuppGtPow _ _ _ (fun v => (inlInr45 n k τ v:ℤ))
      fun v _ => univGt v j)).ofeqA ?_
    have hw:Finsupp.weight (inlInr45 (φ := φ) (s := s) n k τ)
        (Finsupp.mapDomain Sum.inl a+Finsupp.single inrInl7
          (suppSup4 (explBds20 n k τ) (ρ i)-Finsupp.weight (explBds20 n k τ) a)) =
        suppSup4 (explBds20 n k τ) (ρ i) := by
      rw [map_add, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]),
        Finsupp.weight_single]
      change Finsupp.weight (explBds20 n k τ) a+(_-_) • 1 = _
      rw [smul_eq_mul, mul_one]
      omega
    have hsum (S:ExpCarrier3 ι φ s →₀ ℕ) :
        ∑ v ∈ S.support, (S v:ℤ)*(inlInr45 n k τ v:ℤ) =
          (Finsupp.weight (inlInr45 n k τ) S:ℤ) := by
      rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [smul_eq_mul, Nat.cast_mul]
    rw [zero_add, hsum, hw]
  simpa using key j le_rfl
end ExpBd.IntegerRed
end
end

/- P.M35618 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.IntegerRed
open APF APF.PPM.WCP MvPolynomial
variable {ι κ φ:Type} [Fintype φ] {n s k:ℕ}
/-- 用(n+1)*k^4控制上取整 -/
private theorem mulLePow132 {x:ℝ} (hx:x ≤ (k:ℝ)^2/4) :
    ⌈(explBds26 n k:ℝ)*x⌉₊ ≤ (n+1)*k^4 := by
  refine Nat.ceil_le.2 ?_
  calc (explBds26 n k:ℝ)*x ≤ 4*((n:ℝ)+1)*k^2*((k:ℝ)^2/4) := by
        unfold explBds26; push_cast; gcongr
    _ = ((n+1)*k^4:ℕ) := by push_cast; ring
/-- 由单调性合并和与积的条件 -/
private theorem powBd995 (hk:1 ≤ k) (hnk:n ≤ k) {γ:ℕ → ℝ} {i:ℕ} (hValueNonneg_24:0 ≤ γ i)
    (hγ:γ i ≤ (k:ℝ)^2/4) :
    (explBds61 n k γ i:ℝ) ≤ explBds26 n k*γ i+(n+1)*k ∧
      explBds61 n k γ i ≤ 3*k^5 := by
  have hc := mulLePow132 (n := n) hγ
  have hk':(1:ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · unfold explBds61
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity:0 ≤ (explBds26 n k:ℝ)*γ i)]
  · have h1:(n+1)*k^4 ≤ 2*k^5 := by
      calc (n+1)*k^4 ≤ 2*k*k^4 := by gcongr; omega
        _ = 2*k^5 := by ring
    have h2:n*k ≤ k^5 := by
      calc n*k ≤ k^2 := by rw [sq]; gcongr
        _ ≤ k^5 := Nat.pow_le_pow_right hk (by norm_num)
    unfold explBds61
    omega
/-- 由sum_le_sum推得powBd880 -/
theorem powBd880 (hφ:Fintype.card φ ≤ k) (hn:0 < n) (hnk:n ≤ k) {AevalIdentitySubmoduleSystem:ℕ} {J:ℝ}
    {z:ι → ℤ} {ρ:κ → MvPolynomial ι ℤ}
    {u:ℕ → φ → MvPolynomial ι ℤ} {g:ℕ → φ → ℕ} {τ:ι → ℝ} {γ:ℕ → ℝ}
    (hJA:0 < J) (hC:Arithmetic.ConstTuple.EvalPairwise s k AevalIdentitySubmoduleSystem J z ρ u g τ γ) :
    (∀ l, 0 ≤ τ l ∧ (explBds20 n k τ l:ℝ) ≤ explBds26 n k*τ l+1 ∧
      explBds20 n k τ l ≤ (n+1)*k^2) ∧
    (∀ i < s, 0 ≤ γ i ∧ γ i ≤ (k:ℝ)^2/4 ∧ (explBds26 n k:ℝ)*γ i+n
      * k ≤ explBds61 n k γ i ∧
      n*k+explBds61 n k γ i ≤ expBd44 n k ∧
      expBd47 n k*explBds61 n k γ i ≤ explBds37 k γ i) ∧
    4*expBd44 n k+2*k ≤ explBds17 k := by
  have hk:1 ≤ k := hn.trans_le hnk
  have hk':(1:ℝ) ≤ k := by exact_mod_cast hk
  have hr:(explBds26 n k:ℝ) = 4*((n:ℝ)+1)*k^2 := by
    unfold explBds26; push_cast; ring
  have hE:expBd44 n k = 12*((n+1)*k^5) := by unfold expBd44 explBds26; ring
  have hMulEqMulLeMul:k ≤ k^5 := by simpa using Nat.pow_le_pow_right hk (by norm_num:1 ≤ 5)
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨hzlAux, hτ⟩ := hC.1 l
    have hlpAux:0 ≤ Arithmetic.intHt (z l) := Real.log_nonneg (le_max_left _ _)
    have inl57:0 ≤ τ l := by nlinarith
    refine ⟨inl57, (Nat.ceil_lt_add_one (by positivity)).le, Nat.ceil_le.2 ?_⟩
    calc (explBds26 n k:ℝ)*τ l ≤ 4*((n:ℝ)+1)*k^2*(1/4) := by
          rw [hr]; gcongr
      _ = ((n+1)*k^2:ℕ) := by push_cast; ring
  · obtain ⟨hf, -, hValueNonneg_24, hγ⟩ := hC.2.2 i hi
    have hsum: ∑ f, (g i f:ℝ)*(Arithmetic.intHt (eval z (u i f))/J) ≤ ∑ _f:φ, (k:ℝ)*(1/4) :=
        by
      refine Finset.sum_le_sum fun f _ => ?_
      obtain ⟨-, hg, -, hl⟩ := hf f
      have hlpAux:0 ≤ Arithmetic.intHt (eval z (u i f)) := Real.log_nonneg (le_max_left _ _)
      refine mul_le_mul (by exact_mod_cast hg) ?_ (by positivity) (by positivity)
      rw [div_le_iff₀ hJA]
      linarith
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hKBd4:γ i ≤ (k:ℝ)^2/4 := by
      have := mul_le_mul_of_nonneg_right (show (Fintype.card φ:ℝ) ≤ k by exact_mod_cast hφ)
        (by positivity:(0:ℝ) ≤ k*(1/4))
      have:0 ≤ 1/(k:ℝ) := by positivity
      nlinarith
    obtain ⟨hD1, hD2Aux⟩ := powBd995 hk hnk hValueNonneg_24 hKBd4
    refine ⟨hValueNonneg_24, hKBd4, ?_, ?_, ?_⟩
    · unfold explBds61
      push_cast
      linarith [Nat.le_ceil ((explBds26 n k:ℝ)*γ i)]
    · have hc := mulLePow132 (n := n) hKBd4
      have h4:k^4 ≤ k^5 := Nat.pow_le_pow_right hk (by norm_num)
      have h1:(n+1)*k^4 ≤ (n+1)*k^5 := by gcongr
      have h2:n*k ≤ (n+1)*k^5 := by gcongr; omega
      rw [hE]
      unfold explBds61
      omega
    · have frameA9:(explBds61 n k γ i:ℝ) ≤ 3*(k:ℝ)^5 := by exact_mod_cast hD2Aux
      have hA:1/(explBds26 n k:ℝ)*explBds61 n k γ i ≤ γ         i+1/(4*k) := by
        rw [one_div_mul_eq_div, div_le_iff₀ (by rw [hr]; positivity)]
        calc (explBds61 n k γ i:ℝ) ≤ explBds26 n k*γ i+(n         + 1)*k := hD1
          _ = (γ i+1/(4*k))*explBds26 n k := by rw [hr]; field_simp
      have hB:explBds49 k*explBds61 n k γ i ≤ 1/(4*k) :=        by
        calc explBds49 k*explBds61 n k γ i ≤ 1/(40*(k:ℝ)        ^ 6)*(3*k^5) := by
              unfold explBds49; gcongr
          _ = 3/40*(1/k) := by field_simp
          _ ≤ 1/(4*k) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
      unfold expBd47 explBds37
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by unfold expBd33; positivity),
        (add_mul)]
      have:1/(2*(k:ℝ)) = 1/(4*k)+1/(4*k) := by ring
      linarith
  · rw [hE]
    unfold explBds17
    have h1:(n+1)*k^5 ≤ 2*k^6 := by
      calc (n+1)*k^5 ≤ 2*k*k^5 := by gcongr; omega
        _ = 2*k^6 := by ring
    have h2:k^6 ≤ k^8 := Nat.pow_le_pow_right hk (by norm_num)
    have h3:k ≤ k^8 := by simpa using Nat.pow_le_pow_right hk (by norm_num:1 ≤ 8)
    omega
end ExpBd.IntegerRed
end
end

/- P.M65297 -/
section
noncomputable section
namespace ExpBd.IntegerRed
open APF MvPolynomial
variable {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k:ℕ}
/-- 线性组合得Real.log x≤2*√x -/
private lemma logLeMul32 {x:ℝ} (hx:0 ≤ x):Real.log x ≤ 2 * √x := by
  have h := Real.log_le_self (Real.sqrt_nonneg x)
  rw [Real.log_sqrt hx] at h
  linarith
/-- 用expBd33 k控制0:ℝ -/
private lemma unfoldLt5 (hk:1 ≤ k):(0:ℝ) < expBd33 k := by
  unfold expBd33; exact_mod_cast (show 0 < 4*k by omega)
/-- 用explBds26 n k控制0:ℝ -/
private lemma unfoldPosLt (hk:1 ≤ k):(0:ℝ) < explBds26 n k := by
  unfold explBds26; exact_mod_cast Nat.mul_pos (by positivity) (pow_pos (by omega) 2)
/-- 由log_mul推得logPos40 -/
private lemma logPos40 {Q' q:ℕ} {J:ℝ} (hk:1 ≤ k)
    (hJA:(((10^4*k^8*(Q'+1))^2:ℕ):ℝ) ≤ J) (hq:1 < q)
    (real60:(q:ℝ) ≤ 2*(expBd33 k*J)^10) :
    0 < Real.log q ∧ Real.log q ≤ explBds49 k*J ∧ Q'*Real.log q ≤ J ∧
      (Q':ℝ)*k^2 ≤ J ∧ 0 < J := by
  set m:ℝ := 10^4*(k:ℝ)^8*(Q'+1) with hm
  have hJ':m^2 ≤ J := by push_cast at hJA; linarith
  have hk1Aux:(1:ℝ) ≤ k := by exact_mod_cast hk
  have hKBd2:(1:ℝ) ≤ (k:ℝ)^8 := one_le_pow₀ hk1Aux
  have hPowEqPowLePowRight_85:(k:ℝ)^6 ≤ (k:ℝ)^8 := pow_le_pow_right₀ hk1Aux (by norm_num)
  have hPowEqPowLePowRight_88:(k:ℝ)^2 ≤ (k:ℝ)^8 := pow_le_pow_right₀ hk1Aux (by norm_num)
  have hAevalGtElim:(0:ℝ) ≤ Q' := Nat.cast_nonneg _
  have hMLeMid:10^4*((Q':ℝ)+1) ≤ m := by nlinarith
  have hmkAux:(Q':ℝ)*k^2 ≤ m := by nlinarith [mul_le_mul_of_nonneg_left hPowEqPowLePowRight_88 hAevalGtElim]
  have hm1:1 ≤ m := by nlinarith
  have hJLeIsRing:m ≤ J := by nlinarith
  have hS:m ≤ √J := Real.le_sqrt_of_sq_le hJ'
  have ext4: √J * √J = J := Real.mul_self_sqrt (by linarith)
  have hscAux:(expBd33 k:ℝ) = 4*k := by unfold expBd33; push_cast; ring
  have hPolyGtMap:0 < (expBd33 k:ℝ)*J := mul_pos (unfoldLt5 hk) (by linarith)
  have hW:(expBd33 k:ℝ)*J ≤ J*J := by
    rw [hscAux]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have hq0Aux:(0:ℝ) < q := by positivity
  have hL:0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have h1:Real.log q ≤ Real.log 2+10*(2*Real.log J) := by
    calc Real.log q ≤ Real.log (2*((expBd33 k:ℝ)*J)^10) := Real.log_le_log hq0Aux real60
      _ = Real.log 2+10*Real.log ((expBd33 k:ℝ)*J) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ hPolyGtMap.ne'), Real.log_pow]; push_cast; ring
      _ ≤ Real.log 2+10*Real.log (J*J) := by gcongr
      _ = Real.log 2+10*(2*Real.log J) := by
        rw [Real.log_mul (by linarith) (by linarith)]; ring
  have h2 := logLeMul32 (x := J) (by linarith)
  have h3:Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
  have h5:Real.log q ≤ 41 * √J := by nlinarith [Real.sqrt_nonneg J]
  have h6Aux:m*Real.log q ≤ 41*J := by
    calc m*Real.log q ≤ √J*(41 * √J) := mul_le_mul hS h5 hL.le (by linarith)
      _ = 41*J := by linear_combination 41*ext4
  refine ⟨hL, ?_, ?_, by linarith, by linarith⟩
  · have h7:1640*(k:ℝ)^6*Real.log q ≤ m*Real.log q :=
      mul_le_mul_of_nonneg_right (by nlinarith) hL.le
    rw [explBds49, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right (show 41*(Q':ℝ) ≤ m by linarith) hL.le]
/-- 清分母证J对和的封闭性 -/
private lemma logBd702 {q:ℕ} {J:ℝ} (hL:0 < Real.log q) (hJA:0 ≤ J)
    (hr:(0:ℝ) < explBds26 n k) :
    J/explBds26 n k ≤ log61 n k q J*Real.log q ∧
      (log61 n k q J:ℝ)*Real.log q ≤ J/explBds26 n k+Real.log q := by
  have h0:0 ≤ J/((explBds26 n k:ℝ)*Real.log q) := by positivity
  have he:J/((explBds26 n k:ℝ)*Real.log q)*Real.log q = J/explBds26 n k := by
    field_simp
  unfold log61
  constructor
  · rw [← he]; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hL.le
  · calc _ ≤ (J/((explBds26 n k:ℝ)*Real.log q)+1)*Real.log q :=
          mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one h0).le hL.le
      _ = J/explBds26 n k+Real.log q := by rw [add_mul, he, one_mul]
/-- 用指数控制绝对值 -/
private lemma expBd31 (x:ℤ): |(x:ℝ)| ≤ Real.exp (Arithmetic.intHt x) := by
  rw [Arithmetic.intHt, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  exact le_max_right _ _
/-- 推出Arithmetic.intHt U=Real.log U -/
private lemma arEqLog3 {U:ℤ} (h:0 < U):Arithmetic.intHt U = Real.log U := by
  have h1:(1:ℝ) ≤ U := by exact_mod_cast h
  rw [Arithmetic.intHt, abs_of_pos (by linarith), max_eq_right h1]
/-- 用intHt控制(i:ℝ)*Real.log q -/
private lemma logBd306 {q i:ℕ} (hq:0 < q) {U:ℤ} (h:(q:ℤ)^i ≤ U) :
    (i:ℝ)*Real.log q ≤ Arithmetic.intHt U := by
  rw [Arithmetic.intHt, ← Real.log_pow]
  exact Real.log_le_log (by positivity)
    (le_max_of_le_right ((show ((q:ℝ)^i) ≤ U by exact_mod_cast h).trans (le_abs_self _)))
/-- 用i*Real.log q控制Arithmetic.intHt -/
private lemma arLeLog4 {q i:ℕ} (hq:0 < q) {y:ℤ} (h: |y| ≤ (q:ℤ)^i) :
    Arithmetic.intHt y ≤ i*Real.log q := by
  rw [Arithmetic.intHt, ← Real.log_pow]
  exact Real.log_le_log (one_pos.trans_le (le_max_left _ _))
    (max_le (one_le_pow₀ (by exact_mod_cast hq)) (by exact_mod_cast h))
/-- 改写证整数运算证U的上下界 -/
private lemma logBd293 {q:ℕ} (hq:1 < q) {U:ℤ} (hU:0 < U) :
    (q:ℤ)^Nat.log q U.toNat ≤ U ∧ U < (q:ℤ)^(Nat.log q U.toNat+1) := by
  have h3:((U.toNat:ℕ):ℤ) = U := Int.toNat_of_nonneg hU.le
  have h1 := (Nat.cast_le (α := ℤ)).2 (Nat.pow_log_le_self q (show U.toNat ≠ 0 by omega))
  have h2 := (Nat.cast_lt (α := ℤ)).2 (Nat.lt_pow_succ_log_self hq U.toNat)
  rw [Nat.cast_pow, h3] at h1 h2
  exact ⟨h1, h2⟩
/-- 用幂控制基数 -/
private lemma suppLeCard2 (U:MvPolynomial ι ℤ) {k:ℕ}
    (h:U.totalDegree ≤ k):U.support.card ≤ (k+1)^Fintype.card ι := by
  classical
  have key: ∀ a ∈ U.support, ∀ i, a i ≤ k := fun a ha i =>
    (Finsupp.le_degree i a).trans ((MvPolynomial.le_totalDegree ha).trans h)
  have h1:U.support.card ≤ (Finset.univ:Finset (ι → Fin (k+1))).card := by
    refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) k, by omega⟩)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    intro a ha b hb hab
    ext i
    have h2 := congrArg Fin.val (congrFun hab i)
    have := key a ha i
    have := key b hb i
    simp only at h2
    omega
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using h1
omit [Fintype ι] in
/-- 逐项时用指数控制绝对值 -/
private lemma mvPLePow (U:MvPolynomial ι ℤ) (z:ι → ℤ) (w:ι → ℕ) {B:ℝ} (hB:1 ≤ B)
    (hz: ∀ l, |(z l:ℝ)| ≤ B^w l) {AevalIdentitySubmoduleSystem:ℕ} {J:ℝ} (hQc:0 < AevalIdentitySubmoduleSystem)
    (hc: ∀ a, (AevalIdentitySubmoduleSystem:ℝ)*Arithmetic.intHt (U.coeff a) ≤ J) :
    |((eval z U:ℤ):ℝ)| ≤ U.support.card*(Real.exp (J/AevalIdentitySubmoduleSystem)*B^suppSup4 w U) := by
  rw [MvPolynomial.eval_eq]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ ?_).trans (nsmul_eq_mul _ _).le)
  intro d hd
  rw [abs_mul, Finset.abs_prod]
  have hcd:Arithmetic.intHt (U.coeff d) ≤ J/AevalIdentitySubmoduleSystem := by
    rw [le_div_iff₀ (by exact_mod_cast hQc)]; linarith [hc d]
  refine mul_le_mul ((expBd31 _).trans (Real.exp_le_exp.2 hcd)) ?_
    (Finset.prod_nonneg fun i _ => abs_nonneg _) (Real.exp_pos _).le
  calc ∏ i ∈ d.support, |(z i:ℝ)^d i| ≤ ∏ i ∈ d.support, (B^w i)^d i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          (fun i _ => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _)
    _ = B^Finsupp.weight w d := by
        rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, smul_eq_mul, mul_comm]
    _ ≤ B^suppSup4 w U := pow_le_pow_right₀ hB (Finset.le_sup (f := Finsupp.weight w) hd)
/-- 用积控制Arithmetic.intHt -/
private lemma arLeLog8 {q:ℕ} {J:ℝ} (hL:0 < Real.log q) (hJA:0 ≤ J)
    (hr:(0:ℝ) < explBds26 n k) {x:ℤ} {t:ℝ} (h:Arithmetic.intHt x ≤ t*J) :
    Arithmetic.intHt x ≤ ((log61 n k q J * ⌈(explBds26 n k:ℝ)*t⌉₊ : ℕ):ℝ)*Real.log q := by
  have h2 := (logBd702 (n := n) (k := k) (q := q) hL hJA hr).1
  calc Arithmetic.intHt x ≤ t*J := h
    _ = ((explBds26 n k:ℝ)*t)*(J/explBds26 n k) := by field_simp
    _ ≤ (⌈(explBds26 n k:ℝ)*t⌉₊ : ℝ)*(log61 n k q J*Real.log q) := by
        gcongr
        · exact Nat.le_ceil _
    _ = _ := by push_cast; ring
/-- 清分母证x对积的封闭性 -/
private lemma mul1399 (hk:1 ≤ k) (x J:ℝ) :
    x/expBd33 k*(expBd33 k*J) = x*J ∧
      1/(4*(expBd33 k:ℝ))*(expBd33 k*J) = J/4 := by
  have := unfoldLt5 hk
  constructor <;> field_simp
/-- 整数运算得J≤expBd33 k*J -/
private lemma jLeMul2 (hk:1 ≤ k) {J:ℝ} (hJA:0 ≤ J):J ≤ expBd33 k*J :=
  le_mul_of_one_le_left hJA (by unfold expBd33; exact_mod_cast (show 1 ≤ 4*k by omega))
/-- 用expBd33 k*J控制积 -/
private lemma mulBd406 {Q':ℕ} (hk:1 ≤ k) {J a b:ℝ} (hJA:0 ≤ J)
    (h:a ≤ b):(Q':ℝ)*(a-b) ≤ expBd33 k*J :=
  (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans
    (hJA.trans (jLeMul2 hk hJA))
/-- 用(b:ℝ)*T*W控制积 -/
private lemma mulBd184 {a b:ℕ} {L T W:ℝ} (h:(a:ℝ)*L ≤ T*W) :
    ((a*b:ℕ):ℝ)*L ≤ (b:ℝ)*T*W := by
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b:(0:ℝ) ≤ b)
  push_cast
  linarith
/-- 用积控制对数 -/
private lemma logLeMul25 {q:ℕ} {J:ℝ} (hk:1 ≤ k) (hL:0 < Real.log q)
    (hJA:0 ≤ J) (hr:(0:ℝ) < explBds26 n k) (hη:Real.log q ≤ explBds49 k*J) :
    (log61 n k q J:ℝ)*Real.log q ≤ expBd47 n k*(expBd33 k*J) := by
  have h := (logBd702 (n := n) (k := k) (q := q) hL hJA hr).2
  rw [expBd47, (mul1399 hk _ _).1]
  linarith [show (1/(explBds26 n k:ℝ)+explBds49 k)*J =
    J/explBds26 n k+explBds49 k*J by ring]
/-- 由abs_of_pos推得logLeAr3 -/
private lemma logLeAr3 {Q' q:ℕ} {J:ℝ} (hk:1 ≤ k) (hq:1 < q) {U:ℤ}
    (hU:0 < U) (hLe_75:Arithmetic.intHt U ≤ J/4) (hLogLeJ:Q'*Real.log q ≤ J) (hJA:0 ≤ J) :
    ((Nat.log q U.toNat:ℕ):ℝ)*Real.log q ≤
        1/(4*(expBd33 k:ℝ))*(expBd33 k*J) ∧
      (Q':ℝ)*(Arithmetic.intHt U-(Nat.log q U.toNat:ℕ)*Real.log q) ≤ expBd33 k*J := by
  obtain ⟨h1, h2⟩ := logBd293 hq hU
  have a1 := logBd306 (by omega) h1
  have a2 := arLeLog4 (q := q) (i := Nat.log q U.toNat+1) (by omega) (y := U)
    (by rw [abs_of_pos hU]; exact h2.le)
  push_cast at a2
  refine ⟨by rw [(mul1399 hk 0 J).2]; linarith, ?_⟩
  calc (Q':ℝ)*(Arithmetic.intHt U-(Nat.log q U.toNat:ℕ)*Real.log q) ≤ Q'*Real.log q :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ J := hLogLeJ
    _ ≤ expBd33 k*J := jLeMul2 hk hJA
/-- 由abs_of_nonneg推得logLeAr4 -/
private lemma logLeAr4 {Q' q:ℕ} {J:ℝ} (hk:1 ≤ k) (hq:1 < q) {U:ℤ}
    (hU:0 < U) (hLe_75:Arithmetic.intHt U ≤ J/4) (hη:Real.log q ≤ explBds49 k*J) (hJA:0 ≤ J)
    (a:ℕ) :
    ((Nat.log q U.toNat+1:ℕ):ℝ)*Real.log q ≤
        (1/4+explBds49 k)/expBd33 k*(expBd33 k*J) ∧
      (Q':ℝ)*(Arithmetic.intHt (((q:ℤ)^a*(q:ℤ)^(Nat.log q U.toNat+1)) % U) -
        ((Nat.log q U.toNat+1:ℕ):ℝ)*Real.log q) ≤ expBd33 k*J := by
  obtain ⟨h1, h2⟩ := logBd293 hq hU
  have a1 := logBd306 (by omega) h1
  have h3 := Int.emod_nonneg ((q:ℤ)^a*(q:ℤ)^(Nat.log q U.toNat+1)) hU.ne'
  have h4 := Int.emod_lt_of_pos ((q:ℤ)^a*(q:ℤ)^(Nat.log q U.toNat+1)) hU
  refine ⟨?_, mulBd406 hk hJA
    (arLeLog4 (by omega) (by rw [abs_of_nonneg h3]; exact (h4.trans h2).le))⟩
  rw [(mul1399 hk _ _).1]
  push_cast
  linarith [show (1/4+explBds49 k)*J = J/4+explBds49 k*J by ring]
/-- 用(q:ℤ)^(a+1)控制绝对值 -/
private lemma emodCancel {q:ℕ} {U:ℤ} (hU:0 < U) (a i:ℕ)
    (hi:(q:ℤ)^i ≤ U) :
    |((q:ℤ)^a*(q:ℤ)^(i+1)-((q:ℤ)^a*(q:ℤ)^(i+1)) % U)/U| ≤
      (q:ℤ)^(a+1) := by
  set N := (q:ℤ)^a*(q:ℤ)^(i+1)
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hU.ne',
    abs_of_nonneg (Int.ediv_nonneg (by positivity) hU.le)]
  have h5:N ≤ (q:ℤ)^(a+1)*U := by
    calc N = (q:ℤ)^(a+1)*(q:ℤ)^i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
  exact le_of_mul_le_mul_right ((Int.ediv_mul_le N hU.ne').trans h5) hU
/-- 线性组合证明logLeAr5 -/
private lemma logLeAr5 {Q' q:ℕ} {J:ℝ} (hk:1 ≤ k) (hq:1 < q) {U:ℤ}
    (hU:0 < U) (hJA:0 ≤ J) (hL:0 < Real.log q) (hr:(0:ℝ) < explBds26 n k)
    (hη:Real.log q ≤ explBds49 k*J) :
    ((log61 n k q J+1:ℕ):ℝ)*Real.log q ≤
        (1/(explBds26 n k:ℝ)+2*explBds49 k)/expBd33 k*(expBd33 k*J) ∧
      (Q':ℝ)*(Arithmetic.intHt (((q:ℤ)^log61 n k q J*(q:ℤ)^(Nat.log q U.toNat+1) -
        ((q:ℤ)^log61 n k q J*(q:ℤ)^(Nat.log q U.toNat+1)) % U)/U) -
        ((log61 n k q J+1:ℕ):ℝ)*Real.log q) ≤ expBd33 k*J := by
  obtain ⟨h1, -⟩ := logBd293 hq hU
  have h2 := (logBd702 (n := n) (k := k) (q := q) hL hJA hr).2
  refine ⟨?_, mulBd406 hk hJA
    (arLeLog4 (by omega) (emodCancel hU _ _ h1))⟩
  rw [(mul1399 hk _ _).1]
  push_cast
  linarith [show (1/(explBds26 n k:ℝ)+2*explBds49 k)*J =
    J/explBds26 n k+2*(explBds49 k*J) by ring]
/-- 由pow_mul推得logLeSuppSup -/
private lemma logLeSuppSup {Q' AevalIdentitySubmoduleSystem q:ℕ} {J:ℝ} (hk:1 ≤ k) (hq:1 < q)
    (hι:Fintype.card ι ≤ k) (hL:0 < Real.log q) (hJA:0 ≤ J)
    (hr:(0:ℝ) < explBds26 n k)
    (hI:(log61 n k q J:ℝ)*Real.log q ≤ expBd47 n k*(expBd33 k*J))
    (real53:(Q':ℝ)*k^2 ≤ J) (hAddBd19:Q'+1 ≤ AevalIdentitySubmoduleSystem) {τ:ι → ℝ} {z:ι → ℤ}
    (hz: ∀ l, Arithmetic.intHt (z l) ≤ τ l*J) {U:MvPolynomial ι ℤ} (toNat17:Arithmetic.CharZeroH k AevalIdentitySubmoduleSystem J U)
    (hU:0 < eval z U) :
    ((log61 n k q J*suppSup4 (explBds20 n k τ) U:ℕ):ℝ)*Real.log q ≤
        (suppSup4 (explBds20 n k τ) U:ℝ)*expBd47 n k*(expBd33 k*J) ∧
      (Q':ℝ)*(Arithmetic.intHt ((q:ℤ)^Nat.log q (eval z U).toNat) -
        ((log61 n k q J*suppSup4 (explBds20 n k τ) U:ℕ):ℝ)*Real.log q) ≤
        expBd33 k*J := by
  refine ⟨mulBd184 hI, ?_⟩
  set I := log61 n k q J
  set E := suppSup4 (explBds20 n k τ) U
  have hq0Aux:0 < q := by omega
  have hMulLeM:(0:ℝ) < q := by exact_mod_cast hq0Aux
  have hQc:0 < AevalIdentitySubmoduleSystem := by omega
  have hB:(1:ℝ) ≤ (q:ℝ)^I := one_le_pow₀ (by exact_mod_cast hq.le)
  have hBBd8: ∀ l, |(z l:ℝ)| ≤ ((q:ℝ)^I)^explBds20 n k τ l := by
    intro l
    rw [← pow_mul, ← Real.exp_log (pow_pos hMulLeM _), Real.log_pow]
    exact (expBd31 _).trans (Real.exp_le_exp.2 (arLeLog8 hL hJA hr (hz l)))
  have hcard:(U.support.card:ℝ) ≤ ((k:ℝ)+1)^k := by
    exact_mod_cast (suppLeCard2 U toNat17.1).trans
      (Nat.pow_le_pow_right (Nat.succ_pos k) hι)
  have hUInclusion:(0:ℝ) < ((eval z U:ℤ):ℝ) := by exact_mod_cast hU
  have hpos:(0:ℝ) < Real.exp (J/AevalIdentitySubmoduleSystem)*((q:ℝ)^I)^E := by positivity
  have h2:((eval z U:ℤ):ℝ) ≤ ((k:ℝ)+1)^k*(Real.exp (J/AevalIdentitySubmoduleSystem)*((q:ℝ)^I)^E) :=
    (le_abs_self _).trans ((mvPLePow U z _ hB hBBd8 hQc toNat17.2).trans
      (mul_le_mul_of_nonneg_right hcard hpos.le))
  have h3:Real.log ((eval z U:ℤ):ℝ) ≤
      k*Real.log ((k:ℝ)+1)+(J/AevalIdentitySubmoduleSystem+((I*E:ℕ):ℝ)*Real.log q) := by
    calc _ ≤ Real.log (((k:ℝ)+1)^k*(Real.exp (J/AevalIdentitySubmoduleSystem)*((q:ℝ)^I)^E)) :=
          Real.log_le_log hUInclusion h2
      _ = _ := by
        rw [Real.log_mul (by positivity) hpos.ne', Real.log_mul (Real.exp_pos _).ne'
          (by positivity), Real.log_pow, Real.log_exp, ← pow_mul, Real.log_pow]
  have h5 := logBd306 hq0Aux (logBd293 hq hU).1
  rw [arEqLog3 hU] at h5
  have h6Aux:Arithmetic.intHt ((q:ℤ)^Nat.log q (eval z U).toNat) ≤
      (Nat.log q (eval z U).toNat:ℕ)*Real.log q :=
    arLeLog4 hq0Aux (abs_of_nonneg (by positivity)).le
  have h7:k*Real.log ((k:ℝ)+1) ≤ k*k := by
    gcongr
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < k+1 by positivity)]
  have h8Aux:(Q':ℝ)*(J/AevalIdentitySubmoduleSystem) ≤ J := by
    have hToNat:(0:ℝ) < AevalIdentitySubmoduleSystem := by exact_mod_cast hQc
    calc (Q':ℝ)*(J/AevalIdentitySubmoduleSystem) ≤ AevalIdentitySubmoduleSystem*(J/AevalIdentitySubmoduleSystem) := by gcongr; exact_mod_cast (by omega:Q' ≤ AevalIdentitySubmoduleSystem)
      _ = J := by field_simp
  have h9Aux:Arithmetic.intHt ((q:ℤ)^Nat.log q (eval z U).toNat)-((I*E:ℕ):ℝ)*Real.log q ≤
      k^2+J/AevalIdentitySubmoduleSystem := by
    rw [sq]; linarith
  have hk1Aux:(1:ℝ) ≤ k := by exact_mod_cast hk
  calc _ ≤ (Q':ℝ)*(k^2+J/AevalIdentitySubmoduleSystem) := mul_le_mul_of_nonneg_left h9Aux (Nat.cast_nonneg _)
    _ ≤ J+J := by rw [mul_add]; exact add_le_add real53 h8Aux
    _ ≤ expBd33 k*J := by unfold expBd33; push_cast; nlinarith
/-- 验证积满足inlLog -/
theorem inlLeInlInr (hι:Fintype.card ι ≤ k) (_hκ:Fintype.card κ ≤ k)
    (_hφ:Fintype.card φ ≤ k) (hn:0 < n) (hnk:n ≤ k) (_hs:s ≤ k) {AevalIdentitySubmoduleSystem Q':ℕ} {J:ℝ}
    {z:ι → ℤ} {ρ:κ → MvPolynomial ι ℤ} {u:ℕ → φ → MvPolynomial ι ℤ} {g:ℕ → φ → ℕ}
    {τ:ι → ℝ} {γ:ℕ → ℝ} {q:ℕ} (hJA:((10^4*k^8*(Q'+1))^2:ℕ) ≤ J)
    (hQ:Q'+1 ≤ AevalIdentitySubmoduleSystem) (hC:Arithmetic.ConstTuple.EvalPairwise s k AevalIdentitySubmoduleSystem J z ρ u g τ γ) (hq:q.Prime)
    (real60:(q:ℝ) ≤ 2*(expBd33 k*J)^10) (l:ExpCarrier3 ι φ s) :
    inlLog n k q J τ z u l*Real.log q ≤ inlInr40 n k τ u l*(expBd33 k*J) ∧
      Q'*(Arithmetic.intHt (inlInr43 n k q J z u l)-inlLog n k q J τ z u l*Real.log q) ≤
        expBd33 k*J := by
  have hk:1 ≤ k := by omega
  have hq1Aux := hq.one_lt
  obtain ⟨hL, hη, hLogLeJ, real53, hJ0Aux⟩ := logPos40 hk hJA hq1Aux real60
  have hr:(0:ℝ) < explBds26 n k := unfoldPosLt hk
  have hI := logLeMul25 (n := n) hk hL hJ0Aux.le hr hη
  obtain ⟨hz, -, hu⟩ := hC
  rcases l with l | (⟨⟩ | ⟨⟨j, f⟩, a⟩)
  · exact ⟨mulBd184 hI,
      mulBd406 hk hJ0Aux.le (arLeLog8 hL hJ0Aux.le hr (hz l).1)⟩
  · refine ⟨hI, mulBd406 hk hJ0Aux.le ?_⟩
    simp only [inlInr43, Arithmetic.intHt, Int.cast_one, abs_one, max_self, Real.log_one]
    positivity
  · obtain ⟨toNat17, -, hpos, hLe_75⟩ := (hu j j.2).1 f
    fin_cases a
    · exact logLeAr3 hk hq1Aux hpos hLe_75 hLogLeJ hJ0Aux.le
    · exact logLeSuppSup hk hq1Aux hι hL hJ0Aux.le hr hI real53 hQ (fun l => (hz l).1) toNat17 hpos
    · exact logLeAr4 hk hq1Aux hpos hLe_75 hη hJ0Aux.le _
    · exact logLeAr5 hk hq1Aux hpos hJ0Aux.le hL hr hη
end ExpBd.IntegerRed
end
end

/- P.M21381 -/
section
noncomputable section
namespace ExpBd.IntegerRed
open APF MvPolynomial
section Height
/-- 改写得Arithmetic.intHt a=0 -/
private theorem valEqZero125 {a:ℤ} (h: |(a:ℝ)| ≤ 1):Arithmetic.intHt a = 0 := by
  rw [Arithmetic.intHt, max_eq_left h, Real.log_one]
/-- 证intHt对加法次可加 -/
private theorem addLeLog12 (a b:ℤ):Arithmetic.intHt (a+b) ≤ Arithmetic.intHt a+Arithmetic.intHt b+Real.log 2 := by
  have ha:(1:ℝ) ≤ max 1 |(a:ℝ)| := le_max_left _ _
  have hb:(1:ℝ) ≤ max 1 |(b:ℝ)| := le_max_left _ _
  have ha' := le_max_right 1 |(a:ℝ)|
  have hb' := le_max_right 1 |(b:ℝ)|
  unfold Arithmetic.intHt
  rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) two_ne_zero]
  refine Real.log_le_log (by positivity) (max_le (by nlinarith) ?_)
  push_cast
  calc |(a:ℝ)+b| ≤ |(a:ℝ)| + |(b:ℝ)| := abs_add_le _ _
    _ ≤ _ := by nlinarith
/-- 用和控制Arithmetic.intHt -/
private theorem subLeLog7 (a b:ℤ):Arithmetic.intHt (a-b) ≤ Arithmetic.intHt a+Arithmetic.intHt b+Real.log 2 := by
  have h:Arithmetic.intHt (-b) = Arithmetic.intHt b := by rw [Arithmetic.intHt, Arithmetic.intHt, Int.cast_neg, abs_neg]
  rw [sub_eq_add_neg, ← h]
  exact addLeLog12 a (-b)
variable {σ:Type}
/-- 分类证Arithmetic.intHt为零 -/
private theorem mvPEqZero45 (i j:σ) (m:σ →₀ ℕ) :
    Arithmetic.intHt ((X i*X j:MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply valEqZero125
  rw [coeff_mul_X', coeff_X]
  split_ifs <;> simp
/-- 分类证Arithmetic.intHt为零 -/
private theorem mvPEqZero59 (m:σ →₀ ℕ):Arithmetic.intHt ((1:MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply valEqZero125
  rw [coeff_one]
  split_ifs <;> simp
/-- 用和控制Arithmetic.intHt -/
private theorem coeffBd12 (F:MvPolynomial σ ℤ) (i j:σ) (m:σ →₀ ℕ) :
    Arithmetic.intHt ((F-X i*X j).coeff m) ≤ Arithmetic.intHt (F.coeff m)+Real.log 2 := by
  have h := subLeLog7 (F.coeff m) ((X i*X j:MvPolynomial σ ℤ).coeff m)
  rw [mvPEqZero45, add_zero] at h
  rwa [coeff_sub]
/-- 用2*Real.log 2控制Arithmetic.intHt -/
private theorem mvPLeLog5 (a b c d:σ) (m:σ →₀ ℕ) :
    Arithmetic.intHt ((X a*X b+X c*X d-1:MvPolynomial σ ℤ).coeff m) ≤ 2*Real.log 2 := by
  have h1 := subLeLog7 ((X a*X b+X c*X d:MvPolynomial σ ℤ).coeff m)
    ((1:MvPolynomial σ ℤ).coeff m)
  have h2 := addLeLog12 ((X a*X b:MvPolynomial σ ℤ).coeff m) ((X c*X d).coeff m)
  rw [mvPEqZero45, mvPEqZero45] at h2
  rw [mvPEqZero59] at h1
  rw [coeff_sub]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply] at h1 ⊢
  linarith
/-- 用2控制总次 -/
private theorem mvPBd6 (i j:σ) :
    (X i*X j:MvPolynomial σ ℤ).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])
end Height
section Homogenize
variable {ι φ:Type} {s:ℕ}
/-- 逐项，将eval19展开为系数和 -/
private theorem eval714 (w:ι → ℕ) (E:ℕ) (U:MvPolynomial ι ℤ) :
    eval19 (φ := φ) (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a))*X inrInl7^(E-Finsupp.weight w a) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
/-- 由coeff_sum推得eval98 -/
private theorem eval98 (w:ι → ℕ) (E:ℕ) (U:MvPolynomial ι ℤ)
    (m:ExpCarrier3 ι φ s →₀ ℕ) :
    (eval19 w E U).coeff m = 0 ∨ ∃ a, (eval19 w E U).coeff m = U.coeff a := by
  classical
  unfold eval19
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hm: ∃ a ∈ U.support, Finsupp.mapDomain Sum.inl a +
      Finsupp.single (inrInl7:ExpCarrier3 ι φ s) (E-Finsupp.weight w a) = m
  · obtain ⟨a, ha, rfl⟩ := hm
    refine Or.inr ⟨a, (Finset.sum_eq_single a (fun b _ hba => ite_eq_right fun h => hba ?_)
      (fun h => absurd ha h)).trans (ite_eq_left rfl)⟩
    ext i
    simpa [Finsupp.mapDomain_apply, Sum.inl_injective, inrInl7, Finsupp.single_apply] using
      congrArg (fun m => m (Sum.inl i)) h
  · exact Or.inl (Finset.sum_eq_zero fun a ha => ite_eq_right fun h => hm ⟨a, ha, h⟩)
/-- 用d+E控制总次 -/
private theorem evalLeDeg {d:ℕ} (w:ι → ℕ) (E:ℕ) (U:MvPolynomial ι ℤ)
    (hU:U.totalDegree ≤ d):(eval19 (φ := φ) (s := s) w E U).totalDegree ≤ d+E := by
  rw [eval714]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · refine (totalDegree_rename_le _ _).trans ?_
    rw [totalDegree_monomial _ (mem_support_iff.mp ha)]
    exact (le_totalDegree ha).trans hU
  · rw [totalDegree_X_pow]
    exact Nat.sub_le _ _
/-- 逐项比较得suppSup4 w U≤B*d -/
private theorem totalDegreeBound_14P177 {B d:ℕ} (w:ι → ℕ) (hw: ∀ i, w i ≤ B) (U:MvPolynomial ι ℤ)
    (hU:U.totalDegree ≤ d):suppSup4 w U ≤ B*d := by
  refine Finset.sup_le fun a ha =>
    le_trans ?_ (Nat.mul_le_mul le_rfl ((le_totalDegree ha).trans hU))
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul (hw i) le_rfl
/-- 环化简，将aeval化为积 -/
private theorem eval135 {R:Type} [CommRing R] (x:ι → R) (T:R) (w:ι → ℕ)
    (a:ι →₀ ℕ) (c:ℤ) :
    aeval (fun i => x i*T^w i) (monomial a c) =
      aeval x (monomial a c)*T^Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply,
    Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul, Finset.prod_pow_eq_pow_sum,
    mul_comm (w _)]
  ring
/-- 逐项，将aeval化为积 -/
private theorem eval38 {R:Type} [CommRing R] (w:ι → ℕ) (E:ℕ)
    (U:MvPolynomial ι ℤ) (x:ExpCarrier3 ι φ s → R) (y:ι → R)
    (hx: ∀ i, x (Sum.inl i) = y i*x inrInl7^w i)
    (hE: ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (eval19 (φ := φ) (s := s) w E U) = x inrInl7^E*aeval y U := by
  have hxl:x ∘ Sum.inl = fun i => y i*x inrInl7^w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [eval714, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, eval135, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]
end Homogenize
/-- 对U归纳求aeval的值 -/
private theorem evalEqEval11 {ι:Type} (z:ι → ℤ) (U:MvPolynomial ι ℤ) :
    aeval (fun i => (z i:ℚ)) U = ((eval z U:ℤ):ℚ) := by
  induction U using MvPolynomial.induction_on <;> simp [*]
/-- 推出explBds20 n k τ l≤(n+1)*k^2 -/
private theorem powBoundInProof_445P177 {ι:Type} {n k:ℕ} {τ:ι → ℝ} (hτ: ∀ l, τ l ≤ 1/4)
    (l:ι) :
    explBds20 n k τ l ≤ (n+1)*k^2 := by
  rw [explBds20, Nat.ceil_le, explBds26]
  push_cast
  have h0:(0:ℝ) ≤ 4*((n:ℝ)+1)*(k:ℝ)^2 := by positivity
  nlinarith [hτ l]
section Values
/-- 用幂律证环化简证差为零 -/
private theorem powEqZero56 (q a b E:ℕ) (hq:(q:ℚ) ≠ 0) (valuationEqOne_12:ℤ) :
    (((1:ℤ):ℚ)/(q:ℚ)^a)^E*(valuationEqOne_12:ℚ) -
      (valuationEqOne_12:ℚ)/(q:ℚ)^b*((((q:ℤ)^b:ℤ):ℚ)/(q:ℚ)^(a*E)) = 0 := by
  have hb:(q:ℚ)^b ≠ 0 := pow_ne_zero _ hq
  rw [Int.cast_one, Int.cast_pow, Int.cast_natCast, div_mul_div_comm,
    mul_comm (valuationEqOne_12:ℚ) ((q:ℚ)^b), mul_div_mul_left _ _ hb, div_pow, one_pow, ← pow_mul]
  ring
/-- 环化简证清分母证和为零 -/
private theorem powEqZero57 (q a b:ℕ) (hq:(q:ℚ) ≠ 0) (valuationEqOne_12:ℤ) (hu:valuationEqOne_12 ≠ 0) :
    ((((q:ℤ)^a*(q:ℤ)^(b+1)) % valuationEqOne_12:ℤ):ℚ)/(q:ℚ)^(b+1) *
        (((1:ℤ):ℚ)/(q:ℚ)^a) +
      ((((q:ℤ)^a*(q:ℤ)^(b+1)-(q:ℤ)^a*(q:ℤ)^(b+1) % valuationEqOne_12)/valuationEqOne_12:ℤ):ℚ) /
        (q:ℚ)^(a+1)*((valuationEqOne_12:ℚ)/(q:ℚ)^b)-1 = 0 := by
  generalize hA:(q:ℤ)^a*(q:ℤ)^(b+1) = A
  have hALeAdd:(A:ℚ) = (q:ℚ)^a*(q:ℚ)^(b+1) := by
    rw [← hA]
    push_cast
    ring
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hu]
  generalize A/valuationEqOne_12 = B
  push_cast
  rw [hALeAdd]
  field_simp
  ring
end Values
variable {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k:ℕ}
omit [Fintype ι] [Fintype κ] in
/-- 由explBds17推得ar273 -/
private theorem ar273 {AevalIdentitySubmoduleSystem Q':ℕ} {J:ℝ} {z:ι → ℤ} {ρ:κ → MvPolynomial ι ℤ}
    {u:ℕ → φ → MvPolynomial ι ℤ} {g:ℕ → φ → ℕ} {τ:ι → ℝ} {γ:ℕ → ℝ}
    (hk:1 ≤ k) (hnk:n ≤ k) (real73:(Q':ℝ) ≤ J) (hQ:Q' ≤ AevalIdentitySubmoduleSystem)
    (hC:Arithmetic.ConstTuple.EvalPairwise s k AevalIdentitySubmoduleSystem J z ρ u g τ γ) (i:ExpCarrier4 κ φ s) :
    Arithmetic.CharZeroH (explBds17 k) Q' (expBd33 k*J) (mvP147 n k τ ρ u i) := by
  have hAevalGtElim:(0:ℝ) ≤ Q' := Nat.cast_nonneg _
  have diffExp:Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hMulEqBy_106:3*J ≤ (expBd33 k:ℝ)*J := by
    have:(1:ℝ) ≤ k := by exact_mod_cast hk
    rw [expBd33]
    push_cast
    nlinarith
  have hLogEqMulLeMulOfNonnegLeft:(Q':ℝ)*Real.log 2 ≤ J := (mul_le_mul_of_nonneg_left diffExp hAevalGtElim).trans (by linarith)
  have h8Aux:k ≤ k^8 := Nat.le_self_pow (by norm_num) k
  have h4:k^4 ≤ k^8 := Nat.pow_le_pow_right hk (by norm_num)
  have hdegAux:k+(n+1)*k^2*k ≤ explBds17 k := by
    have:(n+1)*k^2*k ≤ 2*k^4 := by
      calc (n+1)*k^2*k ≤ (2*k)*k^2*k := by gcongr; omega
        _ = 2*k^4 := by ring
    rw [explBds17]
    omega
  have h2:2 ≤ explBds17 k := by
    rw [explBds17]
    have := Nat.one_le_pow 8 k hk
    omega
  have hhom: ∀ P:MvPolynomial ι ℤ, Arithmetic.CharZeroH k AevalIdentitySubmoduleSystem J P →
      Arithmetic.CharZeroH (explBds17 k) Q' J (eval19 (φ := φ) (s := s) (explBds20 n k τ)
        (suppSup4 (explBds20 n k τ) P) P) := fun P hP =>
    ⟨(evalLeDeg _ _ _ hP.1).trans <| (Nat.add_le_add_left
      (totalDegreeBound_14P177 _ (powBoundInProof_445P177 fun l => (hC.1 l).2) _ hP.1) k).trans hdegAux,
      fun m => by
        rcases eval98 (explBds20 n k τ) (suppSup4 (explBds20 n k τ) P) P m
          with h | ⟨a, h⟩
        · rw [h, valEqZero125 (by simp), mul_zero]
          exact hAevalGtElim.trans real73
        · rw [h]
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (Real.log_nonneg
            (le_max_left _ _))).trans (hP.2 a)⟩
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · obtain ⟨hd, hc⟩ := hhom _ (hC.2.1 i).1
    exact ⟨hd, fun m => (hc m).trans (by linarith)⟩
  · obtain ⟨hd, hc⟩ := hhom _ ((hC.2.2 j j.isLt).1 f).1
    fin_cases a
    · change Arithmetic.CharZeroH _ _ _ (eval19 _ _ (u j f)-X (arFm6 j f 0)*X (arFm6
        j f 1))
      refine ⟨(totalDegree_sub _ _).trans (max_le hd ((mvPBd6 _ _).trans h2)),
        fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (coeffBd12 (eval19 (φ := φ) (s := s)
        (explBds20 n k τ) (suppSup4 (explBds20 n k τ) (u j f)) (u j f))
        (arFm6 j f 0) (arFm6 j f 1) m) hAevalGtElim
      have := hc m
      nlinarith
    · change Arithmetic.CharZeroH _ _ _ (X (arFm6 j f 2)*X inrInl7 +
        X (arFm6 j f 3)*X (arFm6 j f 0)-1)
      refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le ((mvPBd6 _ _).trans h2) ((mvPBd6 _ _).trans h2)))
        (by rw [totalDegree_one]; exact Nat.zero_le _)), fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (mvPLeLog5
        (arFm6 j f 2:ExpCarrier3 ι φ s) inrInl7 (arFm6 j f 3) (arFm6 j f 0) m)
        hAevalGtElim
      nlinarith
omit [Fintype ι] [Fintype κ] in
/-- 分类证代数求值为零 -/
private theorem evalEqZero172 {AevalIdentitySubmoduleSystem:ℕ} {J:ℝ} {z:ι → ℤ}
    {ρ:κ → MvPolynomial ι ℤ} {u:ℕ → φ → MvPolynomial ι ℤ} {g:ℕ → φ → ℕ} {τ:ι → ℝ}
    {γ:ℕ → ℝ} {q:ℕ} (hq:q ≠ 0) (hC:Arithmetic.ConstTuple.EvalPairwise s k AevalIdentitySubmoduleSystem J z ρ u g τ γ)
    (i:ExpCarrier4 κ φ s) :
    aeval (fun l => (inlInr43 n k q J z u l:ℚ)/(q:ℚ)^inlLog n k q J τ z u l)
      (mvP147 n k τ ρ u i) = 0 := by
  have hq0Aux:(q:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  set x:ExpCarrier3 ι φ s → ℚ :=
    fun l => (inlInr43 n k q J z u l:ℚ)/(q:ℚ)^inlLog n k q J τ z u l
  have hx: ∀ i, x (Sum.inl i) = (z i:ℚ)*x inrInl7^explBds20 n k τ i := fun i => by
    change (z i:ℚ)/(q:ℚ)^(log61 n k q J*explBds20 n k τ i) =
      (z i:ℚ)*(((1:ℤ):ℚ)/(q:ℚ)^log61 n k q J)^explBds20 n k τ i
    rw [pow_mul, Int.cast_one, div_pow, one_pow, mul_one_div]
  have hU := fun U => eval38 (φ := φ) (s := s) (explBds20 n k τ)
    (suppSup4 (explBds20 n k τ) U) U x (fun i => (z i:ℚ)) hx
    (fun a ha => Finset.le_sup (f := fun a => Finsupp.weight _ a) ha)
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · change aeval x (eval19 _ _ (ρ i)) = 0
    rw [hU, evalEqEval11, (hC.2.1 i).2, Int.cast_zero, mul_zero]
  · fin_cases a
    · change aeval x (eval19 _ _ (u j f)-X (arFm6 j f 0)*X (arFm6 j f 1)) = 0
      rw [map_sub, map_mul, aeval_X, aeval_X, hU, evalEqEval11]
      exact powEqZero56 q _ _ _ hq0Aux _
    · change aeval x (X (arFm6 j f 2)*X inrInl7 +
        X (arFm6 j f 3)*X (arFm6 j f 0)-1) = 0
      rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one]
      exact powEqZero57 q _ _ hq0Aux _ ((hC.2.2 j j.isLt).1 f).2.2.1.ne'
/-- 整数运算证明arithEqZero -/
theorem arithEqZero (_hι:Fintype.card ι ≤ k) (_hκ:Fintype.card κ ≤ k)
    (_hφ:Fintype.card φ ≤ k) (hn:0 < n) (hnk:n ≤ k) (_hs:s ≤ k) {AevalIdentitySubmoduleSystem Q':ℕ} {J:ℝ}
    {z:ι → ℤ} {ρ:κ → MvPolynomial ι ℤ} {u:ℕ → φ → MvPolynomial ι ℤ} {g:ℕ → φ → ℕ}
    {τ:ι → ℝ} {γ:ℕ → ℝ} {q:ℕ} (hJA:((10^4*k^8*(Q'+1))^2:ℕ) ≤ J)
    (hQ:Q'+1 ≤ AevalIdentitySubmoduleSystem) (hC:Arithmetic.ConstTuple.EvalPairwise s k AevalIdentitySubmoduleSystem J z ρ u g τ γ) (hq:q.Prime)
    (_real60:(q:ℝ) ≤ 2*(expBd33 k*J)^10) (i:ExpCarrier4 κ φ s) :
    Arithmetic.CharZeroH (explBds17 k) Q' (expBd33 k*J) (mvP147 n k τ ρ u i) ∧
      aeval (fun l => (inlInr43 n k q J z u l:ℚ)/(q:ℚ)^inlLog n k q J τ z u l)
        (mvP147 n k τ ρ u i) = 0 := by
  have hk:0 < k := by omega
  have hN:Q' ≤ (10^4*k^8*(Q'+1))^2 :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans
      (Nat.le_self_pow two_ne_zero _))
  exact ⟨ar273 hk hnk (le_trans (by exact_mod_cast hN) hJA) (by omega) hC i,
    evalEqZero172 hq.ne_zero hC i⟩
omit [Fintype ι] [Fintype κ] [Fintype φ] in
/-- 将inlInr43值化为eval z (u j f) -/
theorem eval192 {q:ℕ} {J:ℝ} (z:ι → ℤ) (u:ℕ → φ → MvPolynomial ι ℤ)
    {j:ℕ} (hj:j < s) (f:φ) :
    inlInr43 n k q J z u (inrInl13 s j f) = eval z (u j f) := by
  simp only [inrInl13, hj, ↓reduceDIte]
  rfl
end ExpBd.IntegerRed
end
end

/- P.M14996 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.IntegerRed
open APF MvPolynomial
/-- 用和控制Arithmetic.intHt -/
private theorem arBd (a b:ℤ):Arithmetic.intHt (a*b) ≤ Arithmetic.intHt a+Arithmetic.intHt b := by
  unfold Arithmetic.intHt
  have ha:(0:ℝ) < max 1 |(a:ℝ)| := lt_max_of_lt_left one_pos
  have hb:(0:ℝ) < max 1 |(b:ℝ)| := lt_max_of_lt_left one_pos
  rw [← Real.log_mul ha.ne' hb.ne']
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le ?_ ?_)
  · nlinarith [le_max_left 1 |(a:ℝ)|, le_max_left 1 |(b:ℝ)|]
  · push_cast
    rw [abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) ha.le
/-- 用和式控制连乘 -/
private theorem prodLeSum2 {α:Type} (t:Finset α) (x:α → ℤ) :
    Arithmetic.intHt (∏ i ∈ t, x i) ≤ ∑ i ∈ t, Arithmetic.intHt (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Arithmetic.intHt]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (arBd _ _).trans (by linarith)
/-- 推出suppSup4 w U≤U.totalDegree*B -/
private theorem totalDegreeBound_14P176 {ι:Type} {w:ι → ℕ} {B:ℕ} (U:MvPolynomial ι ℤ)
    (hw: ∀ i, w i ≤ B) :
    suppSup4 w U ≤ U.totalDegree*B := by
  refine Finset.sup_le fun a ha => ?_
  calc Finsupp.weight w a ≤ (a.sum fun _ e => e)*B := by
        rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hw i)
    _ ≤ U.totalDegree*B := Nat.mul_le_mul_right _ (le_totalDegree ha)
/-- 将explBds26化为积 -/
private theorem pow470 {n k:ℕ} :
    (explBds26 n k:ℝ) = 4*((n:ℝ)+1)*(k:ℝ)^2 := by
  simp [explBds26]
/-- 推出explBds20 n k τ l≤(n+1)*k^2 -/
private theorem powBoundInProof_445P176 {ι:Type} {n k:ℕ} {τ:ι → ℝ} {l:ι} (h:τ l ≤ 1/4) :
    explBds20 n k τ l ≤ (n+1)*k^2 := by
  rw [explBds20, Nat.ceil_le, pow470]
  push_cast
  have:(0:ℝ) ≤ 4*((n:ℝ)+1)*(k:ℝ)^2 := by positivity
  nlinarith
/-- 线性组合得0<explBds49 k≤1/40 -/
private theorem valPos213 {k:ℕ} (hk:1 ≤ k) :
    0 < explBds49 k ∧ explBds49 k ≤ 1/40 := by
  have h6Aux:(1:ℝ) ≤ (k:ℝ)^6 := one_le_pow₀ (by exact_mod_cast hk)
  exact ⟨by unfold explBds49; positivity,
    one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
/-- 多项式估算证商的上下界 -/
private theorem valPos285 {n k:ℕ} (hk:1 ≤ k) :
    0 < 1/(explBds26 n k:ℝ) ∧ 1/(explBds26 n k:ℝ) ≤ 1/4 := by
  have h2:(1:ℝ) ≤ (k:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hk)
  have hn:(0:ℝ) ≤ n := n.cast_nonneg
  rw [pow470]
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by nlinarith)⟩
/-- 由div_le_iff₀推得powNonneg20 -/
private theorem powNonneg20 {n k:ℕ} (hk:1 ≤ k) (hnk:n ≤ k) :
    0 ≤ expBd47 n k ∧
      ((n:ℝ)+1)*(k:ℝ)^2*expBd47 n k ≤ 3/(40*(k:ℝ)) := by
  have hK:(1:ℝ) ≤ k := by exact_mod_cast hk
  have hN:(n:ℝ) ≤ k := by exact_mod_cast hnk
  have ext14:(k:ℝ) ≤ (k:ℝ)^4 := le_self_pow₀ hK (by norm_num)
  have e:((n:ℝ)+1)*(k:ℝ)^2*expBd47 n k =
      (1/4+((n:ℝ)+1)/(40*(k:ℝ)^4))/(4*k) := by
    unfold expBd47 explBds49 expBd33
    rw [pow470]
    push_cast
    field_simp
  have h:((n:ℝ)+1)/(40*(k:ℝ)^4) ≤ 1/20 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨?_, ?_⟩
  · unfold expBd47
    have := (valPos213 hk).1
    have := (valPos285 (n := n) hk).1
    positivity
  · rw [e, show (3:ℝ)/(40*k) = (3/10)/(4*k) by ring]
    gcongr
    linarith
variable {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k:ℕ}
/-- 整数运算传递Fintype.card条件 -/
theorem cardBd222 (hι:Fintype.card ι ≤ k) (hκ:Fintype.card κ ≤ k)
    (hφ:Fintype.card φ ≤ k) (hn:0 < n) (hnk:n ≤ k) (hs:s ≤ k) :
    Fintype.card (ExpCarrier3 ι φ s) ≤ explBds17 k ∧
      Fintype.card (ExpCarrier4 κ φ s) ≤ explBds17 k ∧
      Fintype.card φ ≤ explBds17 k ∧ n ≤ explBds17 k ∧ s ≤ explBds17 k ∧ k < explBds17 k ∧
      1 ≤ k := by
  have hk:1 ≤ k := by omega
  have ptsAux14:k^2 ≤ k^8 := Nat.pow_le_pow_right hk (by norm_num)
  have h12:k ≤ k^2 := Nat.le_self_pow two_ne_zero k
  have hCardEqMulLeMulLeft:s*Fintype.card φ ≤ k^2 := sq k ▸ Nat.mul_le_mul hs hφ
  simp only [explBds17, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk⟩ <;> nlinarith
/-- 由explBds17推得evalArLe -/
theorem evalArLe (_hι:Fintype.card ι ≤ k) (_hκ:Fintype.card κ ≤ k)
    (hφ:Fintype.card φ ≤ k) (hn:0 < n) (hnk:n ≤ k) (hs:s ≤ k) {AevalIdentitySubmoduleSystem:ℕ} {J:ℝ} {z:ι → ℤ}
    {ρ:κ → MvPolynomial ι ℤ} {u:ℕ → φ → MvPolynomial ι ℤ} {g:ℕ → φ → ℕ} {τ:ι → ℝ}
    {γ:ℕ → ℝ} {M:ℤ} (hJA:0 < J) (hC:Arithmetic.ConstTuple.EvalPairwise s k AevalIdentitySubmoduleSystem J z ρ u g τ γ) (hM:M
        ≠ 0)
    (hMJ:Arithmetic.intHt M ≤ k*J) :
    (∀ l, 0 ≤ inlInr40 (s := s) n k τ u l ∧ inlInr40 (s := s) n k τ u l ≤ 1/4) ∧
    (∀ j < s, (∀ f, g j f ≤ explBds17 k ∧ 0 < eval z (u j f) ∧
        eval z (u j f) ∣ evalA19 s z u M ∧ Arithmetic.intHt (eval z (u j f)) ≤ (expBd33 k*J)/4) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ explBds37 k γ j ∧
      explBds37 k γ j+1/(explBds17 k:ℝ) ≤
        ∑ f, g j f*(Arithmetic.intHt (eval z (u j f))/(expBd33 k*J))) ∧
    evalA19 s z u M ≠ 0 ∧
      Arithmetic.intHt (evalA19 s z u M) ≤ (explBds17 k:ℝ)*(expBd33 k*J) := by
  obtain ⟨hz, -, hu⟩ := hC
  have hk:1 ≤ k := by omega
  have hK:(1:ℝ) ≤ k := by exact_mod_cast hk
  have hK0:(0:ℝ) < k := by linarith
  have hscAux:(expBd33 k:ℝ) = 4*k := by simp [expBd33]
  have hkH:(explBds17 k:ℝ) = 1000*(k:ℝ)^8 := by simp [explBds17]
  obtain ⟨hT0Aux, hT⟩ := powNonneg20 hk hnk
  obtain ⟨he0, he1⟩ := valPos213 hk
  obtain ⟨hr0, hr1⟩ := valPos285 (n := n) hk
  have hOrderBd:3/(40*(k:ℝ)) ≤ 3/40 := by gcongr; linarith
  have hN1:(1:ℝ) ≤ ((n:ℝ)+1)*(k:ℝ)^2 := by
    have:(1:ℝ) ≤ (k:ℝ)^2 := one_le_pow₀ hK
    nlinarith [(n.cast_nonneg:(0:ℝ) ≤ n)]
  have weierstrassCurve_31: ∀ l, (explBds20 n k τ l:ℝ) ≤ ((n:ℝ)+1)*(k:ℝ)^2 := fun l => by
    exact_mod_cast powBoundInProof_445P176 (hz l).2
  refine ⟨fun l => ?_, fun j hj => ?_, ?_, ?_⟩
  · rcases l with l | _ | ⟨⟨j, f⟩, a⟩
    · change 0 ≤ (explBds20 n k τ l:ℝ)*expBd47 n k ∧
        (explBds20 n k τ l:ℝ)*expBd47 n k ≤ 1/4
      exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_right (weierstrassCurve_31 l) hT0Aux]⟩
    · change 0 ≤ expBd47 n k ∧ expBd47 n k ≤ 1/4
      exact ⟨hT0Aux, by nlinarith [mul_le_mul_of_nonneg_right hN1 hT0Aux]⟩
    · fin_cases a
      · change 0 ≤ 1/(4*(expBd33 k:ℝ)) ∧ 1/(4*(expBd33 k:ℝ)) ≤ 1/4
        rw [hscAux]
        exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
      · change 0 ≤ (suppSup4 (explBds20 n k τ) (u j f):ℝ)*expBd47 n k ∧
          (suppSup4 (explBds20 n k τ) (u j f):ℝ)*expBd47 n k ≤ 1/4
        have hE:(suppSup4 (explBds20 n k τ) (u j f):ℝ) ≤
            k*(((n:ℝ)+1)*(k:ℝ)^2) := by
          have := (totalDegreeBound_14P176 (u j f) fun l => powBoundInProof_445P176 (hz l).2).trans
            (Nat.mul_le_mul_right ((n+1)*k^2) ((hu j j.isLt).1 f).1.1)
          exact_mod_cast this
        have:(k:ℝ)*(3/(40*k)) = 3/40 := by field_simp
        refine ⟨by positivity, ?_⟩
        nlinarith [mul_le_mul_of_nonneg_right hE hT0Aux, mul_le_mul_of_nonneg_left hT hK0.le]
      · change 0 ≤ (1/4+explBds49 k)/(expBd33 k:ℝ) ∧
          (1/4+explBds49 k)/(expBd33 k:ℝ) ≤ 1/4
        rw [hscAux, div_le_iff₀ (by linarith)]
        exact ⟨by positivity, by linarith⟩
      · change 0 ≤ (1/(explBds26 n k:ℝ)+2*explBds49 k)/(expBd33 k:ℝ) ∧
          (1/(explBds26 n k:ℝ)+2*explBds49 k)/(expBd33 k:ℝ) ≤ 1/4
        rw [hscAux, div_le_iff₀ (by linarith)]
        exact ⟨by positivity, by linarith⟩
  · obtain ⟨hf, hAevalEqPow, hValueNonneg_24, hγ⟩ := hu j hj
    refine ⟨fun f => ⟨?_, (hf f).2.2.1, ?_, ?_⟩, hAevalEqPow, ?_, ?_⟩
    · have := Nat.le_self_pow (by norm_num:8 ≠ 0) k
      have := (hf f).2.1
      unfold explBds17
      omega
    · have h1:eval z (u j f) ∣ ∏ f', eval z (u ((⟨j, hj⟩:Fin s):ℕ) f') :=
        Finset.dvd_prod_of_mem (fun f' => eval z (u j f')) (Finset.mem_univ f)
      exact dvd_mul_of_dvd_right (h1.trans (Finset.dvd_prod_of_mem
        (fun j':Fin s => ∏ f', eval z (u j' f')) (Finset.mem_univ _))) M
    · rw [hscAux]
      nlinarith [(hf f).2.2.2, mul_le_mul_of_nonneg_right hK hJA.le]
    · exact div_nonneg (add_nonneg hValueNonneg_24 (by positivity)) (Nat.cast_nonneg _)
    · have hsum: ∑ f, (g j f:ℝ)*(Arithmetic.intHt (eval z (u j f))/(expBd33 k*J)) =
          (∑ f, (g j f:ℝ)*(Arithmetic.intHt (eval z (u j f))/J))/(4*k) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [hscAux]
        ring
      have finsuppSingle_53:1/(1000*(k:ℝ)^8) ≤ 1/(2*k)/(4*k) := by
        rw [div_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [pow_le_pow_right₀ hK (by norm_num:2 ≤ 8)]
      rw [hsum, explBds37, hscAux, hkH]
      calc (γ j+1/(2*(k:ℝ)))/(4*k)+1/(1000*(k:ℝ)^8)
          ≤ (γ j+1/k)/(4*k) := by
            rw [show (γ j+1/k)/(4*k) = (γ j+1/(2*(k:ℝ)))/(4*k) +
              1/(2*k)/(4*k) by ring]
            linarith
        _ ≤ _ := by gcongr
  · exact mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ =>
      Finset.prod_ne_zero_iff.mpr fun f _ => ((hu j j.isLt).1 f).2.2.1.ne')
  · have hprodA:Arithmetic.intHt (∏ j:Fin s, ∏ f, eval z (u j f)) ≤ (s*Fintype.card φ:ℕ)*(J/4) :=
      calc Arithmetic.intHt (∏ j:Fin s, ∏ f, eval z (u j f)) ≤ ∑ j:Fin s, ∑ f, Arithmetic.intHt (eval z (u j
          f)) :=
            (prodLeSum2 _ _).trans (Finset.sum_le_sum fun j _ => prodLeSum2 _ _)
        _ ≤ ∑ _j:Fin s, ∑ _f:φ, J/4 :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun f _ => ((hu j j.isLt).1 f).2.2.2
        _ = (s*Fintype.card φ:ℕ)*(J/4) := by simp [mul_assoc]
    have hCardEqMulLeMulLeft:((s*Fintype.card φ:ℕ):ℝ) ≤ (k:ℝ)^9 := by
      have:s*Fintype.card φ ≤ k^9 :=
        (Nat.mul_le_mul hs hφ).trans (sq k ▸ Nat.pow_le_pow_right hk (by norm_num))
      exact_mod_cast this
    have hPowEqLeSelfPow_26:(k:ℝ) ≤ (k:ℝ)^9 := le_self_pow₀ hK (by norm_num)
    rw [evalA19, hkH, hscAux]
    nlinarith [arBd M (∏ j:Fin s, ∏ f, eval z (u j f)),
      mul_le_mul_of_nonneg_right hPowEqLeSelfPow_26 hJA.le,
      mul_le_mul_of_nonneg_right hCardEqMulLeMulLeft (by linarith:(0:ℝ) ≤ J/4)]
end ExpBd.IntegerRed
end
end

/- P.M56978 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.GcdEqZeroIffDvd
open APF Arithmetic Arithmetic.E MvPolynomial ConstTuple DepZM
/-- 用幂律证q保持乘法 -/
private theorem prodEqSum4 {ι R:Type} [Fintype ι] [CommMonoid R] (q:R)
    (e d:ι → ℕ) (x:ι → R) (D:ℕ) (hD: ∑ i, e i*d i ≤ D) :
    q^D * ∏ i, x i^d i = q^(D - ∑ i, e i*d i) * ∏ i, (q^e i*x i)^d i := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hD]
/-- 逐项证(p:ℤ)^n整除eval z P -/
private theorem powDvdEval3 {ι:Type} [Finite ι] (n q p:ℕ) (hp:p.Prime)
    (hpq: ¬ (p:ℤ) ∣ q) (y z:ι → ℤ) (e:ι → ℕ) (P:MvPolynomial ι ℤ)
    (hP:aeval (fun l => (y l:ℚ)/(q:ℚ)^e l) P = 0)
    (hz: ∀ l, (q:ℤ)^e l*z l ≡ y l [ZMOD (p:ℤ)^n]):(p:ℤ)^n ∣ eval z P := by
  have := Fintype.ofFinite ι
  have hq0Aux:(q:ℚ) ≠ 0 := by
    exact_mod_cast fun h:q = 0 => hpq (by simp [h])
  set D:ℕ := P.support.sup fun d => ∑ i, e i*d i
  have hD: ∀ d ∈ P.support, ∑ i, e i*d i ≤ D :=
    fun d hd => Finset.le_sup (f := fun d:ι →₀ ℕ => ∑ i, e i*d i) hd
  set N:ℤ := ∑ d ∈ P.support, P.coeff d*((q:ℤ)^(D - ∑ i, e i*d i) * ∏ i, y i^d i)
    with hN
  have inlInr:N = 0 := by
    have h:(N:ℚ) = (q:ℚ)^D*aeval (fun l => (y l:ℚ)/(q:ℚ)^e l) P := by
      rw [aeval_def, eval₂_eq', Finset.mul_sum, hN]
      push_cast
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [algebraMap_int_eq, eq_intCast, mul_left_comm ((q:ℚ)^D),
        prodEqSum4 (q:ℚ) e d _ D (hD d hd)]
      simp only [mul_div_cancel₀ _ (pow_ne_zero _ hq0Aux)]
    have h0:(N:ℚ) = 0 := by rw [h, hP, mul_zero]
    exact_mod_cast h0
  have hcong:(q:ℤ)^D*eval z P ≡ N [ZMOD (p:ℤ)^n] := by
    rw [eval_eq', Finset.mul_sum, hN]
    refine Int.ModEq.sum fun d hd => ?_
    rw [mul_left_comm ((q:ℤ)^D), prodEqSum4 (q:ℤ) e d z D (hD d hd)]
    exact ((Int.ModEq.prod fun i _ => (hz i).pow (d i)).mul_left _).mul_left _
  have hcop:IsCoprime ((p:ℤ)^n) ((q:ℤ)^D) := by
    refine IsCoprime.pow ?_
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => hpq (Int.natCast_dvd_natCast.mpr h)
  rw [inlInr] at hcong
  exact hcop.dvd_of_dvd_mul_left (Int.modEq_zero_iff_dvd.mp hcong)
/-- 由ptsAux4推得aevalDvd -/
theorem aevalDvd :
    ∀ (ι κ φ:Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k:ℕ) (pl:ℕ → φ → ι)
      (w:ℕ → φ → ℤ) (y:ι → ℤ) (e:ι → ℕ) (ρ:κ → MvPolynomial ι ℤ)
      (q p:ℕ) (z:ι → ℤ),
      p.Prime → ¬ (p:ℤ) ∣ q →
      (∀ i, aeval (fun l => (y l:ℚ)/(q:ℚ)^e l) (ρ i) = 0) →
      (∀ j < s, ∀ f, y (pl j f) = w j f) →
      ZMODH q ((p:ℤ)^n) y e z →
      (∀ v, ZMODH q ((p:ℤ)^n) (ptsAux4 (s := s) (k := k) n y w ρ pl v)
          (ptsAux5 (s := s) (k := k) n e pl v)
          (evalDep (s := s) (k := k) n z ρ (fun j f => X (pl j f)) v)) ∧
        ∀ c, (p:ℤ)^n ∣ eval z (ρ c) := by
  intro ι κ φ _ _ _ n s k pl w y e ρ q p z hp hpq hρ hw hz
  refine ⟨fun v => ?_, fun c => powDvdEval3 n q p hp hpq y z e (ρ c) (hρ c) hz⟩
  intro l
  rcases v with _ | i | ⟨i, g⟩
  · simp [ptsAux4, ptsAux5, evalDep]
  · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hz m
    · simp [ptsAux4, ptsAux5, evalDep]
    · simp only [ptsAux4, ptsAux5, evalDep, eval_X]
      rw [← hw j j.isLt f]
      exact hz _
    · simp only [ptsAux4, ptsAux5, evalDep]
      split_ifs
      · exact hz m
      · simp
    · simp [ptsAux4, ptsAux5, evalDep]
  · simp only [ptsAux4, ptsAux5, pow_zero, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _ <;> simp [evalDep]
end ExpBd.GcdEqZeroIffDvd
end
end

/- P.M69435 -/
section
noncomputable section
namespace ExpBd.IntegerRed
open APF Arithmetic Arithmetic.E APF.PPM.WCP MvPolynomial
variable {ι φ:Type} {s:ℕ}
section general
variable {p:ℕ} [Fact p.Prime]
/-- 逐点证z换成w不改变ev -/
private theorem coeffVecGt {ι K S:Type} [CommRing K] [CommRing S] [Algebra K S]
    {n:ℕ} {z w:Pt p ι S} (h: ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P:psIdl K (fun _:ι => n)):ev K (fun _:ι => n) z P = ev K (fun _:ι => n) w P := by
  unfold ev
  congr 2
  funext v
  simpa [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)
/-- 化简核对ev的等式 -/
private theorem depE18 {ι ι' K:Type} [CommRing K] {dep:ι → ℕ} {natural37:ι' → ℕ}
    (z:Pt p ι' K) (R:Pt p ι (psIdl K natural37)) (P:psIdl K dep) :
    ev K natural37 z (ev K dep R P) = ev K dep (Pt.map (ev K natural37 z).toRingHom R) P := by
  change (ev K natural37 z).comp (aeval fun v:inrE dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, Pt.map, WittVector.map_coeff]
  rfl
end general
section scale
variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K]
/-- 取整点中的积 -/
private def weierstrassAff3 (n k:ℕ) (τ:ι → ℝ) (c:K) (x:Pt p (ExpCarrier3 ι φ s) K) :
    Pt p (ExpCarrier3 ι φ s) K :=
  fun v => WittVector.teichmuller p (c⁻¹^inlInr45 n k τ v)*x v
/-- 用幂律，把系数化为积 -/
private theorem coeffEqInlInr (n k:ℕ) (τ:ι → ℝ) (c:K) (x:Pt p (ExpCarrier3 ι φ s) K)
    (v:ExpCarrier3 ι φ s) (j:ℕ) :
    (weierstrassAff3 n k τ c x v).coeff j = c⁻¹^(inlInr45 n k τ v*p^j)*(x v).coeff j := by
  rw [weierstrassAff3, WVD.wittEqCoeff, ← pow_mul]
/-- 环化简，将ev化为积 -/
private theorem monomialEqProd4 {n:ℕ} (k:ℕ) (τ:ι → ℝ) (c:K)
    (x:Pt p (ExpCarrier3 ι φ s) K) (b:ProjH (fun _:ExpCarrier3 ι φ s => n)) (r:K) :
    ev K _ (weierstrassAff3 n k τ c x) (monomial b r) =
      c⁻¹^prodA p n k τ b*ev K _ x (monomial b r) := by
  simp only [ev, aeval_monomial, coeffEqInlInr, mul_pow, Finsupp.prod_mul]
  have hw:(b.prod fun v e => (c⁻¹^(inlInr45 n k τ v.1.1*p^v.1.2))^e) =
      c⁻¹^prodA p n k τ b := by
    simp only [prodA, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, smul_eq_mul,
      ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hw]
  ring
/-- 逐项，将ev化为积 -/
private theorem suppMonomial35 {n:ℕ} (hn:0 < n) (k:ℕ) (τ:ι → ℝ) (N:ℕ)
    (c:K) (x:Pt p (ExpCarrier3 ι φ s) K) (F:psIdl K (fun _:ExpCarrier3 ι φ s => n))
    (hF: ∀ a ∈ F.support, prodA p n k τ a ≤ N) :
    ev K _ (weierstrassAff3 n k τ c x) (suppMonomial25 p K n k hn τ N F) =
      c⁻¹^N*ev K _ x (suppMonomial25 p K n k hn τ N F) := by
  rw [suppMonomial25, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hw:prodA p n k τ (a+Finsupp.single (inlInr27 n hn) (N -
      prodA p n k τ a)) = N := by
    rw [prodA, map_add, ← prodA, Finsupp.weight_single, smul_eq_mul]
    change _+_*(1*p^0) = N
    rw [pow_zero, mul_one, mul_one, Nat.add_sub_cancel' (hF a ha)]
  rw [monomialEqProd4, hw]
omit [Fact p.Prime] in
/-- 逐项，比较ev第4个输入 -/
private theorem suppMonomialE32 {n:ℕ} (hn:0 < n) (k:ℕ) (τ:ι → ℝ) (N:ℕ)
    (x:Pt p (ExpCarrier3 ι φ s) K) (hx:(x inrInl7).coeff 0 = 1)
    (F:psIdl K (fun _:ExpCarrier3 ι φ s => n)) :
    ev K _ x (suppMonomial25 p K n k hn τ N F) = ev K _ x F := by
  conv_rhs => rw [F.as_sum]
  rw [suppMonomial25, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_one (F.coeff a), ← monomial_mul_monomial, map_mul, mul_one]
  simp only [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_single_index, pow_zero]
  change _*(x inrInl7).coeff 0^_ = _
  rw [hx, one_pow, mul_one]
end scale
section surjectiveEqCoeff
variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K] [CharP K p]
/-- 用外延性合并和与幂的条件 -/
private theorem wittTruncate4 {n:ℕ} (x:Pt p (ExpCarrier3 ι φ s) K)
    (hx:(x inrInl7).coeff 0 = 1) :
    1+WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (wittVec53 (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x inrInl7) ∧
      WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (wittVec53 (ι := ι) (φ := φ) (s := s) p K n))^n = 0 := by
  set y:WittVector p K :=
    WittVector.mk p fun j => if j+1 < n then (x inrInl7).coeff (j+1) else 0 with hy
  have hV:WittVector.map (ev K _ x).toRingHom (wittVec53 (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext (_ | j)
    · simp [wittVec53, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.map_coeff, WittVector.verschiebung_coeff_succ]
      by_cases h:j+1 < n
      · simp only [wittVec53, hy, WittVector.coeff_mk, Nat.succ_pos, h, and_self, ↓reduceDIte,
          ↓reduceIte]
        exact aeval_X _ _
      · simp [wittVec53, hy, h]
  refine ⟨?_, by rw [hV, ← map_pow, wittEqZero3]⟩
  rw [hV, ← map_one (WittVector.truncate n), ← map_add]
  refine TruncatedWittVector.ext fun i => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
  · rcases i with ⟨_ | i, hi⟩
    · simp [WittVector.verschiebung_coeff_zero, hx]
    · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
  · rintro (_ | j)
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))
/-- 使维特映射与积相等 -/
private theorem wittGtInl {n:ℕ} (k:ℕ) (τ:ι → ℝ)
    (x:Pt p (ExpCarrier3 ι φ s) K) (hx:(x inrInl7).coeff 0 = 1) (l:ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (aevalId p (fun _:ExpCarrier3 ι φ s => n) K (Sum.inl l) *
          wittVec48 (ι := ι) (φ := φ) (s := s) p K n (explBds20 n k τ l))) =
      WittVector.truncate n (x (Sum.inl l))*b ∧
      WittVector.truncate n (x inrInl7)^explBds20 n k τ l*b = 1 := by
  obtain ⟨h1, hmn⟩ := wittTruncate4 (n := n) x hx
  refine ⟨_, ?_, h1 ▸ rangeEqOne hmn _⟩
  rw [map_mul, map_mul]
  congr 1
  · refine TruncatedWittVector.ext fun i => ?_
    simp only [WittVector.coeff_truncate, WittVector.map_coeff, aevalId,
      i.2, ↓reduceDIte]
    exact aeval_X _ _
  · simp only [wittVec48, map_sum, map_mul, map_intCast, map_pow]
end surjectiveEqCoeff
/-- 逐项得prodA p n k τ a≤p^(n-1)*E -/
private theorem prodLePow15 {p:ℕ} [Fact p.Prime] {n:ℕ} (hn:0 < n) (k:ℕ)
    (τ:ι → ℝ) (E:ℕ) (a:ProjH (fun _:ExpCarrier3 ι φ s => n))
    (h:idlEqP p (lexA n k τ) a ≤ E):prodA p n k τ a ≤ p^(n-1)*E := by
  have hp:(p:ℝ) ≠ 0 := mod_cast (Fact.out:p.Prime).ne_zero
  have key:(prodA p n k τ a:ℝ) = (p:ℝ)^(n-1)*idlEqP p (lexA n k τ) a := by
    simp only [prodA, idlEqP, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    obtain ⟨⟨l | _ | _, j⟩, hj⟩ := v <;>
    · simp only [lexA, inlInr45, natBd]
      rw [show (p:ℝ)^n = p^(n-1)*p by rw [← pow_succ, Nat.sub_add_cancel hn]]
      field_simp
      push_cast
      ring
  exact_mod_cast key ▸ mul_le_mul_of_nonneg_left h (by positivity)
/-- 化简证环化简证ev为零 -/
theorem sfSmDep2 {n:ℕ} (k:ℕ) (hn:0 < n) (J:ℝ) (z:ι → ℤ)
    (u:ℕ → φ → MvPolynomial ι ℤ) (τ:ι → ℝ) {q p:ℕ} [Fact p.Prime] (_hpq: ¬ (p:ℤ) ∣ q)
    (E:ℕ) {P:psIdl (ResGeo.PFC p) (fun _:ι => n)}
    (hP:mvP50 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ P ∈
      smDep p _ (ResGeo.PFC p) (lexA (s := s) n k τ) E)
    {z':ExpCarrier3 ι φ s → ℤ}
    (hz':ZMODH q ((p:ℤ)^n) (inlInr43 n k q J z u) (inlLog n k q J τ z u) z')
    (h0:ev (ResGeo.PFC p) _ (wittVec2 p (ResGeo.PFC p) z')
      (suppMonomial18 (s := s) p (ResGeo.PFC p) n k hn τ E (mvP50 (s := s) p
        (ResGeo.PFC p) n k τ P)) = 0) :
    ev (ResGeo.PFC p) _ (wittVec2 p (ResGeo.PFC p) z) P = 0 := by
  set K := ResGeo.PFC p
  set I := log61 n k q J
  have ht:(q:ℤ)^I*z' inrInl7 ≡ 1 [ZMOD (p:ℤ)^n] := hz' inrInl7
  set c:K := (z' inrInl7:K)
  have hc:c ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff K p]
    intro hpz
    have h1:(p:ℤ) ∣ 1 := by
      simpa using dvd_add ((dvd_pow_self (p:ℤ) hn.ne').trans ht.dvd)
        (dvd_mul_of_dvd_right hpz ((q:ℤ)^I))
    exact (Fact.out:p.Prime).not_dvd_one (mod_cast h1)
  set x := wittVec2 p K z'
  set x' := weierstrassAff3 n k τ c x
  have hx':(x' inrInl7).coeff 0 = 1 := by
    have hx0:(x inrInl7).coeff 0 = c :=
      map_intCast (WittVector.constantCoeff (p := p) (R := K)) (z' inrInl7)
    rw [coeffEqInlInr, hx0]
    simp [inlInr45, inrInl7, hc]
  have hF0:ev K _ x' (mvP50 (s := s) (φ := φ) p K n k τ P) = 0 := by
    rw [← suppMonomialE32 hn k τ (p^(n-1)*E) x' hx',
      suppMonomial35 hn k τ _ c x (mvP50 p K n k τ P) fun a ha =>
        prodLePow15 hn k τ E a ((Finsupp.mem_supported K _).mp hP ha)]
    exact mul_eq_zero_of_right _ h0
  rw [mvP50, depE18, coeffVecGt (w := wittVec2 p K z) ?_ P] at hF0
  · exact hF0
  intro l
  obtain ⟨b, hb1, hb2⟩ := wittGtInl k τ x' hx' l
  have hmodAux:z' (Sum.inl l) ≡ z l*z' inrInl7^explBds20 n k τ l [ZMOD (p:ℤ)^n] := by
    have h1:(q:ℤ)^(I*explBds20 n k τ l)*z' (Sum.inl l) ≡ z l [ZMOD (p:ℤ)^n] :=
      hz' (Sum.inl l)
    calc z' (Sum.inl l) = z' (Sum.inl l)*1^explBds20 n k τ l := by ring
      _ ≡ z' (Sum.inl l)*((q:ℤ)^I*z' inrInl7)^explBds20 n k   τ l [ZMOD _] :=
        ((ht.pow _).mul_left _).symm
      _ = (q:ℤ)^(I*explBds20 n k τ l)*z' (Sum.inl l) *
          z' inrInl7^explBds20 n k τ l := by ring
      _ ≡ z l*z' inrInl7^explBds20 n k τ l [ZMOD _] := h1.mul_right _
  have hxl:WittVector.truncate n (x' (Sum.inl l)) =
      WittVector.truncate n (z l:WittVector p K) *
        WittVector.truncate n (x' inrInl7)^explBds20 n k τ l := by
    change WittVector.truncate n (WittVector.teichmuller p (c⁻¹^explBds20 n k τ l) *
        (z' (Sum.inl l):WittVector p K)) = WittVector.truncate n (z l:WittVector p K) *
      WittVector.truncate n (WittVector.teichmuller p (c⁻¹^1) *
        (z' inrInl7:WittVector p K))^explBds20 n k τ l
    rw [map_mul, map_mul, wittVec37 n hmodAux, Int.cast_mul, Int.cast_pow, map_mul,
      pow_one]
    simp only [map_pow]
    ring
  change WittVector.truncate n (WittVector.map _ (_*_)) = _
  rw [hb1, hxl, mul_assoc, hb2, mul_one]
  rfl
end ExpBd.IntegerRed
end
end

/- P.M43231 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.AtomDep2
open Arithmetic Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
variable [CardAbs]
section chain
variable {ι κ φ:Type} {n s k:ℕ}
omit [CardAbs] in
/-- 按定义，将null化为并 -/
private theorem null2 (p:ℕ) [Fact p.Prime] (r:Pt p κ (psIdl (ResGeo.PFC p) fun _:ι =>
    n)) (τ:ι → ℝ)
    (γ:ℕ → ℝ) (U:ℕ → φ → psIdl (ResGeo.PFC p) fun _:ι => n) (j:ℕ) :
    null p (ResGeo.PFC p) n k r τ γ U (j+1) = null p
        (ResGeo.PFC p) n k r τ γ U j ⊔ DepZM.smSF20 p n k r τ γ U j :=
  rfl
omit [CardAbs] in
/-- 选取i满足不等条件 -/
theorem nullNeSF (p:ℕ) [Fact p.Prime] (r:Pt p κ (psIdl (ResGeo.PFC p) fun _:ι =>
    n)) (τ:ι → ℝ)
    (γ:ℕ → ℝ) (U:ℕ → φ → psIdl (ResGeo.PFC p) fun _:ι => n) (w:Pt p ι (ResGeo.PFC p)) :
    ∀ (j:ℕ) (F:psIdl (ResGeo.PFC p) fun _:ι => n), F ∈ null p (ResGeo.PFC p) n k r τ γ U j →
      ev (ResGeo.PFC p) (fun _:ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ DepZM.smSF20 p n k r τ γ U i, ev (ResGeo.PFC p) (fun _:ι => n) w G ≠ 0
  | 0, F, hF, hNeA => by
    have h0:F = 0 := (Submodule.mem_bot _).1 hF
    exact (hNeA (by rw [h0, map_zero])).elim
  | j+1, F, hF, hNeA => by
    rw [null2] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases hb0Aux:ev (ResGeo.PFC p) (fun _:ι => n) w b = 0
    · have ha0:ev (ResGeo.PFC p) (fun _:ι => n) w a ≠ 0 := by
        intro h; exact hNeA (by rw [map_add, h, hb0Aux, add_zero])
      obtain ⟨i, hi, G, hG, hG0Aux⟩ := nullNeSF p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, hG0Aux⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, hb0Aux⟩
omit [CardAbs] in
/-- 逐点核对ev的等式 -/
theorem sfVec (p:ℕ) [Fact p.Prime] (y:DepZM.PrSet ι κ φ s → ℤ) (z:ι → ℤ)
    (h: ∀ m, y (.inl m) ≡ z m [ZMOD (p:ℤ)^n]) (F:psIdl (ResGeo.PFC p) fun _:ι => n) :
    ev (ResGeo.PFC p) (DepZM.depth3 ι κ φ n s) (wittVec2 p (ResGeo.PFC p) y)
        (DepZM.sf20 (κ := κ) (φ := φ) (s :=
        s) p n F) =
      ev (ResGeo.PFC p) (fun _:ι => n) (wittVec2 p (ResGeo.PFC p) z) F := by
  unfold DepZM.sf20 ev
  rw [MvPolynomial.aeval_rename]
  congr 1
  congr 1
  funext v
  have ht := wittVecE5 (p := p) (S := ResGeo.PFC p) (ι := Unit) (z := fun _ => y (.inl v.1.1))
    (z' := fun _ => z v.1.1) (l := ()) (n := n) (h v.1.1)
  exact DepVec.wittIffCoeff.1 ht v.1.2 v.2
end chain
section constants
omit [CardAbs] in
/-- 分类得0≤DepZM.explBds23 k s j -/
private theorem valNonneg52 (k s j:ℕ):0 ≤ DepZM.explBds23 k s j := by
  unfold DepZM.explBds23 DepZM.expBd28 DepZM.explBds16
  split_ifs
  · exact le_rfl
  · positivity
omit [CardAbs] in
/-- 用explBds36控制DepZM.explBds12 -/
theorem midFldBd3 {k s:ℕ} (hθ:0 < DepZM.explBds12 k s) (j:ℕ):DepZM.explBds12 k s ≤
    DepZM.explBds36 k s j := by
  unfold DepZM.explBds36
  have:(0:ℝ) ≤ ((s-j:ℕ):ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)
omit [CardAbs] in
/-- 用DepZM.iocA控制DepZM.explBds12 -/
theorem midFldBd2 (k s j:ℕ):DepZM.explBds12 k s ≤ DepZM.iocA k s j := by
  unfold DepZM.iocA
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => valNonneg52 k s i))
  unfold DepZM.expBd28; positivity
end constants
section count
variable {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k:ℕ}
omit [CardAbs] in
/-- 分类传递R条件 -/
theorem rDep {ι:Type} [DecidableEq ι] (p:ℕ) [Fact p.Prime] (dep:ι → ℕ) {K:Type}
    [CommRing K]
    {θ N μ:ℝ} (T:Finset ι) (hN:0 ≤ N) (hμ:θ ≤ μ) {R:psIdl K dep} (hR:R ∈ smDep6 p dep K 1
        (θ*N)) :
    R ∈ smDep p dep K (valLtOne2 T) (μ*N) ∧ R ∈ smDep p dep K 1 (μ*N) := by
  have hMulEqMulLeMulOfNonnegRight_4:θ*N ≤ μ*N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [depIffSupp]
    intro a ha
    have h1:idlEqP p (valLtOne2 T) a ≤ idlEqP p 1 a :=
      suppLeSumLe (fun l => by unfold valLtOne2; split_ifs <;> simp) a
    linarith [(depIffSupp4.1 hR) a ha]
  · rw [depIffSupp]
    intro a ha
    linarith [(depIffSupp4.1 hR) a ha]
end count
end ExpBd.AtomDep2
end
end

/- P.M01936 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul APF.ResGeo.MvPCases RMA
open Arithmetic.Reg (srA sumEv)
namespace SrAr4
/-- 验证幂满足LocU -/
theorem powBd172 {p:ℕ} [Fact p.Prime] [NeZero p] {s:Sc} {n j:ℕ} (hj:j ≤ n) {E:MSS → ZMod (p^n)}
    {V:MSS → ℤ} (h:FilterPrimesPrimes s E V) :
    LocU (lowDigits p j ∘ E) ∧ eventProb (fun ω => (lowDigits p j ∘ E) ω ≠ sm2 (p^j) V ω) ≤ s.J⁻¹^4 := by
  refine ⟨h.1.comp (polyMod hj), (AbsLeEqCard.mesSmLe fun ω hNeA heq => hNeA ?_).trans h.2⟩
  simp only [Function.comp_apply, lowDigits, sm2] at heq ⊢
  rw [heq, ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow p hj)]
end SrAr4
set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- 选取u满足IsRat -/
theorem arLeRfl3 (res18:SrSm) (res19:SrBMemH)
    (res21:SmIndep2) (res24:PrNeZero35):SrAr4 := by
  intro K A d C n a s _ _ _ 𝒮 Δ k j Q _ Z x v R B ς e δ b Y hA hs hk1Aux _ hj hQ hvAux hR hB hsrc hY hper
  have ok := hs.ok
  have hL:Arithmetic.Reg.toAffPt2 s := Arithmetic.Reg.iffIffSr.1 Arithmetic.Reg.subIff6 s ok
  obtain ⟨C₁, rfl, prodMulDistribHprod⟩ := Arithmetic.Reg.dLeIsRat (C₀ := 10) hA le_rfl 2 (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, rfl, hproj⟩ := Arithmetic.Reg.bLeIsRat (n := n) (C₀ := 10) hA le_rfl 3
    (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  have hcop := Arithmetic.Reg.iffIffSr.1
    (Arithmetic.Reg.isRelBind (n := n) (C₀ := 10) hA le_rfl 3 (Arithmetic.Reg.mvP3 (by intro _ _; omega))) s ok
  rw [Arithmetic.Reg.iffIffSr] at prodMulDistribHprod hproj
  have eqv55: ∀ p, Eqv ((Y p).up n) := fun p g E hE => (hY p).1 g _ (hE.comp (polyMod hj))
  have hJ2:s.J ≤ s.J^2 := le_self_pow₀ (hL.logBd2.trans hL.J) two_ne_zero
  have hLamEqDivEqMulInv:s.lam^138 ≤ s.J := (hL.derivle (by have := K.hBeBound; omega)).trans ok.2.2.1
  have h3:R+s.lam*sumEv s^2+2 ≤ s.lam^3 := by
    linarith [hL.lamBd10, hL.lamBd7 (show 2 < 3 by omega), hL.oneLeLam 2]
  have hti:s.tiA 3 ≤ s.tiA 1 := hL.powLeLeOneInvPosLe2 (by omega)
  have hToNNRealEqBy_4 := hL.oneBd14 3
  have key: ∀ V, MatPosBits s n 10 V → (∀ ω, |(V ω:ℝ)| ≤ s.logLeRk2 n 10 k) →
      ∃ u, IsRat d u (R+s.lam*sumEv s^2+2) (B+s.lam^138) ∧
        Arithmetic.Reg.RedFun 𝒮 (ς+2*s.tiA 1) (e+δ+4) u (fun p => (Y p).up n) V := by
    intro V elimSym_2 hV
    rcases isEmpty_or_nonempty (sm12 10 s.J) with hP | ⟨⟨p₀⟩⟩
    · exact ⟨v, hvAux.mono (by nlinarith [mul_nonneg hL.lamStrictBd.le (sq_nonneg (sumEv s))]) (by linarith [hL.oneLeLam 138]),
        EvalGtNcard.mono hper (by linarith [hL.valPos21 1]) fun p => isEmptyElim p⟩
    have hZImpl := (hsrc p₀).loc
    obtain ⟨g, -, hind⟩ := res21 (T := fun _:MSS => ()) (AbsLeEqCard.indepGt hZImpl).symm elimSym_2.1
    set V' := moveVar g V
    have hIndep27:Indep V' Z := AbsLeEqCard.indep3 hind fun _ _ e => congrArg Prod.fst e
    have hLoc20:Loc V' := elimSym_2.1.locA g
    have hW:LocU (mvPPoly2 (x ∘ Z) V') := indepEquiv (hsrc p₀).valE2 (AbsLeEqCard.indep3 hIndep27.symm fun _ _ e => congrArg x e)
    have finsuppSingle_53:Arithmetic.Reg.MatDer s Q := by
      have hPowEqLeTrans_16 := (res19 hs).2.2.2.2.2.2.2
      have hAevalGtElim:(0:ℝ) < Q := by exact_mod_cast NeZero.pos Q
      have diffExp:Real.log Q ≤ Real.log (size n s 0) := Real.log_le_log hAevalGtElim (by exact_mod_cast hQ)
      have hAlgNeZero:0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
      have hn:(1:ℝ) ≤ n := by exact_mod_cast hs.order
      unfold Arithmetic.Reg.MatDer
      nlinarith
    obtain ⟨v₁, hv₁, -, hZMod2⟩ := prodMulDistribHprod s ok _ v R B hW finsuppSingle_53 hvAux (by linarith [hL.oneLeLam 2]) hB
    rw [show 3*2+11 = 17 from rfl] at hv₁
    obtain ⟨w, hw, -, hZModE⟩ := hproj s ok 𝒮 V' v₁ _ _ (fun p => (APF.RMA.box (b p) (s.lamE • entF (𝒮 p).W (mvPPoly2 (x ∘ Z) V')))) hLoc20 hv₁
      (by linarith) (by linarith [hL.derivle (show 17 ≤ 138 by omega)])
    rw [show 30*3+47 = 137 from rfl] at hw
    have lift:Arithmetic.Reg.RedFun 𝒮 (ς+2*s.tiA 1) (e+δ+4) w (fun p => (Y p).up n) V' := by
      refine EvalGtNcard.mono ((hper.depGt hZMod2).depGt hZModE) (by linarith) ?_
      rintro p ⟨⟨⟨hpe, hpd⟩, hp₁⟩, hp₂⟩ E hE
      obtain ⟨squarefree10, hMaxEqBy⟩ := SrAr4.powBd172 hj hE
      have opTgt := res24 ((res18 hs) p).1 hj (hsrc p) (hY p) hpd V' hIndep27
        (fun ω => by have := hV (g.1.symm ω); simp only [V', moveVar, Function.comp_apply]; linarith) _ squarefree10 hMaxEqBy
      have hMvPEqK:(𝒮 p).evalEqZero2 (APF.RMA.box (b p) (s.lamE • entF (𝒮 p).W (mvPPoly2 (x ∘ Z) V'))) =
          (APF.RMA.box ((𝒮 p).evalEqZero2 (b p)) (s.lamE • entF (A.res p.1) (mvPPoly2 (x ∘ Z) V'))) := by
        rw [DenseD.coneMatEq, DenseD.isoEqEq, DenseD.rangeStepEq _ hW.1]
      rw [hMvPEqK] at hp₂
      have hb := distBd (A.reduceFil p.1 v) (s.lamE • entF (A.res p.1) (mvPPoly2 (x ∘ Z) V')) ((𝒮 p).evalEqZero2 (b p))
        (s.lamE • entF (A.res p.1) (mvPPoly2 (x ∘ Z) V'))
      rw [dist_self] at hb
      rw [← (𝒮 p).dist8] at opTgt
      have := dist_triangle (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (eqvIndep Z x (b p) s.lamE V')) ((𝒮 p).evalEqZero2 ((Y p).up n E))
      have := dist_triangle (A.reduceFil p.1 v₁) (APF.RMA.box (A.reduceFil p.1 v) (s.lamE • entF (A.res p.1) (mvPPoly2 (x ∘ Z) V')))
        (APF.RMA.box ((𝒮 p).evalEqZero2 (b p)) (s.lamE • entF (A.res p.1) (mvPPoly2 (x ∘ Z) V')))
      change dist _ ((𝒮 p).evalEqZero2 (eqvIndep Z x (b p) s.lamE V')) ≤ _ at hp₂
      change dist _ ((𝒮 p).evalEqZero2 ((Y p) (lowDigits p.1 j ∘ E))) ≤ _ at opTgt
      change dist _ ((𝒮 p).evalEqZero2 ((Y p) (lowDigits p.1 j ∘ E))) ≤ _
      linarith
    refine ⟨g⁻¹ • w, (hw.g hA g⁻¹).mono (by linarith) ?_, ?_⟩
    · linarith [hL.lamBd8 (show 17 < 138 by omega) (show 137 < 138 by omega)]
    · have back:moveVar g⁻¹ V' = V := funext fun ω => congrArg V (g.1.symm_apply_apply ω)
      simpa only [back] using lift.g eqv55 hLoc20 g⁻¹
  refine ⟨?_, key⟩
  have:NeZero (s.logLeRk2 n 10 k) := ⟨by have := s.leLeftLamLe n 10 k; omega⟩
  have elimSym_2 := (Arithmetic.Reg.iffIffSr.1 (Arithmetic.Reg.coordBd (C₀ := 10) n le_rfl)) s ok k 0 hk1Aux
  obtain ⟨u, hu, lift⟩ := key _ elimSym_2 fun ω => by
    have := ZMod.val_lt (coordVar (s.logLeRk2 n 10 k) 0 ω)
    rw [lieLeNorm, abs_of_nonneg (by positivity)]
    exact_mod_cast this.le
  choose E₀ dist12 using Arithmetic.Reg.iffIffSr.1 Arithmetic.Reg.arSubIff6 s ok elimSym_2
  have isRelBind := hcop 𝒮 u _ _ (fun p => (Y p).up n (E₀ p)) hu h3 (by linarith)
  refine (lift.depGt isRelBind).mono (by linarith) fun p hp E hE => ?_
  obtain ⟨squarefree10, -⟩ := SrAr4.powBd172 hj (dist12 p)
  obtain ⟨g, rfl⟩ := conj' squarefree10.1 hE.1 fun c => (squarefree10.2 c).trans (hE.2 c).symm
  rw [← (hY p).1 g _ squarefree10, (polyIffE g _).1]
  have := hp.1 _ (dist12 p)
  have := hp.2
  linarith
end Arithmetic.E.DnsEstimates
end
end
