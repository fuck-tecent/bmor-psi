import Conjectures.Goldbach.Ogp14SecondUnion14.Cusp

open OAI.NumberTheory.Transcendence Arith Local WeierstrassCurve Affine FiniteLevel ArtinTwo
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {prime : Nat.Primes}

structure Zoom (prime : Nat.Primes) where
  ratio : (Qpbar prime.val)ˣ
  low : ‖ratio.val‖ < 1

namespace Zoom

variable (zoom : Zoom prime) (emb : EmbP prime)

def changeVars : VariableChange (Qpbar prime.val) := ⟨zoom.ratio⁻¹,0,0,0⟩

abbrev zoomCurve := zoom.changeVars • locCurve emb

def ratioInt : locIntegers prime := ⟨zoom.ratio.val,
  ((locVal prime).mem_valuationSubring_iff _).mpr (NNReal.coe_le_coe.mp zoom.low.le)⟩

def baseModel : WeierstrassCurve (locIntegers prime) :=
  ⟨0,0,zoom.ratioInt ^ 3,zoom.ratioInt ^ 4 * (-1387),zoom.ratioInt ^ 6 * 68046⟩

lemma base_eq : zoom.baseModel.baseChange (Qpbar prime.val) = zoom.zoomCurve emb := by
  have numeral (num : ℕ) [num.AtLeastTwo] : ((ofNat(num) : locIntegers prime) : Qpbar prime.val) = ofNat(num) :=
    map_ofNat (locIntegers prime).subtype num
  rw [zoomCurve,variableChange_def]
  simp [baseModel,changeVars,locCurve,geometric,curve,model,toAffine,WeierstrassCurve.baseChange,
    WeierstrassCurve.map,map_ofNat,numeral,ratioInt]

instance integral : WeierstrassCurve.IsIntegral (locVal prime).valuationSubring (zoom.zoomCurve emb) :=
  ⟨zoom.baseModel,(zoom.base_eq emb).symm⟩

abbrev special := (integralModel (locVal prime).valuationSubring (zoom.zoomCurve emb)).map
  (IsLocalRing.residue (locIntegers prime))

lemma cusp : Cusp (zoom.special emb) := by
  have zero : IsLocalRing.residue (locIntegers prime) zoom.ratioInt = 0 := (small_residue _).mpr zoom.low
  let _ : WeierstrassCurve.IsIntegral (locIntegers prime) (zoom.zoomCurve emb) := zoom.integral emb
  unfold special
  erw [integralModel_eq_of_baseChange_eq (zoom.base_eq emb)]
  change Cusp (zoom.baseModel.map (IsLocalRing.residue (locIntegers prime)))
  simp [Cusp,baseModel,WeierstrassCurve.map,zero]

def move : geometric.Point →+ (zoom.zoomCurve emb).toAffine.Point :=
  (Point.addEquivVariableChange (locCurve emb) zoom.changeVars).symm.toAddMonoidHom.comp (locMap emb)

lemma move_some {absc ord : qbar} (good : geometric.Nonsingular absc ord) :
    ∃ valid : (zoom.zoomCurve emb).toAffine.Nonsingular (zoom.ratio.val ^ 2 * emb absc)
        (zoom.ratio.val ^ 3 * emb ord),
      zoom.move emb (Point.some absc ord good) = Point.some _ _ valid := by
  change ∃ valid : (zoom.zoomCurve emb).toAffine.Nonsingular _ _,
    (Point.equivVariableChange (locCurve emb) zoom.changeVars).symm
      (Point.mapAlong emb emb.injective (Point.some absc ord good)) = Point.some _ _ valid
  rw [Point.mapAlong_some,Point.equivVariableChange_symm_some]
  have helper {first second left right : Qpbar prime.val}
      (proof : (zoom.zoomCurve emb).toAffine.Nonsingular first second) (hx : first = left) (hy : second = right) :
      ∃ valid : (zoom.zoomCurve emb).toAffine.Nonsingular left right, Point.some first second proof = Point.some _ _ valid := by
    subst left right
    exact ⟨proof,rfl⟩
  apply helper <;> simp [VariableChange.inv_def,changeVars]

abbrev smoothPts := (zoom.zoomCurve emb).toAffine.nonsingularReduction (locVal prime)

def specialize : zoom.smoothPts emb →+ ResP prime :=
  (cuspMap (zoom.cusp emb)).comp ((zoom.zoomCurve emb).toAffine.nonsingularReductionHom (locVal prime))

lemma special_some {absc ord : Qpbar prime.val} (good : (zoom.zoomCurve emb).toAffine.Nonsingular absc ord)
    (hx : ‖absc‖ ≤ 1) (mem : Point.some absc ord good ∈ zoom.smoothPts emb) :
    ∃ left right : locIntegers prime, left.val = absc ∧ right.val = ord ∧
      IsLocalRing.residue (locIntegers prime) left ≠ 0 ∧ IsLocalRing.residue (locIntegers prime) right ≠ 0 ∧
      zoom.specialize emb ⟨_,mem⟩ = IsLocalRing.residue (locIntegers prime) left /
        IsLocalRing.residue (locIntegers prime) right := by
  have bound : locVal prime absc ≤ 1 := NNReal.coe_le_coe.mp hx
  have red := (some_mem_nonsingularReduction_iff (locVal prime) good bound).mp mem
  obtain ⟨_,lx,ly⟩ := cusp_coords (zoom.cusp emb) red
  refine ⟨_,_,rfl,rfl,lx,ly,?_⟩
  exact congrArg (cuspMap (zoom.cusp emb)) (nonsingularReductionHom_some_of_valuation_le_one _ good bound red)

lemma unit_smooth {absc ord : Qpbar prime.val} (good : (zoom.zoomCurve emb).toAffine.Nonsingular absc ord)
    (hx : ‖absc‖ = 1) (hy : ‖ord‖ = 1) : Point.some absc ord good ∈ zoom.smoothPts emb := by
  have bound : locVal prime absc ≤ 1 := NNReal.coe_le_coe.mp hx.le
  have boundY := valuation_y_le_one_of_valuation_x_le_one (locVal prime) good.left bound
  let left : locIntegers prime := ⟨absc,((locVal prime).mem_valuationSubring_iff _).mpr bound⟩
  let right : locIntegers prime := ⟨ord,((locVal prime).mem_valuationSubring_iff _).mpr boundY⟩
  have lx : IsLocalRing.residue (locIntegers prime) left ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (isUnit_iff_norm.mpr hx)
  have ly : IsLocalRing.residue (locIntegers prime) right ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (isUnit_iff_norm.mpr hy)
  rw [smoothPts,some_mem_nonsingularReduction_iff _ _ bound]
  change (zoom.special emb).toAffine.Nonsingular (IsLocalRing.residue _ left) (IsLocalRing.residue _ right)
  rw [nonsingular_iff]
  refine ⟨?_,?_⟩
  · have integralEq : zoom.baseModel.toAffine.Equation left right := by
      apply (zoom.baseModel.toAffine.map_equation (locIntegers prime).subtype_injective _ _).mp
      change (zoom.baseModel.baseChange (Qpbar prime.val)).toAffine.Equation absc ord
      rw [zoom.base_eq emb]
      exact good.1
    let _ : WeierstrassCurve.IsIntegral (locIntegers prime) (zoom.zoomCurve emb) := zoom.integral emb
    unfold special
    erw [integralModel_eq_of_baseChange_eq (zoom.base_eq emb)]
    exact integralEq.map _
  · obtain ⟨first,second,third,fourth,_⟩ := zoom.cusp emb
    simp only [toAffine,first,second,third,fourth,zero_mul,mul_zero,add_zero,sub_zero]
    by_cases two : (2 : ResP prime) = 0
    · left
      have three : (3 : ResP prime) = 1 := by rw [show (3 : ResP prime) = 2 + 1 by ring,two,zero_add]
      rw [three,one_mul]
      exact (pow_ne_zero 2 lx).symm
    · right
      exact fun neg => mul_ne_zero two ly (by linear_combination neg)

lemma start {absc ord : qbar} (good : geometric.Nonsingular absc ord)
    (scale : zoom.ratio.val = emb absc / emb ord) (hx : ‖zoom.ratio.val ^ 2 * emb absc‖ = 1) :
    ∃ pt : zoom.smoothPts emb, pt.val = zoom.move emb (Point.some absc ord good) ∧ zoom.specialize emb pt = 1 := by
  have ne : emb ord ≠ 0 := by
    intro eq
    exact zoom.ratio.ne_zero (by rw [scale,eq,div_zero])
  have same : zoom.ratio.val ^ 3 * emb ord = zoom.ratio.val ^ 2 * emb absc := by
    rw [scale]
    field_simp
  obtain ⟨valid,eq⟩ := zoom.move_some emb good
  have mem := zoom.unit_smooth emb valid hx (by rwa [same])
  refine ⟨⟨_,mem⟩,eq.symm,?_⟩
  obtain ⟨left,right,hl,hr,nz,_,value⟩ := zoom.special_some emb valid hx.le mem
  have ident : right = left := Subtype.ext (hr.trans (same.trans hl.symm))
  rw [value,ident,div_self nz]

lemma multiple {absc ord : qbar} (good : geometric.Nonsingular absc ord)
    (pt : zoom.smoothPts emb) (eq : pt.val = zoom.move emb (Point.some absc ord good))
    (num : ℕ) (nz : (num : ResP prime) ≠ 0) (value : zoom.specialize emb pt = num) :
    ‖zoom.ratio.val ^ 2 * emb absc‖ = 1 ∧
    ‖emb absc / emb ord / zoom.ratio.val - (num : Qpbar prime.val)‖ < 1 := by
  obtain ⟨valid,moveEq⟩ := zoom.move_some emb good
  rw [moveEq] at eq
  have mem := pt.property
  rw [eq] at mem
  have bound : ‖zoom.ratio.val ^ 2 * emb absc‖ ≤ 1 := by
    by_contra! high
    have zero : (zoom.zoomCurve emb).toAffine.nonsingularReductionHom (locVal prime) pt = 0 := by
      rw [nonsingularReductionHom_eq_zero_iff,eq,Point.xCoord_some]
      exact .inr (NNReal.coe_lt_coe.mp high)
    apply nz
    rw [← value]
    change cuspMap (zoom.cusp emb) ((zoom.zoomCurve emb).toAffine.nonsingularReductionHom (locVal prime) pt) = 0
    rw [zero]
    rfl
  obtain ⟨left,right,hl,hr,lx,ly,spec⟩ := zoom.special_some emb valid bound mem
  rw [show (⟨_,mem⟩ : zoom.smoothPts emb) = pt from Subtype.ext eq.symm,value] at spec
  have one := residue_unit left lx
  have two := residue_unit right ly
  refine ⟨hl ▸ one,?_⟩
  have zero : IsLocalRing.residue (locIntegers prime) (left - num * right) = 0 := by
    rw [map_sub,map_mul,map_natCast,sub_eq_zero,← div_eq_iff ly]
    exact spec.symm
  have low := (small_residue _).mp zero
  change ‖(locIntegers prime).subtype (left - num * right)‖ < 1 at low
  rw [map_sub,map_mul,map_natCast] at low
  have ne : (right : Qpbar prime.val) ≠ 0 := norm_ne_zero_iff.mp (by rw [two]; exact one_ne_zero)
  have fact : emb absc / emb ord / zoom.ratio.val = (left : Qpbar prime.val) / (right : Qpbar prime.val) := by
    rw [hl,hr]
    have ratioNZ := zoom.ratio.ne_zero
    have ordNZ : emb ord ≠ 0 := by intro vanish; apply ne; rw [hr,vanish,mul_zero]
    field_simp
  rw [fact,div_sub' ne,norm_div,two,div_one,mul_comm]
  exact low

end Zoom

lemma choose_scale (emb : EmbP prime) {absc ord : qbar} (good : geometric.Nonsingular absc ord)
    (high : 1 < ‖emb absc‖) : ∃ zoom : Zoom prime, zoom.ratio.val = emb absc / emb ord ∧
      ‖zoom.ratio.val ^ 2 * emb absc‖ = 1 := by
  have lift : (locCurve emb).toAffine.Nonsingular (emb absc) (emb ord) :=
    (geometric.map_nonsingular emb.injective absc ord).mpr good
  have sq : ‖emb ord‖ ^ 2 = ‖emb absc‖ ^ 3 := by
    have eq := valuation_y_sq_eq_valuation_x_cube (locVal prime) lift.left (NNReal.coe_lt_coe.mp high)
    have result := congrArg NNReal.toReal eq
    simp only [NNReal.coe_pow] at result
    exact result
  have pos : 0 < ‖emb absc‖ := zero_lt_one.trans high
  have large : ‖emb absc‖ < ‖emb ord‖ := by
    by_contra! le
    have upper := pow_le_pow_left₀ (norm_nonneg _) le 2
    rw [sq,pow_succ] at upper
    exact (lt_mul_of_one_lt_right (by positivity) high).not_ge upper
  have ne := div_ne_zero (norm_pos_iff.mp pos) (norm_pos_iff.mp (pos.trans large))
  let zoom : Zoom prime := ⟨Units.mk0 _ ne,by
    change ‖emb absc / emb ord‖ < 1
    rw [norm_div]
    exact (div_lt_one (pos.trans large)).mpr large⟩
  refine ⟨zoom,rfl,?_⟩
  change ‖(emb absc / emb ord) ^ 2 * emb absc‖ = 1
  rw [norm_mul,norm_pow,norm_div,div_pow,sq]
  field_simp

lemma scalar_estimates (emb : EmbP prime) {vec : Vec prime.val} {absc ord : qbar}
    (good : geometric.Nonsingular absc ord) (eq : torsionPoint prime.val vec = Point.some absc ord good)
    (high : 1 < ‖emb absc‖) (scalar : (ZMod prime.val)ˣ) {otherX otherY : qbar}
    (valid : geometric.Nonsingular otherX otherY)
    (other : torsionPoint prime.val (scalar.val • vec) = Point.some otherX otherY valid) :
    ‖emb otherX‖ = ‖emb absc‖ ∧
    ‖emb otherX / emb otherY / (emb absc / emb ord) - (scalar.val.val : Qpbar prime.val)‖ < 1 := by
  obtain ⟨zoom,scale,hx⟩ := choose_scale emb good high
  obtain ⟨pt,base,value⟩ := zoom.start emb good scale hx
  have nz : (scalar.val.val : ResP prime) ≠ 0 := by
    rw [← show inclP prime (scalar.val.val : ZMod prime.val) = (scalar.val.val : ResP prime) from map_natCast _ _,
      ZMod.natCast_zmod_val]
    exact (map_ne_zero _).mpr scalar.ne_zero
  have moved : (scalar.val.val • pt : zoom.smoothPts emb).val = zoom.move emb (Point.some otherX otherY valid) := by
    rw [AddSubgroup.coe_nsmul,base,← map_nsmul,← eq,← torsion_scalar,other]
  have sp : zoom.specialize emb (scalar.val.val • pt) = (scalar.val.val : ResP prime) := by
    rw [map_nsmul,value,nsmul_eq_mul,mul_one]
  obtain ⟨norm,close⟩ := zoom.multiple emb valid _ moved _ nz sp
  rw [scale] at close
  refine ⟨?_,close⟩
  rw [norm_mul] at norm hx
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr (pow_ne_zero _ zoom.ratio.ne_zero)) (norm.trans hx.symm)

lemma conjugate_estimate (emb : EmbP prime) {vec : Vec prime.val} {character : GQ →* (ZMod prime.val)ˣ}
    (act : ActsOn vec character) {absc ord : qbar} (good : geometric.Nonsingular absc ord)
    (eq : torsionPoint prime.val vec = Point.some absc ord good) (high : 1 < ‖emb absc‖)
    (elem : GQp prime.val) :
    ‖elem (emb absc / emb ord) / (emb absc / emb ord) - ((character (resQ emb elem)).val.val : Qpbar prime.val)‖ < 1 := by
  let aut := resQ emb elem
  have existsPoint : ∃ valid : geometric.Nonsingular (aut absc) (aut ord),
      torsionPoint prime.val ((character aut).val • vec) = Point.some _ _ valid := by
    rw [← act,linear_spec,eq,galoisAct,Point.mapEquiv_apply,Point.map_some]
    exact ⟨_,rfl⟩
  obtain ⟨valid,other⟩ := existsPoint
  rw [map_div₀,← resQ_apply,← resQ_apply]
  exact (scalar_estimates emb good eq high (character aut) valid other).2

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
