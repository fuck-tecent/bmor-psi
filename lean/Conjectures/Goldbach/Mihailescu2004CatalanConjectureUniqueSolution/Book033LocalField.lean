import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book029AbstractClassFieldTheory

-- ValuedFieldTheory.LocalField.DiscreteValuationField.FieldNorm
section
namespace LocalFieldTheory

noncomputable section

universe u v w

namespace DiscreteValuationField

variable (K : Type u) (L : Type v)
variable [Field K] [Field L] [Algebra K L]

noncomputable def fieldNormSubgroup : Subgroup Kˣ :=
  (normUnits K L).range

theorem fieldNormSubgroup_le_of_tower
    (E : Type w) [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    [Module.Free E L] :
    fieldNormSubgroup K L ≤ fieldNormSubgroup K E := by
  intro x hx
  rcases hx with ⟨z, hz⟩
  exact ⟨normUnits E L z, by
    rw [normUnits_tower K E L z, hz]⟩

theorem fieldNormSubgroup_eq_top_iff :
    fieldNormSubgroup K L = ⊤ ↔ Function.Surjective (normUnits K L) := by
  rw [fieldNormSubgroup, MonoidHom.range_eq_top]

theorem mem_fieldNormUnits_ker_iff_norm_eq_one (z : Lˣ) :
    z ∈ MonoidHom.ker (normUnits K L) ↔
      Algebra.norm K (z : L) = 1 := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hz
    exact congrArg (fun u : Kˣ => (u : K)) hz
  · intro hz
    ext
    simpa using hz

noncomputable def fieldNormUnitsQuotientKerEquivFieldNormSubgroup :
    Lˣ ⧸ MonoidHom.ker (normUnits K L) ≃*
      fieldNormSubgroup K L :=
  QuotientGroup.quotientKerEquivRange (normUnits K L)

@[simp] theorem fieldNormUnitsQuotientKerEquivFieldNormSubgroup_mk
    (z : Lˣ) :
    fieldNormUnitsQuotientKerEquivFieldNormSubgroup K L
        (QuotientGroup.mk'
          (MonoidHom.ker (normUnits K L)) z) =
      (normUnits K L).rangeRestrict z :=
  rfl

@[simp] theorem coe_fieldNormUnitsQuotientKerEquivFieldNormSubgroup_mk
    (z : Lˣ) :
    ((fieldNormUnitsQuotientKerEquivFieldNormSubgroup K L
        (QuotientGroup.mk'
          (MonoidHom.ker (normUnits K L)) z) :
        fieldNormSubgroup K L) : Kˣ) =
      normUnits K L z :=
  rfl

noncomputable def fieldNormQuotientMap :
    Kˣ →* Kˣ ⧸ fieldNormSubgroup K L :=
  QuotientGroup.mk' (fieldNormSubgroup K L)

@[simp] theorem fieldNormQuotientMap_apply (x : Kˣ) :
    fieldNormQuotientMap K L x =
      QuotientGroup.mk' (fieldNormSubgroup K L) x :=
  rfl

theorem fieldNormQuotientMap_ker :
    MonoidHom.ker (fieldNormQuotientMap K L) = fieldNormSubgroup K L :=
  by
    rw [fieldNormQuotientMap]
    exact QuotientGroup.ker_mk' (fieldNormSubgroup K L)

theorem fieldNormQuotientMap_eq_one_iff (x : Kˣ) :
    fieldNormQuotientMap K L x = 1 ↔
      x ∈ fieldNormSubgroup K L := by
  rw [← MonoidHom.mem_ker, fieldNormQuotientMap_ker]

theorem fieldNormQuotientMap_eq_one_iff_exists_norm_eq (x : Kˣ) :
    fieldNormQuotientMap K L x = 1 ↔
      ∃ z : Lˣ, normUnits K L z = x := by
  rw [fieldNormQuotientMap_eq_one_iff K L x]
  exact MonoidHom.mem_range

theorem fieldNormQuotientMap_eq_iff_div_mem (x y : Kˣ) :
    fieldNormQuotientMap K L x = fieldNormQuotientMap K L y ↔
      x / y ∈ fieldNormSubgroup K L := by
  simpa [fieldNormQuotientMap] using
    (QuotientGroup.eq_iff_div_mem
      (N := fieldNormSubgroup K L) (x := x) (y := y))

theorem fieldNormSubgroup_div_mem_iff_inv_mul_mem (x y : Kˣ) :
    x / y ∈ fieldNormSubgroup K L ↔
      y⁻¹ * x ∈ fieldNormSubgroup K L := by
  simp [div_eq_mul_inv, mul_comm]

theorem fieldNormSubgroup_inv_mul_mem_iff_div_mem (x y : Kˣ) :
    y⁻¹ * x ∈ fieldNormSubgroup K L ↔
      x / y ∈ fieldNormSubgroup K L :=
  (fieldNormSubgroup_div_mem_iff_inv_mul_mem K L x y).symm

theorem fieldNormSubgroup_div_mem_iff_exists_norm_mul_eq
    (x y : Kˣ) :
    x / y ∈ fieldNormSubgroup K L ↔
      ∃ z : Lˣ, normUnits K L z * y = x := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [hz]; simp [div_eq_mul_inv, mul_assoc]⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have h := congrArg (fun t : Kˣ => t * y⁻¹) hz
    simpa [div_eq_mul_inv, mul_assoc] using h

theorem fieldNormSubgroup_inv_mul_mem_iff_exists_mul_norm_eq
    (x y : Kˣ) :
    y⁻¹ * x ∈ fieldNormSubgroup K L ↔
      ∃ z : Lˣ, y * normUnits K L z = x := by
  rw [fieldNormSubgroup_inv_mul_mem_iff_div_mem K L x y,
    fieldNormSubgroup_div_mem_iff_exists_norm_mul_eq K L x y]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, by simpa [mul_comm, mul_left_comm, mul_assoc] using hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by simpa [mul_comm, mul_left_comm, mul_assoc] using hz⟩

theorem fieldNormQuotient_mk_eq_one_iff (x : Kˣ) :
    QuotientGroup.mk' (fieldNormSubgroup K L) x = 1 ↔
      x ∈ fieldNormSubgroup K L := by
  rw [QuotientGroup.mk'_apply]
  exact QuotientGroup.eq_one_iff (N := fieldNormSubgroup K L) x

theorem fieldNormQuotient_mk_eq_one_iff_exists_norm_eq (x : Kˣ) :
    QuotientGroup.mk' (fieldNormSubgroup K L) x = 1 ↔
      ∃ z : Lˣ, normUnits K L z = x := by
  rw [fieldNormQuotient_mk_eq_one_iff K L x]
  exact MonoidHom.mem_range

theorem fieldNormQuotient_norm_mk_eq_one (z : Lˣ) :
    QuotientGroup.mk' (fieldNormSubgroup K L)
        (normUnits K L z) = 1 :=
  (fieldNormQuotient_mk_eq_one_iff K L
    (normUnits K L z)).2
      ((MonoidHom.mem_range (f := normUnits K L)).2 ⟨z, rfl⟩)

theorem fieldNormQuotient_mk_pow_eq_one_iff_pow_mem
    (x : Kˣ) (n : ℕ) :
    (QuotientGroup.mk' (fieldNormSubgroup K L) x) ^ n = 1 ↔
      x ^ n ∈ fieldNormSubgroup K L := by
  rw [← (QuotientGroup.mk' (fieldNormSubgroup K L)).map_pow,
    fieldNormQuotient_mk_eq_one_iff K L (x ^ n)]

theorem fieldNormQuotient_mk_pow_eq_one_iff_exists_norm_eq_pow
    (x : Kˣ) (n : ℕ) :
    (QuotientGroup.mk' (fieldNormSubgroup K L) x) ^ n = 1 ↔
      ∃ z : Lˣ, normUnits K L z = x ^ n := by
  rw [fieldNormQuotient_mk_pow_eq_one_iff_pow_mem K L x n]
  exact MonoidHom.mem_range

theorem fieldNormQuotient_pow_eq_one_iff_exists_pow_mem
    (q : Kˣ ⧸ fieldNormSubgroup K L) (n : ℕ) :
    q ^ n = 1 ↔
      ∃ x : Kˣ, QuotientGroup.mk' (fieldNormSubgroup K L) x = q ∧
        x ^ n ∈ fieldNormSubgroup K L := by
  constructor
  · intro hq
    rcases QuotientGroup.mk'_surjective (fieldNormSubgroup K L) q with
      ⟨x, rfl⟩
    exact ⟨x, rfl,
      (fieldNormQuotient_mk_pow_eq_one_iff_pow_mem K L x n).1 hq⟩
  · rintro ⟨x, hxq, hx⟩
    rw [← hxq]
    exact (fieldNormQuotient_mk_pow_eq_one_iff_pow_mem K L x n).2 hx

theorem fieldNormQuotient_pow_eq_one_iff_exists_norm_eq_pow
    (q : Kˣ ⧸ fieldNormSubgroup K L) (n : ℕ) :
    q ^ n = 1 ↔
      ∃ x : Kˣ, QuotientGroup.mk' (fieldNormSubgroup K L) x = q ∧
        ∃ z : Lˣ, normUnits K L z = x ^ n := by
  rw [fieldNormQuotient_pow_eq_one_iff_exists_pow_mem K L q n]
  constructor
  · rintro ⟨x, hxq, hx⟩
    exact ⟨x, hxq,
      (MonoidHom.mem_range (f := normUnits K L)).1 hx⟩
  · rintro ⟨x, hxq, hz⟩
    exact ⟨x, hxq,
      (MonoidHom.mem_range (f := normUnits K L)).2 hz⟩

theorem fieldNormQuotient_mk_zpow_eq_one_iff_zpow_mem
    (x : Kˣ) (n : ℤ) :
    (QuotientGroup.mk' (fieldNormSubgroup K L) x) ^ n = 1 ↔
      x ^ n ∈ fieldNormSubgroup K L := by
  have hpow : QuotientGroup.mk' (fieldNormSubgroup K L) (x ^ n) =
      (QuotientGroup.mk' (fieldNormSubgroup K L) x) ^ n :=
    map_zpow (QuotientGroup.mk' (fieldNormSubgroup K L)) x n
  rw [← hpow,
    fieldNormQuotient_mk_eq_one_iff K L (x ^ n)]

theorem fieldNormQuotient_mk_zpow_eq_one_iff_exists_norm_eq_zpow
    (x : Kˣ) (n : ℤ) :
    (QuotientGroup.mk' (fieldNormSubgroup K L) x) ^ n = 1 ↔
      ∃ z : Lˣ, normUnits K L z = x ^ n := by
  rw [fieldNormQuotient_mk_zpow_eq_one_iff_zpow_mem K L x n]
  exact MonoidHom.mem_range

theorem fieldNormQuotient_zpow_eq_one_iff_exists_zpow_mem
    (q : Kˣ ⧸ fieldNormSubgroup K L) (n : ℤ) :
    q ^ n = 1 ↔
      ∃ x : Kˣ, QuotientGroup.mk' (fieldNormSubgroup K L) x = q ∧
        x ^ n ∈ fieldNormSubgroup K L := by
  constructor
  · intro hq
    rcases QuotientGroup.mk'_surjective (fieldNormSubgroup K L) q with
      ⟨x, rfl⟩
    exact ⟨x, rfl,
      (fieldNormQuotient_mk_zpow_eq_one_iff_zpow_mem K L x n).1 hq⟩
  · rintro ⟨x, hxq, hx⟩
    rw [← hxq]
    exact (fieldNormQuotient_mk_zpow_eq_one_iff_zpow_mem K L x n).2 hx

theorem fieldNormQuotient_zpow_eq_one_iff_exists_norm_eq_zpow
    (q : Kˣ ⧸ fieldNormSubgroup K L) (n : ℤ) :
    q ^ n = 1 ↔
      ∃ x : Kˣ, QuotientGroup.mk' (fieldNormSubgroup K L) x = q ∧
        ∃ z : Lˣ, normUnits K L z = x ^ n := by
  rw [fieldNormQuotient_zpow_eq_one_iff_exists_zpow_mem K L q n]
  constructor
  · rintro ⟨x, hxq, hx⟩
    exact ⟨x, hxq,
      (MonoidHom.mem_range (f := normUnits K L)).1 hx⟩
  · rintro ⟨x, hxq, hz⟩
    exact ⟨x, hxq,
      (MonoidHom.mem_range (f := normUnits K L)).2 hz⟩

theorem fieldNormQuotient_mk_eq_iff_div_mem (x y : Kˣ) :
    QuotientGroup.mk' (fieldNormSubgroup K L) x =
        QuotientGroup.mk' (fieldNormSubgroup K L) y ↔
      x / y ∈ fieldNormSubgroup K L := by
  simpa [QuotientGroup.mk'_apply] using
    (QuotientGroup.eq_iff_div_mem
      (N := fieldNormSubgroup K L) (x := x) (y := y))

theorem fieldNormQuotient_mk_eq_iff_inv_mul_mem (x y : Kˣ) :
    QuotientGroup.mk' (fieldNormSubgroup K L) x =
        QuotientGroup.mk' (fieldNormSubgroup K L) y ↔
      y⁻¹ * x ∈ fieldNormSubgroup K L := by
  rw [fieldNormQuotient_mk_eq_iff_div_mem K L x y,
    fieldNormSubgroup_div_mem_iff_inv_mul_mem K L x y]

theorem fieldNormQuotient_mk_eq_iff_exists_norm_eq_div
    (x y : Kˣ) :
    QuotientGroup.mk' (fieldNormSubgroup K L) x =
        QuotientGroup.mk' (fieldNormSubgroup K L) y ↔
      ∃ z : Lˣ, normUnits K L z = x / y := by
  rw [fieldNormQuotient_mk_eq_iff_div_mem K L x y]
  exact MonoidHom.mem_range

theorem fieldNormQuotient_mk_eq_iff_exists_norm_eq_inv_mul
    (x y : Kˣ) :
    QuotientGroup.mk' (fieldNormSubgroup K L) x =
        QuotientGroup.mk' (fieldNormSubgroup K L) y ↔
      ∃ z : Lˣ, normUnits K L z = y⁻¹ * x := by
  rw [fieldNormQuotient_mk_eq_iff_inv_mul_mem K L x y]
  exact MonoidHom.mem_range

theorem fieldNormQuotient_mk_eq_iff_exists_norm_mul_eq (x y : Kˣ) :
    QuotientGroup.mk' (fieldNormSubgroup K L) x =
        QuotientGroup.mk' (fieldNormSubgroup K L) y ↔
      ∃ z : Lˣ, normUnits K L z * y = x := by
  rw [fieldNormQuotient_mk_eq_iff_div_mem K L x y,
    fieldNormSubgroup_div_mem_iff_exists_norm_mul_eq K L x y]

theorem fieldNormQuotient_mk_eq_iff_exists_mul_norm_eq (x y : Kˣ) :
    QuotientGroup.mk' (fieldNormSubgroup K L) x =
        QuotientGroup.mk' (fieldNormSubgroup K L) y ↔
      ∃ z : Lˣ, y * normUnits K L z = x := by
  rw [fieldNormQuotient_mk_eq_iff_inv_mul_mem K L x y,
    fieldNormSubgroup_inv_mul_mem_iff_exists_mul_norm_eq K L x y]

theorem fieldNormQuotient_norm_mul_mk_eq (z : Lˣ) (x : Kˣ) :
    QuotientGroup.mk' (fieldNormSubgroup K L)
        (normUnits K L z * x) =
      QuotientGroup.mk' (fieldNormSubgroup K L) x := by
  rw [fieldNormQuotient_mk_eq_iff_exists_norm_mul_eq K L
    (normUnits K L z * x) x]
  exact ⟨z, rfl⟩

theorem fieldNormQuotient_mul_norm_mk_eq (x : Kˣ) (z : Lˣ) :
    QuotientGroup.mk' (fieldNormSubgroup K L)
        (x * normUnits K L z) =
      QuotientGroup.mk' (fieldNormSubgroup K L) x := by
  rw [mul_comm]
  exact fieldNormQuotient_norm_mul_mk_eq K L z x

theorem fieldNormQuotient_mk_mul_norm_eq (x : Kˣ) (z : Lˣ) :
    QuotientGroup.mk' (fieldNormSubgroup K L) x *
        QuotientGroup.mk' (fieldNormSubgroup K L) (normUnits K L z) =
      QuotientGroup.mk' (fieldNormSubgroup K L) x := by
  rw [← (QuotientGroup.mk' (fieldNormSubgroup K L)).map_mul,
    fieldNormQuotient_mul_norm_mk_eq K L x z]

theorem fieldNormQuotient_norm_mul_mk_eq_mk (z : Lˣ) (x : Kˣ) :
    QuotientGroup.mk' (fieldNormSubgroup K L) (normUnits K L z) *
        QuotientGroup.mk' (fieldNormSubgroup K L) x =
      QuotientGroup.mk' (fieldNormSubgroup K L) x := by
  rw [← (QuotientGroup.mk' (fieldNormSubgroup K L)).map_mul,
    fieldNormQuotient_norm_mul_mk_eq K L z x]

@[simp] theorem fieldNormUnits_algebraMap (u : Kˣ) :
    normUnits K L (Units.map (algebraMap K L).toMonoidHom u) =
      u ^ Module.finrank K L := by
  ext
  simp [normUnits, Algebra.norm_algebraMap]

theorem fieldNormUnits_algebraMap_of_finrank_eq_one
    (hfin : Module.finrank K L = 1) (u : Kˣ) :
    normUnits K L (Units.map (algebraMap K L).toMonoidHom u) = u := by
  simpa [hfin] using fieldNormUnits_algebraMap K L u

theorem fieldNormSubgroup_pow_finrank_mem (u : Kˣ) :
    u ^ Module.finrank K L ∈ fieldNormSubgroup K L :=
  ⟨Units.map (algebraMap K L).toMonoidHom u,
    by rw [fieldNormUnits_algebraMap K L u]⟩

theorem fieldNormSubgroup_eq_top_of_finrank_eq_one
    (hfin : Module.finrank K L = 1) :
    fieldNormSubgroup K L = ⊤ := by
  ext u
  constructor
  · intro _
    simp
  · intro _
    simpa [hfin] using fieldNormSubgroup_pow_finrank_mem K L u

theorem fieldNormQuotient_mk_pow_finrank_eq_one (u : Kˣ) :
    (QuotientGroup.mk' (fieldNormSubgroup K L) u) ^
        Module.finrank K L = 1 := by
  rw [← (QuotientGroup.mk' (fieldNormSubgroup K L)).map_pow]
  exact (fieldNormQuotient_mk_eq_one_iff K L
    (u ^ Module.finrank K L)).2
      (fieldNormSubgroup_pow_finrank_mem K L u)

theorem fieldNormQuotient_pow_finrank_eq_one
    (q : Kˣ ⧸ fieldNormSubgroup K L) :
    q ^ Module.finrank K L = 1 := by
  rcases QuotientGroup.mk'_surjective (fieldNormSubgroup K L) q with
    ⟨u, rfl⟩
  exact fieldNormQuotient_mk_pow_finrank_eq_one K L u

theorem fieldNormQuotient_mk_pow_eq_one_of_finrank_dvd
    {n : ℕ} (hn : Module.finrank K L ∣ n) (u : Kˣ) :
    (QuotientGroup.mk' (fieldNormSubgroup K L) u) ^ n = 1 := by
  rcases hn with ⟨m, rfl⟩
  rw [pow_mul, fieldNormQuotient_mk_pow_finrank_eq_one K L u, one_pow]

theorem fieldNormQuotient_pow_eq_one_of_finrank_dvd
    {n : ℕ} (hn : Module.finrank K L ∣ n)
    (q : Kˣ ⧸ fieldNormSubgroup K L) :
    q ^ n = 1 := by
  rcases QuotientGroup.mk'_surjective (fieldNormSubgroup K L) q with
    ⟨u, rfl⟩
  exact fieldNormQuotient_mk_pow_eq_one_of_finrank_dvd K L hn u

theorem fieldNormQuotient_eq_one_of_finrank_eq_one
    (hfin : Module.finrank K L = 1)
    (q : Kˣ ⧸ fieldNormSubgroup K L) :
    q = 1 := by
  rcases QuotientGroup.mk'_surjective (fieldNormSubgroup K L) q with
    ⟨u, rfl⟩
  exact (fieldNormQuotient_mk_eq_one_iff K L u).2
    (by simpa [hfin] using fieldNormSubgroup_pow_finrank_mem K L u)

theorem fieldNormQuotient_eq_of_finrank_eq_one
    (hfin : Module.finrank K L = 1)
    (q r : Kˣ ⧸ fieldNormSubgroup K L) :
    q = r := by
  rw [fieldNormQuotient_eq_one_of_finrank_eq_one K L hfin q,
    fieldNormQuotient_eq_one_of_finrank_eq_one K L hfin r]

noncomputable abbrev valuedFieldNorm
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x) :
    ValuedNorm vK vL where
  toHom := normUnits K L
  residueDegree := residueDegree
  valuation_formula := hformula

@[simp] theorem valuedFieldNorm_toHom
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x) :
    (valuedFieldNorm K L vK vL residueDegree hformula).toHom =
      normUnits K L :=
  rfl

theorem valuedFieldNorm_normSubgroup_eq_fieldNormSubgroup
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x) :
    (valuedFieldNorm K L vK vL residueDegree hformula).normSubgroup =
      fieldNormSubgroup K L := by
  ext x
  rfl

noncomputable def fieldNormQuotientEquivZMod
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖK : Kˣ} (hϖK : vK.IsUniformizer ϖK)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L) :
    Kˣ ⧸ fieldNormSubgroup K L ≃* Multiplicative (ZMod residueDegree) :=
  let N := valuedFieldNorm K L vK vL residueDegree hformula
  have hnorm : N.normSubgroup = fieldNormSubgroup K L := by
    simpa [N] using
      valuedFieldNorm_normSubgroup_eq_fieldNormSubgroup
        K L vK vL residueDegree hformula
  have hzero' : vK.zeroSubgroup ≤ N.normSubgroup := by
    rw [hnorm]
    exact hzero
  (QuotientGroup.quotientMulEquivOfEq hnorm.symm).trans
    (N.normQuotientEquivZMod hϖK hϖL hzero')

@[simp] theorem fieldNormQuotientEquivZMod_mk
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖK : Kˣ} (hϖK : vK.IsUniformizer ϖK)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    (x : Kˣ) :
    fieldNormQuotientEquivZMod K L vK vL residueDegree
        hformula hϖK hϖL hzero
        (QuotientGroup.mk' (fieldNormSubgroup K L) x) =
      Multiplicative.ofAdd ((vK.val x : ℤ) : ZMod residueDegree) := by
  let N := valuedFieldNorm K L vK vL residueDegree hformula
  have hnorm : N.normSubgroup = fieldNormSubgroup K L := by
    simpa [N] using
      valuedFieldNorm_normSubgroup_eq_fieldNormSubgroup
        K L vK vL residueDegree hformula
  have hzero' : vK.zeroSubgroup ≤ N.normSubgroup := by
    rw [hnorm]
    exact hzero
  unfold fieldNormQuotientEquivZMod
  rw [MulEquiv.trans_apply, QuotientGroup.mk'_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]
  simpa [N, valuedFieldNorm] using
    N.normQuotientEquivZMod_mk hϖK hϖL hzero' x

@[simp] theorem fieldNormQuotientEquivZMod_uniformizer_zpow
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖK : Kˣ} (hϖK : vK.IsUniformizer ϖK)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    (n : ℤ) :
    fieldNormQuotientEquivZMod K L vK vL residueDegree
        hformula hϖK hϖL hzero
        (QuotientGroup.mk' (fieldNormSubgroup K L) (ϖK ^ n)) =
      Multiplicative.ofAdd ((n : ℤ) : ZMod residueDegree) := by
  rw [fieldNormQuotientEquivZMod_mk K L vK vL residueDegree
      hformula hϖK hϖL hzero (ϖK ^ n),
    vK.val_uniformizer_zpow hϖK n]

@[simp] theorem fieldNormQuotientEquivZMod_uniformizerClass_zpow
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖK : Kˣ} (hϖK : vK.IsUniformizer ϖK)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    (n : ℤ) :
    fieldNormQuotientEquivZMod K L vK vL residueDegree
        hformula hϖK hϖL hzero
        ((QuotientGroup.mk' (fieldNormSubgroup K L) ϖK) ^ n) =
      Multiplicative.ofAdd ((n : ℤ) : ZMod residueDegree) := by
  have hpow : QuotientGroup.mk' (fieldNormSubgroup K L) (ϖK ^ n) =
      (QuotientGroup.mk' (fieldNormSubgroup K L) ϖK) ^ n :=
    map_zpow (QuotientGroup.mk' (fieldNormSubgroup K L)) ϖK n
  rw [← hpow,
    fieldNormQuotientEquivZMod_uniformizer_zpow K L vK vL
      residueDegree hformula hϖK hϖL hzero n]

@[simp] theorem fieldNormQuotientEquivZMod_symm_mk_ofAdd
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖK : Kˣ} (hϖK : vK.IsUniformizer ϖK)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    (n : ℤ) :
    (fieldNormQuotientEquivZMod K L vK vL residueDegree
        hformula hϖK hϖL hzero).symm
        (Multiplicative.ofAdd ((n : ℤ) : ZMod residueDegree)) =
      QuotientGroup.mk' (fieldNormSubgroup K L) (ϖK ^ n) := by
  apply (fieldNormQuotientEquivZMod K L vK vL residueDegree
    hformula hϖK hϖL hzero).injective
  rw [MulEquiv.apply_symm_apply,
    fieldNormQuotientEquivZMod_uniformizer_zpow K L vK vL
      residueDegree hformula hϖK hϖL hzero n]

theorem cardinalMk_fieldNormQuotient_eq_residueDegree
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖK : Kˣ} (hϖK : vK.IsUniformizer ϖK)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    [NeZero residueDegree] :
    Cardinal.mk (Kˣ ⧸ fieldNormSubgroup K L) = residueDegree := by
  let e := fieldNormQuotientEquivZMod K L vK vL residueDegree
    hformula hϖK hϖL hzero
  calc
    Cardinal.mk (Kˣ ⧸ fieldNormSubgroup K L) =
        Cardinal.lift (Cardinal.mk (Multiplicative (ZMod residueDegree))) :=
      by simpa only [Cardinal.lift_id'] using Cardinal.mk_congr_lift e.toEquiv
    _ = residueDegree := by
      simp only [Cardinal.mk_fintype, Cardinal.lift_natCast]
      rw [← Nat.card_eq_fintype_card,
        Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod residueDegree) ≃
          ZMod residueDegree), Nat.card_zmod]

theorem exists_mem_fieldNormSubgroup_val_eq_iff_residueDegree_dvd
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL) (n : ℤ) :
    (∃ x : Kˣ, x ∈ fieldNormSubgroup K L ∧ vK.val x = n) ↔
      (residueDegree : ℤ) ∣ n := by
  let N := valuedFieldNorm K L vK vL residueDegree hformula
  have hnorm : N.normSubgroup = fieldNormSubgroup K L := by
    simpa [N] using
      valuedFieldNorm_normSubgroup_eq_fieldNormSubgroup
        K L vK vL residueDegree hformula
  simpa [N, valuedFieldNorm, hnorm] using
    (N.exists_normSubgroup_val_eq_iff_residueDegree_dvd_of_uniformizer
      hϖL n)

theorem fieldNormSubgroup_valueImage_eq_residueDegree
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL) :
    vK.subgroupValueSubgroup (fieldNormSubgroup K L) =
      integerMultipleSubgroup (residueDegree : ℤ) := by
  apply le_antisymm
  · refine
      (MultiplicativeIntegerValuation.subgroupValueSubgroup_le_integerMultipleSubgroup_iff
        vK (fieldNormSubgroup K L) (residueDegree : ℤ)).2 ?_
    intro x hx
    let N := valuedFieldNorm K L vK vL residueDegree hformula
    have hnorm : N.normSubgroup = fieldNormSubgroup K L := by
      simpa [N] using
        valuedFieldNorm_normSubgroup_eq_fieldNormSubgroup
          K L vK vL residueDegree hformula
    have hx' : x ∈ N.normSubgroup := by
      simpa [hnorm] using hx
    simpa [N, valuedFieldNorm] using
      N.residueDegree_dvd_valuation_of_mem_normSubgroup hx'
  · intro n hn
    rw [mem_integerMultipleSubgroup_iff] at hn
    rcases
      (exists_mem_fieldNormSubgroup_val_eq_iff_residueDegree_dvd
        K L vK vL residueDegree hformula hϖL (Multiplicative.toAdd n)).2
        hn with
      ⟨x, hx, hval⟩
    rw [vK.mem_subgroupValueSubgroup_iff]
    exact ⟨x, hx, by rw [vK.valuationHom_apply, hval, ofAdd_toAdd]⟩

theorem mem_fieldNormSubgroup_iff_residueDegree_dvd_val_of_zeroSubgroup_le
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L) (x : Kˣ) :
    x ∈ fieldNormSubgroup K L ↔ (residueDegree : ℤ) ∣ vK.val x := by
  let N := valuedFieldNorm K L vK vL residueDegree hformula
  have hnorm : N.normSubgroup = fieldNormSubgroup K L := by
    simpa [N] using
      valuedFieldNorm_normSubgroup_eq_fieldNormSubgroup
        K L vK vL residueDegree hformula
  have hzero' : vK.zeroSubgroup ≤ N.normSubgroup := by
    rw [hnorm]
    exact hzero
  simpa [N, valuedFieldNorm, hnorm] using
    (N.mem_normSubgroup_iff_residueDegree_dvd_val_of_zeroSubgroup_le
      hϖL hzero' x)

theorem fieldNormSubgroup_residueDegree_dvd_val_of_mem
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {x : Kˣ} (hx : x ∈ fieldNormSubgroup K L) :
    (residueDegree : ℤ) ∣ vK.val x := by
  let N := valuedFieldNorm K L vK vL residueDegree hformula
  have hnorm : N.normSubgroup = fieldNormSubgroup K L := by
    simpa [N] using
      valuedFieldNorm_normSubgroup_eq_fieldNormSubgroup
        K L vK vL residueDegree hformula
  have hx' : x ∈ N.normSubgroup := by
    simpa [hnorm] using hx
  simpa [N, valuedFieldNorm] using
    N.residueDegree_dvd_valuation_of_mem_normSubgroup hx'

theorem fieldNormSubgroup_mem_of_residueDegree_dvd_val_of_zeroSubgroup_le
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    {x : Kˣ} (hx : (residueDegree : ℤ) ∣ vK.val x) :
    x ∈ fieldNormSubgroup K L :=
  (mem_fieldNormSubgroup_iff_residueDegree_dvd_val_of_zeroSubgroup_le
    K L vK vL residueDegree hformula hϖL hzero x).2 hx

theorem fieldNormSubgroup_div_mem_iff_residueDegree_dvd_valuation_difference
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    (x y : Kˣ) :
    x / y ∈ fieldNormSubgroup K L ↔
      (residueDegree : ℤ) ∣ vK.val x - vK.val y := by
  rw [mem_fieldNormSubgroup_iff_residueDegree_dvd_val_of_zeroSubgroup_le
      K L vK vL residueDegree hformula hϖL hzero (x / y),
    vK.val_div]

theorem fieldNormSubgroup_inv_mul_mem_iff_residueDegree_dvd_valuation_difference
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    (x y : Kˣ) :
    y⁻¹ * x ∈ fieldNormSubgroup K L ↔
      (residueDegree : ℤ) ∣ vK.val x - vK.val y := by
  rw [fieldNormSubgroup_inv_mul_mem_iff_div_mem K L x y,
    fieldNormSubgroup_div_mem_iff_residueDegree_dvd_valuation_difference
      K L vK vL residueDegree hformula hϖL hzero x y]

theorem exists_fieldNormUnits_eq_iff_residueDegree_dvd_val
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L) (x : Kˣ) :
    (∃ z : Lˣ, normUnits K L z = x) ↔
      (residueDegree : ℤ) ∣ vK.val x := by
  rw [← (MonoidHom.mem_range (f := normUnits K L))]
  change x ∈ fieldNormSubgroup K L ↔ (residueDegree : ℤ) ∣ vK.val x
  exact mem_fieldNormSubgroup_iff_residueDegree_dvd_val_of_zeroSubgroup_le
    K L vK vL residueDegree hformula hϖL hzero x

theorem exists_fieldNormUnits_eq_of_residueDegree_dvd_val
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    {x : Kˣ} (hx : (residueDegree : ℤ) ∣ vK.val x) :
    ∃ z : Lˣ, normUnits K L z = x :=
  (exists_fieldNormUnits_eq_iff_residueDegree_dvd_val
    K L vK vL residueDegree hformula hϖL hzero x).2 hx

theorem exists_fieldNormUnits_eq_div_iff_residueDegree_dvd_valuation_difference
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    (x y : Kˣ) :
    (∃ z : Lˣ, normUnits K L z = x / y) ↔
      (residueDegree : ℤ) ∣ vK.val x - vK.val y := by
  rw [← (MonoidHom.mem_range (f := normUnits K L))]
  change x / y ∈ fieldNormSubgroup K L ↔
    (residueDegree : ℤ) ∣ vK.val x - vK.val y
  exact fieldNormSubgroup_div_mem_iff_residueDegree_dvd_valuation_difference
    K L vK vL residueDegree hformula hϖL hzero x y

theorem exists_fieldNormUnits_mul_eq_iff_residueDegree_dvd_valuation_difference
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    (x y : Kˣ) :
    (∃ z : Lˣ, normUnits K L z * y = x) ↔
      (residueDegree : ℤ) ∣ vK.val x - vK.val y := by
  rw [← fieldNormSubgroup_div_mem_iff_exists_norm_mul_eq K L x y,
    fieldNormSubgroup_div_mem_iff_residueDegree_dvd_valuation_difference
      K L vK vL residueDegree hformula hϖL hzero x y]

theorem exists_mul_fieldNormUnits_eq_iff_residueDegree_dvd_valuation_difference
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    (x y : Kˣ) :
    (∃ z : Lˣ, y * normUnits K L z = x) ↔
      (residueDegree : ℤ) ∣ vK.val x - vK.val y := by
  rw [← fieldNormSubgroup_inv_mul_mem_iff_exists_mul_norm_eq K L x y,
    fieldNormSubgroup_inv_mul_mem_iff_residueDegree_dvd_valuation_difference
      K L vK vL residueDegree hformula hϖL hzero x y]

theorem fieldNormQuotient_mk_eq_one_iff_residueDegree_dvd_val
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    (x : Kˣ) :
    QuotientGroup.mk' (fieldNormSubgroup K L) x = 1 ↔
      (residueDegree : ℤ) ∣ vK.val x := by
  rw [fieldNormQuotient_mk_eq_one_iff K L x,
    mem_fieldNormSubgroup_iff_residueDegree_dvd_val_of_zeroSubgroup_le
      K L vK vL residueDegree hformula hϖL hzero x]

theorem fieldNormQuotient_mk_eq_iff_residueDegree_dvd_valuation_difference
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    (x y : Kˣ) :
    QuotientGroup.mk' (fieldNormSubgroup K L) x =
        QuotientGroup.mk' (fieldNormSubgroup K L) y ↔
      (residueDegree : ℤ) ∣ vK.val x - vK.val y := by
  rw [fieldNormQuotient_mk_eq_iff_div_mem K L x y,
    fieldNormSubgroup_div_mem_iff_residueDegree_dvd_valuation_difference
      K L vK vL residueDegree hformula hϖL hzero x y]

theorem fieldNormSubgroup_uniformizer_zpow_mem_iff
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖK : Kˣ} (hϖK : vK.IsUniformizer ϖK)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    (n : ℤ) :
    ϖK ^ n ∈ fieldNormSubgroup K L ↔
      (residueDegree : ℤ) ∣ n := by
  rw [mem_fieldNormSubgroup_iff_residueDegree_dvd_val_of_zeroSubgroup_le
      K L vK vL residueDegree hformula hϖL hzero (ϖK ^ n),
    vK.val_uniformizer_zpow hϖK n]

theorem fieldNormSubgroup_uniformizer_zpow_div_mem_iff
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖK : Kˣ} (hϖK : vK.IsUniformizer ϖK)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    (m n : ℤ) :
    ϖK ^ m / ϖK ^ n ∈ fieldNormSubgroup K L ↔
      (residueDegree : ℤ) ∣ m - n := by
  rw [fieldNormSubgroup_div_mem_iff_residueDegree_dvd_valuation_difference
      K L vK vL residueDegree hformula hϖL hzero (ϖK ^ m) (ϖK ^ n),
    vK.val_uniformizer_zpow hϖK m,
    vK.val_uniformizer_zpow hϖK n]

theorem fieldNormQuotient_mk_eq_uniformizer_zpow_val
    (vK : MultiplicativeIntegerValuation Kˣ)
    {ϖK : Kˣ} (hϖK : vK.IsUniformizer ϖK)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L) (x : Kˣ) :
    QuotientGroup.mk' (fieldNormSubgroup K L) x =
      QuotientGroup.mk' (fieldNormSubgroup K L) (ϖK ^ vK.val x) := by
  rw [fieldNormQuotient_mk_eq_iff_div_mem K L x (ϖK ^ vK.val x)]
  exact hzero ((vK.div_mem_zeroSubgroup_iff x (ϖK ^ vK.val x)).2
    (by rw [vK.val_uniformizer_zpow hϖK (vK.val x)]))

theorem fieldNormQuotient_mk_eq_uniformizerClass_zpow_val
    (vK : MultiplicativeIntegerValuation Kˣ)
    {ϖK : Kˣ} (hϖK : vK.IsUniformizer ϖK)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L) (x : Kˣ) :
    QuotientGroup.mk' (fieldNormSubgroup K L) x =
      (QuotientGroup.mk' (fieldNormSubgroup K L) ϖK) ^ vK.val x := by
  exact (fieldNormQuotient_mk_eq_uniformizer_zpow_val
    K L vK hϖK hzero x).trans
      (map_zpow (QuotientGroup.mk' (fieldNormSubgroup K L)) ϖK (vK.val x))

theorem fieldNormQuotient_mk_eq_uniformizer_zpow_iff
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖK : Kˣ} (hϖK : vK.IsUniformizer ϖK)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    (x : Kˣ) (n : ℤ) :
    QuotientGroup.mk' (fieldNormSubgroup K L) x =
        QuotientGroup.mk' (fieldNormSubgroup K L) (ϖK ^ n) ↔
      (residueDegree : ℤ) ∣ vK.val x - n := by
  rw [fieldNormQuotient_mk_eq_iff_residueDegree_dvd_valuation_difference
      K L vK vL residueDegree hformula hϖL hzero x (ϖK ^ n),
    vK.val_uniformizer_zpow hϖK n]

theorem fieldNormQuotient_mk_eq_uniformizerClass_zpow_iff
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖK : Kˣ} (hϖK : vK.IsUniformizer ϖK)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    (x : Kˣ) (n : ℤ) :
    QuotientGroup.mk' (fieldNormSubgroup K L) x =
        (QuotientGroup.mk' (fieldNormSubgroup K L) ϖK) ^ n ↔
      (residueDegree : ℤ) ∣ vK.val x - n := by
  have hpow : QuotientGroup.mk' (fieldNormSubgroup K L) (ϖK ^ n) =
      (QuotientGroup.mk' (fieldNormSubgroup K L) ϖK) ^ n :=
    map_zpow (QuotientGroup.mk' (fieldNormSubgroup K L)) ϖK n
  rw [← hpow]
  exact fieldNormQuotient_mk_eq_uniformizer_zpow_iff
    K L vK vL residueDegree hformula hϖK hϖL hzero x n

theorem fieldNormQuotient_uniformizerClass_zpow_eq_iff
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖK : Kˣ} (hϖK : vK.IsUniformizer ϖK)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    (m n : ℤ) :
    (QuotientGroup.mk' (fieldNormSubgroup K L) ϖK) ^ m =
        (QuotientGroup.mk' (fieldNormSubgroup K L) ϖK) ^ n ↔
      (residueDegree : ℤ) ∣ m - n := by
  have hpow (k : ℤ) : QuotientGroup.mk' (fieldNormSubgroup K L) (ϖK ^ k) =
      (QuotientGroup.mk' (fieldNormSubgroup K L) ϖK) ^ k :=
    map_zpow (QuotientGroup.mk' (fieldNormSubgroup K L)) ϖK k
  rw [← hpow m, ← hpow n,
    fieldNormQuotient_mk_eq_iff_residueDegree_dvd_valuation_difference
      K L vK vL residueDegree hformula hϖL hzero (ϖK ^ m) (ϖK ^ n),
    vK.val_uniformizer_zpow hϖK m,
    vK.val_uniformizer_zpow hϖK n]

theorem fieldNormQuotient_uniformizerClass_zpow_eq_one_iff
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖK : Kˣ} (hϖK : vK.IsUniformizer ϖK)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    (n : ℤ) :
    (QuotientGroup.mk' (fieldNormSubgroup K L) ϖK) ^ n = 1 ↔
      (residueDegree : ℤ) ∣ n := by
  have hpow : QuotientGroup.mk' (fieldNormSubgroup K L) (ϖK ^ n) =
      (QuotientGroup.mk' (fieldNormSubgroup K L) ϖK) ^ n :=
    map_zpow (QuotientGroup.mk' (fieldNormSubgroup K L)) ϖK n
  rw [← hpow,
    fieldNormQuotient_mk_eq_one_iff_residueDegree_dvd_val
      K L vK vL residueDegree hformula hϖL hzero (ϖK ^ n),
    vK.val_uniformizer_zpow hϖK n]

theorem fieldNormQuotient_uniformizerClass_zpow_residueDegree_eq_one
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖK : Kˣ} (hϖK : vK.IsUniformizer ϖK)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L) :
    (QuotientGroup.mk' (fieldNormSubgroup K L) ϖK) ^
        (residueDegree : ℤ) = 1 := by
  rw [fieldNormQuotient_uniformizerClass_zpow_eq_one_iff
      K L vK vL residueDegree hformula hϖK hϖL hzero
      (residueDegree : ℤ)]

theorem fieldNormQuotient_generated_by_uniformizerClass
    (vK : MultiplicativeIntegerValuation Kˣ)
    {ϖK : Kˣ} (hϖK : vK.IsUniformizer ϖK)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    (q : Kˣ ⧸ fieldNormSubgroup K L) :
    ∃ n : ℤ,
      q = (QuotientGroup.mk' (fieldNormSubgroup K L) ϖK) ^ n := by
  refine QuotientGroup.induction_on q ?_
  intro x
  change ∃ n : ℤ,
    QuotientGroup.mk' (fieldNormSubgroup K L) x =
      (QuotientGroup.mk' (fieldNormSubgroup K L) ϖK) ^ n
  exact ⟨vK.val x,
    fieldNormQuotient_mk_eq_uniformizerClass_zpow_val
      K L vK hϖK hzero x⟩

theorem fieldNormQuotient_closure_uniformizerClass_eq_top
    (vK : MultiplicativeIntegerValuation Kˣ)
    {ϖK : Kˣ} (hϖK : vK.IsUniformizer ϖK)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L) :
    Subgroup.closure
        ({QuotientGroup.mk' (fieldNormSubgroup K L) ϖK} :
          Set (Kˣ ⧸ fieldNormSubgroup K L)) =
      ⊤ := by
  apply le_antisymm
  · exact le_top
  · intro q hq
    rcases fieldNormQuotient_generated_by_uniformizerClass
        K L vK hϖK hzero q with
      ⟨n, hqpow⟩
    rw [hqpow]
    exact Subgroup.zpow_mem
      (Subgroup.closure
        ({QuotientGroup.mk' (fieldNormSubgroup K L) ϖK} :
          Set (Kˣ ⧸ fieldNormSubgroup K L)))
      (Subgroup.subset_closure (by simp)) n

theorem fieldNormSubgroup_eq_top_of_residueDegree_eq_one
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    (hres : residueDegree = 1) :
    fieldNormSubgroup K L = ⊤ := by
  ext x
  constructor
  · intro _
    simp
  · intro _
    exact
      fieldNormSubgroup_mem_of_residueDegree_dvd_val_of_zeroSubgroup_le
        K L vK vL residueDegree hformula hϖL hzero
        (by rw [hres]; exact one_dvd (vK.val x))

theorem fieldNormUnits_surjective_of_residueDegree_eq_one
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    (hres : residueDegree = 1) :
    Function.Surjective (normUnits K L) := by
  rw [← fieldNormSubgroup_eq_top_iff K L]
  exact fieldNormSubgroup_eq_top_of_residueDegree_eq_one
    K L vK vL residueDegree hformula hϖL hzero hres

theorem fieldNormUnits_surjective_iff_residueDegree_eq_one
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖK : Kˣ} (hϖK : vK.IsUniformizer ϖK)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L) :
    Function.Surjective (normUnits K L) ↔ residueDegree = 1 := by
  constructor
  · intro hsurj
    have hvalϖK : vK.val ϖK = 1 := hϖK
    rcases hsurj ϖK with ⟨z, hz⟩
    have hmem : ϖK ∈ fieldNormSubgroup K L := ⟨z, hz⟩
    have hdiv : (residueDegree : ℤ) ∣ (1 : ℤ) := by
      simpa [hvalϖK] using
        fieldNormSubgroup_residueDegree_dvd_val_of_mem
          K L vK vL residueDegree hformula hmem
    have hInt : (residueDegree : ℤ) = 1 :=
      Int.eq_one_of_dvd_one (by exact_mod_cast Nat.zero_le residueDegree) hdiv
    exact_mod_cast hInt
  · intro hres
    exact fieldNormUnits_surjective_of_residueDegree_eq_one
      K L vK vL residueDegree hformula hϖL hzero hres

theorem fieldNormSubgroup_eq_top_iff_residueDegree_eq_one
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖK : Kˣ} (hϖK : vK.IsUniformizer ϖK)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L) :
    fieldNormSubgroup K L = ⊤ ↔ residueDegree = 1 := by
  rw [fieldNormSubgroup_eq_top_iff K L]
  exact fieldNormUnits_surjective_iff_residueDegree_eq_one
    K L vK vL residueDegree hformula hϖK hϖL hzero

theorem fieldNormQuotient_eq_one_of_residueDegree_eq_one
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    (hres : residueDegree = 1)
    (q : Kˣ ⧸ fieldNormSubgroup K L) :
    q = 1 := by
  rcases QuotientGroup.mk'_surjective (fieldNormSubgroup K L) q with
    ⟨x, rfl⟩
  exact (fieldNormQuotient_mk_eq_one_iff_residueDegree_dvd_val
    K L vK vL residueDegree hformula hϖL hzero x).2
      (by rw [hres]; exact one_dvd (vK.val x))

theorem fieldNormQuotient_eq_of_residueDegree_eq_one
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L)
    (hres : residueDegree = 1)
    (q r : Kˣ ⧸ fieldNormSubgroup K L) :
    q = r := by
  rw [fieldNormQuotient_eq_one_of_residueDegree_eq_one
      K L vK vL residueDegree hformula hϖL hzero hres q,
    fieldNormQuotient_eq_one_of_residueDegree_eq_one
      K L vK vL residueDegree hformula hϖL hzero hres r]

theorem fieldNormQuotient_forall_eq_one_iff_residueDegree_eq_one
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    {ϖK : Kˣ} (hϖK : vK.IsUniformizer ϖK)
    {ϖL : Lˣ} (hϖL : vL.IsUniformizer ϖL)
    (hzero : vK.zeroSubgroup ≤ fieldNormSubgroup K L) :
    (∀ q : Kˣ ⧸ fieldNormSubgroup K L, q = 1) ↔ residueDegree = 1 := by
  constructor
  · intro hq
    have hvalϖK : vK.val ϖK = 1 := hϖK
    have hclass :
        QuotientGroup.mk' (fieldNormSubgroup K L) ϖK = 1 :=
      hq (QuotientGroup.mk' (fieldNormSubgroup K L) ϖK)
    have hdiv : (residueDegree : ℤ) ∣ (1 : ℤ) := by
      simpa [hvalϖK] using
        (fieldNormQuotient_mk_eq_one_iff_residueDegree_dvd_val
          K L vK vL residueDegree hformula hϖL hzero ϖK).1 hclass
    have hInt : (residueDegree : ℤ) = 1 :=
      Int.eq_one_of_dvd_one (by exact_mod_cast Nat.zero_le residueDegree) hdiv
    exact_mod_cast hInt
  · intro hres q
    exact fieldNormQuotient_eq_one_of_residueDegree_eq_one
      K L vK vL residueDegree hformula hϖL hzero hres q

abbrev fieldNormMapsFiltrationLevels
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ) : Prop :=
  ∀ n {x : Lˣ}, x ∈ UL.principalUnitSubgroup n →
    normUnits K L x ∈ UK.principalUnitSubgroup (targetLevel n)

theorem valuedFieldNorm_mapsFiltrationLevels_iff
    (vK : MultiplicativeIntegerValuation Kˣ)
    (vL : MultiplicativeIntegerValuation Lˣ)
    (residueDegree : ℕ)
    (hformula :
      ∀ x : Lˣ, vK.val (normUnits K L x) =
        (residueDegree : ℤ) * vL.val x)
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ) :
    ValuedNorm.MapsFiltrationLevels
        (valuedFieldNorm K L vK vL residueDegree hformula)
        UK UL targetLevel ↔
      fieldNormMapsFiltrationLevels K L UK UL targetLevel :=
  Iff.rfl

theorem fieldNormMapsFiltrationLevels_of_le
    {UK : AntitoneSubgroupFiltration Kˣ} {UL : AntitoneSubgroupFiltration Lˣ}
    {targetLevel targetLevel' : ℕ → ℕ}
    (hN : fieldNormMapsFiltrationLevels K L UK UL targetLevel)
    (hle : ∀ n, targetLevel' n ≤ targetLevel n) :
    fieldNormMapsFiltrationLevels K L UK UL targetLevel' := by
  intro n x hx
  exact UK.mem_of_mem_of_le (hle n) (hN n hx)

def fieldNormMapLevelOfMapsFiltrationLevels
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ)
    (hN : fieldNormMapsFiltrationLevels K L UK UL targetLevel) (n : ℕ) :
    UL.principalUnitSubgroup n →*
      UK.principalUnitSubgroup (targetLevel n) where
  toFun x := ⟨normUnits K L x.1, hN n x.2⟩
  map_one' := by
    apply Subtype.ext
    exact (normUnits K L).map_one
  map_mul' x y := by
    apply Subtype.ext
    exact (normUnits K L).map_mul x.1 y.1

@[simp] theorem fieldNormMapLevelOfMapsFiltrationLevels_apply
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ)
    (hN : fieldNormMapsFiltrationLevels K L UK UL targetLevel) (n : ℕ)
    (x : UL.principalUnitSubgroup n) :
    (fieldNormMapLevelOfMapsFiltrationLevels K L UK UL targetLevel hN n x :
        Kˣ) =
      normUnits K L x.1 :=
  rfl

def fieldNormFiltrationQuotientMap
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ)
    (hN : fieldNormMapsFiltrationLevels K L UK UL targetLevel) (n : ℕ)
    [(UL.principalUnitSubgroup n).Normal]
    [(UK.principalUnitSubgroup (targetLevel n)).Normal] :
    Lˣ ⧸ UL.principalUnitSubgroup n →*
      Kˣ ⧸ UK.principalUnitSubgroup (targetLevel n) :=
  QuotientGroup.map (UL.principalUnitSubgroup n)
    (UK.principalUnitSubgroup (targetLevel n)) (normUnits K L) (by
      intro x hx
      exact hN n hx)

@[simp] theorem fieldNormFiltrationQuotientMap_apply_mk
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ)
    (hN : fieldNormMapsFiltrationLevels K L UK UL targetLevel) (n : ℕ)
    [(UL.principalUnitSubgroup n).Normal]
    [(UK.principalUnitSubgroup (targetLevel n)).Normal] (x : Lˣ) :
    fieldNormFiltrationQuotientMap K L UK UL targetLevel hN n
        (QuotientGroup.mk x) =
      QuotientGroup.mk (normUnits K L x) :=
  rfl

@[simp] theorem fieldNormFiltrationQuotientMap_apply_mk'
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ)
    (hN : fieldNormMapsFiltrationLevels K L UK UL targetLevel) (n : ℕ)
    [(UL.principalUnitSubgroup n).Normal]
    [(UK.principalUnitSubgroup (targetLevel n)).Normal] (x : Lˣ) :
    fieldNormFiltrationQuotientMap K L UK UL targetLevel hN n
        (QuotientGroup.mk' (UL.principalUnitSubgroup n) x) =
      QuotientGroup.mk' (UK.principalUnitSubgroup (targetLevel n))
        (normUnits K L x) :=
  rfl

theorem fieldNormFiltrationQuotientMap_mk_eq_one_iff
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ)
    (hN : fieldNormMapsFiltrationLevels K L UK UL targetLevel) (n : ℕ)
    [(UL.principalUnitSubgroup n).Normal]
    [(UK.principalUnitSubgroup (targetLevel n)).Normal] (x : Lˣ) :
    fieldNormFiltrationQuotientMap K L UK UL targetLevel hN n
        (QuotientGroup.mk' (UL.principalUnitSubgroup n) x) = 1 ↔
      normUnits K L x ∈
        UK.principalUnitSubgroup (targetLevel n) := by
  rw [fieldNormFiltrationQuotientMap_apply_mk']
  exact UK.quotient_principalUnitSubgroup_mk_eq_one_iff
    (targetLevel n) (normUnits K L x)

theorem fieldNormFiltrationQuotientMap_mk_eq_iff_div_mem
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ)
    (hN : fieldNormMapsFiltrationLevels K L UK UL targetLevel) (n : ℕ)
    [(UL.principalUnitSubgroup n).Normal]
    [(UK.principalUnitSubgroup (targetLevel n)).Normal] (x y : Lˣ) :
    fieldNormFiltrationQuotientMap K L UK UL targetLevel hN n
        (QuotientGroup.mk' (UL.principalUnitSubgroup n) x) =
      fieldNormFiltrationQuotientMap K L UK UL targetLevel hN n
        (QuotientGroup.mk' (UL.principalUnitSubgroup n) y) ↔
      normUnits K L (x / y) ∈
        UK.principalUnitSubgroup (targetLevel n) := by
  rw [fieldNormFiltrationQuotientMap_apply_mk',
    fieldNormFiltrationQuotientMap_apply_mk']
  rw [(normUnits K L).map_div x y]
  exact
    (UK.quotient_principalUnitSubgroup_mk_eq_iff_div_mem
      (targetLevel n) (normUnits K L x) (normUnits K L y))

theorem fieldNormFiltrationQuotientMap_mk_eq_iff_inv_mul_mem
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ)
    (hN : fieldNormMapsFiltrationLevels K L UK UL targetLevel) (n : ℕ)
    [(UL.principalUnitSubgroup n).Normal]
    [(UK.principalUnitSubgroup (targetLevel n)).Normal] (x y : Lˣ) :
    fieldNormFiltrationQuotientMap K L UK UL targetLevel hN n
        (QuotientGroup.mk' (UL.principalUnitSubgroup n) x) =
      fieldNormFiltrationQuotientMap K L UK UL targetLevel hN n
        (QuotientGroup.mk' (UL.principalUnitSubgroup n) y) ↔
      normUnits K L (y⁻¹ * x) ∈
        UK.principalUnitSubgroup (targetLevel n) := by
  rw [fieldNormFiltrationQuotientMap_mk_eq_iff_div_mem
      K L UK UL targetLevel hN n x y,
    (normUnits K L).map_div x y,
    UK.principalUnitSubgroup_div_mem_iff_inv_mul_mem
      (targetLevel n) (normUnits K L x) (normUnits K L y)]
  simp [mul_comm]

theorem fieldNormFiltrationQuotientMap_surjective_iff_exists_div_mem
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ)
    (hN : fieldNormMapsFiltrationLevels K L UK UL targetLevel) (n : ℕ)
    [(UL.principalUnitSubgroup n).Normal]
    [(UK.principalUnitSubgroup (targetLevel n)).Normal] :
    Function.Surjective
      (fieldNormFiltrationQuotientMap K L UK UL targetLevel hN n) ↔
      ∀ y : Kˣ, ∃ x : Lˣ,
        normUnits K L x / y ∈
          UK.principalUnitSubgroup (targetLevel n) := by
  constructor
  · intro hsurj y
    rcases hsurj (QuotientGroup.mk y) with ⟨q, hq⟩
    revert hq
    refine QuotientGroup.induction_on q ?_
    intro x hq
    rw [fieldNormFiltrationQuotientMap_apply_mk] at hq
    exact ⟨x,
      (QuotientGroup.eq_iff_div_mem
        (N := UK.principalUnitSubgroup (targetLevel n))
        (x := normUnits K L x) (y := y)).1 hq⟩
  · intro h yq
    refine QuotientGroup.induction_on yq ?_
    intro y
    rcases h y with ⟨x, hx⟩
    refine ⟨QuotientGroup.mk x, ?_⟩
    rw [fieldNormFiltrationQuotientMap_apply_mk]
    exact
      (QuotientGroup.eq_iff_div_mem
        (N := UK.principalUnitSubgroup (targetLevel n))
        (x := normUnits K L x) (y := y)).2 hx

theorem fieldNormFiltrationQuotientMap_surjective_of_exists_div_mem
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ)
    (hN : fieldNormMapsFiltrationLevels K L UK UL targetLevel) (n : ℕ)
    [(UL.principalUnitSubgroup n).Normal]
    [(UK.principalUnitSubgroup (targetLevel n)).Normal]
    (hLift : ∀ y : Kˣ, ∃ x : Lˣ,
      normUnits K L x / y ∈
        UK.principalUnitSubgroup (targetLevel n)) :
    Function.Surjective
      (fieldNormFiltrationQuotientMap K L UK UL targetLevel hN n) :=
  (fieldNormFiltrationQuotientMap_surjective_iff_exists_div_mem
    K L UK UL targetLevel hN n).2 hLift

def fieldNormFiltrationPreimageSubgroup
    (UK : AntitoneSubgroupFiltration Kˣ) (targetLevel : ℕ → ℕ) (n : ℕ) :
    Subgroup Lˣ :=
  (UK.principalUnitSubgroup (targetLevel n)).comap (normUnits K L)

@[simp] theorem mem_fieldNormFiltrationPreimageSubgroup_iff
    (UK : AntitoneSubgroupFiltration Kˣ) (targetLevel : ℕ → ℕ) (n : ℕ)
    (x : Lˣ) :
    x ∈ fieldNormFiltrationPreimageSubgroup K L UK targetLevel n ↔
      normUnits K L x ∈
        UK.principalUnitSubgroup (targetLevel n) :=
  Iff.rfl

theorem principalUnitSubgroup_le_fieldNormFiltrationPreimageSubgroup
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ)
    (hN : fieldNormMapsFiltrationLevels K L UK UL targetLevel) (n : ℕ) :
    UL.principalUnitSubgroup n ≤
      fieldNormFiltrationPreimageSubgroup K L UK targetLevel n := by
  intro x hx
  exact hN n hx

instance fieldNormFiltrationPreimageSubgroup_normal
    (UK : AntitoneSubgroupFiltration Kˣ) (targetLevel : ℕ → ℕ) (n : ℕ)
    [(UK.principalUnitSubgroup (targetLevel n)).Normal] :
    (fieldNormFiltrationPreimageSubgroup K L UK targetLevel n).Normal := by
  dsimp [fieldNormFiltrationPreimageSubgroup]
  infer_instance

def fieldNormFiltrationPreimageClassInQuotient
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ) (n : ℕ)
    [(UL.principalUnitSubgroup n).Normal] :
    Subgroup (Lˣ ⧸ UL.principalUnitSubgroup n) :=
  Subgroup.map (QuotientGroup.mk' (UL.principalUnitSubgroup n))
    (fieldNormFiltrationPreimageSubgroup K L UK targetLevel n)

instance fieldNormFiltrationPreimageClassInQuotient_normal
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ) (n : ℕ)
    [(UL.principalUnitSubgroup n).Normal]
    [(UK.principalUnitSubgroup (targetLevel n)).Normal] :
    (fieldNormFiltrationPreimageClassInQuotient
      K L UK UL targetLevel n).Normal := by
  dsimp [fieldNormFiltrationPreimageClassInQuotient]
  infer_instance

theorem mem_fieldNormFiltrationPreimageClassInQuotient_iff
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ) (n : ℕ)
    [(UL.principalUnitSubgroup n).Normal]
    (q : Lˣ ⧸ UL.principalUnitSubgroup n) :
    q ∈ fieldNormFiltrationPreimageClassInQuotient
        K L UK UL targetLevel n ↔
      ∃ x : Lˣ,
        x ∈ fieldNormFiltrationPreimageSubgroup K L UK targetLevel n ∧
        QuotientGroup.mk' (UL.principalUnitSubgroup n) x = q :=
  Iff.rfl

theorem mem_fieldNormFiltrationPreimageClassInQuotient_iff_exists_norm_mem
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ) (n : ℕ)
    [(UL.principalUnitSubgroup n).Normal]
    (q : Lˣ ⧸ UL.principalUnitSubgroup n) :
    q ∈ fieldNormFiltrationPreimageClassInQuotient
        K L UK UL targetLevel n ↔
      ∃ x : Lˣ,
        normUnits K L x ∈
          UK.principalUnitSubgroup (targetLevel n) ∧
        QuotientGroup.mk' (UL.principalUnitSubgroup n) x = q := by
  rw [mem_fieldNormFiltrationPreimageClassInQuotient_iff
    K L UK UL targetLevel n q]
  rfl

theorem fieldNormFiltrationPreimageClassInQuotient_mk_mem
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ) {n : ℕ}
    [(UL.principalUnitSubgroup n).Normal] {x : Lˣ}
    (hx : x ∈ fieldNormFiltrationPreimageSubgroup K L UK targetLevel n) :
    QuotientGroup.mk' (UL.principalUnitSubgroup n) x ∈
      fieldNormFiltrationPreimageClassInQuotient K L UK UL targetLevel n :=
  Subgroup.mem_map_of_mem (QuotientGroup.mk' (UL.principalUnitSubgroup n)) hx

theorem fieldNormFiltrationQuotientMap_ker_eq_preimageClass
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ)
    (hN : fieldNormMapsFiltrationLevels K L UK UL targetLevel) (n : ℕ)
    [(UL.principalUnitSubgroup n).Normal]
    [(UK.principalUnitSubgroup (targetLevel n)).Normal] :
    (fieldNormFiltrationQuotientMap K L UK UL targetLevel hN n).ker =
      fieldNormFiltrationPreimageClassInQuotient
        K L UK UL targetLevel n := by
  exact QuotientGroup.ker_map (UL.principalUnitSubgroup n)
    (UK.principalUnitSubgroup (targetLevel n)) (normUnits K L)
    (by intro x hx; exact hN n hx)

theorem fieldNormFiltrationQuotientMap_eq_one_iff_mem_preimageClass
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ)
    (hN : fieldNormMapsFiltrationLevels K L UK UL targetLevel) (n : ℕ)
    [(UL.principalUnitSubgroup n).Normal]
    [(UK.principalUnitSubgroup (targetLevel n)).Normal]
    (q : Lˣ ⧸ UL.principalUnitSubgroup n) :
    fieldNormFiltrationQuotientMap K L UK UL targetLevel hN n q = 1 ↔
      q ∈ fieldNormFiltrationPreimageClassInQuotient
        K L UK UL targetLevel n := by
  rw [← MonoidHom.mem_ker,
    fieldNormFiltrationQuotientMap_ker_eq_preimageClass
      K L UK UL targetLevel hN n]

noncomputable def fieldNormFiltrationQuotientModuloPreimageClassEquivRange
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ)
    (hN : fieldNormMapsFiltrationLevels K L UK UL targetLevel) (n : ℕ)
    [(UL.principalUnitSubgroup n).Normal]
    [(UK.principalUnitSubgroup (targetLevel n)).Normal] :
    (Lˣ ⧸ UL.principalUnitSubgroup n) ⧸
        fieldNormFiltrationPreimageClassInQuotient
          K L UK UL targetLevel n ≃*
      (fieldNormFiltrationQuotientMap K L UK UL targetLevel hN n).range :=
  (QuotientGroup.quotientMulEquivOfEq
      (fieldNormFiltrationQuotientMap_ker_eq_preimageClass
        K L UK UL targetLevel hN n).symm).trans
    (QuotientGroup.quotientKerEquivRange
      (fieldNormFiltrationQuotientMap K L UK UL targetLevel hN n))

@[simp] theorem fieldNormFiltrationQuotientModuloPreimageClassEquivRange_mk
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ)
    (hN : fieldNormMapsFiltrationLevels K L UK UL targetLevel) (n : ℕ)
    [(UL.principalUnitSubgroup n).Normal]
    [(UK.principalUnitSubgroup (targetLevel n)).Normal]
    (q : Lˣ ⧸ UL.principalUnitSubgroup n) :
    fieldNormFiltrationQuotientModuloPreimageClassEquivRange
        K L UK UL targetLevel hN n
        (QuotientGroup.mk'
          (fieldNormFiltrationPreimageClassInQuotient
            K L UK UL targetLevel n) q) =
      (fieldNormFiltrationQuotientMap
        K L UK UL targetLevel hN n).rangeRestrict q :=
  rfl

@[simp] theorem coe_fieldNormFiltrationQuotientModuloPreimageClassEquivRange_mk
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ)
    (hN : fieldNormMapsFiltrationLevels K L UK UL targetLevel) (n : ℕ)
    [(UL.principalUnitSubgroup n).Normal]
    [(UK.principalUnitSubgroup (targetLevel n)).Normal]
    (q : Lˣ ⧸ UL.principalUnitSubgroup n) :
    ((fieldNormFiltrationQuotientModuloPreimageClassEquivRange
        K L UK UL targetLevel hN n
        (QuotientGroup.mk'
          (fieldNormFiltrationPreimageClassInQuotient
            K L UK UL targetLevel n) q) :
      (fieldNormFiltrationQuotientMap
        K L UK UL targetLevel hN n).range) :
        Kˣ ⧸ UK.principalUnitSubgroup (targetLevel n)) =
      fieldNormFiltrationQuotientMap K L UK UL targetLevel hN n q := by
  rw [fieldNormFiltrationQuotientModuloPreimageClassEquivRange_mk]
  rfl

noncomputable def fieldNormFiltrationQuotientModuloPreimageClassEquivTarget
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ)
    (hN : fieldNormMapsFiltrationLevels K L UK UL targetLevel) (n : ℕ)
    [(UL.principalUnitSubgroup n).Normal]
    [(UK.principalUnitSubgroup (targetLevel n)).Normal]
    (hSurj : Function.Surjective
      (fieldNormFiltrationQuotientMap K L UK UL targetLevel hN n)) :
    (Lˣ ⧸ UL.principalUnitSubgroup n) ⧸
        fieldNormFiltrationPreimageClassInQuotient
          K L UK UL targetLevel n ≃*
      Kˣ ⧸ UK.principalUnitSubgroup (targetLevel n) :=
  (QuotientGroup.quotientMulEquivOfEq
      (fieldNormFiltrationQuotientMap_ker_eq_preimageClass
        K L UK UL targetLevel hN n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (φ := fieldNormFiltrationQuotientMap
        K L UK UL targetLevel hN n) hSurj)

@[simp] theorem fieldNormFiltrationQuotientModuloPreimageClassEquivTarget_mk
    (UK : AntitoneSubgroupFiltration Kˣ) (UL : AntitoneSubgroupFiltration Lˣ)
    (targetLevel : ℕ → ℕ)
    (hN : fieldNormMapsFiltrationLevels K L UK UL targetLevel) (n : ℕ)
    [(UL.principalUnitSubgroup n).Normal]
    [(UK.principalUnitSubgroup (targetLevel n)).Normal]
    (hSurj : Function.Surjective
      (fieldNormFiltrationQuotientMap K L UK UL targetLevel hN n))
    (q : Lˣ ⧸ UL.principalUnitSubgroup n) :
    fieldNormFiltrationQuotientModuloPreimageClassEquivTarget
        K L UK UL targetLevel hN n hSurj
        (QuotientGroup.mk'
          (fieldNormFiltrationPreimageClassInQuotient
            K L UK UL targetLevel n) q) =
      fieldNormFiltrationQuotientMap K L UK UL targetLevel hN n q := by
  rw [fieldNormFiltrationQuotientModuloPreimageClassEquivTarget,
    QuotientGroup.quotientKerEquivOfSurjective,
    QuotientGroup.quotientKerEquivOfRightInverse]
  exact QuotientGroup.kerLift_mk
    (φ := fieldNormFiltrationQuotientMap
      K L UK UL targetLevel hN n) q

end DiscreteValuationField

end

end LocalFieldTheory
end


-- ValuedFieldTheory.LocalField.NonarchimedeanLocalField.Valuation
section
namespace LocalFieldTheory

noncomputable section

universe u

namespace IsNonarchimedeanLocalField

open DiscreteValuationField
open scoped ValuativeRel

theorem valuation_integer_membership
    (K : Type u) [Field K] [ValuativeRel K] (x : K) :
    x ∈ 𝒪[K] ↔ ValuativeRel.valuation K x ≤ 1 :=
  (Valuation.mem_integer_iff (ValuativeRel.valuation K) x).symm

def multiplicativeIntegerValuation
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    MultiplicativeIntegerValuation Kˣ where
  val x := LocalFieldTheory.IsNonarchimedeanLocalField.v K (Additive.ofMul x)
  map_one := by
    exact LocalFieldTheory.IsNonarchimedeanLocalField.v_one K
  map_mul x y := by
    exact LocalFieldTheory.IsNonarchimedeanLocalField.v_mul K x y

@[simp] theorem multiplicativeIntegerValuation_val
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (x : Kˣ) :
    (multiplicativeIntegerValuation K).val x =
      LocalFieldTheory.IsNonarchimedeanLocalField.v K (Additive.ofMul x) :=
  rfl

theorem multiplicativeIntegerValuation_surjective
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    Function.Surjective (multiplicativeIntegerValuation K).val := by
  intro n
  rcases LocalFieldTheory.IsNonarchimedeanLocalField.v_surjective K n with ⟨x, hx⟩
  refine ⟨Additive.toMul x, ?_⟩
  simpa [multiplicativeIntegerValuation] using hx

theorem multiplicativeIntegerValuation_exists_uniformizer
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ∃ ϖ : Kˣ, (multiplicativeIntegerValuation K).IsUniformizer ϖ :=
  (multiplicativeIntegerValuation K).exists_uniformizer_of_surjective
    (multiplicativeIntegerValuation_surjective K)

end IsNonarchimedeanLocalField

end
end LocalFieldTheory
end


-- ValuedFieldTheory.LocalField.NonarchimedeanLocalField.GaloisIntegerRing
section
namespace LocalFieldTheory

noncomputable section

universe u

open scoped ValuativeRel

theorem galoisGroup_mem_integerRing_of_isIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (σ : Gal(L / K)) (x : 𝒪[L]) :
    σ (x : L) ∈ 𝒪[L] := by
  have hx : IsIntegral 𝒪[K] ((x : 𝒪[L]) : L) :=
    (IsIntegralClosure.isIntegral_iff (A := 𝒪[L]) (R := 𝒪[K]) (B := L)).2
      ⟨x, rfl⟩
  have hσ : IsIntegral 𝒪[K] (σ ((x : 𝒪[L]) : L)) :=
    IsIntegral.map σ.toAlgHom hx
  rcases (IsIntegralClosure.isIntegral_iff (A := 𝒪[L]) (R := 𝒪[K]) (B := L)).1 hσ
    with ⟨y, hy⟩
  exact hy ▸ y.2

def galoisGroupIntegerRingEquivOfIsIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] (σ : Gal(L / K)) :
    𝒪[L] ≃+* 𝒪[L] where
  toFun x :=
    ⟨σ (x : L), galoisGroup_mem_integerRing_of_isIntegralClosure K L σ x⟩
  invFun x :=
    ⟨σ.symm (x : L), galoisGroup_mem_integerRing_of_isIntegralClosure K L σ.symm x⟩
  left_inv := by
    intro x
    ext
    simp
  right_inv := by
    intro x
    ext
    simp
  map_mul' := by
    intro x y
    ext
    simp
  map_add' := by
    intro x y
    ext
    simp

@[simp]
theorem galoisGroupIntegerRingEquivOfIsIntegralClosure_apply
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (σ : Gal(L / K)) (x : 𝒪[L]) :
    ((galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ x : 𝒪[L]) : L) =
      σ (x : L) :=
  rfl

@[simp]
theorem galoisGroupIntegerRingEquivOfIsIntegralClosure_symm_apply
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (σ : Gal(L / K)) (x : 𝒪[L]) :
    (((galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ).symm x : 𝒪[L]) : L) =
      σ.symm (x : L) :=
  rfl

def galoisGroupIntegerRingEquivHomOfIsIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    Gal(L / K) →* (𝒪[L] ≃+* 𝒪[L]) where
  toFun := galoisGroupIntegerRingEquivOfIsIntegralClosure K L
  map_one' := by
    ext x
    rfl
  map_mul' := by
    intro σ τ
    ext x
    rfl

abbrev galoisGroupIntegerRingMulSemiringActionOfIsIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    MulSemiringAction (Gal(L / K)) 𝒪[L] :=
  MulSemiringAction.compHom 𝒪[L] (galoisGroupIntegerRingEquivHomOfIsIntegralClosure K L)

theorem galoisGroupIntegerRingEquivOfIsIntegralClosure_integerRingMap
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (σ : Gal(L / K)) (x : 𝒪[K]) :
    galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ
        (integerRingMapOfValuationExtension K L x) =
      integerRingMapOfValuationExtension K L x := by
  ext
  change σ (algebraMap K L (x : K)) = algebraMap K L (x : K)
  exact σ.commutes (x : K)

theorem galoisGroupIntegerRingMulSemiringActionOfIsIntegralClosure_integerRingMap
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (σ : Gal(L / K)) (x : 𝒪[K]) :
    letI := galoisGroupIntegerRingMulSemiringActionOfIsIntegralClosure K L
    σ • integerRingMapOfValuationExtension K L x =
      integerRingMapOfValuationExtension K L x := by
  change galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ
      (integerRingMapOfValuationExtension K L x) =
    integerRingMapOfValuationExtension K L x
  exact galoisGroupIntegerRingEquivOfIsIntegralClosure_integerRingMap K L σ x

theorem galoisGroupIntegerRingSMulCommClassOfIsIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    letI := galoisGroupIntegerRingMulSemiringActionOfIsIntegralClosure K L
    SMulCommClass (Gal(L / K)) 𝒪[K] 𝒪[L] := by
  let := galoisGroupIntegerRingMulSemiringActionOfIsIntegralClosure K L
  refine ⟨?_⟩
  intro σ x y
  rw [Algebra.smul_def, Algebra.smul_def]
  change galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ
      (algebraMap 𝒪[K] 𝒪[L] x * y) =
    algebraMap 𝒪[K] 𝒪[L] x *
      galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ y
  rw [map_mul]
  have hx : galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ
      (algebraMap 𝒪[K] 𝒪[L] x) = algebraMap 𝒪[K] 𝒪[L] x := by
    simpa [integerRingMapOfValuationExtension] using
      galoisGroupIntegerRingEquivOfIsIntegralClosure_integerRingMap K L σ x
  rw [hx]

theorem galoisGroupIntegerRingFieldSMulDistribClassOfIsIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    letI := galoisGroupIntegerRingMulSemiringActionOfIsIntegralClosure K L
    SMulDistribClass (Gal(L / K)) 𝒪[L] L := by
  let := galoisGroupIntegerRingMulSemiringActionOfIsIntegralClosure K L
  refine ⟨?_⟩
  intro σ r s
  change σ (((r : 𝒪[L]) : L) * s) =
    ((galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ r : 𝒪[L]) : L) * σ s
  rw [map_mul]
  rw [galoisGroupIntegerRingEquivOfIsIntegralClosure_apply]

theorem galoisGroupIntegerRing_isGaloisGroup_of_isIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    letI := galoisGroupIntegerRingMulSemiringActionOfIsIntegralClosure K L
    IsGaloisGroup (Gal(L / K)) 𝒪[K] 𝒪[L] := by
  let := galoisGroupIntegerRingMulSemiringActionOfIsIntegralClosure K L
  let := galoisGroupIntegerRingFieldSMulDistribClassOfIsIntegralClosure K L
  let : Algebra.IsIntegral 𝒪[K] 𝒪[L] :=
    IsIntegralClosure.isIntegral_algebra 𝒪[K] L
  exact IsGaloisGroup.of_isFractionRing (Gal(L / K)) 𝒪[K] 𝒪[L] K L

abbrev galoisGroupIntegerRingIdealDistribMulActionOfIsIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    DistribMulAction (Gal(L / K)) (Ideal 𝒪[L]) := by
  letI := galoisGroupIntegerRingMulSemiringActionOfIsIntegralClosure K L
  exact Ideal.pointwiseDistribMulAction

abbrev galoisGroupIntegerRingIdealMulActionOfIsIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    MulAction (Gal(L / K)) (Ideal 𝒪[L]) := by
  exact (galoisGroupIntegerRingIdealDistribMulActionOfIsIntegralClosure K L).toMulAction

theorem galoisGroupIntegerRingAction_map_maximalIdeal_of_isIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (σ : Gal(L / K)) :
    Ideal.map (@MulSemiringAction.toRingHom (Gal(L / K)) _ 𝒪[L] _
        (galoisGroupIntegerRingMulSemiringActionOfIsIntegralClosure K L) σ)
      (𝓂[L] : Ideal 𝒪[L]) =
      (𝓂[L] : Ideal 𝒪[L]) := by
  change Ideal.map
      (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ).toRingHom
      (𝓂[L] : Ideal 𝒪[L]) =
    (𝓂[L] : Ideal 𝒪[L])
  exact integerRingEquiv_map_maximalIdeal L
    (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ)

theorem galoisGroupIntegerRingAction_mem_maximalIdeal_stabilizer_of_isIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (σ : Gal(L / K)) :
    σ ∈ @MulAction.stabilizer (Gal(L / K)) (Ideal 𝒪[L]) _
      (galoisGroupIntegerRingIdealMulActionOfIsIntegralClosure K L)
      (𝓂[L] : Ideal 𝒪[L]) := by
  rw [@MulAction.mem_stabilizer_iff (Gal(L / K)) (Ideal 𝒪[L]) _
    (galoisGroupIntegerRingIdealMulActionOfIsIntegralClosure K L)]
  change Ideal.map (@MulSemiringAction.toRingHom (Gal(L / K)) _ 𝒪[L] _
      (galoisGroupIntegerRingMulSemiringActionOfIsIntegralClosure K L) σ)
        (𝓂[L] : Ideal 𝒪[L]) =
    (𝓂[L] : Ideal 𝒪[L])
  exact galoisGroupIntegerRingAction_map_maximalIdeal_of_isIntegralClosure K L σ

def galoisGroupMaximalIdealStabilizerHomOfIsIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    Gal(L / K) →* @MulAction.stabilizer (Gal(L / K)) (Ideal 𝒪[L]) _
      (galoisGroupIntegerRingIdealMulActionOfIsIntegralClosure K L)
      (𝓂[L] : Ideal 𝒪[L]) where
  toFun σ :=
    ⟨σ, galoisGroupIntegerRingAction_mem_maximalIdeal_stabilizer_of_isIntegralClosure K L σ⟩
  map_one' := by
    ext
    rfl
  map_mul' σ τ := by
    ext
    rfl

def galoisGroupPrincipalUnitsMapEquivOfIsIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (n : Nat) (σ : Gal(L / K)) :
    principalUnits L n ≃* principalUnits L n :=
  principalUnitsMapEquivOfIntegerRingEquiv L n
    (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ)

theorem galoisGroupPrincipalUnitsMapEquivOfIsIntegralClosure_apply
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (n : Nat) (σ : Gal(L / K)) (u : principalUnits L n) :
    ((galoisGroupPrincipalUnitsMapEquivOfIsIntegralClosure K L n σ u :
        principalUnits L n) : 𝒪[L]ˣ) =
      Units.mapEquiv
        (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ).toMulEquiv u.1 :=
  rfl

def galoisGroupPrincipalUnitsMapEquivHomOfIsIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (n : Nat) :
    Gal(L / K) →* (principalUnits L n ≃* principalUnits L n) where
  toFun := galoisGroupPrincipalUnitsMapEquivOfIsIntegralClosure K L n
  map_one' := by
    ext u
    rfl
  map_mul' := by
    intro σ τ
    ext u
    rfl

def galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (n : Nat) (σ : Gal(L / K)) :
    MaximalIdealPowSuccQuot L n ≃+ MaximalIdealPowSuccQuot L n :=
  maximalIdealPowSuccQuotMapEquivOfIntegerRingEquiv L n
    (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ)

theorem galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure_mk
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (n : Nat) (σ : Gal(L / K))
    (a : ((𝓂[L] ^ n : Ideal 𝒪[L]) : Type u)) :
    galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure K L n σ
        (maximalIdealPowSuccQuotMk L n a) =
      maximalIdealPowSuccQuotMk L n
        (maximalIdealPowMapEquivOfIntegerRingEquiv L n
          (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ) a) :=
  maximalIdealPowSuccQuotMapEquivOfIntegerRingEquiv_mk L n
    (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ) a

def galoisGroupMaximalIdealPowSuccQuotMapEquivHomOfIsIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (n : Nat) :
    Gal(L / K) →*
      Multiplicative
        (AddAut (MaximalIdealPowSuccQuot L n)) where
  toFun σ := Multiplicative.ofAdd
    (galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure K L n σ)
  map_one' := by
    ext x
    refine MaximalIdealPowSuccQuot.inductionOn n
      (motive := fun x =>
        galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure
            K L n 1 x = x)
      x ?_
    intro a
    rw [galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure_mk]
    rfl
  map_mul' := by
    intro σ τ
    ext x
    refine MaximalIdealPowSuccQuot.inductionOn n
      (motive := fun x =>
        galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure
            K L n (σ * τ) x =
          galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure
            K L n σ
            (galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure
              K L n τ x))
      x ?_
    intro a
    rw [galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure_mk]
    rw [galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure_mk,
      galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure_mk]
    rfl

abbrev galoisGroupMaximalIdealPowSuccQuotDistribMulActionOfIsIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (n : Nat) :
    DistribMulAction (Gal(L / K)) (MaximalIdealPowSuccQuot L n) where
  smul σ x := galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure K L n σ x
  one_smul := by
    intro x
    change galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure K L n 1 x = x
    have h := congrArg (fun e :
        Multiplicative (AddAut (MaximalIdealPowSuccQuot L n)) =>
          Multiplicative.toAdd e x)
      (map_one (galoisGroupMaximalIdealPowSuccQuotMapEquivHomOfIsIntegralClosure K L n))
    exact h
  mul_smul := by
    intro σ τ x
    change galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure K L n (σ * τ) x =
      galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure K L n σ
        (galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure K L n τ x)
    have h := congrArg (fun e :
        Multiplicative (AddAut (MaximalIdealPowSuccQuot L n)) =>
          Multiplicative.toAdd e x)
      (map_mul (galoisGroupMaximalIdealPowSuccQuotMapEquivHomOfIsIntegralClosure K L n) σ τ)
    exact h
  smul_zero := by
    intro σ
    exact map_zero (galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure K L n σ)
  smul_add := by
    intro σ x y
    exact map_add (galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure K L n σ) x y

theorem galoisGroupMaximalIdealPowSuccQuotDistribMulActionOfIsIntegralClosure_smul
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (n : Nat) (σ : Gal(L / K)) (x : MaximalIdealPowSuccQuot L n) :
    letI := galoisGroupMaximalIdealPowSuccQuotDistribMulActionOfIsIntegralClosure K L n
    σ • x = galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure K L n σ x :=
  rfl

abbrev galoisGroupMaximalIdealPowSuccQuotMultiplicativeMulDistribMulActionOfIsIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (n : Nat) :
    MulDistribMulAction (Gal(L / K)) (Multiplicative (MaximalIdealPowSuccQuot L n)) where
  smul σ x :=
    maximalIdealPowSuccQuotMultiplicativeMapEquivOfIntegerRingEquiv L n
      (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ) x
  one_smul := by
    intro x
    change maximalIdealPowSuccQuotMultiplicativeMapEquivOfIntegerRingEquiv L n
        (galoisGroupIntegerRingEquivOfIsIntegralClosure K L 1) x = x
    have h := congrArg (fun e :
        Multiplicative (AddAut (MaximalIdealPowSuccQuot L n)) =>
          Multiplicative.toAdd e (Multiplicative.toAdd x))
      (map_one (galoisGroupMaximalIdealPowSuccQuotMapEquivHomOfIsIntegralClosure K L n))
    exact congrArg Multiplicative.ofAdd h
  mul_smul := by
    intro σ τ x
    change maximalIdealPowSuccQuotMultiplicativeMapEquivOfIntegerRingEquiv L n
        (galoisGroupIntegerRingEquivOfIsIntegralClosure K L (σ * τ)) x =
      maximalIdealPowSuccQuotMultiplicativeMapEquivOfIntegerRingEquiv L n
        (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ)
        (maximalIdealPowSuccQuotMultiplicativeMapEquivOfIntegerRingEquiv L n
          (galoisGroupIntegerRingEquivOfIsIntegralClosure K L τ) x)
    have h := congrArg (fun e :
        Multiplicative (AddAut (MaximalIdealPowSuccQuot L n)) =>
          Multiplicative.toAdd e (Multiplicative.toAdd x))
      (map_mul (galoisGroupMaximalIdealPowSuccQuotMapEquivHomOfIsIntegralClosure K L n) σ τ)
    exact congrArg Multiplicative.ofAdd h
  smul_mul := by
    intro σ x y
    exact map_mul
      (maximalIdealPowSuccQuotMultiplicativeMapEquivOfIntegerRingEquiv L n
        (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ)) x y
  smul_one := by
    intro σ
    exact map_one
      (maximalIdealPowSuccQuotMultiplicativeMapEquivOfIntegerRingEquiv L n
        (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ))

theorem galoisGroupMaximalIdealPowSuccQuotMultiplicativeMulDistribMulActionOfIsIntegralClosure_smul
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (n : Nat) (σ : Gal(L / K))
    (x : Multiplicative (MaximalIdealPowSuccQuot L n)) :
    letI := galoisGroupMaximalIdealPowSuccQuotMultiplicativeMulDistribMulActionOfIsIntegralClosure
      K L n
    σ • x = maximalIdealPowSuccQuotMultiplicativeMapEquivOfIntegerRingEquiv L n
      (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ) x :=
  rfl

def galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (n : Nat) (σ : Gal(L / K)) :
    PrincipalUnitsSuccQuot L n ≃* PrincipalUnitsSuccQuot L n :=
  principalUnitsSuccQuotMapEquivOfIntegerRingEquiv L n
    (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ)

theorem galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure_apply
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (n : Nat) (σ : Gal(L / K)) (u : principalUnits L n) :
    galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure K L n σ
        (QuotientGroup.mk u) =
      QuotientGroup.mk
        (galoisGroupPrincipalUnitsMapEquivOfIsIntegralClosure K L n σ u) :=
  rfl

def galoisGroupPrincipalUnitsSuccQuotMapEquivHomOfIsIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (n : Nat) :
    Gal(L / K) →* (PrincipalUnitsSuccQuot L n ≃* PrincipalUnitsSuccQuot L n) where
  toFun := galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure K L n
  map_one' := by
    ext x
    refine QuotientGroup.induction_on x ?_
    intro u
    rfl
  map_mul' := by
    intro σ τ
    ext x
    refine QuotientGroup.induction_on x ?_
    intro u
    rfl

abbrev galoisGroupPrincipalUnitsSuccQuotMulDistribMulActionOfIsIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (n : Nat) :
    MulDistribMulAction (Gal(L / K)) (PrincipalUnitsSuccQuot L n) where
  smul σ x := galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure K L n σ x
  one_smul := by
    intro x
    change galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure K L n 1 x = x
    have h := congrArg (fun e : PrincipalUnitsSuccQuot L n ≃*
        PrincipalUnitsSuccQuot L n => e x)
      (map_one (galoisGroupPrincipalUnitsSuccQuotMapEquivHomOfIsIntegralClosure K L n))
    exact h
  mul_smul := by
    intro σ τ x
    change galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure K L n (σ * τ) x =
      galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure K L n σ
        (galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure K L n τ x)
    have h := congrArg (fun e : PrincipalUnitsSuccQuot L n ≃*
        PrincipalUnitsSuccQuot L n => e x)
      (map_mul (galoisGroupPrincipalUnitsSuccQuotMapEquivHomOfIsIntegralClosure K L n) σ τ)
    exact h
  smul_mul := by
    intro σ x y
    exact map_mul (galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure K L n σ) x y
  smul_one := by
    intro σ
    exact map_one (galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure K L n σ)

theorem galoisGroupPrincipalUnitsSuccQuotMulDistribMulActionOfIsIntegralClosure_smul
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (n : Nat) (σ : Gal(L / K)) (x : PrincipalUnitsSuccQuot L n) :
    letI := galoisGroupPrincipalUnitsSuccQuotMulDistribMulActionOfIsIntegralClosure K L n
    σ • x = galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure K L n σ x :=
  rfl

abbrev galoisGroupPrincipalUnitsSuccQuotAddDistribMulActionOfIsIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (n : Nat) :
    DistribMulAction (Gal(L / K)) (Additive (PrincipalUnitsSuccQuot L n)) where
  smul σ x :=
    Additive.ofMul
      (galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure K L n σ
        (Additive.toMul x))
  one_smul := by
    intro x
    change Additive.ofMul
        (galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure K L n 1
          (Additive.toMul x)) = Additive.ofMul (Additive.toMul x)
    exact congrArg Additive.ofMul
      (congrArg (fun e : PrincipalUnitsSuccQuot L n ≃*
          PrincipalUnitsSuccQuot L n => e (Additive.toMul x))
        (map_one (galoisGroupPrincipalUnitsSuccQuotMapEquivHomOfIsIntegralClosure K L n)))
  mul_smul := by
    intro σ τ x
    change Additive.ofMul
        (galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure K L n (σ * τ)
          (Additive.toMul x)) =
      Additive.ofMul
        (galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure K L n σ
          (galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure K L n τ
            (Additive.toMul x)))
    exact congrArg Additive.ofMul
      (congrArg (fun e : PrincipalUnitsSuccQuot L n ≃*
          PrincipalUnitsSuccQuot L n => e (Additive.toMul x))
        (map_mul (galoisGroupPrincipalUnitsSuccQuotMapEquivHomOfIsIntegralClosure K L n) σ τ))
  smul_zero := by
    intro σ
    change Additive.ofMul
        (galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure K L n σ 1) =
      Additive.ofMul (1 : PrincipalUnitsSuccQuot L n)
    exact congrArg Additive.ofMul
      (map_one (galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure K L n σ))
  smul_add := by
    intro σ x y
    change Additive.ofMul
        (galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure K L n σ
          (Additive.toMul (x + y))) =
      Additive.ofMul
        (galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure K L n σ
            (Additive.toMul x) *
          galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure K L n σ
            (Additive.toMul y))
    rw [show Additive.toMul (x + y) = Additive.toMul x * Additive.toMul y from rfl]
    rw [map_mul]

theorem galoisGroupPrincipalUnitsSuccQuotAddDistribMulActionOfIsIntegralClosure_smul
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (n : Nat) (σ : Gal(L / K)) (x : Additive (PrincipalUnitsSuccQuot L n)) :
    letI := galoisGroupPrincipalUnitsSuccQuotAddDistribMulActionOfIsIntegralClosure K L n
    σ • x = Additive.ofMul
      (galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure K L n σ
        (Additive.toMul x)) :=
  rfl

theorem principalUnitsSuccQuotOfMaximalIdealPowSuccQuot_galoisGroup_of_isIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (n : Nat) (hn : 1 ≤ n) (σ : Gal(L / K))
    (x : MaximalIdealPowSuccQuot L n) :
    galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure K L n σ
        (principalUnitsSuccQuotOfMaximalIdealPowSuccQuot L n hn x) =
      principalUnitsSuccQuotOfMaximalIdealPowSuccQuot L n hn
        (galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure K L n σ x) :=
  principalUnitsSuccQuotOfMaximalIdealPowSuccQuot_integerRingEquiv L n hn
    (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ) x

theorem principalUnitsSuccQuotOfMaximalIdealPowSuccQuotAdd_galoisGroup_of_isIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (n : Nat) (hn : 1 ≤ n) (σ : Gal(L / K))
    (x : MaximalIdealPowSuccQuot L n) :
    Additive.ofMul
        (galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure K L n σ
          (principalUnitsSuccQuotOfMaximalIdealPowSuccQuot L n hn x)) =
      principalUnitsSuccQuotOfMaximalIdealPowSuccQuotAdd L n hn
        (galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure K L n σ x) := by
  rw [principalUnitsSuccQuotOfMaximalIdealPowSuccQuot_galoisGroup_of_isIntegralClosure]
  rfl

theorem maximalIdealPowSuccQuotAddEquivPrincipalUnitsSuccQuot_galoisGroup_of_isIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (n : Nat) (hn : 1 ≤ n) (σ : Gal(L / K))
    (x : MaximalIdealPowSuccQuot L n) :
    letI := galoisGroupMaximalIdealPowSuccQuotDistribMulActionOfIsIntegralClosure K L n
    letI := galoisGroupPrincipalUnitsSuccQuotAddDistribMulActionOfIsIntegralClosure K L n
    σ • (maximalIdealPowSuccQuotAddEquivPrincipalUnitsSuccQuot L n hn x) =
      maximalIdealPowSuccQuotAddEquivPrincipalUnitsSuccQuot L n hn (σ • x) := by
  change principalUnitsSuccQuotAddEquivOfIntegerRingEquiv L n
        (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ)
        (maximalIdealPowSuccQuotAddEquivPrincipalUnitsSuccQuot L n hn x) =
      maximalIdealPowSuccQuotAddEquivPrincipalUnitsSuccQuot L n hn
        (galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure K L n σ x)
  exact maximalIdealPowSuccQuotAddEquivPrincipalUnitsSuccQuot_integerRingEquiv L n hn
    (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ) x

theorem maximalIdealPowSuccQuotMulEquivPrincipalUnitsSuccQuot_galoisGroup_of_isIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (n : Nat) (hn : 1 ≤ n) (σ : Gal(L / K))
    (x : Multiplicative (MaximalIdealPowSuccQuot L n)) :
    letI :=
      galoisGroupMaximalIdealPowSuccQuotMultiplicativeMulDistribMulActionOfIsIntegralClosure
        K L n
    letI := galoisGroupPrincipalUnitsSuccQuotMulDistribMulActionOfIsIntegralClosure K L n
    σ • (maximalIdealPowSuccQuotMulEquivPrincipalUnitsSuccQuot L n hn x) =
      maximalIdealPowSuccQuotMulEquivPrincipalUnitsSuccQuot L n hn (σ • x) := by
  change principalUnitsSuccQuotMapEquivOfIntegerRingEquiv L n
        (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ)
        (maximalIdealPowSuccQuotMulEquivPrincipalUnitsSuccQuot L n hn x) =
      maximalIdealPowSuccQuotMulEquivPrincipalUnitsSuccQuot L n hn
        (maximalIdealPowSuccQuotMultiplicativeMapEquivOfIntegerRingEquiv L n
          (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ) x)
  exact maximalIdealPowSuccQuotMulEquivPrincipalUnitsSuccQuot_integerRingEquiv L n hn
    (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ) x

theorem galoisGroup_prod_one_add_sub_one_sub_sum_mem_maximalIdeal_pow_succ_of_isIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L] [FiniteDimensional K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (n : Nat) (hn : 1 ≤ n) (a : (𝓂[L] ^ n : Ideal 𝒪[L])) :
    (Finset.univ.prod fun σ : Gal(L / K) =>
        1 + galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ (a : 𝒪[L])) - 1 -
      (Finset.univ.sum fun σ : Gal(L / K) =>
        galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ (a : 𝒪[L])) ∈
        (𝓂[L] ^ (n + 1) : Ideal 𝒪[L]) := by
  classical
  refine finset_prod_one_add_sub_one_sub_sum_mem_maximalIdeal_pow_succ L
    (Finset.univ : Finset (Gal(L / K))) n hn
    (fun σ => galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ (a : 𝒪[L])) ?_
  intro σ _
  exact (integerRingEquiv_mem_maximalIdeal_pow L
    (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ) n (a : 𝒪[L])).2 a.2

end
end LocalFieldTheory
end


-- ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ValuationExactSequence
section
namespace LocalFieldTheory

noncomputable section

universe u

namespace IsNonarchimedeanLocalField

open scoped ValuativeRel WithZero

noncomputable def valuationUnitsMulHom
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Kˣ →* Multiplicative Int :=
  (@WithZero.unitsWithZeroEquiv (Multiplicative Int) _).toMonoidHom.comp
    ((Units.map (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).toMonoidHom).comp
      (Units.map (ValuativeRel.valuation K).toMonoidWithZeroHom.toMonoidHom))

noncomputable def valuationMap (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] : Additive Kˣ →+ Int :=
  MonoidHom.toAdditive (valuationUnitsMulHom K)

def valuationShortComplex (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] : Additive Kˣ →+ Int :=
  valuationMap K

@[simp]
theorem valuationMap_apply (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : Additive Kˣ) :
    valuationMap K x = v K x :=
  rfl

theorem valuationMap_surjective (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    Function.Surjective (valuationMap K) :=
  v_surjective K

theorem valuationMap_uniformiser (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    ∃ ϖ : Kˣ, valuationMap K (Additive.ofMul ϖ) = 1 :=
  v_uniformiser K

noncomputable def uniformizerFieldUnit
    (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (π : 𝒪[K])
    (hπ : (ValuativeRel.valuation K).IsUniformizer (π : K)) :
    Kˣ :=
  Units.mk0 (π : K) hπ.ne_zero

@[simp]
theorem uniformizerFieldUnit_coe
    (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (π : 𝒪[K])
    (hπ : (ValuativeRel.valuation K).IsUniformizer (π : K)) :
    (uniformizerFieldUnit K π hπ : K) = (π : K) :=
  rfl

theorem valuationMap_uniformizerFieldUnit
    (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (π : 𝒪[K])
    (hπ : (ValuativeRel.valuation K).IsUniformizer (π : K)) :
    valuationMap K
        (Additive.ofMul (uniformizerFieldUnit K π hπ)) =
      -1 := by
  have hπIrreducible : Irreducible π :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).2
      (Valuation.IsUniformizer.is_generator
        (v := ValuativeRel.valuation K) hπ)
  simpa [valuationMap_apply] using
    (v_integerRingIrreducibleFieldUnit K π hπIrreducible
      (uniformizerFieldUnit K π hπ) rfl)

@[simp]
theorem valuationMap_zero (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    valuationMap K (0 : Additive Kˣ) = 0 :=
  map_zero (valuationMap K)

theorem valuationMap_add (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x y : Additive Kˣ) :
    valuationMap K (x + y) = valuationMap K x + valuationMap K y :=
  map_add (valuationMap K) x y

theorem valuationMap_neg (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : Additive Kˣ) :
    valuationMap K (-x) = -valuationMap K x :=
  map_neg (valuationMap K) x

theorem valuationMap_sub (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x y : Additive Kˣ) :
    valuationMap K (x - y) = valuationMap K x - valuationMap K y :=
  map_sub (valuationMap K) x y

theorem valuationMap_zsmul (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : Int) (x : Additive Kˣ) :
    valuationMap K (n • x) = n • valuationMap K x :=
  map_zsmul (valuationMap K) n x

theorem valuationMap_eq_zero_iff_v_eq_zero (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : Additive Kˣ) :
    valuationMap K x = 0 ↔ v K x = 0 := by
  rw [valuationMap_apply]

theorem valuationMap_mem_ker_iff (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : Additive Kˣ) :
    x ∈ AddMonoidHom.ker (valuationMap K) ↔ v K x = 0 := by
  rw [AddMonoidHom.mem_ker, valuationMap_apply]

@[simp]
theorem valuationMap_ofMul_one (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    valuationMap K (Additive.ofMul (1 : Kˣ)) = 0 := by
  change valuationMap K (0 : Additive Kˣ) = 0
  exact valuationMap_zero K

theorem valuationMap_ofMul_mul (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x y : Kˣ) :
    valuationMap K (Additive.ofMul (x * y)) =
      valuationMap K (Additive.ofMul x) + valuationMap K (Additive.ofMul y) := by
  change v K (Additive.ofMul (x * y)) =
    v K (Additive.ofMul x) + v K (Additive.ofMul y)
  exact v_mul K x y

theorem valuationMap_ofMul_inv (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : Kˣ) :
    valuationMap K (Additive.ofMul x⁻¹) =
      -valuationMap K (Additive.ofMul x) := by
  change v K (Additive.ofMul x⁻¹) = -v K (Additive.ofMul x)
  exact v_inv K x

theorem valuation_eq_one_of_valuationMap_eq_zero (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {x : Kˣ} (hx : valuationMap K (Additive.ofMul x) = 0) :
    ValuativeRel.valuation K (x : K) = 1 := by
  rw [valuationMap_apply] at hx
  dsimp [v] at hx
  have hunzero :
      WithZero.unzero
        (x := (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K) (ValuativeRel.valuation K (x : K)))
        (by simp) = (1 : Multiplicative Int) := by
    have h := congrArg Multiplicative.ofAdd hx
    simpa using h
  apply (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).injective
  have hcoe :
      ((WithZero.unzero
        (x := (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K) (ValuativeRel.valuation K (x : K)))
        (by simp) : Multiplicative Int) : WithZero (Multiplicative Int)) =
        (1 : WithZero (Multiplicative Int)) := by
    simpa using congrArg
      (fun y : Multiplicative Int => (y : WithZero (Multiplicative Int))) hunzero
  rw [WithZero.coe_unzero] at hcoe
  simpa using hcoe

theorem valuationMap_ofMul_div (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x y : Kˣ) :
    valuationMap K (Additive.ofMul (x / y)) =
      valuationMap K (Additive.ofMul x) - valuationMap K (Additive.ofMul y) := by
  change v K (Additive.ofMul (x / y)) = v K (Additive.ofMul x) - v K (Additive.ofMul y)
  exact v_div K x y

theorem valuationMap_ofMul_zpow (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : Kˣ) (n : Int) :
    valuationMap K (Additive.ofMul (x ^ n)) =
      n * valuationMap K (Additive.ofMul x) := by
  change v K (Additive.ofMul (x ^ n)) = n * v K (Additive.ofMul x)
  exact v_zpow K x n

theorem valuationMap_ofMul_pow (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : Kˣ) (n : Nat) :
    valuationMap K (Additive.ofMul (x ^ n)) =
      (n : Int) * valuationMap K (Additive.ofMul x) := by
  change v K (Additive.ofMul (x ^ n)) = (n : Int) * v K (Additive.ofMul x)
  exact v_pow K x n

theorem valuationMap_ofMul_eq_zero_iff (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : Kˣ) :
    valuationMap K (Additive.ofMul x) = 0 ↔ v K (Additive.ofMul x) = 0 :=
  valuationMap_eq_zero_iff_v_eq_zero K (Additive.ofMul x)

def additiveIntegerUnitsToFieldUnits (K : Type u) [Field K] [ValuativeRel K] :
    Additive 𝒪[K]ˣ →+ Additive Kˣ :=
  MonoidHom.toAdditive (integerUnitsToFieldUnits K)

@[simp]
theorem additiveIntegerUnitsToFieldUnits_apply (K : Type u) [Field K] [ValuativeRel K]
    (u : 𝒪[K]ˣ) :
    additiveIntegerUnitsToFieldUnits K (Additive.ofMul u) =
      Additive.ofMul (integerUnitsToFieldUnits K u) :=
  rfl

def integerUnitOfValuationMapZero (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (x : Kˣ) (hx : valuationMap K (Additive.ofMul x) = 0) : 𝒪[K]ˣ where
  val := ⟨(x : K), by
    rw [valuation_integer_membership]
    have hv := valuation_eq_one_of_valuationMap_eq_zero K hx
    simp [hv]⟩
  inv := ⟨(x⁻¹ : K), by
    rw [valuation_integer_membership]
    have hv := valuation_eq_one_of_valuationMap_eq_zero K hx
    simp [hv]⟩
  val_inv := by
    ext
    simp
  inv_val := by
    ext
    simp

@[simp]
theorem integerUnitOfValuationMapZero_spec (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (x : Kˣ) (hx : valuationMap K (Additive.ofMul x) = 0) :
    integerUnitsToFieldUnits K (integerUnitOfValuationMapZero K x hx) = x := by
  ext
  rfl

theorem integerUnitsToFieldUnits_mem_range_iff_valuationMap_eq_zero (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (x : Kˣ) :
    x ∈ MonoidHom.range (integerUnitsToFieldUnits K) ↔
      valuationMap K (Additive.ofMul x) = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [valuationMap_apply]
    exact v_integerUnitsToFieldUnits K u
  · intro hx
    exact ⟨integerUnitOfValuationMapZero K x hx,
      integerUnitOfValuationMapZero_spec K x hx⟩

theorem mem_powMonoidHom_range_integerUnits_iff (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (n : ℕ+) (x : 𝒪[K]ˣ) :
    x ∈ (powMonoidHom (n : ℕ) : 𝒪[K]ˣ →* 𝒪[K]ˣ).range ↔
      integerUnitsToFieldUnits K x ∈
        (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ :=
      (MonoidHom.mem_range
        (G := 𝒪[K]ˣ)).mp hx
    rw [powMonoidHom_apply] at hy
    apply
      (MonoidHom.mem_range
        (G := Kˣ)).mpr
    refine ⟨integerUnitsToFieldUnits K y, ?_⟩
    rw [powMonoidHom_apply, ← map_pow, hy]
  · intro hx
    obtain ⟨y, hy⟩ :=
      (MonoidHom.mem_range
        (G := Kˣ)).mp hx
    rw [powMonoidHom_apply] at hy
    have hyValPow :
        valuationMap K (Additive.ofMul (y ^ (n : ℕ))) = 0 := by
      rw [hy, valuationMap_apply]
      exact v_integerUnitsToFieldUnits K x
    rw [valuationMap_ofMul_pow] at hyValPow
    have hyVal :
        valuationMap K (Additive.ofMul y) = 0 :=
      (mul_eq_zero.mp hyValPow).resolve_left
        (Int.ofNat_ne_zero.mpr n.ne_zero)
    let z : 𝒪[K]ˣ :=
      integerUnitOfValuationMapZero K y hyVal
    apply
      (MonoidHom.mem_range
        (G := 𝒪[K]ˣ)).mpr
    refine ⟨z, ?_⟩
    apply integerUnitsToFieldUnits_injective K
    rw [powMonoidHom_apply, map_pow,
      integerUnitOfValuationMapZero_spec, hy]

theorem additiveIntegerUnitsToFieldUnits_range_eq_ker_valuationMap (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    AddMonoidHom.range (additiveIntegerUnitsToFieldUnits K) =
      AddMonoidHom.ker (valuationMap K) := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    change valuationMap K
      (Additive.ofMul (integerUnitsToFieldUnits K (Additive.toMul u))) = 0
    rw [valuationMap_apply]
    exact v_integerUnitsToFieldUnits K (Additive.toMul u)
  · intro hx
    rw [AddMonoidHom.mem_ker] at hx
    refine ⟨Additive.ofMul
      (integerUnitOfValuationMapZero K (Additive.toMul x) ?_), ?_⟩
    · simpa using hx
    · simp [additiveIntegerUnitsToFieldUnits]

noncomputable def fieldUnitsModIntegerUnitsAddEquivInt (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    Additive Kˣ ⧸ AddMonoidHom.range (additiveIntegerUnitsToFieldUnits K) ≃+ Int :=
  (QuotientAddGroup.quotientAddEquivOfEq
    (additiveIntegerUnitsToFieldUnits_range_eq_ker_valuationMap K)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective
      (valuationMap K) (valuationMap_surjective K))

@[simp]
theorem fieldUnitsModIntegerUnitsAddEquivInt_mk (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (x : Additive Kˣ) :
    fieldUnitsModIntegerUnitsAddEquivInt K (QuotientAddGroup.mk x) =
      valuationMap K x := by
  simp only [fieldUnitsModIntegerUnitsAddEquivInt, AddEquiv.trans_apply,
    QuotientAddGroup.quotientAddEquivOfEq_mk]
  rw [QuotientAddGroup.quotientKerEquivOfSurjective,
    QuotientAddGroup.quotientKerEquivOfRightInverse_apply,
    QuotientAddGroup.kerLift_mk]

theorem fieldUnitsModIntegerUnitsAddEquivInt_mk_eq_zero_iff (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (x : Additive Kˣ) :
    fieldUnitsModIntegerUnitsAddEquivInt K (QuotientAddGroup.mk x) = 0 ↔
      valuationMap K x = 0 := by
  rw [fieldUnitsModIntegerUnitsAddEquivInt_mk]

theorem fieldUnitsModIntegerUnitsAddEquivInt_mk_eq_mk_iff (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (x y : Additive Kˣ) :
    (QuotientAddGroup.mk x :
        Additive Kˣ ⧸ AddMonoidHom.range (additiveIntegerUnitsToFieldUnits K)) =
      QuotientAddGroup.mk y ↔ valuationMap K x = valuationMap K y := by
  constructor
  · intro h
    simpa [fieldUnitsModIntegerUnitsAddEquivInt_mk] using
      congrArg (fieldUnitsModIntegerUnitsAddEquivInt K) h
  · intro h
    apply (fieldUnitsModIntegerUnitsAddEquivInt K).injective
    simpa [fieldUnitsModIntegerUnitsAddEquivInt_mk] using h

theorem fieldUnitsModIntegerUnitsAddEquivInt_mk_sub_eq_zero_iff (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (x y : Additive Kˣ) :
    fieldUnitsModIntegerUnitsAddEquivInt K (QuotientAddGroup.mk (x - y)) = 0 ↔
      valuationMap K x = valuationMap K y := by
  rw [fieldUnitsModIntegerUnitsAddEquivInt_mk, map_sub, sub_eq_zero]

theorem uniformizerUnitFactorValuationZero (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ϖ x : Kˣ) (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) :
    valuationMap K
      (Additive.ofMul (x / ϖ ^ valuationMap K (Additive.ofMul x))) = 0 := by
  rw [valuationMap_ofMul_div, valuationMap_ofMul_zpow, hϖ, mul_one, sub_self]

noncomputable def uniformizerUnitFactor (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ϖ : Kˣ) (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (x : Kˣ) : 𝒪[K]ˣ :=
  integerUnitOfValuationMapZero K
    (x / ϖ ^ valuationMap K (Additive.ofMul x))
    (uniformizerUnitFactorValuationZero K ϖ x hϖ)

@[simp]
theorem integerUnitsToFieldUnits_uniformizerUnitFactor (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ϖ : Kˣ) (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) (x : Kˣ) :
    integerUnitsToFieldUnits K (uniformizerUnitFactor K ϖ hϖ x) =
      x / ϖ ^ valuationMap K (Additive.ofMul x) :=
  integerUnitOfValuationMapZero_spec K
    (x / ϖ ^ valuationMap K (Additive.ofMul x))
    (uniformizerUnitFactorValuationZero K ϖ x hϖ)

theorem uniformizerUnitFactor_mul_uniformizer_zpow (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ϖ : Kˣ) (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) (x : Kˣ) :
    integerUnitsToFieldUnits K (uniformizerUnitFactor K ϖ hϖ x) *
        ϖ ^ valuationMap K (Additive.ofMul x) = x := by
  rw [integerUnitsToFieldUnits_uniformizerUnitFactor]
  simp [div_eq_mul_inv, mul_assoc]

theorem exists_integerUnit_mul_uniformizer_zpow (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ϖ : Kˣ) (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) (x : Kˣ) :
    ∃ u : 𝒪[K]ˣ,
      integerUnitsToFieldUnits K u *
        ϖ ^ valuationMap K (Additive.ofMul x) = x :=
  ⟨uniformizerUnitFactor K ϖ hϖ x,
    uniformizerUnitFactor_mul_uniformizer_zpow K ϖ hϖ x⟩

theorem valuationMap_surjective_apply (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : Int) :
    ∃ x : Additive Kˣ, valuationMap K x = n :=
  valuationMap_surjective K n

noncomputable def chosenValuationMapSection (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] : Int → Additive Kˣ :=
  fun n => Classical.choose (valuationMap_surjective_apply K n)

@[simp]
theorem chosenValuationMapSection_spec (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : Int) :
    valuationMap K (chosenValuationMapSection K n) = n :=
  Classical.choose_spec (valuationMap_surjective_apply K n)

end IsNonarchimedeanLocalField

end
end LocalFieldTheory
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.Valuation
section
namespace LocalClassFieldTheory

open LocalFieldTheory

noncomputable section

universe u

open scoped ValuativeRel
open IsNonarchimedeanLocalField

abbrev galoisGroupFieldUnitsMulDistribMulAction
    (K L : Type u) [Field K] [Field L] [Algebra K L] :
    MulDistribMulAction (Gal(L / K)) Lˣ where
  smul σ x := Units.mapEquiv σ.toMulEquiv x
  one_smul := by
    intro x
    ext
    rfl
  mul_smul := by
    intro σ τ x
    ext
    rfl
  smul_mul := by
    intro σ x y
    exact map_mul (Units.mapEquiv σ.toMulEquiv) x y
  smul_one := by
    intro σ
    exact map_one (Units.mapEquiv σ.toMulEquiv)

@[simp]
theorem galoisGroupFieldUnitsMulDistribMulAction_smul
    (K L : Type u) [Field K] [Field L] [Algebra K L]
    (σ : Gal(L / K)) (x : Lˣ) :
    letI := galoisGroupFieldUnitsMulDistribMulAction K L
    σ • x = Units.mapEquiv σ.toMulEquiv x :=
  rfl

abbrev galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    MulDistribMulAction (Gal(L / K)) 𝒪[L]ˣ where
  smul σ x := Units.mapEquiv
    (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ).toMulEquiv x
  one_smul := by
    intro x
    ext
    rfl
  mul_smul := by
    intro σ τ x
    ext
    rfl
  smul_mul := by
    intro σ x y
    exact map_mul
      (Units.mapEquiv
        (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ).toMulEquiv) x y
  smul_one := by
    intro σ
    exact map_one
      (Units.mapEquiv
        (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ).toMulEquiv)

@[simp]
theorem galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure_smul
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (σ : Gal(L / K)) (x : 𝒪[L]ˣ) :
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    σ • x = Units.mapEquiv
      (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ).toMulEquiv x :=
  rfl

abbrev galoisGroupValueGroupMulDistribMulAction
    (K L : Type u) [Field K] [Field L] [Algebra K L] :
    MulDistribMulAction (Gal(L / K)) (Multiplicative Int) where
  smul _ n := n
  one_smul := by intro n; rfl
  mul_smul := by intro _ _ n; rfl
  smul_mul := by intro _ m n; rfl
  smul_one := by intro _; rfl

@[simp]
theorem galoisGroupValueGroupMulDistribMulAction_smul
    (K L : Type u) [Field K] [Field L] [Algebra K L]
    (σ : Gal(L / K)) (n : Multiplicative Int) :
    letI := galoisGroupValueGroupMulDistribMulAction K L
    σ • n = n :=
  rfl

theorem integerUnitsToFieldUnits_galoisGroup_equivariant
    (K L : Type u) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (σ : Gal(L / K)) (x : 𝒪[L]ˣ) :
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    letI := galoisGroupFieldUnitsMulDistribMulAction K L
    integerUnitsToFieldUnits L (σ • x) =
      σ • integerUnitsToFieldUnits L x := by
  let := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  let := galoisGroupFieldUnitsMulDistribMulAction K L
  ext
  rfl

theorem valuationMap_unitsMapEquiv_galoisGroup
    (K L : Type u) [Field K] [ValuativeRel K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (σ : Gal(L / K)) (x : Lˣ) :
    valuationMap L
        (Additive.ofMul (Units.mapEquiv σ.toMulEquiv x)) =
      valuationMap L (Additive.ofMul x) := by
  let e : 𝒪[L] ≃+* 𝒪[L] := galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ
  let πO : 𝒪[L] := chosenIntegerRingUniformizer L
  let π : Lˣ := integerRingUniformizerFieldUnit L
  let σπ : Lˣ := Units.mapEquiv σ.toMulEquiv π
  have heπO : Irreducible (e πO) :=
    (MulEquiv.irreducible_iff e.toMulEquiv).2
      (chosenIntegerRingUniformizer_irreducible L)
  have hσπ : (σπ : L) = ((e πO : 𝒪[L]) : L) := by
    rfl
  have hvσπ : v L (Additive.ofMul σπ) = -1 :=
    v_integerRingIrreducibleFieldUnit L (e πO) heπO σπ hσπ
  have hvσπinv : v L (Additive.ofMul σπ⁻¹) = 1 := by
    rw [v_inv, hvσπ]
    norm_num
  let ϖ : Lˣ := inverseIntegerRingUniformizerFieldUnit L
  have hmapϖ : Units.mapEquiv σ.toMulEquiv ϖ = σπ⁻¹ := by
    ext
    rfl
  have hvmapϖ :
      v L (Additive.ofMul (Units.mapEquiv σ.toMulEquiv ϖ)) = 1 := by
    rw [hmapϖ]
    exact hvσπinv
  have hϖ : valuationMap L (Additive.ofMul ϖ) = 1 := by
    exact v_inverseIntegerRingUniformizerFieldUnit L
  let n : Int := valuationMap L (Additive.ofMul x)
  let u : 𝒪[L]ˣ := uniformizerUnitFactor L ϖ hϖ x
  let σu : 𝒪[L]ˣ := Units.mapEquiv e.toMulEquiv u
  have hmapu :
      Units.mapEquiv σ.toMulEquiv (integerUnitsToFieldUnits L u) =
        integerUnitsToFieldUnits L σu := by
    ext
    rfl
  have hvmapu :
      v L (Additive.ofMul
        (Units.mapEquiv σ.toMulEquiv (integerUnitsToFieldUnits L u))) = 0 := by
    rw [hmapu]
    exact v_integerUnitsToFieldUnits L σu
  have hx : integerUnitsToFieldUnits L u * ϖ ^ n = x := by
    simp [u, n]
  have hxσ :
      Units.mapEquiv σ.toMulEquiv x =
        Units.mapEquiv σ.toMulEquiv (integerUnitsToFieldUnits L u) *
          (Units.mapEquiv σ.toMulEquiv ϖ) ^ n := by
    calc
      Units.mapEquiv σ.toMulEquiv x =
          Units.mapEquiv σ.toMulEquiv
            (integerUnitsToFieldUnits L u * ϖ ^ n) :=
        congrArg (Units.mapEquiv σ.toMulEquiv) hx.symm
      _ = Units.mapEquiv σ.toMulEquiv (integerUnitsToFieldUnits L u) *
          (Units.mapEquiv σ.toMulEquiv ϖ) ^ n := by
        simp only [map_mul, map_zpow]
  rw [valuationMap_apply, valuationMap_apply, hxσ, v_mul, v_zpow,
    hvmapu, hvmapϖ, mul_one, zero_add]
  rfl

theorem valuationUnitsMulHom_galoisGroup_equivariant
    (K L : Type u) [Field K] [ValuativeRel K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (σ : Gal(L / K)) (x : Lˣ) :
    letI := galoisGroupFieldUnitsMulDistribMulAction K L
    letI := galoisGroupValueGroupMulDistribMulAction K L
    valuationUnitsMulHom L (σ • x) =
      σ • valuationUnitsMulHom L x := by
  let := galoisGroupFieldUnitsMulDistribMulAction K L
  let := galoisGroupValueGroupMulDistribMulAction K L
  exact congrArg Multiplicative.ofAdd
    (valuationMap_unitsMapEquiv_galoisGroup K L σ x)

theorem valuationUnitsMulHom_eq_one_iff_valuationMap_eq_zero
    (L : Type u) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (x : Lˣ) :
    valuationUnitsMulHom L x = 1 ↔
      valuationMap L (Additive.ofMul x) = 0 := by
  change valuationUnitsMulHom L x = 1 ↔
    Multiplicative.toAdd (valuationUnitsMulHom L x) = 0
  constructor
  · intro hx
    exact congrArg Multiplicative.toAdd hx
  · intro hx
    apply Multiplicative.toAdd.injective
    exact hx

theorem valuationUnitsMulHom_eq_one_iff_exists_integerUnit
    (L : Type u) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (x : Lˣ) :
    valuationUnitsMulHom L x = 1 ↔
      ∃ y : 𝒪[L]ˣ, integerUnitsToFieldUnits L y = x := by
  rw [valuationUnitsMulHom_eq_one_iff_valuationMap_eq_zero]
  constructor
  · intro hx
    exact
      (integerUnitsToFieldUnits_mem_range_iff_valuationMap_eq_zero L x).2 hx
  · rintro ⟨y, rfl⟩
    exact
      (integerUnitsToFieldUnits_mem_range_iff_valuationMap_eq_zero L
        (integerUnitsToFieldUnits L y)).1 ⟨y, rfl⟩

theorem integerUnitsToFieldUnits_range_eq_ker_valuationUnitsMulHom
    (L : Type u) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] :
    MonoidHom.range (integerUnitsToFieldUnits L) =
      MonoidHom.ker (valuationUnitsMulHom L) := by
  ext x
  change (∃ y : 𝒪[L]ˣ, integerUnitsToFieldUnits L y = x) ↔
    valuationUnitsMulHom L x = 1
  exact (valuationUnitsMulHom_eq_one_iff_exists_integerUnit L x).symm

theorem valuationUnitsMulHom_surjective
    (L : Type u) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] :
    Function.Surjective (valuationUnitsMulHom L) := by
  intro n
  rcases valuationMap_surjective L (Multiplicative.toAdd n) with ⟨x, hx⟩
  refine ⟨Additive.toMul x, ?_⟩
  change Multiplicative.ofAdd (valuationMap L x) = n
  rw [hx]
  rfl

end
end LocalClassFieldTheory
end


-- ClassFieldTheory.AlgebraicNumberTheory.SeparableClosureEmbedding
section
noncomputable section

namespace AlgebraicNumberTheory

universe u v

theorem continuous_algEquiv_autCongr
    {F E E' : Type*}
    [Field F] [Field E] [Field E']
    [Algebra F E] [Algebra F E']
    (e : E ≃ₐ[F] E') :
    Continuous (AlgEquiv.autCongr e) := by
  apply continuous_of_continuousAt_one _
  rw [continuousAt_def]
  intro s hs
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨M, hMfinite, hMs⟩ := hs
  let : FiniteDimensional F M := hMfinite
  let N : IntermediateField F E :=
    M.map e.symm.toAlgHom
  let : FiniteDimensional F N :=
    (M.equivMap e.symm.toAlgHom).toLinearEquiv.finiteDimensional
  rw [krullTopology_mem_nhds_one_iff]
  refine ⟨N, inferInstance, ?_⟩
  intro σ hσ
  apply hMs
  apply (IntermediateField.mem_fixingSubgroup_iff M
    (AlgEquiv.autCongr e σ)).2
  intro x hx
  have hxN : e.symm x ∈ N :=
    ⟨x, hx, rfl⟩
  have hfix :=
    (IntermediateField.mem_fixingSubgroup_iff N σ).1 hσ
      (e.symm x) hxN
  change e (σ (e.symm x)) = x
  rw [hfix, e.apply_symm_apply]

variable (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
  [Algebra.IsSeparable K L]

noncomputable def separableEmbeddingIntoSeparableClosure :
    L →ₐ[K] SeparableClosure K :=
  IsSepClosed.lift

variable (K : Type*) [Field K] [NumberField K]

noncomputable def numberFieldSeparableClosureEmbedding :
    K →ₐ[ℚ] SeparableClosure ℚ :=
  IsSepClosed.lift

def numberFieldInRationalSeparableClosure :
    IntermediateField ℚ (SeparableClosure ℚ) :=
  (numberFieldSeparableClosureEmbedding K).fieldRange

noncomputable instance
    numberFieldInRationalSeparableClosure_finiteDimensional :
    FiniteDimensional ℚ
      (numberFieldInRationalSeparableClosure K) :=
  ((numberFieldSeparableClosureEmbedding K).equivFieldRange.toLinearEquiv).finiteDimensional

noncomputable instance
    numberFieldInRationalSeparableClosure_numberField :
    NumberField (numberFieldInRationalSeparableClosure K) where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

end AlgebraicNumberTheory
end
end


-- Catalan.Density.IntegralUnitRoot
section
open NumberField
noncomputable section
namespace Catalan.Kummer

lemma exists_integralUnit_of_field_root
    (L : Type*) [Field L] [NumberField L] (q : ℕ) (hq : 0 < q)
    (u : (𝓞 L)ˣ) (r : L) (hr : r ^ q = ((u : 𝓞 L) : L)) :
    ∃ rO : (𝓞 L)ˣ, ((rO : 𝓞 L) : L) = r ∧ rO ^ q = u := by
  have hint : IsIntegral ℤ r := IsIntegral.of_pow hq (by
    rw [hr]
    exact (u : 𝓞 L).isIntegral_coe)
  let R : 𝓞 L := ⟨r, hint⟩
  have hR : R ^ q = (u : 𝓞 L) := by
    apply RingOfIntegers.coe_injective
    change r ^ q = ((u : 𝓞 L) : L)
    exact hr
  have hunit : IsUnit R := (isUnit_pow_iff hq.ne').mp (hR ▸ u.isUnit)
  refine ⟨hunit.unit, ?_, ?_⟩
  · rw [hunit.unit_spec]
    rfl
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val, hunit.unit_spec, hR]

end Catalan.Kummer
end
end

