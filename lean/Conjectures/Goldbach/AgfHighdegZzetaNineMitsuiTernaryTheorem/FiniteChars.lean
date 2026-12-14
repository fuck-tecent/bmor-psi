import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.QCharBasic

/- Adapted from zc635, QGold5Characters and QGold5Siegel2 (Apache-2.0).
Generalized to rings of integers. The unit lifting argument only needs
a finite source ring. -/
open NumberField
open scoped BigOperators Classical
open Complex Real Finset
noncomputable section
namespace CMGoldNine

variable {K : Type} [Field K] [NumberField K]

/-- A positive power of an element of a finite ring is idempotent. -/
private lemma qIdempotentPower {R : Type} [CommRing R] [Finite R] (x : R) :
    ∃ n : ℕ, 0 < n ∧ x ^ n * x ^ n = x ^ n := by
  obtain ⟨a,b,hne,heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => x ^ (2 ^ i))
  obtain ⟨i,j,hij,hij'⟩ : ∃ i j : ℕ, i < j ∧ x ^ (2 ^ i) = x ^ (2 ^ j) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a,b,h,heq⟩
    · exact ⟨b,a,h,heq.symm⟩
  have h2 : (2 : ℕ) ^ i * 2 ≤ 2 ^ j := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) hij
  let n := (2 : ℕ) ^ j - 2 ^ i
  have hn : (2 : ℕ) ^ i ≤ n := by dsimp [n]; omega
  have hpos : (0 : ℕ) < 2 ^ i := by positivity
  refine ⟨n, hpos.trans_le hn, ?_⟩
  have hfix : x ^ (2 ^ i) * x ^ n = x ^ (2 ^ i) := by
    rw [← pow_add, show (2 : ℕ) ^ i + n = 2 ^ j by dsimp [n]; omega, ← hij']
  obtain ⟨t,ht⟩ := pow_dvd_pow x hn
  calc
    _ = (x ^ (2 ^ i) * x ^ n) * t := by rw [ht]; ring
    _ = _ := by rw [hfix, ← ht]

/-- A surjective homomorphism from a finite commutative ring induces a
surjection on units. On the complement of the idempotent, lift by one. -/
lemma qUnitsMap_surjective_of_finite {R S : Type} [CommRing R] [CommRing S] [Finite R]
    (f : R →+* S) (hf : Function.Surjective f) :
    Function.Surjective (Units.map (f : R →* S)) := by
  intro u
  obtain ⟨x,hx⟩ := hf (u : S)
  obtain ⟨n,hn,hpow⟩ := qIdempotentPower x
  let e := x ^ n
  have he : e * e = e := hpow
  have he1 : f e = 1 := by
    have hu : IsUnit (f e) := by rw [show e = x ^ n from rfl, map_pow, hx]; exact u.isUnit.pow n
    apply hu.mul_right_inj.mp
    rw [mul_one, ← map_mul, he]
  obtain ⟨t,ht⟩ : x ∣ e := dvd_pow_self x hn.ne'
  have hunit : IsUnit (1 - e + e * x) := by
    refine isUnit_iff_exists_inv.mpr ⟨1 - e + e * t, ?_⟩
    linear_combination (e + 2 - x - t) * he - e ^ 2 * ht
  refine ⟨hunit.unit, Units.ext ?_⟩
  change f (1 - e + e * x) = (u : S)
  rw [map_add, map_sub, map_one, map_mul, he1, hx, sub_self, zero_add, one_mul]

lemma qModUnitsMap_surjective {d1 d2 : 𝓞 K} (hd2 : d2 ≠ 0) (h : d1 ∣ d2) :
    Function.Surjective (Units.map (qModMap h : QMod d2 →* QMod d1)) := by
  have : Finite (QMod d2) := finite_qMod hd2
  exact qUnitsMap_surjective_of_finite (qModMap h) (qModMap_surjective h)

lemma qChangeLevel_injective {d1 d2 : 𝓞 K} (hd2 : d2 ≠ 0) (h : d1 ∣ d2) :
    Function.Injective (qChangeLevel h) := by
  intro χ1 χ2 heq
  ext v
  obtain ⟨u, hu⟩ := qModUnitsMap_surjective hd2 h v
  have h1 := congrArg (fun (η : QChar d2) => η (u : QMod d2)) heq
  rw [qChangeLevel_apply_of_isUnit h χ1 u.isUnit, qChangeLevel_apply_of_isUnit h χ2 u.isUnit] at h1
  have hv : qModMap h (u : QMod d2) = (v : QMod d1) := congrArg Units.val hu
  rwa [hv] at h1

/-- `χ mod d` factors through `e` if `e ∣ d` and `χ = qChangeLevel h ψ` for some `ψ mod e`. -/
def qFactorsThrough {d : 𝓞 K} (χ : QChar d) (e : 𝓞 K) : Prop :=
  ∃ h : e ∣ d, ∃ ψ : QChar e, χ = qChangeLevel h ψ

/-- Primitivity excludes all proper divisors up to multiplication by a unit. -/
def qIsPrimitive {d : 𝓞 K} (χ : QChar d) : Prop :=
  d ≠ 0 ∧ ∀ e, qFactorsThrough χ e → Associated e d

lemma qFactorsThrough_iff_ker {d e : 𝓞 K} (hd : d ≠ 0) (h : e ∣ d) (χ : QChar d) :
    qFactorsThrough χ e ↔
      ∀ u : (QMod d)ˣ, Units.map (qModMap h : QMod d →* QMod e) u = 1 → χ (u : QMod d) = 1 := by
  constructor
  · rintro ⟨h', ψ, rfl⟩ u hu
    rw [qChangeLevel_apply_of_isUnit h' ψ u.isUnit]
    have hmap : qModMap h' (u : QMod d) = 1 := by
      have := congrArg Units.val hu
      simpa using this
    rw [hmap, map_one]
  · intro hker
    have hsurj := qModUnitsMap_surjective hd h
    let f : (QMod d)ˣ →* (QMod e)ˣ := Units.map (qModMap h : QMod d →* QMod e)
    have hwell : ∀ u1 u2 : (QMod d)ˣ, f u1 = f u2 → χ.toUnitHom u1 = χ.toUnitHom u2 := by
      intro u1 u2 heq
      have hker' : f (u1 * u2⁻¹) = 1 := by rw [map_mul, map_inv, heq, mul_inv_cancel]
      have hval : χ ((u1 * u2⁻¹ : (QMod d)ˣ) : QMod d) = 1 := hker _ hker'
      have hu : χ.toUnitHom (u1 * u2⁻¹) = 1 := by
        apply Units.ext
        rw [MulChar.coe_toUnitHom, hval, Units.val_one]
      rw [map_mul, map_inv, mul_inv_eq_one] at hu
      exact hu
    let φ : (QMod e)ˣ →* ℂˣ :=
      { toFun := fun v => χ.toUnitHom (Classical.choose (hsurj v))
        map_one' := by
          have h1 : f (Classical.choose (hsurj 1)) = f 1 := by
            rw [Classical.choose_spec (hsurj 1), map_one]
          rw [hwell _ _ h1, map_one]
        map_mul' := fun v1 v2 => by
          have hmul : f (Classical.choose (hsurj (v1 * v2))) =
              f (Classical.choose (hsurj v1) * Classical.choose (hsurj v2)) := by
            rw [Classical.choose_spec (hsurj (v1 * v2)), map_mul,
              Classical.choose_spec (hsurj v1), Classical.choose_spec (hsurj v2)]
          rw [hwell _ _ hmul, map_mul] }
    refine ⟨h, MulChar.ofUnitHom φ, ?_⟩
    ext u
    rw [qChangeLevel_apply_of_isUnit h (MulChar.ofUnitHom φ) u.isUnit]
    have hu_eq : ((f u : (QMod e)ˣ) : QMod e) = qModMap h (u : QMod d) := rfl
    rw [← hu_eq, ← MulChar.coe_toUnitHom (MulChar.ofUnitHom φ) (f u)]
    have hφ : MulChar.toUnitHom (MulChar.ofUnitHom φ) = φ :=
      MulChar.equivToUnitHom.apply_symm_apply φ
    rw [hφ]
    change χ (u : QMod d) = ((χ.toUnitHom (Classical.choose (hsurj (f u))) : ℂˣ) : ℂ)
    rw [MulChar.coe_toUnitHom]
    have h1 : f (Classical.choose (hsurj (f u))) = f u := Classical.choose_spec (hsurj (f u))
    have h2 := congrArg Units.val (hwell _ _ h1)
    exact (by simpa [MulChar.coe_toUnitHom] using h2.symm)

/-- The absolute norm does not increase on divisors of a nonzero element. -/
lemma nrm_le_of_dvd {d e : 𝓞 K} (hd : d ≠ 0) (h : e ∣ d) : nrm e ≤ nrm d := by
  refine Nat.le_of_dvd (Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hd)) ?_
  obtain ⟨c, hc⟩ := h
  rw [hc, nrm_mul]
  exact dvd_mul_right _ _

private lemma qAssociated_of_dvd_of_nrm_ge {d e : 𝓞 K} (hd : d ≠ 0)
    (h : e ∣ d) (hle : nrm d ≤ nrm e) : Associated e d := by
  have heq := hle.antisymm (nrm_le_of_dvd hd h)
  have hdpos : 0 < nrm d := Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hd)
  obtain ⟨c, hc⟩ := h
  have hn : nrm c = 1 := by
    have hm := congrArg nrm hc
    rw [nrm_mul, ← heq] at hm
    exact Nat.eq_of_mul_eq_mul_left hdpos (hm.symm.trans (mul_one _).symm)
  have hu : IsUnit c := by
    rw [← absNorm_spanI, Ideal.absNorm_eq_one_iff, spanI, Ideal.span_singleton_eq_top] at hn
    exact hn
  exact ⟨hu.unit, hc.symm⟩

section
variable [IsPrincipalIdealRing (𝓞 K)]

/-- A fixed generator for each nonzero principal ideal, to keep bounded moduli finite. -/
def qStandard (d : 𝓞 K) : Prop :=
  d ≠ 0 ∧ Submodule.IsPrincipal.generator (spanI d) = d

lemma qStandard_finite (K : Type) [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)] (N : ℕ) :
    {d : 𝓞 K | qStandard d ∧ nrm d ≤ N}.Finite := by
  refine ((idealBall K N).finite_toSet.image (fun I : Ideal (𝓞 K) =>
    Submodule.IsPrincipal.generator I)).subset ?_
  rintro d ⟨⟨hd, heq⟩, hN⟩
  exact ⟨spanI d, mem_idealBall.mpr
    ⟨mt spanI_eq_zero.mp hd, (absNorm_spanI d).trans_le hN⟩, heq⟩

omit [NumberField K] in
lemma qStandard.eq_of_associated {d e : 𝓞 K} (hd : qStandard d) (he : qStandard e)
    (h : Associated d e) : d = e := by
  have hs : spanI d = spanI e := Ideal.span_singleton_eq_span_singleton.mpr h
  exact hd.2.symm.trans ((congrArg (fun I : Ideal (𝓞 K) =>
    Submodule.IsPrincipal.generator I) hs).trans he.2)

private lemma qConductor_exists {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    ∃ c : 𝓞 K, qStandard c ∧ qFactorsThrough χ c ∧
      ∀ e : 𝓞 K, qFactorsThrough χ e → nrm c ≤ nrm e := by
  have hself : qFactorsThrough χ d := ⟨dvd_refl d, χ, (qChangeLevel_self χ).symm⟩
  obtain ⟨b, hb⟩ := exists_minimalFor_of_wellFoundedLT (qFactorsThrough χ) nrm ⟨d, hself⟩
  let c := Submodule.IsPrincipal.generator (spanI b)
  have hcb : spanI c = spanI b := Ideal.span_singleton_generator (spanI b)
  have hass : Associated c b := Ideal.span_singleton_eq_span_singleton.mp hcb
  have hdiv : c ∣ b := hass.dvd
  have hnorm : nrm c = nrm b := by rw [← absNorm_spanI, hcb, absNorm_spanI]
  obtain ⟨hbd, ψ, hψ⟩ := hb.prop
  have hcd := hdiv.trans hbd
  have hc0 : c ≠ 0 := fun hc => hd (zero_dvd_iff.mp (hc ▸ hcd))
  have hgen : Submodule.IsPrincipal.generator (spanI c) = c := by rw [hcb]
  refine ⟨c, ⟨hc0, hgen⟩, ⟨hcd, qChangeLevel hass.symm.dvd ψ, ?_⟩,
    fun _ he => hnorm.trans_le (hb.le he)⟩
  rw [qChangeLevel_trans, ← hψ]

/-- Canonical generator of a minimal norm modulus inducing the character. -/
def qConductor {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) : 𝓞 K :=
  (qConductor_exists hd χ).choose

lemma qConductor_standard {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    qStandard (qConductor hd χ) :=
  (qConductor_exists hd χ).choose_spec.1

lemma qConductor_ne_zero {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    qConductor hd χ ≠ 0 :=
  (qConductor_standard hd χ).1

lemma qConductor_factorsThrough {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    qFactorsThrough χ (qConductor hd χ) :=
  (qConductor_exists hd χ).choose_spec.2.1

lemma qConductor_dvd {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    qConductor hd χ ∣ d :=
  (qConductor_factorsThrough hd χ).choose

lemma qConductor_nrm_min {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) {e : 𝓞 K}
    (hfac : qFactorsThrough χ e) : nrm (qConductor hd χ) ≤ nrm e :=
  (qConductor_exists hd χ).choose_spec.2.2 e hfac

lemma qConductor_nrm_le {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    nrm (qConductor hd χ) ≤ nrm d :=
  nrm_le_of_dvd hd (qConductor_dvd hd χ)

/-- Primitive character inducing the given finite character. -/
def qPrimitiveChar {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) : QChar (qConductor hd χ) :=
  (qConductor_factorsThrough hd χ).2.choose

lemma eq_qChangeLevel_qPrimitiveChar {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    χ = qChangeLevel (qConductor_dvd hd χ) (qPrimitiveChar hd χ) :=
  (qConductor_factorsThrough hd χ).2.choose_spec

lemma qPrimitiveChar_isPrimitive {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    qIsPrimitive (qPrimitiveChar hd χ) := by
  refine ⟨qConductor_ne_zero hd χ, fun e hfac => ?_⟩
  obtain ⟨hef, ψ, hψ⟩ := hfac
  have hfd := qConductor_dvd hd χ
  have hfac_d : qFactorsThrough χ e := by
    refine ⟨hef.trans hfd, ψ, ?_⟩
    conv_lhs => rw [eq_qChangeLevel_qPrimitiveChar hd χ, hψ, qChangeLevel_trans]
  exact qAssociated_of_dvd_of_nrm_ge (qConductor_ne_zero hd χ) hef
    (qConductor_nrm_min hd χ hfac_d)

lemma qPrimitiveChar_eval_of_isCoprime {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d)
    {a : 𝓞 K} (ha : IsCoprime a d) :
    qCharEval χ a = qCharEval (qPrimitiveChar hd χ) a := by
  conv_lhs => rw [eq_qChangeLevel_qPrimitiveChar hd χ]
  exact qChangeLevel_eval_of_isCoprime (qConductor_dvd hd χ) (qPrimitiveChar hd χ) ha

lemma qPrimitiveChar_ne_one {d : 𝓞 K} (hd : d ≠ 0) {χ : QChar d} (hχ : χ ≠ 1) :
    qPrimitiveChar hd χ ≠ 1 := by
  intro h1
  apply hχ
  rw [eq_qChangeLevel_qPrimitiveChar hd χ, h1, qChangeLevel_one]

/-- A primitive finite character with an inverse character at a second
modulus must have modulus dividing that second modulus. -/
private lemma qPrimitive_dvd_of_product_eq_one {a b : 𝓞 K}
    {ψa : QChar a} {ψb : QChar b} (hprima : qIsPrimitive ψa)
    (htriv : ∀ z : 𝓞 K, IsCoprime z (a * b) → qCharEval ψa z * qCharEval ψb z = 1) :
    a ∣ b := by
  let e := IsBezout.gcd a b
  have hea : e ∣ a := IsBezout.gcd_dvd_left a b
  have heb : e ∣ b := IsBezout.gcd_dvd_right a b
  suffices hfac : qFactorsThrough ψa e from (hprima.2 e hfac).symm.dvd.trans heb
  rw [qFactorsThrough_iff_ker hprima.1 hea]
  intro u hu
  obtain ⟨x, hx⟩ := qModMk_surjective a (u : QMod a)
  have hmk_e : qModMk e x = 1 := by
    have h1 : qModMap hea (u : QMod a) = 1 := by
      have := congrArg Units.val hu
      simpa using this
    rw [← hx, qModMap_mk] at h1
    exact h1
  have hdiv : e ∣ x - 1 := qModMk_eq_iff.mp (by rw [hmk_e, map_one])
  obtain ⟨t, ht⟩ := hdiv
  obtain ⟨v,w,hv⟩ : ∃ v w, v * a + w * b = e := IsBezout.gcd_eq_sum a b
  let z := 1 + t * (w * b)
  have hza : a ∣ z - x := by
    refine ⟨-t * v, ?_⟩
    dsimp [z]
    rw [← hv] at ht
    linear_combination -ht
  have hzb : b ∣ z - 1 := ⟨t * w, by dsimp [z]; ring⟩
  have hza' : qModMk a z = (u : QMod a) := (qModMk_eq_iff.mpr hza).trans hx
  have hzb' : qModMk b z = 1 := (qModMk_eq_iff.mpr hzb).trans (map_one _)
  have hca : IsCoprime z a := isUnit_qModMk_iff.mp (hza'.symm ▸ u.isUnit)
  have hcb : IsCoprime z b := by
    rw [← isUnit_qModMk_iff, hzb']
    exact isUnit_one
  have h1 := htriv z (hca.mul_right hcb)
  rwa [qCharEval, qCharEval, hza', hzb', map_one, mul_one] at h1

/-- Primitive characters at nonassociated moduli have nontrivial product. -/
lemma qProdChar_ne_one {d1 d2 : 𝓞 K} {χ1 : QChar d1} {χ2 : QChar d2}
    (hprim1 : qIsPrimitive χ1) (hprim2 : qIsPrimitive χ2)
    (hne : ¬ Associated d1 d2) :
    qChangeLevel (dvd_mul_right d1 d2) χ1 * qChangeLevel (dvd_mul_left d2 d1) χ2 ≠ 1 := by
  intro hprod
  have htriv : ∀ z : 𝓞 K, IsCoprime z (d1 * d2) →
      qCharEval χ1 z * qCharEval χ2 z = 1 := by
    intro z hz
    have h := congrArg (fun χ : QChar (d1 * d2) => qCharEval χ z) hprod
    have hmul (χ ψ : QChar (d1 * d2)) :
        qCharEval (χ * ψ) z = qCharEval χ z * qCharEval ψ z :=
      MulChar.mul_apply _ _ _
    rwa [hmul, qChangeLevel_eval_of_isCoprime _ _ hz, qChangeLevel_eval_of_isCoprime _ _ hz,
      qCharEval_one_apply, ite_eq_left hz] at h
  apply hne
  refine associated_of_dvd_dvd (qPrimitive_dvd_of_product_eq_one hprim1 htriv)
    (qPrimitive_dvd_of_product_eq_one (ψb := χ1) hprim2 ?_)
  intro z hz
  rw [mul_comm]
  exact htriv z (mul_comm d2 d1 ▸ hz)

end

end CMGoldNine
end
