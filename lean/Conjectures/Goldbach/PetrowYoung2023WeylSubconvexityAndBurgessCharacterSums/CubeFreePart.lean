import Mathlib
import Conjectures.Goldbach.PetrowYoung2023WeylSubconvexityAndBurgessCharacterSums.WeylPart
import Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.BurgessAux
import Conjectures.Goldbach.PetrowYoung2023WeylSubconvexityAndBurgessCharacterSums.BurgessBound

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Finset
open scoped BigOperators

noncomputable section

private abbrev reduce (p : ℕ) : ZMod (p * p) →+* ZMod p :=
  ZMod.castHom (dvd_mul_right p p) (ZMod p)

private theorem cast_mul_self (p : ℕ) : (p : ZMod (p * p)) * p = 0 := by
  rw [← Nat.cast_mul, ZMod.natCast_self]

private def scale (p : ℕ) : ZMod p →+ ZMod (p * p) :=
  ZMod.lift p
    ⟨(AddMonoidHom.mulLeft (p : ZMod (p * p))).comp (Int.castAddHom _), by
      change (p : ZMod (p * p)) * ((p : ℤ) : ZMod (p * p)) = 0
      rw [Int.cast_natCast, cast_mul_self]⟩

private lemma scale_natCast (p n : ℕ) :
    scale p (n : ZMod p) = (p : ZMod (p * p)) * (n : ZMod (p * p)) := by
  have h := ZMod.lift_coe (n := p) (f := ⟨(AddMonoidHom.mulLeft (p : ZMod (p * p))).comp
      (Int.castAddHom _), by
        change (p : ZMod (p * p)) * ((p : ℤ) : ZMod (p * p)) = 0
        rw [Int.cast_natCast, cast_mul_self]⟩) (n : ℤ)
  change scale p ((n : ℤ) : ZMod p) =
    (p : ZMod (p * p)) * ((n : ℤ) : ZMod (p * p)) at h
  simpa only [Int.cast_natCast] using h

private lemma scale_reduce {p : ℕ} [NeZero p] (z : ZMod (p * p)) :
    scale p (reduce p z) = (p : ZMod (p * p)) * z := by
  have : NeZero (p * p) := ⟨Nat.mul_ne_zero (NeZero.ne p) (NeZero.ne p)⟩
  rw [← ZMod.natCast_zmod_val z, map_natCast, scale_natCast]

private lemma reduce_scale {p : ℕ} [NeZero p] (v : ZMod p) :
    reduce p (scale p v) = 0 := by
  rw [← ZMod.natCast_zmod_val v, scale_natCast, map_mul, map_natCast, ZMod.natCast_self, zero_mul]

private lemma scale_mul_scale {p : ℕ} [NeZero p] (v w : ZMod p) :
    scale p v * scale p w = 0 := by
  rw [← ZMod.natCast_zmod_val v, ← ZMod.natCast_zmod_val w, scale_natCast, scale_natCast]
  calc
    _ = ((p : ZMod (p * p)) * p) *
      ((v.val : ZMod (p * p)) * (w.val : ZMod (p * p))) := by ring
    _ = 0 := by rw [cast_mul_self, zero_mul]

private lemma ker_reduce {p : ℕ} [NeZero p] {z : ZMod (p * p)}
    (hz : reduce p z = 0) : ∃ v : ZMod p, scale p v = z := by
  have : NeZero (p * p) := ⟨Nat.mul_ne_zero (NeZero.ne p) (NeZero.ne p)⟩
  have hcast : ((z.val : ℕ) : ZMod p) = 0 := by
    rw [← map_natCast (reduce p), ZMod.natCast_zmod_val, hz]
  obtain ⟨n, hn⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  refine ⟨(n : ZMod p), ?_⟩
  rw [scale_natCast, ← Nat.cast_mul, ← hn, ZMod.natCast_zmod_val]

private def layerChar {p : ℕ} [NeZero p] (χ : DirichletCharacter ℂ (p * p)) :
    AddChar (ZMod p) ℂ where
  toFun v := χ (1 + scale p v)
  map_zero_eq_one' := by rw [map_zero, add_zero, map_one]
  map_add_eq_mul' v w := by
    rw [map_add (scale p), ← map_mul]
    congr 1
    linear_combination -(scale_mul_scale v w)

private lemma layerChar_ne_one {p : ℕ} [Fact p.Prime]
    {χ : DirichletCharacter ℂ (p * p)} (hχ : χ.IsPrimitive) : layerChar χ ≠ 1 := by
  have : NeZero (p * p) := ⟨Nat.mul_ne_zero (NeZero.ne p) (NeZero.ne p)⟩
  intro he
  have hfactor : χ.FactorsThrough p :=
    (DirichletCharacter.factorsThrough_iff_ker_unitsMap (dvd_mul_right p p)).mpr (by
      intro u hu
      rw [MonoidHom.mem_ker] at hu ⊢
      have hu' : reduce p (u : ZMod (p * p)) = 1 :=
        congrArg Units.val hu
      have hker : reduce p ((u : ZMod (p * p)) - 1) = 0 := by
        rw [map_sub, hu', map_one, sub_self]
      obtain ⟨v, hv⟩ := ker_reduce hker
      have hz : (u : ZMod (p * p)) = 1 + scale p v := by
        rw [hv]
        ring
      apply Units.ext
      change χ (u : ZMod (p * p)) = 1
      rw [hz]
      change layerChar χ v = 1
      simp [he])
  have hc : χ.conductor ≤ p := Nat.sInf_le hfactor
  have hp := Fact.out (p := p.Prime)
  change χ.conductor = p * p at hχ
  rw [hχ] at hc
  nlinarith [hp.two_le]

private lemma layerChar_eq_one_iff {p : ℕ} [Fact p.Prime]
    {χ : DirichletCharacter ℂ (p * p)} (hχ : χ.IsPrimitive) (v : ZMod p) :
    layerChar χ v = 1 ↔ v = 0 := by
  constructor
  · intro hv
    by_contra hne
    have hp := AddChar.IsPrimitive.of_ne_one (layerChar_ne_one hχ) hne
    apply hp
    ext x
    have hx : ∃ n : ℕ, (n : ZMod p) = x := ⟨x.val, ZMod.natCast_zmod_val x⟩
    obtain ⟨n, rfl⟩ := hx
    change layerChar χ (v * (n : ZMod p)) = (1 : AddChar (ZMod p) ℂ) (n : ZMod p)
    rw [mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, hv, one_pow, one_apply]
  · rintro rfl
    exact AddChar.map_zero_eq_one _

private lemma isUnit_iff_reduce_ne_zero {p : ℕ} [Fact p.Prime] (z : ZMod (p * p)) :
    IsUnit z ↔ reduce p z ≠ 0 := by
  have hp := Fact.out (p := p.Prime)
  have : NeZero (p * p) := ⟨Nat.mul_ne_zero hp.ne_zero hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.isUnit_iff_coprime]
  simp only [ne_eq, ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    exact hp.coprime_iff_not_dvd.mp (h.coprime_dvd_right (dvd_mul_right p p)).symm
  · intro h
    have hc := (hp.coprime_iff_not_dvd.mpr h).symm
    exact hc.mul_right hc

private lemma reduce_inv_of_unit {p : ℕ} [Fact p.Prime] {z : ZMod (p * p)}
    (hz : IsUnit z) : reduce p z⁻¹ = (reduce p z)⁻¹ := by
  have he := congrArg (reduce p) (ZMod.mul_inv_of_unit z hz)
  rw [map_mul, map_one] at he
  have hn := (isUnit_iff_reduce_ne_zero z).mp hz
  apply mul_left_cancel₀ hn
  rw [he, mul_inv_cancel₀ hn]

private def signedValue (e : Bool) (z : ℂ) : ℂ := if e then star z else z

private def signedInv {p : ℕ} (e : Bool) (z : ZMod p) : ZMod p :=
  if e then -(z⁻¹) else z⁻¹

private lemma layerChar_star {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ (p * p))
    (v : ZMod p) : star (layerChar χ v) = layerChar χ (-v) := by
  have hu : IsUnit (1 + scale p v) := (isUnit_iff_reduce_ne_zero _).mpr (by
    rw [map_add, map_one, reduce_scale, add_zero]
    exact one_ne_zero)
  have hn : ‖layerChar χ v‖ = 1 := by
    change ‖χ (1 + scale p v)‖ = 1
    obtain ⟨u, hu⟩ := hu
    rw [← hu, χ.unit_norm_eq_one]
  rw [AddChar.map_neg_eq_inv, Complex.star_def, Complex.inv_eq_conj hn]

private lemma signedValue_shift {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ (p * p))
    (e : Bool) (z : ZMod (p * p)) :
    signedValue e (χ (z + p)) =
      layerChar χ (signedInv e (reduce p z)) * signedValue e (χ z) := by
  by_cases hz : IsUnit z
  · have he : z + (p : ZMod (p * p)) = (1 + scale p ((reduce p z)⁻¹)) * z := by
      rw [← reduce_inv_of_unit hz, scale_reduce, add_mul, one_mul, mul_assoc,
        ZMod.inv_mul_of_unit z hz, mul_one]
    rw [he, map_mul]
    change signedValue e (layerChar χ ((reduce p z)⁻¹) * χ z) = _
    cases e
    · rfl
    · simp only [signedValue, signedInv, ↓reduceIte, star_mul,
        layerChar_star]
      exact mul_comm _ _
  · have hred : reduce p (z + (p : ZMod (p * p))) = reduce p z := by
      rw [map_add, map_natCast, ZMod.natCast_self, add_zero]
    have hzp : ¬IsUnit (z + (p : ZMod (p * p))) := by
      rw [isUnit_iff_reduce_ne_zero, hred, ← isUnit_iff_reduce_ne_zero]
      exact hz
    rw [MulChar.map_nonunit _ hz, MulChar.map_nonunit _ hzp]
    cases e <;> simp [signedValue]

private lemma layerChar_sum {ι : Type*} {p : ℕ} [NeZero p]
    (χ : DirichletCharacter ℂ (p * p)) (s : Finset ι) (a : ι → ZMod p) :
    layerChar χ (∑ i ∈ s, a i) = ∏ i ∈ s, layerChar χ (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

-- The finite translation argument is adapted from KloostermanPrimePowerWeil.
private lemma sum_localize {ι : Type*} [Fintype ι]
    (e : ι ≃ ι) (F c : ι → ℂ) (hc : ∀ x, c (e x) = c x)
    (hF : ∀ x, F (e x) = c x * F x) :
    ∑ x, F x = ∑ x, if c x = 1 then F x else 0 := by
  classical
  let G : ι → ℂ := fun x ↦ if c x = 1 then 0 else F x / (c x - 1)
  have hg (x : ι) : G (e x) - G x = if c x = 1 then 0 else F x := by
    simp only [G, hc, hF]
    by_cases hx : c x = 1
    · simp [hx]
    · simp only [hx, ite_false]
      field_simp
  have hz : (∑ x, if c x = 1 then 0 else F x) = 0 := by
    simp_rw [← hg]
    rw [sum_sub_distrib, Equiv.sum_comp, sub_self]
  calc
    _ = (∑ x, if c x = 1 then F x else 0) +
        (∑ x, if c x = 1 then 0 else F x) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      split_ifs <;> simp
    _ = _ := by rw [hz, add_zero]

private def stationary {ι : Type*} [Fintype ι] {p : ℕ}
    (a : ι → ZMod p) (e : ι → Bool) (u : ZMod p) : ZMod p :=
  ∑ i, signedInv (e i) (u + a i)

private lemma correlation_localize {ι : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime]
    {χ : DirichletCharacter ℂ (p * p)} (hχ : χ.IsPrimitive)
    (b : ι → ZMod (p * p)) (e : ι → Bool) :
    let F := fun x : ZMod (p * p) => ∏ i, signedValue (e i) (χ (x + b i))
    ∑ x, F x = ∑ x, if stationary (reduce p ∘ b) e (reduce p x) = 0 then F x else 0 := by
  classical
  intro F
  let R := stationary (reduce p ∘ b) e
  let c := layerChar χ ∘ R ∘ reduce p
  have hc (x : ZMod (p * p)) : c (x + (p : ZMod (p * p))) = c x := by
    dsimp only [c, Function.comp_apply]
    rw [map_add, map_natCast, ZMod.natCast_self, add_zero]
  have hF (x : ZMod (p * p)) : F (x + (p : ZMod (p * p))) = c x * F x := by
    calc
      _ = ∏ i, (layerChar χ (signedInv (e i) (reduce p x + reduce p (b i))) *
          signedValue (e i) (χ (x + b i))) := by
        apply prod_congr rfl
        intro i _
        rw [add_right_comm, signedValue_shift, map_add]
      _ = _ := by
        rw [prod_mul_distrib, ← layerChar_sum]
        rfl
  rw [sum_localize (Equiv.addRight (p : ZMod (p * p))) F c hc hF]
  simp only [c, R, Function.comp_apply, layerChar_eq_one_iff hχ]

open Polynomial

private def sign {p : ℕ} (e : Bool) : ZMod p := if e then -1 else 1

private lemma sign_mul_inv {p : ℕ} (e : Bool) (z : ZMod p) :
    sign e * z⁻¹ = signedInv e z := by
  cases e <;> simp [sign, signedInv]

private def stationaryPolynomial {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (a : ι → ZMod p) (e : ι → Bool) : Polynomial (ZMod p) :=
  ∑ i, C (sign (e i)) * ∏ j ∈ (univ.erase i), (X + C (a j))

private lemma eval_stationaryPolynomial {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (a : ι → ZMod p) (e : ι → Bool) (u : ZMod p) :
    (stationaryPolynomial a e).eval u =
      ∑ i, sign (e i) * ∏ j ∈ (univ.erase i), (u + a j) := by
  change (evalRingHom u) (∑ i, C (sign (e i)) * ∏ j ∈ (univ.erase i), (X + C (a j))) = _
  simp [map_sum, Polynomial.eval_prod]

private lemma stationaryPolynomial_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} [Fact p.Prime] (a : ι → ZMod p) (e : ι → Bool)
    (i : ι) (hi : ∀ j, j ≠ i → a j ≠ a i) : stationaryPolynomial a e ≠ 0 := by
  intro hzero
  have hval := eval_stationaryPolynomial a e (-a i)
  rw [hzero, eval_zero, Finset.sum_eq_single i] at hval
  · have hsign : (sign (e i) : ZMod p) ≠ 0 := by
      unfold sign
      split_ifs <;> simp
    have hprod : ∏ j ∈ (univ.erase i), (-a i + a j) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by
      intro j hj
      simpa [add_comm (-a i), ← sub_eq_add_neg, sub_ne_zero] using hi j (mem_erase.mp hj).1)
    exact (mul_ne_zero hsign hprod) hval.symm
  · intro j _ hji
    have hmem : i ∈ (univ : Finset ι).erase j := mem_erase.mpr ⟨hji.symm, mem_univ i⟩
    rw [Finset.prod_eq_zero hmem (neg_add_cancel (a i)), mul_zero]
  · simp

private lemma natDegree_stationaryPolynomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} [Fact p.Prime] (a : ι → ZMod p) (e : ι → Bool) :
    (stationaryPolynomial a e).natDegree ≤ Fintype.card ι - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  calc
    _ ≤ (C (sign (e i) : ZMod p)).natDegree +
        (∏ j ∈ (univ.erase i), (X + C (a j))).natDegree := natDegree_mul_le
    _ = (∏ j ∈ (univ.erase i), (X + C (a j))).natDegree := by simp
    _ ≤ ∑ j ∈ (univ.erase i), (X + C (a j)).natDegree :=
      natDegree_prod_le _ _
    _ = Fintype.card ι - 1 := by
      simp [Finset.card_erase_of_mem (mem_univ i)]

private lemma eval_stationaryPolynomial_of_no_pole {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} [Fact p.Prime] (a : ι → ZMod p) (e : ι → Bool) (u : ZMod p)
    (hu : ∀ i, u + a i ≠ 0) :
    (stationaryPolynomial a e).eval u = stationary a e u * ∏ i, (u + a i) := by
  rw [eval_stationaryPolynomial, stationary, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs =>
    rw [← Finset.prod_erase_mul univ (fun j => u + a j) (mem_univ i)]
  rw [← sign_mul_inv, mul_assoc, mul_left_comm ((u + a i)⁻¹),
    inv_mul_cancel₀ (hu i), mul_one]

private lemma reduce_preimage_card {p : ℕ} [Fact p.Prime] (s : Finset (ZMod p)) :
    (univ.filter fun x : ZMod (p * p) => reduce p x ∈ s).card = s.card * p := by
  classical
  let f := reduce p
  have hf := ZMod.castHom_surjective (dvd_mul_right p p)
  have hc (v w : ZMod p) :
      (univ.filter fun x : ZMod (p * p) => f x = w).card =
        (univ.filter fun x : ZMod (p * p) => f x = v).card :=
    AddMonoidHom.card_fiber_eq_of_mem_range f.toAddMonoidHom (hf w) (hf v)
  have hcard (v : ZMod p) : (univ.filter fun x : ZMod (p * p) => f x = v).card = p := by
    have hsum := sum_card_fiberwise_eq_card_filter
      (univ : Finset (ZMod (p * p))) (univ : Finset (ZMod p)) f
    simp only [hc v, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mem_univ,
      filter_true] at hsum
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos p) hsum
  change (univ.filter fun x : ZMod (p * p) => f x ∈ s).card = s.card * p
  rw [← sum_card_fiberwise_eq_card_filter, sum_congr rfl (fun v _ => hcard v),
    sum_const, nsmul_eq_mul]
  rfl

theorem prime_square_correlation_bound {ι : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime]
    {χ : DirichletCharacter ℂ (p * p)} (hχ : χ.IsPrimitive)
    (b : ι → ZMod (p * p)) (e : ι → Bool)
    (i : ι) (hi : ∀ j, j ≠ i →
      ZMod.castHom (dvd_mul_right p p) (ZMod p) (b j) ≠
        ZMod.castHom (dvd_mul_right p p) (ZMod p) (b i)) :
    ‖∑ x : ZMod (p * p), ∏ j, (if e j then star (χ (x + b j)) else χ (x + b j))‖ ≤
      (p : ℝ) * ((Fintype.card ι - 1 : ℕ) : ℝ) := by
  classical
  let F := fun x : ZMod (p * p) => ∏ j, signedValue (e j) (χ (x + b j))
  let a := reduce p ∘ b
  let P := stationaryPolynomial a e
  let R := stationary a e
  have hP : P ≠ 0 := stationaryPolynomial_ne_zero a e i hi
  let s := P.roots.toFinset
  have hs (u : ZMod p) : u ∈ s ↔ P.eval u = 0 := by
    simp [s, Polynomial.mem_roots hP, Polynomial.IsRoot]
  change ‖∑ x, F x‖ ≤ _
  rw [correlation_localize hχ b e]
  have hpoint (x : ZMod (p * p)) :
      ‖if R (reduce p x) = 0 then F x else 0‖ ≤
        if reduce p x ∈ s then (1 : ℝ) else 0 := by
    have hnorm : ‖F x‖ ≤ 1 := by
      dsimp only [F]
      rw [norm_prod]
      refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
      unfold signedValue
      split_ifs <;> simpa using χ.norm_le_one (x + b j)
    by_cases hr : R (reduce p x) = 0
    · rw [ite_eq_left hr]
      by_cases hu : ∀ j, IsUnit (x + b j)
      · have ha (j : ι) : reduce p x + a j ≠ 0 := by
          simpa only [a, Function.comp_apply, ← map_add] using
            (isUnit_iff_reduce_ne_zero (x + b j)).mp (hu j)
        have hroot : reduce p x ∈ s := (hs _).mpr (by
          rw [eval_stationaryPolynomial_of_no_pole a e _ ha]
          change R (reduce p x) * _ = 0
          rw [hr, zero_mul])
        rwa [ite_eq_left hroot]
      · push Not at hu
        obtain ⟨j, hj⟩ := hu
        have hz : F x = 0 := by
          apply Finset.prod_eq_zero (mem_univ j)
          rw [MulChar.map_nonunit _ hj]
          cases e j <;> simp [signedValue]
        rw [hz, norm_zero]
        split_ifs <;> norm_num
    · rw [ite_eq_right hr, norm_zero]
      split_ifs <;> norm_num
  calc
    _ ≤ ∑ x : ZMod (p * p), ‖if R (reduce p x) = 0 then F x else 0‖ :=
      norm_sum_le _ _
    _ ≤ ∑ x : ZMod (p * p), if reduce p x ∈ s then (1 : ℝ) else 0 :=
      Finset.sum_le_sum fun x _ => hpoint x
    _ = (s.card : ℝ) * p := by rw [Finset.sum_boole, reduce_preimage_card, Nat.cast_mul]
    _ ≤ (p : ℝ) * ((Fintype.card ι - 1 : ℕ) : ℝ) := by
      rw [mul_comm (p : ℝ)]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact_mod_cast
        (Multiset.toFinset_card_le P.roots).trans
          (P.card_roots'.trans (natDegree_stationaryPolynomial a e))

def crtLeft {m n : ℕ} (h : Nat.Coprime m n) (χ : DirichletCharacter ℂ (m * n)) :
    DirichletCharacter ℂ m where
  toFun x := χ ((ZMod.chineseRemainder h).symm (x, 1))
  map_one' := by
    change χ ((ZMod.chineseRemainder h).symm (1 : ZMod m × ZMod n)) = 1
    rw [map_one, map_one]
  map_mul' x y := by
    let E := ZMod.chineseRemainder h
    change χ (E.symm (x * y, 1)) = χ (E.symm (x, 1)) * χ (E.symm (y, 1))
    rw [← map_mul χ, ← map_mul E.symm, Prod.mk_mul_mk, mul_one]
  map_nonunit' x hx := by
    change χ ((ZMod.chineseRemainder h).symm (x, 1)) = 0
    refine χ.map_nonunit ?_
    intro hu
    apply hx
    have hunit := hu.map (ZMod.chineseRemainder h).toRingHom
    change IsUnit ((ZMod.chineseRemainder h) ((ZMod.chineseRemainder h).symm (x, 1))) at hunit
    rw [RingEquiv.apply_symm_apply] at hunit
    exact (Prod.isUnit_iff.mp hunit).1

def crtRight {m n : ℕ} (h : Nat.Coprime m n) (χ : DirichletCharacter ℂ (m * n)) :
    DirichletCharacter ℂ n where
  toFun y := χ ((ZMod.chineseRemainder h).symm (1, y))
  map_one' := by
    change χ ((ZMod.chineseRemainder h).symm (1 : ZMod m × ZMod n)) = 1
    rw [map_one, map_one]
  map_mul' x y := by
    let E := ZMod.chineseRemainder h
    change χ (E.symm (1, x * y)) = χ (E.symm (1, x)) * χ (E.symm (1, y))
    rw [← map_mul χ, ← map_mul E.symm, Prod.mk_mul_mk, mul_one]
  map_nonunit' x hx := by
    change χ ((ZMod.chineseRemainder h).symm (1, x)) = 0
    refine χ.map_nonunit ?_
    intro hu
    apply hx
    have hunit := hu.map (ZMod.chineseRemainder h).toRingHom
    change IsUnit ((ZMod.chineseRemainder h) ((ZMod.chineseRemainder h).symm (1, x))) at hunit
    rw [RingEquiv.apply_symm_apply] at hunit
    exact (Prod.isUnit_iff.mp hunit).2

private lemma crt_eval {m n : ℕ} (h : Nat.Coprime m n) (χ : DirichletCharacter ℂ (m * n))
    (x : ZMod m) (y : ZMod n) :
    χ ((ZMod.chineseRemainder h).symm (x, y)) = crtLeft h χ x * crtRight h χ y := by
  change χ ((ZMod.chineseRemainder h).symm (x, y)) =
    χ ((ZMod.chineseRemainder h).symm (x, 1)) * χ ((ZMod.chineseRemainder h).symm (1, y))
  rw [← map_mul χ, ← map_mul (ZMod.chineseRemainder h).symm, Prod.mk_mul_mk, mul_one, one_mul]

private lemma crt_fst {m n : ℕ} (h : Nat.Coprime m n) (x : ZMod (m * n)) :
    (ZMod.chineseRemainder h x).1 = ZMod.castHom (dvd_mul_right m n) (ZMod m) x := by
  exact congrFun (congrArg DFunLike.coe (RingHom.ext_zmod _ _ :
    (RingHom.fst _ _).comp (ZMod.chineseRemainder h).toRingHom =
      ZMod.castHom (dvd_mul_right m n) (ZMod m))) x

private lemma crt_snd {m n : ℕ} (h : Nat.Coprime m n) (x : ZMod (m * n)) :
    (ZMod.chineseRemainder h x).2 = ZMod.castHom (dvd_mul_left n m) (ZMod n) x := by
  exact congrFun (congrArg DFunLike.coe (RingHom.ext_zmod _ _ :
    (RingHom.snd _ _).comp (ZMod.chineseRemainder h).toRingHom =
      ZMod.castHom (dvd_mul_left n m) (ZMod n))) x

private lemma crt_changeLevel {m n : ℕ} (h : Nat.Coprime m n)
    (χ : DirichletCharacter ℂ (m * n)) :
    (crtLeft h χ).changeLevel (dvd_mul_right m n) *
      (crtRight h χ).changeLevel (dvd_mul_left n m) = χ := by
  ext u
  rw [MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    DirichletCharacter.changeLevel_eq_cast_of_dvd]
  rw [← ZMod.castHom_apply (h := dvd_mul_right m n), ← ZMod.castHom_apply (h := dvd_mul_left n m),
    ← crt_fst h, ← crt_snd h, ← crt_eval]
  exact congrArg χ ((ZMod.chineseRemainder h).symm_apply_apply (u : ZMod (m * n)))

-- The conductor argument also occurs in primitive_factor_coprime in the Linnik formalization.
theorem crt_factors_primitive {m n : ℕ} [NeZero m] [NeZero n]
    (h : Nat.Coprime m n) {χ : DirichletCharacter ℂ (m * n)} (hχ : χ.IsPrimitive) :
    (crtLeft h χ).IsPrimitive ∧ (crtRight h χ).IsPrimitive := by
  have : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let χm := crtLeft h χ
  let χn := crtRight h χ
  have hm := χm.conductor_dvd_level
  have hn := χn.conductor_dvd_level
  have hd := DirichletCharacter.conductor_mul_dvd_lcm_conductor
    (χm.changeLevel (dvd_mul_right m n)) (χn.changeLevel (dvd_mul_left n m))
  have hχ' : χ.conductor = m * n := hχ
  rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel,
    show χm.changeLevel (dvd_mul_right m n) * χn.changeLevel (dvd_mul_left n m) = χ from
      crt_changeLevel h χ, hχ'] at hd
  rw [(h.of_dvd hm hn).lcm_eq_mul] at hd
  have hmpos := Nat.pos_of_ne_zero χm.conductor_ne_zero
  have hnpos := Nat.pos_of_ne_zero χn.conductor_ne_zero
  have hprod := Nat.le_of_dvd (Nat.mul_pos hmpos hnpos) hd
  have hmle := Nat.le_of_dvd (NeZero.pos m) hm
  have hnle := Nat.le_of_dvd (NeZero.pos n) hn
  constructor
  · refine le_antisymm hmle ?_
    by_contra! hlt
    exact (not_lt_of_ge hprod) ((Nat.mul_lt_mul_of_pos_right hlt hnpos).trans_le
      (Nat.mul_le_mul_left m hnle))
  · refine le_antisymm hnle ?_
    by_contra! hlt
    exact (not_lt_of_ge hprod) ((Nat.mul_lt_mul_of_pos_left hlt hmpos).trans_le
      (Nat.mul_le_mul_right n hmle))

private lemma signedValue_mul (e : Bool) (a b : ℂ) :
    signedValue e (a * b) = signedValue e a * signedValue e b := by
  cases e <;> simp [signedValue]

theorem crt_correlation_factorization {ι : Type*} [Fintype ι]
    {m n : ℕ} [NeZero m] [NeZero n] (h : Nat.Coprime m n)
    (χ : DirichletCharacter ℂ (m * n)) (b : ι → ZMod (m * n)) (e : ι → Bool) :
    (∑ x : ZMod (m * n),
      ∏ j, (if e j then star (χ (x + b j)) else χ (x + b j))) =
    (∑ x : ZMod m, ∏ j, if e j then
      star (crtLeft h χ (x + ZMod.castHom (dvd_mul_right m n) (ZMod m) (b j)))
      else crtLeft h χ (x + ZMod.castHom (dvd_mul_right m n) (ZMod m) (b j))) *
    (∑ x : ZMod n, ∏ j, if e j then
      star (crtRight h χ (x + ZMod.castHom (dvd_mul_left n m) (ZMod n) (b j)))
      else crtRight h χ (x + ZMod.castHom (dvd_mul_left n m) (ZMod n) (b j))) := by
  classical
  let E := ZMod.chineseRemainder h
  let F := fun x : ZMod (m * n) => ∏ j, signedValue (e j) (χ (x + b j))
  let L := fun x : ZMod m => ∏ j, signedValue (e j) (crtLeft h χ (x + (E (b j)).1))
  let R := fun x : ZMod n => ∏ j, signedValue (e j) (crtRight h χ (x + (E (b j)).2))
  have hsplit (x : ZMod m × ZMod n) : F (E.symm x) = L x.1 * R x.2 := by
    change (∏ j, signedValue (e j) (χ (E.symm x + b j))) = _
    rw [← Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    rw [← E.symm_apply_apply (b j), ← map_add]
    change signedValue (e j) (χ (E.symm (x.1 + (E (b j)).1, x.2 + (E (b j)).2))) = _
    rw [crt_eval, signedValue_mul]
    simp only [RingEquiv.apply_symm_apply]
  have hsum : ∑ x, F x = (∑ x, L x) * (∑ y, R y) := by
    rw [← Equiv.sum_comp E.symm.toEquiv F]
    change (∑ x : ZMod m × ZMod n, F (E.symm x)) = _
    simp_rw [hsplit]
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  simpa only [F, L, R, E, crt_fst, crt_snd, signedValue] using hsum

end

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Finset
open PostgrhPolyaVinogradovBurgessShortChars

noncomputable section

def complete_correlation {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (v : ι → ℕ) (e : ι → Bool) : ℂ :=
  ∑ x : ZMod q, ∏ j, if e j then star (χ (x + (v j : ZMod q))) else χ (x + (v j : ZMod q))

lemma complete_correlation_le_modulus {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (v : ι → ℕ) (e : ι → Bool) :
    ‖complete_correlation χ v e‖ ≤ (q : ℝ) := by
  unfold complete_correlation
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : ZMod q, (1 : ℝ) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [norm_prod]
      apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      intro j _
      cases h : e j <;> simpa [h] using χ.norm_le_one (x + (v j : ZMod q))
    _ = _ := by simp [ZMod.card]

lemma prime_correlation_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} [NeZero p] (hp : p.Prime) (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1)
    (v : ι → ℕ) (e : ι → Bool) (i : ι)
    (hi : ∀ j, j ≠ i → (v j : ZMod p) ≠ (v i : ZMod p)) :
    ‖complete_correlation χ v e‖ ≤ (Fintype.card ι : ℝ) * Real.sqrt (p : ℝ) := by
  let d := orderOf χ
  have hd : 1 < d := by
    have hp' : 0 < orderOf χ := orderOf_pos_iff.mpr (isOfFinOrder_of_finite χ)
    have hn : orderOf χ ≠ 1 := fun h => hχ (orderOf_eq_one_iff.mp h)
    dsimp [d]
    omega
  let pts : ι → ZMod p := fun j => -(v j : ZMod p)
  let A := Finset.univ.image pts
  let w : ι → ℕ := fun j => if e j then d - 1 else 1
  let u : ZMod p → ℕ := fun a => ∑ j ∈ Finset.univ.filter (fun j => pts j = a), w j
  have hmem : pts i ∈ A := Finset.mem_image_of_mem pts (Finset.mem_univ i)
  have hsingle : Finset.univ.filter (fun j => pts j = pts i) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    by_contra hne
    exact hi j hne (neg_inj.mp h)
  have hn : ¬∀ a ∈ A, orderOf χ ∣ u a := by
    intro h
    have hw := h (pts i) hmem
    change d ∣ u (pts i) at hw
    simp only [u, hsingle, Finset.sum_singleton] at hw
    have hw₀ : 0 < w i := by dsimp [w]; split <;> omega
    have hw₁ : w i < d := by dsimp [w]; split <;> omega
    exact (not_le_of_gt hw₁) (Nat.le_of_dvd hw₀ hw)
  have heq (x : ZMod p) :
      (∏ j, if e j then star (χ (x + (v j : ZMod p))) else χ (x + (v j : ZMod p))) =
        χ (∏ a ∈ A, (x - a) ^ u a) := by
    have ht (j : ι) :
        (if e j then star (χ (x + (v j : ZMod p))) else χ (x + (v j : ZMod p))) =
          χ ((x - pts j) ^ w j) := by
      cases h : e j <;> simp [h, pts, w, d, star_dirichlet_eq_pow hp hχ]
    simp_rw [ht, ← map_prod]
    congr 1
    rw [← Finset.prod_fiberwise_of_maps_to (g := pts)
      (fun j _ => Finset.mem_image_of_mem pts (Finset.mem_univ j))]
    refine Finset.prod_congr rfl fun a _ => ?_
    have hf :
        (∏ j ∈ Finset.univ.filter (fun j => pts j = a), (x - pts j) ^ w j) =
          ∏ j ∈ Finset.univ.filter (fun j => pts j = a), (x - a) ^ w j :=
      Finset.prod_congr rfl (fun _ hj => by rw [(Finset.mem_filter.mp hj).2])
    rw [hf, Finset.prod_pow_eq_pow_sum]
  have hcard : (A.card : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Finset.card_image_le.trans (le_of_eq (Finset.card_univ : _ = Fintype.card ι))
  unfold complete_correlation
  simp_rw [heq]
  exact (weil_poly_char_sum hp hχ ⟨_, hmem⟩ u hn).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

private def correlation_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (v : ι → ℕ) (i : ι) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (Nat.gcd q (((v i : ℤ) - (v j : ℤ)).natAbs) : ℝ)

private lemma gcd_weight_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (v : ι → ℕ) (i : ι) : 1 ≤ correlation_weight q v i := by
  refine Finset.one_le_prod₀ fun j _ => ?_
  exact_mod_cast Nat.gcd_pos_of_pos_left (((v i : ℤ) - (v j : ℤ)).natAbs) (NeZero.pos q)

private lemma gcd_weight_dvd_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q p : ℕ} [NeZero q] (hpq : p ∣ q) (v : ι → ℕ) (i j : ι) (hj : j ≠ i)
    (he : (v j : ZMod p) = (v i : ZMod p)) :
    (p : ℝ) ≤ correlation_weight q v i := by
  have hdiv : p ∣ ((v i : ℤ) - (v j : ℤ)).natAbs := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd ((v i : ℤ) - (v j : ℤ)) p).mp (by
      push_cast
      exact sub_eq_zero.mpr he.symm)
    simpa using (Int.natAbs_dvd_natAbs.mpr hh)
  have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
  have hpos := Nat.gcd_pos_of_pos_left (((v i : ℤ) - (v j : ℤ)).natAbs) (NeZero.pos q)
  refine (show (p : ℝ) ≤ (Nat.gcd q (((v i : ℤ) - (v j : ℤ)).natAbs) : ℝ) by
    exact_mod_cast Nat.le_of_dvd hpos (Nat.dvd_gcd hpq hdiv)).trans ?_
  unfold correlation_weight
  rw [← Finset.prod_erase_mul _ _ hmem]
  refine le_mul_of_one_le_left (by positivity) (Finset.one_le_prod₀ fun k _ => ?_)
  exact_mod_cast Nat.gcd_pos_of_pos_left (((v i : ℤ) - (v k : ℤ)).natAbs) (NeZero.pos q)

private lemma prime_correlation_weighted {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} [NeZero p] (hp : p.Prime) (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1)
    (v : ι → ℕ) (e : ι → Bool) (i : ι) :
    ‖complete_correlation χ v e‖ ≤
      (Fintype.card ι : ℝ) * Real.sqrt (p : ℝ) * correlation_weight p v i := by
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by
    have := Fintype.card_pos_iff.mpr ⟨i⟩
    exact_mod_cast this
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp.pos
  have hf := one_le_mul_of_one_le_of_one_le hcard (Real.one_le_sqrt.mpr hpR)
  by_cases hi : ∀ j, j ≠ i → (v j : ZMod p) ≠ (v i : ZMod p)
  · exact (prime_correlation_singleton hp χ hχ v e i hi).trans
      (le_mul_of_one_le_right (by positivity) (gcd_weight_one_le v i))
  · push Not at hi
    obtain ⟨j, hj, he⟩ := hi
    exact (complete_correlation_le_modulus χ v e).trans
      ((le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ p) hf).trans
        (mul_le_mul_of_nonneg_left (gcd_weight_dvd_le dvd_rfl v i j hj he) (by positivity)))

private lemma prime_square_correlation_weighted {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} [Fact p.Prime] [NeZero (p * p)] (χ : DirichletCharacter ℂ (p * p))
    (hχ : χ.IsPrimitive) (v : ι → ℕ) (e : ι → Bool) (i : ι) :
    ‖complete_correlation χ v e‖ ≤
      (Fintype.card ι : ℝ) * (p : ℝ) * correlation_weight (p * p) v i := by
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by
    have := Fintype.card_pos_iff.mpr ⟨i⟩
    exact_mod_cast this
  by_cases hi : ∀ j, j ≠ i → (v j : ZMod p) ≠ (v i : ZMod p)
  · have h := prime_square_correlation_bound hχ (fun j => (v j : ZMod (p * p))) e i
      (fun j hj => by simpa only [map_natCast] using hi j hj)
    refine h.trans ?_
    have h1 : ((Fintype.card ι - 1 : ℕ) : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast Nat.sub_le (Fintype.card ι) 1
    have hW := gcd_weight_one_le (q := p * p) v i
    calc
      _ ≤ (p : ℝ) * (Fintype.card ι : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg p)
      _ = (Fintype.card ι : ℝ) * (p : ℝ) := mul_comm _ _
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hW
  · push Not at hi
    obtain ⟨j, hj, he⟩ := hi
    have hW := gcd_weight_dvd_le (dvd_mul_right p p) v i j hj he
    have hW₀ := (Nat.cast_nonneg (α := ℝ) p).trans hW
    refine (complete_correlation_le_modulus χ v e).trans ?_
    push_cast
    calc
      (p : ℝ) * p ≤ (1 * (p : ℝ)) * correlation_weight (p * p) v i := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg p)
      _ ≤ _ := by gcongr

-- The coprime decomposition follows the Linnik development of
-- leaneval-deepseek, revision 896822d055dbaee35de1ca04cf46c2bf203000c9.
private lemma gcd_mul_coprime {u w n : ℕ} (h : u.Coprime w) :
    Nat.gcd (u * w) n = Nat.gcd u n * Nat.gcd w n := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [Nat.gcd_comm (u * w) n, Nat.gcd_comm u n, Nat.gcd_comm w n]
    exact gcd_mul_dvd_mul_gcd n u w
  · apply Nat.dvd_gcd
    · exact Nat.mul_dvd_mul (Nat.gcd_dvd_left u n) (Nat.gcd_dvd_left w n)
    · exact (h.of_dvd (Nat.gcd_dvd_left u n) (Nat.gcd_dvd_left w n)).mul_dvd_of_dvd_of_dvd
        (Nat.gcd_dvd_right u n) (Nat.gcd_dvd_right w n)

private lemma split_non_prime_power {q : ℕ} (hq : 2 ≤ q) (hpp : ¬IsPrimePow q) :
    ∃ u w : ℕ, 1 < u ∧ 1 < w ∧ u.Coprime w ∧ u * w = q := by
  have hq1 : q ≠ 1 := by omega
  have hq0 : q ≠ 0 := by omega
  have hp := Nat.minFac_prime hq1
  have he := hp.factorization_pos_of_dvd hq0 (Nat.minFac_dvd q)
  refine ⟨q.minFac ^ q.factorization q.minFac, q / q.minFac ^ q.factorization q.minFac,
    Nat.one_lt_pow he.ne' hp.one_lt, ?_,
    (Nat.coprime_ordCompl hp hq0).pow_left _, Nat.ordProj_mul_ordCompl_eq_self q q.minFac⟩
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt (Nat.ordCompl_pos q.minFac hq0)) with h | h
  · exact h
  · exfalso
    apply hpp
    rw [isPrimePow_iff_minFac_pow_factorization_eq hq1]
    have heq := Nat.ordProj_mul_ordCompl_eq_self q q.minFac
    rw [← h, Nat.mul_one] at heq
    exact heq

private lemma cube_free_correlation_weighted {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℕ) (e : ι → Bool) (i : ι) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hcube : ∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ q) :
    ‖complete_correlation χ v e‖ ≤
      (Fintype.card ι : ℝ) ^ q.primeFactors.card * Real.sqrt (q : ℝ) *
        correlation_weight q v i := by
  revert ‹NeZero q› χ hprim hcube
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq0 χ hprim hcube
    have hqpos := NeZero.pos q
    by_cases hpp : IsPrimePow q
    · obtain ⟨p, k, hp, hk, heq⟩ := (isPrimePow_nat_iff q).mp hpp
      have hk' : k ≤ 2 := by
        by_contra! h
        apply hcube p hp
        rw [← heq]
        exact pow_dvd_pow p h
      rcases (by omega : k = 1 ∨ k = 2) with h | h
      · rw [h, pow_one] at heq
        subst q
        rw [hp.primeFactors, Finset.card_singleton, pow_one]
        exact prime_correlation_weighted hp χ (primitive_ne_one hp.two_le hprim) v e i
      · have hq : q = p * p := by rw [← heq, h, pow_two]
        clear heq
        subst q
        let : Fact p.Prime := ⟨hp⟩
        have hpfs : (p * p).primeFactors.card = 1 := by
          rw [← pow_two, Nat.primeFactors_pow p (by decide : (2 : ℕ) ≠ 0), hp.primeFactors]
          simp
        have hsq : Real.sqrt ((p * p : ℕ) : ℝ) = (p : ℝ) := by
          rw [Nat.cast_mul, ← pow_two, Real.sqrt_sq (Nat.cast_nonneg p)]
        rw [hpfs, pow_one, hsq]
        exact prime_square_correlation_weighted χ hprim v e i
    · by_cases hq : q = 1
      · subst q
        simpa [correlation_weight] using complete_correlation_le_modulus χ v e
      have hq2 : 2 ≤ q := by omega
      obtain ⟨u, w, hu, hw, huw, rfl⟩ := split_non_prime_power hq2 hpp
      have : NeZero u := ⟨by omega⟩
      have : NeZero w := ⟨by omega⟩
      have hltu : u < u * w := by nlinarith
      have hltw : w < u * w := by nlinarith
      obtain ⟨hpu, hpw⟩ := crt_factors_primitive huw hprim
      have hcu : ∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ u :=
        fun p hp h => hcube p hp (dvd_mul_of_dvd_left h w)
      have hcw : ∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ w :=
        fun p hp h => hcube p hp (dvd_mul_of_dvd_right h u)
      have hc :
          complete_correlation χ v e =
            complete_correlation (crtLeft huw χ) v e * complete_correlation (crtRight huw χ) v e := by
        simpa only [complete_correlation, map_natCast] using
          crt_correlation_factorization huw χ (fun j => (v j : ZMod (u * w))) e
      have hω : (u * w).primeFactors.card = u.primeFactors.card + w.primeFactors.card := by
        rw [Nat.primeFactors_mul (NeZero.ne u) (NeZero.ne w), Finset.card_union_of_disjoint]
        exact (Nat.disjoint_primeFactors (NeZero.ne u) (NeZero.ne w)).mpr huw
      have hweight : correlation_weight (u * w) v i =
          correlation_weight u v i * correlation_weight w v i := by
        simp only [correlation_weight, gcd_mul_coprime huw, Nat.cast_mul, Finset.prod_mul_distrib]
      rw [hc, norm_mul, hω, pow_add, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg u), hweight]
      have hlu := ih u hltu (crtLeft huw χ) hpu hcu
      have hlw := ih w hltw (crtRight huw χ) hpw hcw
      have hu0 := zero_le_one.trans (gcd_weight_one_le (q := u) v i)
      refine (mul_le_mul hlu hlw (norm_nonneg _) (by positivity)).trans_eq ?_
      ring

theorem cube_free_correlation_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hcube : ∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ q) (v : ι → ℕ) (e : ι → Bool) (i : ι)
    (_huniq : ∀ j, j ≠ i → v j ≠ v i) :
    ‖complete_correlation χ v e‖ ≤
      (Fintype.card ι : ℝ) ^ q.primeFactors.card * Real.sqrt (q : ℝ) *
        ∏ j ∈ Finset.univ.erase i, (Nat.gcd q (((v i : ℤ) - (v j : ℤ)).natAbs) : ℝ) :=
  cube_free_correlation_weighted v e i q χ hprim hcube

end

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Finset
open scoped Classical

-- The divisor-sum and coordinate-freezing arguments adapt Apache-2.0 work from
-- Alex Skidanov et al., leaneval-deepseek, revision 896822d055dbaee35de1ca04cf46c2bf203000c9.
-- Source modules are Submission.Commons.NumberTheory.Divisors.sum_gcd_le_of_pos
-- and Submission.Work.LinnikAreas.CorrAllR.sum_Ww_eq_pow.
private lemma sum_gcd_le_of_pos (B q : ℕ) (hq : 0 < q) :
    ∑ n ∈ Icc 1 B, Nat.gcd n q ≤ B * q.divisors.card := by
  have h_gcd (n : ℕ) :
      Nat.gcd n q = ∑ d ∈ q.divisors.filter (fun d => d ∣ n), Nat.totient d := by
    rw [← Nat.sum_totient (Nat.gcd n q)]
    congr 1
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    have hgcd : Nat.gcd n q ≠ 0 := fun h => hq.ne' (Nat.gcd_eq_zero_iff.mp h).2
    exact ⟨fun h => ⟨⟨h.1.2, hq.ne'⟩, h.1.1⟩, fun h => ⟨⟨h.2, h.1.1⟩, hgcd⟩⟩
  simp_rw [h_gcd, sum_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _d ∈ q.divisors, B := by
      refine sum_le_sum fun d _ => ?_
      have h_card : ((Icc 1 B).filter fun n => d ∣ n).card = B / d := by
        rw [← Nat.Ioc_filter_dvd_card_eq_div B d]
        congr 1
      rw [← sum_filter, sum_const, h_card, nsmul_eq_mul]
      change B / d * Nat.totient d ≤ B
      exact (Nat.mul_le_mul_left _ (Nat.totient_le d)).trans
        (by rw [Nat.mul_comm]; exact Nat.mul_div_le B d)
    _ = _ := by simp [Nat.mul_comm]

private lemma sum_prod_erase_eq {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (i : ι) (G : α → α → ℝ) :
    (∑ w : ι → α, ∏ j ∈ univ.erase i, G (w j) (w i)) =
      ∑ u : α, (∑ v : α, G v u) ^ (Fintype.card ι - 1) := by
  have h {w : ι → α} : (∏ j ∈ univ.erase i, G (w j) (w i)) =
      ∏ j : {j : ι // j ≠ i}, G (w j) (w i) :=
    prod_subtype (univ.erase i) (fun x => by simp) (fun j => G (w j) (w i))
  simp_rw [h]
  rw [← Equiv.sum_comp (Equiv.piSplitAt i (fun _ : ι => α)).symm
    (fun w : ι → α => ∏ j : {j : ι // j ≠ i}, G (w j) (w i)), Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  have hprod (c : {j : ι // j ≠ i} → α) :
      (∏ j : {j : ι // j ≠ i}, G ((Equiv.piSplitAt i (fun _ : ι => α)).symm (u, c) j.1)
        ((Equiv.piSplitAt i (fun _ : ι => α)).symm (u, c) i)) = ∏ j, G (c j) u := by
    refine prod_congr rfl fun j _ => ?_
    rw [Equiv.piSplitAt_symm_apply, Equiv.piSplitAt_symm_apply]
    simp [j.2]
  rw [sum_congr rfl (fun c _ => hprod c)]
  rw [← Fintype.prod_sum (fun (_ : {j : ι // j ≠ i}) (a : α) => G a u)]
  simp [Fintype.card_subtype_compl]

private noncomputable def gcdWeight (q : ℕ) {B : ℕ} (v u : Fin B) : ℝ :=
  if v = u then 0 else (Nat.gcd q ((u : ℤ) - (v : ℤ)).natAbs : ℝ)

private lemma gcdWeight_nonneg (q : ℕ) {B : ℕ} (v u : Fin B) : 0 ≤ gcdWeight q v u := by
  unfold gcdWeight
  split <;> positivity

private lemma sum_gcdWeight_le {q B : ℕ} (hq : q ≠ 0) (u : Fin B) :
    ∑ v : Fin B, gcdWeight q v u ≤ 2 * (B : ℝ) * (q.divisors.card : ℝ) := by
  let S : Finset (Fin B) := univ.erase u
  let T : Finset (Bool × ℕ) := univ ×ˢ Icc 1 B
  let d (v : Fin B) : ℕ := ((u : ℤ) - (v : ℤ)).natAbs
  let f (v : Fin B) : Bool × ℕ := (decide (v < u), d v)
  let g (b : Bool × ℕ) : ℝ := Nat.gcd q b.2
  have hd₁ {v : Fin B} (hv : v < u) : d v = u.val - v.val := by
    change ((u.val : ℤ) - (v.val : ℤ)).natAbs = u.val - v.val
    rw [← Int.ofNat_sub (show v.val ≤ u.val from hv.le), Int.natAbs_natCast]
  have hd₂ {v : Fin B} (hv : u ≤ v) : d v = v.val - u.val := by
    change ((u.val : ℤ) - (v.val : ℤ)).natAbs = v.val - u.val
    rw [show (u.val : ℤ) - (v.val : ℤ) = -((v.val : ℤ) - (u.val : ℤ)) by ring,
      Int.natAbs_neg, ← Int.ofNat_sub (show u.val ≤ v.val from hv), Int.natAbs_natCast]
  have h_inj : Set.InjOn f S := by
    intro v hv w hw heq
    have hsign : decide (v < u) = decide (w < u) := congrArg Prod.fst heq
    have hdist : d v = d w := congrArg Prod.snd heq
    apply Fin.ext
    by_cases hvu : v < u
    · have hwu : w < u := by simpa [hvu] using hsign.symm
      rw [hd₁ hvu, hd₁ hwu] at hdist
      change v.val < u.val at hvu
      change w.val < u.val at hwu
      omega
    · have hwu : ¬w < u := by simpa [hvu] using hsign.symm
      rw [hd₂ (le_of_not_gt hvu), hd₂ (le_of_not_gt hwu)] at hdist
      have hvu' : u.val ≤ v.val := le_of_not_gt hvu
      have hwu' : u.val ≤ w.val := le_of_not_gt hwu
      omega
  have h_maps : S.image f ⊆ T := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
    rw [mem_product]
    refine ⟨mem_univ _, ?_⟩
    have hvne : v.val ≠ u.val := fun h => (mem_erase.mp hv).1 (Fin.ext h)
    change d v ∈ Icc 1 B
    rw [mem_Icc]
    by_cases hvu : v < u
    · rw [hd₁ hvu]
      change v.val < u.val at hvu
      omega
    · rw [hd₂ (le_of_not_gt hvu)]
      have hvu' : u.val ≤ v.val := le_of_not_gt hvu
      omega
  have h_to : ∑ v ∈ S, gcdWeight q v u ≤ ∑ z ∈ T, g z := by
    refine sum_le_sum_of_injOn f h_inj h_maps (fun v hv => ?_) fun z _ _ => by positivity
    simp [gcdWeight, g, f, d, (mem_erase.mp hv).1]
  have h_from : ∑ v : Fin B, gcdWeight q v u = ∑ v ∈ S, gcdWeight q v u := by
    have h := (sum_erase_add univ (fun v => gcdWeight q v u) (mem_univ u)).symm
    have h_zero : gcdWeight q u u = 0 := by simp [gcdWeight]
    rw [h_zero, add_zero] at h
    exact h
  have hsum_cast : ∑ n ∈ Icc 1 B, (Nat.gcd q n : ℝ) ≤ (B : ℝ) * (q.divisors.card : ℝ) := by
    exact_mod_cast (by simpa only [Nat.gcd_comm] using sum_gcd_le_of_pos B q (Nat.pos_of_ne_zero hq) :
      ∑ n ∈ Icc 1 B, Nat.gcd q n ≤ B * q.divisors.card)
  rw [h_from]
  refine h_to.trans ?_
  simp only [T, sum_product, g, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_ofNat]
  linarith only [hsum_cast]

private lemma sum_gcdWeight_prod_le (r B q : ℕ) (hq : q ≠ 0)
    (i : Fin (r + r)) :
    ∑ w : Fin (r + r) → Fin B, ∏ j ∈ univ.erase i, gcdWeight q (w j) (w i) ≤
      (B : ℝ) * (2 * (B : ℝ) * (q.divisors.card : ℝ)) ^ (r + r - 1) := by
  rw [sum_prod_erase_eq]
  calc
    _ ≤ ∑ _u : Fin B, (2 * (B : ℝ) * (q.divisors.card : ℝ)) ^ (r + r - 1) := by
      simp only [Fintype.card_fin]
      refine sum_le_sum fun u _ => pow_le_pow_left₀
        (sum_nonneg fun v _ => gcdWeight_nonneg q v u) (sum_gcdWeight_le hq u) _
    _ = _ := by simp

lemma card_no_singleton_le (r B : ℕ) (hr : 1 ≤ r) :
    (univ.filter fun w : Fin (r + r) → Fin B =>
      ¬∃ i, ∀ j, j ≠ i → w j ≠ w i).card ≤ r ^ (2 * r) * B ^ r := by
  let e : Fin (2 * r) ≃ Fin (r + r) := finCongr (by omega)
  let lift (w : Fin (r + r) → Fin B) (i : Fin (2 * r)) := (w (e i)).val + 1
  let Bad := (Fintype.piFinset fun _ : Fin (2 * r) => Icc 1 B).filter fun w =>
      ∀ i : Fin (2 * r), ∃ j : Fin (2 * r), j ≠ i ∧ w j = w i
  refine (card_le_card_of_injOn (t := Bad) lift ?_ ?_).trans
    (Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.card_bad_tuples_le r B hr)
  · intro w hw
    obtain h := (mem_filter.mp hw).2
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩
    · intro i
      exact mem_Icc.mpr ⟨Nat.succ_pos _, (w (e i)).isLt⟩
    · intro i
      have hw' : ∃ j, j ≠ e i ∧ w j = w (e i) := by
        by_contra hj
        exact h ⟨e i, fun j hje hval => hj ⟨j, hje, hval⟩⟩
      obtain ⟨j, hj, hval⟩ := hw'
      exact ⟨e.symm j, fun hEq => hj (by rw [← hEq, e.apply_symm_apply]),
        by simp [lift, hval]⟩
  · intro w _ z _ h
    funext i
    have hi := congrFun h (e.symm i)
    apply Fin.ext
    simpa [lift] using hi

def shift (B : ℕ) (b : Fin B) : ℕ := b.val + 1

private def shiftEquiv (B : ℕ) : Fin B ≃ (Icc 1 B : Finset ℕ) where
  toFun b := ⟨shift B b, mem_Icc.mpr ⟨by simp [shift], b.isLt⟩⟩
  invFun b := ⟨b.val - 1, by have := mem_Icc.mp b.property; omega⟩
  left_inv b := by
    apply Fin.ext
    simp [shift]
  right_inv b := by
    apply Subtype.ext
    have := (mem_Icc.mp b.property).1
    change b.val - 1 + 1 = b.val
    omega

private def splitTuple (r B : ℕ) :
    ((Fin r → Fin B) × (Fin r → Fin B)) ≃ (Fin (r + r) → Fin B) where
  toFun p := Fin.append p.1 p.2
  invFun w := (fun i => w (Fin.castAdd r i), fun j => w (Fin.natAdd r j))
  left_inv p := by
    apply Prod.ext
    · funext i
      exact Fin.append_left _ _ _
    · funext j
      exact Fin.append_right _ _ _
  right_inv w := by
    funext i
    refine Fin.addCases (motive := fun i =>
      Fin.append (fun j : Fin r => w (Fin.castAdd r j))
        (fun j : Fin r => w (Fin.natAdd r j)) i = w i) (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
    · rw [Fin.append_right]

noncomputable def tupleCorrelation {q r B : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (w : Fin (r + r) → Fin B) : ℂ :=
  complete_correlation χ (fun j => shift B (w j)) (fun j => decide (r ≤ j.val))

lemma tupleCorrelation_norm_le_q {q r B : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (w : Fin (r + r) → Fin B) :
    ‖tupleCorrelation χ w‖ ≤ (q : ℝ) :=
  complete_correlation_le_modulus χ (fun j => shift B (w j)) (fun j => decide (r ≤ j.val))

lemma moment_le_sum_correlation_norm {q r B : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    ∑ x : ZMod q, ‖∑ b ∈ Icc 1 B, χ (x + (b : ZMod q))‖ ^ (2 * r) ≤
      ∑ w : Fin (r + r) → Fin B, ‖tupleCorrelation χ w‖ := by
  let S (x : ZMod q) := ∑ b : Fin B, χ (x + (shift B b : ZMod q))
  have hS (x : ZMod q) : ∑ b ∈ Icc 1 B, χ (x + (b : ZMod q)) = S x := by
    rw [← sum_coe_sort (Icc 1 B), ← Equiv.sum_comp (shiftEquiv B)]
    rfl
  simp_rw [hS]
  have h_expand (x : ZMod q) :
      ((‖S x‖ ^ (2 * r) : ℝ) : ℂ) =
        ∑ w : Fin (r + r) → Fin B, ∏ j : Fin (r + r),
          if r ≤ j.val then star (χ (x + (shift B (w j) : ZMod q)))
          else χ (x + (shift B (w j) : ZMod q)) := by
    have hsq : ((‖S x‖ ^ (2 * r) : ℝ) : ℂ) = S x ^ r * star (S x) ^ r := by
      rw [pow_mul, Complex.ofReal_pow, ← mul_pow]
      congr 1
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hsq]
    let f (b : Fin B) := χ (x + (shift B b : ZMod q))
    have hpow (F : Fin B → ℂ) : (∑ b : Fin B, F b) ^ r =
        ∑ u : Fin r → Fin B, ∏ i : Fin r, F (u i) := by
      rw [← Fintype.prod_sum]
      simp
    rw [show S x = ∑ b : Fin B, f b by rfl, star_sum, hpow, hpow, sum_mul]
    simp_rw [mul_sum]
    let P (u : (Fin r → Fin B) × (Fin r → Fin B)) : ℂ :=
      (∏ i : Fin r, f (u.1 i)) * (∏ j : Fin r, star (f (u.2 j)))
    change (∑ u : Fin r → Fin B, ∑ v : Fin r → Fin B, P (u, v)) = _
    rw [← Fintype.sum_prod_type P, ← Equiv.sum_comp (splitTuple r B).symm P]
    refine sum_congr rfl fun u _ => ?_
    rw [Fin.prod_univ_add]
    dsimp only [P, splitTuple, Equiv.symm_apply_apply]
    congr 1
    · refine prod_congr rfl fun i _ => ?_
      simp [f, Nat.not_le_of_lt i.isLt]
    · refine prod_congr rfl fun j _ => ?_
      simp [f]
  have h_cast : ((∑ x : ZMod q, ‖S x‖ ^ (2 * r) : ℝ) : ℂ) =
      ∑ w : Fin (r + r) → Fin B, tupleCorrelation χ w := by
    rw [Complex.ofReal_sum]
    simp_rw [h_expand, tupleCorrelation, complete_correlation, decide_eq_true_eq]
    exact sum_comm
  calc
    _ = ‖((∑ x : ZMod q, ‖S x‖ ^ (2 * r) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => by positivity)]
    _ ≤ _ := by rw [h_cast]; exact norm_sum_le _ _

private lemma cube_free_moment_raw {r B q : ℕ} [NeZero q] (hr : 1 ≤ r)
    (χ : DirichletCharacter ℂ q)
    (hcorr : ∀ (w : Fin (r + r) → Fin B) (i : Fin (r + r)),
      (∀ j, j ≠ i → w j ≠ w i) →
      ‖tupleCorrelation χ w‖ ≤
        ((r + r : ℕ) : ℝ) ^ q.primeFactors.card * Real.sqrt (q : ℝ) *
          ∏ j ∈ univ.erase i, gcdWeight q (w j) (w i)) :
    ∑ x : ZMod q, ‖∑ b ∈ Icc 1 B, χ (x + (b : ZMod q))‖ ^ (2 * r) ≤
      (r : ℝ) ^ (2 * r) * (B : ℝ) ^ r * (q : ℝ) +
        (((r + r : ℕ) : ℝ) ^ q.primeFactors.card * Real.sqrt (q : ℝ)) *
          (((r + r : ℕ) : ℝ) * ((B : ℝ) * (2 * (B : ℝ) * (q.divisors.card : ℝ)) ^ (r + r - 1))) := by
  let P (w : Fin (r + r) → Fin B) : Prop := ∃ i, ∀ j, j ≠ i → w j ≠ w i
  let F (w : Fin (r + r) → Fin B) (i : Fin (r + r)) : ℝ :=
    ∏ j ∈ univ.erase i, gcdWeight q (w j) (w i)
  let W : ℝ := ((r + r : ℕ) : ℝ) ^ q.primeFactors.card * Real.sqrt (q : ℝ)
  let T : ℝ := (B : ℝ) * (2 * (B : ℝ) * (q.divisors.card : ℝ)) ^ (r + r - 1)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hF (w : Fin (r + r) → Fin B) (i : Fin (r + r)) : 0 ≤ F w i :=
    prod_nonneg fun j _ => gcdWeight_nonneg q (w j) (w i)
  have hgood (w : Fin (r + r) → Fin B) (h : P w) :
      ‖tupleCorrelation χ w‖ ≤ W * ∑ i : Fin (r + r), F w i := by
    obtain ⟨i, hi⟩ := h
    exact (hcorr w i hi).trans (mul_le_mul_of_nonneg_left
      (single_le_sum (fun j _ => hF w j) (mem_univ i)) hW)
  have h_good_sum :
      ∑ w ∈ univ.filter P, ‖tupleCorrelation χ w‖ ≤ W * (((r + r : ℕ) : ℝ) * T) := by
    calc
      _ ≤ ∑ w ∈ univ.filter P, W * ∑ i : Fin (r + r), F w i :=
        sum_le_sum fun w hw => hgood w (mem_filter.mp hw).2
      _ ≤ W * ∑ w : Fin (r + r) → Fin B, ∑ i : Fin (r + r), F w i := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => sum_nonneg fun i _ => hF w i)) hW
      _ ≤ W * ∑ _i : Fin (r + r), T := by
        rw [sum_comm]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum fun i _ => sum_gcdWeight_prod_le r B q (NeZero.ne q) i) hW
      _ = _ := by simp
  have h_bad_sum :
      ∑ w ∈ univ.filter (fun w => ¬P w), ‖tupleCorrelation χ w‖ ≤
        (r : ℝ) ^ (2 * r) * (B : ℝ) ^ r * (q : ℝ) := by
    have hcard : ((univ.filter (fun w => ¬P w)).card : ℝ) ≤
        (r : ℝ) ^ (2 * r) * (B : ℝ) ^ r := by
      exact_mod_cast card_no_singleton_le r B hr
    calc
      _ ≤ ∑ _w ∈ univ.filter (fun w => ¬P w), (q : ℝ) :=
        sum_le_sum fun w _ => tupleCorrelation_norm_le_q χ w
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg q)
  refine (moment_le_sum_correlation_norm χ).trans ?_
  rw [← sum_filter_add_sum_filter_not univ P (fun w => ‖tupleCorrelation χ w‖), add_comm]
  gcongr

private lemma two_pow_card_primeFactors_le_card_divisors {q : ℕ} (hq : q ≠ 0) :
    2 ^ q.primeFactors.card ≤ q.divisors.card := by
  rw [Nat.card_divisors hq, ← prod_const]
  refine prod_le_prod fun p hp => ?_
  exact Nat.succ_le_succ ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hq
    (Nat.dvd_of_mem_primeFactors hp))

private lemma pow_card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 0 < m) :
    ∃ A : ℝ, 0 < A ∧ ∀ q : ℕ, q ≠ 0 →
      (q.divisors.card : ℝ) ^ m ≤ A * (q : ℝ) ^ ε := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨D, hD, hbound⟩ := card_divisors_le_rpow (div_pos hε hmR)
  refine ⟨D ^ m, by positivity, fun q hq => ?_⟩
  calc
    _ ≤ (D * (q : ℝ) ^ (ε / (m : ℝ))) ^ m :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hbound q hq) m
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg q), div_mul_cancel₀ _ hmR.ne']

private lemma cube_free_moment_good_term {r B q : ℕ} (hr : 1 ≤ r) (hq : q ≠ 0) :
    (((r + r : ℕ) : ℝ) ^ q.primeFactors.card * Real.sqrt (q : ℝ)) *
      (((r + r : ℕ) : ℝ) * ((B : ℝ) * (2 * (B : ℝ) * (q.divisors.card : ℝ)) ^ (r + r - 1))) ≤
    (((r + r : ℕ) : ℝ) * (2 : ℝ) ^ (r + r - 1)) * (q.divisors.card : ℝ) ^ (4 * r) *
      ((B : ℝ) ^ (2 * r) * Real.sqrt (q : ℝ)) := by
  let m := r + r
  let D : ℝ := q.divisors.card
  let b : ℝ := B
  let ω := q.primeFactors.card
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hD : 1 ≤ D := by
    have hc : 1 ≤ q.divisors.card := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hq⟩
    dsimp [D]
    exact_mod_cast hc
  have hbase : (m : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast (show m < 2 ^ m from Nat.lt_two_pow_self).le
  have hDpow : (2 : ℝ) ^ ω ≤ D := by
    dsimp [D, ω]
    exact_mod_cast two_pow_card_primeFactors_le_card_divisors hq
  have h_omega : (m : ℝ) ^ ω ≤ D ^ m := calc
    _ ≤ ((2 : ℝ) ^ m) ^ ω := pow_le_pow_left₀ hm0 hbase _
    _ = ((2 : ℝ) ^ ω) ^ m := by rw [← pow_mul, Nat.mul_comm m ω, pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hDpow _
  have h_product : (m : ℝ) ^ ω * D ^ (m - 1) ≤ D ^ (4 * r) := calc
    _ ≤ D ^ m * D ^ (m - 1) :=
      mul_le_mul_of_nonneg_right h_omega (pow_nonneg (zero_le_one.trans hD) _)
    _ ≤ _ := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hD (by dsimp [m]; omega)
  have hBpow : b * b ^ (m - 1) = b ^ (2 * r) := by
    rw [mul_comm b, ← pow_succ]
    congr 1
    dsimp [m]
    omega
  change ((m : ℝ) ^ ω * Real.sqrt (q : ℝ)) * ((m : ℝ) * (b * (2 * b * D) ^ (m - 1))) ≤ _
  calc
    _ = ((m : ℝ) * (2 : ℝ) ^ (m - 1)) * ((m : ℝ) ^ ω * D ^ (m - 1)) *
        ((b * b ^ (m - 1)) * Real.sqrt (q : ℝ)) := by simp only [mul_pow]; ring
    _ ≤ _ := by
      rw [hBpow]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h_product (by positivity)) (by dsimp [b]; positivity)

theorem cube_free_moment (r : ℕ) (hr : 1 ≤ r) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        2 ≤ q → χ.IsPrimitive → χ ≠ 1 → (∀ p : ℕ, p.Prime → ¬p ^ 3 ∣ q) →
        ∀ B : ℕ, B ^ (2 * r) ≤ q →
          ∑ x : ZMod q, ‖∑ b ∈ Icc 1 B, χ (x + (b : ZMod q))‖ ^ (2 * r) ≤
            C * (q : ℝ) ^ ε *
              ((q : ℝ) * (B : ℝ) ^ r + (B : ℝ) ^ (2 * r) * Real.sqrt (q : ℝ)) := by
  intro ε hε
  obtain ⟨A, hA, hD⟩ := pow_card_divisors_le_rpow hε (m := 4 * r) (by omega)
  let K₁ : ℝ := (r : ℝ) ^ (2 * r)
  let K₂ : ℝ := ((r + r : ℕ) : ℝ) * (2 : ℝ) ^ (r + r - 1)
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
  refine ⟨K₁ + K₂ * A + 1, by linarith [mul_nonneg hK₂ hA.le], ?_⟩
  intro q _ χ hq hprim _ hcube B _
  have hq0 : q ≠ 0 := NeZero.ne q
  have h_tuple (w : Fin (r + r) → Fin B) (i : Fin (r + r))
      (huniq : ∀ j, j ≠ i → w j ≠ w i) :
      ‖tupleCorrelation χ w‖ ≤ ((r + r : ℕ) : ℝ) ^ q.primeFactors.card * Real.sqrt (q : ℝ) *
        ∏ j ∈ univ.erase i, gcdWeight q (w j) (w i) := by
    have hshifts : ∀ j, j ≠ i → shift B (w j) ≠ shift B (w i) := by
      intro j hj h
      exact huniq j hj (Fin.ext (Nat.add_right_cancel h))
    have h := cube_free_correlation_bound χ hprim hcube
      (fun j => shift B (w j)) (fun j => decide (r ≤ j.val)) i hshifts
    have h_weight : (∏ j ∈ univ.erase i,
        (Nat.gcd q (((shift B (w i) : ℤ) - (shift B (w j) : ℤ)).natAbs) : ℝ)) =
        ∏ j ∈ univ.erase i, gcdWeight q (w j) (w i) := by
      refine prod_congr rfl fun j hj => ?_
      have hne : w j ≠ w i := huniq j (mem_erase.mp hj).1
      have hdiff : (shift B (w i) : ℤ) - (shift B (w j) : ℤ) =
          ((w i : ℤ) - (w j : ℤ)) := by
        dsimp [shift]
        ring
      rw [gcdWeight, ite_eq_right hne, hdiff]
    simpa only [Fintype.card_fin, h_weight, tupleCorrelation] using h
  have hraw := cube_free_moment_raw hr χ h_tuple
  have h_good := cube_free_moment_good_term (B := B) hr hq0
  let U : ℝ := q * (B : ℝ) ^ r
  let V : ℝ := (B : ℝ) ^ (2 * r) * Real.sqrt (q : ℝ)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hpow : 1 ≤ (q : ℝ) ^ ε :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ q by omega)) hε.le
  calc
    _ ≤ K₁ * U + K₂ * (q.divisors.card : ℝ) ^ (4 * r) * V := by
      refine hraw.trans ?_
      have heq : (r : ℝ) ^ (2 * r) * (B : ℝ) ^ r * (q : ℝ) = K₁ * U := by
        dsimp [K₁, U]
        ring
      rw [heq]
      gcongr
    _ ≤ (K₁ + K₂ * A + 1) * (q : ℝ) ^ ε * (U + V) := by
      have h₁ : K₁ * U ≤ K₁ * (q : ℝ) ^ ε * U := by
        nth_rw 1 [← mul_one K₁]
        gcongr
      have h₂ : K₂ * (q.divisors.card : ℝ) ^ (4 * r) * V ≤
          K₂ * (A * (q : ℝ) ^ ε) * V := by
        gcongr
        exact hD q hq0
      refine (show K₁ * U + K₂ * (q.divisors.card : ℝ) ^ (4 * r) * V ≤
          K₁ * (q : ℝ) ^ ε * U + K₂ * (A * (q : ℝ) ^ ε) * V from by gcongr).trans ?_
      nlinarith only [mul_nonneg (mul_nonneg hK₁ (zero_le_one.trans hpow)) hV,
        mul_nonneg (mul_nonneg (mul_nonneg hK₂ hA.le) (zero_le_one.trans hpow)) hU,
        mul_nonneg (zero_le_one.trans hpow) hU, mul_nonneg (zero_le_one.trans hpow) hV]

theorem burgess_cubefree {r : ℕ} (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q N H : ℕ) (χ : ℕ → ℂ),
      2 ≤ q → 1 ≤ H → (∀ p : ℕ, p.Prime → ¬p ^ 3 ∣ q) →
      χ 1 = 1 → (∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) →
      (∀ m n : ℕ, χ (m * n) = χ m * χ n) → (∀ n : ℕ, χ (n + q) = χ n) →
      (∃ n : ℕ, Nat.Coprime n q ∧ χ n ≠ 1) →
      ‖∑ n ∈ Finset.Icc (N + 1) (N + H), χ n‖ ≤
        C * ((H : ℝ) ^ (1 - 1 / (r : ℝ))) *
          ((q : ℝ) ^ ((((r : ℝ) + 1) / (4 * ((r : ℝ) ^ 2))) + ε)) :=
  burgess_of_full_moment hr (fun q => ∀ p : ℕ, p.Prime → ¬p ^ 3 ∣ q)
    (fun hd hq p hp hpD => hq p hp (hpD.trans hd))
    (cube_free_moment r (by omega)) hε


theorem burgess_prime_modulus :
    ∀ (r : ℕ) (ε : ℝ), 1 ≤ r → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ (q M H : ℕ) (χ : ℕ → ℂ),
        q.Prime → 1 ≤ H →
        χ 1 = 1 → (∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) →
        (∀ m n : ℕ, χ (m * n) = χ m * χ n) → (∀ n : ℕ, χ (n + q) = χ n) →
        (∃ n : ℕ, Nat.Coprime n q ∧ χ n ≠ 1) →
        ‖∑ n ∈ Finset.Icc (M + 1) (M + H), χ n‖ ≤
          C * (H : ℝ) ^ (1 - 1 / (r : ℝ)) *
            (q : ℝ) ^ (((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) + ε) := by
  intro r ε hr hε
  by_cases hr1 : r = 1
  · subst r
    obtain ⟨C, hC, hb⟩ := burgess_r_one ε hε
    refine ⟨C, hC, fun q M H χ hq _ h1 h0 hm hp hn => ?_⟩
    have heq : ((1 : ℝ) + 1) / (4 * (1 : ℝ) ^ 2) = 1 / 2 := by norm_num
    simpa only [Nat.cast_one, div_one, sub_self, Real.rpow_zero, mul_one, heq] using
      hb q M H χ hq.two_le h1 h0 hm hp hn
  · obtain ⟨C, hC, hb⟩ := burgess_cubefree (r := r) (by omega) hε
    refine ⟨C, hC, fun q M H χ hq hH h1 h0 hm hp hn => ?_⟩
    have hcf (p : ℕ) (hp' : p.Prime) (h : p ^ 3 ∣ q) : False := by
      have hd : p ∣ q := (dvd_pow_self p (by decide : (3 : ℕ) ≠ 0)).trans h
      have he := (Nat.prime_dvd_prime_iff_eq hp' hq).mp hd
      subst p
      have hlt : q < q ^ 3 := by
        simpa only [pow_one] using Nat.pow_lt_pow_right hq.one_lt (by decide : 1 < (3 : ℕ))
      exact (not_le_of_gt hlt) (Nat.le_of_dvd hq.pos h)
    exact hb q M H χ hq.two_le hH hcf h1 h0 hm hp hn

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Finset

theorem complete_correlation_crt {ι : Type*} [Fintype ι]
    {m n : ℕ} [NeZero m] [NeZero n] (h : Nat.Coprime m n)
    (χ : DirichletCharacter ℂ (m * n)) (v : ι → ℕ) (e : ι → Bool) :
    ‖complete_correlation χ v e‖ =
      ‖complete_correlation (crtLeft h χ) v e‖ * ‖complete_correlation (crtRight h χ) v e‖ := by
  have hcrt := crt_correlation_factorization h χ (fun j => (v j : ZMod (m * n))) e
  have heq : complete_correlation χ v e =
      complete_correlation (crtLeft h χ) v e * complete_correlation (crtRight h χ) v e := by
    simpa only [complete_correlation, map_natCast] using hcrt
  rw [heq, norm_mul]

theorem complete_correlation_norm_le_primePower_product {ι : Type*} [Fintype ι]
    (v : ι → ℕ) (e : ι → Bool) (weight : ℕ → ℕ → ℝ)
    (hnonneg : ∀ p k : ℕ, 0 ≤ weight p k)
    (hlocal : ∀ p k : ℕ, p.Prime → 0 < k → ∀ [NeZero (p ^ k)]
      (χ : DirichletCharacter ℂ (p ^ k)), χ.IsPrimitive →
      ‖complete_correlation χ v e‖ ≤ weight p k)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ‖complete_correlation χ v e‖ ≤ ∏ p ∈ q.primeFactors, weight p (q.factorization p) := by
  revert ‹NeZero q› χ hχ
  refine @Nat.recOnPosPrimePosCoprime
    (fun Q => ∀ [NeZero Q] (ψ : DirichletCharacter ℂ Q), ψ.IsPrimitive →
      ‖complete_correlation ψ v e‖ ≤ ∏ p ∈ Q.primeFactors, weight p (Q.factorization p))
    ?_ ?_ ?_ ?_ q
  · intro p k hp hk hzero χ hχ
    rw [Nat.primeFactors_pow p hk.ne', hp.primeFactors, prod_singleton,
      Nat.factorization_pow_self hp]
    exact hlocal p k hp hk χ hχ
  · intro hzero _ _
    exact (NeZero.ne (0 : ℕ) rfl).elim
  · intro _ χ _
    simpa using complete_correlation_le_modulus χ v e
  · intro m n hm hn hcop hm_ind hn_ind _ χ hχ
    let : NeZero m := ⟨by omega⟩
    let : NeZero n := ⟨by omega⟩
    obtain ⟨hleft, hright⟩ := crt_factors_primitive hcop hχ
    rw [complete_correlation_crt hcop, ← Nat.prod_factorization_eq_prod_primeFactors,
      Nat.factorization_mul_of_coprime hcop,
      Finsupp.prod_add_index_of_disjoint (f1 := m.factorization) (f2 := n.factorization)
        hcop.disjoint_primeFactors weight]
    exact mul_le_mul (hm_ind (crtLeft hcop χ) hleft) (hn_ind (crtRight hcop χ) hright)
      (norm_nonneg _) (Finset.prod_nonneg fun p _ => hnonneg p _)

theorem sixth_moment_le_sum_primePower_product {q B : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (weight : (Fin 6 → Fin B) → ℕ → ℕ → ℝ)
    (hnonneg : ∀ w p k, 0 ≤ weight w p k)
    (hlocal : ∀ p k : ℕ, p.Prime → 0 < k → ∀ [NeZero (p ^ k)]
      (ψ : DirichletCharacter ℂ (p ^ k)), ψ.IsPrimitive → ∀ w,
      ‖tupleCorrelation (r := 3) ψ w‖ ≤ weight w p k) :
    (∑ x : ZMod q, ‖∑ b ∈ Icc 1 B, χ (x + (b : ZMod q))‖ ^ 6) ≤
      ∑ w : Fin 6 → Fin B, ∏ p ∈ q.primeFactors, weight w p (q.factorization p) := by
  refine (moment_le_sum_correlation_norm (r := 3) χ).trans ?_
  refine sum_le_sum fun w _ => ?_
  exact complete_correlation_norm_le_primePower_product
    (fun j => shift B (w j)) (fun j => decide (3 ≤ j.val)) (weight w) (hnonneg w)
    (fun p k hp hk _ ψ hψ => hlocal p k hp hk ψ hψ w) q χ hχ

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Finset

private def integerBox (T : ℕ) : Finset ℤ := Icc (-(T : ℤ)) (T : ℤ)

private theorem mem_integerBox {T : ℕ} {z : ℤ} : z ∈ integerBox T ↔ z.natAbs ≤ T := by
  simp only [integerBox, mem_Icc]
  omega

private theorem card_integerBox (T : ℕ) : (integerBox T).card = 2 * T + 1 := by
  rw [integerBox, Int.card_Icc]
  omega

private def integerPairBox (T : ℕ) : Finset (ℤ × ℤ) := integerBox T ×ˢ integerBox T

private def productFiber (T : ℕ) (m : ℤ) : Finset (ℤ × ℤ) :=
  (integerPairBox T).filter (fun a => a.1 * a.2 = m)

private theorem card_productFiber_zero (T : ℕ) : (productFiber T 0).card ≤ 2 * (2 * T + 1) := by
  let X := (integerBox T).image (fun z => ((0 : ℤ), z))
  let Y := (integerBox T).image (fun z => (z, (0 : ℤ)))
  have hsubset : productFiber T 0 ⊆ X ∪ Y := by
    intro a ha
    obtain ⟨ha, hm⟩ := mem_filter.mp ha
    obtain ⟨hleft, hright⟩ := mem_product.mp ha
    rcases mul_eq_zero.mp hm with h | h
    · exact mem_union_left _ (mem_image.mpr ⟨a.2, hright, Prod.ext h.symm rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨a.1, hleft, Prod.ext rfl h.symm⟩)
  calc
    _ ≤ (X ∪ Y).card := card_le_card hsubset
    _ ≤ X.card + Y.card := card_union_le _ _
    _ ≤ 2 * (2 * T + 1) := by
      have hX : X.card ≤ (integerBox T).card := card_image_le
      have hY : Y.card ≤ (integerBox T).card := card_image_le
      rw [card_integerBox] at hX hY
      omega

private theorem eq_of_natAbs_eq_and_sign_eq {x y : ℤ}
    (habs : x.natAbs = y.natAbs) (hsgn : decide (0 ≤ x) = decide (0 ≤ y)) : x = y := by
  have hs : (0 ≤ x) ↔ (0 ≤ y) := decide_eq_decide.mp hsgn
  by_cases hx : 0 ≤ x
  · have hy : 0 ≤ y := hs.mp hx
    omega
  · have hy : ¬ 0 ≤ y := fun hy => hx (hs.mpr hy)
    omega

private theorem card_productFiber_nonzero (T : ℕ) {m : ℤ} (hm : m ≠ 0) :
    (productFiber T m).card ≤ 2 * m.natAbs.divisors.card := by
  let f (a : ℤ × ℤ) := (decide (0 ≤ a.1), a.1.natAbs)
  let D : Finset (Bool × ℕ) := univ ×ˢ m.natAbs.divisors
  have hmap : (productFiber T m : Set (ℤ × ℤ)).MapsTo f D := by
    intro a ha
    have he := (mem_filter.mp ha).2
    refine mem_product.mpr ⟨mem_univ _, Nat.mem_divisors.mpr ⟨?_, by simpa using hm⟩⟩
    rw [← he, Int.natAbs_mul]
    exact dvd_mul_right _ _
  have hinj : (productFiber T m : Set (ℤ × ℤ)).InjOn f := by
    intro a ha b hb hab
    have h₁ : a.1 = b.1 := eq_of_natAbs_eq_and_sign_eq
      (congrArg Prod.snd hab) (congrArg Prod.fst hab)
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    have ha₁ : a.1 ≠ 0 := by
      intro hz
      simp [hz] at ha'
      exact hm ha'.symm
    have h₂ : a.2 = b.2 := mul_left_cancel₀ ha₁ (ha'.trans (h₁ ▸ hb'.symm))
    exact Prod.ext h₁ h₂
  simpa [D] using card_le_card_of_injOn f hmap hinj

def determinantValue (x : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ :=
  x.1.1 * x.1.2 + x.2.1 * x.2.2

def determinantBox (T : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  integerPairBox T ×ˢ integerPairBox T

theorem mem_determinantBox {T : ℕ} {x : (ℤ × ℤ) × (ℤ × ℤ)} :
    x ∈ determinantBox T ↔
      x.1.1.natAbs ≤ T ∧ x.1.2.natAbs ≤ T ∧ x.2.1.natAbs ≤ T ∧ x.2.2.natAbs ≤ T := by
  simp [determinantBox, integerPairBox, mem_integerBox, and_assoc]

private def determinantFiber (T : ℕ) (m : ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (determinantBox T).filter (fun x => determinantValue x = m)

private theorem card_determinantFiber_sum (T : ℕ) (m : ℤ) :
    (determinantFiber T m).card = ∑ u ∈ integerPairBox T, (productFiber T (m - u.1 * u.2)).card := by
  let X := determinantFiber T m
  have h := sum_card_fiberwise_eq_card_filter X (integerPairBox T) Prod.fst
  have hsub : X.filter (fun x => x.1 ∈ integerPairBox T) = X := by
    apply filter_eq_self.mpr
    intro x hx
    exact (mem_product.mp (mem_filter.mp hx).1).1
  rw [hsub] at h
  change X.card = _
  rw [← h]
  apply sum_congr rfl
  intro u hu
  have heq : X.filter (fun x => x.1 = u) = {u} ×ˢ productFiber T (m - u.1 * u.2) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx, h₁⟩ := mem_filter.mp hx
      obtain ⟨hx, hsum⟩ := mem_filter.mp hx
      have h₂ := (mem_product.mp hx).2
      refine mem_product.mpr ⟨mem_singleton.mpr h₁, mem_filter.mpr ⟨h₂, ?_⟩⟩
      change x.1.1 * x.1.2 + x.2.1 * x.2.2 = m at hsum
      rw [← h₁]
      linarith only [hsum]
    · intro hx
      obtain ⟨h₁, h₂⟩ := mem_product.mp hx
      have h₁ := mem_singleton.mp h₁
      obtain ⟨h₂, hsum⟩ := mem_filter.mp h₂
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h₁.symm ▸ hu, h₂⟩, ?_⟩, h₁⟩
      change x.1.1 * x.1.2 + x.2.1 * x.2.2 = m
      rw [h₁]
      linarith only [hsum]
  simp [heq]

private theorem abs_product_le_of_mem_integerPairBox {T : ℕ} {u : ℤ × ℤ}
    (hu : u ∈ integerPairBox T) : (u.1 * u.2).natAbs ≤ T ^ 2 := by
  obtain ⟨h₁, h₂⟩ := mem_product.mp hu
  simpa only [Int.natAbs_mul, pow_two] using
    Nat.mul_le_mul (mem_integerBox.mp h₁) (mem_integerBox.mp h₂)

private theorem card_determinantFiber_le_of_divisor_bound {T : ℕ} (hT : 1 ≤ T)
    {m : ℤ} (hm : m.natAbs ≤ 2 * T ^ 2) {D : ℝ} (hD : 1 ≤ D)
    (hdiv : ∀ n : ℕ, n ≠ 0 → n ≤ 3 * T ^ 2 → (n.divisors.card : ℝ) ≤ D) :
    ((determinantFiber T m).card : ℝ) ≤ 90 * (T : ℝ) ^ 2 * D := by
  let L : ℝ := 2 * (T : ℝ) + 1
  have hL : 1 ≤ L := by dsimp [L]; linarith only [Nat.cast_nonneg (α := ℝ) T]
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hcard : ((integerPairBox T).card : ℝ) = L ^ 2 := by
    simp [integerPairBox, card_integerBox, L, pow_two]
  have hzero (u : ℤ) (hu : u = 0) : ((productFiber T u).card : ℝ) ≤ 2 * L := by
    subst u
    have h := card_productFiber_zero T
    dsimp [L]
    exact_mod_cast h
  have hnonzero {u : ℤ} (hu : u ≠ 0) (hu' : u.natAbs ≤ 3 * T ^ 2) :
      ((productFiber T u).card : ℝ) ≤ 2 * D := by
    have h := card_productFiber_nonzero T hu
    exact (by exact_mod_cast h : ((productFiber T u).card : ℝ) ≤ 2 * u.natAbs.divisors.card).trans
      (mul_le_mul_of_nonneg_left (hdiv _ (by simpa using hu) hu') (by norm_num))
  have hF : ((productFiber T m).card : ℝ) ≤ 2 * D + 2 * L := by
    by_cases hm0 : m = 0
    · exact (hzero m hm0).trans (by linarith only [hD])
    · exact (hnonzero hm0 (by omega)).trans (by linarith only [hL])
  rw [card_determinantFiber_sum, Nat.cast_sum]
  calc
    _ ≤ ∑ u ∈ integerPairBox T, (2 * D + if u.1 * u.2 = m then 2 * L else 0) := by
      refine sum_le_sum fun u hu => ?_
      by_cases he : u.1 * u.2 = m
      · simp only [ite_eq_left he]
        exact (hzero _ (by rw [he, sub_self])).trans (by linarith only [hD])
      · simp only [ite_eq_right he, add_zero]
        apply hnonzero (sub_ne_zero.mpr (fun h => he h.symm))
        have h := (Int.natAbs_sub_le m (u.1 * u.2)).trans
          (Nat.add_le_add hm (abs_product_le_of_mem_integerPairBox hu))
        simpa only [show 2 * T ^ 2 + T ^ 2 = 3 * T ^ 2 by ring] using h
    _ = L ^ 2 * (2 * D) + ((productFiber T m).card : ℝ) * (2 * L) := by
      rw [sum_add_distrib, ← sum_filter]
      simp only [sum_const, nsmul_eq_mul, hcard, productFiber]
    _ ≤ L ^ 2 * (2 * D) + (2 * D + 2 * L) * (2 * L) := by
      exact add_le_add_right (mul_le_mul_of_nonneg_right hF (by positivity : 0 ≤ 2 * L)) _
    _ ≤ 10 * L ^ 2 * D := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (mul_nonneg hL0 (zero_le_one.trans hD)),
        mul_nonneg (sub_nonneg.mpr hD) (sq_nonneg L)]
    _ ≤ _ := by
      have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
      have hlT : L ≤ 3 * (T : ℝ) := by dsimp [L]; linarith only [hTr]
      have hLsq : L ^ 2 ≤ (3 * (T : ℝ)) ^ 2 := by gcongr
      convert mul_le_mul_of_nonneg_right hLsq (by linarith only [hD] : 0 ≤ 10 * D) using 1 <;> ring

private theorem card_integerBox_multiples_le (T U : ℕ) :
    ((integerBox T).filter (fun m => (U : ℤ) ∣ m)).card ≤ 2 * (T / U + 1) := by
  let S := (integerBox T).filter (fun m => (U : ℤ) ∣ m)
  let D : Finset (Bool × ℕ) := univ ×ˢ range (T / U + 1)
  let f (m : ℤ) := (decide (0 ≤ m), m.natAbs / U)
  have hmap : (S : Set ℤ).MapsTo f D := by
    intro m hm
    have ht := mem_integerBox.mp (mem_filter.mp hm).1
    exact mem_product.mpr ⟨mem_univ _, mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ht))⟩
  have hinj : (S : Set ℤ).InjOn f := by
    intro m hm n hn he
    have hmU : U ∣ m.natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr (mem_filter.mp hm).2
    have hnU : U ∣ n.natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr (mem_filter.mp hn).2
    apply eq_of_natAbs_eq_and_sign_eq _ (congrArg Prod.fst he)
    have h := congrArg (fun a : Bool × ℕ => a.2 * U) he
    simpa only [f, Nat.div_mul_cancel hmU, Nat.div_mul_cancel hnU] using h
  simpa [S, D] using card_le_card_of_injOn f hmap hinj

private theorem card_determinant_congruence_le_of_fibers {T U : ℕ} (hU : 0 < U)
    {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ m : ℤ, m.natAbs ≤ 2 * T ^ 2 → ((determinantFiber T m).card : ℝ) ≤ M) :
    (((determinantBox T).filter (fun x => (U : ℤ) ∣ determinantValue x)).card : ℝ) ≤
      4 * M * (1 + (T : ℝ) ^ 2 / (U : ℝ)) := by
  let S := (determinantBox T).filter (fun x => (U : ℤ) ∣ determinantValue x)
  let R := (integerBox (2 * T ^ 2)).filter (fun m => (U : ℤ) ∣ m)
  have hmap (x) (hx : x ∈ S) : determinantValue x ∈ R := by
    obtain ⟨hx, hU'⟩ := mem_filter.mp hx
    obtain ⟨h₁, h₂⟩ := mem_product.mp hx
    refine mem_filter.mpr ⟨mem_integerBox.mpr ?_, hU'⟩
    exact (Int.natAbs_add_le _ _).trans (by
      have h := Nat.add_le_add (abs_product_le_of_mem_integerPairBox h₁)
        (abs_product_le_of_mem_integerPairBox h₂)
      simpa only [two_mul] using h)
  have h := sum_card_fiberwise_eq_card_filter S R determinantValue
  have hfull : S.filter (fun x => determinantValue x ∈ R) = S := filter_eq_self.mpr hmap
  rw [hfull] at h
  change (S.card : ℝ) ≤ _
  rw [← h, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ R, M := by
      refine sum_le_sum fun m hm => ?_
      refine (Nat.cast_le.mpr (card_le_card ?_)).trans (hF m (mem_integerBox.mp (mem_filter.mp hm).1))
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩
    _ = (R.card : ℝ) * M := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      have hU' : (0 : ℝ) < U := by exact_mod_cast hU
      have hdiv : (((2 * T ^ 2) / U : ℕ) : ℝ) ≤ (2 * (T : ℝ) ^ 2) / (U : ℝ) := by
        rw [le_div_iff₀ hU']
        exact_mod_cast Nat.div_mul_le_self (2 * T ^ 2) U
      have hc := card_integerBox_multiples_le (2 * T ^ 2) U
      have hc' : (R.card : ℝ) ≤ 2 * ((((2 * T ^ 2) / U : ℕ) : ℝ) + 1) := by exact_mod_cast hc
      have hR : (R.card : ℝ) ≤ 4 * (1 + (T : ℝ) ^ 2 / (U : ℝ)) := by
        rw [mul_div_assoc] at hdiv
        linarith only [hc', hdiv]
      exact (mul_le_mul_of_nonneg_right hR hM).trans_eq (by ring)

theorem card_determinant_congruence_le {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (T U : ℕ), 1 ≤ T → 0 < U →
      (((determinantBox T).filter (fun x => (U : ℤ) ∣ determinantValue x)).card : ℝ) ≤
        K * (T : ℝ) ^ ((2 : ℝ) + η) * (1 + (T : ℝ) ^ 2 / (U : ℝ)) := by
  obtain ⟨C, hC, hdiv⟩ := card_divisors_le_rpow (half_pos hη)
  let A : ℝ := max 1 (C * (3 : ℝ) ^ (η / 2))
  have hA : (1 : ℝ) ≤ A := le_max_left _ _
  refine ⟨360 * A, by positivity, fun T U hT hU => ?_⟩
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT₀ : (0 : ℝ) ≤ T := by positivity
  have hscale : (((3 * T ^ 2 : ℕ) : ℝ)) ^ (η / 2) = (3 : ℝ) ^ (η / 2) * (T : ℝ) ^ η := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast_mul hT₀]
    rw [show (((2 : ℕ) : ℝ) * (η / 2)) = η by push_cast; ring]
  have hd (n : ℕ) (hn : n ≠ 0) (hn' : n ≤ 3 * T ^ 2) :
      (n.divisors.card : ℝ) ≤ A * (T : ℝ) ^ η := by
    calc
      _ ≤ C * (n : ℝ) ^ (η / 2) := hdiv n hn
      _ ≤ C * (((3 * T ^ 2 : ℕ) : ℝ)) ^ (η / 2) := by
        gcongr
      _ = (C * (3 : ℝ) ^ (η / 2)) * (T : ℝ) ^ η := by rw [hscale, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hAw : 1 ≤ A * (T : ℝ) ^ η :=
    one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow hT' hη.le)
  have hbound := card_determinant_congruence_le_of_fibers hU
    (M := 90 * (T : ℝ) ^ 2 * (A * (T : ℝ) ^ η)) (by positivity)
    (fun _ hm => card_determinantFiber_le_of_divisor_bound hT hm hAw hd)
  refine hbound.trans_eq ?_
  rw [Real.rpow_add (by positivity), Real.rpow_two]
  ring

def firstFiveDeterminant {B : ℕ} (w : Fin 5 → Fin B) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let a (j : Fin 5) : ℤ := shift B (w j)
  ((a 0 - a 4, a 1 - a 4), (a 2 - a 3, a 0 + a 1 - a 3 - a 4))

def firstFiveCandidates (B U : ℕ) : Finset (Fin 5 → Fin B) :=
  univ.filter (fun w => (U : ℤ) ∣ determinantValue (firstFiveDeterminant w))

private theorem firstFiveDeterminant_mem_box {B : ℕ} (w : Fin 5 → Fin B) :
    firstFiveDeterminant w ∈ determinantBox (2 * B) := by
  let a (j : Fin 5) : ℤ := shift B (w j)
  have ha (i : Fin 5) : 0 ≤ a i ∧ a i ≤ B := by
    have h := (w i).isLt
    dsimp [a, shift]
    omega
  have h₀ := ha 0
  have h₁ := ha 1
  have h₂ := ha 2
  have h₃ := ha 3
  have h₄ := ha 4
  rw [mem_determinantBox]
  change (a 0 - a 4).natAbs ≤ _ ∧ (a 1 - a 4).natAbs ≤ _ ∧
    (a 2 - a 3).natAbs ≤ _ ∧ (a 0 + a 1 - a 3 - a 4).natAbs ≤ _
  omega

private theorem firstFiveDeterminant_inj {B : ℕ} :
    Function.Injective (fun w : Fin 5 → Fin B => (w 3, firstFiveDeterminant w)) := by
  intro w v he
  let a (z : Fin 5 → Fin B) (j : Fin 5) : ℤ := shift B (z j)
  have h₃ : a w 3 = a v 3 := congrArg (fun t : Fin B × ((ℤ × ℤ) × (ℤ × ℤ)) =>
    (shift B t.1 : ℤ)) he
  have hr : a w 0 - a w 4 = a v 0 - a v 4 := congrArg (fun t => t.2.1.1) he
  have hs : a w 1 - a w 4 = a v 1 - a v 4 := congrArg (fun t => t.2.1.2) he
  have hh : a w 2 - a w 3 = a v 2 - a v 3 := congrArg (fun t => t.2.2.1) he
  have hj : a w 0 + a w 1 - a w 3 - a w 4 = a v 0 + a v 1 - a v 3 - a v 4 :=
    congrArg (fun t => t.2.2.2) he
  have hcoord (i : Fin 5) : a w i = a v i := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> linarith only [h₃, hr, hs, hh, hj]
  funext i
  apply Fin.ext
  have h := hcoord i
  dsimp [a, shift] at h
  omega

theorem card_firstFiveCandidates_le {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (B U : ℕ), 1 ≤ B → 0 < U →
      ((firstFiveCandidates B U).card : ℝ) ≤
        K * (B : ℝ) ^ ((3 : ℝ) + η) * (1 + (B : ℝ) ^ 2 / (U : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := card_determinant_congruence_le hη
  refine ⟨4 * C * (2 : ℝ) ^ ((2 : ℝ) + η), by positivity, fun B U hB hU => ?_⟩
  let S := (determinantBox (2 * B)).filter (fun x => (U : ℤ) ∣ determinantValue x)
  let F (w : Fin 5 → Fin B) := (w 3, firstFiveDeterminant w)
  have hmap : (firstFiveCandidates B U : Set (Fin 5 → Fin B)).MapsTo F
      (↑((univ : Finset (Fin B)) ×ˢ S) : Set _) := by
    intro w hw
    exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr
      ⟨firstFiveDeterminant_mem_box w, (mem_filter.mp hw).2⟩⟩
  have hc := card_le_card_of_injOn F hmap firstFiveDeterminant_inj.injOn
  have hc' : ((firstFiveCandidates B U).card : ℝ) ≤ (B : ℝ) * (S.card : ℝ) := by
    simp only [card_product, card_univ, Fintype.card_fin] at hc
    exact_mod_cast hc
  have hS := hbound (2 * B) U (by omega) hU
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hbase : (1 + (2 * (B : ℝ)) ^ 2 / (U : ℝ)) ≤ 4 * (1 + (B : ℝ) ^ 2 / (U : ℝ)) := by
    rw [show (2 * (B : ℝ)) ^ 2 = 4 * (B : ℝ) ^ 2 by ring, mul_div_assoc]
    linarith
  have hpow : (B : ℝ) * (B : ℝ) ^ ((2 : ℝ) + η) = (B : ℝ) ^ ((3 : ℝ) + η) := by
    rw [show (3 : ℝ) + η = 1 + (2 + η) by ring, Real.rpow_add hBpos 1 (2 + η), Real.rpow_one]
  refine hc'.trans ((mul_le_mul_of_nonneg_left hS (by positivity)).trans ?_)
  push_cast
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hBpos.le]
  calc
    _ ≤ (B : ℝ) * (C * ((2 : ℝ) ^ ((2 : ℝ) + η) * (B : ℝ) ^ ((2 : ℝ) + η)) *
      (4 * (1 + (B : ℝ) ^ 2 / (U : ℝ)))) := by gcongr
    _ = _ := by rw [← hpow]; ring

theorem mem_firstFiveCandidates_of_coeff_congruences {B U : ℕ} (w : Fin 6 → Fin B)
    (hsum : (U : ℤ) ∣ (shift B (w 0) : ℤ) + shift B (w 1) + shift B (w 2) -
      shift B (w 3) - shift B (w 4) - shift B (w 5))
    (hpairs : let a (j : Fin 6) : ℤ := shift B (w j)
      (U : ℤ) ∣ a 0 * a 1 + a 0 * a 2 + a 1 * a 2 - (a 3 * a 4 + a 3 * a 5 + a 4 * a 5)) :
    Fin.init w ∈ firstFiveCandidates B U := by
  let a (j : Fin 6) : ℤ := shift B (w j)
  change (U : ℤ) ∣ a 0 + a 1 + a 2 - a 3 - a 4 - a 5 at hsum
  change (U : ℤ) ∣ a 0 * a 1 + a 0 * a 2 + a 1 * a 2 - (a 3 * a 4 + a 3 * a 5 + a 4 * a 5) at hpairs
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  change (U : ℤ) ∣ (a 0 - a 4) * (a 1 - a 4) + (a 2 - a 3) * (a 0 + a 1 - a 3 - a 4)
  have he : (a 0 - a 4) * (a 1 - a 4) + (a 2 - a 3) * (a 0 + a 1 - a 3 - a 4) =
      (a 0 * a 1 + a 0 * a 2 + a 1 * a 2 - (a 3 * a 4 + a 3 * a 5 + a 4 * a 5)) -
      (a 3 + a 4) * (a 0 + a 1 + a 2 - a 3 - a 4 - a 5) := by ring
  rw [he]
  exact dvd_sub hpairs (dvd_mul_of_dvd_right hsum _)

open Polynomial

private theorem coeff_cubic_product_two (a b c : ℤ) :
    ((X + C a) * (X + C b) * (X + C c)).coeff 2 = a + b + c := by
  have he : (X + C a) * (X + C b) * (X + C c) =
      X ^ 3 + C (a + b + c) * X ^ 2 + C (a * b + a * c + b * c) * X + C (a * b * c) := by
    simp only [map_add, map_mul]
    ring
  rw [he]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C]
  norm_num

private theorem coeff_cubic_product_one (a b c : ℤ) :
    ((X + C a) * (X + C b) * (X + C c)).coeff 1 = a * b + a * c + b * c := by
  have he : (X + C a) * (X + C b) * (X + C c) =
      X ^ 3 + C (a + b + c) * X ^ 2 + C (a * b + a * c + b * c) * X + C (a * b * c) := by
    simp only [map_add, map_mul]
    ring
  rw [he]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C]
  norm_num

theorem mem_firstFiveCandidates_of_cubic_content {B U : ℕ} (w : Fin 6 → Fin B)
    (hcoeff : let a (j : Fin 6) : ℤ := shift B (w j)
      let f := (X + C (a 0)) * (X + C (a 1)) * (X + C (a 2))
      let g := (X + C (a 3)) * (X + C (a 4)) * (X + C (a 5))
      ∀ j, (U : ℤ) ∣ (f - g).coeff j) :
    Fin.init w ∈ firstFiveCandidates B U := by
  apply mem_firstFiveCandidates_of_coeff_congruences w
  · simpa only [coeff_sub, coeff_cubic_product_two, sub_add_eq_sub_sub] using hcoeff 2
  · simpa only [coeff_sub, coeff_cubic_product_one] using hcoeff 1

end Conjectures.Goldbach.PetrowYoungBurgessAux
