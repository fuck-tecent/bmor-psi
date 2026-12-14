import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ChowForm.ZDegree
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Chow Form Intersection Theory: Factoring `R(𝔭, Q)` into Codimension-1 Chow Forms

Over a char-0 PID `R₀`, for an admissible prime `𝔭 ⊂ R₀[X₀, X₁, X₂, X₃]` of dimension `m' + 1`
and a homogeneous polynomial `Q ∈ R₀[X₀, X₁, X₂, X₃]` of degree `D` with `Q ∉ 𝔭`, we prove:
1. `hasDim_lt_of_lt`: strict inclusion `𝔭 < 𝔮` of admissible primes strictly drops dimension.
2. `isConst_of_dvd_C`: any divisor of a nonzero constant `MvPolynomial.C c` is a constant.
3. `indep_u0_of_dvd_chowLead`: any divisor of `chowLead h𝔭 hdim` is independent of `u_{j, 0}`.
4. `irreducible_dvd_resultant_cases`: every irreducible divisor `G` of `resultant h𝔭 hdim hQ_hom`
   in `R1 R₀ (m' + 1)` either lies in `R₀`, divides `chowLead h𝔭 hdim`, or is associated to
   `chowForm h𝔮 hdim_q` for an admissible prime `𝔮` of dimension `m'` with `𝔭 ≤ 𝔮` and `Q ∈ 𝔮`.
-/

namespace Nesterenko1996.ChowForm

universe u

open MvPolynomial

section IntersectionHelpers

variable {R₀ : Type u} [CommRing R₀] [IsDomain R₀] [IsPrincipalIdealRing R₀] [CharZero R₀]

omit [IsPrincipalIdealRing R₀] [CharZero R₀] in
/-- Over an integral domain `R₀`, any divisor of a nonzero constant `MvPolynomial.C c` is constant. -/
lemma isConst_of_dvd_C {σ : Type*} {G : MvPolynomial σ R₀} {c : R₀} (hc : c ≠ 0)
    (hdvd : G ∣ MvPolynomial.C c) : ∃ a : R₀, G = MvPolynomial.C a := by
  classical
  obtain ⟨H, hGH⟩ := hdvd
  have hG0 : G ≠ 0 := fun h0 => hc (MvPolynomial.C_eq_zero.mp (by rw [hGH, h0, zero_mul]))
  have hH0 : H ≠ 0 := fun h0 => hc (MvPolynomial.C_eq_zero.mp (by rw [hGH, h0, mul_zero]))
  -- Compare total weights `w = fun _ => 1` on max monomials
  let w : σ → ℕ := fun _ => 1
  obtain ⟨eG, heG, hGmax⟩ := Finset.exists_max_image G.support (Finsupp.weight w)
    (MvPolynomial.support_nonempty.mpr hG0)
  obtain ⟨eH, heH, hHmax⟩ := Finset.exists_max_image H.support (Finsupp.weight w)
    (MvPolynomial.support_nonempty.mpr hH0)
  have hmax_le : Finsupp.weight w eG = 0 := by
    by_contra hpos
    -- In `MvPolynomial σ (FractionRing R₀)`, `C c` is a unit, so `G` is a unit!
    let ι : R₀ →+* FractionRing R₀ := algebraMap R₀ (FractionRing R₀)
    have hunit_C : IsUnit (MvPolynomial.C (ι c) : MvPolynomial σ (FractionRing R₀)) :=
      (isUnit_iff_ne_zero.mpr (fun h0 => hc (IsFractionRing.injective R₀ (FractionRing R₀)
        (by rw [h0, map_zero])))).map MvPolynomial.C
    have hdvd_K : G.map ι ∣ MvPolynomial.C (ι c) :=
      ⟨H.map ι, by rw [← map_mul, ← hGH, MvPolynomial.map_C]⟩
    have hunit_G : IsUnit (G.map ι) := isUnit_of_dvd_unit hdvd_K hunit_C
    obtain ⟨aK, _, haK⟩ := mvPoly_eq_C_of_isUnit hunit_G
    have heG_ne0 : eG ≠ 0 := fun h0 => hpos (by rw [h0, map_zero])
    have hcoeff : (G.map ι).coeff eG = 0 := by
      rw [haK, MvPolynomial.coeff_C, ite_eq_right_iff.mpr fun h0 => (heG_ne0 h0.symm).elim]
    rw [MvPolynomial.coeff_map] at hcoeff
    exact (Finsupp.mem_support_iff.mp heG) (IsFractionRing.injective R₀ (FractionRing R₀)
      (by rw [hcoeff, map_zero]))
  refine ⟨G.coeff 0, ?_⟩
  ext e
  rw [MvPolynomial.coeff_C]
  by_cases he0 : e = 0
  · subst he0; simp
  · rw [ite_eq_right_iff.mpr fun h0 => (he0 h0.symm).elim]
    by_contra hne
    have hle : Finsupp.weight w e ≤ 0 := hmax_le ▸ hGmax e (Finsupp.mem_support_iff.mpr hne)
    obtain ⟨x, hx⟩ : ∃ x, e x ≠ 0 := by
      by_contra hall; push Not at hall; exact he0 (Finsupp.ext hall)
    have hpos : 0 < Finsupp.weight w e := by
      have hsum : Finsupp.weight w e = ∑ y ∈ e.support, e y * 1 := by
        simp [Finsupp.weight_apply, Finsupp.sum, w]
      rw [hsum]
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero (by simpa using hx))
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hx))
    omega

omit [IsPrincipalIdealRing R₀] [CharZero R₀] in
/-- If `G ∣ H` in `MvPolynomial σ R₀` and `H ≠ 0` is independent of variable `p₀`, then `G` is
also independent of `p₀`. -/
lemma indep_var_of_dvd {σ : Type*} [DecidableEq σ] {G H : MvPolynomial σ R₀} (hH0 : H ≠ 0)
    (hdvd : G ∣ H) {p₀ : σ} (hH : ∀ e ∈ H.support, e p₀ = 0) :
    ∀ e ∈ G.support, e p₀ = 0 := by
  classical
  obtain ⟨Q, hGQ⟩ := hdvd
  have hG0 : G ≠ 0 := fun h0 => hH0 (by rw [hGQ, h0, zero_mul])
  have hQ0 : Q ≠ 0 := fun h0 => hH0 (by rw [hGQ, h0, mul_zero])
  -- View polynomials in `MvPolynomial σ R₀` as univariate polynomials in `X p₀`!
  let toP : MvPolynomial σ R₀ →ₐ[R₀] Polynomial (MvPolynomial σ R₀) :=
    MvPolynomial.aeval fun q => if q = p₀ then Polynomial.X else Polynomial.C (MvPolynomial.X q)
  have htoP_C : ∀ a : R₀, toP (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := fun a => by
    dsimp only [toP]
    rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply R₀ (MvPolynomial σ R₀),
      Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
  have htoP_eval : ∀ f : MvPolynomial σ R₀, (toP f).eval (MvPolynomial.X p₀) = f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => rw [htoP_C, Polynomial.eval_C]
    | add f₁ f₂ ih₁ ih₂ => rw [map_add, Polynomial.eval_add, ih₁, ih₂]
    | mul_X f q ih =>
      rw [map_mul, Polynomial.eval_mul, ih]
      refine congr_arg (f * ·) ?_
      dsimp only [toP]
      rw [MvPolynomial.aeval_X]
      split_ifs with h
      · subst h; simp
      · simp
  have htoP_mon : ∀ (e : σ →₀ ℕ) (a : R₀),
      toP (MvPolynomial.monomial e a) =
        Polynomial.C (MvPolynomial.monomial (e.erase p₀) a) * Polynomial.X ^ (e p₀) := by
    intro e a
    rw [MvPolynomial.monomial_eq, map_mul, htoP_C, Finsupp.prod, map_prod,
      MvPolynomial.monomial_eq, Polynomial.C_mul, mul_assoc]
    congr 1
    rw [Finsupp.prod, Finsupp.support_erase, map_prod]
    by_cases hmem : p₀ ∈ e.support
    · rw [← Finset.mul_prod_erase e.support _ hmem, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun q hq => ?_
        have hqne : q ≠ p₀ := (Finset.mem_erase.mp hq).1
        rw [map_pow, show toP (MvPolynomial.X q) = Polynomial.C (MvPolynomial.X q) from by
          dsimp only [toP]; rw [MvPolynomial.aeval_X, ite_eq_right_iff.mpr fun h0 => (hqne h0).elim],
          ← map_pow, Finsupp.erase_ne hqne]
      · rw [map_pow, show toP (MvPolynomial.X p₀) = Polynomial.X from by
          dsimp only [toP]; rw [MvPolynomial.aeval_X]; simp]
    · have he0 : e p₀ = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [he0, pow_zero, mul_one, Finset.erase_eq_of_notMem hmem]
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqne : q ≠ p₀ := fun h0 => hmem (h0 ▸ hq)
      rw [map_pow, show toP (MvPolynomial.X q) = Polynomial.C (MvPolynomial.X q) from by
        dsimp only [toP]; rw [MvPolynomial.aeval_X, ite_eq_right_iff.mpr fun h0 => (hqne h0).elim],
        ← map_pow, Finsupp.erase_ne hqne]
  have htoP_H : (toP H).natDegree = 0 := by
    have hEq : toP H = Polynomial.C H := by
      conv_lhs => rw [H.as_sum, map_sum]
      conv_rhs => rw [H.as_sum, map_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [htoP_mon, hH e he, pow_zero, mul_one]
      have herase : e.erase p₀ = e := by
        ext q
        by_cases hq : q = p₀
        · subst hq; rw [Finsupp.erase_same, hH e he]
        · exact Finsupp.erase_ne hq
      rw [herase]
    rw [hEq, Polynomial.natDegree_C]
  have htoP_G_ne : toP G ≠ 0 := fun h0 => hG0 (by rw [← htoP_eval G, h0, Polynomial.eval_zero])
  have htoP_Q_ne : toP Q ≠ 0 := fun h0 => hQ0 (by rw [← htoP_eval Q, h0, Polynomial.eval_zero])
  have hdegG : (toP G).natDegree = 0 := by
    have hmul : (toP H).natDegree = (toP G).natDegree + (toP Q).natDegree := by
      rw [hGQ, map_mul, Polynomial.natDegree_mul htoP_G_ne htoP_Q_ne]
    omega
  intro e he
  by_contra hne0
  have hgt : (toP G).natDegree < e p₀ := by rw [hdegG]; exact Nat.pos_of_ne_zero hne0
  have hcoeff0 : ((toP G).coeff (e p₀)).coeff (e.erase p₀) = 0 := by
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hcoeff_eq : (toP G).coeff (e p₀) =
      ∑ u ∈ G.support, if u p₀ = e p₀ then MvPolynomial.monomial (u.erase p₀) (G.coeff u) else 0 := by
    change (Polynomial.lcoeff _ (e p₀)) (toP G) = _
    conv_lhs => rw [G.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Polynomial.lcoeff_apply, htoP_mon, Polynomial.coeff_C_mul_X_pow]
    by_cases hu : u p₀ = e p₀
    · simp [hu]
    · simp [hu, Ne.symm hu]
  rw [hcoeff_eq] at hcoeff0
  change (MvPolynomial.lcoeff R₀ (e.erase p₀)) (∑ u ∈ _, _) = 0 at hcoeff0
  rw [map_sum, Finset.sum_eq_single e] at hcoeff0
  · simp [MvPolynomial.lcoeff_apply] at hcoeff0
    exact (Finsupp.mem_support_iff.mp he) hcoeff0
  · intro u _ hne
    rw [MvPolynomial.lcoeff_apply]
    split_ifs with hu
    · rw [MvPolynomial.coeff_monomial]
      refine ite_eq_right_iff.mpr fun herase => (hne ?_).elim
      ext q
      by_cases hq : q = p₀
      · subst hq; exact hu
      · have := DFunLike.congr_fun herase q
        simpa [Finsupp.erase_ne hq] using this
    · simp
  · intro hnot; exact (hnot he).elim

/-- Any divisor of `chowLead h𝔭 hdim` is independent of `u_{j, 0}` for every `j : Fin m`. -/
lemma indep_u0_of_dvd_chowLead {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    {G : R1 R₀ m} (hdvd : G ∣ chowLead h𝔭 hdim) (j : Fin m) :
    ∀ e ∈ G.support, e (j, 0) = 0 :=
  indep_var_of_dvd (chowLead_ne_zero h𝔭 hdim) hdvd (chowLead_indep_u0 h𝔭 hdim j)

omit [IsPrincipalIdealRing R₀] [CharZero R₀] in
private lemma funcField_isAlgebraic_adjoin_xiAff {𝔮 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔮 : AdmissiblePrime 𝔮) :
    letI : Algebra (FractionRing R₀) (FuncField 𝔮) := (baseFieldMap h𝔮).toAlgebra
    Algebra.IsAlgebraic (Algebra.adjoin (FractionRing R₀) (Set.range (xiAff 𝔮)))
      (FuncField 𝔮) := by
  have : IsDomain (CoordRing 𝔮) := coordRing_isDomain h𝔮
  let _ : Algebra (FractionRing R₀) (FuncField 𝔮) := (baseFieldMap h𝔮).toAlgebra
  set A0 := Algebra.adjoin (FractionRing R₀) (Set.range (xiAff 𝔮))
  have hcoord : ∀ y : CoordRing 𝔮,
      algebraMap (CoordRing 𝔮) (FuncField 𝔮) y ∈ A0 := by
    intro y
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction g using MvPolynomial.induction_on with
    | C c =>
      have : algebraMap (CoordRing 𝔮) (FuncField 𝔮) (Ideal.Quotient.mk (affPrime 𝔮) (MvPolynomial.C c)) =
          algebraMap (FractionRing R₀) (FuncField 𝔮) (algebraMap R₀ (FractionRing R₀) c) := by
        change _ = baseFieldMap h𝔮 (algebraMap R₀ (FractionRing R₀) c)
        rw [baseFieldMap, IsLocalization.lift_eq]; rfl
      rw [this]
      exact A0.algebraMap_mem _
    | add g₁ g₂ ih₁ ih₂ => rw [map_add, map_add]; exact A0.add_mem ih₁ ih₂
    | mul_X g i ih =>
      rw [map_mul, map_mul]
      exact A0.mul_mem ih (Algebra.subset_adjoin ⟨i, rfl⟩)
  refine ⟨fun x => ?_⟩
  obtain ⟨⟨num, den⟩, hx⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (CoordRing 𝔮)) x
  dsimp only at hx
  let a : A0 := ⟨algebraMap (CoordRing 𝔮) (FuncField 𝔮) num, hcoord num⟩
  let b : A0 := ⟨algebraMap (CoordRing 𝔮) (FuncField 𝔮) den, hcoord den⟩
  have hb : (b : FuncField 𝔮) ≠ 0 := fun h0 =>
    nonZeroDivisors.ne_zero den.2 (IsFractionRing.injective (CoordRing 𝔮) (FuncField 𝔮)
      (by rw [show algebraMap (CoordRing 𝔮) (FuncField 𝔮) den = b.1 from rfl, h0, map_zero]))
  have hab : (b : FuncField 𝔮) * x = a := by
    rw [← hx, IsFractionRing.mk'_eq_div]
    exact mul_div_cancel₀ _ hb
  refine ⟨Polynomial.C b * Polynomial.X - Polynomial.C a, ?_, ?_⟩
  · intro h0
    have hc := congr_arg (fun p : Polynomial A0 => p.coeff 1) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C, ↓reduceIte, one_ne_zero, mul_one, sub_zero, Polynomial.coeff_zero] at hc
    exact hb (congr_arg Subtype.val hc)
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    change (b : FuncField 𝔮) * x - a = 0
    exact sub_eq_zero.mpr hab

set_option maxHeartbeats 400000 in
omit [IsPrincipalIdealRing R₀] [CharZero R₀] in
/-- Strict inclusion `𝔭 < 𝔮` of admissible primes strictly drops dimension: `dim(𝔮) < dim(𝔭)`. -/
theorem hasDim_lt_of_lt {𝔭 𝔮 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) (h𝔮 : AdmissiblePrime 𝔮)
    (hle : 𝔭 ≤ 𝔮) {Q : MvPolynomial (Fin 4) R₀} {D : ℕ}
    (hQ_hom : Q.IsHomogeneous D) (hQ_in : Q ∈ 𝔮) (hQ_not : Q ∉ 𝔭)
    {n k : ℕ} (hn : HasDim h𝔭 n) (hk : HasDim h𝔮 k) : k < n := by
  classical
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  have : IsDomain (CoordRing 𝔮) := coordRing_isDomain h𝔮
  let _ : Algebra (FractionRing R₀) (FuncField 𝔭) := (baseFieldMap h𝔭).toAlgebra
  let _ : Algebra (FractionRing R₀) (FuncField 𝔮) := (baseFieldMap h𝔮).toAlgebra
  have : IsScalarTower R₀ (FractionRing R₀) (FuncField 𝔭) :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap R₀ (FuncField 𝔭) c = baseFieldMap h𝔭 (algebraMap R₀ (FractionRing R₀) c)
      rw [baseFieldMap, IsLocalization.lift_eq]; rfl
  have : IsScalarTower R₀ (FractionRing R₀) (FuncField 𝔮) :=
    IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap R₀ (FuncField 𝔮) c = baseFieldMap h𝔮 (algebraMap R₀ (FractionRing R₀) c)
      rw [baseFieldMap, IsLocalization.lift_eq]; rfl
  have haff_le : affPrime 𝔭 ≤ affPrime 𝔮 := Ideal.map_mono hle
  let π : CoordRing 𝔭 →+* CoordRing 𝔮 := Ideal.quotientMap (affPrime 𝔮) (RingHom.id _) haff_le
  have hπ_mk : ∀ g : MvPolynomial (Fin 3) R₀,
      π (Ideal.Quotient.mk (affPrime 𝔭) g) = Ideal.Quotient.mk (affPrime 𝔮) g := fun _ => rfl
  -- Pick a `K₀`-transcendence basis of `FuncField 𝔮` inside `Set.range (xiAff 𝔮)`!
  have : Algebra.IsAlgebraic (Algebra.adjoin (FractionRing R₀) (Set.range (xiAff 𝔮))) (FuncField 𝔮) :=
    funcField_isAlgebraic_adjoin_xiAff h𝔮
  obtain ⟨t, ht_sub, ht_tb⟩ := exists_isTranscendenceBasis_subset (R := FractionRing R₀) (Set.range (xiAff 𝔮))
  have ht_fin : t.Finite := (Set.finite_range (xiAff 𝔮)).subset ht_sub
  -- Compare cardinality `#t = k`
  obtain ⟨fq, hfq⟩ := hk
  have ht_card : Cardinal.mk t = (k : Cardinal.{u}) := by
    rw [ht_tb.cardinalMk_eq_trdeg]
    apply Cardinal.lift_injective.{0, u}
    rw [Cardinal.lift_natCast]
    simpa [Cardinal.mk_fintype] using hfq.lift_cardinalMk_eq_trdeg.symm
  -- Pick indices `idx : t → Fin 3` such that `xiAff 𝔮 (idx x) = x.1`
  have hidx_ex : ∀ x : t, ∃ i : Fin 3, xiAff 𝔮 i = x.1 := fun x => ht_sub x.2
  let idx : t → Fin 3 := fun x => Classical.choose (hidx_ex x)
  have hidx_spec : ∀ x : t, xiAff 𝔮 (idx x) = x.1 := fun x => Classical.choose_spec (hidx_ex x)
  have hR0_q_val : AlgebraicIndependent R₀ (fun x : t => (x : FuncField 𝔮)) := by
    rw [algebraicIndependent_iff]
    intro P hP
    have h1 : MvPolynomial.aeval (fun x : t => (x : FuncField 𝔮))
        (P.map (algebraMap R₀ (FractionRing R₀))) = 0 := by
      rw [MvPolynomial.aeval_map_algebraMap]; exact hP
    exact MvPolynomial.map_injective _ (IsFractionRing.injective R₀ (FractionRing R₀))
      (by rw [algebraicIndependent_iff.mp ht_tb.1 _ h1, map_zero])
  -- The corresponding elements `xiAff 𝔭 (idx x)` in `FuncField 𝔭` are `K₀`-algebraically independent!
  have hindep_p : AlgebraicIndependent (FractionRing R₀) (fun x : t => xiAff 𝔭 (idx x)) := by
    have hR0_indep : AlgebraicIndependent R₀ (fun x : t => xiAff 𝔭 (idx x)) := by
      rw [algebraicIndependent_iff]
      intro P hP
      have hP_coord : MvPolynomial.aeval (fun x : t => Ideal.Quotient.mk (affPrime 𝔭) (MvPolynomial.X (idx x))) P = 0 := by
        apply IsFractionRing.injective (CoordRing 𝔭) (FuncField 𝔭)
        rw [map_zero]
        have hcomp : (algebraMap (CoordRing 𝔭) (FuncField 𝔭)).comp
            (MvPolynomial.aeval (R := R₀) (fun x : t => Ideal.Quotient.mk (affPrime 𝔭) (MvPolynomial.X (idx x)))).toRingHom =
            (MvPolynomial.aeval (R := R₀) (fun x : t => xiAff 𝔭 (idx x))).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro c
            rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
              IsScalarTower.algebraMap_apply R₀ (CoordRing 𝔭) (FuncField 𝔭)]
          · intro x
            rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
            rfl
        have := RingHom.congr_fun hcomp P
        simpa using this.trans hP
      have hP_q : MvPolynomial.aeval (fun x : t => xiAff 𝔮 (idx x)) P = 0 := by
        have h1 := congr_arg (algebraMap (CoordRing 𝔮) (FuncField 𝔮)) (congr_arg π hP_coord)
        rw [map_zero, map_zero] at h1
        have hcomp : ((algebraMap (CoordRing 𝔮) (FuncField 𝔮)).comp π).comp
            (MvPolynomial.aeval (R := R₀) (fun x : t => Ideal.Quotient.mk (affPrime 𝔭) (MvPolynomial.X (idx x)))).toRingHom =
            (MvPolynomial.aeval (R := R₀) (fun x : t => xiAff 𝔮 (idx x))).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro c
            rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
            change algebraMap (CoordRing 𝔮) (FuncField 𝔮) (π (Ideal.Quotient.mk (affPrime 𝔭) (MvPolynomial.C c))) = _
            rw [hπ_mk, IsScalarTower.algebraMap_apply R₀ (CoordRing 𝔮) (FuncField 𝔮)]
            rfl
          · intro x
            rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
              hπ_mk]
            rfl
        have := RingHom.congr_fun hcomp P
        simpa using this.symm.trans h1
      have hP_q' : MvPolynomial.aeval (fun x : t => (x : FuncField 𝔮)) P = 0 := by
        have hfun : (fun x : t => xiAff 𝔮 (idx x)) = (fun x : t => (x : FuncField 𝔮)) :=
          funext hidx_spec
        rwa [← hfun]
      exact algebraicIndependent_iff.mp hR0_q_val P hP_q'
    -- Lift `AlgebraicIndependent R₀` to `AlgebraicIndependent (FractionRing R₀)`!
    rw [algebraicIndependent_iff]
    intro P hP
    -- Clear denominators in `P : MvPolynomial t (FractionRing R₀)`
    obtain ⟨c, hc, P₀, hP₀⟩ : ∃ (c : R₀), c ≠ 0 ∧ ∃ P₀ : MvPolynomial t R₀,
        P₀.map (algebraMap R₀ (FractionRing R₀)) = MvPolynomial.C (algebraMap R₀ (FractionRing R₀) c) * P := by
      have hden : ∀ e ∈ P.support, ∃ (num : R₀) (den : nonZeroDivisors R₀),
          algebraMap R₀ (FractionRing R₀) num = algebraMap R₀ (FractionRing R₀) den * P.coeff e := by
        intro e _
        obtain ⟨⟨num, den⟩, he⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R₀) (P.coeff e)
        dsimp only at he
        refine ⟨num, den, ?_⟩
        rw [← he, IsFractionRing.mk'_eq_div, mul_div_cancel₀]
        intro h0
        exact nonZeroDivisors.ne_zero den.2 (IsFractionRing.injective R₀ (FractionRing R₀) (by rw [h0, map_zero]))
      let denOf : (t →₀ ℕ) → nonZeroDivisors R₀ := fun e =>
        if h : e ∈ P.support then Classical.choose (Classical.choose_spec (hden e h)) else 1
      let c : R₀ := ∏ e ∈ P.support, (denOf e : R₀)
      have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ => nonZeroDivisors.ne_zero (denOf e).2
      have hlift : ∀ e ∈ P.support, ∃ a : R₀,
          algebraMap R₀ (FractionRing R₀) a = algebraMap R₀ (FractionRing R₀) c * P.coeff e := by
        intro e he
        let num := Classical.choose (hden e he)
        have hspec : algebraMap R₀ (FractionRing R₀) num =
            algebraMap R₀ (FractionRing R₀) (denOf e : R₀) * P.coeff e := by
          dsimp only [denOf, num]; rw [dite_eq_left_of_eq_true (eq_true he)]
          exact Classical.choose_spec (Classical.choose_spec (hden e he))
        refine ⟨(∏ u ∈ P.support.erase e, (denOf u : R₀)) * num, ?_⟩
        dsimp only [c]
        rw [map_mul, hspec, ← mul_assoc, ← map_mul, mul_comm _ (denOf e : R₀),
          Finset.mul_prod_erase P.support (fun u => (denOf u : R₀)) he]
      let P₀ : MvPolynomial t R₀ := ∑ e ∈ P.support,
        MvPolynomial.monomial e (if h : e ∈ P.support then Classical.choose (hlift e h) else 0)
      refine ⟨c, hc0, P₀, ?_⟩
      ext e
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
      change algebraMap R₀ (FractionRing R₀) ((MvPolynomial.lcoeff R₀ e) P₀) = _
      dsimp only [P₀]
      rw [map_sum, map_sum]
      by_cases he : e ∈ P.support
      · rw [Finset.sum_eq_single e]
        · rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
          simp only [↓reduceIte, he, ↓reduceDIte]
          exact Classical.choose_spec (hlift e he)
        · intro u _ hne
          rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial,
            ite_eq_right_iff.mpr fun h0 => (hne h0).elim, map_zero]
        · intro hnot; exact (hnot he).elim
      · rw [Finset.sum_eq_zero]
        · rw [Finsupp.notMem_support_iff.mp he, mul_zero]
        · intro u hu
          have hne : u ≠ e := fun h0 => he (h0 ▸ hu)
          rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial,
            ite_eq_right_iff.mpr fun h0 => (hne h0).elim, map_zero]
    have hP₀_eval : MvPolynomial.aeval (fun x : t => xiAff 𝔭 (idx x)) P₀ = 0 := by
      have h1 : MvPolynomial.aeval (fun x : t => xiAff 𝔭 (idx x)) P₀ =
          MvPolynomial.aeval (fun x : t => xiAff 𝔭 (idx x)) (P₀.map (algebraMap R₀ (FractionRing R₀))) := by
        rw [MvPolynomial.aeval_map_algebraMap]
      rw [h1, hP₀, map_mul, hP, mul_zero]
    have hP₀_zero : P₀ = 0 := algebraicIndependent_iff.mp hR0_indep P₀ hP₀_eval
    rw [hP₀_zero, map_zero] at hP₀
    have hcK : (MvPolynomial.C (algebraMap R₀ (FractionRing R₀) c) : MvPolynomial t (FractionRing R₀)) ≠ 0 := by
      intro h0
      exact hc (IsFractionRing.injective R₀ (FractionRing R₀) (by rw [MvPolynomial.C_eq_zero.mp h0, map_zero]))
    exact (mul_eq_zero.mp hP₀.symm).resolve_left hcK
  -- Now compare `k = #t` with `n = trdeg_{K₀} (FuncField 𝔭)`!
  obtain ⟨fp, hfp⟩ := hn
  have htrdeg_p : Algebra.trdeg (FractionRing R₀) (FuncField 𝔭) = (n : Cardinal.{u}) := by
    apply Cardinal.lift_injective.{0, u}
    rw [Cardinal.lift_natCast]
    simpa [Cardinal.mk_fintype] using hfp.lift_cardinalMk_eq_trdeg.symm
  have hle_kn : k ≤ n := by
    have h1 := hindep_p.lift_cardinalMk_le_trdeg
    rw [htrdeg_p, ht_card, Cardinal.lift_natCast, Cardinal.lift_natCast] at h1
    exact_mod_cast h1
  -- Rule out `k = n` using `dehomogR R₀ Q ∈ affPrime 𝔮 \ affPrime 𝔭`!
  refine lt_of_le_of_ne hle_kn fun hkn => ?_
  have : Finite t := ht_fin.to_subtype
  have htb_p : IsTranscendenceBasis (FractionRing R₀) (fun x : t => xiAff 𝔭 (idx x)) := by
    refine hindep_p.isTranscendenceBasis_of_lift_trdeg_le_of_finite ?_
    rw [htrdeg_p, ht_card, hkn]
  -- `q0 := mk (dehomogR R₀ Q) ∈ CoordRing 𝔭` is nonzero (`Q ∉ 𝔭`), maps to `0` under `π`,
  -- yet is algebraic over `K₀(xiAff 𝔭 (idx x))`!
  set q0 : CoordRing 𝔭 := Ideal.Quotient.mk (affPrime 𝔭) (dehomogR R₀ Q)
  have hq0_ne : q0 ≠ 0 := by
    intro h0
    have hmem : dehomogR R₀ Q ∈ affPrime 𝔭 := Ideal.Quotient.eq_zero_iff_mem.mp h0
    exact hQ_not ((mem_affPrime_iff_of_isHomogeneous h𝔭 hQ_hom).mp hmem)
  have hπq0 : π q0 = 0 := by
    rw [show q0 = Ideal.Quotient.mk (affPrime 𝔭) (dehomogR R₀ Q) from rfl, hπ_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact (mem_affPrime_iff_of_isHomogeneous h𝔮 hQ_hom).mpr hQ_in
  obtain ⟨p, hp_ne, hp_eval⟩ := htb_p.isAlgebraic.isAlgebraic (algebraMap (CoordRing 𝔭) (FuncField 𝔭) q0)
  -- Express each coeff of `p` in `Algebra.adjoin K₀ (range (xiAff 𝔭 ∘ idx))` as a polynomial over `R₀`
  -- divided by a nonzero `R₀`-scalar, clear all denominators, and factor out `T ^ (p.rootMultiplicity 0)`!
  have hmem_adjoin : ∀ y ∈ Algebra.adjoin (FractionRing R₀) (Set.range (fun x : t => xiAff 𝔭 (idx x))),
      ∃ (d : R₀) (P : MvPolynomial t R₀), d ≠ 0 ∧
        algebraMap R₀ (FuncField 𝔭) d * y = MvPolynomial.aeval (fun x : t => xiAff 𝔭 (idx x)) P := by
    intro y hy
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨x, rfl⟩
      exact ⟨1, MvPolynomial.X x, one_ne_zero, by simp⟩
    · intro r
      obtain ⟨⟨a, d⟩, hr⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R₀) r
      dsimp only at hr
      refine ⟨d, MvPolynomial.C a, nonZeroDivisors.ne_zero d.2, ?_⟩
      rw [← hr, IsFractionRing.mk'_eq_div, map_div₀, MvPolynomial.aeval_C]
      have hmap : ∀ u : R₀, algebraMap (FractionRing R₀) (FuncField 𝔭) (algebraMap R₀ (FractionRing R₀) u) =
          algebraMap R₀ (FuncField 𝔭) u := fun u => by
        change baseFieldMap h𝔭 (algebraMap R₀ (FractionRing R₀) u) = _
        rw [baseFieldMap, IsLocalization.lift_eq]; rfl
      rw [hmap a, hmap d, mul_div_cancel₀]
      intro h0
      have hd0 : (d : R₀) = 0 := by
        have h1 : algebraMap (CoordRing 𝔭) (FuncField 𝔭) (Ideal.Quotient.mk (affPrime 𝔭) (MvPolynomial.C (d : R₀))) = 0 := h0
        have h2 : Ideal.Quotient.mk (affPrime 𝔭) (MvPolynomial.C (d : R₀)) = 0 :=
          IsFractionRing.injective (CoordRing 𝔭) (FuncField 𝔭) (by rw [h1, map_zero])
        exact affPrime_comap_C h𝔭 (d : R₀) (Ideal.Quotient.eq_zero_iff_mem.mp h2)
      exact nonZeroDivisors.ne_zero d.2 hd0
    · rintro u v _ _ ⟨d₁, P₁, hd₁, h₁⟩ ⟨d₂, P₂, hd₂, h₂⟩
      refine ⟨d₁ * d₂, MvPolynomial.C d₂ * P₁ + MvPolynomial.C d₁ * P₂, mul_ne_zero hd₁ hd₂, ?_⟩
      rw [map_mul, map_add, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
      linear_combination algebraMap R₀ (FuncField 𝔭) d₂ * h₁ + algebraMap R₀ (FuncField 𝔭) d₁ * h₂
    · rintro u v _ _ ⟨d₁, P₁, hd₁, h₁⟩ ⟨d₂, P₂, hd₂, h₂⟩
      refine ⟨d₁ * d₂, P₁ * P₂, mul_ne_zero hd₁ hd₂, ?_⟩
      rw [map_mul, map_mul]
      calc algebraMap R₀ (FuncField 𝔭) d₁ * algebraMap R₀ (FuncField 𝔭) d₂ * (u * v)
          = (algebraMap R₀ (FuncField 𝔭) d₁ * u) * (algebraMap R₀ (FuncField 𝔭) d₂ * v) := by ring
        _ = _ := by rw [h₁, h₂]
  -- Pick minimal `j0` with `p.coeff j0 ≠ 0`, divide out `X ^ j0` so constant term is nonzero!
  have hex_nz : ∃ j : ℕ, p.coeff j ≠ 0 := ⟨p.natDegree, Polynomial.leadingCoeff_ne_zero.mpr hp_ne⟩
  let j0 := Nat.find hex_nz
  have hj0_ne : p.coeff j0 ≠ 0 := Nat.find_spec hex_nz
  -- Collect common denominator `d0` over `p.support`
  let denOf : ℕ → R₀ := fun j => Classical.choose (hmem_adjoin (p.coeff j).1 (p.coeff j).2)
  let polyOf : ℕ → MvPolynomial t R₀ := fun j =>
    Classical.choose (Classical.choose_spec (hmem_adjoin (p.coeff j).1 (p.coeff j).2))
  have hden_ne : ∀ j, denOf j ≠ 0 := fun j =>
    (Classical.choose_spec (Classical.choose_spec (hmem_adjoin (p.coeff j).1 (p.coeff j).2))).1
  have hden_spec : ∀ j, algebraMap R₀ (FuncField 𝔭) (denOf j) * (p.coeff j).1 =
      MvPolynomial.aeval (fun x : t => xiAff 𝔭 (idx x)) (polyOf j) := fun j =>
    (Classical.choose_spec (Classical.choose_spec (hmem_adjoin (p.coeff j).1 (p.coeff j).2))).2
  let D0 : R₀ := ∏ j ∈ p.support, denOf j
  have hD0_ne : D0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hden_ne j
  let coeffPoly : ℕ → MvPolynomial t R₀ := fun j =>
    if j ∈ p.support then MvPolynomial.C (∏ i ∈ p.support.erase j, denOf i) * polyOf j else 0
  have hcoeffPoly_eval : ∀ j ∈ p.support,
      MvPolynomial.aeval (fun x : t => xiAff 𝔭 (idx x)) (coeffPoly j) =
        algebraMap R₀ (FuncField 𝔭) D0 * (p.coeff j).1 := by
    intro j hj
    dsimp only [coeffPoly]
    rw [ite_eq_left_iff.mpr fun h0 => (h0 hj).elim, map_mul, MvPolynomial.aeval_C, ← hden_spec j,
      ← mul_assoc, ← map_mul, mul_comm _ (denOf j), Finset.mul_prod_erase p.support denOf hj]
  -- Evaluate `∑_{j ∈ p.support} coeffPoly j (xiAff 𝔭 ∘ idx) * q0 ^ (j - j0) = 0` in `CoordRing 𝔭`!
  have hsum_L : ∑ j ∈ p.support,
      MvPolynomial.aeval (fun x : t => xiAff 𝔭 (idx x)) (coeffPoly j) *
        (algebraMap (CoordRing 𝔭) (FuncField 𝔭) q0) ^ (j - j0) = 0 := by
    have hqL_ne : algebraMap (CoordRing 𝔭) (FuncField 𝔭) q0 ≠ 0 := fun h0 =>
      hq0_ne (IsFractionRing.injective (CoordRing 𝔭) (FuncField 𝔭) (by rw [h0, map_zero]))
    refine mul_left_cancel₀ (pow_ne_zero j0 hqL_ne) ?_
    rw [mul_zero, Finset.mul_sum]
    have h1 : ∑ j ∈ p.support,
        (algebraMap (CoordRing 𝔭) (FuncField 𝔭) q0) ^ j0 *
          (MvPolynomial.aeval (fun x : t => xiAff 𝔭 (idx x)) (coeffPoly j) *
            (algebraMap (CoordRing 𝔭) (FuncField 𝔭) q0) ^ (j - j0)) =
        algebraMap R₀ (FuncField 𝔭) D0 *
          Polynomial.aeval (algebraMap (CoordRing 𝔭) (FuncField 𝔭) q0) p := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_ge : j0 ≤ j := Nat.find_min' hex_nz (Polynomial.mem_support_iff.mp hj)
      rw [hcoeffPoly_eval j hj]
      calc (algebraMap (CoordRing 𝔭) (FuncField 𝔭) q0) ^ j0 *
            (algebraMap R₀ (FuncField 𝔭) D0 * (p.coeff j).1 *
              (algebraMap (CoordRing 𝔭) (FuncField 𝔭) q0) ^ (j - j0))
          = algebraMap R₀ (FuncField 𝔭) D0 * ((p.coeff j).1 *
              ((algebraMap (CoordRing 𝔭) (FuncField 𝔭) q0) ^ j0 *
                (algebraMap (CoordRing 𝔭) (FuncField 𝔭) q0) ^ (j - j0))) := by ring
        _ = algebraMap R₀ (FuncField 𝔭) D0 * ((p.coeff j).1 *
              (algebraMap (CoordRing 𝔭) (FuncField 𝔭) q0) ^ j) := by
            rw [← pow_add, Nat.add_sub_of_le hj_ge]
    rw [h1, hp_eval, mul_zero]
  have hsum_coord : ∑ j ∈ p.support,
      MvPolynomial.aeval (fun x : t => Ideal.Quotient.mk (affPrime 𝔭) (MvPolynomial.X (idx x))) (coeffPoly j) *
        q0 ^ (j - j0) = 0 := by
    apply IsFractionRing.injective (CoordRing 𝔭) (FuncField 𝔭)
    rw [map_zero, map_sum]
    convert hsum_L using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow]
    congr 1
    have hcomp : (algebraMap (CoordRing 𝔭) (FuncField 𝔭)).comp
        (MvPolynomial.aeval (R := R₀) (fun x : t => Ideal.Quotient.mk (affPrime 𝔭) (MvPolynomial.X (idx x)))).toRingHom =
        (MvPolynomial.aeval (R := R₀) (fun x : t => xiAff 𝔭 (idx x))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
          IsScalarTower.algebraMap_apply R₀ (CoordRing 𝔭) (FuncField 𝔭)]
      · intro x
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        rfl
    exact RingHom.congr_fun hcomp (coeffPoly j)
  -- Apply `π : CoordRing 𝔭 →+* CoordRing 𝔮` to `hsum_coord`: every `j > j0` dies, leaving `coeffPoly j0`!
  have hπ_j0 : MvPolynomial.aeval (fun x : t => xiAff 𝔮 (idx x)) (coeffPoly j0) = 0 := by
    have h1 := congr_arg (algebraMap (CoordRing 𝔮) (FuncField 𝔮)) (congr_arg π hsum_coord)
    rw [map_zero, map_zero, map_sum, map_sum] at h1
    rw [Finset.sum_eq_single j0] at h1
    · rw [Nat.sub_self, pow_zero, mul_one] at h1
      have hcomp : ((algebraMap (CoordRing 𝔮) (FuncField 𝔮)).comp π).comp
          (MvPolynomial.aeval (R := R₀) (fun x : t => Ideal.Quotient.mk (affPrime 𝔭) (MvPolynomial.X (idx x)))).toRingHom =
          (MvPolynomial.aeval (R := R₀) (fun x : t => xiAff 𝔮 (idx x))).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
          change algebraMap (CoordRing 𝔮) (FuncField 𝔮) (π (Ideal.Quotient.mk (affPrime 𝔭) (MvPolynomial.C c))) = _
          rw [hπ_mk, IsScalarTower.algebraMap_apply R₀ (CoordRing 𝔮) (FuncField 𝔮)]
          rfl
        · intro x
          rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
            hπ_mk]
          rfl
      simpa using (RingHom.congr_fun hcomp (coeffPoly j0)).symm.trans h1
    · intro j hj hne
      have hj_ge : j0 ≤ j := Nat.find_min' hex_nz (Polynomial.mem_support_iff.mp hj)
      have hpos : j - j0 ≠ 0 := by omega
      rw [map_mul, map_pow, hπq0, zero_pow hpos, mul_zero, map_zero]
    · intro hnot
      exact (hnot (Polynomial.mem_support_iff.mpr hj0_ne)).elim
  -- Yet `coeffPoly j0 ≠ 0`, contradicting `AlgebraicIndependent R₀ (fun x : t => xiAff 𝔮 (idx x))`!
  have hR0_q : AlgebraicIndependent R₀ (fun x : t => xiAff 𝔮 (idx x)) := by
    have hfun : (fun x : t => xiAff 𝔮 (idx x)) = (fun x : t => (x : FuncField 𝔮)) := funext hidx_spec
    rwa [hfun]
  have hcj0_zero : coeffPoly j0 = 0 := algebraicIndependent_iff.mp hR0_q (coeffPoly j0) hπ_j0
  have hev0 := hcoeffPoly_eval j0 (Polynomial.mem_support_iff.mpr hj0_ne)
  rw [hcj0_zero, map_zero] at hev0
  have hD0_L : algebraMap R₀ (FuncField 𝔭) D0 ≠ 0 := by
    intro h0
    have h1 : Ideal.Quotient.mk (affPrime 𝔭) (MvPolynomial.C D0) = 0 :=
      IsFractionRing.injective (CoordRing 𝔭) (FuncField 𝔭) (by rw [map_zero]; exact h0)
    exact hD0_ne (affPrime_comap_C h𝔭 D0 (Ideal.Quotient.eq_zero_iff_mem.mp h1))
  have hpj0_zero : (p.coeff j0).1 = 0 := (mul_eq_zero.mp hev0.symm).resolve_left hD0_L
  exact hj0_ne (Subtype.ext hpj0_zero)

end IntersectionHelpers

section ResultantFactorCases

variable {R₀ : Type u} [CommRing R₀] [IsDomain R₀] [IsPrincipalIdealRing R₀] [CharZero R₀]

omit [IsPrincipalIdealRing R₀] [CharZero R₀] in
/-- Lift `AlgebraicIndependent R₀ v` to `AlgebraicIndependent (FractionRing R₀) v` in any
field `F` extending `FractionRing R₀`. -/
lemma algebraicIndependent_fractionRing_of_base {ι : Type*} {F : Type*} [Field F]
    [Algebra R₀ F] [Algebra (FractionRing R₀) F] [IsScalarTower R₀ (FractionRing R₀) F]
    {v : ι → F} (hR0 : AlgebraicIndependent R₀ v) :
    AlgebraicIndependent (FractionRing R₀) v := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  have hden : ∀ e ∈ P.support, ∃ (num : R₀) (den : nonZeroDivisors R₀),
      algebraMap R₀ (FractionRing R₀) num = algebraMap R₀ (FractionRing R₀) den * P.coeff e := by
    intro e _
    obtain ⟨⟨num, den⟩, he⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R₀) (P.coeff e)
    dsimp only at he
    refine ⟨num, den, ?_⟩
    rw [← he, IsFractionRing.mk'_eq_div, mul_div_cancel₀]
    intro h0
    exact nonZeroDivisors.ne_zero den.2
      (IsFractionRing.injective R₀ (FractionRing R₀) (by rw [h0, map_zero]))
  let denOf : (ι →₀ ℕ) → nonZeroDivisors R₀ := fun e =>
    if h : e ∈ P.support then Classical.choose (Classical.choose_spec (hden e h)) else 1
  let c : R₀ := ∏ e ∈ P.support, (denOf e : R₀)
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ => nonZeroDivisors.ne_zero (denOf e).2
  have hlift : ∀ e ∈ P.support, ∃ a : R₀,
      algebraMap R₀ (FractionRing R₀) a = algebraMap R₀ (FractionRing R₀) c * P.coeff e := by
    intro e he
    let num := Classical.choose (hden e he)
    have hspec : algebraMap R₀ (FractionRing R₀) num =
        algebraMap R₀ (FractionRing R₀) (denOf e : R₀) * P.coeff e := by
      dsimp only [denOf, num]; rw [dite_eq_left_of_eq_true (eq_true he)]
      exact Classical.choose_spec (Classical.choose_spec (hden e he))
    refine ⟨(∏ u ∈ P.support.erase e, (denOf u : R₀)) * num, ?_⟩
    dsimp only [c]
    rw [map_mul, hspec, ← mul_assoc, ← map_mul, mul_comm _ (denOf e : R₀),
      Finset.mul_prod_erase P.support (fun u => (denOf u : R₀)) he]
  let P₀ : MvPolynomial ι R₀ := ∑ e ∈ P.support,
    MvPolynomial.monomial e (if h : e ∈ P.support then Classical.choose (hlift e h) else 0)
  have hP₀ : P₀.map (algebraMap R₀ (FractionRing R₀)) =
      MvPolynomial.C (algebraMap R₀ (FractionRing R₀) c) * P := by
    ext e
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    change algebraMap R₀ (FractionRing R₀) ((MvPolynomial.lcoeff R₀ e) P₀) = _
    dsimp only [P₀]
    rw [map_sum, map_sum]
    by_cases he : e ∈ P.support
    · rw [Finset.sum_eq_single e]
      · rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
        simp only [↓reduceIte, he, ↓reduceDIte]
        exact Classical.choose_spec (hlift e he)
      · intro u _ hne
        rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial,
          ite_eq_right_iff.mpr fun h0 => (hne h0).elim, map_zero]
      · intro hnot; exact (hnot he).elim
    · rw [Finset.sum_eq_zero]
      · rw [Finsupp.notMem_support_iff.mp he, mul_zero]
      · intro u hu
        have hne : u ≠ e := fun h0 => he (h0 ▸ hu)
        rw [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial,
          ite_eq_right_iff.mpr fun h0 => (hne h0).elim, map_zero]
  have hP₀_eval : MvPolynomial.aeval v P₀ = 0 := by
    have h1 : MvPolynomial.aeval v P₀ =
        MvPolynomial.aeval v (P₀.map (algebraMap R₀ (FractionRing R₀))) := by
      rw [MvPolynomial.aeval_map_algebraMap]
    rw [h1, hP₀, map_mul, hP, mul_zero]
  have hP₀_zero : P₀ = 0 := algebraicIndependent_iff.mp hR0 P₀ hP₀_eval
  rw [hP₀_zero, map_zero] at hP₀
  have hcK : (MvPolynomial.C (algebraMap R₀ (FractionRing R₀) c) : MvPolynomial ι (FractionRing R₀)) ≠ 0 := by
    intro h0
    exact hc0 (IsFractionRing.injective R₀ (FractionRing R₀) (by rw [MvPolynomial.C_eq_zero.mp h0, map_zero]))
  exact (mul_eq_zero.mp hP₀.symm).resolve_left hcK

/-- Every element of `IntermediateField.adjoin K s` is a fraction `a / b` of elements in
`Algebra.adjoin K s`. -/
lemma mem_intermediateField_adjoin_div {K F : Type*} [Field K] [Field F] [Algebra K F]
    (s : Set F) {x : F} (hx : x ∈ IntermediateField.adjoin K s) :
    ∃ a b : Algebra.adjoin K s, (b : F) ≠ 0 ∧ (b : F) * x = a := by
  let sub : IntermediateField K F :=
    { carrier := {x : F | ∃ a b : Algebra.adjoin K s, (b : F) ≠ 0 ∧ (b : F) * x = a}
      mul_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        change ((b₁ : F) * (b₂ : F)) * (x * y) = (a₁ : F) * (a₂ : F)
        calc ((b₁ : F) * (b₂ : F)) * (x * y) = ((b₁ : F) * x) * ((b₂ : F) * y) := by ring
          _ = _ := by rw [h₁, h₂]
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩, add_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        change ((b₁ : F) * (b₂ : F)) * (x + y) = (a₁ : F) * (b₂ : F) + (a₂ : F) * (b₁ : F)
        linear_combination (b₂ : F) * h₁ + (b₁ : F) * h₂
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro x ⟨a, b, hb, h⟩
        by_cases ha : (a : F) = 0
        · have hx0 : x = 0 := (mul_eq_zero.mp (h.trans ha)).resolve_left hb
          refine ⟨0, 1, one_ne_zero, ?_⟩; simp [hx0]
        · have hxne : x ≠ 0 := fun h0 => ha (by rw [← h, h0, mul_zero])
          refine ⟨b, a, ha, ?_⟩
          calc (a : F) * x⁻¹ = ((b : F) * x) * x⁻¹ := by rw [h]
            _ = (b : F) := mul_inv_cancel_right₀ hxne _
      algebraMap_mem' := fun r => ⟨⟨algebraMap K F r, (Algebra.adjoin K s).algebraMap_mem r⟩,
        1, one_ne_zero, by simp⟩ }
  have hle : IntermediateField.adjoin K s ≤ sub := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    exact ⟨⟨y, Algebra.subset_adjoin hy⟩, 1, one_ne_zero, by simp⟩
  exact hle hx

/-- Clearing denominators: if `x : F` is algebraic over `IntermediateField.adjoin K s`, then `x`
is algebraic over `Algebra.adjoin K s`. -/
lemma isAlgebraic_adjoin_of_isAlgebraic_intermediateField {K F : Type*} [Field K] [Field F]
    [Algebra K F] (s : Set F) {x : F}
    (hx : IsAlgebraic (IntermediateField.adjoin K s) x) :
    IsAlgebraic (Algebra.adjoin K s) x := by
  classical
  obtain ⟨p, hp_ne, hp_eval⟩ := hx
  let A := Algebra.adjoin K s
  have hfrac : ∀ j : ℕ, ∃ a b : A, (b : F) ≠ 0 ∧ (b : F) * (p.coeff j : F) = a := fun j =>
    mem_intermediateField_adjoin_div s (p.coeff j).2
  let aOf : ℕ → A := fun j => Classical.choose (hfrac j)
  let bOf : ℕ → A := fun j => Classical.choose (Classical.choose_spec (hfrac j))
  have hb_ne : ∀ j, (bOf j : F) ≠ 0 := fun j =>
    (Classical.choose_spec (Classical.choose_spec (hfrac j))).1
  have hab : ∀ j, (bOf j : F) * (p.coeff j : F) = aOf j := fun j =>
    (Classical.choose_spec (Classical.choose_spec (hfrac j))).2
  let D : A := ∏ j ∈ p.support, bOf j
  have hD_ne : (D : F) ≠ 0 := by
    change A.val D ≠ 0
    dsimp only [D]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hb_ne j
  let q : Polynomial A := ∑ j ∈ p.support,
    Polynomial.monomial j ((∏ i ∈ p.support.erase j, bOf i) * aOf j)
  have hq_coeff : ∀ j, q.coeff j =
      if j ∈ p.support then (∏ i ∈ p.support.erase j, bOf i) * aOf j else 0 := by
    intro j
    change (Polynomial.lcoeff A j) q = _
    dsimp only [q]
    rw [map_sum]
    by_cases hj : j ∈ p.support
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro i _ hne; exact Finsupp.single_eq_of_ne (Ne.symm hne)
      · intro hnot; exact (hnot hj).elim
    · rw [Finset.sum_eq_zero]
      · simp [hj]
      · intro i hi; exact Finsupp.single_eq_of_ne fun h => hj (h ▸ hi)
  have hq_val : ∀ j ∈ p.support, ((q.coeff j : A) : F) = (D : F) * (p.coeff j : F) := by
    intro j hj
    rw [hq_coeff j, ite_eq_left_iff.mpr fun h0 => (h0 hj).elim]
    change A.val ((∏ i ∈ p.support.erase j, bOf i) * aOf j) = A.val D * (p.coeff j : F)
    dsimp only [D]
    rw [map_mul, map_prod, map_prod]
    change (∏ i ∈ p.support.erase j, (bOf i : F)) * (aOf j : F) =
      (∏ i ∈ p.support, (bOf i : F)) * (p.coeff j : F)
    rw [← hab j, ← mul_assoc, mul_comm _ (bOf j : F),
      Finset.mul_prod_erase p.support (fun i => (bOf i : F)) hj]
  refine ⟨q, ?_, ?_⟩
  · intro hq0
    have hnd : p.natDegree ∈ p.support :=
      Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
    have h1 := hq_val p.natDegree hnd
    rw [hq0, Polynomial.coeff_zero, ZeroMemClass.coe_zero] at h1
    have hlc : (p.coeff p.natDegree : F) = 0 := (mul_eq_zero.mp h1.symm).resolve_left hD_ne
    exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne (Subtype.ext hlc)
  · have hcalc : Polynomial.aeval x q = (D : F) * Polynomial.aeval x p := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
        Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
      have hsupp : q.support ⊆ p.support := by
        intro j hj
        by_contra hnot
        have h0 : q.coeff j = 0 := by rw [hq_coeff j, ite_eq_right_iff.mpr fun h => (hnot h).elim]
        exact Polynomial.mem_support_iff.mp hj h0
      rw [Finset.sum_subset hsupp fun j _ hnot => by
        rw [Polynomial.notMem_support_iff.mp hnot, map_zero, zero_mul]]
      refine Finset.sum_congr rfl fun j hj => ?_
      change ((q.coeff j : A) : F) * x ^ j = (D : F) * ((p.coeff j : F) * x ^ j)
      rw [hq_val j hj, mul_assoc]
    rw [hcalc, hp_eval, mul_zero]

/-- If `a : α → F` and `u : β → F` are jointly `K`-algebraically independent and `emb : E →ₐ[K] F`
lands in the algebraic closure of `K(a)` inside `F`, then `u` is algebraically independent over
`emb(E)`, i.e., `eval₂Hom emb.toRingHom u : MvPolynomial β E →+* F` is injective! -/
lemma eval₂Hom_injective_of_algIndep_sum {K F : Type*} [Field K] [Field F] [Algebra K F]
    {α β : Type*} [DecidableEq β]
    (a : α → F) (u : β → F) (hindep : AlgebraicIndependent K (Sum.elim a u))
    {E : Type*} [Field E] [Algebra K E] (emb : E →ₐ[K] F)
    (halg : ∀ e : E, IsAlgebraic (IntermediateField.adjoin K (Set.range a)) (emb e)) :
    Function.Injective (MvPolynomial.eval₂Hom emb.toRingHom u) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro H
  induction hd : H.totalDegree using Nat.strong_induction_on generalizing H with
  | ind d ih =>
    intro hH0
    by_contra hHne
    -- If `totalDegree H = 0`, `H` is a nonzero constant in `E`, impossible!
    by_cases hd0 : d = 0
    · have hH_C : H = MvPolynomial.C (H.coeff 0) := by
        rw [hd0] at hd
        exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd
      have hc_ne : H.coeff 0 ≠ 0 := fun hc => hHne (by rw [hH_C, hc, map_zero])
      rw [hH_C, MvPolynomial.eval₂Hom_C] at hH0
      exact hc_ne (emb.injective (by simpa using hH0))
    -- Pick a variable `p₁ : β` appearing in `H`!
    obtain ⟨e₀, he₀, p₁, he₀_pos⟩ : ∃ e ∈ H.support, ∃ p₁ : β, 0 < e p₁ := by
      by_contra hall
      push Not at hall
      have hdeg0 : H.totalDegree = 0 := by
        rw [MvPolynomial.totalDegree]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun e he => ?_)
        have hzero : ∀ p, e p = 0 := fun p => Nat.eq_zero_of_le_zero (hall e he p)
        simp [Finsupp.sum, hzero]
      exact hd0 (hd.symm.trans hdeg0)
    -- View `H` as a univariate polynomial in `X p₁` over `MvPolynomial β E` (whose coeffs omit `p₁`)
    let toP : MvPolynomial β E →ₐ[E] Polynomial (MvPolynomial β E) :=
      MvPolynomial.aeval fun q : β =>
        if q = p₁ then Polynomial.X else Polynomial.C (MvPolynomial.X q)
    have htoP_C : ∀ c : E, toP (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := fun c => by
      dsimp only [toP]
      rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply E (MvPolynomial β E),
        Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
    have htoP_mon : ∀ (e : β →₀ ℕ) (c : E),
        toP (MvPolynomial.monomial e c) =
          Polynomial.C (MvPolynomial.monomial (e.erase p₁) c) * Polynomial.X ^ (e p₁) := by
      intro e c
      rw [MvPolynomial.monomial_eq, map_mul, htoP_C, Finsupp.prod, map_prod,
        MvPolynomial.monomial_eq, Polynomial.C_mul, mul_assoc]
      congr 1
      rw [Finsupp.prod, Finsupp.support_erase, map_prod]
      by_cases hmem : p₁ ∈ e.support
      · rw [← Finset.mul_prod_erase e.support _ hmem, mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun q hq => ?_
          have hqne : q ≠ p₁ := (Finset.mem_erase.mp hq).1
          rw [map_pow, show toP (MvPolynomial.X q) = Polynomial.C (MvPolynomial.X q) from by
            dsimp only [toP]; rw [MvPolynomial.aeval_X, ite_eq_right_iff.mpr fun h0 => (hqne h0).elim],
            ← map_pow, Finsupp.erase_ne hqne]
        · rw [map_pow, show toP (MvPolynomial.X p₁) = Polynomial.X from by
            dsimp only [toP]; rw [MvPolynomial.aeval_X]; simp]
      · have he0 : e p₁ = 0 := Finsupp.notMem_support_iff.mp hmem
        rw [he0, pow_zero, mul_one, Finset.erase_eq_of_notMem hmem]
        refine Finset.prod_congr rfl fun q hq => ?_
        have hqne : q ≠ p₁ := fun h0 => hmem (h0 ▸ hq)
        rw [map_pow, show toP (MvPolynomial.X q) = Polynomial.C (MvPolynomial.X q) from by
          dsimp only [toP]; rw [MvPolynomial.aeval_X, ite_eq_right_iff.mpr fun h0 => (hqne h0).elim],
          ← map_pow, Finsupp.erase_ne hqne]
    set q : Polynomial (MvPolynomial β E) := toP H
    have hq_coeff : ∀ k : ℕ, q.coeff k =
        ∑ e ∈ H.support, if e p₁ = k then MvPolynomial.monomial (e.erase p₁) (H.coeff e) else 0 := by
      intro k
      change (Polynomial.lcoeff _ k) (toP H) = _
      conv_lhs => rw [H.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Polynomial.lcoeff_apply, htoP_mon, Polynomial.coeff_C_mul_X_pow]
      by_cases hk : e p₁ = k
      · simp [hk]
      · simp [hk, Ne.symm hk]
    have hq_deg_pos : 0 < q.natDegree := by
      have hne_coeff : q.coeff (e₀ p₁) ≠ 0 := by
        intro h0
        have hc0 := congr_arg (fun g : MvPolynomial β E => g.coeff (e₀.erase p₁)) h0
        rw [hq_coeff (e₀ p₁), AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc0
        change (MvPolynomial.lcoeff E (e₀.erase p₁)) _ = 0 at hc0
        rw [map_sum, Finset.sum_eq_single e₀] at hc0
        · simp [MvPolynomial.lcoeff_apply] at hc0
          exact Finsupp.mem_support_iff.mp he₀ hc0
        · intro e _ hne
          rw [MvPolynomial.lcoeff_apply]
          split_ifs with hek
          · rw [MvPolynomial.coeff_monomial]
            refine ite_eq_right_iff.mpr fun herase => (hne ?_).elim
            ext r
            by_cases hr : r = p₁
            · subst hr; exact hek
            · have := DFunLike.congr_fun herase r
              simpa [Finsupp.erase_ne hr] using this
          · simp
        · intro hnot; exact (hnot he₀).elim
      exact lt_of_lt_of_le he₀_pos (Polynomial.le_natDegree_of_ne_zero hne_coeff)
    have hq_ne : q ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hq_deg_pos; omega
    set cLead : MvPolynomial β E := q.leadingCoeff
    have hcLead_ne : cLead ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    -- Every monomial in `cLead` has `totalDegree < d` because `q.natDegree > 0` copies of `p₁` were erased!
    have hcLead_deg : cLead.totalDegree < d := by
      rw [← hd, MvPolynomial.totalDegree]
      by_cases hsupp : cLead.support = ∅
      · exact (hcLead_ne (MvPolynomial.support_eq_empty.mp hsupp)).elim
      · rw [Finset.sup_lt_iff (Nat.pos_of_ne_zero (by omega))]
        intro u hu
        have hcoeff_ne : cLead.coeff u ≠ 0 := Finsupp.mem_support_iff.mp hu
        have hq_lc : cLead = q.coeff q.natDegree := rfl
        rw [hq_lc, hq_coeff] at hcoeff_ne
        change (MvPolynomial.lcoeff E u) _ ≠ 0 at hcoeff_ne
        rw [map_sum] at hcoeff_ne
        obtain ⟨e, heH, he_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_ne
        rw [MvPolynomial.lcoeff_apply] at he_ne
        split_ifs at he_ne with hed
        · rw [MvPolynomial.coeff_monomial] at he_ne
          split_ifs at he_ne with hue
          · have he_sum : u.sum (fun _ n => n) + q.natDegree = e.sum (fun _ n => n) := by
              rw [← hue, ← hed]
              have hmem : p₁ ∈ e.support := Finsupp.mem_support_iff.mpr (by omega)
              rw [Finsupp.sum, Finsupp.sum, Finsupp.support_erase]
              have h1 := Finset.add_sum_erase e.support (fun r => e r) hmem
              have h2 : ∑ x ∈ e.support.erase p₁, (e.erase p₁) x = ∑ x ∈ e.support.erase p₁, e x :=
                Finset.sum_congr rfl fun r hr => Finsupp.erase_ne (Finset.mem_erase.mp hr).1
              rw [h2]; omega
            have he_le : e.sum (fun _ n => n) ≤ H.totalDegree := by
              rw [MvPolynomial.totalDegree]
              exact Finset.le_sup (f := fun s : β →₀ ℕ => s.sum fun _ n => n) heH
            omega
          · exact (he_ne rfl).elim
        · exact (he_ne (by simp)).elim
    -- By strong induction, `eval₂ emb u cLead ≠ 0`!
    have hcLead_eval : MvPolynomial.eval₂Hom emb.toRingHom u cLead ≠ 0 := fun h0 =>
      hcLead_ne (ih cLead.totalDegree hcLead_deg cLead rfl h0)
    -- Every `q.coeff k` evaluates into `E_H := IntermediateField.adjoin L₁ (emb '' H.coeffs)`!
    let evF : MvPolynomial β E →+* F := MvPolynomial.eval₂Hom emb.toRingHom u
    have hq_eval : Polynomial.eval (u p₁) (q.map evF) = 0 := by
      have hcomp : ((Polynomial.evalRingHom (u p₁)).comp (Polynomial.mapRingHom evF)).comp toP.toRingHom = evF := by
        apply MvPolynomial.ringHom_ext
        · intro c
          rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            htoP_C, Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.coe_evalRingHom,
            Polynomial.eval_C]
        · intro r
          rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom]
          dsimp only [toP]
          rw [MvPolynomial.aeval_X]
          by_cases hr : r = p₁
          · subst hr; simp [evF]
          · simp [hr, evF]
      have h1 := RingHom.congr_fun hcomp H
      simpa [q, evF] using h1.trans hH0
    -- Build `L₁ := K(a, u_{≠ p₁})` and `E_H := L₁(emb(H.coeff e) : e ∈ H.support)` inside `F`!
    let S₁ : Set F := Set.range (Sum.elim a (fun r : {r : β // r ≠ p₁} => u r.1))
    let L₁ : IntermediateField K F := IntermediateField.adjoin K S₁
    let S_coeff : Finset F := H.support.image (fun e => emb (H.coeff e))
    let E_H : IntermediateField L₁ F := IntermediateField.adjoin L₁ (S_coeff : Set F)
    have hL₁_a : IntermediateField.adjoin K (Set.range a) ≤ L₁ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact IntermediateField.subset_adjoin K S₁ ⟨Sum.inl i, rfl⟩
    have hE_H_fin : FiniteDimensional L₁ E_H := by
      refine IntermediateField.finiteDimensional_adjoin ?_
      intro y hy
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨p0, hp0_ne, hp0_eval⟩ := halg (H.coeff e)
      let incl : IntermediateField.adjoin K (Set.range a) →+* L₁ :=
        (IntermediateField.inclusion hL₁_a).toRingHom
      have hincl_inj : Function.Injective incl := IntermediateField.inclusion_injective hL₁_a
      have hp1_ne : p0.map incl ≠ 0 := fun h0 =>
        hp0_ne (Polynomial.map_injective incl hincl_inj (by simpa using h0))
      have hp1_eval : Polynomial.aeval (emb (H.coeff e)) (p0.map incl) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        exact hp0_eval
      exact (isAlgebraic_iff_isIntegral.mp ⟨p0.map incl, hp1_ne, hp1_eval⟩)
    -- Every `evF (q.coeff k)` belongs to `E_H`!
    have hq_mem_EH : ∀ k : ℕ, evF (q.coeff k) ∈ E_H := by
      intro k
      rw [hq_coeff k, map_sum]
      refine E_H.sum_mem fun e he => ?_
      split_ifs
      · rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
        refine E_H.mul_mem ?_ ?_
        · dsimp only [evF]; rw [MvPolynomial.eval₂Hom_C]
          exact IntermediateField.subset_adjoin L₁ (S_coeff : Set F)
            (Finset.mem_image.mpr ⟨e, he, rfl⟩)
        · refine E_H.prod_mem fun r hr => ?_
          have hrne : r ≠ p₁ := (Finsupp.mem_support_iff.mp hr) |> fun h => fun h0 =>
            h (by rw [h0, Finsupp.erase_same])
          rw [map_pow]
          dsimp only [evF]
          rw [MvPolynomial.eval₂Hom_X']
          exact pow_mem (E_H.algebraMap_mem ⟨u r, IntermediateField.subset_adjoin K S₁
            ⟨Sum.inr ⟨r, hrne⟩, rfl⟩⟩) _
      · rw [map_zero]; exact E_H.zero_mem
    -- Lift `q.map evF` to `qE : Polynomial E_H`!
    let qE : Polynomial E_H := ∑ k ∈ (q.map evF).support,
      Polynomial.monomial k ⟨evF (q.coeff k), hq_mem_EH k⟩
    have hqE_ne : qE ≠ 0 := by
      intro h0
      have hc := congr_arg (fun p : Polynomial E_H => p.coeff q.natDegree) h0
      rw [Polynomial.coeff_zero] at hc
      change (Polynomial.lcoeff E_H q.natDegree) qE = 0 at hc
      dsimp only [qE] at hc
      rw [map_sum] at hc
      have hmem : q.natDegree ∈ (q.map evF).support := by
        rw [Polynomial.mem_support_iff, Polynomial.coeff_map]
        exact hcLead_eval
      rw [Finset.sum_eq_single q.natDegree] at hc
      · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_eq_same] at hc
        exact hcLead_eval (congr_arg Subtype.val hc)
      · intro k _ hne; exact Finsupp.single_eq_of_ne (Ne.symm hne)
      · intro hnot; exact (hnot hmem).elim
    have hqE_eval : Polynomial.aeval (u p₁) qE = 0 := by
      have hcalc : Polynomial.aeval (u p₁) qE = Polynomial.eval (u p₁) (q.map evF) := by
        dsimp only [qE]
        rw [map_sum, Polynomial.eval_eq_sum, Polynomial.sum_def]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
          Polynomial.aeval_X, Polynomial.coeff_map]
        rfl
      rw [hcalc, hq_eval]
    have hu_int_EH : IsIntegral E_H (u p₁) :=
      isAlgebraic_iff_isIntegral.mp ⟨qE, hqE_ne, hqE_eval⟩
    have : Algebra.IsIntegral L₁ E_H := Algebra.IsIntegral.of_finite L₁ E_H
    have hu_int_L₁ : IsIntegral L₁ (u p₁) := isIntegral_trans (R := L₁) (A := E_H) (u p₁) hu_int_EH
    have hu_alg_A₁ : IsAlgebraic (Algebra.adjoin K S₁) (u p₁) :=
      isAlgebraic_adjoin_of_isAlgebraic_intermediateField S₁ hu_int_L₁.isAlgebraic
    -- Lift each coefficient in `Algebra.adjoin K S₁` to `MvPolynomial (α ⊕ {r // r ≠ p₁}) K`
    -- and contradict `hindep : AlgebraicIndependent K (Sum.elim a u)`!
    obtain ⟨fA, hfA_ne, hfA_eval⟩ := hu_alg_A₁
    let fS : α ⊕ {r : β // r ≠ p₁} → F := Sum.elim a (fun r => u r.1)
    have hsurj : ∀ y : Algebra.adjoin K S₁, ∃ g : MvPolynomial (α ⊕ {r : β // r ≠ p₁}) K,
        MvPolynomial.aeval fS g = y.1 := by
      intro y
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ y.2
      · rintro _ ⟨idx, rfl⟩; exact ⟨MvPolynomial.X idx, by simp [fS]⟩
      · intro r; exact ⟨MvPolynomial.C r, by simp⟩
      · rintro _ _ _ _ ⟨g₁, h₁⟩ ⟨g₂, h₂⟩; exact ⟨g₁ + g₂, by rw [map_add, h₁, h₂]⟩
      · rintro _ _ _ _ ⟨g₁, h₁⟩ ⟨g₂, h₂⟩; exact ⟨g₁ * g₂, by rw [map_mul, h₁, h₂]⟩
    let liftCoeff : ℕ → MvPolynomial (α ⊕ {r : β // r ≠ p₁}) K := fun k =>
      if k ∈ fA.support then Classical.choose (hsurj (fA.coeff k)) else 0
    let embIdx : MvPolynomial (α ⊕ {r : β // r ≠ p₁}) K →ₐ[K] MvPolynomial (α ⊕ β) K :=
      MvPolynomial.aeval fun idx =>
        match idx with
        | Sum.inl i => MvPolynomial.X (Sum.inl i)
        | Sum.inr r => MvPolynomial.X (Sum.inr r.1)
    let bigP : MvPolynomial (α ⊕ β) K :=
      ∑ k ∈ fA.support, embIdx (liftCoeff k) * MvPolynomial.X (Sum.inr p₁) ^ k
    have hbigP_eval : MvPolynomial.aeval (Sum.elim a u) bigP = 0 := by
      have hcomp : (MvPolynomial.aeval (Sum.elim a u)).comp embIdx = MvPolynomial.aeval fS := by
        ext idx
        cases idx with
        | inl i => simp [embIdx, fS]
        | inr r => simp [embIdx, fS]
      dsimp only [bigP]
      rw [map_sum]
      have hsum_eq : ∑ k ∈ fA.support,
          MvPolynomial.aeval (Sum.elim a u) (embIdx (liftCoeff k) * MvPolynomial.X (Sum.inr p₁) ^ k) =
          Polynomial.aeval (u p₁) fA := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [map_mul, map_pow, MvPolynomial.aeval_X, Sum.elim_inr]
        have h1 : MvPolynomial.aeval (Sum.elim a u) (embIdx (liftCoeff k)) = (fA.coeff k).1 := by
          have := AlgHom.congr_fun hcomp (liftCoeff k)
          rw [AlgHom.comp_apply] at this
          rw [this]
          dsimp only [liftCoeff]
          rw [ite_eq_left_iff.mpr fun h0 => (h0 hk).elim]
          exact Classical.choose_spec (hsurj (fA.coeff k))
        rw [h1]; rfl
      rw [hsum_eq, hfA_eval]
    have hbigP_zero : bigP = 0 := algebraicIndependent_iff.mp hindep bigP hbigP_eval
    -- Extract the `fA.natDegree`-th coefficient in `X (Sum.inr p₁)`: it equals `embIdx (liftCoeff fA.natDegree) ≠ 0`!
    have hnd_mem : fA.natDegree ∈ fA.support :=
      Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hfA_ne)
    have hlift_ne : liftCoeff fA.natDegree ≠ 0 := by
      intro h0
      have h1 : MvPolynomial.aeval fS (liftCoeff fA.natDegree) = (fA.coeff fA.natDegree).1 := by
        dsimp only [liftCoeff]
        rw [ite_eq_left_iff.mpr fun h => (h hnd_mem).elim]
        exact Classical.choose_spec (hsurj (fA.coeff fA.natDegree))
      rw [h0, map_zero] at h1
      exact Polynomial.leadingCoeff_ne_zero.mpr hfA_ne (Subtype.ext h1.symm)
    obtain ⟨m0, hm0⟩ := MvPolynomial.support_nonempty.mpr hlift_ne
    -- Compute `bigP.coeff (m0' + single (Sum.inr p₁) fA.natDegree) = (liftCoeff fA.natDegree).coeff m0 ≠ 0`!
    let embMon : (α ⊕ {r : β // r ≠ p₁} →₀ ℕ) → ((α ⊕ β) →₀ ℕ) :=
      Finsupp.mapDomain fun idx =>
        match idx with
        | Sum.inl i => Sum.inl i
        | Sum.inr r => Sum.inr r.1
    have hembMon_inj : Function.Injective (fun idx : α ⊕ {r : β // r ≠ p₁} =>
        match idx with | Sum.inl i => (Sum.inl i : α ⊕ β) | Sum.inr r => Sum.inr r.1) := by
      rintro (i₁ | ⟨r₁, _⟩) (i₂ | ⟨r₂, _⟩) h <;> simp at h
      · rw [h]
      · exact congr_arg Sum.inr (Subtype.ext h)
    have hembIdx_eq : ∀ g : MvPolynomial (α ⊕ {r : β // r ≠ p₁}) K,
        embIdx g = MvPolynomial.rename (fun idx =>
          match idx with | Sum.inl i => (Sum.inl i : α ⊕ β) | Sum.inr r => Sum.inr r.1) g := by
      intro g
      have hcomp : embIdx = MvPolynomial.rename (fun idx =>
          match idx with | Sum.inl i => (Sum.inl i : α ⊕ β) | Sum.inr r => Sum.inr r.1) := by
        ext idx; cases idx <;> simp [embIdx]
      exact AlgHom.congr_fun hcomp g
    have hcoeff_big : bigP.coeff (embMon m0 + Finsupp.single (Sum.inr p₁) fA.natDegree) =
        (liftCoeff fA.natDegree).coeff m0 := by
      have h0_p1 : embMon m0 (Sum.inr p₁) = 0 := by
        dsimp only [embMon]
        rw [Finsupp.mapDomain_of_notMem_range]
        rintro ⟨i | ⟨r, hr⟩, h⟩
        · simp at h
        · simp at h; exact hr h
      change (MvPolynomial.lcoeff K _) bigP = _
      dsimp only [bigP]
      rw [map_sum, Finset.sum_eq_single fA.natDegree]
      · rw [MvPolynomial.lcoeff_apply, hembIdx_eq, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.coeff_mul]
        rw [Finset.sum_eq_single (embMon m0, Finsupp.single (Sum.inr p₁) fA.natDegree)]
        · rw [MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h => (h rfl).elim), mul_one]
          exact MvPolynomial.coeff_rename_mapDomain _ hembMon_inj (liftCoeff fA.natDegree) m0
        · intro ab hab hne
          rw [MvPolynomial.coeff_monomial]
          split_ifs with hb
          · exfalso
            have hsum := Finset.mem_antidiagonal.mp hab
            rw [← hb] at hsum
            exact hne (Prod.ext (add_right_cancel hsum) hb.symm)
          · simp
        · intro hnot
          exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
      · intro k _ hne
        rw [MvPolynomial.lcoeff_apply, hembIdx_eq, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab => ?_
        rw [MvPolynomial.coeff_monomial]
        split_ifs with hb
        · rw [mul_one]
          by_contra hcne
          have hmem_s := MvPolynomial.mem_support_iff.mpr hcne
          rw [MvPolynomial.support_rename_of_injective hembMon_inj] at hmem_s
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem_s
          have hu_p1 : embMon u (Sum.inr p₁) = 0 := by
            dsimp only [embMon]
            rw [Finsupp.mapDomain_of_notMem_range]
            rintro ⟨i | ⟨r, hr⟩, h⟩
            · simp at h
            · simp at h; exact hr h
          have hsum := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hab) (Sum.inr p₁)
          rw [← hu, ← hb] at hsum
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, h0_p1, zero_add] at hsum
          change embMon u (Sum.inr p₁) + k = fA.natDegree at hsum
          rw [hu_p1, zero_add] at hsum
          exact hne hsum
        · simp
      · intro hnot; exact (hnot hnd_mem).elim
    rw [hbigP_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff_big
    exact (Finsupp.mem_support_iff.mp hm0) hcoeff_big.symm

end ResultantFactorCases

end Nesterenko1996.ChowForm
