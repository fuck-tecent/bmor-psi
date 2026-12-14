import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.RingTheory.Polynomial.IsIntegral

namespace PlanarCentralizer

open MvPolynomial

variable {k : Type*} [Field k] [CharZero k]

private abbrev Plane (k : Type*) [Field k] := MvPolynomial (Fin 2) k

private noncomputable def bracket (P H : Plane k) : Plane k :=
  pderiv 0 P * pderiv 1 H - pderiv 1 P * pderiv 0 H

omit [CharZero k] in
private theorem common_bracket (T : Plane k) (f g : Polynomial k) :
    bracket (Polynomial.aeval T f) (Polynomial.aeval T g) = 0 := by
  simp only [bracket, Derivation.map_aeval, smul_eq_mul]
  ring

private theorem constant_of_partials (F : Plane k) (h : ∀ i, pderiv i F = 0) :
    F = C (F.coeff 0) := by
  classical
  ext s
  by_cases hs : s = 0
  · simp [hs]
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hs
  change s i ≠ 0 at hi
  have he := coeff_pderiv (i := i) F (s - Finsupp.single i 1)
  rw [h, Finsupp.sub_add_single_one_cancel hi] at he
  change (0 : k) = _ at he
  have hn (n : ℕ) : (n : k) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  simp [coeff_C, (mul_eq_zero.mp he.symm).resolve_right (hn _), Ne.symm hs]

omit [CharZero k] in
private theorem partial_degree_lt (F : Plane k) (i : Fin 2) (h : pderiv i F ≠ 0) :
    degreeOf i (pderiv i F) < degreeOf i F := by
  classical
  have bound (s : Fin 2 →₀ ℕ) (hs : s ∈ (pderiv i F).support) :
      s i < degreeOf i F := by
    rw [mem_support_iff, coeff_pderiv] at hs
    simpa using monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul hs))
  obtain ⟨s, hs⟩ := support_nonempty.mpr h
  exact (degreeOf_lt_iff (Nat.zero_lt_of_lt (bound s hs))).mpr bound

private theorem exists_primitive (f : Polynomial k) :
    ∃ g : Polynomial k, g.derivative = f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨F, rfl⟩ := hf
    obtain ⟨G, rfl⟩ := hg
    exact ⟨F + G, map_add ..⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial (n+1) (a / ((n : k) + 1)), ?_⟩
    rw [Polynomial.derivative_monomial_succ, div_mul_cancel₀]
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)

private theorem unit_centralizer {P Q : Plane k} (hu : IsUnit (bracket P Q))
    (H : Plane k) (hH : bracket P H = 0) :
    ∃ f : Polynomial k, H = Polynomial.aeval P f := by
  classical
  have hi : ∃ i, pderiv i P ≠ 0 := by
    by_contra! hz
    exact hu.ne_zero (by simp [bracket, hz])
  obtain ⟨i, hi⟩ := hi
  induction n : degreeOf i H using Nat.strong_induction_on generalizing H with
  | ind n ih =>
    obtain ⟨B, hB⟩ := (hu.dvd : bracket P Q ∣ bracket H Q)
    have grad (j : Fin 2) : pderiv j H = B * pderiv j P := by
      apply mul_left_cancel₀ hu.ne_zero
      unfold bracket at hH hB ⊢
      fin_cases j
      · change _ * pderiv 0 H = _ * (B * pderiv 0 P)
        linear_combination pderiv 0 P * hB + pderiv 0 Q * hH
      · change _ * pderiv 1 H = _ * (B * pderiv 1 P)
        linear_combination pderiv 1 P * hB + pderiv 1 Q * hH
    have lift_primitive {f : Polynomial k} (hf : B = Polynomial.aeval P f) :
        ∃ p : Polynomial k, H = Polynomial.aeval P p := by
      obtain ⟨g, hg⟩ := exists_primitive f
      let F := H - Polynomial.aeval P g
      have hc := constant_of_partials F fun j => by
        simp [F, grad j, Derivation.map_aeval, hg, ← hf, smul_eq_mul]
      refine ⟨Polynomial.C (F.coeff 0) + g, ?_⟩
      simpa [F, sub_eq_iff_eq_add, algebraMap_eq] using hc
    by_cases hz : B = 0
    · exact lift_primitive (f := 0) (by simpa using hz)
    have hBi : pderiv i H ≠ 0 := by rw [grad i]; exact mul_ne_zero hz hi
    have hlt := partial_degree_lt H i hBi
    rw [grad i, degreeOf_mul_eq hz hi] at hlt
    have hb : bracket P B = 0 := by
      have he := pderiv_comm 0 1 H
      rw [grad 1, grad 0, pderiv_mul, pderiv_mul, pderiv_comm 0 1 P] at he
      unfold bracket
      linear_combination -he
    obtain ⟨f, hf⟩ := ih (degreeOf i B) (by omega) B hb rfl
    exact lift_primitive hf

private theorem line_embedding (D : Derivation k (Plane k) (Plane k))
    (j : Fin 2) (hD : D (X j) ≠ 0) :
    ∃ φ : Plane k →ₐ[k] Polynomial k, ∀ F, D F = 0 → φ F = 0 → F = 0 := by
  classical
  obtain ⟨z, hz⟩ : ∃ z : Fin 2 → k, eval z (D (X j)) ≠ 0 := by
    by_contra! h
    exact hD (MvPolynomial.funext fun z => by simp [h])
  let i : Fin 2 := if j = 0 then 1 else 0
  have hij : i ≠ j := by fin_cases j <;> decide
  have hother (l : Fin 2) (hl : l ≠ j) : l = i := by
    fin_cases l <;> fin_cases j <;> simp_all [i]
  let φ := MvPolynomial.aeval (R := k) fun l : Fin 2 =>
    if l = j then Polynomial.C (z j) else Polynomial.X
  let ψ := Polynomial.aeval (R := k) (X i : Plane k)
  let L : Plane k := X j - C (z j)
  have comp : (Polynomial.aeval (z i)).comp φ = MvPolynomial.aeval z := by
    ext l
    by_cases hl : l = j
    · simp [φ, hl]
    · simp [φ, hother l hl, hij]
  have ht : φ (D (X j)) ≠ 0 := by
    intro h
    have hh := DFunLike.congr_fun comp (D (X j))
    simp [h, MvPolynomial.aeval_eq_eval] at hh
    exact hz hh.symm
  have hφ : φ L = 0 := by simp [φ, L]
  have hL : L ≠ 0 := by
    intro h
    have hh := congrArg D h
    simp [L] at hh
    exact hD hh
  have hDL : φ (D L) ≠ 0 := by simpa [L] using ht
  have remn (F : Plane k) : L ∣ F - ψ (φ F) := by
    induction F using MvPolynomial.induction_on with
    | C a => simp [φ, ψ]
    | add F G hf hg =>
      convert dvd_add hf hg using 1
      simp only [map_add]
      ring
    | mul_X F l hf =>
      have hvar : L ∣ X l - ψ (φ (X l)) := by
        by_cases hl : l = j
        · simp [φ, ψ, hl, L, algebraMap_eq]
        · simp [φ, ψ, hother l hl, hij]
      convert dvd_add (dvd_mul_of_dvd_left hf (X l))
        (dvd_mul_of_dvd_right hvar (ψ (φ F))) using 1
      simp only [map_mul]
      ring
  refine ⟨φ, fun F hF hφF => ?_⟩
  by_contra hne
  have hnu : ¬ IsUnit L := fun hu => (hu.map φ).ne_zero hφ
  obtain ⟨n, G, hG, rfl⟩ := WfDvdMonoid.max_power_factor' hne hnu
  have hg : φ G ≠ 0 := fun h => hG (by simpa [h] using remn G)
  cases n with
  | zero => exact hg (by simpa using hφF)
  | succ n =>
    have he : L ^ n * (((n : Plane k) + 1) * D L * G + L * D G) = 0 := by
      convert hF using 1
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [Nat.add_one_sub_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_succ, pow_succ]
      ring
    have hh := congrArg φ ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hL))
    have hn : ((n : Polynomial k) + 1) ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    simp [hφ, hn, hDL, hg] at hh

omit [CharZero k] in
open Polynomial in
private theorem integral_parameter {R S : Type*} [CommRing R] [Nontrivial R]
    [CommRing S] [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    (x : S) (p : Polynomial k) (hp : p.natDegree ≠ 0)
    (h : IsIntegral R (Polynomial.aeval x p)) : IsIntegral R x := by
  have h0 : p ≠ 0 := fun e => hp (by simp [e])
  let q := p * Polynomial.C p.leadingCoeff⁻¹
  have hm : q.Monic := monic_mul_leadingCoeff_inv h0
  apply IsIntegral.of_aeval_monic (p := q.map (algebraMap k R)) (hm.map _)
  · rw [hm.natDegree_map]
    simpa [q, natDegree_mul_C, h0] using hp
  · rw [Polynomial.aeval_map_algebraMap]
    simp only [q, map_mul, Polynomial.aeval_C]
    apply h.mul
    rw [IsScalarTower.algebraMap_apply k R S]
    exact isIntegral_algebraMap

omit [CharZero k] in
private theorem inverse_fraction_mem {F : Type*} [Field F] [Algebra k F] (u y : F)
    (a b c d : k) (hn : algebraMap k F c - u * algebraMap k F d ≠ 0)
    (hy : ∀ v : k, y ≠ algebraMap k F v)
    (he : y * (algebraMap k F c - u * algebraMap k F d) =
      algebraMap k F a - u * algebraMap k F b) :
    u ∈ IntermediateField.adjoin k {y} := by
  let B := IntermediateField.adjoin k {y}
  have ym : y ∈ B := IntermediateField.mem_adjoin_simple_self k y
  have eqn : u * (algebraMap k F b - y * algebraMap k F d) =
      algebraMap k F a - y * algebraMap k F c := by linear_combination he
  have nz (v w : k) (hw : w ≠ 0) : algebraMap k F v - y * algebraMap k F w ≠ 0 := by
    intro hz
    apply hy (v / w)
    rw [map_div₀, eq_div_iff ((map_ne_zero (algebraMap k F)).mpr hw)]
    exact (sub_eq_zero.mp hz).symm
  have hd : algebraMap k F b - y * algebraMap k F d ≠ 0 := by
    by_cases hd : d = 0
    · have hcn : c ≠ 0 := fun hc => hn (by simp [hd, hc])
      intro hz
      exact nz a c hcn (by simpa [hz] using eqn.symm)
    · exact nz b d hd
  rw [(eq_div_iff hd).mpr eqn]
  exact B.div_mem (B.sub_mem (B.algebraMap_mem _) (B.mul_mem ym (B.algebraMap_mem _)))
    (B.sub_mem (B.algebraMap_mem _) (B.mul_mem ym (B.algebraMap_mem _)))

omit [CharZero k] in
open scoped IntermediateField.algebraAdjoinAdjoin in
open Polynomial in
private theorem polynomial_generator (u : RatFunc k) (hu : ¬ ∃ c, u = RatFunc.C c)
    (p : Polynomial k) (hp : p.natDegree ≠ 0)
    (he : algebraMap (Polynomial k) (RatFunc k) p ∈ IntermediateField.adjoin k {u}) :
    ∃ t : Polynomial k, IntermediateField.adjoin k {u} =
      IntermediateField.adjoin k {algebraMap (Polynomial k) (RatFunc k) t} := by
  classical
  let E := IntermediateField.adjoin k {u}
  let ι := algebraMap (Polynomial k) (RatFunc k)
  have h0 : p ≠ 0 := fun e => hp (by simp [e])
  let f := p * Polynomial.C p.leadingCoeff⁻¹
  have hm : f.Monic := monic_mul_leadingCoeff_inv h0
  have hd : f.natDegree ≠ 0 := by simpa [f, natDegree_mul_C, h0] using hp
  have hf : ι f ∈ E := by
    dsimp [f, ι]
    rw [map_mul, RatFunc.algebraMap_C]
    exact E.mul_mem he (E.algebraMap_mem _)
  let q := f.map (algebraMap k E) - Polynomial.C (⟨ι f, hf⟩ : E)
  let r := f.map (algebraMap k (Polynomial k)) - Polynomial.C f
  have hr : r.Monic := by
    apply (hm.map _).sub_of_left
    apply degree_C_le.trans_lt
    rw [degree_map, degree_eq_natDegree hm.ne_zero]
    exact_mod_cast Nat.pos_of_ne_zero hd
  have hq : Polynomial.aeval (RatFunc.X : RatFunc k) q = 0 := by
    simp [q, Polynomial.aeval_map_algebraMap, ι]
  have hmap : q.map (algebraMap E (RatFunc k)) = r.map ι := by
    simp [q, r, ι, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hdiv := Polynomial.map_dvd (algebraMap E (RatFunc k)) (minpoly.dvd E _ hq)
  rw [hmap] at hdiv
  let m := minpoly E (RatFunc.X : RatFunc k)
  have hx := (u.isAlgebraic_adjoin_simple_X hu).isIntegral
  have hm0 : m ≠ 0 := minpoly.ne_zero hx
  obtain ⟨i, hi⟩ : ∃ i, m.coeff i ∉ (algebraMap k E).range := by
    rw [← Polynomial.notMem_map_range]
    rintro ⟨w, hw⟩
    change w.map (algebraMap k E) = m at hw
    apply RatFunc.transcendental_X (K := k)
    refine ⟨w, fun h => hm0 (by simpa [h] using hw.symm), ?_⟩
    have hval := congrArg (Polynomial.aeval (RatFunc.X : RatFunc k)) hw
    simpa [Polynomial.aeval_map_algebraMap, m] using hval
  have hc := Polynomial.isIntegral_coeff_of_dvd r _ hr ((minpoly.monic hx).map _) hdiv i
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hc
  let y : RatFunc k := m.coeff i
  have hty : ι t = y := by simpa [m, y] using ht
  have hy (v : k) : y ≠ algebraMap k (RatFunc k) v := fun h =>
    hi ⟨v, Subtype.ext h.symm⟩
  let F := u.minpolyX (IntermediateField.adjoin k {u})
  have hl : F.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (u.irreducible_minpolyX hu).ne_zero
  have mform : F * Polynomial.C F.leadingCoeff⁻¹ = m :=
    minpoly.eq_of_irreducible (u.irreducible_minpolyX hu) u.minpolyX_aeval_X
  have ce (j : ℕ) : ((F.coeff j : E) : RatFunc k) =
      algebraMap k (RatFunc k) (u.num.coeff j) - u * algebraMap k (RatFunc k) (u.denom.coeff j) := by
    simp [F, RatFunc.minpolyX]
  have heq : y * (F.leadingCoeff : RatFunc k) = (F.coeff i : RatFunc k) := by
    have eqc := congrArg (fun w : Polynomial E => w.coeff i) mform
    simp only [coeff_mul_C] at eqc
    have hh : m.coeff i * F.leadingCoeff = F.coeff i := by rw [← eqc]; simp [hl]
    exact congrArg Subtype.val hh
  have hl' : (F.leadingCoeff : RatFunc k) ≠ 0 := fun h => hl (Subtype.ext h)
  change ((F.coeff F.natDegree : E) : RatFunc k) ≠ 0 at hl'
  change y * ((F.coeff F.natDegree : E) : RatFunc k) = _ at heq
  rw [ce] at hl'
  rw [ce, ce] at heq
  refine ⟨t, ?_⟩
  change E = IntermediateField.adjoin k {ι t}
  rw [hty]
  exact le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr
    (inverse_fraction_mem u y _ _ _ _ hl' hy heq))
    (IntermediateField.adjoin_simple_le_iff.mpr (m.coeff i).property)

omit [CharZero k] in
open Polynomial in
private theorem polynomial_in_generator (t : Polynomial k)
    (htr : Transcendental k (algebraMap (Polynomial k) (RatFunc k) t))
    (p : Polynomial k) (hp : algebraMap (Polynomial k) (RatFunc k) p ∈
      IntermediateField.adjoin k {algebraMap (Polynomial k) (RatFunc k) t}) :
    ∃ f : Polynomial k, algebraMap (Polynomial k) (RatFunc k) p =
      Polynomial.aeval (algebraMap (Polynomial k) (RatFunc k) t) f := by
  classical
  let ι := IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k)
  let v := Polynomial.aeval (R := k) t
  have ev (q : Polynomial k) : Polynomial.aeval (ι t) q = ι (v q) := by
    exact Polynomial.aeval_algHom_apply ι t q
  let e := RatFunc.algEquivOfTranscendental (ι t) htr
  let u := e.symm ⟨ι p, hp⟩
  have hh : ((e u : IntermediateField.adjoin k {ι t}) : RatFunc k) = ι p :=
    congrArg Subtype.val (e.apply_symm_apply _)
  rw [show (e u : RatFunc k) = _ from RatFunc.algEquivOfTranscendental_apply _ htr u] at hh
  change Polynomial.aeval (ι t) u.num / Polynomial.aeval (ι t) u.denom = ι p at hh
  rw [ev, ev] at hh
  have hinj := transcendental_iff_injective.mp htr
  have hden : ι (v u.denom) ≠ 0 := by
    rw [← ev, ← (Polynomial.aeval (R := k) (ι t)).map_zero]
    exact hinj.ne u.denom_ne_zero
  have he : p * v u.denom = v u.num := by
    apply RatFunc.algebraMap_injective k
    change ι (p * v u.denom) = ι (v u.num)
    rw [map_mul]
    exact (eq_div_iff hden).mp hh.symm
  have hu : IsUnit (v u.denom) :=
    (u.isCoprime_num_denom.map v.toRingHom).symm.isUnit_of_dvd
      ⟨p, by simpa [mul_comm] using he.symm⟩
  let d := (v u.denom).coeff 0
  have hd : v u.denom = Polynomial.C d :=
    eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu)
  have h0 : d ≠ 0 := fun h => hu.ne_zero (by simp [hd, h])
  refine ⟨u.num * Polynomial.C d⁻¹, ?_⟩
  change ι p = Polynomial.aeval (ι t) _
  rw [ev]
  apply congrArg ι
  rw [map_mul, ← he, hd]
  simp [v, mul_assoc, ← Polynomial.C_mul, h0]

omit [CharZero k] in
private theorem lift_generator (S : Subalgebra k (Plane k)) (v : S →ₐ[k] Polynomial k)
    (hv : Function.Injective v) (p h : S) (hnc : ∀ c : k, p ≠ algebraMap k S c) :
    ∃ (T : Plane k) (f g : Polynomial k),
      (p : Plane k) = Polynomial.aeval T f ∧ (h : Plane k) = Polynomial.aeval T g := by
  classical
  let ι := IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k)
  let κ := IsScalarTower.toAlgHom k (Plane k) (FractionRing (Plane k))
  let α : FractionRing S →ₐ[k] RatFunc k := IsFractionRing.liftAlgHom
    (g := ι.comp v) ((RatFunc.algebraMap_injective k).comp hv)
  let β : FractionRing S →ₐ[k] FractionRing (Plane k) := IsFractionRing.liftAlgHom
    (g := κ.comp S.val) ((IsFractionRing.injective (Plane k) _).comp Subtype.val_injective)
  let E := α.fieldRange
  have ha (s : S) : α (algebraMap S (FractionRing S) s) = ι (v s) := by
    exact IsFractionRing.lift_algebraMap (K := FractionRing S) (g := (ι.comp v).toRingHom)
      ((RatFunc.algebraMap_injective k).comp hv) s
  have hb (s : S) : β (algebraMap S (FractionRing S) s) = κ (s : Plane k) := by
    exact IsFractionRing.lift_algebraMap (K := FractionRing S) (g := (κ.comp S.val).toRingHom)
      ((IsFractionRing.injective (Plane k) _).comp Subtype.val_injective) s
  have hmem (s : S) : ι (v s) ∈ E := ⟨_, ha s⟩
  have notC (c : k) : v p ≠ Polynomial.C c := by
    intro he
    exact hnc c (hv (he.trans (v.commutes c).symm))
  have hd : (v p).natDegree ≠ 0 := fun he => notC _ (Polynomial.eq_C_of_natDegree_eq_zero he)
  have hE : E ≠ ⊥ := by
    intro he
    obtain ⟨c, hc⟩ := he ▸ hmem p
    apply notC c
    apply RatFunc.algebraMap_injective k
    exact hc.symm
  have he := RatFunc.Luroth.eq_adjoin_generator (E := E)
  obtain ⟨t, ht⟩ := polynomial_generator _ (RatFunc.Luroth.generator_ne_C hE) (v p) hd (he ▸ hmem p)
  have he' : E = IntermediateField.adjoin k {ι t} := he.trans ht
  have htr : Transcendental k (ι t) := (ι t).transcendental_of_ne_C (by
    rintro ⟨c, hc⟩
    apply hE
    rw [he', hc]
    exact IntermediateField.adjoin_simple_eq_bot_iff.mpr ⟨c, rfl⟩)
  have htm : ι t ∈ E := by rw [he']; exact IntermediateField.mem_adjoin_simple_self k (ι t)
  obtain ⟨u, hu⟩ : ∃ u, α u = ι t := htm
  have repn (s : S) : ∃ f : Polynomial k, algebraMap S (FractionRing S) s = Polynomial.aeval u f := by
    obtain ⟨f, hf⟩ := polynomial_in_generator t htr (v s) (he' ▸ hmem s)
    refine ⟨f, α.injective ?_⟩
    change α _ = α _
    rw [ha, ← Polynomial.aeval_algHom_apply, hu]
    exact hf
  obtain ⟨f, hf⟩ := repn p
  obtain ⟨g, hg⟩ := repn h
  have hfd : f.natDegree ≠ 0 := by
    intro he
    rw [Polynomial.eq_C_of_natDegree_eq_zero he, Polynomial.aeval_C] at hf
    apply hnc (f.coeff 0)
    apply IsFractionRing.injective S (FractionRing S)
    simpa [← IsScalarTower.algebraMap_apply] using hf
  have res (s : S) (q : Polynomial k) (hs : algebraMap S (FractionRing S) s = Polynomial.aeval u q) :
      κ (s : Plane k) = Polynomial.aeval (β u) q := by
    rw [← hb, hs, Polynomial.aeval_algHom_apply]
  have hi : IsIntegral (Plane k) (β u) := by
    apply integral_parameter (β u) f hfd
    rw [← res p f hf]
    exact isIntegral_algebraMap
  obtain ⟨T, hT⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have finish (s : S) (q : Polynomial k) (hs : algebraMap S (FractionRing S) s = Polynomial.aeval u q) :
      (s : Plane k) = Polynomial.aeval T q := by
    apply IsFractionRing.injective (Plane k) (FractionRing (Plane k))
    change κ _ = κ _
    rw [← Polynomial.aeval_algHom_apply, show κ T = β u from hT]
    exact res s q hs
  exact ⟨T, f, g, finish p f hf, finish h g hg⟩

private theorem common_generator (P H : Plane k) (hPH : bracket P H = 0) :
    ∃ (T : Plane k) (f g : Polynomial k),
      P = Polynomial.aeval T f ∧ H = Polynomial.aeval T g := by
  classical
  by_cases hc : ∃ c, P = C c
  · obtain ⟨c, rfl⟩ := hc
    exact ⟨H, Polynomial.C c, Polynomial.X, by simp [algebraMap_eq], by simp⟩
  let D : Derivation k (Plane k) (Plane k) :=
    pderiv 0 P • pderiv 1 - pderiv 1 P • pderiv 0
  have de (F : Plane k) : D F = bracket P F := rfl
  obtain ⟨j, hj⟩ : ∃ j, D (X j) ≠ 0 := by
    by_contra! h
    have hx := h 0
    have hy := h 1
    simp [de, bracket, pderiv_X] at hx hy
    exact hc ⟨_, constant_of_partials P fun i => by fin_cases i <;> assumption⟩
  obtain ⟨φ, hat⟩ := line_embedding D j hj
  let S := Algebra.adjoin k ({P, H} : Set (Plane k))
  have dz : Set.EqOn D (0 : Derivation k (Plane k) (Plane k)) {P, H} := by
    intro F hF
    change bracket P F = 0
    rcases Set.mem_insert_iff.mp hF with hp | hh
    · rw [hp]
      simp [bracket, mul_comm]
    · rw [Set.mem_singleton_iff.mp hh]
      exact hPH
  have hs (s : S) : D (s : Plane k) = 0 := Derivation.eqOn_adjoin dz s.property
  let p : S := ⟨P, Algebra.subset_adjoin (by simp)⟩
  let h : S := ⟨H, Algebra.subset_adjoin (by simp)⟩
  have hinj : Function.Injective (φ.comp S.val) := by
    intro a b he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hat
    · rw [map_sub, hs a, hs b, sub_self]
    · exact (map_sub φ _ _).trans (sub_eq_zero.mpr he)
  exact lift_generator S _ hinj p h (fun c he => hc ⟨c, congrArg Subtype.val he⟩)

end PlanarCentralizer

theorem Conjectures.PlanarJacobian.GeneralBracketCentralizer : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    ∀ P H : A,
      (J P H = 0 ↔ ∃ (T : A) (f g : Polynomial k),
        P = Polynomial.aeval T f ∧ H = Polynomial.aeval T g) ∧
      (∀ Q : A, IsUnit (J P Q) →
        (J P H = 0 ↔ ∃ f : Polynomial k, H = Polynomial.aeval P f))) := by
  intro k _ _ A J P H
  change (PlanarCentralizer.bracket P H = 0 ↔ _) ∧ _
  constructor
  · constructor
    · exact PlanarCentralizer.common_generator P H
    · rintro ⟨T, f, g, rfl, rfl⟩
      exact PlanarCentralizer.common_bracket T f g
  · intro Q hu
    constructor
    · exact PlanarCentralizer.unit_centralizer hu H
    · rintro ⟨f, rfl⟩
      change PlanarCentralizer.bracket P (Polynomial.aeval P f) = 0
      simpa using PlanarCentralizer.common_bracket P Polynomial.X f
