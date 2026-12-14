import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Derivation.Lie

namespace HCIReverse
open MvPolynomial Function

-- Slice and surjectivity arguments adapted from GaloisCase by zhupengshao-star.

private theorem w2NoetherianInj {R : Type*} [CommRing R] [IsNoetherianRing R]
    (f : R →+* R) (hs : Surjective f) : Injective f := by
  let it : ℕ → R →+* R := Nat.rec (RingHom.id R) (fun _ g => f.comp g)
  have his (n : ℕ) : Surjective (it n) := by
    induction n with
    | zero => exact surjective_id
    | succ n h => exact hs.comp h
  let chain : ℕ →o Ideal R := ⟨fun n => RingHom.ker (it n), monotone_nat_of_le_succ (by
    intro n x hx
    change f (it n x) = 0
    rw [show it n x = 0 from hx, map_zero])⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) chain
  apply (RingHom.injective_iff_ker_eq_bot f).mpr
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨y, hy⟩ := his n x
  have h1 : y ∈ chain (n+1) := by change f (it n y) = 0; rw [hy]; exact hx
  rw [← hn (n+1) (by omega)] at h1
  change x = 0
  rw [← hy]
  exact h1

private theorem w2GalSurj {k : Type*} [Field k] (F : Fin 2 → MvPolynomial (Fin 2) k)
    (hc : ∀ i, X i ∈ Algebra.adjoin k (Set.range F)) :
    ∃ G : Fin 2 → MvPolynomial (Fin 2) k,
      (fun i => bind₁ F (G i)) = X ∧ (fun i => bind₁ G (F i)) = X := by
  classical
  have hr : (bind₁ F).range = ⊤ := by
    rw [← aeval_eq_bind₁, aeval_range, eq_top_iff, ← adjoin_range_X]
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact hc i
  have hs : Surjective (bind₁ F) := fun x => show x ∈ (bind₁ F).range from (by rw [hr]; trivial)
  have hi := w2NoetherianInj (bind₁ F).toRingHom hs
  choose G hG using fun i : Fin 2 => hs (X i)
  refine ⟨G, funext hG, ?_⟩
  funext i
  apply hi
  change bind₁ F (bind₁ G (F i)) = bind₁ F (X i)
  rw [bind₁_bind₁, funext hG, bind₁_X_left, AlgHom.id_apply, bind₁_X_right]

private theorem gsl_mem_of_iterate_zero {k A : Type*} [Field k] [CharZero k] [CommRing A]
    [Algebra k A] (D : Derivation k A A) (t : A) (ht : D t = 1)
    (S : Subalgebra k A) (htS : t ∈ S) (hker : ∀ a : A, D a = 0 → a ∈ S)
    {n : ℕ} {z : A} (hz : D^[n] z = 0) : z ∈ S := by
  have hsm (r : k) (n : ℕ) (x : A) : D^[n] (r • x) = r • D^[n] x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, D.map_smul, ih, Function.iterate_succ_apply]
  have hp (n : ℕ) : D^[n] (t ^ n) = (n.factorial : k) • (1 : A) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply, D.leibniz_pow, ht]
      simp only [Nat.add_one_sub_one, smul_eq_mul, mul_one, nsmul_eq_mul]
      rw [show ((n.succ : ℕ) : A) * t^n = ((n.succ : ℕ) : k) • t^n by
        simp [Algebra.smul_def], hsm, ih, smul_smul, Nat.factorial_succ, Nat.cast_mul]
  have hm (c : A) (hc : D c = 0) (n : ℕ) (x : A) :
      D^[n] (c * x) = c * D^[n] x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, D.leibniz, hc, smul_zero, add_zero,
        smul_eq_mul, ih, Function.iterate_succ_apply]
  have hs (n : ℕ) (x y : A) : D^[n] (x - y) = D^[n] x - D^[n] y := by
    induction n generalizing x y with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, map_sub, ih,
        Function.iterate_succ_apply, Function.iterate_succ_apply]
  induction n generalizing z with
  | zero =>
    change z = 0 at hz
    exact hz ▸ S.zero_mem
  | succ n ih =>
    let c := D^[n] z
    have hc : D c = 0 := by simpa only [Function.iterate_succ_apply'] using hz
    let y := (n.factorial : k)⁻¹ • (c * t^n)
    have hy : y ∈ S := S.smul_mem (S.mul_mem (hker c hc) (S.pow_mem htS n)) _
    have hfact : (n.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hdy : D^[n] y = c := by
      dsimp only [y]
      rw [hsm, hm c hc, hp]
      rw [mul_smul_comm, smul_smul, inv_mul_cancel₀ hfact, one_smul, mul_one]
    have hzy : D^[n] (z-y) = 0 := by rw [hs, hdy]; exact sub_self _
    simpa only [sub_add_cancel] using S.add_mem (ih hzy) hy

private noncomputable def w2_deriv_restrict {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) (T : Subalgebra k A) (hT : ∀ x ∈ T, D x ∈ T) :
    Derivation k T T where
  toFun x := ⟨D x, hT _ x.2⟩
  map_add' x y := Subtype.ext (map_add D x.val y.val)
  map_smul' r x := Subtype.ext (D.map_smul r x.val)
  map_one_eq_zero' := Subtype.ext D.map_one_eq_zero
  leibniz' x y := Subtype.ext (D.leibniz x.val y.val)

private theorem double_slice {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    (R : Subalgebra k A) (D E : Derivation k A A) (hc : Function.Commute D E)
    (s t : A) (hs : s ∈ R) (ht : t ∈ R)
    (hDs : D s = 1) (hDt : D t = 0) (hEt : E t = 1)
    (hker : ∀ x, D x = 0 → E x = 0 → x ∈ R)
    (hE : ∀ x, D x = 0 → ∃ n : ℕ, E^[n] x = 0)
    {x : A} {n : ℕ} (hn : D^[n] x = 0) : x ∈ R := by
  let T : Subalgebra k A := {
    __ := D.toLinearMap.ker.toAddSubmonoid
    mul_mem' := by
      intro x y hx hy
      change D x = 0 at hx
      change D y = 0 at hy
      change D (x * y) = 0
      rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
    algebraMap_mem' := fun c => D.map_algebraMap c
  }
  have stable (x : A) (hx : x ∈ T) : E x ∈ T := by
    change D (E x) = 0
    rw [hc.eq, show D x = 0 from hx, map_zero]
  let d := w2_deriv_restrict E T stable
  have hiter (n : ℕ) (x : T) : ((d^[n] x : T) : A) = E^[n] (x : A) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]; rfl
  have hT (x : A) (hx : D x = 0) : x ∈ R := by
    let z : T := ⟨x,hx⟩
    let u : T := ⟨t,hDt⟩
    let R' := R.comap T.val
    obtain ⟨n,hn⟩ := hE x hx
    have hz : d^[n] z = 0 := Subtype.ext ((hiter n z).trans hn)
    exact gsl_mem_of_iterate_zero d u (Subtype.ext hEt) R' ht
      (fun a ha => hker a a.2 (congrArg Subtype.val ha)) hz
  exact gsl_mem_of_iterate_zero D s hDs R hs hT hn

theorem inverse_of_slices {k : Type*} [Field k] [CharZero k]
    (P Q : MvPolynomial (Fin 2) k)
    (D E : Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k))
    (hc : Function.Commute D E)
    (hDQ : D Q = 1) (hDP : D P = 0) (hEP : E P = 1)
    (hConst : ∀ x, D x = 0 → E x = 0 → x = C (x.coeff 0))
    (hE : ∀ x, D x = 0 → ∃ n : ℕ, E^[n] x = 0)
    (hD : ∀ i : Fin 2, ∃ n : ℕ, D^[n] (X i) = 0) :
    ∃ G : Fin 2 → MvPolynomial (Fin 2) k,
      (fun i => bind₁ ![P,Q] (G i)) = X ∧ (fun i => bind₁ G (![P,Q] i)) = X := by
  classical
  let R := Algebra.adjoin k (Set.range (![P,Q] : Fin 2 → MvPolynomial (Fin 2) k))
  have hP : P ∈ R := Algebra.subset_adjoin ⟨0,rfl⟩
  have hQ : Q ∈ R := Algebra.subset_adjoin ⟨1,rfl⟩
  apply w2GalSurj
  intro i
  obtain ⟨n, hn⟩ := hD i
  apply double_slice R D E hc Q P hQ hP hDQ hDP hEP _ hE hn
  intro x hx hy
  rw [hConst x hx hy]
  exact R.algebraMap_mem _

theorem iterate_rescale {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) (f : A → A) (c : k) (hf : ∀ x, D x = c • f x)
    (n : ℕ) (x : A) : D^[n] x = c ^ n • f^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, D.map_smul, hf, smul_smul, pow_succ,
      Function.iterate_succ_apply']

end HCIReverse

namespace HCIKernel

-- Dual derivations and the degree estimate follow Conjectures.PlanarJacobian.GaloisCase.
open MvPolynomial
abbrev A (k : Type*) [Field k] := MvPolynomial (Fin 2) k
variable {k : Type*} [Field k] (P Q : A k)

noncomputable abbrev jac := pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

noncomputable def d₀ (h : IsUnit (jac P Q)) : Derivation k (A k) (A k) :=
  (↑h.unit⁻¹ : A k) • (pderiv 1 Q • pderiv 0 - pderiv 0 Q • pderiv 1)
noncomputable def d₁ (h : IsUnit (jac P Q)) : Derivation k (A k) (A k) :=
  (↑h.unit⁻¹ : A k) • (pderiv 0 P • pderiv 1 - pderiv 1 P • pderiv 0)

theorem d₀_apply (h : IsUnit (jac P Q)) (x : A k) :
    d₀ P Q h x = (↑h.unit⁻¹ : A k) * (pderiv 1 Q * pderiv 0 x - pderiv 0 Q * pderiv 1 x) := rfl
theorem d₁_apply (h : IsUnit (jac P Q)) (x : A k) :
    d₁ P Q h x = (↑h.unit⁻¹ : A k) * (pderiv 0 P * pderiv 1 x - pderiv 1 P * pderiv 0 x) := rfl

theorem d_values (h : IsUnit (jac P Q)) :
    d₀ P Q h P = 1 ∧ d₀ P Q h Q = 0 ∧ d₁ P Q h P = 0 ∧ d₁ P Q h Q = 1 := by
  have hmul : (↑h.unit⁻¹ : A k) * jac P Q = 1 := by
    conv_lhs => rhs; rw [← h.unit_spec]
    exact h.unit.inv_mul
  simp only [d₀_apply, d₁_apply]
  dsimp only [jac] at hmul
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination hmul
  · ring
  · ring
  · linear_combination hmul

theorem const_of_d [CharZero k] (h : IsUnit (jac P Q)) (p : A k)
    (h0 : d₀ P Q h p = 0) (h1 : d₁ P Q h p = 0) : p = C (p.coeff 0) := by
  have hz (i : Fin 2) : pderiv i p = 0 := by
    rw [d₀_apply] at h0
    rw [d₁_apply] at h1
    have e0 := (mul_eq_zero.mp h0).resolve_left h.unit⁻¹.ne_zero
    have e1 := (mul_eq_zero.mp h1).resolve_left h.unit⁻¹.ne_zero
    suffices hv : jac P Q * pderiv i p = 0 from (mul_eq_zero.mp hv).resolve_left h.ne_zero
    fin_cases i
    · change jac P Q * pderiv 0 p = 0
      dsimp only [jac]
      linear_combination pderiv 0 P * e0 + pderiv 0 Q * e1
    · change jac P Q * pderiv 1 p = 0
      dsimp only [jac]
      linear_combination pderiv 1 P * e0 + pderiv 1 Q * e1
  classical
  ext s
  by_cases hs : s = 0
  · simp [hs]
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hs
    change s i ≠ 0 at hi
    have hc := coeff_pderiv (i := i) p (s - Finsupp.single i 1)
    rw [hz, Finsupp.sub_add_single_one_cancel hi] at hc
    change (0 : k) = _ at hc
    have aux (t : ℕ) : (t : k) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)
    simp [coeff_C, (mul_eq_zero.mp hc.symm).resolve_right (aux _), Ne.symm hs]

theorem eq_zero_of_kills (h : IsUnit (jac P Q)) (d : Derivation k (A k) (A k))
    (hp : d P = 0) (hq : d Q = 0) : d = 0 := by
  classical
  have eqD : d = d (X 0) • pderiv 0 + d (X 1) • pderiv 1 := by
    apply MvPolynomial.derivation_ext
    intro i
    change d (X i) = d (X 0) * pderiv 0 (X i) + d (X 1) * pderiv 1 (X i)
    fin_cases i <;> simp [pderiv_X]
  have eval (x : A k) : d x = d (X 0) * pderiv 0 x + d (X 1) * pderiv 1 x :=
    congrArg (fun e : Derivation k (A k) (A k) => e x) eqD
  rw [eval P] at hp
  rw [eval Q] at hq
  apply MvPolynomial.derivation_ext
  intro i
  change d (X i) = 0
  suffices hv : jac P Q * d (X i) = 0 from (mul_eq_zero.mp hv).resolve_left h.ne_zero
  fin_cases i
  · change jac P Q * d (X 0) = 0
    dsimp only [jac]
    linear_combination pderiv 1 Q * hp - pderiv 1 P * hq
  · change jac P Q * d (X 1) = 0
    dsimp only [jac]
    linear_combination pderiv 0 P * hq - pderiv 0 Q * hp

theorem commute_d (h : IsUnit (jac P Q)) : Function.Commute (d₀ P Q h) (d₁ P Q h) := by
  obtain ⟨e00,e01,e10,e11⟩ := d_values P Q h
  have hb : ⁅d₀ P Q h, d₁ P Q h⁆ = 0 := by
    apply eq_zero_of_kills P Q h
    · simp [Derivation.commutator_apply, e00, e10]
    · simp [Derivation.commutator_apply, e01, e11]
  intro x
  exact sub_eq_zero.mp (congrArg (fun e : Derivation k (A k) (A k) => e x) hb)

private theorem drop {k : Type*} [Field k] {p : MvPolynomial (Fin 2) k} {i : Fin 2} (hn : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have hb (s : Fin 2 →₀ ℕ) (hs : s ∈ (pderiv i p).support) : s.degree < p.totalDegree := by
    rw [mem_support_iff, coeff_pderiv] at hs
    have h := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hs))
    change (s + Finsupp.single i 1).degree ≤ p.totalDegree at h
    simp only [map_add, Finsupp.degree_single] at h
    omega
  obtain ⟨s, hs⟩ := support_nonempty.mpr hn
  exact (Finset.sup_lt_iff (Nat.zero_lt_of_lt (hb s hs))).mpr hb

theorem kernel_nil (h : IsUnit (jac P Q)) (R : A k) (hr : d₁ P Q h R = 0) :
    ∃ n : ℕ, ((d₀ P Q h)^[n]) R = 0 := by
  classical
  induction R using (measure (fun p : A k => p.totalDegree)).wf.induction with
  | h R ih =>
    by_cases hS : d₀ P Q h R = 0
    · exact ⟨1, by simpa using hS⟩
    have hmul : (↑h.unit⁻¹ : A k) * jac P Q = 1 := by
      conv_lhs => rhs; rw [← h.unit_spec]
      exact h.unit.inv_mul
    dsimp only [jac] at hmul
    have decomp (i : Fin 2) :
        pderiv i R = pderiv i P * d₀ P Q h R + pderiv i Q * d₁ P Q h R := by
      fin_cases i
      · change pderiv 0 R = pderiv 0 P * d₀ P Q h R + pderiv 0 Q * d₁ P Q h R
        simp only [d₀_apply, d₁_apply]
        linear_combination -(pderiv 0 R) * hmul
      · change pderiv 1 R = pderiv 1 P * d₀ P Q h R + pderiv 1 Q * d₁ P Q h R
        simp only [d₀_apply, d₁_apply]
        linear_combination -(pderiv 1 R) * hmul
    have ex : ∃ i : Fin 2, pderiv i R ≠ 0 := by
      by_contra! hz
      exact hS (by simp [d₀_apply, hz])
    obtain ⟨i, hi⟩ := ex
    have hdiv : d₀ P Q h R ∣ pderiv i R := by
      refine ⟨pderiv i P, ?_⟩
      rw [decomp i, hr]
      ring
    have hlt := lt_of_le_of_lt (totalDegree_le_of_dvd_of_isDomain hdiv hi) (drop hi)
    have hnext : d₁ P Q h (d₀ P Q h R) = 0 := by
      rw [← commute_d P Q h R, hr, map_zero]
    obtain ⟨n, hn⟩ := ih _ hlt hnext
    exact ⟨n+1, by simpa only [Function.iterate_succ_apply] using hn⟩

end HCIKernel

namespace HCIReverse
open MvPolynomial HCIKernel

theorem inverse_of_test {k : Type*} [Field k] [CharZero k]
    (P Q : A k) (hu : IsUnit (jac P Q))
    (test : ∀ i : Fin 2, ∃ n : ℕ, (jac P)^[n] (X i) = 0) :
    ∃ G : Fin 2 → A k,
      (fun i => bind₁ ![P,Q] (G i)) = X ∧ (fun i => bind₁ G (![P,Q] i)) = X := by
  obtain ⟨hEP, _, hDP, hDQ⟩ := d_values P Q hu
  apply inverse_of_slices P Q (d₁ P Q hu) (d₀ P Q hu) (commute_d P Q hu).symm
    hDQ hDP hEP (fun x hx hy => const_of_d P Q hu x hy hx) (kernel_nil P Q hu)
  obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hu.unit⁻¹.isUnit
  have hs (x : A k) : d₁ P Q hu x = c • jac P x := by
    rw [d₁_apply, hc, Algebra.smul_def]
    rfl
  intro i
  obtain ⟨n, hn⟩ := test i
  exact ⟨n, by rw [iterate_rescale _ _ c hs, hn, smul_zero]⟩

end HCIReverse


namespace HCIForward

open MvPolynomial
private abbrev A (k : Type*) [Field k] := MvPolynomial (Fin 2) k
variable {k : Type*} [Field k] [CharZero k]

noncomputable def jac (P Q : A k) : A k :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

private theorem coeff_iter (f : A k) (i : Fin 2) (r : ℕ) (e : Fin 2 →₀ ℕ) :
    (((pderiv i)^[r] f).coeff e ≠ 0) ↔
      f.coeff (e + Finsupp.single i r) ≠ 0 := by
  classical
  induction r generalizing e with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', coeff_pderiv]
    have hn : (e i : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (e i)
    rw [mul_ne_zero_iff, and_iff_left hn, ih]
    simp [add_assoc, ← Finsupp.single_add, Nat.add_comm 1 r]

private theorem deriv_sharp (f : A k) (hf : f ≠ 0) (i : Fin 2) :
    (pderiv i)^[f.degreeOf i + 1] f = 0 ∧
      (pderiv i)^[f.degreeOf i] f ≠ 0 := by
  classical
  constructor
  · ext e
    change _ = 0
    by_contra h
    have hmem := MvPolynomial.mem_support_iff.mpr ((coeff_iter f i _ e).mp h)
    have hle := monomial_le_degreeOf i hmem
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
    omega
  · obtain ⟨e,he,hr⟩ := f.support.exists_mem_eq_sup (by simpa using hf)
      (fun e => e i)
    rw [← degreeOf_eq_sup] at hr
    have hle : Finsupp.single i (f.degreeOf i) ≤ e := by
      intro j
      by_cases h : j = i
      · subst j
        simp [hr]
      · simp [Finsupp.single_eq_of_ne h]
    let s := e - Finsupp.single i (f.degreeOf i)
    have hc : (((pderiv i)^[f.degreeOf i] f).coeff s) ≠ 0 := by
      apply (coeff_iter ..).mpr
      simpa [s, tsub_add_cancel_of_le hle] using MvPolynomial.mem_support_iff.mp he
    intro hz
    exact hc (by simp [hz])

omit [CharZero k] in
private theorem chain (F : Fin 2 → A k) (p : A k) (i : Fin 2) :
    pderiv i (bind₁ F p) =
      pderiv i (F 0) * bind₁ F (pderiv 0 p) +
      pderiv i (F 1) * bind₁ F (pderiv 1 p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp => fin_cases j <;> simp [hp] <;> ring

omit [CharZero k] in
private theorem conjugate (P Q f : A k) :
    jac P (bind₁ ![P,Q] f) = jac P Q * bind₁ ![P,Q] (pderiv 1 f) := by
  simp only [jac, chain, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem sharp (P Q : A k) (G : Fin 2 → A k) (hu : IsUnit (jac P Q))
    (hFG : (fun i => bind₁ ![P,Q] (G i)) = X)
    (hGF : (fun i => bind₁ G (![P,Q] i)) = X) (i : Fin 2) :
    (jac P)^[degreeOf 1 (G i)+1] (X i) = 0 ∧
      (jac P)^[degreeOf 1 (G i)] (X i) ≠ 0 := by
  obtain ⟨c,hc,hj⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  have fg : bind₁ ![P,Q] (G i) = X i := congrFun hFG i
  have hn : G i ≠ 0 := by
    intro h
    exact X_ne_zero i (R := k) (by simpa [h] using fg.symm)
  have inj (f : A k) (hf : bind₁ ![P,Q] f = 0) : f = 0 := by
    have he := congrArg (bind₁ G) hf
    rwa [bind₁_bind₁, hGF, bind₁_X_left, AlgHom.id_apply, map_zero] at he
  have iter (r : ℕ) : (jac P)^[r] (X i) =
      C (c^r) * bind₁ ![P,Q] ((pderiv 1)^[r] (G i)) := by
    induction r with
    | zero => simpa using fg.symm
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      rw [show ∀ a : k, ∀ g : A k, jac P (C a * g) = C a * jac P g from
        fun a g => by simp only [jac, pderiv_C_mul]; ring, conjugate, hj]
      rw [pow_succ, map_mul]
      ring
  have sharpD := deriv_sharp (G i) hn 1
  constructor
  · rw [iter, sharpD.1, map_zero, mul_zero]
  · rw [iter]
    exact mul_ne_zero (by simp [hc.ne_zero]) (fun h => sharpD.2 (inj _ h))

end HCIForward

namespace HCIDegree
noncomputable section
open MvPolynomial
variable {k : Type*} [Field k]
private abbrev A (k : Type*) [Field k] := MvPolynomial (Fin 2) k

private def axis (j : Fin 2) (w : Fin 2 → k) : A k →ₐ[k] Polynomial k :=
  aeval fun i => if i = j then Polynomial.X else Polynomial.C (w i)

private def splitVar (j : Fin 2) (p : A k) :=
  optionEquivLeft k {b // b ≠ j} (rename (Equiv.optionSubtypeNe j).symm p)

private theorem axis_map (j : Fin 2) (w : Fin 2 → k) (p : A k) :
    axis j w p = (splitVar j p).map (eval fun t => w t.val) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [axis,splitVar]
  | add p q hp hq => simp_all [splitVar]
  | mul_X p i hp =>
    simp only [splitVar, map_mul, Polynomial.map_mul] at hp ⊢
    rw [hp]
    congr 1
    by_cases h : i=j
    · subst i
      simp [axis]
    · simp [axis,h,Equiv.optionSubtypeNe_symm_of_ne h]

private theorem axis_bound (j : Fin 2) (w : Fin 2 → k) (p : A k) :
    (axis j w p).natDegree ≤ degreeOf j p := by
  rw [axis_map,degreeOf_eq_natDegree]
  exact Polynomial.natDegree_map_le

private theorem axis_select [Infinite k] (j : Fin 2) (p : A k) :
    ∃ w : Fin 2 → k, (axis j w p).natDegree = degreeOf j p := by
  by_cases hz : splitVar j p = 0
  · refine ⟨0,?_⟩
    rw [axis_map,degreeOf_eq_natDegree]
    change ((splitVar j p).map _).natDegree = (splitVar j p).natDegree
    simp [hz]
  have hex : ∃ f : {b // b ≠ j} → k, eval f (splitVar j p).leadingCoeff ≠ 0 := by
    by_contra! hc
    apply hz
    apply Polynomial.leadingCoeff_eq_zero.mp
    apply MvPolynomial.funext
    simpa using hc
  obtain ⟨f,hf⟩ := hex
  let w (i : Fin 2) : k := if h : i=j then 0 else f ⟨i,h⟩
  refine ⟨w,?_⟩
  rw [axis_map,degreeOf_eq_natDegree]
  apply Polynomial.natDegree_map_of_leadingCoeff_ne_zero
  have he : (fun t : {b // b ≠ j} => w t.val) = f := by
    funext t
    simp [w,t.property]
  simpa only [he] using hf

private theorem axis_eval (j : Fin 2) (w : Fin 2 → k) (p : A k) :
    (axis j w p).eval (w j) = eval w p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [axis]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    by_cases h : i=j
    · subst i
      simp [axis] at hp ⊢
      simp [hp]
    · simp [axis,h] at hp ⊢
      simp [hp]

private theorem all_indices (i j a : Fin 2) (hne : i ≠ j) : a=i ∨ a=j := by
  fin_cases i <;> fin_cases j <;> fin_cases a <;> simp_all

-- The quotient dimension argument follows FiniteInverseTest by zhupengshao-star.
private theorem quotient_bound (g s : Polynomial k) (hs : s ≠ 0)
    (x : AdjoinRoot g) (ann : Polynomial.aeval x s = 0)
    (p : Polynomial k) (gen : Polynomial.aeval x p = AdjoinRoot.root g) :
    g.natDegree ≤ s.natDegree := by
  classical
  let f := AdjoinRoot.liftAlgHom s (Algebra.ofId k (AdjoinRoot g)) x ann
  have hr : AdjoinRoot.root g ∈ f.range := ⟨AdjoinRoot.mk s p,gen⟩
  have ht : f.range = ⊤ := top_unique (by
    rw [← AdjoinRoot.adjoinRoot_eq_top]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hr))
  let _ : Module.Finite k (AdjoinRoot s) := Module.Finite.of_basis (AdjoinRoot.powerBasisAux hs)
  have h := LinearMap.finrank_le_finrank_of_surjective (f := f.toLinearMap)
    (show Function.Surjective f from fun y => show y ∈ f.range from
      ht.symm ▸ (show y ∈ (⊤ : Subalgebra k (AdjoinRoot g)) from trivial))
  rw [← finrank_quotient_span_eq_natDegree (f := g), ← finrank_quotient_span_eq_natDegree (f := s)]
  exact h

private theorem cross_le [Infinite k] (F G : Fin 2 → A k)
    (gf : ∀ a, bind₁ G (F a) = X a)
    (i j u v : Fin 2) (hij : i ≠ j) (huv : u ≠ v) :
    degreeOf v (G i) ≤ degreeOf j (F u) := by
  classical
  obtain ⟨b, hb⟩ := axis_select v (G i)
  have ex : ∃ a : Fin 2 → k, eval a (F u) ≠ b u := by
    by_contra! h
    have he : F u = C (b u) := MvPolynomial.funext (by simpa using h)
    have hx := gf u
    rw [he,bind₁_C_right] at hx
    have contra := congrArg (degreeOf u) hx
    simp at contra
  obtain ⟨a,ha⟩ := ex
  let g := axis v b (G i) - Polynomial.C (a i)
  let s := axis j a (F u) - Polynomial.C (b u)
  have hs : s ≠ 0 := by
    intro hz
    have h := congrArg (Polynomial.eval (a j)) (sub_eq_zero.mp hz)
    exact ha (by simpa [axis_eval] using h)
  let x := AdjoinRoot.mk g (axis v b (G j))
  have eqhom : (Polynomial.aeval x).comp (axis j a) =
      ((AdjoinRoot.mkₐ g).comp (axis v b)).comp (bind₁ G) := by
    apply MvPolynomial.algHom_ext
    intro t
    change Polynomial.aeval x (axis j a (X t)) = AdjoinRoot.mk g (axis v b (bind₁ G (X t)))
    rw [bind₁_X_right]
    rcases all_indices i j t hij with ht | ht
    · subst t
      have zz := AdjoinRoot.mk_self (f := g)
      change AdjoinRoot.mk g (axis v b (G i) - Polynomial.C (a i)) = 0 at zz
      rw [map_sub, sub_eq_zero] at zz
      simpa [axis,hij,AdjoinRoot.algebraMap_eq] using zz.symm
    · subst t
      simp [axis,x]
  have img (t : Fin 2) : Polynomial.aeval x (axis j a (F t)) =
      AdjoinRoot.mk g (if t=v then Polynomial.X else Polynomial.C (b t)) := by
    have h := DFunLike.congr_fun eqhom (F t)
    simpa only [AlgHom.comp_apply,gf,axis,aeval_X,AdjoinRoot.coe_mkₐ] using h
  have ann : Polynomial.aeval x s = 0 := by
    simp [s,img,huv,AdjoinRoot.algebraMap_eq]
  have gen : Polynomial.aeval x (axis j a (F v)) = AdjoinRoot.root g := by
    simpa using img v
  have h := quotient_bound g s hs x ann _ gen
  rw [show g.natDegree = degreeOf v (G i) by simpa [g] using hb,
    show s.natDegree = (axis j a (F u)).natDegree from Polynomial.natDegree_sub_C] at h
  exact h.trans (axis_bound ..)

theorem degree_eq [Infinite k] (F G : Fin 2 → A k)
    (fg : ∀ i, bind₁ F (G i)=X i) (gf : ∀ i, bind₁ G (F i)=X i)
    (i j : Fin 2) (hij : i ≠ j) : degreeOf 1 (G i) = degreeOf j (F 0) :=
  le_antisymm (cross_le F G gf i j 0 1 hij (by decide))
    (cross_le G F fg 0 1 i j (by decide) hij)

end
end HCIDegree

theorem Conjectures.PlanarJacobian.HamiltonianCoordinateIterateTest : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    ∀ P Q : A, IsUnit (J P Q) →
    let D : A → A := J P
    let m := MvPolynomial.degreeOf 1 P
    let n := MvPolynomial.degreeOf 0 P
    (Inv ![P, Q] ↔ (D^[m+1]) (X 0) = 0 ∧ (D^[n+1]) (X 1) = 0) ∧
      (Inv ![P, Q] → (D^[m]) (X 0) ≠ 0 ∧ (D^[n]) (X 1) ≠ 0)) := by
  classical
  intro k _ _ A X J Inv P Q hu D m n
  have both (h : Inv ![P,Q]) :
      ((D^[m+1]) (X 0) = 0 ∧ (D^[n+1]) (X 1) = 0) ∧
        ((D^[m]) (X 0) ≠ 0 ∧ (D^[n]) (X 1) ≠ 0) := by
    obtain ⟨G, fg, gf⟩ := h
    have deg := HCIDegree.degree_eq (![P,Q]) G (congrFun fg) (congrFun gf)
    have hm : MvPolynomial.degreeOf 1 (G 0) = m := deg 0 1 (by decide)
    have hn : MvPolynomial.degreeOf 1 (G 1) = n := deg 1 0 (by decide)
    have a := HCIForward.sharp P Q G hu fg gf 0
    have b := HCIForward.sharp P Q G hu fg gf 1
    rw [hm] at a
    rw [hn] at b
    exact ⟨⟨a.1, b.1⟩, a.2, b.2⟩
  refine ⟨⟨fun h => (both h).1, ?_⟩, fun h => (both h).2⟩
  rintro ⟨h₀,h₁⟩
  apply HCIReverse.inverse_of_test P Q hu
  intro i
  fin_cases i
  · exact ⟨m+1, h₀⟩
  · exact ⟨n+1, h₁⟩
