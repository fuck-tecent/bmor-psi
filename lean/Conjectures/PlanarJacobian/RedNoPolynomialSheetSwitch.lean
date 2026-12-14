import Mathlib
import Conjectures.PlanarJacobian.LineBezout
import Conjectures.PlanarJacobian.RedNoPolynomialSheetSwitch.FieldAndSpec

noncomputable section

namespace Conjectures.PlanarJacobian.RedNoPolynomialSheetSwitchAux

open MvPolynomial

/-! ### 1. Polynomial map iteration -/

def compPow {R : Type*} [CommRing R] (S : Fin 2 → Plane R) : ℕ → Fin 2 → Plane R
  | 0 => X
  | n + 1 => fun i => bind₁ (compPow S n) (S i)

lemma map_compPow {R S : Type*} [CommRing R] [CommRing S]
    (ψ : R →+* S) (T : Fin 2 → Plane R) (n : ℕ) (i : Fin 2) :
    map ψ (compPow T n i) = compPow (fun j => map ψ (T j)) n i := by
  induction n generalizing i with
  | zero => simp [compPow]
  | succ n ih =>
    simp only [compPow, map_bind₁]
    exact congrArg (fun f => bind₁ f (map ψ (T i))) (funext fun j => ih j)

lemma compPow_add {R : Type*} [CommRing R] (T : Fin 2 → Plane R) (m n : ℕ) (i : Fin 2) :
    compPow T (m + n) i = bind₁ (compPow T m) (compPow T n i) := by
  induction n generalizing i with
  | zero => simp [compPow]
  | succ n ih =>
    rw [Nat.add_succ]
    change bind₁ (compPow T (m + n)) (T i) = bind₁ (compPow T m) (bind₁ (compPow T n) (T i))
    rw [bind₁_bind₁]
    exact congrArg (fun f => bind₁ f (T i)) (funext fun j => ih j)

lemma compPow_mul {R : Type*} [CommRing R] (T : Fin 2 → Plane R) (m n : ℕ) :
    compPow (compPow T m) n = compPow T (m * n) := by
  induction n with
  | zero => simp [compPow]
  | succ n ih =>
    funext i
    rw [Nat.mul_succ]
    change bind₁ (compPow (compPow T m) n) (compPow T m i) = compPow T (m * n + m) i
    rw [ih, compPow_add]

lemma eval_compPow {R : Type*} [CommRing R] (T : Fin 2 → Plane R) (n : ℕ) (x : Fin 2 → R) :
    (fun i => eval x (compPow T n i)) = (fun y i => eval y (T i))^[n] x := by
  induction n with
  | zero => funext i; simp [compPow]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    funext i
    change aeval x (bind₁ (compPow T n) (T i)) = _
    rw [aeval_bind₁]
    have heq : (fun j => aeval x (compPow T n j)) = (fun y j => eval y (T j))^[n] x := ih
    rw [heq]
    rfl

lemma bind₁_compPow_fix (T F : Fin 2 → Plane ℂ) (hTF : ∀ i, bind₁ T (F i) = F i)
    (n : ℕ) (i : Fin 2) : bind₁ (compPow T n) (F i) = F i := by
  induction n generalizing i with
  | zero => simp [compPow]
  | succ n ih =>
    have h1 : bind₁ (compPow T (n + 1)) (F i) = bind₁ (compPow T n) (bind₁ T (F i)) := by
      rw [bind₁_bind₁]; rfl
    rw [h1, hTF i, ih i]

/-! ### 2. Serre's finite-field fixed-point theorem for prime-order plane automorphisms -/

private abbrev ExpIdx (D : ℕ) :=
  {e : Fin (D + 1) × Fin (D + 1) // e.1.val + e.2.val ≤ D}

private def expOf {D : ℕ} (e : ExpIdx D) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 e.val.1.val + Finsupp.single 1 e.val.2.val

private lemma expOf_zero {D : ℕ} (e : ExpIdx D) : expOf e 0 = e.val.1.val := by
  simp [expOf, show (0 : Fin 2) ≠ 1 by decide]

private lemma expOf_one {D : ℕ} (e : ExpIdx D) : expOf e 1 = e.val.2.val := by
  simp [expOf, show (1 : Fin 2) ≠ 0 by decide]

private lemma expOf_injective (D : ℕ) : Function.Injective (@expOf D) := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    simpa only [expOf_zero] using congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
  · apply Fin.ext
    simpa only [expOf_one] using congrArg (fun d : Fin 2 →₀ ℕ => d 1) h

private lemma finite_prime_order_has_fixed_point (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (g : (Fin 2 → ZMod q) → (Fin 2 → ZMod q))
    (hgp : ∀ x, g^[p] x = x) : ∃ x, g x = x := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have hiter_mul : ∀ (k : ℕ) (x : Fin 2 → ZMod q), g^[p * k] x = x := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, hgp, ih]
  have hiter_mod : ∀ (n : ℕ) (x : Fin 2 → ZMod q), g^[n % p] x = g^[n] x := by
    intro n x
    conv_rhs => rw [← Nat.div_add_mod n p]
    rw [Function.iterate_add_apply, hiter_mul]
  let _ : MulAction (Multiplicative (ZMod p)) (Fin 2 → ZMod q) :=
    { smul := fun k x => g^[(Multiplicative.toAdd k).val] x
      one_smul := fun x => by
        change g^[(0 : ZMod p).val] x = x
        simp
      mul_smul := fun a b x => by
        change g^[(Multiplicative.toAdd a + Multiplicative.toAdd b).val] x =
          g^[(Multiplicative.toAdd a).val] (g^[(Multiplicative.toAdd b).val] x)
        rw [ZMod.val_add, hiter_mod, Function.iterate_add_apply] }
  have hpg : IsPGroup p (Multiplicative (ZMod p)) := by
    intro k
    refine ⟨1, ?_⟩
    rw [pow_one]
    change Multiplicative.ofAdd (p • Multiplicative.toAdd k) = Multiplicative.ofAdd (0 : ZMod p)
    congr 1
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hndvd : ¬ p ∣ Nat.card (Fin 2 → ZMod q) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    intro hdvd
    have hpdvdq : p ∣ q := hp.dvd_of_dvd_pow hdvd
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpdvdq
    omega
  obtain ⟨x, hx⟩ := hpg.nonempty_fixed_point_of_prime_not_dvd_card (Fin 2 → ZMod q) hndvd
  have h1 := hx (Multiplicative.ofAdd (1 : ZMod p))
  change g^[(1 : ZMod p).val] x = x at h1
  have hval1 : (1 : ZMod p).val = 1 := by
    simp [ZMod.val_one]
  rw [hval1, Function.iterate_one] at h1
  exact ⟨x, h1⟩

theorem serre_prime_order_fixed_point (S : Fin 2 → Plane ℂ) (p : ℕ) (hp : p.Prime)
    (hSp : compPow S p = X) : ∃ a : Fin 2 → ℂ, ∀ i, eval a (S i) = a i := by
  classical
  by_contra hnofix
  have hnozero : ∀ x : Fin 2 → ℂ, ¬ (eval x (S 0 - X 0) = 0 ∧ eval x (S 1 - X 1) = 0) := by
    intro x ⟨h0, h1⟩
    apply hnofix
    refine ⟨x, fun i => ?_⟩
    fin_cases i
    · exact sub_eq_zero.mp (by simpa using h0)
    · exact sub_eq_zero.mp (by simpa using h1)
  obtain ⟨U, V, hUV⟩ := (LineBezoutProof.bezout_iff (S 0 - X 0) (S 1 - X 1)).mpr hnozero
  let D : ℕ := max 1 (max (S 0).totalDegree (max (S 1).totalDegree (max U.totalDegree V.totalDegree)))
  let Idx := Fin 4 × ExpIdx D
  let Rℤ := MvPolynomial Idx ℤ
  let univP : Fin 4 → Plane Rℤ := fun k =>
    ∑ e : ExpIdx D, monomial (expOf e) (X (k, e) : Rℤ)
  let Su : Fin 2 → Plane Rℤ := fun i => univP ⟨i.val, by omega⟩
  let Uu : Plane Rℤ := univP 2
  let Vu : Plane Rℤ := univP 3
  let target : Fin 4 → Plane ℂ := ![S 0, S 1, U, V]
  have hdeg_target : ∀ k : Fin 4, (target k).totalDegree ≤ D := by
    intro k
    fin_cases k
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)
    · exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)
  let evalC : Rℤ →+* ℂ :=
    eval₂Hom (Int.castRingHom ℂ) (fun u => (target u.1).coeff (expOf u.2))
  have hmap_univ : ∀ k : Fin 4, map evalC (univP k) = target k := by
    intro k
    ext s
    rw [map_sum, coeff_sum]
    by_cases hs : s 0 + s 1 ≤ D
    · let e₀ : ExpIdx D := ⟨(⟨s 0, by omega⟩, ⟨s 1, by omega⟩), hs⟩
      have he₀ : expOf e₀ = s := by
        ext i; fin_cases i
        · exact expOf_zero e₀
        · exact expOf_one e₀
      rw [Finset.sum_eq_single e₀]
      · rw [map_monomial, coeff_monomial]
        simp only [he₀, ↓reduceIte]
        change eval₂ (Int.castRingHom ℂ) _ (X (k, e₀)) = (target k).coeff s
        rw [eval₂_X, he₀]
      · intro e _ hne
        rw [map_monomial, coeff_monomial, ite_eq_right]
        intro h; exact absurd (expOf_injective D (h.trans he₀.symm)) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · symm
        by_contra hne
        have hle := le_totalDegree (mem_support_iff.mpr hne)
        have hsum : s.sum (fun _ n => n) = s 0 + s 1 := by
          simp [Finsupp.sum_of_support_subset s (Finset.subset_univ s.support)]
        have htd := hdeg_target k
        omega
      · intro e _
        rw [map_monomial, coeff_monomial, ite_eq_right]
        intro heq
        apply hs
        rw [← heq, expOf_zero, expOf_one]
        exact e.2
  have hmap_Su : ∀ i : Fin 2, map evalC (Su i) = S i := by
    intro i; fin_cases i
    · exact hmap_univ 0
    · exact hmap_univ 1
  let eqP : Fin 2 → Plane Rℤ := fun i => compPow Su p i - X i
  let eqB : Plane Rℤ := Uu * (Su 0 - X 0) + Vu * (Su 1 - X 1) - 1
  let E : Set Rℤ :=
    {P | (∃ (i : Fin 2) (s : Fin 2 →₀ ℕ), P = (eqP i).coeff s) ∨
      (∃ s : Fin 2 →₀ ℕ, P = eqB.coeff s)}
  have hC : ∃ φ : Rℤ →+* ℂ, ∀ P ∈ E, φ P = 0 := by
    refine ⟨evalC, fun P hP => ?_⟩
    rcases hP with ⟨i, s, rfl⟩ | ⟨s, rfl⟩
    · rw [← coeff_map]
      have h0 : map evalC (eqP i) = 0 := by
        dsimp only [eqP]
        rw [map_sub, map_compPow, map_X]
        have hfun : (fun j => map evalC (Su j)) = S := funext hmap_Su
        rw [hfun, hSp]
        exact sub_self _
      rw [h0]; simp
    · rw [← coeff_map]
      have h0 : map evalC eqB = 0 := by
        dsimp only [eqB, Uu, Vu]
        rw [map_sub, map_add, map_mul, map_mul, map_sub, map_sub, map_X, map_X, map_one,
          hmap_univ 2, hmap_univ 3, hmap_Su 0, hmap_Su 1]
        change U * (S 0 - X 0) + V * (S 1 - X 1) - 1 = 0
        rw [hUV, sub_self]
      rw [h0]; simp
  obtain ⟨q, hpq, hq_prime, ψ, hψ⟩ := exists_prime_specialization E hC p
  let _ : Fact q.Prime := ⟨hq_prime⟩
  let Sbar : Fin 2 → Plane (ZMod q) := fun i => map ψ (Su i)
  let Ubar : Plane (ZMod q) := map ψ Uu
  let Vbar : Plane (ZMod q) := map ψ Vu
  have hSbar_p : compPow Sbar p = X := by
    funext i
    apply sub_eq_zero.mp
    ext s
    rw [show (0 : Plane (ZMod q)).coeff s = 0 by simp]
    have hmap : compPow Sbar p i - X i = map ψ (eqP i) := by
      dsimp only [eqP, Sbar]
      rw [map_sub, map_compPow, map_X]
    rw [hmap, coeff_map]
    exact hψ _ (Or.inl ⟨i, s, rfl⟩)
  have hUVbar : Ubar * (Sbar 0 - X 0) + Vbar * (Sbar 1 - X 1) = 1 := by
    apply sub_eq_zero.mp
    ext s
    rw [show (0 : Plane (ZMod q)).coeff s = 0 by simp]
    have hmap : Ubar * (Sbar 0 - X 0) + Vbar * (Sbar 1 - X 1) - 1 = map ψ eqB := by
      dsimp only [eqB, Ubar, Vbar, Sbar]
      rw [map_sub, map_add, map_mul, map_mul, map_sub, map_sub, map_X, map_X, map_one]
    rw [hmap, coeff_map]
    exact hψ _ (Or.inr ⟨s, rfl⟩)
  let g : (Fin 2 → ZMod q) → (Fin 2 → ZMod q) := fun x i => eval x (Sbar i)
  have hgp : ∀ x, g^[p] x = x := by
    intro x
    rw [← eval_compPow, hSbar_p]
    funext i; simp
  obtain ⟨x, hx⟩ := finite_prime_order_has_fixed_point p q hp hq_prime hpq g hgp
  have h01 := congrArg (eval x) hUVbar
  have h0 : eval x (Sbar 0 - X 0) = 0 := by
    rw [map_sub, eval_X, show eval x (Sbar 0) = g x 0 from rfl, hx, sub_self]
  have h1 : eval x (Sbar 1 - X 1) = 0 := by
    rw [map_sub, eval_X, show eval x (Sbar 1) = g x 1 from rfl, hx, sub_self]
  rw [map_add, map_mul, map_mul, h0, h1, mul_zero, mul_zero, add_zero, map_one] at h01
  exact zero_ne_one h01

/-! ### 3. Formal jet rigidity at a fixed point -/

private abbrev Iℂ := idealOfVars (Fin 2) ℂ

private lemma maps_I (B : Fin 2 → Plane ℂ) (hb : ∀ i, B i ∈ Iℂ) :
    Iℂ ≤ Iℂ.comap (bind₁ B).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change bind₁ B (X i) ∈ Iℂ
  simpa using hb i

private lemma bind_diff {B₁ B₂ : Fin 2 → Plane ℂ} {n : ℕ}
    (hd : ∀ i, B₁ i - B₂ i ∈ Iℂ ^ n) (P : Plane ℂ) :
    bind₁ B₁ P - bind₁ B₂ P ∈ Iℂ ^ n := by
  let J := Iℂ ^ n
  apply (Ideal.Quotient.eq (I := J)).mp
  let π := Ideal.Quotient.mkₐ ℂ J
  have hh : π.comp (bind₁ B₁) = π.comp (bind₁ B₂) := by
    apply MvPolynomial.algHom_ext
    intro i
    change π (bind₁ B₁ (X i)) = π (bind₁ B₂ (X i))
    rw [bind₁_X_right, bind₁_X_right]
    exact (Ideal.Quotient.eq (I := J)).mpr (hd i)
  exact DFunLike.congr_fun hh P

private lemma quadratic_diff {B₁ B₂ : Fin 2 → Plane ℂ} {n : ℕ}
    (h1 : ∀ i, B₁ i ∈ Iℂ) (h2 : ∀ i, B₂ i ∈ Iℂ) (hd : ∀ i, B₁ i - B₂ i ∈ Iℂ ^ n)
    {P : Plane ℂ} (hp : P ∈ Iℂ ^ 2) :
    bind₁ B₁ P - bind₁ B₂ P ∈ Iℂ ^ (n + 1) := by
  rw [pow_two] at hp
  rw [pow_succ]
  refine Submodule.mul_induction_on hp ?_ ?_
  · intro p hP q hQ
    rw [map_mul, map_mul, show bind₁ B₁ p * bind₁ B₁ q - bind₁ B₂ p * bind₁ B₂ q =
      (bind₁ B₁ p - bind₁ B₂ p) * bind₁ B₁ q + (bind₁ B₁ q - bind₁ B₂ q) * bind₁ B₂ p by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul (bind_diff hd p) (maps_I B₁ h1 hQ))
      (Ideal.mul_mem_mul (bind_diff hd q) (maps_I B₂ h2 hP))
  · intro p q ep eq
    simp only [map_add]
    rw [show bind₁ B₁ p + bind₁ B₁ q - (bind₁ B₂ p + bind₁ B₂ q) =
      (bind₁ B₁ p - bind₁ B₂ p) + (bind₁ B₁ q - bind₁ B₂ q) by ring]
    exact Ideal.add_mem _ ep eq

private lemma normal_mem (P : Plane ℂ) (h₀ : constantCoeff P = 0)
    (h₁ : ∀ j, constantCoeff (pderiv j P) = 0) : P ∈ Iℂ ^ 2 := by
  apply (mem_pow_idealOfVars_iff' ..).mpr
  intro e he
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at he
  have h (j) : P.coeff (Finsupp.single j 1) = 0 := by
    have hz := h₁ j
    change (pderiv j P).coeff 0 = 0 at hz
    simpa [coeff_pderiv] using hz
  have cases : e = 0 ∨ e = Finsupp.single 0 1 ∨ e = Finsupp.single 1 1 := by
    by_cases h0 : e 0 = 0
    · by_cases h1 : e 1 = 0
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right
        have h1' : e 1 = 1 := by omega
        ext i; fin_cases i <;> simp [h0, h1']
    · right; left
      have h0' : e 0 = 1 := by omega
      have h1' : e 1 = 0 := by omega
      ext i; fin_cases i <;> simp [h0', h1']
  rcases cases with rfl | rfl | rfl
  · exact h₀
  · exact h 0
  · exact h 1

private lemma negligible {P : Plane ℂ} {n : ℕ} (hp : P ∈ Iℂ ^ n) (hd : P.totalDegree < n) :
    P = 0 := by
  ext e
  rw [show (0 : Plane ℂ).coeff e = 0 by simp]
  by_contra hz
  have ge := (mem_pow_idealOfVars_iff ..).mp hp e (MvPolynomial.mem_support_iff.mpr hz)
  have le : e.degree ≤ P.totalDegree := le_totalDegree (MvPolynomial.mem_support_iff.mpr hz)
  omega

private lemma finite_order_tangent_id_eq_X (S : Fin 2 → Plane ℂ) (p : ℕ) (hp : 0 < p)
    (hSp : compPow S p = X) (hS2 : ∀ i, S i - X i ∈ Iℂ ^ 2) : S = X := by
  have hXmem : ∀ i : Fin 2, (X i : Plane ℂ) ∈ Iℂ := fun i => Ideal.subset_span ⟨i, rfl⟩
  have hSmem : ∀ i : Fin 2, S i ∈ Iℂ := fun i => by
    have h1 : S i - X i ∈ Iℂ := Ideal.pow_le_self (by decide : 2 ≠ 0) (hS2 i)
    simpa using Ideal.add_mem Iℂ h1 (hXmem i)
  have hpow_mem : ∀ (k : ℕ), 2 ≤ k → ∀ i : Fin 2, S i - X i ∈ Iℂ ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk2 : k < 2
      · have hk1 : k + 1 = 2 := by omega
        rw [hk1]; exact hS2
      · have hih : ∀ i : Fin 2, S i - X i ∈ Iℂ ^ k := ih (by omega)
        let R : Fin 2 → Plane ℂ := fun i => S i - X i
        have hiter : ∀ m : ℕ, ∀ i : Fin 2,
            compPow S m i ∈ Iℂ ∧ compPow S m i - (X i + (m : ℂ) • R i) ∈ Iℂ ^ (k + 1) := by
          intro m
          induction m with
          | zero =>
            intro i
            simp [compPow, hXmem i]
          | succ m ihm =>
            intro i
            have hBm : ∀ j, compPow S m j ∈ Iℂ := fun j => (ihm j).1
            have hBm_X : ∀ j, compPow S m j - X j ∈ Iℂ ^ k := by
              intro j
              have h1 : compPow S m j - (X j + (m : ℂ) • R j) ∈ Iℂ ^ k :=
                Ideal.pow_le_pow_right (Nat.le_succ k) (ihm j).2
              have h2 : (m : ℂ) • R j ∈ Iℂ ^ k := by
                rw [smul_eq_C_mul]
                exact Ideal.mul_mem_left _ _ (hih j)
              have h3 := Ideal.add_mem (Iℂ ^ k) h1 h2
              convert h3 using 1; ring
            have hR_diff : bind₁ (compPow S m) (R i) - R i ∈ Iℂ ^ (k + 1) := by
              have h := quadratic_diff hBm hXmem hBm_X (hS2 i)
              simpa only [R, bind₁_X_left, AlgHom.id_apply] using h
            have hstep : compPow S (m + 1) i = compPow S m i + bind₁ (compPow S m) (R i) := by
              change bind₁ (compPow S m) (S i) = _
              have hSi : S i = X i + R i := by dsimp only [R]; ring
              rw [hSi, map_add, bind₁_X_right]
            refine ⟨?_, ?_⟩
            · rw [hstep]
              exact Ideal.add_mem Iℂ (hBm i) (maps_I (compPow S m) hBm
                (Ideal.pow_le_self (by decide : 2 ≠ 0) (hS2 i)))
            · rw [hstep]
              have hsum := Ideal.add_mem (Iℂ ^ (k + 1)) (ihm i).2 hR_diff
              convert hsum using 1
              rw [Nat.cast_succ, add_smul, one_smul]
              ring
        intro i
        have hp_mem := (hiter p i).2
        rw [hSp] at hp_mem
        have hneg : -((p : ℂ) • R i) ∈ Iℂ ^ (k + 1) := by
          convert hp_mem using 1; ring
        have hp_smul : (p : ℂ) • R i ∈ Iℂ ^ (k + 1) := by
          simpa using (Iℂ ^ (k + 1)).neg_mem hneg
        have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
        have hinv := Ideal.mul_mem_left (Iℂ ^ (k + 1)) (C (p : ℂ)⁻¹) hp_smul
        rw [smul_eq_C_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hp_ne, map_one, one_mul] at hinv
        exact hinv
  funext i
  apply sub_eq_zero.mp
  let k := max 2 ((S i - X i).totalDegree + 1)
  exact negligible (hpow_mem k (le_max_left _ _) i) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))

theorem fixed_point_rigidity (F S : Fin 2 → Plane ℂ)
    (hJ : IsUnit (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1)))
    (hFS : ∀ i, bind₁ S (F i) = F i) (p : ℕ) (hp : 0 < p) (hSp : compPow S p = X)
    (a : Fin 2 → ℂ) (ha : ∀ i, eval a (S i) = a i) : S = X := by
  let τp : Fin 2 → Plane ℂ := fun i => C (a i) + X i
  let τm : Fin 2 → Plane ℂ := fun i => X i - C (a i)
  have hτpm : ∀ i, bind₁ τp (τm i) = X i := fun i => by simp [τp, τm]
  have hτmp : ∀ i, bind₁ τm (τp i) = X i := fun i => by simp [τp, τm]
  let Ft : Fin 2 → Plane ℂ := fun i => bind₁ τp (F i)
  let St : Fin 2 → Plane ℂ := fun i => bind₁ τp (S i) - C (a i)
  have hSt_bind : ∀ P : Plane ℂ, bind₁ St (bind₁ τp P) = bind₁ τp (bind₁ S P) := by
    intro P
    rw [bind₁_bind₁, bind₁_bind₁]
    exact congrArg (fun f => bind₁ f P) (funext fun i => by simp [τp, St])
  have hFtSt : ∀ i, bind₁ St (Ft i) = Ft i := fun i => by
    dsimp only [Ft]
    rw [hSt_bind, hFS i]
  have hSt_compPow : ∀ n i, compPow St n i = bind₁ τp (compPow S n i) - C (a i) := by
    intro n
    induction n with
    | zero => intro i; simp [compPow, τp]
    | succ n ih =>
      intro i
      change bind₁ (compPow St n) (St i) = bind₁ τp (bind₁ (compPow S n) (S i)) - C (a i)
      dsimp only [St]
      rw [map_sub, bind₁_C_right, bind₁_bind₁, bind₁_bind₁]
      exact congrArg (fun P => P - C (a i))
        (congrArg (fun f => bind₁ f (S i)) (funext fun j => by
          dsimp only [τp]
          rw [map_add, bind₁_C_right, bind₁_X_right, ih j, add_sub_cancel]))
  have hSt_p : compPow St p = X := by
    funext i
    rw [hSt_compPow p i, hSp]
    simp [τp]
  have hSt0 : ∀ i, constantCoeff (St i) = 0 := by
    intro i
    dsimp only [St]
    rw [map_sub, constantCoeff_C]
    have hev : constantCoeff (bind₁ τp (S i)) = eval a (S i) := by
      rw [← eval_zero]
      change aeval (0 : Fin 2 → ℂ) (bind₁ τp (S i)) = aeval a (S i)
      rw [aeval_bind₁]
      congr 2; funext j; simp [τp]
    rw [hev, ha i, sub_self]
  have hτp_pd : ∀ i j : Fin 2, pderiv j (τp i) = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [τp, pderiv_X]
  have hJ_Ft : IsUnit (pderiv 0 (Ft 0) * pderiv 1 (Ft 1) - pderiv 1 (Ft 0) * pderiv 0 (Ft 1)) := by
    have hpd : ∀ i j : Fin 2, pderiv j (Ft i) = bind₁ τp (pderiv j (F i)) := by
      intro i j
      dsimp only [Ft]
      rw [gi_chain]
      fin_cases j <;> simp [hτp_pd]
    simpa only [hpd, ← map_mul, ← map_sub] using hJ.map (bind₁ τp)
  have hdet0 : constantCoeff (pderiv 0 (Ft 0)) * constantCoeff (pderiv 1 (Ft 1)) -
      constantCoeff (pderiv 1 (Ft 0)) * constantCoeff (pderiv 0 (Ft 1)) ≠ 0 := by
    simpa only [map_sub, map_mul] using (hJ_Ft.map constantCoeff).ne_zero
  have hSt_lin : ∀ i j : Fin 2, constantCoeff (pderiv j (St i)) = if i = j then 1 else 0 := by
    have hcc : ∀ i j : Fin 2,
        constantCoeff (pderiv j (St 0)) * constantCoeff (pderiv 0 (Ft i)) +
          constantCoeff (pderiv j (St 1)) * constantCoeff (pderiv 1 (Ft i)) =
          constantCoeff (pderiv j (Ft i)) := by
      intro i j
      have h := congrArg (fun P => constantCoeff (pderiv j P)) (hFtSt i)
      rw [gi_chain] at h
      have hbind0 : ∀ P : Plane ℂ, constantCoeff (bind₁ St P) = constantCoeff P := by
        intro P
        rw [← eval_zero]
        change aeval (0 : Fin 2 → ℂ) (bind₁ St P) = aeval (0 : Fin 2 → ℂ) P
        rw [aeval_bind₁]
        congr 2; funext k
        change eval (0 : Fin 2 → ℂ) (St k) = 0
        rw [eval_zero, hSt0 k]
      simpa only [map_add, map_mul, hbind0] using h
    let d := constantCoeff (pderiv 0 (Ft 0)) * constantCoeff (pderiv 1 (Ft 1)) -
      constantCoeff (pderiv 1 (Ft 0)) * constantCoeff (pderiv 0 (Ft 1))
    intro i j
    fin_cases i <;> fin_cases j
    · have h0 := hcc 0 0; have h1 := hcc 1 0
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp ?_).resolve_right hdet0
      change (constantCoeff (pderiv 0 (St 0)) - 1) * d = 0
      dsimp only [d]
      linear_combination constantCoeff (pderiv 1 (Ft 1)) * h0 - constantCoeff (pderiv 1 (Ft 0)) * h1
    · have h0 := hcc 0 1; have h1 := hcc 1 1
      apply (mul_eq_zero.mp ?_).resolve_right hdet0
      change constantCoeff (pderiv 1 (St 0)) * d = 0
      dsimp only [d]
      linear_combination constantCoeff (pderiv 1 (Ft 1)) * h0 - constantCoeff (pderiv 1 (Ft 0)) * h1
    · have h0 := hcc 0 0; have h1 := hcc 1 0
      apply (mul_eq_zero.mp ?_).resolve_right hdet0
      change constantCoeff (pderiv 0 (St 1)) * d = 0
      dsimp only [d]
      linear_combination constantCoeff (pderiv 0 (Ft 0)) * h1 - constantCoeff (pderiv 0 (Ft 1)) * h0
    · have h0 := hcc 0 1; have h1 := hcc 1 1
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp ?_).resolve_right hdet0
      change (constantCoeff (pderiv 1 (St 1)) - 1) * d = 0
      dsimp only [d]
      linear_combination constantCoeff (pderiv 0 (Ft 0)) * h1 - constantCoeff (pderiv 0 (Ft 1)) * h0
  have hSt2 : ∀ i, St i - X i ∈ Iℂ ^ 2 := by
    intro i
    apply normal_mem
    · simp [hSt0 i]
    · intro j
      rw [map_sub, pderiv_X, map_sub, hSt_lin i j]
      fin_cases i <;> fin_cases j <;> simp
  have hSt_eq : St = X := finite_order_tangent_id_eq_X St p hp hSt_p hSt2
  funext i
  have hi : bind₁ τp (S i) = C (a i) + X i := by
    have h := congrFun hSt_eq i
    dsimp only [St] at h
    exact sub_eq_iff_eq_add'.mp h
  have hback := congrArg (bind₁ τm) hi
  rw [bind₁_bind₁] at hback
  have hcomp : (fun j => bind₁ τm (τp j)) = X := funext hτmp
  rw [hcomp, bind₁_X_left] at hback
  simpa [τm] using hback

/-! ### 4. Finite-order reduction and sheet-switch rigidity -/

theorem sheet_switch_eq_id (F : Fin 2 → Plane ℂ)
    (hJ : IsUnit (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1)))
    (T : Fin 2 → Plane ℂ) (hTF : ∀ i, bind₁ T (F i) = F i) : T = X := by
  classical
  let A := Plane ℂ
  let L := FractionRing A
  let K := IntermediateField.adjoin ℂ (Set.range (fun i : Fin 2 => algebraMap A L (F i)))
  have hinjF : Function.Injective (bind₁ F) := gi_injective F hJ
  have _ : FiniteDimensional K L := finiteDimensional_imageField F hinjF
  -- Show IsUnit (J T), hence bind₁ T is injective
  have hJT : IsUnit (pderiv 0 (T 0) * pderiv 1 (T 1) - pderiv 1 (T 0) * pderiv 0 (T 1)) := by
    obtain ⟨c, hc_unit, hJF_eq⟩ := (isUnit_iff_eq_C_of_isReduced).mp hJ
    have hch : pderiv 0 (bind₁ T (F 0)) * pderiv 1 (bind₁ T (F 1)) -
        pderiv 1 (bind₁ T (F 0)) * pderiv 0 (bind₁ T (F 1)) =
        (pderiv 0 (T 0) * pderiv 1 (T 1) - pderiv 1 (T 0) * pderiv 0 (T 1)) *
          bind₁ T (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1)) := by
      simp only [gi_chain, map_sub, map_mul]
      ring
    rw [hTF 0, hTF 1, hJF_eq, bind₁_C_right] at hch
    have h1 : (pderiv 0 (T 0) * pderiv 1 (T 1) - pderiv 1 (T 0) * pderiv 0 (T 1)) = 1 := by
      apply mul_right_cancel₀ (show (C c : A) ≠ 0 from (hc_unit.map C).ne_zero)
      rw [one_mul, ← hch]
    rw [h1]; exact isUnit_one
  have hinjT : Function.Injective (bind₁ T) := gi_injective T hJT
  have hlift_inj : Function.Injective ((algebraMap A L).comp (bind₁ T).toRingHom) :=
    (IsFractionRing.injective A L).comp hinjT
  let τ : L →+* L := IsFractionRing.lift hlift_inj
  have hτ_alg : ∀ p : A, τ (algebraMap A L p) = algebraMap A L (bind₁ T p) := fun p =>
    IsLocalization.lift_eq _ p
  have hτ_fixK : ∀ z : K, τ z.1 = z.1 := by
    let Fix : IntermediateField ℂ L :=
      { carrier := {z : L | τ z = z}
        mul_mem' := fun {x y} hx hy => by
          change τ (x * y) = x * y; rw [map_mul, hx, hy], add_mem' := fun {x y} hx hy => by
          change τ (x + y) = x + y; rw [map_add, hx, hy]
        algebraMap_mem' := fun c => by
          change τ (algebraMap A L (C c)) = algebraMap A L (C c)
          rw [hτ_alg, bind₁_C_right]
        inv_mem' := fun {x} hx => by
          change τ x⁻¹ = x⁻¹; rw [map_inv₀, hx] }
    have hK_le : K ≤ Fix := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      change τ (algebraMap A L (F i)) = algebraMap A L (F i)
      rw [hτ_alg, hTF i]
    exact fun z => hK_le z.2
  let σ_hom : L →ₐ[K] L :=
    { τ with commutes' := fun z => hτ_fixK z }
  have hσ_bij : Function.Bijective σ_hom :=
    ⟨σ_hom.toRingHom.injective,
      (LinearMap.injective_iff_surjective (f := σ_hom.toLinearMap)).mp σ_hom.toRingHom.injective⟩
  let σ : L ≃ₐ[K] L := AlgEquiv.ofBijective σ_hom hσ_bij
  have hσ_apply : ∀ z : L, σ z = τ z := fun _ => rfl
  have hσ_pow : ∀ (n : ℕ) (i : Fin 2),
      (σ ^ n) (algebraMap A L (X i)) = algebraMap A L (compPow T n i) := by
    intro n
    induction n with
    | zero => intro i; simp [compPow]
    | succ n ih =>
      intro i
      rw [pow_succ, AlgEquiv.mul_apply, hσ_apply]
      have hcomp_alg : ∀ p : A, (σ ^ n) (algebraMap A L p) = algebraMap A L (bind₁ (compPow T n) p) := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C c =>
          have hc : algebraMap A L (C c) = algebraMap K L (algebraMap ℂ K c) := rfl
          rw [hc, AlgEquiv.commutes, bind₁_C_right]
          rfl
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p j hp => simp only [map_mul, bind₁_X_right, hp, ih j]
      rw [hτ_alg, bind₁_X_right, hcomp_alg]
      rfl
  by_contra hne
  let _ : Fintype (L ≃ₐ[K] L) := AlgEquiv.fintype K L
  have hfin_ord : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  let m : ℕ := orderOf σ
  have hm_pos : 0 < m := hfin_ord.orderOf_pos
  have hσ_m : σ ^ m = 1 := pow_orderOf_eq_one σ
  have hσ_ne1 : σ ≠ 1 := by
    intro h1
    apply hne
    funext i
    have hi : algebraMap A L (T i) = algebraMap A L (X i) := by
      have h := congrArg (fun e : L ≃ₐ[K] L => e (algebraMap A L (X i))) h1
      rw [AlgEquiv.one_apply, hσ_apply, hτ_alg, bind₁_X_right] at h
      exact h
    exact IsFractionRing.injective A L hi
  have hm_ge2 : 2 ≤ m := by
    have hm1 : m ≠ 1 := fun h1 => hσ_ne1 (by simpa [h1] using hσ_m)
    omega
  let p : ℕ := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpm : p ∣ m := Nat.minFac_dvd m
  let k : ℕ := m / p
  have hkp : k * p = m := Nat.div_mul_cancel hpm
  have hk_pos : 0 < k := by
    have hle : p ≤ m := Nat.le_of_dvd hm_pos hpm
    exact Nat.div_pos hle hp.pos
  have hk_lt : k < m := Nat.div_lt_self hm_pos hp.one_lt
  let S : Fin 2 → Plane ℂ := compPow T k
  have hSF : ∀ i, bind₁ S (F i) = F i := bind₁_compPow_fix T F hTF k
  have hSp : compPow S p = X := by
    rw [show S = compPow T k from rfl, compPow_mul, hkp]
    funext i
    apply IsFractionRing.injective A L
    rw [← hσ_pow m i, hσ_m, AlgEquiv.one_apply]
  obtain ⟨a, ha⟩ := serre_prime_order_fixed_point S p hp hSp
  have hSX : S = X := fixed_point_rigidity F S hJ hSF p hp.pos hSp a ha
  have hσk_eq1 : σ ^ k = 1 := by
    ext z
    obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    rw [map_div₀, AlgEquiv.one_apply]
    have hfixA : ∀ q : A, (σ ^ k) (algebraMap A L q) = algebraMap A L q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c =>
        have hc : algebraMap A L (C c) = algebraMap K L (algebraMap ℂ K c) := rfl
        rw [hc, AlgEquiv.commutes]
      | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | mul_X p₁ j h₁ =>
        rw [map_mul, map_mul, h₁, hσ_pow k j, show compPow T k j = S j from rfl, hSX]
    rw [hfixA u, hfixA v]
  have hle : m ≤ k := orderOf_le_of_pow_eq_one hk_pos hσk_eq1
  omega

end Conjectures.PlanarJacobian.RedNoPolynomialSheetSwitchAux

open Conjectures.PlanarJacobian.RedNoPolynomialSheetSwitchAux in
theorem Conjectures.PlanarJacobian.RedNoPolynomialSheetSwitch : (by
  classical
  exact
    let k := ℂ
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    let Ev := fun (F : Fin 2 → A) (a : Fin 2 → k) (i : Fin 2) => MvPolynomial.eval a (F i)
    ∀ F : Fin 2 → A, IsUnit (J (F 0) (F 1)) → ¬ Inv F →
    (∃ a b : Fin 2 → k, a ≠ b ∧ Ev F a = Ev F b) ∧
    ∀ T : Fin 2 → A, (∀ i, MvPolynomial.bind₁ T (F i) = F i) → T = X) := by
  classical
  dsimp only
  intro F hJ hni
  exact ⟨exists_collision_of_not_inv F hJ hni, fun T hTF => sheet_switch_eq_id F hJ T hTF⟩
