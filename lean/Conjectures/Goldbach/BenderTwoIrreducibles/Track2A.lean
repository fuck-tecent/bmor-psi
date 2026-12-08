import Conjectures.Goldbach.BenderTwoIrreducibles.Core

open scoped BigOperators

namespace BenderTrack2

open BenderCore Polynomial

/-! ### Section 1: Characteristic, Root Factorization, Hensel Lift, and Resultant Degree Bounds -/

lemma p2_natCast_ne_zero {R : Type*} [AddGroupWithOne R] {q : ℕ} [CharP R q]
    {m : ℕ} (hm0 : 0 < m) (hmq : m < q) : (m : R) ≠ 0 := by
  rw [ne_eq, CharP.cast_eq_zero_iff R q m]
  intro hdvd
  exact not_le_of_gt hmq (Nat.le_of_dvd hm0 hdvd)

lemma p2_map_eval {A B : Type*} [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) (P : Polynomial A) (a : A) :
    φ (P.eval a) = (P.map φ).eval (φ a) := by
  rw [eval_map, ← eval₂_id, hom_eval₂, RingHom.comp_id]

lemma p2_ringHom_map_ne_zero {F₁ F₂ : Type*} [DivisionRing F₁] [Semiring F₂] [Nontrivial F₂]
    (j : F₁ →+* F₂) {x : F₁} (hx : x ≠ 0) : j x ≠ 0 :=
  fun h => hx (j.injective (h.trans j.map_zero.symm))

lemma p2_eval₂RingHom_apply {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : S) (P : Polynomial R) :
    (Polynomial.eval₂RingHom f x) P = P.eval₂ f x := rfl

lemma p2_evalRingHom_apply {R : Type*} [CommSemiring R]
    (x : R) (P : Polynomial R) :
    (Polynomial.evalRingHom x) P = P.eval x := rfl

lemma p2_eval_finset_sum {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (x : R) :
    (Finset.sum s f).eval x = Finset.sum s (fun i => (f i).eval x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih => rw [Finset.sum_insert has, eval_add, ih, Finset.sum_insert has]

lemma p2_perm_apply_swap {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) (a b x : α) :
    σ (Equiv.swap a b x) = Equiv.swap (σ a) (σ b) (σ x) := by
  by_cases hxa : x = a
  · subst hxa; simp
  · by_cases hxb : x = b
    · subst hxb; simp
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb,
          Equiv.swap_apply_of_ne_of_ne (fun h => hxa (σ.injective h))
            (fun h => hxb (σ.injective h))]

lemma p2_perm_apply_inv_self {α : Type*} (σ : Equiv.Perm α) (x : α) :
    σ (σ⁻¹ x) = x := by
  change (σ * σ⁻¹) x = x
  rw [mul_inv_cancel]
  rfl

lemma p2_list_prod_fin {M : Type*} [CommMonoid M] (L : List M) :
    L.prod = Finset.prod Finset.univ (fun i : Fin L.length => L.get i) := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    rw [List.prod_cons, ih]
    symm
    exact Fin.prod_univ_succ (fun i : Fin (tl.length + 1) => (hd :: tl).get i)

/-- Any nonzero polynomial of degree `m` over an algebraically closed field factors as
`C P.leadingCoeff * ∏ i : Fin m, (X - C (r i))` (allowing repeated roots). -/
lemma p2_splits_tuple {K : Type*} [Field K] [IsAlgClosed K]
    (P : Polynomial K) (_hP0 : P ≠ 0) {m : ℕ} (hdeg : P.natDegree = m) :
    ∃ r : Fin m → K,
      P = C P.leadingCoeff * Finset.prod Finset.univ (fun i : Fin m => X - C (r i)) := by
  classical
  have hsp : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = m := by rw [← hdeg, hsp.natDegree_eq_card_roots]
  let L := P.roots.toList
  have hL : L.length = m := by simp [L, hcard]
  refine ⟨fun i => L.get (i.cast hL.symm), ?_⟩
  conv_lhs => rw [hsp.eq_prod_roots]
  congr 1
  have hpm : (P.roots.map (fun a => X - C a)).prod = (L.map (fun a => X - C a)).prod := by
    have hcoe : (↑L : Multiset K) = P.roots := Multiset.coe_toList P.roots
    rw [← hcoe, Multiset.map_coe, Multiset.prod_coe]
  rw [hpm, p2_list_prod_fin (L.map (fun a => X - C a))]
  refine Finset.prod_bij (fun (i : Fin (L.map (fun a => X - C a)).length) _ =>
      Fin.cast (by simp [hL]) i)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun i _ => ?_)
  · intro a _ b _ hab
    exact Fin.cast_injective _ hab
  · intro b _
    exact ⟨Fin.cast (by simp [hL]) b, Finset.mem_univ _, by simp⟩
  · simp

/-- Over an algebraically closed field, if `P ≠ 0` shares no root with `Q`, then `IsCoprime P Q`. -/
lemma p2_isCoprime_of_no_common_root {K : Type*} [Field K] [IsAlgClosed K]
    {P Q : Polynomial K} (hP0 : P ≠ 0) (hno : ∀ x : K, P.eval x = 0 → Q.eval x ≠ 0) :
    IsCoprime P Q := by
  obtain ⟨r, hr⟩ := p2_splits_tuple P hP0 rfl
  rw [hr]
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have hcop_c : IsCoprime (C P.leadingCoeff) Q :=
    ⟨C P.leadingCoeff⁻¹, 0, by rw [← C_mul, inv_mul_cancel₀ hlc, C_1, zero_mul, add_zero]⟩
  refine hcop_c.mul_left ?_
  refine IsCoprime.prod_left fun i _ => ?_
  have hPi : P.eval (r i) = 0 := by
    rw [hr, eval_mul, eval_C, eval_prod,
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
  have hQi : Q.eval (r i) ≠ 0 := hno (r i) hPi
  refine ⟨- C (Q.eval (r i))⁻¹ * (Q /ₘ (X - C (r i))), C (Q.eval (r i))⁻¹, ?_⟩
  have hdiv := modByMonic_add_div Q (X - C (r i))
  rw [modByMonic_X_sub_C_eq_C_eval] at hdiv
  calc
    - C (Q.eval (r i))⁻¹ * (Q /ₘ (X - C (r i))) * (X - C (r i)) + C (Q.eval (r i))⁻¹ * Q
        = C (Q.eval (r i))⁻¹ * (Q - (X - C (r i)) * (Q /ₘ (X - C (r i)))) := by ring
    _ = C (Q.eval (r i))⁻¹ * C (Q.eval (r i)) := by
          congr 1
          calc
            Q - (X - C (r i)) * (Q /ₘ (X - C (r i)))
                = (C (Q.eval (r i)) + (X - C (r i)) * (Q /ₘ (X - C (r i)))) -
                    (X - C (r i)) * (Q /ₘ (X - C (r i))) := by rw [hdiv]
            _ = C (Q.eval (r i)) := by ring
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hQi, C_1]

lemma p2_separable_of_no_double_root {K : Type*} [Field K] [IsAlgClosed K]
    {P : Polynomial K} (hP0 : P ≠ 0) (hno : ∀ x : K, P.eval x = 0 → P.derivative.eval x ≠ 0) :
    P.Separable :=
  p2_isCoprime_of_no_common_root hP0 hno

/-- If `C c * ∏ i : Fin m, (X - C (r i))` is separable, then `r` is injective. -/
lemma p2_injective_of_separable_prod {F : Type*} [Field F] {m : ℕ}
    {c : F} {r : Fin m → F}
    (hsep : (C c * Finset.prod Finset.univ (fun i : Fin m => X - C (r i))).Separable) :
    Function.Injective r := by
  classical
  intro i₁ i₂ hri
  by_contra hne
  let Q : Polynomial F :=
    Finset.prod ((Finset.univ.erase i₁).erase i₂) (fun i : Fin m => X - C (r i))
  have hmem₁ : i₁ ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i₁
  have hmem₂ : i₂ ∈ (Finset.univ : Finset (Fin m)).erase i₁ :=
    Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ i₂⟩
  have hprod : Finset.prod Finset.univ (fun i : Fin m => X - C (r i)) =
      (X - C (r i₁)) * ((X - C (r i₂)) * Q) := by
    rw [← Finset.mul_prod_erase Finset.univ _ hmem₁,
        ← Finset.mul_prod_erase (Finset.univ.erase i₁) _ hmem₂]
  have hPeq : C c * Finset.prod Finset.univ (fun i : Fin m => X - C (r i)) =
      (X - C (r i₁)) * ((X - C (r i₁)) * (C c * Q)) := by
    rw [hprod, hri]
    ring
  have hev0 : (C c * Finset.prod Finset.univ (fun i : Fin m => X - C (r i))).eval (r i₁) = 0 := by
    rw [hPeq]
    simp
  have hder0 :
      (C c * Finset.prod Finset.univ (fun i : Fin m => X - C (r i))).derivative.eval (r i₁) = 0 := by
    rw [hPeq, derivative_mul, derivative_mul]
    simp
  rcases hsep with ⟨a, b, hab⟩
  have h1 : (1 : F) = 0 := by
    have := congr_arg (Polynomial.eval (r i₁)) hab
    rw [eval_add, eval_mul, hev0, mul_zero, zero_add, eval_mul, hder0, mul_zero, eval_one] at this
    exact this.symm
  exact one_ne_zero h1

lemma p2_derivative_prod_eval_ne_zero {F : Type*} [Field F] {m : ℕ}
    {r : Fin m → F} (hinj : Function.Injective r) (i₀ : Fin m) :
    (Finset.prod Finset.univ (fun i : Fin m => X - C (r i))).derivative.eval (r i₀) ≠ 0 := by
  classical
  have hprod : Finset.prod Finset.univ (fun i : Fin m => X - C (r i)) =
      (X - C (r i₀)) * Finset.prod (Finset.univ.erase i₀) (fun i => X - C (r i)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
  rw [hprod, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
    eval_prod]
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  rw [sub_ne_zero]
  exact fun h => (Finset.mem_erase.mp hj).1 (hinj h.symm)

/-- Conversely, if `c ≠ 0` and `r : Fin m → F` is injective, then
`C c * ∏ i : Fin m, (X - C (r i))` is separable. -/
lemma p2_separable_of_injective_prod {F : Type*} [Field F] {m : ℕ}
    {c : F} (hc : c ≠ 0) {r : Fin m → F} (hinj : Function.Injective r) :
    (C c * Finset.prod Finset.univ (fun i : Fin m => X - C (r i))).Separable := by
  rw [← separable_map (algebraMap F (AlgebraicClosure F))]
  let c' : AlgebraicClosure F := algebraMap F (AlgebraicClosure F) c
  let r' : Fin m → AlgebraicClosure F := fun i => algebraMap F (AlgebraicClosure F) (r i)
  have hc' : c' ≠ 0 := p2_ringHom_map_ne_zero (algebraMap F (AlgebraicClosure F)) hc
  have hinj' : Function.Injective r' := (algebraMap F (AlgebraicClosure F)).injective.comp hinj
  have hmap : (C c * Finset.prod Finset.univ (fun i : Fin m => X - C (r i))).map
      (algebraMap F (AlgebraicClosure F)) =
      C c' * Finset.prod Finset.univ (fun i : Fin m => X - C (r' i)) := by
    simp [c', r', Polynomial.map_prod]
  rw [hmap]
  have hne0 : C c' * Finset.prod Finset.univ (fun i : Fin m => X - C (r' i)) ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hc')
      (monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)).ne_zero
  refine p2_separable_of_no_double_root hne0 fun x hx => ?_
  rw [eval_mul, eval_C, mul_eq_zero, eval_prod, Finset.prod_eq_zero_iff] at hx
  rcases hx.resolve_left hc' with ⟨i₀, _, hi₀⟩
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi₀
  subst hi₀
  rw [derivative_C_mul, eval_mul, eval_C]
  exact mul_ne_zero hc' (p2_derivative_prod_eval_ne_zero hinj' i₀)

lemma p2_separable_distinct_roots {K : Type*} [Field K] [IsAlgClosed K]
    (P : Polynomial K) (hP0 : P ≠ 0) {m : ℕ} (hdeg : P.natDegree = m) (hsep : P.Separable) :
    ∃ r : Fin m → K,
      Function.Injective r ∧
      P = C P.leadingCoeff * Finset.prod Finset.univ (fun i : Fin m => X - C (r i)) ∧
      (∀ i : Fin m, P.eval (r i) = 0 ∧ P.derivative.eval (r i) ≠ 0) := by
  obtain ⟨r, hr⟩ := p2_splits_tuple P hP0 hdeg
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have hsep' : (C P.leadingCoeff * Finset.prod Finset.univ (fun i => X - C (r i))).Separable :=
    hr ▸ hsep
  have hinj : Function.Injective r := p2_injective_of_separable_prod hsep'
  refine ⟨r, hinj, hr, fun i => ⟨?_, ?_⟩⟩
  · rw [hr, eval_mul, eval_C, eval_prod,
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
  · rw [hr, derivative_C_mul, eval_mul, eval_C]
    exact mul_ne_zero hlc (p2_derivative_prod_eval_ne_zero hinj i)

/-- `C a * X ^ m + C b` (`a ≠ 0`, `b ≠ 0`, `1 ≤ m`, `(m : K) ≠ 0`) has `m` distinct nonzero roots
in `K`, each a simple root. -/
lemma p2_distinct_roots_ax_pow_add_b {K : Type*} [Field K] [IsAlgClosed K]
    {m : ℕ} (hm : 1 ≤ m) (hmK : (m : K) ≠ 0) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ r : Fin m → K,
      Function.Injective r ∧
      (∀ i : Fin m, r i ≠ 0 ∧ a * (r i) ^ m + b = 0 ∧
        ((C a * X ^ m + C b).derivative).eval (r i) ≠ 0) := by
  let P : Polynomial K := C a * X ^ m + C b
  have hdeg1 : (C a * X ^ m).natDegree = m := natDegree_C_mul_X_pow m a ha
  have hdeg : P.natDegree = m := by
    dsimp only [P]
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact hdeg1
    · rw [hdeg1, natDegree_C]
      omega
  have hP0 : P ≠ 0 := by
    intro h0
    have : P.natDegree = 0 := by simp [h0]
    omega
  have hder : P.derivative = C (a * (m : K)) * X ^ (m - 1) := by
    dsimp only [P]
    rw [derivative_add, derivative_C, add_zero, derivative_C_mul, derivative_X_pow,
        ← mul_assoc, ← C_mul]
  have hno : ∀ x : K, P.eval x = 0 → P.derivative.eval x ≠ 0 := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      have hm0 : m ≠ 0 := by omega
      simp [P, zero_pow hm0, hb] at hx
    rw [hder, eval_mul, eval_C, eval_pow, eval_X]
    exact mul_ne_zero (mul_ne_zero ha hmK) (pow_ne_zero _ hx0)
  obtain ⟨r, hinj, _, hr⟩ :=
    p2_separable_distinct_roots P hP0 hdeg (p2_separable_of_no_double_root hP0 hno)
  refine ⟨r, hinj, fun i => ?_⟩
  have hev := (hr i).1
  have hder_ne := (hr i).2
  have hri0 : r i ≠ 0 := by
    intro h0
    have hm0 : m ≠ 0 := by omega
    rw [h0] at hev
    simp [P, zero_pow hm0, hb] at hev
  have heq : a * (r i) ^ m + b = 0 := by
    simpa [P] using hev
  exact ⟨hri0, heq, hder_ne⟩

/-! #### Hensel Root Lifting over `PowerSeries K` (Blueprint 1c) -/

noncomputable def p2_henselCoeff {K : Type*} [Field K]
    (Q : Polynomial (PowerSeries K)) (y₀ : K) : ℕ → K
  | 0 => y₀
  | m + 1 =>
      let d' := ((Q.map (PowerSeries.constantCoeff : PowerSeries K →+* K)).derivative).eval y₀
      let Sm : PowerSeries K :=
        ∑ i : Fin (m + 1),
          PowerSeries.C (p2_henselCoeff Q y₀ i.1) * (PowerSeries.X : PowerSeries K) ^ i.1
      (- d'⁻¹ * (PowerSeries.coeff (m + 1)) (Q.eval Sm))

lemma p2_hensel_powerSeries {K : Type*} [Field K]
    (Q : Polynomial (PowerSeries K)) (y₀ : K)
    (h0 : (Q.map (PowerSeries.constantCoeff : PowerSeries K →+* K)).eval y₀ = 0)
    (hd : ((Q.map (PowerSeries.constantCoeff : PowerSeries K →+* K)).derivative).eval y₀ ≠ 0) :
    ∃ Y : PowerSeries K, PowerSeries.constantCoeff Y = y₀ ∧ Q.eval Y = 0 := by
  let c := p2_henselCoeff Q y₀
  let S : ℕ → PowerSeries K := fun m =>
    ∑ i : Fin (m + 1), PowerSeries.C (c i.1) * (PowerSeries.X : PowerSeries K) ^ i.1
  let d' := ((Q.map (PowerSeries.constantCoeff : PowerSeries K →+* K)).derivative).eval y₀
  have hd' : d' ≠ 0 := hd
  have hS0 : S 0 = PowerSeries.C y₀ := by
    simp [S, c, p2_henselCoeff]
  have hS_succ : ∀ m : ℕ,
      S (m + 1) = S m + PowerSeries.C (c (m + 1)) * (PowerSeries.X : PowerSeries K) ^ (m + 1) := by
    intro m
    simp only [S]
    exact Fin.sum_univ_castSucc _
  have hS_const : ∀ m : ℕ, PowerSeries.constantCoeff (S m) = y₀ := by
    intro m
    induction m with
    | zero => simp [hS0]
    | succ m ih =>
      rw [hS_succ m, map_add, map_mul, map_pow, PowerSeries.constantCoeff_X,
          zero_pow (Nat.succ_ne_zero m), mul_zero, add_zero, ih]
  have hS_der_const : ∀ m : ℕ, PowerSeries.constantCoeff (Q.derivative.eval (S m)) = d' := by
    intro m
    rw [p2_map_eval (PowerSeries.constantCoeff : PowerSeries K →+* K), hS_const m,
        ← Polynomial.derivative_map]
  have hS_eval : ∀ m : ℕ, ∀ j ≤ m, (PowerSeries.coeff j) (Q.eval (S m)) = 0 := by
    intro m
    induction m with
    | zero =>
      intro j hj
      have hj0 : j = 0 := Nat.le_zero.mp hj
      subst hj0
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hS0,
          p2_map_eval (PowerSeries.constantCoeff : PowerSeries K →+* K),
          PowerSeries.constantCoeff_C]
      exact h0
    | succ m ih =>
      intro j hj
      obtain ⟨rem, hrem⟩ := exists_mul_sq_add_linear_part_eq_eval_add Q (S m)
        (PowerSeries.C (c (m + 1)) * (PowerSeries.X : PowerSeries K) ^ (m + 1))
      rw [hS_succ m, ← hrem]
      have hsq :
          rem * (PowerSeries.C (c (m + 1)) * (PowerSeries.X : PowerSeries K) ^ (m + 1)) ^ 2 =
          (rem * PowerSeries.C (c (m + 1)) ^ 2) *
            (PowerSeries.X : PowerSeries K) ^ (2 * (m + 1)) := by
        rw [mul_pow, ← pow_mul, mul_comm 2 (m + 1)]
        ring
      have hlin :
          Q.derivative.eval (S m) *
            (PowerSeries.C (c (m + 1)) * (PowerSeries.X : PowerSeries K) ^ (m + 1)) =
          (Q.derivative.eval (S m) * PowerSeries.C (c (m + 1))) *
            (PowerSeries.X : PowerSeries K) ^ (m + 1) := by
        ring
      rw [hsq, hlin, map_add, map_add]
      have h1 : (PowerSeries.coeff j)
          ((rem * PowerSeries.C (c (m + 1)) ^ 2) *
            (PowerSeries.X : PowerSeries K) ^ (2 * (m + 1))) = 0 := by
        rw [PowerSeries.coeff_mul_X_pow', if_neg (by omega)]
      rw [h1, zero_add]
      rcases lt_or_eq_of_le hj with hlt | rfl
      · have h2 : (PowerSeries.coeff j)
            ((Q.derivative.eval (S m) * PowerSeries.C (c (m + 1))) *
              (PowerSeries.X : PowerSeries K) ^ (m + 1)) = 0 := by
          rw [PowerSeries.coeff_mul_X_pow', if_neg (by omega)]
        rw [h2, zero_add]
        exact ih j (Nat.lt_succ_iff.mp hlt)
      · rw [PowerSeries.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self,
            PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hS_der_const m,
            PowerSeries.constantCoeff_C]
        have hc_def : c (m + 1) = - d'⁻¹ * (PowerSeries.coeff (m + 1)) (Q.eval (S m)) := by
          simp only [c, p2_henselCoeff, S, d']
        rw [hc_def]
        calc
          d' * (- d'⁻¹ * (PowerSeries.coeff (m + 1)) (Q.eval (S m))) +
              (PowerSeries.coeff (m + 1)) (Q.eval (S m))
              = - (d' * d'⁻¹) * (PowerSeries.coeff (m + 1)) (Q.eval (S m)) +
                  (PowerSeries.coeff (m + 1)) (Q.eval (S m)) := by ring
          _ = 0 := by rw [mul_inv_cancel₀ hd']; ring
  let Y : PowerSeries K := PowerSeries.mk c
  refine ⟨Y, ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    simp [c, p2_henselCoeff]
  · ext m
    rw [map_zero]
    have hdvd : (PowerSeries.X : PowerSeries K) ^ (m + 1) ∣ Y - S m := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro j hj
      rw [map_sub, PowerSeries.coeff_mk]
      simp only [S, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro b _ hb
        rw [if_neg (fun h => hb (Fin.ext h.symm)), mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    rcases hdvd with ⟨Um, hUm⟩
    have hYeq : Y = S m + Um * (PowerSeries.X : PowerSeries K) ^ (m + 1) := by
      calc
        Y = S m + (Y - S m) := by ring
        _ = S m + Um * (PowerSeries.X : PowerSeries K) ^ (m + 1) := by
              rw [hUm, mul_comm]
    obtain ⟨rem, hrem⟩ := exists_mul_sq_add_linear_part_eq_eval_add Q (S m)
      (Um * (PowerSeries.X : PowerSeries K) ^ (m + 1))
    rw [hYeq, ← hrem]
    have hsq : rem * (Um * (PowerSeries.X : PowerSeries K) ^ (m + 1)) ^ 2 =
        (rem * Um ^ 2) * (PowerSeries.X : PowerSeries K) ^ (2 * (m + 1)) := by
      rw [mul_pow, ← pow_mul, mul_comm 2 (m + 1)]
      ring
    have hlin : Q.derivative.eval (S m) * (Um * (PowerSeries.X : PowerSeries K) ^ (m + 1)) =
        (Q.derivative.eval (S m) * Um) * (PowerSeries.X : PowerSeries K) ^ (m + 1) := by
      ring
    rw [hsq, hlin, map_add, map_add,
        PowerSeries.coeff_mul_X_pow', if_neg (by omega),
        PowerSeries.coeff_mul_X_pow', if_neg (by omega),
        zero_add, zero_add]
    exact hS_eval m m le_rfl

/-! #### Resultant / Determinant Degree Bounds (Blueprint 1b) -/

lemma p2_finset_sum_coeff {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (k : ℕ) :
    (Finset.sum s f).coeff k = Finset.sum s (fun i => (f i).coeff k) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, coeff_add, ih, Finset.sum_insert has]

lemma p2_zsmul_coeff {R : Type*} [CommRing R] (z : ℤ) (P : Polynomial R) (k : ℕ) :
    (z • P).coeff k = z • (P.coeff k) := by
  have hz : z • P = C (z : R) * P := by simp [zsmul_eq_mul]
  rw [hz, coeff_C_mul, zsmul_eq_mul]

lemma p2_units_zsmul_coeff {R : Type*} [CommRing R] (u : ℤˣ) (P : Polynomial R) (k : ℕ) :
    (u • P).coeff k = u • (P.coeff k) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

lemma p2_natDegree_zsmul_le {R : Type*} [CommRing R] (z : ℤ) (P : Polynomial R) :
    (z • P).natDegree ≤ P.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [p2_zsmul_coeff, coeff_eq_zero_of_natDegree_lt hk, smul_zero]

lemma p2_natDegree_sum_le {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (B : ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ B) :
    (Finset.sum s f).natDegree ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (natDegree_add_le _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

lemma p2_natDegree_prod_le {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (c : ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ c) :
    (Finset.prod s f).natDegree ≤ s.card * c := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, Nat.succ_mul, add_comm _ c]
    exact (natDegree_mul_le).trans
      (Nat.add_le_add (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

lemma p2_natDegree_det_le {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (Polynomial R)) (c : ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ c) :
    (M.det).natDegree ≤ m * c := by
  rw [Matrix.det_apply]
  refine p2_natDegree_sum_le _ _ (m * c) fun σ _ => ?_
  refine (p2_natDegree_zsmul_le _ _).trans ?_
  simpa using p2_natDegree_prod_le Finset.univ (fun i : Fin m => M (σ i) i) c
    (fun i _ => hM (σ i) i)

/-- Coefficientwise `U`-degree bound for `P ∈ R[U][T]`. -/
def p2_coeffDegLe {R : Type*} [CommRing R] (c : ℕ)
    (P : Polynomial (Polynomial R)) : Prop :=
  ∀ k : ℕ, (P.coeff k).natDegree ≤ c

lemma p2_coeffDegLe_zero {R : Type*} [CommRing R] (c : ℕ) :
    p2_coeffDegLe c (0 : Polynomial (Polynomial R)) :=
  fun _ => by simp

lemma p2_coeffDegLe_add {R : Type*} [CommRing R] {c : ℕ}
    {P Q : Polynomial (Polynomial R)} (hP : p2_coeffDegLe c P) (hQ : p2_coeffDegLe c Q) :
    p2_coeffDegLe c (P + Q) :=
  fun k => by rw [coeff_add]; exact (natDegree_add_le _ _).trans (max_le (hP k) (hQ k))

lemma p2_coeffDegLe_sub {R : Type*} [CommRing R] {c : ℕ}
    {P Q : Polynomial (Polynomial R)} (hP : p2_coeffDegLe c P) (hQ : p2_coeffDegLe c Q) :
    p2_coeffDegLe c (P - Q) :=
  fun k => by rw [coeff_sub]; exact (natDegree_sub_le _ _).trans (max_le (hP k) (hQ k))

lemma p2_coeffDegLe_zsmul {R : Type*} [CommRing R] {c : ℕ} (z : ℤ)
    {P : Polynomial (Polynomial R)} (hP : p2_coeffDegLe c P) :
    p2_coeffDegLe c (z • P) :=
  fun k => by rw [p2_zsmul_coeff]; exact (p2_natDegree_zsmul_le z _).trans (hP k)

lemma p2_coeffDegLe_mul {R : Type*} [CommRing R] {c₁ c₂ : ℕ}
    {P Q : Polynomial (Polynomial R)} (hP : p2_coeffDegLe c₁ P) (hQ : p2_coeffDegLe c₂ Q) :
    p2_coeffDegLe (c₁ + c₂) (P * Q) := by
  intro k
  rw [coeff_mul]
  refine p2_natDegree_sum_le _ _ (c₁ + c₂) fun ab _ => ?_
  exact natDegree_mul_le.trans (Nat.add_le_add (hP ab.1) (hQ ab.2))

lemma p2_coeffDegLe_derivative {R : Type*} [CommRing R] {c : ℕ}
    {P : Polynomial (Polynomial R)} (hP : p2_coeffDegLe c P) :
    p2_coeffDegLe c P.derivative := by
  intro k
  rw [coeff_derivative]
  have hcast : ((k : Polynomial R) + 1) = C ((k : R) + 1) := by simp
  rw [hcast]
  exact natDegree_mul_le.trans (by simpa [natDegree_C] using hP (k + 1))

lemma p2_coeffDegLe_det {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (Polynomial (Polynomial R))) (c : ℕ)
    (hM : ∀ i j, p2_coeffDegLe c (M i j)) :
    p2_coeffDegLe (m * c) M.det := by
  rw [Matrix.det_apply]
  intro k
  rw [p2_finset_sum_coeff]
  refine p2_natDegree_sum_le _ _ (m * c) fun σ _ => ?_
  have hprod : p2_coeffDegLe (m * c) (Finset.prod Finset.univ (fun i : Fin m => M (σ i) i)) := by
    suffices ∀ s : Finset (Fin m),
        p2_coeffDegLe (s.card * c) (Finset.prod s (fun i => M (σ i) i)) by
      simpa using this Finset.univ
    intro s
    induction s using Finset.induction with
    | empty =>
      intro r
      rw [Finset.prod_empty, coeff_one]
      split_ifs <;> simp
    | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, Nat.succ_mul, add_comm _ c]
      exact p2_coeffDegLe_mul (hM (σ a) a) ih
  exact (p2_coeffDegLe_zsmul (Equiv.Perm.sign σ : ℤ) hprod) k

/-! ### Section 2: Collision-Free Pencil Construction (Blueprint Lemma 2) -/

noncomputable def p2_H_poly {A : Type*} [CommRing A] (n : ℕ) (u_val : A) : Polynomial A :=
  X ^ (n - 1) + C u_val * X

noncomputable def p2_G_poly {K A : Type*} [CommRing K] [CommRing A]
    (n : ℕ) (f_K : Polynomial K) (ι : K →+* A) (u_val : A) : Polynomial A :=
  f_K.map ι - p2_H_poly n u_val

lemma p2_H_poly_map {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (n : ℕ) (u_val : A) :
    (p2_H_poly n u_val).map φ = p2_H_poly n (φ u_val) := by
  simp [p2_H_poly]

lemma p2_G_poly_map {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    (φ : A →+* B) (n : ℕ) (f_K : Polynomial K) (ι : K →+* A) (u_val : A) :
    (p2_G_poly n f_K ι u_val).map φ = p2_G_poly n f_K (φ.comp ι) (φ u_val) := by
  simp [p2_G_poly, p2_H_poly_map, Polynomial.map_map]

lemma p2_single_pow {K : Type*} [Field K] (a : ℤ) (x : K) (m : ℕ) :
    (HahnSeries.single a x : LaurentSeries K) ^ m = HahnSeries.single ((m : ℤ) * a) (x ^ m) := by
  induction m with
  | zero =>
    simp [← HahnSeries.C_apply]
  | succ m ih =>
    rw [pow_succ, ih, HahnSeries.single_mul_single, pow_succ]
    congr 1
    push_cast
    ring

/-- Over any field `F`, if `P` has degree `m`, nonzero leading coefficient `c`, and `m` distinct
roots `r : Fin m → F`, then `P = C c * ∏ i : Fin m, (X - C (r i))`. -/
lemma p2_eq_C_mul_prod_of_roots {F : Type*} [Field F]
    (P : Polynomial F) {m : ℕ} (hdeg : P.natDegree = m)
    {c : F} (hc : c ≠ 0) (hlc : P.leadingCoeff = c)
    {r : Fin m → F} (hinj : Function.Injective r) (hroots : ∀ i : Fin m, P.eval (r i) = 0) :
    P = C c * Finset.prod Finset.univ (fun i : Fin m => X - C (r i)) := by
  classical
  let Q : Polynomial F := Finset.prod Finset.univ (fun i : Fin m => X - C (r i))
  have hQ_monic : Q.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hQ_deg : Q.natDegree = m := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have hdvd : Q ∣ P := by
    refine Finset.prod_dvd_of_coprime ?_ (fun i _ => dvd_iff_isRoot.mpr (hroots i))
    intro i _ j _ hij
    have hne : r i ≠ r j := fun h => hij (hinj h)
    exact isCoprime_X_sub_C_of_isUnit_sub ((sub_ne_zero.mpr hne).isUnit)
  rcases hdvd with ⟨R, hPR⟩
  have hP0 : P ≠ 0 := leadingCoeff_ne_zero.mp (hlc ▸ hc)
  have hR0 : R ≠ 0 := right_ne_zero_of_mul (hPR ▸ hP0)
  have hR_deg : R.natDegree = 0 := by
    have := natDegree_mul hQ_monic.ne_zero hR0
    rw [← hPR, hdeg, hQ_deg] at this
    omega
  rw [eq_C_of_natDegree_eq_zero hR_deg] at hPR
  have hR_lc : R.coeff 0 = c := by
    have := congr_arg (fun T => T.coeff m) hPR
    rw [← hdeg, ← leadingCoeff, hlc, hdeg, coeff_mul_C, ← hQ_deg, ← leadingCoeff,
        hQ_monic.leadingCoeff, one_mul] at this
    exact this.symm
  rw [hPR, hR_lc, mul_comm]

lemma p2_algClosed_infinite (K : Type*) [Field K] [IsAlgClosed K] : Infinite K := by
  refine Infinite.of_not_fintype fun hfin => ?_
  let _ : Fintype K := hfin
  let Q : Polynomial K := 1 + Finset.prod Finset.univ (fun x : K => X - C x)
  have hP_monic : (Finset.prod Finset.univ (fun x : K => X - C x)).Monic :=
    monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hP_deg : 0 < (Finset.prod Finset.univ (fun x : K => X - C x)).natDegree := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp [Fintype.card_pos_iff.mpr ⟨(0 : K)⟩]
  have hQ_deg : Q.degree ≠ 0 := by
    dsimp only [Q]
    rw [add_comm]
    have hnd : (Finset.prod Finset.univ (fun x : K => X - C x) + 1).natDegree =
        (Finset.prod Finset.univ (fun x : K => X - C x)).natDegree := by
      apply natDegree_add_eq_left_of_natDegree_lt
      simpa using hP_deg
    exact degree_ne_of_natDegree_ne (by rw [hnd]; exact hP_deg.ne')
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root Q hQ_deg
  rw [IsRoot.def] at hy
  dsimp only [Q] at hy
  rw [eval_add, eval_one, eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ y) (by simp), add_zero] at hy
  exact one_ne_zero hy

lemma p2_poly_eq_of_eval_eq {K : Type*} [Field K] [IsAlgClosed K]
    {P Q : Polynomial K} (h : ∀ u : K, P.eval u = Q.eval u) : P = Q := by
  have _ : Infinite K := p2_algClosed_infinite K
  by_contra hne
  have h0 : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hmem : ∀ u : K, u ∈ (P - Q).roots := by
    intro u
    rw [mem_roots h0, IsRoot.def, eval_sub, h u, sub_self]
  classical
  have hfin : (Set.univ : Set K).Finite :=
    ((P - Q).roots.toFinset.finite_toSet).subset fun u _ =>
      Multiset.mem_toFinset.mpr (hmem u)
  exact Set.infinite_univ hfin

/-- Evaluation of `D_H * D_G` over `F[T]` whenever `H'` and `G'` split over `F`. -/
lemma p2_eval_D_of_splits {K F : Type*} [Field K] [Field F]
    (n : ℕ) (hn : 3 ≤ n) (f_K : Polynomial K) (hf_deg : f_K.natDegree ≤ n) (j : K →+* F) (u : F)
    (β : Fin (n - 2) → F)
    (hβ : (p2_H_poly n u).derivative =
      C (j ((n - 1 : ℕ) : K)) * Finset.prod Finset.univ (fun i : Fin (n - 2) => X - C (β i)))
    (α : Fin (n - 1) → F)
    (hα : (p2_G_poly n f_K j u).derivative =
      C (j (n : K)) * Finset.prod Finset.univ (fun i : Fin (n - 1) => X - C (α i))) :
    Polynomial.resultant
        ((p2_H_poly n (C u : Polynomial F)).derivative)
        (p2_H_poly n (C u : Polynomial F) + C (X : Polynomial F))
        (n - 2) (n - 1) *
      Polynomial.resultant
        ((p2_G_poly n f_K (Polynomial.C.comp j) (C u : Polynomial F)).derivative)
        (p2_G_poly n f_K (Polynomial.C.comp j) (C u : Polynomial F) - C (X : Polynomial F))
        (n - 1) n =
      C (j (((n - 1 : ℕ) : K) ^ (n - 1) * (n : K) ^ n * (-1 : K) ^ (n - 1))) *
        Finset.prod Finset.univ (fun i : Fin (n - 2) => X - C (- (p2_H_poly n u).eval (β i))) *
        Finset.prod Finset.univ
          (fun i : Fin (n - 1) => X - C ((p2_G_poly n f_K j u).eval (α i))) := by
  classical
  have hH'_FT : (p2_H_poly n (C u : Polynomial F)).derivative =
      C (C (j ((n - 1 : ℕ) : K))) *
        Finset.prod Finset.univ (fun i : Fin (n - 2) => X - C (C (β i))) := by
    have h1 := congr_arg (Polynomial.map (Polynomial.C : F →+* Polynomial F)) hβ
    rw [← Polynomial.derivative_map, p2_H_poly_map] at h1
    simpa [Polynomial.map_prod] using h1
  have hdeg_H : (p2_H_poly n (C u : Polynomial F)).natDegree ≤ n - 1 := by
    dsimp only [p2_H_poly]
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_mul_le.trans (by simp; omega)
  have hdeg_HT : (p2_H_poly n (C u : Polynomial F) + C (X : Polynomial F)).natDegree ≤ n - 1 :=
    (natDegree_add_le _ _).trans (max_le hdeg_H (by simp))
  have hprod_H_deg :
      (Finset.prod Finset.univ
        (fun i : Fin (n - 2) => (X : Polynomial (Polynomial F)) - C (C (β i)))).natDegree =
      n - 2 := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have hprod_H_lc :
      Finset.prod Finset.univ
        (fun i : Fin (n - 2) =>
          ((X : Polynomial (Polynomial F)) - C (C (β i))).leadingCoeff) ≠ 0 := by
    simp [(monic_X_sub_C _).leadingCoeff]
  have hResH :
      Polynomial.resultant
        ((p2_H_poly n (C u : Polynomial F)).derivative)
        (p2_H_poly n (C u : Polynomial F) + C (X : Polynomial F))
        (n - 2) (n - 1) =
      C (j ((n - 1 : ℕ) : K)) ^ (n - 1) *
        Finset.prod Finset.univ (fun i : Fin (n - 2) => X - C (- (p2_H_poly n u).eval (β i))) := by
    have hRes1 := resultant_prod_left Finset.univ
      (fun i : Fin (n - 2) => (X : Polynomial (Polynomial F)) - C (C (β i)))
      (p2_H_poly n (C u : Polynomial F) + C (X : Polynomial F))
      (n - 1) hprod_H_lc hdeg_HT
    rw [hprod_H_deg] at hRes1
    rw [hH'_FT, resultant_C_mul_left, hRes1]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hdeg_HT]
    have hev : (p2_H_poly n (C u : Polynomial F) + C (X : Polynomial F)).eval (C (β i)) =
        C ((p2_H_poly n u).eval (β i)) + X := by
      rw [eval_add, eval_C, ← p2_H_poly_map, ← p2_map_eval]
    rw [hev, map_neg]
    ring
  have hG'_FT : (p2_G_poly n f_K (Polynomial.C.comp j) (C u : Polynomial F)).derivative =
      C (C (j (n : K))) *
        Finset.prod Finset.univ (fun i : Fin (n - 1) => X - C (C (α i))) := by
    have h1 := congr_arg (Polynomial.map (Polynomial.C : F →+* Polynomial F)) hα
    rw [← Polynomial.derivative_map, p2_G_poly_map] at h1
    simpa [Polynomial.map_prod] using h1
  have hdeg_GT :
      (p2_G_poly n f_K (Polynomial.C.comp j) (C u : Polynomial F) -
        C (X : Polynomial F)).natDegree ≤ n := by
    dsimp only [p2_G_poly]
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans hf_deg) (by omega))
  have hprod_G_deg :
      (Finset.prod Finset.univ
        (fun i : Fin (n - 1) => (X : Polynomial (Polynomial F)) - C (C (α i)))).natDegree =
      n - 1 := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have hprod_G_lc :
      Finset.prod Finset.univ
        (fun i : Fin (n - 1) =>
          ((X : Polynomial (Polynomial F)) - C (C (α i))).leadingCoeff) ≠ 0 := by
    simp [(monic_X_sub_C _).leadingCoeff]
  have hResG :
      Polynomial.resultant
        ((p2_G_poly n f_K (Polynomial.C.comp j) (C u : Polynomial F)).derivative)
        (p2_G_poly n f_K (Polynomial.C.comp j) (C u : Polynomial F) - C (X : Polynomial F))
        (n - 1) n =
      C (j (n : K)) ^ n * (-1 : Polynomial F) ^ (n - 1) *
        Finset.prod Finset.univ
          (fun i : Fin (n - 1) => X - C ((p2_G_poly n f_K j u).eval (α i))) := by
    have hRes2 := resultant_prod_left Finset.univ
      (fun i : Fin (n - 1) => (X : Polynomial (Polynomial F)) - C (C (α i)))
      (p2_G_poly n f_K (Polynomial.C.comp j) (C u : Polynomial F) - C (X : Polynomial F))
      n hprod_G_lc hdeg_GT
    rw [hprod_G_deg] at hRes2
    rw [hG'_FT, resultant_C_mul_left, hRes2, mul_assoc]
    congr 1
    trans Finset.prod Finset.univ
        (fun i : Fin (n - 1) =>
          (-1 : Polynomial F) * (X - C ((p2_G_poly n f_K j u).eval (α i))))
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hdeg_GT]
      have hev : (p2_G_poly n f_K (Polynomial.C.comp j) (C u : Polynomial F) -
          C (X : Polynomial F)).eval (C (α i)) =
          C ((p2_G_poly n f_K j u).eval (α i)) - X := by
        rw [eval_sub, eval_C, ← p2_G_poly_map, ← p2_map_eval]
      rw [hev]
      ring
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hResH, hResG]
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

lemma p2_HG_monic_deriv {K F : Type*} [Field K] [Field F]
    (n : ℕ) (hn : 3 ≤ n) (hnK : (n : K) ≠ 0) (hn1K : ((n - 1 : ℕ) : K) ≠ 0)
    (f_K : Polynomial K) (hf_monic : f_K.Monic) (hf_deg : f_K.natDegree = n)
    (j : K →+* F) (u : F) :
    (p2_H_poly n u).Monic ∧ (p2_H_poly n u).natDegree = n - 1 ∧
    ((p2_H_poly n u).derivative).natDegree = n - 2 ∧
    ((p2_H_poly n u).derivative).leadingCoeff = j ((n - 1 : ℕ) : K) ∧
    (p2_G_poly n f_K j u).Monic ∧ (p2_G_poly n f_K j u).natDegree = n ∧
    ((p2_G_poly n f_K j u).derivative).natDegree = n - 1 ∧
    ((p2_G_poly n f_K j u).derivative).leadingCoeff = j (n : K) := by
  have hH_lt : (C u * (X : Polynomial F)).natDegree < ((X : Polynomial F) ^ (n - 1)).natDegree := by
    rw [natDegree_X_pow]
    exact natDegree_mul_le.trans_lt (by simp; omega)
  have hH_monic : (p2_H_poly n u).Monic := (monic_X_pow (n - 1)).add_of_left (degree_lt_degree hH_lt)
  have hH_deg : (p2_H_poly n u).natDegree = n - 1 := by
    dsimp only [p2_H_poly]
    rw [natDegree_add_eq_left_of_natDegree_lt hH_lt, natDegree_X_pow]
  have hH'_eq : (p2_H_poly n u).derivative =
      C (j ((n - 1 : ℕ) : K)) * X ^ (n - 2) + C u := by
    dsimp only [p2_H_poly]
    rw [derivative_add, derivative_X_pow, derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_X, mul_one, show n - 1 - 1 = n - 2 by omega]
    congr 2
    simp
  have hjn1 : j ((n - 1 : ℕ) : K) ≠ 0 := p2_ringHom_map_ne_zero j hn1K
  have hjn : j (n : K) ≠ 0 := p2_ringHom_map_ne_zero j hnK
  have hH'_deg1 : (C (j ((n - 1 : ℕ) : K)) * (X : Polynomial F) ^ (n - 2)).natDegree = n - 2 :=
    natDegree_C_mul_X_pow (n - 2) _ hjn1
  have hH'_lt : (C u : Polynomial F).natDegree <
      (C (j ((n - 1 : ℕ) : K)) * (X : Polynomial F) ^ (n - 2)).natDegree := by
    rw [hH'_deg1, natDegree_C]
    omega
  have hH'_deg : ((p2_H_poly n u).derivative).natDegree = n - 2 := by
    rw [hH'_eq, natDegree_add_eq_left_of_natDegree_lt hH'_lt, hH'_deg1]
  have hH'_lc : ((p2_H_poly n u).derivative).leadingCoeff = j ((n - 1 : ℕ) : K) := by
    rw [leadingCoeff, hH'_deg, hH'_eq, coeff_add, coeff_C_mul, coeff_X_pow_self, mul_one,
        coeff_C, if_neg (by omega), add_zero]
  have hf_map_monic : (f_K.map j).Monic := hf_monic.map j
  have hf_map_deg : (f_K.map j).natDegree = n := by rw [hf_monic.natDegree_map, hf_deg]
  have hG_lt : (p2_H_poly n u).natDegree < (f_K.map j).natDegree := by
    rw [hH_deg, hf_map_deg]; omega
  have hG_monic : (p2_G_poly n f_K j u).Monic :=
    hf_map_monic.sub_of_left (degree_lt_degree hG_lt)
  have hG_deg : (p2_G_poly n f_K j u).natDegree = n := by
    dsimp only [p2_G_poly]
    rw [natDegree_sub_eq_left_of_natDegree_lt hG_lt, hf_map_deg]
  have hG'_coeff : ((p2_G_poly n f_K j u).derivative).coeff (n - 1) = j (n : K) := by
    have hsub : n - 1 + 1 = n := by omega
    have htop : (p2_G_poly n f_K j u).coeff n = 1 := by
      have hlc := hG_monic.leadingCoeff
      rwa [leadingCoeff, hG_deg] at hlc
    rw [coeff_derivative, hsub, htop, one_mul, ← hsub]
    simp
  have hG'_le : ((p2_G_poly n f_K j u).derivative).natDegree ≤ n - 1 := by
    have hle := natDegree_derivative_le (p2_G_poly n f_K j u)
    rwa [hG_deg] at hle
  have hG'_deg : ((p2_G_poly n f_K j u).derivative).natDegree = n - 1 :=
    le_antisymm hG'_le (le_natDegree_of_ne_zero (hG'_coeff ▸ hjn))
  have hG'_lc : ((p2_G_poly n f_K j u).derivative).leadingCoeff = j (n : K) := by
    rw [leadingCoeff, hG'_deg, hG'_coeff]
  exact ⟨hH_monic, hH_deg, hH'_deg, hH'_lc, hG_monic, hG_deg, hG'_deg, hG'_lc⟩

set_option maxHeartbeats 800000 in
/-- Blueprint Lemma 2: Existence of a collision-free pencil `G + H = f` over `ZMod q`. -/
theorem p2_exists_good_pencil
    (n : ℕ) (hn : 3 ≤ n)
    (q : ℕ) [Fact q.Prime]
    (hq : max n ((4 * n - 7) * (4 * n - 4)) < q)
    (f : Polynomial (ZMod q)) (hf_monic : f.Monic) (hf_deg : f.natDegree = n) :
    let K := AlgebraicClosure (ZMod q)
    ∃ (G H : Polynomial (ZMod q)) (BadGH : Finset (ZMod q)),
      G.Monic ∧ G.natDegree = n ∧
      H.Monic ∧ H.natDegree = n - 1 ∧
      G + H = f ∧
      BadGH.card ≤ 2 * n - 3 ∧
      (∀ t : ZMod q, t ∉ BadGH →
        (G - Polynomial.C t).Separable ∧ (H + Polynomial.C t).Separable) ∧
      ((G.map (algebraMap (ZMod q) K)).derivative).Separable ∧
      ((G.map (algebraMap (ZMod q) K)).derivative).natDegree = n - 1 ∧
      ((H.map (algebraMap (ZMod q) K)).derivative).Separable ∧
      ((H.map (algebraMap (ZMod q) K)).derivative).natDegree = n - 2 ∧
      (∀ c₁ c₂ : K,
        ((G.map (algebraMap (ZMod q) K)).derivative).eval c₁ = 0 →
        ((G.map (algebraMap (ZMod q) K)).derivative).eval c₂ = 0 →
        (G.map (algebraMap (ZMod q) K)).eval c₁ = (G.map (algebraMap (ZMod q) K)).eval c₂ →
        c₁ = c₂) ∧
      (∀ c₁ c₂ : K,
        ((H.map (algebraMap (ZMod q) K)).derivative).eval c₁ = 0 →
        ((H.map (algebraMap (ZMod q) K)).derivative).eval c₂ = 0 →
        (H.map (algebraMap (ZMod q) K)).eval c₁ = (H.map (algebraMap (ZMod q) K)).eval c₂ →
        c₁ = c₂) ∧
      (∀ c₁ c₂ : K,
        ((G.map (algebraMap (ZMod q) K)).derivative).eval c₁ = 0 →
        ((H.map (algebraMap (ZMod q) K)).derivative).eval c₂ = 0 →
        (G.map (algebraMap (ZMod q) K)).eval c₁ ≠ - (H.map (algebraMap (ZMod q) K)).eval c₂) := by
  classical
  let K := AlgebraicClosure (ZMod q)
  let f_K : Polynomial K := f.map (algebraMap (ZMod q) K)
  have hf_K_monic : f_K.Monic := hf_monic.map _
  have hf_K_deg : f_K.natDegree = n := by rw [hf_monic.natDegree_map, hf_deg]
  have hn_lt_q : n < q := (le_max_left _ _).trans_lt hq
  have hE_lt_q : (4 * n - 7) * (4 * n - 4) < q := (le_max_right _ _).trans_lt hq
  have hd0_lt_q : 2 * n - 3 < q := by
    have : 2 * n - 3 ≤ (4 * n - 7) * (4 * n - 4) := by
      have h1 : 2 * n - 3 ≤ 4 * n - 7 := by omega
      have h2 : 1 ≤ 4 * n - 4 := by omega
      exact h1.trans (Nat.le_mul_of_pos_right _ h2)
    exact this.trans_lt hE_lt_q
  have hnK : (n : K) ≠ 0 := p2_natCast_ne_zero (by omega) hn_lt_q
  have hn1K : ((n - 1 : ℕ) : K) ≠ 0 := p2_natCast_ne_zero (by omega) (by omega)
  have hn2K : ((n - 2 : ℕ) : K) ≠ 0 := p2_natCast_ne_zero (by omega) (by omega)
  have hd0K : ((2 * n - 3 : ℕ) : K) ≠ 0 := p2_natCast_ne_zero (by omega) hd0_lt_q
  let c₀ : K := ((n - 1 : ℕ) : K) ^ (n - 1) * (n : K) ^ n * (-1 : K) ^ (n - 1)
  have hc₀ : c₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn1K) (pow_ne_zero _ hnK))
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  -- Construct D(U, T) in K[U][T] and E(U) in K[U] (abstracted via obtain so whnf never unfolds det)
  let ι_UT : K →+* Polynomial (Polynomial K) := Polynomial.C.comp Polynomial.C
  let u_UT : Polynomial (Polynomial K) := Polynomial.C Polynomial.X
  let t_UT : Polynomial (Polynomial K) := Polynomial.X
  obtain ⟨D_H, hDH_def⟩ : ∃ x : Polynomial (Polynomial K), x = Polynomial.resultant
    ((p2_H_poly n u_UT).derivative) (p2_H_poly n u_UT + C t_UT) (n - 2) (n - 1) := ⟨_, rfl⟩
  obtain ⟨D_G, hDG_def⟩ : ∃ x : Polynomial (Polynomial K), x = Polynomial.resultant
    ((p2_G_poly n f_K ι_UT u_UT).derivative) (p2_G_poly n f_K ι_UT u_UT - C t_UT) (n - 1) n :=
    ⟨_, rfl⟩
  obtain ⟨D, hD_def⟩ : ∃ x : Polynomial (Polynomial K), x = D_H * D_G := ⟨_, rfl⟩
  obtain ⟨E, hE_def⟩ : ∃ x : Polynomial K,
    x = Polynomial.resultant D D.derivative (2 * n - 3) (2 * n - 4) := ⟨_, rfl⟩
  -- Step 2a: U-degree bound `E.natDegree ≤ (4 * n - 7) * (4 * n - 4)`
  have hc_one : p2_coeffDegLe 1 (1 : Polynomial (Polynomial K)) := by
    intro k; rw [coeff_one]; split_ifs <;> simp
  have hc_uUT : p2_coeffDegLe 1 u_UT := by
    intro k
    dsimp only [u_UT]
    rw [coeff_C]
    split_ifs <;> simp
  have hc_tUT : p2_coeffDegLe 1 t_UT := by
    intro k
    dsimp only [t_UT]
    rw [coeff_X]
    split_ifs <;> simp
  have hc_H_coeff : ∀ r : ℕ, p2_coeffDegLe 1 ((p2_H_poly n u_UT).coeff r) := by
    intro r
    dsimp only [p2_H_poly]
    rw [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, mul_ite, mul_one, mul_zero]
    refine p2_coeffDegLe_add ?_ ?_
    · split_ifs <;> [exact hc_one; exact p2_coeffDegLe_zero 1]
    · split_ifs <;> [exact hc_uUT; exact p2_coeffDegLe_zero 1]
  have hc_f_coeff : ∀ r : ℕ, p2_coeffDegLe 1 ((f_K.map ι_UT).coeff r) := by
    intro r k
    rw [coeff_map]
    dsimp only [ι_UT]
    simp only [RingHom.coe_comp, Function.comp_apply, coeff_C]
    split_ifs <;> simp
  have hc_HT_coeff : ∀ r : ℕ, p2_coeffDegLe 1 ((p2_H_poly n u_UT + C t_UT).coeff r) := by
    intro r
    rw [coeff_add, coeff_C]
    split_ifs
    · exact p2_coeffDegLe_add (hc_H_coeff r) hc_tUT
    · exact p2_coeffDegLe_add (hc_H_coeff r) (p2_coeffDegLe_zero 1)
  have hc_H'_coeff : ∀ r : ℕ, p2_coeffDegLe 1 (((p2_H_poly n u_UT).derivative).coeff r) := by
    intro r k
    rw [coeff_derivative]
    have hcast : ((r : Polynomial (Polynomial K)) + 1) = C (C ((r : K) + 1)) := by simp
    rw [hcast, coeff_mul_C]
    exact natDegree_mul_le.trans (by simpa [natDegree_C] using hc_H_coeff (r + 1) k)
  have hc_G_coeff : ∀ r : ℕ, p2_coeffDegLe 1 ((p2_G_poly n f_K ι_UT u_UT).coeff r) := by
    intro r
    dsimp only [p2_G_poly]
    rw [coeff_sub]
    exact p2_coeffDegLe_sub (hc_f_coeff r) (hc_H_coeff r)
  have hc_GT_coeff : ∀ r : ℕ,
      p2_coeffDegLe 1 ((p2_G_poly n f_K ι_UT u_UT - C t_UT).coeff r) := by
    intro r
    rw [coeff_sub, coeff_C]
    split_ifs
    · exact p2_coeffDegLe_sub (hc_G_coeff r) hc_tUT
    · exact p2_coeffDegLe_sub (hc_G_coeff r) (p2_coeffDegLe_zero 1)
  have hc_G'_coeff : ∀ r : ℕ,
      p2_coeffDegLe 1 (((p2_G_poly n f_K ι_UT u_UT).derivative).coeff r) := by
    intro r k
    rw [coeff_derivative]
    have hcast : ((r : Polynomial (Polynomial K)) + 1) = C (C ((r : K) + 1)) := by simp
    rw [hcast, coeff_mul_C]
    exact natDegree_mul_le.trans (by simpa [natDegree_C] using hc_G_coeff (r + 1) k)
  have hDH_deg : p2_coeffDegLe (2 * n - 3) D_H := by
    rw [hDH_def]
    have h1 : (n - 2 + (n - 1)) * 1 = 2 * n - 3 := by omega
    rw [← h1]
    refine p2_coeffDegLe_det _ 1 fun i j => ?_
    dsimp only [sylvester]
    rw [Matrix.of_apply]
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Fin.addCases_left]
      split_ifs <;> [exact hc_HT_coeff _; exact p2_coeffDegLe_zero 1]
    | right j₂ =>
      simp only [Fin.addCases_right]
      split_ifs <;> [exact hc_H'_coeff _; exact p2_coeffDegLe_zero 1]
  have hDG_deg : p2_coeffDegLe (2 * n - 1) D_G := by
    rw [hDG_def]
    have h1 : (n - 1 + n) * 1 = 2 * n - 1 := by omega
    rw [← h1]
    refine p2_coeffDegLe_det _ 1 fun i j => ?_
    dsimp only [sylvester]
    rw [Matrix.of_apply]
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Fin.addCases_left]
      split_ifs <;> [exact hc_GT_coeff _; exact p2_coeffDegLe_zero 1]
    | right j₂ =>
      simp only [Fin.addCases_right]
      split_ifs <;> [exact hc_G'_coeff _; exact p2_coeffDegLe_zero 1]
  have hD_degU : p2_coeffDegLe (4 * n - 4) D := by
    rw [hD_def]
    have h1 : (2 * n - 3) + (2 * n - 1) = 4 * n - 4 := by omega
    rw [← h1]
    exact p2_coeffDegLe_mul hDH_deg hDG_deg
  have hD'_degU : p2_coeffDegLe (4 * n - 4) D.derivative :=
    p2_coeffDegLe_derivative hD_degU
  have hE_deg : E.natDegree ≤ (4 * n - 7) * (4 * n - 4) := by
    rw [hE_def]
    have h1 : (2 * n - 3) + (2 * n - 4) = 4 * n - 7 := by omega
    rw [← h1]
    refine p2_natDegree_det_le _ (4 * n - 4) fun i j => ?_
    dsimp only [sylvester]
    rw [Matrix.of_apply]
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Fin.addCases_left]
      split_ifs <;> [exact hD'_degU _; simp]
    | right j₂ =>
      simp only [Fin.addCases_right]
      split_ifs <;> [exact hD_degU _; simp]
  -- Step 2b: Specialization helper for `D` and `E` into any field `F` via `(j : K →+* F, u : F)`
  have hSpecD : ∀ {F : Type} [Field F] (j : K →+* F) (u : F),
      D.map (Polynomial.eval₂RingHom j u) =
        Polynomial.resultant
          ((p2_H_poly n (C u : Polynomial F)).derivative)
          (p2_H_poly n (C u : Polynomial F) + C (X : Polynomial F))
          (n - 2) (n - 1) *
        Polynomial.resultant
          ((p2_G_poly n f_K (Polynomial.C.comp j) (C u : Polynomial F)).derivative)
          (p2_G_poly n f_K (Polynomial.C.comp j) (C u : Polynomial F) - C (X : Polynomial F))
          (n - 1) n := by
    intro F _ j u
    let ev : Polynomial K →+* F := Polynomial.eval₂RingHom j u
    let Φ : Polynomial (Polynomial K) →+* Polynomial F := Polynomial.mapRingHom ev
    have hu : Φ u_UT = C u := by simp [Φ, ev, u_UT, Polynomial.coe_mapRingHom]
    have ht : Φ t_UT = X := by simp [Φ, ev, t_UT, Polynomial.coe_mapRingHom]
    have hι : Φ.comp ι_UT = Polynomial.C.comp j := by
      apply RingHom.ext; intro x
      simp [Φ, ev, ι_UT, Polynomial.coe_mapRingHom]
    rw [← Polynomial.coe_mapRingHom, hD_def, map_mul]
    congr 1
    · rw [hDH_def, ← resultant_map_map _ _ _ _ Φ, ← Polynomial.derivative_map, p2_H_poly_map, hu,
          Polynomial.map_add, p2_H_poly_map, hu, Polynomial.map_C, ht]
    · rw [hDG_def, ← resultant_map_map _ _ _ _ Φ, ← Polynomial.derivative_map, p2_G_poly_map, hι,
          hu, Polynomial.map_sub, p2_G_poly_map, hι, hu, Polynomial.map_C, ht]
  have hSpecE : ∀ {F : Type} [Field F] (j : K →+* F) (u : F),
      E.eval₂ j u =
        Polynomial.resultant
          (D.map (Polynomial.eval₂RingHom j u))
          ((D.map (Polynomial.eval₂RingHom j u)).derivative)
          (2 * n - 3) (2 * n - 4) := by
    intro F _ j u
    let ev : Polynomial K →+* F := Polynomial.eval₂RingHom j u
    rw [← p2_eval₂RingHom_apply, hE_def, ← resultant_map_map _ _ _ _ ev,
        ← Polynomial.derivative_map]
  -- Step 2c: Determine `T`-degree and leading coefficient of `D` by evaluating at all `u ∈ K`
  have hD_eval_K : ∀ u : K,
      ∃ P_u : Polynomial K, P_u.Monic ∧ P_u.natDegree = 2 * n - 3 ∧
        D.map (Polynomial.evalRingHom u) = C c₀ * P_u := by
    intro u
    obtain ⟨_, _, hH'_deg, hH'_lc, _, _, hG'_deg, hG'_lc⟩ :=
      p2_HG_monic_deriv n hn hnK hn1K f_K hf_K_monic hf_K_deg (RingHom.id K) u
    have hH'0 : (p2_H_poly n u).derivative ≠ 0 :=
      leadingCoeff_ne_zero.mp (hH'_lc ▸ hn1K)
    have hG'0 : (p2_G_poly n f_K (RingHom.id K) u).derivative ≠ 0 :=
      leadingCoeff_ne_zero.mp (hG'_lc ▸ hnK)
    obtain ⟨β, hβ⟩ := p2_splits_tuple _ hH'0 hH'_deg
    obtain ⟨α, hα⟩ := p2_splits_tuple _ hG'0 hG'_deg
    rw [hH'_lc] at hβ
    rw [hG'_lc] at hα
    have hEq := p2_eval_D_of_splits n hn f_K hf_K_deg.le (RingHom.id K) u β hβ α hα
    have hev_eq : (Polynomial.eval₂RingHom (RingHom.id K) u) = Polynomial.evalRingHom u := rfl
    let P_u : Polynomial K :=
      Finset.prod Finset.univ (fun i : Fin (n - 2) => X - C (- (p2_H_poly n u).eval (β i))) *
      Finset.prod Finset.univ
        (fun i : Fin (n - 1) => X - C ((p2_G_poly n f_K (RingHom.id K) u).eval (α i)))
    have hP_monic : P_u.Monic :=
      (monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)).mul
        (monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _))
    have hP_deg : P_u.natDegree = 2 * n - 3 := by
      dsimp only [P_u]
      rw [(monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)).natDegree_mul
          (monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)),
          natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _),
          natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
      simp; omega
    refine ⟨P_u, hP_monic, hP_deg, ?_⟩
    rw [← hev_eq, hSpecD (RingHom.id K) u, hEq, mul_assoc]
    rfl
  have hD_coeff_gt : ∀ k : ℕ, 2 * n - 3 < k → D.coeff k = 0 := by
    intro k hk
    apply p2_poly_eq_of_eval_eq
    intro u
    rw [eval_zero]
    obtain ⟨P_u, _, hP_deg, hDu⟩ := hD_eval_K u
    have hc := congr_arg (fun Q => Q.coeff k) hDu
    rw [coeff_map, p2_evalRingHom_apply] at hc
    rw [hc, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hP_deg ▸ hk), mul_zero]
  have hD_coeff_top : D.coeff (2 * n - 3) = C c₀ := by
    apply p2_poly_eq_of_eval_eq
    intro u
    rw [eval_C]
    obtain ⟨P_u, hP_monic, hP_deg, hDu⟩ := hD_eval_K u
    have hc := congr_arg (fun Q => Q.coeff (2 * n - 3)) hDu
    rw [coeff_map, p2_evalRingHom_apply] at hc
    rw [hc, coeff_C_mul, ← hP_deg, ← leadingCoeff, hP_monic.leadingCoeff, mul_one]
  have hMapD_deg : ∀ {F : Type} [Field F] (j : K →+* F) (u : F),
      (D.map (Polynomial.eval₂RingHom j u)).natDegree = 2 * n - 3 ∧
      ((D.map (Polynomial.eval₂RingHom j u)).derivative).natDegree = 2 * n - 4 := by
    intro F _ j u
    let ev := Polynomial.eval₂RingHom j u
    let Du := D.map ev
    have hDu_gt : ∀ k : ℕ, 2 * n - 3 < k → Du.coeff k = 0 := by
      intro k hk
      rw [coeff_map, hD_coeff_gt k hk, map_zero]
    have hDu_top : Du.coeff (2 * n - 3) = j c₀ := by
      rw [coeff_map, hD_coeff_top]
      simp [ev]
    have hjc0 : j c₀ ≠ 0 := p2_ringHom_map_ne_zero j hc₀
    have hDu_le : Du.natDegree ≤ 2 * n - 3 :=
      natDegree_le_iff_coeff_eq_zero.mpr hDu_gt
    have hDu_deg : Du.natDegree = 2 * n - 3 :=
      le_antisymm hDu_le (le_natDegree_of_ne_zero (hDu_top ▸ hjc0))
    have hDu'_le : Du.derivative.natDegree ≤ 2 * n - 4 := by
      have h1 : Du.derivative.natDegree ≤ Du.natDegree - 1 := natDegree_derivative_le Du
      omega
    have hDu'_top : Du.derivative.coeff (2 * n - 4) = j (((2 * n - 3 : ℕ) : K) * c₀) := by
      have hsub : 2 * n - 4 + 1 = 2 * n - 3 := by omega
      have hcast : (((2 * n - 4 : ℕ) : F) + 1) = j ((2 * n - 3 : ℕ) : K) := by
        rw [map_natCast, ← hsub, Nat.cast_add, Nat.cast_one]
      rw [coeff_derivative, hsub, hDu_top, hcast, ← j.map_mul, mul_comm]
    have hjtop : j (((2 * n - 3 : ℕ) : K) * c₀) ≠ 0 :=
      p2_ringHom_map_ne_zero j (mul_ne_zero hd0K hc₀)
    have hDu'_deg : Du.derivative.natDegree = 2 * n - 4 :=
      le_antisymm hDu'_le (le_natDegree_of_ne_zero (hDu'_top ▸ hjtop))
    exact ⟨hDu_deg, hDu'_deg⟩
  -- Step 2d: Laurent series specialization `U = s^{-(n-1)(n-2)}` in `LaurentSeries K` proves `E ≠ 0`
  have hE_ne_zero : E ≠ 0 := by
    let F_s := LaurentSeries K
    let j_s : K →+* F_s := HahnSeries.C
    let u_s : F_s := HahnSeries.single (- (((n - 1) * (n - 2) : ℕ) : ℤ)) (1 : K)
    -- H-side roots in `LaurentSeries K`
    obtain ⟨yH, hyH_inj, hyH⟩ := p2_distinct_roots_ax_pow_add_b
      (m := n - 2) (by omega) hn2K (a := ((n - 1 : ℕ) : K)) (b := 1) hn1K one_ne_zero
    let β_s : Fin (n - 2) → F_s := fun i =>
      HahnSeries.single (- ((n - 1 : ℕ) : ℤ)) (yH i)
    have hβ_s_inj : Function.Injective β_s := by
      intro i₁ i₂ h
      have hc := congr_arg (fun x : F_s => x.coeff (- ((n - 1 : ℕ) : ℤ))) h
      dsimp only [β_s] at hc
      simp only [HahnSeries.coeff_single, ↓reduceIte] at hc
      exact hyH_inj hc
    have hβ_s_root : ∀ i : Fin (n - 2), ((p2_H_poly n u_s).derivative).eval (β_s i) = 0 := by
      intro i
      have hH'_eq : (p2_H_poly n u_s).derivative =
          C (j_s ((n - 1 : ℕ) : K)) * X ^ (n - 2) + C u_s := by
        dsimp only [p2_H_poly]
        rw [derivative_add, derivative_X_pow, derivative_mul, derivative_C, zero_mul, zero_add,
            derivative_X, mul_one, show n - 1 - 1 = n - 2 by omega]
        congr 2
      rw [hH'_eq, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_C]
      dsimp only [β_s, u_s, j_s]
      rw [p2_single_pow, HahnSeries.C_apply, HahnSeries.single_mul_single]
      have hexp : (0 : ℤ) + ((n - 2 : ℕ) : ℤ) * (- ((n - 1 : ℕ) : ℤ)) =
          - (((n - 1) * (n - 2) : ℕ) : ℤ) := by push_cast; ring
      rw [hexp, ← HahnSeries.single_add, (hyH i).2.1]
      simp
    have hβ_s_val : ∀ i : Fin (n - 2),
        - (p2_H_poly n u_s).eval (β_s i) =
          HahnSeries.single (- (((n - 1) ^ 2 : ℕ) : ℤ))
            (- yH i * ((n - 2 : ℕ) : K) * ((n - 1 : ℕ) : K)⁻¹) := by
      intro i
      dsimp only [p2_H_poly, β_s, u_s]
      rw [eval_add, eval_pow, eval_mul, eval_C, eval_X, p2_single_pow,
          HahnSeries.single_mul_single]
      have hexp1 : ((n - 1 : ℕ) : ℤ) * (- ((n - 1 : ℕ) : ℤ)) = - (((n - 1) ^ 2 : ℕ) : ℤ) := by
        push_cast; ring
      have hexp2 : - (((n - 1) * (n - 2) : ℕ) : ℤ) + (- ((n - 1 : ℕ) : ℤ)) =
          - (((n - 1) ^ 2 : ℕ) : ℤ) := by
        have hnat : (n - 1) * (n - 2) + (n - 1) = (n - 1) ^ 2 := by
          have : 1 ≤ n - 1 := by omega
          have : (n - 2) + 1 = n - 1 := by omega
          nlinarith
        rw [← hnat]; push_cast; ring
      rw [hexp1, hexp2, ← HahnSeries.single_add, ← HahnSeries.single_neg]
      congr 1
      have hy_eq : ((n - 1 : ℕ) : K) * (yH i) ^ (n - 2) = -1 :=
        eq_neg_of_add_eq_zero_left (hyH i).2.1
      have hy_pow : (yH i) ^ (n - 1) = (yH i) * (yH i) ^ (n - 2) := by
        have hsub : n - 2 + 1 = n - 1 := by omega
        rw [← hsub, pow_succ, mul_comm]
      have hcast_diff : ((n - 1 : ℕ) : K) - 1 = ((n - 2 : ℕ) : K) := by
        have hsub : (n - 2) + 1 = n - 1 := by omega
        rw [← hsub, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      apply mul_right_cancel₀ hn1K
      calc
        - ((yH i) ^ (n - 1) + 1 * yH i) * ((n - 1 : ℕ) : K)
            = - (yH i) * (((n - 1 : ℕ) : K) * (yH i) ^ (n - 2) + ((n - 1 : ℕ) : K)) := by
              rw [hy_pow]; ring
        _ = - (yH i) * (((n - 1 : ℕ) : K) - 1) := by rw [hy_eq]; ring
        _ = - (yH i) * ((n - 2 : ℕ) : K) := by rw [hcast_diff]
        _ = (- yH i * ((n - 2 : ℕ) : K) * ((n - 1 : ℕ) : K)⁻¹) * ((n - 1 : ℕ) : K) := by
              rw [mul_assoc, inv_mul_cancel₀ hn1K, mul_one]
    -- G-side roots in `PowerSeries K` -> `LaurentSeries K`
    let g₀ : Polynomial K := f_K - X ^ (n - 1)
    have hg₀_lt : ((X : Polynomial K) ^ (n - 1)).natDegree < f_K.natDegree := by
      rw [natDegree_X_pow, hf_K_deg]; omega
    have hg₀_monic : g₀.Monic := hf_K_monic.sub_of_left (degree_lt_degree hg₀_lt)
    have hg₀_deg : g₀.natDegree = n := by
      dsimp only [g₀]
      rw [natDegree_sub_eq_left_of_natDegree_lt hg₀_lt, hf_K_deg]
    have hg₀'_deg : g₀.derivative.natDegree ≤ n - 1 := by
      rw [← hg₀_deg]; exact natDegree_derivative_le g₀
    have hg₀'_top : g₀.derivative.coeff (n - 1) = (n : K) := by
      have hsub : n - 1 + 1 = n := by omega
      have hlc : g₀.coeff n = 1 := by
        have h := hg₀_monic.leadingCoeff
        rwa [leadingCoeff, hg₀_deg] at h
      rw [coeff_derivative, hsub, hlc, one_mul]
      norm_cast
      rw [hsub]
    let Q_G : Polynomial (PowerSeries K) :=
      C (PowerSeries.C (n : K)) * X ^ (n - 1) +
      Finset.sum (Finset.range (n - 1)) (fun m =>
        C (PowerSeries.C (g₀.derivative.coeff m) *
          (PowerSeries.X : PowerSeries K) ^ ((n - 1 - m) * (n - 2))) * X ^ m) - 1
    have hQG_mod : Q_G.map (PowerSeries.constantCoeff : PowerSeries K →+* K) =
        C (n : K) * X ^ (n - 1) + C (-1 : K) := by
      dsimp only [Q_G]
      rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, PowerSeries.constantCoeff_C,
          Polynomial.map_sum]
      have hsum0 : Finset.sum (Finset.range (n - 1))
          (fun m => (C (PowerSeries.C (g₀.derivative.coeff m) *
            (PowerSeries.X : PowerSeries K) ^ ((n - 1 - m) * (n - 2))) *
              (X : Polynomial (PowerSeries K)) ^ m).map
            (PowerSeries.constantCoeff : PowerSeries K →+* K)) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hpos : (n - 1 - m) * (n - 2) ≠ 0 := by
          rw [Finset.mem_range] at hm
          exact Nat.mul_ne_zero (by omega) (by omega)
        simp [zero_pow hpos]
      rw [hsum0, add_zero, map_neg, map_one, sub_eq_add_neg]
    obtain ⟨zG, hzG_inj, hzG⟩ := p2_distinct_roots_ax_pow_add_b
      (m := n - 1) (by omega) hn1K (a := (n : K)) (b := -1) hnK (neg_ne_zero.mpr one_ne_zero)
    have hZG_ex : ∀ i : Fin (n - 1),
        ∃ Z : PowerSeries K, PowerSeries.constantCoeff Z = zG i ∧ Q_G.eval Z = 0 := by
      intro i
      apply p2_hensel_powerSeries Q_G (zG i)
      · rw [hQG_mod, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_C]
        exact (hzG i).2.1
      · rw [hQG_mod]
        exact (hzG i).2.2
    choose ZG hZG_const hZG_eval using hZG_ex
    let α_s : Fin (n - 1) → F_s := fun i =>
      HahnSeries.single (- ((n - 2 : ℕ) : ℤ)) (1 : K) * (ZG i : F_s)
    have hα_s_inj : Function.Injective α_s := by
      intro i₁ i₂ h
      have hc := congr_arg (fun x : F_s => (HahnSeries.single ((n - 2 : ℕ) : ℤ) (1 : K) * x).coeff 0) h
      have hsimp : ∀ i,
          (HahnSeries.single ((n - 2 : ℕ) : ℤ) (1 : K) * α_s i).coeff 0 = zG i := by
        intro i
        dsimp only [α_s]
        rw [← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, mul_one,
            ← HahnSeries.C_apply, HahnSeries.C_one, one_mul]
        change ((ZG i : F_s)).coeff (0 : ℕ) = zG i
        rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff,
            hZG_const i]
      rw [hsimp i₁, hsimp i₂] at hc
      exact hzG_inj hc
    -- Relate `Q_G.eval (ZG i) = 0` to `((p2_G_poly n f_K j_s u_s).derivative).eval (α_s i) = 0`
    have hα_s_root : ∀ i : Fin (n - 1),
        ((p2_G_poly n f_K j_s u_s).derivative).eval (α_s i) = 0 := by
      intro i
      have hG_eq : p2_G_poly n f_K j_s u_s = g₀.map j_s - C u_s * X := by
        dsimp only [p2_G_poly, p2_H_poly, g₀]
        rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
        ring
      have hG'_eq : (p2_G_poly n f_K j_s u_s).derivative =
          (g₀.derivative).map j_s - C u_s := by
        rw [hG_eq, derivative_sub, ← Polynomial.derivative_map, derivative_mul,
            derivative_C, zero_mul, zero_add, derivative_X, mul_one]
      have hg₀'_sum : g₀.derivative =
          C (n : K) * X ^ (n - 1) +
            Finset.sum (Finset.range (n - 1)) (fun m => C (g₀.derivative.coeff m) * X ^ m) := by
        have hsub : (n - 1) + 1 = n := by omega
        conv_lhs =>
          rw [as_sum_range_C_mul_X_pow' g₀.derivative (n := n) (by omega), ← hsub]
        rw [Finset.sum_range_succ, hg₀'_top, add_comm]
      have hscale :
          HahnSeries.single (((n - 1) * (n - 2) : ℕ) : ℤ) (1 : K) *
            ((p2_G_poly n f_K j_s u_s).derivative).eval (α_s i) =
          ((Q_G.eval (ZG i) : PowerSeries K) : F_s) := by
        rw [hG'_eq, hg₀'_sum, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
        simp only [eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X, p2_eval_finset_sum,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
        dsimp only [Q_G]
        simp only [eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one,
          p2_eval_finset_sum]
        rw [PowerSeries.coe_sub, PowerSeries.coe_add, PowerSeries.coe_mul, PowerSeries.coe_pow,
            HahnSeries.ofPowerSeries_C, PowerSeries.coe_one,
            show (((Finset.sum (Finset.range (n - 1)) _) : PowerSeries K) : F_s) = _ from
              map_sum (HahnSeries.ofPowerSeries ℤ K) _ _]
        rw [mul_sub, mul_add]
        congr 1
        · congr 1
          · dsimp only [α_s, j_s]
            rw [mul_pow, p2_single_pow]
            have hexp : (((n - 1) * (n - 2) : ℕ) : ℤ) +
                ((n - 1 : ℕ) : ℤ) * (- ((n - 2 : ℕ) : ℤ)) = 0 := by push_cast; ring
            calc
              HahnSeries.single (((n - 1) * (n - 2) : ℕ) : ℤ) (1 : K) *
                  (HahnSeries.C (n : K) *
                    (HahnSeries.single (((n - 1 : ℕ) : ℤ) * (- ((n - 2 : ℕ) : ℤ))) (1 ^ (n - 1)) *
                      (ZG i : F_s) ^ (n - 1)))
                  = HahnSeries.C (n : K) *
                      ((HahnSeries.single (((n - 1) * (n - 2) : ℕ) : ℤ) (1 : K) *
                        HahnSeries.single (((n - 1 : ℕ) : ℤ) * (- ((n - 2 : ℕ) : ℤ))) 1) *
                        (ZG i : F_s) ^ (n - 1)) := by rw [one_pow]; ring
              _ = HahnSeries.C (n : K) * (ZG i : F_s) ^ (n - 1) := by
                    rw [HahnSeries.single_mul_single, hexp, mul_one,
                        ← HahnSeries.C_apply, HahnSeries.C_one, one_mul]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [Finset.mem_range] at hm
            rw [PowerSeries.coe_mul, PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_pow]
            dsimp only [α_s, j_s]
            rw [mul_pow, p2_single_pow, HahnSeries.ofPowerSeries_C, PowerSeries.coe_X]
            have hexp1 : (((n - 1) * (n - 2) : ℕ) : ℤ) +
                (m : ℤ) * (- ((n - 2 : ℕ) : ℤ)) =
                (((n - 1 - m) * (n - 2) : ℕ) : ℤ) := by
              have hnat : (n - 1 - m) * (n - 2) + m * (n - 2) = (n - 1) * (n - 2) := by
                rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
              have : (((n - 1) * (n - 2) : ℕ) : ℤ) =
                  (((n - 1 - m) * (n - 2) : ℕ) : ℤ) + (m : ℤ) * ((n - 2 : ℕ) : ℤ) := by
                rw [← hnat]; push_cast; ring
              linarith
            have hpowX : (HahnSeries.single 1 (1 : K) : F_s) ^ ((n - 1 - m) * (n - 2)) =
                HahnSeries.single (((n - 1 - m) * (n - 2) : ℕ) : ℤ) (1 : K) := by
              rw [p2_single_pow, mul_one, one_pow]
            rw [hpowX]
            calc
              HahnSeries.single (((n - 1) * (n - 2) : ℕ) : ℤ) (1 : K) *
                  (HahnSeries.C (g₀.derivative.coeff m) *
                    (HahnSeries.single ((m : ℤ) * (- ((n - 2 : ℕ) : ℤ))) (1 ^ m) *
                      (ZG i : F_s) ^ m))
                  = HahnSeries.C (g₀.derivative.coeff m) *
                      (HahnSeries.single (((n - 1) * (n - 2) : ℕ) : ℤ) (1 : K) *
                        HahnSeries.single ((m : ℤ) * (- ((n - 2 : ℕ) : ℤ))) 1) *
                      (ZG i : F_s) ^ m := by rw [one_pow]; ring
              _ = HahnSeries.C (g₀.derivative.coeff m) *
                    HahnSeries.single (((n - 1 - m) * (n - 2) : ℕ) : ℤ) (1 : K) *
                    (ZG i : F_s) ^ m := by
                    rw [HahnSeries.single_mul_single, hexp1, mul_one]
        · dsimp only [u_s]
          rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one,
              ← HahnSeries.C_apply, HahnSeries.C_one]
      rw [hZG_eval i, PowerSeries.coe_zero] at hscale
      have hs_ne : HahnSeries.single (((n - 1) * (n - 2) : ℕ) : ℤ) (1 : K) ≠ 0 := by
        simp
      exact (mul_eq_zero.mp hscale).resolve_left hs_ne
    -- Compute `G(α_s i)` as `s^{-n(n-2)} * W_i` with `W_i : PowerSeries K`
    have hα_s_val : ∀ i : Fin (n - 1),
        ∃ W : PowerSeries K,
          PowerSeries.constantCoeff W = - zG i * ((n - 1 : ℕ) : K) * (n : K)⁻¹ ∧
          (p2_G_poly n f_K j_s u_s).eval (α_s i) =
            HahnSeries.single (- ((n * (n - 2) : ℕ) : ℤ)) (1 : K) * (W : F_s) := by
      intro i
      let W : PowerSeries K :=
        (ZG i) ^ n - ZG i +
          Finset.sum (Finset.range n) (fun k =>
            PowerSeries.C (g₀.coeff k) *
              (PowerSeries.X : PowerSeries K) ^ ((n - k) * (n - 2)) * (ZG i) ^ k)
      have hW_const : PowerSeries.constantCoeff W =
          - zG i * ((n - 1 : ℕ) : K) * (n : K)⁻¹ := by
        dsimp only [W]
        rw [map_add, map_sub, map_pow, hZG_const i, map_sum]
        have hsum0 : Finset.sum (Finset.range n) (fun k =>
            PowerSeries.constantCoeff (PowerSeries.C (g₀.coeff k) *
              (PowerSeries.X : PowerSeries K) ^ ((n - k) * (n - 2)) * (ZG i) ^ k)) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [Finset.mem_range] at hk
          have hpos : (n - k) * (n - 2) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
          simp [zero_pow hpos]
        rw [hsum0, add_zero]
        have hz_eq : (n : K) * (zG i) ^ (n - 1) = 1 := by
          calc
            (n : K) * (zG i) ^ (n - 1) = ((n : K) * (zG i) ^ (n - 1) + -1) + 1 := by ring
            _ = 1 := by rw [(hzG i).2.1, zero_add]
        have hz_pow : (zG i) ^ n = (zG i) * (zG i) ^ (n - 1) := by
          have hsub : n - 1 + 1 = n := by omega
          conv_lhs => rw [← hsub, pow_succ, mul_comm]
        have hcast_diff : (1 : K) - (n : K) = - ((n - 1 : ℕ) : K) := by
          have hsub : (n - 1) + 1 = n := by omega
          conv_lhs => rw [← hsub]
          push_cast
          ring
        apply mul_right_cancel₀ hnK
        calc
          ((zG i) ^ n - zG i) * (n : K)
              = (zG i) * ((n : K) * (zG i) ^ (n - 1) - (n : K)) := by rw [hz_pow]; ring
          _ = (zG i) * (1 - (n : K)) := by rw [hz_eq]
          _ = - zG i * ((n - 1 : ℕ) : K) := by rw [hcast_diff]; ring
          _ = (- zG i * ((n - 1 : ℕ) : K) * (n : K)⁻¹) * (n : K) := by
                rw [mul_assoc, inv_mul_cancel₀ hnK, mul_one]
      refine ⟨W, hW_const, ?_⟩
      have hG_eq : p2_G_poly n f_K j_s u_s = g₀.map j_s - C u_s * X := by
        dsimp only [p2_G_poly, p2_H_poly, g₀]
        rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
        ring
      have hg₀_sum : g₀ = X ^ n + Finset.sum (Finset.range n) (fun k => C (g₀.coeff k) * X ^ k) := by
        conv_lhs => rw [as_sum_range_C_mul_X_pow' g₀ (n := n + 1) (by omega)]
        rw [Finset.sum_range_succ, ← hg₀_deg, ← leadingCoeff, hg₀_monic.leadingCoeff,
            C_1, one_mul, hg₀_deg, add_comm]
      rw [hG_eq, hg₀_sum, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_sum]
      simp only [eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C, p2_eval_finset_sum,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      dsimp only [W]
      rw [PowerSeries.coe_add, PowerSeries.coe_sub, PowerSeries.coe_pow,
          show (((Finset.sum (Finset.range n) _) : PowerSeries K) : F_s) = _ from
            map_sum (HahnSeries.ofPowerSeries ℤ K) _ _]
      simp only [PowerSeries.coe_mul, PowerSeries.coe_pow]
      rw [mul_add, mul_sub]
      have hterm1 : (α_s i) ^ n =
          HahnSeries.single (- ((n * (n - 2) : ℕ) : ℤ)) (1 : K) * (ZG i : F_s) ^ n := by
        dsimp only [α_s]
        rw [mul_pow, p2_single_pow, one_pow]
        congr 2; push_cast; ring
      have hterm2 : u_s * α_s i =
          HahnSeries.single (- ((n * (n - 2) : ℕ) : ℤ)) (1 : K) * (ZG i : F_s) := by
        dsimp only [u_s, α_s]
        rw [← mul_assoc, HahnSeries.single_mul_single, one_mul]
        congr 2
        have hnat : (n - 1) * (n - 2) + (n - 2) = n * (n - 2) := by
          have h1 : (n - 1) + 1 = n := by omega
          calc
            (n - 1) * (n - 2) + (n - 2) = ((n - 1) + 1) * (n - 2) := by ring
            _ = n * (n - 2) := by rw [h1]
        rw [← hnat]; push_cast; ring
      have hterm3 :
          Finset.sum (Finset.range n) (fun k => j_s (g₀.coeff k) * (α_s i) ^ k) =
          HahnSeries.single (- ((n * (n - 2) : ℕ) : ℤ)) (1 : K) *
            Finset.sum (Finset.range n) (fun k =>
              ((PowerSeries.C (g₀.coeff k) : PowerSeries K) : F_s) *
                ((PowerSeries.X : PowerSeries K) : F_s) ^ ((n - k) * (n - 2)) *
                (ZG i : F_s) ^ k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        dsimp only [α_s, j_s]
        rw [mul_pow, p2_single_pow, one_pow, HahnSeries.ofPowerSeries_C, PowerSeries.coe_X,
            p2_single_pow, mul_one, one_pow]
        have hexp : - ((n * (n - 2) : ℕ) : ℤ) + (((n - k) * (n - 2) : ℕ) : ℤ) =
            (k : ℤ) * (- ((n - 2 : ℕ) : ℤ)) := by
          have hnat : (n - k) * (n - 2) + k * (n - 2) = n * (n - 2) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have : ((n * (n - 2) : ℕ) : ℤ) =
              (((n - k) * (n - 2) : ℕ) : ℤ) + (k : ℤ) * ((n - 2 : ℕ) : ℤ) := by
            rw [← hnat]; push_cast; ring
          linarith
        calc
          HahnSeries.C (g₀.coeff k) *
              (HahnSeries.single ((k : ℤ) * (- ((n - 2 : ℕ) : ℤ))) 1 * (ZG i : F_s) ^ k)
              = HahnSeries.C (g₀.coeff k) *
                  (HahnSeries.single (- ((n * (n - 2) : ℕ) : ℤ)) 1 *
                    HahnSeries.single (((n - k) * (n - 2) : ℕ) : ℤ) 1) *
                  (ZG i : F_s) ^ k := by
                rw [HahnSeries.single_mul_single, hexp, mul_one]; ring
          _ = HahnSeries.single (- ((n * (n - 2) : ℕ) : ℤ)) 1 *
                (HahnSeries.C (g₀.coeff k) *
                  HahnSeries.single (((n - k) * (n - 2) : ℕ) : ℤ) 1 *
                  (ZG i : F_s) ^ k) := by ring
      rw [hterm1, hterm2, hterm3]
      ring
    -- Factor `H'` and `G'` over `LaurentSeries K` and verify all `2n - 3` critical values differ
    obtain ⟨_, _, hH'_s_deg, hH'_s_lc, _, _, hG'_s_deg, hG'_s_lc⟩ :=
      p2_HG_monic_deriv n hn hnK hn1K f_K hf_K_monic hf_K_deg j_s u_s
    have hβ_fac : (p2_H_poly n u_s).derivative =
        C (j_s ((n - 1 : ℕ) : K)) *
          Finset.prod Finset.univ (fun i : Fin (n - 2) => X - C (β_s i)) :=
      p2_eq_C_mul_prod_of_roots _ hH'_s_deg (p2_ringHom_map_ne_zero j_s hn1K) hH'_s_lc hβ_s_inj hβ_s_root
    have hα_fac : (p2_G_poly n f_K j_s u_s).derivative =
        C (j_s (n : K)) *
          Finset.prod Finset.univ (fun i : Fin (n - 1) => X - C (α_s i)) :=
      p2_eq_C_mul_prod_of_roots _ hG'_s_deg (p2_ringHom_map_ne_zero j_s hnK) hG'_s_lc hα_s_inj hα_s_root
    have hDs_eq : D.map (Polynomial.eval₂RingHom j_s u_s) =
        C (j_s c₀) *
          Finset.prod Finset.univ (fun r : Fin ((n - 2) + (n - 1)) =>
            X - C (Sum.elim (fun i => - (p2_H_poly n u_s).eval (β_s i))
                            (fun i => (p2_G_poly n f_K j_s u_s).eval (α_s i))
                            (finSumFinEquiv.symm r))) := by
      rw [hSpecD j_s u_s, p2_eval_D_of_splits n hn f_K hf_K_deg.le j_s u_s β_s hβ_fac α_s hα_fac,
          mul_assoc]
      congr 1
      symm
      rw [Equiv.prod_comp finSumFinEquiv.symm
          (fun s => X - C (Sum.elim (fun i => - (p2_H_poly n u_s).eval (β_s i))
                                    (fun i => (p2_G_poly n f_K j_s u_s).eval (α_s i)) s)),
          Fintype.prod_sum_type]
      simp
    have hv_inj : Function.Injective
        (fun r : Fin ((n - 2) + (n - 1)) =>
          Sum.elim (fun i => - (p2_H_poly n u_s).eval (β_s i))
                   (fun i => (p2_G_poly n f_K j_s u_s).eval (α_s i))
                   (finSumFinEquiv.symm r)) := by
      intro r₁ r₂ hEqv
      dsimp only at hEqv
      suffices finSumFinEquiv.symm r₁ = finSumFinEquiv.symm r₂ from
        finSumFinEquiv.symm.injective this
      have hH_coeff_ne : ∀ i : Fin (n - 2),
          (- (p2_H_poly n u_s).eval (β_s i)).coeff (- (((n - 1) ^ 2 : ℕ) : ℤ)) ≠ 0 := by
        intro i
        rw [hβ_s_val i]
        simp only [HahnSeries.coeff_single, ↓reduceIte]
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (hyH i).1) hn2K) (inv_ne_zero hn1K)
      have hG_coeff_zero : ∀ i : Fin (n - 1),
          ((p2_G_poly n f_K j_s u_s).eval (α_s i)).coeff (- (((n - 1) ^ 2 : ℕ) : ℤ)) = 0 := by
        intro i
        obtain ⟨W, _, hWi⟩ := hα_s_val i
        rw [hWi]
        have hidx : - (((n - 1) ^ 2 : ℕ) : ℤ) =
            (-1 : ℤ) + (- ((n * (n - 2) : ℕ) : ℤ)) := by
          have hnat : n * (n - 2) + 1 = (n - 1) ^ 2 := by
            have : 3 ≤ n := hn
            zify [show 2 ≤ n by omega, show 1 ≤ n by omega]
            ring
          rw [← hnat]; push_cast; ring
        rw [hidx, HahnSeries.coeff_single_mul_add, one_mul, PowerSeries.coeff_coe,
            if_pos (by decide : (-1 : ℤ) < 0)]
      rcases h1 : finSumFinEquiv.symm r₁ with i₁ | i₁ <;>
        rcases h2 : finSumFinEquiv.symm r₂ with i₂ | i₂
      · rw [h1, h2] at hEqv
        dsimp only [Sum.elim_inl] at hEqv
        have hc := congr_arg (fun x : F_s => x.coeff (- (((n - 1) ^ 2 : ℕ) : ℤ))) hEqv
        rw [hβ_s_val i₁, hβ_s_val i₂] at hc
        simp only [HahnSeries.coeff_single, ↓reduceIte] at hc
        have hmul : - yH i₁ = - yH i₂ :=
          mul_right_cancel₀ hn2K (mul_right_cancel₀ (inv_ne_zero hn1K) hc)
        exact congr_arg Sum.inl (hyH_inj (neg_inj.mp hmul))
      · rw [h1, h2] at hEqv
        dsimp only [Sum.elim_inl, Sum.elim_inr] at hEqv
        have hc := congr_arg (fun x : F_s => x.coeff (- (((n - 1) ^ 2 : ℕ) : ℤ))) hEqv
        rw [hG_coeff_zero i₂] at hc
        exact False.elim (hH_coeff_ne i₁ hc)
      · rw [h1, h2] at hEqv
        dsimp only [Sum.elim_inl, Sum.elim_inr] at hEqv
        have hc := congr_arg (fun x : F_s => x.coeff (- (((n - 1) ^ 2 : ℕ) : ℤ))) hEqv
        rw [hG_coeff_zero i₁] at hc
        exact False.elim (hH_coeff_ne i₂ hc.symm)
      · rw [h1, h2] at hEqv
        dsimp only [Sum.elim_inr] at hEqv
        obtain ⟨W₁, hW₁_c, hW₁⟩ := hα_s_val i₁
        obtain ⟨W₂, hW₂_c, hW₂⟩ := hα_s_val i₂
        rw [hW₁, hW₂] at hEqv
        have hc := congr_arg (fun x : F_s => x.coeff (- ((n * (n - 2) : ℕ) : ℤ))) hEqv
        have hsimpW : ∀ W : PowerSeries K,
            (HahnSeries.single (- ((n * (n - 2) : ℕ) : ℤ)) (1 : K) * (W : F_s)).coeff
              (- ((n * (n - 2) : ℕ) : ℤ)) = PowerSeries.constantCoeff W := by
          intro W
          have hmul0 : (HahnSeries.single (- ((n * (n - 2) : ℕ) : ℤ)) (1 : K) * (W : F_s)).coeff
              (((0 : ℕ) : ℤ) + (- ((n * (n - 2) : ℕ) : ℤ))) =
              PowerSeries.constantCoeff W := by
            rw [HahnSeries.coeff_single_mul_add, one_mul, LaurentSeries.coeff_coe_powerSeries,
                PowerSeries.coeff_zero_eq_constantCoeff]
          simpa only [Nat.cast_zero, zero_add] using hmul0
        rw [hsimpW W₁, hsimpW W₂, hW₁_c, hW₂_c] at hc
        have hmul : - zG i₁ = - zG i₂ :=
          mul_right_cancel₀ hn1K (mul_right_cancel₀ (inv_ne_zero hnK) hc)
        exact congr_arg Sum.inr (hzG_inj (neg_inj.mp hmul))
    have hDs_sep : (D.map (Polynomial.eval₂RingHom j_s u_s)).Separable := by
      rw [hDs_eq]
      exact p2_separable_of_injective_prod (p2_ringHom_map_ne_zero j_s hc₀) hv_inj
    obtain ⟨hDs_deg, hDs'_deg⟩ := hMapD_deg j_s u_s
    have hRes_ne : Polynomial.resultant
        (D.map (Polynomial.eval₂RingHom j_s u_s))
        ((D.map (Polynomial.eval₂RingHom j_s u_s)).derivative)
        (2 * n - 3) (2 * n - 4) ≠ 0 := by
      have h1 := resultant_ne_zero _ _ hDs_sep
      rwa [Polynomial.resultant, hDs_deg, hDs'_deg, ← Polynomial.resultant] at h1
    intro hE0
    apply hRes_ne
    rw [← hSpecE j_s u_s, hE0, eval₂_zero]
  -- Step 2e: Choose `u₀ : ZMod q` with `E.eval (algebraMap (ZMod q) K u₀) ≠ 0`
  have hu₀_ex : ∃ u₀ : ZMod q, E.eval (algebraMap (ZMod q) K u₀) ≠ 0 := by
    by_contra h_all
    push_neg at h_all
    have hsub : (Finset.univ : Finset (ZMod q)).image (algebraMap (ZMod q) K) ⊆
        E.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u₀, _, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hE_ne_zero, IsRoot.def]
      exact h_all u₀
    have hcard1 : ((Finset.univ : Finset (ZMod q)).image (algebraMap (ZMod q) K)).card = q := by
      rw [Finset.card_image_of_injective _ (algebraMap (ZMod q) K).injective,
          Finset.card_univ, ZMod.card q]
    have hcard2 : E.roots.toFinset.card ≤ (4 * n - 7) * (4 * n - 4) :=
      (Multiset.toFinset_card_le _).trans ((card_roots' E).trans hE_deg)
    have hle := (Finset.card_le_card hsub).trans hcard2
    rw [hcard1] at hle
    exact not_lt_of_ge hle hE_lt_q
  obtain ⟨u₀, hu₀⟩ := hu₀_ex
  let uK : K := algebraMap (ZMod q) K u₀
  let H : Polynomial (ZMod q) := X ^ (n - 1) + C u₀ * X
  let G : Polynomial (ZMod q) := f - H
  have hHK_eq : H.map (algebraMap (ZMod q) K) = p2_H_poly n uK := by
    simp [H, p2_H_poly, uK]
  have hGK_eq : G.map (algebraMap (ZMod q) K) = p2_G_poly n f_K (RingHom.id K) uK := by
    simp [G, p2_G_poly, hHK_eq, f_K]
  -- Properties of H, G over ZMod q and K
  have hH_lt_q : (C u₀ * (X : Polynomial (ZMod q))).natDegree <
      ((X : Polynomial (ZMod q)) ^ (n - 1)).natDegree := by
    rw [natDegree_X_pow]
    exact natDegree_mul_le.trans_lt (by simp; omega)
  have hH_monic : H.Monic := (monic_X_pow (n - 1)).add_of_left (degree_lt_degree hH_lt_q)
  have hH_deg : H.natDegree = n - 1 := by
    dsimp only [H]
    rw [natDegree_add_eq_left_of_natDegree_lt hH_lt_q, natDegree_X_pow]
  have hG_lt_q : H.natDegree < f.natDegree := by rw [hH_deg, hf_deg]; omega
  have hG_monic : G.Monic := hf_monic.sub_of_left (degree_lt_degree hG_lt_q)
  have hG_deg : G.natDegree = n := by
    dsimp only [G]
    rw [natDegree_sub_eq_left_of_natDegree_lt hG_lt_q, hf_deg]
  have hGH_sum : G + H = f := sub_add_cancel f H
  -- Deduce `Separable` of `D` at `uK`, hence simple roots of `G', H'` and distinct critical values
  obtain ⟨_, _, hH'K_deg, hH'K_lc, _, _, hG'K_deg, hG'K_lc⟩ :=
    p2_HG_monic_deriv n hn hnK hn1K f_K hf_K_monic hf_K_deg (RingHom.id K) uK
  have hH'K_ne : (p2_H_poly n uK).derivative ≠ 0 := leadingCoeff_ne_zero.mp (hH'K_lc ▸ hn1K)
  have hG'K_ne : (p2_G_poly n f_K (RingHom.id K) uK).derivative ≠ 0 :=
    leadingCoeff_ne_zero.mp (hG'K_lc ▸ hnK)
  obtain ⟨βK, hβK⟩ := p2_splits_tuple _ hH'K_ne hH'K_deg
  obtain ⟨αK, hαK⟩ := p2_splits_tuple _ hG'K_ne hG'K_deg
  rw [hH'K_lc] at hβK
  rw [hG'K_lc] at hαK
  have hDuK_sep : (D.map (Polynomial.eval₂RingHom (RingHom.id K) uK)).Separable := by
    obtain ⟨hDu_deg, hDu'_deg⟩ := hMapD_deg (RingHom.id K) uK
    have hRes_ne : Polynomial.resultant
        (D.map (Polynomial.eval₂RingHom (RingHom.id K) uK))
        ((D.map (Polynomial.eval₂RingHom (RingHom.id K) uK)).derivative) ≠ 0 := by
      rw [Polynomial.resultant, hDu_deg, hDu'_deg, ← Polynomial.resultant,
          ← hSpecE (RingHom.id K) uK]
      simpa using hu₀
    rw [Separable]
    by_contra hnot
    apply hRes_ne
    rw [resultant_eq_zero_iff]
    exact ⟨Or.inl (fun h0 => by rw [h0, natDegree_zero] at hDu_deg; omega), hnot⟩
  have hDuK_prod : D.map (Polynomial.eval₂RingHom (RingHom.id K) uK) =
      C c₀ *
        Finset.prod Finset.univ (fun r : Fin ((n - 2) + (n - 1)) =>
          X - C (Sum.elim (fun i => - (p2_H_poly n uK).eval (βK i))
                          (fun i => (p2_G_poly n f_K (RingHom.id K) uK).eval (αK i))
                          (finSumFinEquiv.symm r))) := by
    rw [hSpecD (RingHom.id K) uK,
        p2_eval_D_of_splits n hn f_K hf_K_deg.le (RingHom.id K) uK βK hβK αK hαK,
        mul_assoc]
    congr 1
    symm
    rw [Equiv.prod_comp finSumFinEquiv.symm
        (fun s => X - C (Sum.elim (fun i => - (p2_H_poly n uK).eval (βK i))
                                  (fun i => (p2_G_poly n f_K (RingHom.id K) uK).eval (αK i)) s)),
        Fintype.prod_sum_type]
    simp
  have hvK_inj : Function.Injective
      (fun r : Fin ((n - 2) + (n - 1)) =>
        Sum.elim (fun i => - (p2_H_poly n uK).eval (βK i))
                 (fun i => (p2_G_poly n f_K (RingHom.id K) uK).eval (αK i))
                 (finSumFinEquiv.symm r)) := by
    rw [hDuK_prod] at hDuK_sep
    exact p2_injective_of_separable_prod hDuK_sep
  have hβK_val_inj : Function.Injective (fun i : Fin (n - 2) => (p2_H_poly n uK).eval (βK i)) := by
    intro i₁ i₂ h
    have h1 : finSumFinEquiv (Sum.inl i₁ : Fin (n - 2) ⊕ Fin (n - 1)) =
        finSumFinEquiv (Sum.inl i₂ : Fin (n - 2) ⊕ Fin (n - 1)) := by
      apply hvK_inj
      simp [h]
    exact Sum.inl.inj (finSumFinEquiv.injective h1)
  have hαK_val_inj : Function.Injective
      (fun i : Fin (n - 1) => (p2_G_poly n f_K (RingHom.id K) uK).eval (αK i)) := by
    intro i₁ i₂ h
    have h1 : finSumFinEquiv (Sum.inr i₁ : Fin (n - 2) ⊕ Fin (n - 1)) =
        finSumFinEquiv (Sum.inr i₂ : Fin (n - 2) ⊕ Fin (n - 1)) := by
      apply hvK_inj
      simp [h]
    exact Sum.inr.inj (finSumFinEquiv.injective h1)
  have hCross_ne : ∀ (i : Fin (n - 1)) (j : Fin (n - 2)),
      (p2_G_poly n f_K (RingHom.id K) uK).eval (αK i) ≠ - (p2_H_poly n uK).eval (βK j) := by
    intro i j h
    have h1 : finSumFinEquiv (Sum.inr i) = finSumFinEquiv (Sum.inl j) := by
      apply hvK_inj
      simp [h]
    exact Sum.inr_ne_inl (finSumFinEquiv.injective h1)
  have hβK_inj : Function.Injective βK := fun i₁ i₂ h => hβK_val_inj (by dsimp only; rw [h])
  have hαK_inj : Function.Injective αK := fun i₁ i₂ h => hαK_val_inj (by dsimp only; rw [h])
  have hH'K_sep : ((H.map (algebraMap (ZMod q) K)).derivative).Separable := by
    rw [hHK_eq, hβK]
    exact p2_separable_of_injective_prod hn1K hβK_inj
  have hG'K_sep : ((G.map (algebraMap (ZMod q) K)).derivative).Separable := by
    rw [hGK_eq, hαK]
    exact p2_separable_of_injective_prod hnK hαK_inj
  have hβK_mem : ∀ c : K, ((H.map (algebraMap (ZMod q) K)).derivative).eval c = 0 →
      ∃ j : Fin (n - 2), c = βK j := by
    intro c hc
    rw [hHK_eq, hβK, eval_mul, eval_C, mul_eq_zero, eval_prod, Finset.prod_eq_zero_iff] at hc
    rcases hc.resolve_left hn1K with ⟨j, _, hj⟩
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
    exact ⟨j, hj⟩
  have hαK_mem : ∀ c : K, ((G.map (algebraMap (ZMod q) K)).derivative).eval c = 0 →
      ∃ i : Fin (n - 1), c = αK i := by
    intro c hc
    rw [hGK_eq, hαK, eval_mul, eval_C, mul_eq_zero, eval_prod, Finset.prod_eq_zero_iff] at hc
    rcases hc.resolve_left hnK with ⟨i, _, hi⟩
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
    exact ⟨i, hi⟩
  -- Define `BadGH : Finset (ZMod q)` as preimage of the `≤ 2n - 3` critical values in `K`
  let CritSet : Finset K :=
    (Finset.univ.image (fun i : Fin (n - 1) => (G.map (algebraMap (ZMod q) K)).eval (αK i))) ∪
    (Finset.univ.image (fun j : Fin (n - 2) => - (H.map (algebraMap (ZMod q) K)).eval (βK j)))
  let BadGH : Finset (ZMod q) :=
    Finset.univ.filter (fun t : ZMod q => algebraMap (ZMod q) K t ∈ CritSet)
  have hCrit_card : CritSet.card ≤ 2 * n - 3 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (Finset.univ.image
        (fun i : Fin (n - 1) => (G.map (algebraMap (ZMod q) K)).eval (αK i))).card ≤ n - 1 :=
      Finset.card_image_le.trans (by simp)
    have h2 : (Finset.univ.image
        (fun j : Fin (n - 2) => - (H.map (algebraMap (ZMod q) K)).eval (βK j))).card ≤ n - 2 :=
      Finset.card_image_le.trans (by simp)
    omega
  have hBad_card : BadGH.card ≤ 2 * n - 3 := by
    have hsub : BadGH.image (algebraMap (ZMod q) K) ⊆ CritSet := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      exact (Finset.mem_filter.mp ht).2
    rw [← Finset.card_image_of_injective BadGH (algebraMap (ZMod q) K).injective]
    exact (Finset.card_le_card hsub).trans hCrit_card
  have hBad_sep : ∀ t : ZMod q, t ∉ BadGH →
      (G - Polynomial.C t).Separable ∧ (H + Polynomial.C t).Separable := by
    intro t ht
    have ht_not : algebraMap (ZMod q) K t ∉ CritSet := by
      simpa [BadGH] using ht
    constructor
    · rw [← separable_map (algebraMap (ZMod q) K)]
      have hne0 : ((G - C t).map (algebraMap (ZMod q) K)) ≠ 0 :=
        ((hG_monic.sub_of_left (by
          apply degree_C_le.trans_lt
          rw [degree_eq_natDegree hG_monic.ne_zero, hG_deg]
          exact Nat.cast_pos.mpr (by omega))).map _).ne_zero
      refine p2_separable_of_no_double_root hne0 fun c hc => ?_
      intro hder
      rw [Polynomial.map_sub, Polynomial.map_C, derivative_sub, derivative_C, sub_zero] at hder
      obtain ⟨i, rfl⟩ := hαK_mem c hder
      rw [Polynomial.map_sub, Polynomial.map_C, eval_sub, eval_C, sub_eq_zero] at hc
      apply ht_not
      rw [← hc]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · rw [← separable_map (algebraMap (ZMod q) K)]
      have hne0 : ((H + C t).map (algebraMap (ZMod q) K)) ≠ 0 :=
        ((hH_monic.add_of_left (by
          apply degree_C_le.trans_lt
          rw [degree_eq_natDegree hH_monic.ne_zero, hH_deg]
          exact Nat.cast_pos.mpr (by omega))).map _).ne_zero
      refine p2_separable_of_no_double_root hne0 fun c hc => ?_
      intro hder
      rw [Polynomial.map_add, Polynomial.map_C, derivative_add, derivative_C, add_zero] at hder
      obtain ⟨j, rfl⟩ := hβK_mem c hder
      rw [Polynomial.map_add, Polynomial.map_C, eval_add, eval_C, add_eq_zero_iff_neg_eq] at hc
      apply ht_not
      rw [← hc]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  refine ⟨G, H, BadGH, hG_monic, hG_deg, hH_monic, hH_deg, hGH_sum, hBad_card, hBad_sep,
          hG'K_sep, hGK_eq ▸ hG'K_deg, hH'K_sep, hHK_eq ▸ hH'K_deg, ?_, ?_, ?_⟩
  · intro c₁ c₂ hc₁ hc₂ hev
    obtain ⟨i₁, rfl⟩ := hαK_mem c₁ hc₁
    obtain ⟨i₂, rfl⟩ := hαK_mem c₂ hc₂
    rw [hGK_eq] at hev
    exact congr_arg αK (hαK_val_inj hev)
  · intro c₁ c₂ hc₁ hc₂ hev
    obtain ⟨j₁, rfl⟩ := hβK_mem c₁ hc₁
    obtain ⟨j₂, rfl⟩ := hβK_mem c₂ hc₂
    rw [hHK_eq] at hev
    exact congr_arg βK (hβK_val_inj hev)
  · intro c₁ c₂ hc₁ hc₂
    obtain ⟨i, rfl⟩ := hαK_mem c₁ hc₁
    obtain ⟨j, rfl⟩ := hβK_mem c₂ hc₂
    rw [hGK_eq, hHK_eq]
    exact hCross_ne i j

/-! ### Section 3: Difference-Quotient Irreducibility and Single-Side 2-Transitivity (Lemma 3) -/


end BenderTrack2
