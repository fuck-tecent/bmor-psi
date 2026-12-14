import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ZeroEst.SkewInj

/-!
# Valuation Extension, Discriminant Order Bound, and No-Loss Resultant Order Lemma

Over `R₀ = Polynomial ℂ`, for any admissible prime `𝔭` of dimension `m ≤ 2`:
1. Abstract discrete-valuation helpers (`expZ`, `zOrd`, Gauss's lemma `polyVal_splitProd`,
   and telescoping difference bound `val_eval_sub_le`).
2. `abstract_delta_bound` and `abstract_resultant_bound`: proved over an abstract field `L`
   with a `ZMult0`-valuation.
3. Dedekind-domain valuation extension on a finite splitting extension `L_q / K_q` of
   `A_q = PowerSeries (FractionRing (MvPolynomial (Fin m × Fin 6) ℂ))`.
4. Main theorems:
   - `chowOrd_le_of_mem_delta`: if `Δ̃ = X 2 ^ 3 - X 0 * X 3 ^ 2 ∈ 𝔭`, then
     `chowOrd h𝔭 hdim ≤ 3 * polyZDeg (chowForm h𝔭 hdim) + chowDeg h𝔭 hdim`.
   - `resultant_order_ge`: if `Q ∉ 𝔭` is homogeneous of degree `D ≥ 1` and there exists
     nonzero homogeneous `G ∈ 𝔭` of degree `dG ≤ D` with `(evalPQR4 G).order ≤ (evalPQR4 Q).order`,
     then `chowOrd h𝔭 hdim ≤ psPolyOrd (evalSkew m (resultant h𝔭 hdim hQ_hom))`.
   - `chowOrd_descent` & `chowOrd_dim0_le`: combined order + Bézout descent.
-/

namespace Nesterenko1996.ZeroEst

open MvPolynomial Nesterenko1996.ChowForm

section PluckerAndExpZ

/-- The 6 Plücker coordinates of two 4-vectors `v, w : Fin 4 → A`. -/
def plucker {A : Type*} [CommRing A] (v w : Fin 4 → A) : Fin 6 → A
  | 0 => v 1 * w 0 - v 0 * w 1
  | 1 => v 2 * w 0 - v 0 * w 2
  | 2 => v 3 * w 0 - v 0 * w 3
  | 3 => v 2 * w 1 - v 1 * w 2
  | 4 => v 3 * w 1 - v 1 * w 3
  | 5 => v 3 * w 2 - v 2 * w 3

lemma skewVec_dot_eq_sum_plucker {A : Type*} [CommRing A] (s : Fin 6 → A) (v w : Fin 4 → A) :
    ∑ k : Fin 4, skewVec s v k * w k = ∑ r : Fin 6, s r * plucker v w r := by
  rw [skewVec_dot_eq, Fin.sum_univ_six]
  rfl

lemma plucker_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (v w : Fin 4 → A) (r : Fin 6) :
    f (plucker v w r) = plucker (fun k => f (v k)) (fun k => f (w k)) r := by
  fin_cases r <;> simp [plucker]

/-- Shorthand `ZMult0 := WithZero (Multiplicative ℤ)` and `expZ n`. -/
abbrev ZMult0 := WithZero (Multiplicative ℤ)

def expZ (n : ℤ) : ZMult0 := WithZero.coe (Multiplicative.ofAdd n)

lemma expZ_zero : expZ 0 = 1 := rfl

lemma expZ_add (a b : ℤ) : expZ (a + b) = expZ a * expZ b := by
  simp [expZ, ofAdd_add, WithZero.coe_mul]

lemma expZ_le_iff (a b : ℤ) : expZ a ≤ expZ b ↔ a ≤ b := by
  simp [expZ]

lemma expZ_eq_iff (a b : ℤ) : expZ a = expZ b ↔ a = b := by
  simp [expZ]

lemma expZ_ne_zero (a : ℤ) : expZ a ≠ 0 := WithZero.coe_ne_zero

lemma expZ_pow (a : ℤ) (n : ℕ) : (expZ a) ^ n = expZ ((n : ℤ) * a) := by
  induction n with
  | zero => simp [expZ_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← expZ_add]
    congr 1
    push_cast
    ring

end PluckerAndExpZ

section AbstractValuation

variable {L : Type*} [Field L]

/-- Additive integer order of a `ZMult0`-valued valuation on a field `L`. -/
noncomputable def zOrd (val : Valuation L ZMult0) (x : L) : ℤ :=
  match val x with
  | 0 => 0
  | WithZero.coe a => -(Multiplicative.toAdd a)

lemma zOrd_spec (val : Valuation L ZMult0) {x : L} (hx : x ≠ 0) :
    val x = expZ (-zOrd val x) := by
  have hv : val x ≠ 0 := by
    intro h0; exact hx ((Valuation.zero_iff val).mp h0)
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp hv
  rw [zOrd, ← ha]
  simp only [expZ, neg_neg, ofAdd_toAdd]

lemma zOrd_eq_of_val_eq (val : Valuation L ZMult0) {x : L} {n : ℤ}
    (h : val x = expZ (-n)) : zOrd val x = n := by
  have hx : x ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h
    exact expZ_ne_zero _ h.symm
  have h1 := (zOrd_spec val hx).symm.trans h
  have h2 := (expZ_eq_iff _ _).mp h1
  omega

lemma zOrd_le_iff (val : Valuation L ZMult0) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    zOrd val x ≤ zOrd val y ↔ val y ≤ val x := by
  rw [zOrd_spec val hx, zOrd_spec val hy, expZ_le_iff]
  omega

lemma zOrd_one (val : Valuation L ZMult0) : zOrd val 1 = 0 :=
  zOrd_eq_of_val_eq val (by rw [map_one, neg_zero, expZ_zero])

lemma zOrd_mul (val : Valuation L ZMult0) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    zOrd val (x * y) = zOrd val x + zOrd val y := by
  refine zOrd_eq_of_val_eq val ?_
  rw [map_mul, zOrd_spec val hx, zOrd_spec val hy, ← expZ_add]
  congr 1; ring

lemma zOrd_prod {ι : Type*} (val : Valuation L ZMult0) (s : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    zOrd val (∏ i ∈ s, f i) = ∑ i ∈ s, zOrd val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, zOrd_one]
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    have ha : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [zOrd_mul val ha hs, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma zOrd_pow (val : Valuation L ZMult0) {x : L} (hx : x ≠ 0) (n : ℕ) :
    zOrd val (x ^ n) = (n : ℤ) * zOrd val x := by
  refine zOrd_eq_of_val_eq val ?_
  rw [map_pow, zOrd_spec val hx, expZ_pow]
  congr 1; ring

lemma zOrd_nonneg_of_le_one (val : Valuation L ZMult0) {x : L} (hx : x ≠ 0) (h : val x ≤ 1) :
    0 ≤ zOrd val x := by
  rw [zOrd_spec val hx, ← expZ_zero, expZ_le_iff] at h
  omega

/-- Gauss's lemma for a product of linear forms in `MvPolynomial (Fin 6) L`. -/
lemma polyVal_splitProd {ι : Type*} [Fintype ι] (val : Valuation L ZMult0)
    {c : L} (_hc : c ≠ 0) {a : ι → Fin 6 → L} (ha : ∀ σ, ∃ r : Fin 6, a σ r ≠ 0) :
    ∃ b : ι → L,
      (∀ σ, b σ ≠ 0) ∧
      (∀ σ r, val (a σ r) ≤ val (b σ)) ∧
      (∀ σ, ∃ r, b σ = a σ r) ∧
      let P : MvPolynomial (Fin 6) L :=
        MvPolynomial.C c * ∏ σ : ι, ∑ r : Fin 6, MvPolynomial.X r * MvPolynomial.C (a σ r)
      (∀ u : Fin 6 →₀ ℕ, val (P.coeff u) ≤ val (c * ∏ σ : ι, b σ)) ∧
      (∃ u₀ : Fin 6 →₀ ℕ, val (P.coeff u₀) = val (c * ∏ σ : ι, b σ)) := by
  classical
  have hmax : ∀ σ : ι, ∃ r₀ : Fin 6, ∀ r : Fin 6, val (a σ r) ≤ val (a σ r₀) := fun σ => by
    obtain ⟨r₀, _, hr₀⟩ := Finset.exists_max_image Finset.univ (fun r => val (a σ r))
      Finset.univ_nonempty
    exact ⟨r₀, fun r => hr₀ r (Finset.mem_univ r)⟩
  let rOf : ι → Fin 6 := fun σ => Classical.choose (hmax σ)
  have hrOf_max : ∀ σ r, val (a σ r) ≤ val (a σ (rOf σ)) := fun σ =>
    Classical.choose_spec (hmax σ)
  let b : ι → L := fun σ => a σ (rOf σ)
  have hb_ne : ∀ σ, b σ ≠ 0 := fun σ h0 => by
    obtain ⟨r, hr⟩ := ha σ
    have hle := hrOf_max σ r
    rw [show a σ (rOf σ) = 0 from h0, map_zero] at hle
    exact hr ((Valuation.zero_iff val).mp (le_antisymm hle zero_le))
  -- Work in the valuation ring `O := val.valuationSubring` and its residue field `k_res`!
  let O : ValuationSubring L := val.valuationSubring
  let qO : ι → Fin 6 → O := fun σ r =>
    ⟨a σ r / b σ, by
      change val (a σ r / b σ) ≤ 1
      rw [map_div₀]
      have hpos : 0 < val (b σ) :=
        zero_lt_iff.mpr fun h0 => hb_ne σ ((Valuation.zero_iff val).mp h0)
      exact (div_le_one₀ hpos).mpr (hrOf_max σ r)⟩
  let Q : MvPolynomial (Fin 6) O :=
    ∏ σ : ι, ∑ r : Fin 6, MvPolynomial.X r * MvPolynomial.C (qO σ r)
  let P : MvPolynomial (Fin 6) L :=
    MvPolynomial.C c * ∏ σ : ι, ∑ r : Fin 6, MvPolynomial.X r * MvPolynomial.C (a σ r)
  have hP_eq : P = MvPolynomial.C (c * ∏ σ : ι, b σ) * Q.map O.subtype := by
    dsimp only [P, Q]
    rw [map_mul, mul_assoc, map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine congr_arg (MvPolynomial.C c * ·) (Finset.prod_congr rfl fun σ _ => ?_)
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
    have hsub : O.subtype (qO σ r) = a σ r / b σ := rfl
    rw [hsub]
    refine (?_ : MvPolynomial.C (b σ) * (MvPolynomial.X r * MvPolynomial.C (a σ r / b σ)) =
      MvPolynomial.X r * MvPolynomial.C (a σ r)).symm
    calc MvPolynomial.C (b σ) * (MvPolynomial.X r * MvPolynomial.C (a σ r / b σ))
        = MvPolynomial.X r * (MvPolynomial.C (b σ) * MvPolynomial.C (a σ r / b σ)) := by ring
      _ = MvPolynomial.X r * MvPolynomial.C (b σ * (a σ r / b σ)) := by rw [map_mul]
      _ = MvPolynomial.X r * MvPolynomial.C (a σ r) := by rw [mul_div_cancel₀ _ (hb_ne σ)]
  -- Map `Q` to `MvPolynomial (Fin 6) (IsLocalRing.ResidueField O)` — nonzero product in a domain!
  let res := IsLocalRing.residue O
  have hQ_res_ne : Q.map res ≠ 0 := by
    dsimp only [Q]
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun σ _ h0 => ?_
    have hc0 := congr_arg (fun f : MvPolynomial (Fin 6) (IsLocalRing.ResidueField O) =>
      f.coeff (Finsupp.single (rOf σ) 1)) h0
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_sum,
      MvPolynomial.coeff_sum, Finset.sum_eq_single (rOf σ)] at hc0
    · rw [map_mul, MvPolynomial.map_X, MvPolynomial.map_C, mul_comm,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        ite_eq_left_iff.mpr fun h => (h rfl).elim, mul_one] at hc0
      have hq1 : qO σ (rOf σ) = 1 := Subtype.ext (div_self (hb_ne σ))
      rw [hq1, map_one] at hc0
      exact one_ne_zero hc0
    · intro r _ hne
      rw [map_mul, MvPolynomial.map_X, MvPolynomial.map_C, mul_comm,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        ite_eq_right_iff.mpr fun h => (hne (Finsupp.single_left_injective one_ne_zero h)).elim,
        mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  obtain ⟨u₀, hu₀⟩ := MvPolynomial.support_nonempty.mpr hQ_res_ne
  have hQu₀_res_ne : res (Q.coeff u₀) ≠ 0 := by
    rw [← MvPolynomial.coeff_map]; exact Finsupp.mem_support_iff.mp hu₀
  have hQu₀_unit : IsUnit (Q.coeff u₀) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    exact hQu₀_res_ne ((IsLocalRing.residue_eq_zero_iff _).mpr hmem)
  have hQu₀_val : val (O.subtype (Q.coeff u₀)) = 1 := by
    have hle1 : val (O.subtype (Q.coeff u₀)) ≤ 1 := (Q.coeff u₀).2
    obtain ⟨v, hv⟩ := hQu₀_unit
    have hle2 : val (O.subtype (v⁻¹ : Oˣ).1) ≤ 1 := (v⁻¹ : Oˣ).1.2
    have hmul : O.subtype (Q.coeff u₀) * O.subtype (v⁻¹ : Oˣ).1 = 1 := by
      rw [← map_mul, ← hv, Units.mul_inv, map_one]
    have h1 : (1 : ZMult0) = val (O.subtype (Q.coeff u₀)) * val (O.subtype (v⁻¹ : Oˣ).1) := by
      rw [← map_mul, hmul, map_one]
    have hge1 : 1 ≤ val (O.subtype (Q.coeff u₀)) := by
      calc (1 : ZMult0) = val (O.subtype (Q.coeff u₀)) * val (O.subtype (v⁻¹ : Oˣ).1) := h1
        _ ≤ val (O.subtype (Q.coeff u₀)) * 1 := mul_le_mul_of_nonneg_left hle2 zero_le
        _ = val (O.subtype (Q.coeff u₀)) := mul_one _
    exact le_antisymm hle1 hge1
  refine ⟨b, hb_ne, hrOf_max, fun σ => ⟨rOf σ, rfl⟩, ?_, ?_⟩
  · intro u
    change val (P.coeff u) ≤ val (c * ∏ σ : ι, b σ)
    rw [hP_eq, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, map_mul]
    calc val (c * ∏ σ : ι, b σ) * val (O.subtype (Q.coeff u))
        ≤ val (c * ∏ σ : ι, b σ) * 1 := mul_le_mul_of_nonneg_left (Q.coeff u).2 zero_le
      _ = val (c * ∏ σ : ι, b σ) := mul_one _
  · refine ⟨u₀, ?_⟩
    change val (P.coeff u₀) = val (c * ∏ σ : ι, b σ)
    rw [hP_eq, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, map_mul, hQu₀_val, mul_one]

/-- Decompose a degree-`D` exponent vector `u : Fin 4 →₀ ℕ` as a tuple `Fin D → Fin 4`. -/
private lemma fin_coords_of_deg {u : Fin 4 →₀ ℕ} {D : ℕ} (hdeg : ∑ k : Fin 4, u k = D) :
    ∃ coords : Fin D → Fin 4, ∀ {A : Type*} [CommMonoid A] (x : Fin 4 → A),
      ∏ k : Fin 4, x k ^ u k = ∏ i : Fin D, x (coords i) := by
  induction D generalizing u with
  | zero =>
    refine ⟨Fin.elim0, fun x => ?_⟩
    rw [Finset.prod_eq_one]
    · simp
    · intro k _
      have hle : u k ≤ ∑ j : Fin 4, u j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have hk0 : u k = 0 := by omega
      rw [hk0, pow_zero]
  | succ D ih =>
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 4, 0 < u k₀ := by
      by_contra hall; push Not at hall
      have h0 : ∑ k : Fin 4, u k = 0 := Finset.sum_eq_zero fun k _ => Nat.eq_zero_of_le_zero (hall k)
      omega
    let u' : Fin 4 →₀ ℕ := u - Finsupp.single k₀ 1
    have hu' : ∀ k : Fin 4, u' k = if k = k₀ then u k - 1 else u k := fun k => by
      simp only [u', Finsupp.tsub_apply, Finsupp.single_apply, eq_comm]
      split_ifs <;> simp
    have hdeg' : ∑ k : Fin 4, u' k = D := by
      have hsum : ∑ k : Fin 4, u k = u k₀ + ∑ k ∈ Finset.univ.erase k₀, u k :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ k₀)).symm
      have hsum' : ∑ k : Fin 4, u' k = u' k₀ + ∑ k ∈ Finset.univ.erase k₀, u' k :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ k₀)).symm
      have hrest : ∑ k ∈ Finset.univ.erase k₀, u' k = ∑ k ∈ Finset.univ.erase k₀, u k :=
        Finset.sum_congr rfl fun k hk => by
          rw [hu' k, ite_eq_right_iff.mpr fun h => ((Finset.mem_erase.mp hk).1 h).elim]
      rw [hsum', hrest, hu' k₀, ite_eq_left_iff.mpr fun h => (h rfl).elim]
      omega
    obtain ⟨coords', hcoords'⟩ := ih hdeg'
    refine ⟨Fin.cons k₀ coords', fun x => ?_⟩
    conv_rhs => rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp_rw [Fin.cons_succ]
    rw [← hcoords' x, ← Finset.mul_prod_erase Finset.univ (fun k => x k ^ u k) (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase Finset.univ (fun k => x k ^ u' k) (Finset.mem_univ k₀),
      ← mul_assoc]
    congr 1
    · rw [hu' k₀, ite_eq_left_iff.mpr fun h => (h rfl).elim, ← pow_succ', Nat.sub_add_cancel hk₀]
    · refine Finset.prod_congr rfl fun k hk => ?_
      rw [hu' k, ite_eq_right_iff.mpr fun h => ((Finset.mem_erase.mp hk).1 h).elim]

/-- Telescoping valuation bound for products of length `D ≥ 1`. -/
private lemma val_prod_sub_le (val : Valuation L ZMult0) {D : ℕ} (hD : 1 ≤ D)
    {β γ : Fin 4 → L} {M Δ : ZMult0} (hM1 : 1 ≤ M)
    (hγ : ∀ k, val (γ k) ≤ 1) (hβ : ∀ k, val (β k) ≤ M)
    (hdiff : ∀ k, val (β k - γ k) ≤ Δ) (coords : Fin D → Fin 4) :
    val (∏ i : Fin D, β (coords i) - ∏ i : Fin D, γ (coords i)) ≤ M ^ (D - 1) * Δ := by
  induction D with
  | zero => omega
  | succ d ih =>
    by_cases hd0 : d = 0
    · subst hd0
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.prod_univ_zero, mul_one, Nat.add_sub_cancel, pow_zero, one_mul]
      exact hdiff (coords 0)
    · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have hdecomp :
          β (coords 0) * (∏ i : Fin d, β (coords i.succ)) -
            γ (coords 0) * (∏ i : Fin d, γ (coords i.succ)) =
          (β (coords 0) - γ (coords 0)) * (∏ i : Fin d, β (coords i.succ)) +
            γ (coords 0) * (∏ i : Fin d, β (coords i.succ) - ∏ i : Fin d, γ (coords i.succ)) := by
        ring
      rw [hdecomp]
      refine le_trans (val.map_add _ _) (max_le ?_ ?_)
      · rw [map_mul, map_prod]
        have hprod_le : ∏ i : Fin d, val (β (coords i.succ)) ≤ M ^ d := by
          calc ∏ i : Fin d, val (β (coords i.succ))
              ≤ ∏ _i : Fin d, M := Finset.prod_le_prod fun i _ => hβ (coords i.succ)
            _ = M ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        calc val (β (coords 0) - γ (coords 0)) * ∏ i : Fin d, val (β (coords i.succ))
            ≤ Δ * M ^ d := mul_le_mul' (hdiff _) hprod_le
          _ = M ^ (d + 1 - 1) * Δ := by simp [mul_comm]
      · rw [map_mul]
        have hih := ih hd1 (fun i => coords i.succ)
        have hMpow : M ^ (d - 1) ≤ M ^ d := by
          have : d - 1 + 1 = d := Nat.sub_add_cancel hd1
          rw [← this, pow_succ]
          calc M ^ (d - 1) = M ^ (d - 1) * 1 := (mul_one _).symm
            _ ≤ M ^ (d - 1) * M := mul_le_mul_of_nonneg_left hM1 zero_le
        calc val (γ (coords 0)) *
              val (∏ i : Fin d, β (coords i.succ) - ∏ i : Fin d, γ (coords i.succ))
            ≤ 1 * (M ^ (d - 1) * Δ) := mul_le_mul' (hγ _) hih
          _ = M ^ (d - 1) * Δ := one_mul _
          _ ≤ M ^ d * Δ := mul_le_mul_of_nonneg_right hMpow zero_le
          _ = M ^ (d + 1 - 1) * Δ := by simp

/-- Telescoping valuation bound for any homogeneous `Q ∈ ℂ[z][X₀, X₁, X₂, X₃]` of degree `D ≥ 1`. -/
lemma val_eval_sub_le (val : Valuation L ZMult0) (φ : Polynomial ℂ →+* L)
    (hφ : ∀ p : Polynomial ℂ, val (φ p) ≤ 1)
    {D : ℕ} (hD : 1 ≤ D) {Q : MvPolynomial (Fin 4) (Polynomial ℂ)} (hQ : Q.IsHomogeneous D)
    {β γ : Fin 4 → L} {M Δ : ZMult0} (hM1 : 1 ≤ M)
    (hγ : ∀ k, val (γ k) ≤ 1) (hβ : ∀ k, val (β k) ≤ M)
    (hdiff : ∀ k, val (β k - γ k) ≤ Δ) :
    val (MvPolynomial.eval₂ φ β Q - MvPolynomial.eval₂ φ γ Q) ≤ M ^ (D - 1) * Δ := by
  classical
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  have hsum : ∀ s : Finset (Fin 4 →₀ ℕ), (∀ u ∈ s, u ∈ Q.support) →
      val (∑ u ∈ s, (φ (Q.coeff u) * ∏ k : Fin 4, β k ^ u k -
        φ (Q.coeff u) * ∏ k : Fin 4, γ k ^ u k)) ≤ M ^ (D - 1) * Δ := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert u s hus ih =>
      rw [Finset.sum_insert hus]
      refine le_trans (val.map_add _ _) (max_le ?_ (ih fun v hv => hs v (Finset.mem_insert_of_mem hv)))
      rw [← mul_sub, map_mul]
      have hu_mem : u ∈ Q.support := hs u (Finset.mem_insert_self u s)
      have hdeg : ∑ k : Fin 4, u k = D := by
        have h1 := hQ (Finsupp.mem_support_iff.mp hu_mem)
        have h2 : Finsupp.weight (fun _ : Fin 4 => (1 : ℕ)) u = ∑ k : Fin 4, u k := by
          rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _
            (fun _ _ => by simp)]
          simp
        exact h2.symm.trans h1
      obtain ⟨coords, hcoords⟩ := fin_coords_of_deg hdeg
      rw [hcoords β, hcoords γ]
      calc val (φ (Q.coeff u)) * val (∏ i : Fin D, β (coords i) - ∏ i : Fin D, γ (coords i))
          ≤ 1 * (M ^ (D - 1) * Δ) := mul_le_mul' (hφ _)
            (val_prod_sub_le val hD hM1 hγ hβ hdiff coords)
        _ = M ^ (D - 1) * Δ := one_mul _
  exact hsum Q.support fun u hu => hu

/-- Abstract discriminant bound over an abstract field `L`: if `Δ̃(β_σ) = 0` for all `σ`, then
`chowOrdVal ≤ 3 * leadOrd + |ι|`. -/
private lemma abstract_delta_bound {ι : Type*} [Fintype ι] (val : Valuation L ZMult0)
    (φ_z : Polynomial ℂ →+* L) (hφ_z : ∀ p, val (φ_z p) ≤ 1)
    {e chowOrdVal leadOrd : ℕ} (he : 1 ≤ e)
    {c_L : L} (hc_ne : c_L ≠ 0) (hc_ord : zOrd val c_L = (e : ℤ) * (leadOrd : ℤ))
    {γ_L : Fin 4 → L} (hγ0 : γ_L 0 = 1) (hγ_le : ∀ k, val (γ_L k) ≤ 1)
    {β : ι → Fin 4 → L} (hβ0 : ∀ σ, β σ 0 = 1)
    (hint : ∀ k : ι → Fin 4, val (c_L * ∏ σ, β σ (k σ)) ≤ 1)
    {b_max : ι → L} (hb_ne : ∀ σ, b_max σ ≠ 0)
    (hb_max : ∀ σ r, val (plucker γ_L (β σ) r) ≤ val (b_max σ))
    (hchow_eq : (e : ℤ) * (chowOrdVal : ℤ) = zOrd val c_L + ∑ σ : ι, zOrd val (b_max σ))
    (hdelta_zero : ∀ σ,
      MvPolynomial.eval₂ φ_z (β σ) (MvPolynomial.X 2 ^ 3 - MvPolynomial.X 0 * MvPolynomial.X 3 ^ 2) = 0)
    (hdelta_γ_ord :
      val (MvPolynomial.eval₂ φ_z γ_L (MvPolynomial.X 2 ^ 3 - MvPolynomial.X 0 * MvPolynomial.X 3 ^ 2)) =
        expZ (-(e : ℤ))) :
    chowOrdVal ≤ 3 * leadOrd + Fintype.card ι := by
  classical
  -- For each `σ`, pick `kOf σ : Fin 4` maximizing `val (β σ k)`
  have hk_ex : ∀ σ : ι, ∃ k₀ : Fin 4, ∀ k : Fin 4, val (β σ k) ≤ val (β σ k₀) := fun σ => by
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k => val (β σ k))
      Finset.univ_nonempty
    exact ⟨k₀, fun k => hk₀ k (Finset.mem_univ k)⟩
  let kOf : ι → Fin 4 := fun σ => Classical.choose (hk_ex σ)
  have hkOf_max : ∀ σ k, val (β σ k) ≤ val (β σ (kOf σ)) := fun σ =>
    Classical.choose_spec (hk_ex σ)
  have hβk_ge1 : ∀ σ, (1 : ZMult0) ≤ val (β σ (kOf σ)) := fun σ => by
    have h1 := hkOf_max σ 0
    rwa [hβ0 σ, map_one] at h1
  have hβk_ne : ∀ σ, β σ (kOf σ) ≠ 0 := fun σ h0 => by
    have h1 := hβk_ge1 σ
    rw [h0, map_zero] at h1
    exact not_lt_of_ge h1 zero_lt_one
  let μ : ι → ℤ := fun σ => -zOrd val (β σ (kOf σ))
  have hμ_nonneg : ∀ σ, 0 ≤ μ σ := fun σ => by
    have h1 := hβk_ge1 σ
    rw [zOrd_spec val (hβk_ne σ), ← expZ_zero, expZ_le_iff] at h1
    exact h1
  -- Sum of `μ σ` is bounded by `zOrd val c_L` via `hint kOf`!
  have hsum_μ : ∑ σ : ι, μ σ ≤ zOrd val c_L := by
    have hprod_ne : c_L * ∏ σ : ι, β σ (kOf σ) ≠ 0 :=
      mul_ne_zero hc_ne (Finset.prod_ne_zero_iff.mpr fun σ _ => hβk_ne σ)
    have hnn := zOrd_nonneg_of_le_one val hprod_ne (hint kOf)
    rw [zOrd_mul val hc_ne (Finset.prod_ne_zero_iff.mpr fun σ _ => hβk_ne σ),
      zOrd_prod val Finset.univ (fun σ => β σ (kOf σ)) (fun σ _ => hβk_ne σ)] at hnn
    have hneg : ∑ σ : ι, μ σ = -(∑ σ : ι, zOrd val (β σ (kOf σ))) := by
      simp [μ, Finset.sum_neg_distrib]
    omega
  -- For each `σ`, `val (β σ k - γ_L k) ≤ val (b_max σ)` (using `β σ 0 = γ_L 0 = 1`)
  have hdiff : ∀ σ k, val (β σ k - γ_L k) ≤ val (b_max σ) := fun σ k => by
    match k with
    | 0 => rw [hβ0 σ, hγ0, sub_self, map_zero]; exact zero_le
    | 1 =>
      have h1 : β σ 1 - γ_L 1 = -(plucker γ_L (β σ) 0) := by simp [plucker, hγ0, hβ0 σ]
      rw [h1, Valuation.map_neg]; exact hb_max σ 0
    | 2 =>
      have h1 : β σ 2 - γ_L 2 = -(plucker γ_L (β σ) 1) := by simp [plucker, hγ0, hβ0 σ]
      rw [h1, Valuation.map_neg]; exact hb_max σ 1
    | 3 =>
      have h1 : β σ 3 - γ_L 3 = -(plucker γ_L (β σ) 2) := by simp [plucker, hγ0, hβ0 σ]
      rw [h1, Valuation.map_neg]; exact hb_max σ 2
  -- Apply `val_eval_sub_le` to `Δ̃ = X 2 ^ 3 - X 0 * X 3 ^ 2` (homogeneous of degree 3)!
  have hΔ_hom : (MvPolynomial.X 2 ^ 3 - MvPolynomial.X 0 * MvPolynomial.X 3 ^ 2 :
      MvPolynomial (Fin 4) (Polynomial ℂ)).IsHomogeneous 3 := by
    have h1 : (MvPolynomial.X (R := Polynomial ℂ) (2 : Fin 4) ^ 3).IsHomogeneous 3 := by
      simpa using (MvPolynomial.isHomogeneous_X (Polynomial ℂ) (2 : Fin 4)).pow 3
    have h2 : (MvPolynomial.X (R := Polynomial ℂ) (0 : Fin 4) *
        MvPolynomial.X (R := Polynomial ℂ) (3 : Fin 4) ^ 2).IsHomogeneous 3 := by
      have ha := MvPolynomial.isHomogeneous_X (Polynomial ℂ) (0 : Fin 4)
      have hb : (MvPolynomial.X (R := Polynomial ℂ) (3 : Fin 4) ^ 2).IsHomogeneous 2 := by
        simpa using (MvPolynomial.isHomogeneous_X (Polynomial ℂ) (3 : Fin 4)).pow 2
      exact ha.mul hb
    exact h1.sub h2
  have hb_ord_le : ∀ σ : ι, zOrd val (b_max σ) ≤ 2 * μ σ + (e : ℤ) := fun σ => by
    have hle := val_eval_sub_le val φ_z hφ_z (by norm_num : 1 ≤ 3) hΔ_hom
      (hβk_ge1 σ) hγ_le (hkOf_max σ) (hdiff σ)
    rw [hdelta_zero σ, zero_sub, Valuation.map_neg, hdelta_γ_ord] at hle
    rw [zOrd_spec val (hβk_ne σ), zOrd_spec val (hb_ne σ),
      show -zOrd val (β σ (kOf σ)) = μ σ from rfl, expZ_pow, ← expZ_add, expZ_le_iff] at hle
    norm_num at hle
    omega
  have hsum_b : ∑ σ : ι, zOrd val (b_max σ) ≤ 2 * ∑ σ : ι, μ σ + (Fintype.card ι : ℤ) * (e : ℤ) := by
    calc ∑ σ : ι, zOrd val (b_max σ)
        ≤ ∑ σ : ι, (2 * μ σ + (e : ℤ)) := Finset.sum_le_sum fun σ _ => hb_ord_le σ
      _ = 2 * ∑ σ : ι, μ σ + (Fintype.card ι : ℤ) * (e : ℤ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
  have htotal : (e : ℤ) * (chowOrdVal : ℤ) ≤ (e : ℤ) * (3 * (leadOrd : ℤ) + (Fintype.card ι : ℤ)) := by
    nlinarith
  have he_pos : (0 : ℤ) < (e : ℤ) := by omega
  have hnat : (chowOrdVal : ℤ) ≤ 3 * (leadOrd : ℤ) + (Fintype.card ι : ℤ) :=
    le_of_mul_le_mul_left htotal he_pos
  exact_mod_cast hnat

/-- Abstract No-Loss Resultant Order Bound over an abstract field `L`:
if `G` vanishes on all `β_σ` with `deg G ≤ D` (`1 ≤ D`) and `val (Q(γ)) ≤ val (G(γ))`, then
`chowOrdVal ≤ resOrd`! -/
private lemma abstract_resultant_bound {ι : Type*} [Fintype ι] (val : Valuation L ZMult0)
    (φ_z : Polynomial ℂ →+* L) (hφ_z : ∀ p, val (φ_z p) ≤ 1)
    {e chowOrdVal resOrd D dG : ℕ} (he : 1 ≤ e) (hD : 1 ≤ D) (hdG : dG ≤ D)
    {c_L : L} (hc_ne : c_L ≠ 0)
    {γ_L : Fin 4 → L} (hγ0 : γ_L 0 = 1) (hγ_le : ∀ k, val (γ_L k) ≤ 1)
    {β : ι → Fin 4 → L} (hβ0 : ∀ σ, β σ 0 = 1)
    (hint : ∀ k : ι → Fin 4, val (c_L * ∏ σ, β σ (k σ)) ≤ 1)
    {b_max : ι → L} (hb_ne : ∀ σ, b_max σ ≠ 0)
    (hb_max : ∀ σ r, val (plucker γ_L (β σ) r) ≤ val (b_max σ))
    (hchow_eq : (e : ℤ) * (chowOrdVal : ℤ) = zOrd val c_L + ∑ σ : ι, zOrd val (b_max σ))
    {Q G : MvPolynomial (Fin 4) (Polynomial ℂ)}
    (hQ_hom : Q.IsHomogeneous D) (hG_hom : G.IsHomogeneous dG)
    (hQ_res_ne : c_L ^ D * ∏ σ : ι, MvPolynomial.eval₂ φ_z (β σ) Q ≠ 0)
    (hQ_res_ord : zOrd val (c_L ^ D * ∏ σ : ι, MvPolynomial.eval₂ φ_z (β σ) Q) = (e : ℤ) * (resOrd : ℤ))
    (hG_zero : ∀ σ, MvPolynomial.eval₂ φ_z (β σ) G = 0)
    (hQG_val : val (MvPolynomial.eval₂ φ_z γ_L Q) ≤ val (MvPolynomial.eval₂ φ_z γ_L G)) :
    chowOrdVal ≤ resOrd := by
  classical
  have hk_ex : ∀ σ : ι, ∃ k₀ : Fin 4, ∀ k : Fin 4, val (β σ k) ≤ val (β σ k₀) := fun σ => by
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k => val (β σ k))
      Finset.univ_nonempty
    exact ⟨k₀, fun k => hk₀ k (Finset.mem_univ k)⟩
  let kOf : ι → Fin 4 := fun σ => Classical.choose (hk_ex σ)
  have hkOf_max : ∀ σ k, val (β σ k) ≤ val (β σ (kOf σ)) := fun σ =>
    Classical.choose_spec (hk_ex σ)
  have hβk_ge1 : ∀ σ, (1 : ZMult0) ≤ val (β σ (kOf σ)) := fun σ => by
    have h1 := hkOf_max σ 0
    rwa [hβ0 σ, map_one] at h1
  have hβk_ne : ∀ σ, β σ (kOf σ) ≠ 0 := fun σ h0 => by
    have h1 := hβk_ge1 σ
    rw [h0, map_zero] at h1
    exact not_lt_of_ge h1 zero_lt_one
  let μ : ι → ℤ := fun σ => -zOrd val (β σ (kOf σ))
  have hμ_nonneg : ∀ σ, 0 ≤ μ σ := fun σ => by
    have h1 := hβk_ge1 σ
    rw [zOrd_spec val (hβk_ne σ), ← expZ_zero, expZ_le_iff] at h1
    exact h1
  have hsum_μ : ∑ σ : ι, μ σ ≤ zOrd val c_L := by
    have hprod_ne : c_L * ∏ σ : ι, β σ (kOf σ) ≠ 0 :=
      mul_ne_zero hc_ne (Finset.prod_ne_zero_iff.mpr fun σ _ => hβk_ne σ)
    have hnn := zOrd_nonneg_of_le_one val hprod_ne (hint kOf)
    rw [zOrd_mul val hc_ne (Finset.prod_ne_zero_iff.mpr fun σ _ => hβk_ne σ),
      zOrd_prod val Finset.univ (fun σ => β σ (kOf σ)) (fun σ _ => hβk_ne σ)] at hnn
    have hneg : ∑ σ : ι, μ σ = -(∑ σ : ι, zOrd val (β σ (kOf σ))) := by
      simp [μ, Finset.sum_neg_distrib]
    omega
  have hdiff : ∀ σ k, val (β σ k - γ_L k) ≤ val (b_max σ) := fun σ k => by
    match k with
    | 0 => rw [hβ0 σ, hγ0, sub_self, map_zero]; exact zero_le
    | 1 =>
      have h1 : β σ 1 - γ_L 1 = -(plucker γ_L (β σ) 0) := by simp [plucker, hγ0, hβ0 σ]
      rw [h1, Valuation.map_neg]; exact hb_max σ 0
    | 2 =>
      have h1 : β σ 2 - γ_L 2 = -(plucker γ_L (β σ) 1) := by simp [plucker, hγ0, hβ0 σ]
      rw [h1, Valuation.map_neg]; exact hb_max σ 1
    | 3 =>
      have h1 : β σ 3 - γ_L 3 = -(plucker γ_L (β σ) 2) := by simp [plucker, hγ0, hβ0 σ]
      rw [h1, Valuation.map_neg]; exact hb_max σ 2
  -- Show `val (Q(β_σ)) ≤ val (β σ (kOf σ)) ^ (D - 1) * val (b_max σ)` for every `σ`!
  have hQ_val_le : ∀ σ : ι,
      val (MvPolynomial.eval₂ φ_z (β σ) Q) ≤
        val (β σ (kOf σ)) ^ (D - 1) * val (b_max σ) := fun σ => by
    have h1 := val_eval_sub_le val φ_z hφ_z hD hQ_hom (hβk_ge1 σ) hγ_le (hkOf_max σ) (hdiff σ)
    have h2 : val (MvPolynomial.eval₂ φ_z γ_L G) ≤
        val (β σ (kOf σ)) ^ (D - 1) * val (b_max σ) := by
      by_cases hdG0 : dG = 0
      · subst hdG0
        -- A degree-0 homogeneous polynomial `G` satisfies `G(β_σ) = G(γ_L)`, so `G(γ_L) = 0`!
        have hGconst : MvPolynomial.eval₂ φ_z γ_L G = MvPolynomial.eval₂ φ_z (β σ) G := by
          rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq']
          refine Finset.sum_congr rfl fun u hu => ?_
          have hu0 : u = 0 := by
            have hw := hG_hom (Finsupp.mem_support_iff.mp hu)
            have hsum : ∑ k : Fin 4, u k = 0 := by
              have hwt : Finsupp.weight (fun _ : Fin 4 => (1 : ℕ)) u = ∑ k : Fin 4, u k := by
                rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _
                  (fun _ _ => by simp)]
                simp
              exact hwt.symm.trans hw
            ext k
            have hle : u k ≤ ∑ j : Fin 4, u j :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
            rw [Finsupp.zero_apply]
            omega
          subst hu0; simp
        rw [hGconst, hG_zero σ, map_zero]; exact zero_le
      · have hdG1 : 1 ≤ dG := Nat.one_le_iff_ne_zero.mpr hdG0
        have hGsub := val_eval_sub_le val φ_z hφ_z hdG1 hG_hom
          (hβk_ge1 σ) hγ_le (hkOf_max σ) (hdiff σ)
        rw [hG_zero σ, zero_sub, Valuation.map_neg] at hGsub
        have hpow_le : val (β σ (kOf σ)) ^ (dG - 1) ≤ val (β σ (kOf σ)) ^ (D - 1) := by
          have hle_exp : dG - 1 ≤ D - 1 := Nat.sub_le_sub_right hdG 1
          rw [zOrd_spec val (hβk_ne σ), expZ_pow, expZ_pow, expZ_le_iff]
          have hnn : 0 ≤ -zOrd val (β σ (kOf σ)) := hμ_nonneg σ
          nlinarith
        exact le_trans hGsub (mul_le_mul_of_nonneg_right hpow_le zero_le)
    have hsplit : MvPolynomial.eval₂ φ_z (β σ) Q =
        (MvPolynomial.eval₂ φ_z (β σ) Q - MvPolynomial.eval₂ φ_z γ_L Q) +
          MvPolynomial.eval₂ φ_z γ_L Q := by ring
    rw [hsplit]
    exact le_trans (val.map_add _ _) (max_le h1 (le_trans hQG_val h2))
  -- Translate to `zOrd` and sum over `σ`!
  have hQβ_ne : ∀ σ : ι, MvPolynomial.eval₂ φ_z (β σ) Q ≠ 0 := fun σ h0 =>
    hQ_res_ne (by rw [Finset.prod_eq_zero (Finset.mem_univ σ) h0, mul_zero])
  have hQ_ord_ge : ∀ σ : ι, zOrd val (b_max σ) - ((D - 1 : ℕ) : ℤ) * μ σ ≤
      zOrd val (MvPolynomial.eval₂ φ_z (β σ) Q) := fun σ => by
    have h := hQ_val_le σ
    rw [zOrd_spec val (hQβ_ne σ), zOrd_spec val (hβk_ne σ), zOrd_spec val (hb_ne σ),
      show -zOrd val (β σ (kOf σ)) = μ σ from rfl, expZ_pow, ← expZ_add, expZ_le_iff] at h
    omega
  rw [zOrd_mul val (pow_ne_zero D hc_ne) (Finset.prod_ne_zero_iff.mpr fun σ _ => hQβ_ne σ),
    zOrd_pow val hc_ne D,
    zOrd_prod val Finset.univ (fun σ => MvPolynomial.eval₂ φ_z (β σ) Q) (fun σ _ => hQβ_ne σ)] at hQ_res_ord
  have hsum_Q : ∑ σ : ι, zOrd val (b_max σ) - ((D - 1 : ℕ) : ℤ) * ∑ σ : ι, μ σ ≤
      ∑ σ : ι, zOrd val (MvPolynomial.eval₂ φ_z (β σ) Q) := by
    calc ∑ σ : ι, zOrd val (b_max σ) - ((D - 1 : ℕ) : ℤ) * ∑ σ : ι, μ σ
        = ∑ σ : ι, (zOrd val (b_max σ) - ((D - 1 : ℕ) : ℤ) * μ σ) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ ≤ ∑ σ : ι, zOrd val (MvPolynomial.eval₂ φ_z (β σ) Q) :=
            Finset.sum_le_sum fun σ _ => hQ_ord_ge σ
  have hD_cast : (D : ℤ) = 1 + ((D - 1 : ℕ) : ℤ) := by omega
  rw [hD_cast] at hQ_res_ord
  have hnn_D1 : (0 : ℤ) ≤ ((D - 1 : ℕ) : ℤ) := Nat.cast_nonneg _
  have hmul_μ : ((D - 1 : ℕ) : ℤ) * ∑ σ : ι, μ σ ≤ ((D - 1 : ℕ) : ℤ) * zOrd val c_L :=
    mul_le_mul_of_nonneg_left hsum_μ hnn_D1
  have htotal : (e : ℤ) * (chowOrdVal : ℤ) ≤ (e : ℤ) * (resOrd : ℤ) := by
    linarith
  have he_pos : (0 : ℤ) < (e : ℤ) := by omega
  have hnat : (chowOrdVal : ℤ) ≤ (resOrd : ℤ) := le_of_mul_le_mul_left htotal he_pos
  exact_mod_cast hnat

end AbstractValuation

section ValuationBridge

/-- Split `MvPolynomial (Fin (m + 1) × Fin 6) A` into `MvPolynomial (Fin 6) (MvPolynomial (Fin m × Fin 6) A)`
separating row `m` from rows `< m`. -/
noncomputable def splitSkewLast {A : Type*} [CommRing A] (m : ℕ) :
    MvPolynomial (Fin (m + 1) × Fin 6) A →+*
      MvPolynomial (Fin 6) (MvPolynomial (Fin m × Fin 6) A) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) fun p : Fin (m + 1) × Fin 6 =>
    Fin.lastCases (MvPolynomial.X p.2) (fun j => MvPolynomial.C (MvPolynomial.X (j, p.2))) p.1

private lemma splitSkewLast_C {A : Type*} [CommRing A] (m : ℕ) (a : A) :
    splitSkewLast m (MvPolynomial.C a) = MvPolynomial.C (MvPolynomial.C a) :=
  MvPolynomial.eval₂Hom_C _ _ a

private lemma splitSkewLast_X_last {A : Type*} [CommRing A] (m : ℕ) (r : Fin 6) :
    splitSkewLast (A := A) m (MvPolynomial.X (Fin.last m, r)) = MvPolynomial.X r := by
  rw [splitSkewLast, MvPolynomial.eval₂Hom_X', Fin.lastCases_last]

private lemma splitSkewLast_X_castSucc {A : Type*} [CommRing A] (m : ℕ) (j : Fin m) (r : Fin 6) :
    splitSkewLast (A := A) m (MvPolynomial.X (j.castSucc, r)) =
      MvPolynomial.C (MvPolynomial.X (j, r)) := by
  rw [splitSkewLast, MvPolynomial.eval₂Hom_X', Fin.lastCases_castSucc]

/-- `splitSkewLast` preserves `psPolyOrd` as the minimum order of coefficients in `Fin 6`. -/
private lemma splitSkewLast_psPolyOrd {m : ℕ}
    {f : MvPolynomial (Fin (m + 1) × Fin 6) (PowerSeries ℂ)} (hf : f ≠ 0) :
    (∀ u : Fin 6 →₀ ℕ, ((splitSkewLast m f).coeff u) ≠ 0 →
      psPolyOrd f ≤ psPolyOrd ((splitSkewLast m f).coeff u)) ∧
    (∃ u₀ : Fin 6 →₀ ℕ, ((splitSkewLast m f).coeff u₀) ≠ 0 ∧
      psPolyOrd ((splitSkewLast m f).coeff u₀) = psPolyOrd f) := by
  classical
  -- Unsplit map showing `((splitSkewLast m f).coeff u).coeff v = f.coeff (combine u v)`
  let projLt : ((Fin (m + 1) × Fin 6) →₀ ℕ) → ((Fin m × Fin 6) →₀ ℕ) := fun e =>
    Finsupp.onFinset Finset.univ (fun q : Fin m × Fin 6 => e (q.1.castSucc, q.2))
      (fun _ _ => Finset.mem_univ _)
  let projLast : ((Fin (m + 1) × Fin 6) →₀ ℕ) → (Fin 6 →₀ ℕ) := fun e =>
    Finsupp.onFinset Finset.univ (fun r : Fin 6 => e (Fin.last m, r))
      (fun _ _ => Finset.mem_univ _)
  let combine : (Fin 6 →₀ ℕ) → ((Fin m × Fin 6) →₀ ℕ) → ((Fin (m + 1) × Fin 6) →₀ ℕ) := fun u v =>
    Finsupp.onFinset Finset.univ
      (fun p : Fin (m + 1) × Fin 6 => Fin.lastCases (u p.2) (fun j => v (j, p.2)) p.1)
      (fun _ _ => Finset.mem_univ _)
  have hcoeff_eq : ∀ (g : MvPolynomial (Fin (m + 1) × Fin 6) (PowerSeries ℂ))
      (u : Fin 6 →₀ ℕ) (v : (Fin m × Fin 6) →₀ ℕ),
      ((splitSkewLast m g).coeff u).coeff v = g.coeff (combine u v) := by
    intro g u v
    -- Prove by `MvPolynomial.induction_on'` on `g`!
    induction g using MvPolynomial.induction_on' with
    | monomial e a =>
      have hmon : splitSkewLast m (MvPolynomial.monomial e a) =
          MvPolynomial.monomial (projLast e) (MvPolynomial.monomial (projLt e) a) := by
        rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
          map_mul, splitSkewLast_C,
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp),
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp),
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp),
          map_prod, Fintype.prod_prod_type, Fin.prod_univ_castSucc, map_mul, map_prod,
          Fintype.prod_prod_type]
        have hlt : ∏ j : Fin m, ∏ r : Fin 6,
            splitSkewLast (A := PowerSeries ℂ) m (MvPolynomial.X (j.castSucc, r) ^ e (j.castSucc, r)) =
            MvPolynomial.C (∏ j : Fin m, ∏ r : Fin 6, MvPolynomial.X (j, r) ^ (projLt e) (j, r)) := by
          rw [map_prod]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [map_prod]
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [map_pow, splitSkewLast_X_castSucc, ← map_pow]
          exact congr_arg (fun k => MvPolynomial.C (MvPolynomial.X (j, r) ^ k)) (by simp [projLt])
        have hlast : ∏ r : Fin 6,
            splitSkewLast (A := PowerSeries ℂ) m (MvPolynomial.X (Fin.last m, r) ^ e (Fin.last m, r)) =
            ∏ r : Fin 6, MvPolynomial.X r ^ (projLast e) r := by
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [map_pow, splitSkewLast_X_last]
          exact congr_arg (MvPolynomial.X r ^ ·) (by simp [projLast])
        rw [hlt, hlast, mul_assoc, ← mul_assoc (MvPolynomial.C (MvPolynomial.C a)),
          ← map_mul]
        simp only [map_mul, map_prod, mul_assoc]
      rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      by_cases hu : projLast e = u
      · rw [ite_eq_left_iff.mpr fun h => (h hu).elim, MvPolynomial.coeff_monomial]
        by_cases hv : projLt e = v
        · have heq : e = combine u v := by
            ext ⟨j, r⟩
            refine Fin.lastCases ?_ (fun j' => ?_) j
            · have := DFunLike.congr_fun hu r
              simpa [projLast, combine] using this
            · have := DFunLike.congr_fun hv (j', r)
              simpa [projLt, combine] using this
          rw [ite_eq_left_iff.mpr fun h => (h hv).elim, ite_eq_left_iff.mpr fun h => (h heq).elim]
        · have hne : e ≠ combine u v := fun h => hv (by
            ext ⟨j', r⟩; rw [h]; simp [projLt, combine])
          rw [ite_eq_right_iff.mpr fun h => (hv h).elim, ite_eq_right_iff.mpr fun h => (hne h).elim]
      · have hne : e ≠ combine u v := fun h => hu (by
          ext r; rw [h]; simp [projLast, combine])
        rw [ite_eq_right_iff.mpr fun h => (hu h).elim, ite_eq_right_iff.mpr fun h => (hne h).elim,
          AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    | add g₁ g₂ h₁ h₂ =>
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂]
  constructor
  · intro u hu_ne
    obtain ⟨v, _, hv_ord⟩ := exists_mem_support_order_eq hu_ne
    have hle := psPolyOrd_le_order hf (combine u v)
    rw [← hcoeff_eq f u v, hv_ord] at hle
    exact_mod_cast hle
  · obtain ⟨e₀, he₀, he₀_ord⟩ := exists_mem_support_order_eq hf
    let u₀ := projLast e₀
    let v₀ := projLt e₀
    have hcomb : combine u₀ v₀ = e₀ := by
      ext ⟨j, r⟩
      refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp [combine, u₀, v₀, projLast, projLt]
    have hcu₀v₀ : ((splitSkewLast m f).coeff u₀).coeff v₀ = f.coeff e₀ := by
      rw [hcoeff_eq, hcomb]
    have hu₀_ne : (splitSkewLast m f).coeff u₀ ≠ 0 := fun h0 => by
      have hc := congr_arg (fun p : MvPolynomial (Fin m × Fin 6) (PowerSeries ℂ) => p.coeff v₀) h0
      rw [hcu₀v₀, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      exact Finsupp.mem_support_iff.mp he₀ hc
    refine ⟨u₀, hu₀_ne, ?_⟩
    have h1 : psPolyOrd ((splitSkewLast m f).coeff u₀) ≤ psPolyOrd f := by
      have hle := psPolyOrd_le_order hu₀_ne v₀
      rw [hcu₀v₀, he₀_ord] at hle
      exact_mod_cast hle
    have h2 : psPolyOrd f ≤ psPolyOrd ((splitSkewLast m f).coeff u₀) := by
      obtain ⟨v₁, _, hv₁_ord⟩ := exists_mem_support_order_eq hu₀_ne
      have hle := psPolyOrd_le_order hf (combine u₀ v₁)
      rw [← hcoeff_eq f u₀ v₁, hv₁_ord] at hle
      exact_mod_cast hle
    exact le_antisymm h1 h2

/-- Lift any field homomorphism `φ : E →+* K` to `AlgebraicClosure E →+* AlgebraicClosure K`
over abstract field types (avoids concrete typeclass timeouts). -/
private lemma exists_lift_algClosure {E K : Type*} [Field E] [Field K] (φ : E →+* K) :
    ∃ ψ : AlgebraicClosure E →+* AlgebraicClosure K,
      ∀ x : E, ψ (algebraMap E (AlgebraicClosure E) x) =
        algebraMap K (AlgebraicClosure K) (φ x) := by
  let : Algebra E (AlgebraicClosure K) := ((algebraMap K (AlgebraicClosure K)).comp φ).toAlgebra
  let ψ : AlgebraicClosure E →ₐ[E] AlgebraicClosure K := IsAlgClosed.lift
  exact ⟨ψ.toRingHom, fun x => ψ.commutes x⟩

/-- Abstract Dedekind-domain valuation extension over a power-series ring `PowerSeries F`
(proved over abstract `F` and `L` to eliminate concrete `whnf` overhead!). -/
private lemma exists_powerSeries_ext_valuation {F : Type*} [Field F] [CharZero F]
    {L : Type*} [Field L]
    [Algebra (FractionRing (PowerSeries F)) L]
    [FiniteDimensional (FractionRing (PowerSeries F)) L] :
    let A := PowerSeries F
    let K := FractionRing A
    letI : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
    letI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃ (val : Valuation L ZMult0) (e : ℕ),
      1 ≤ e ∧
      (∀ x : L, IsIntegral A x → val x ≤ 1) ∧
      (∀ a : A, val (algebraMap A L a) ≤ 1) ∧
      (∀ a : A, a ≠ 0 →
        algebraMap A L a ≠ 0 ∧
        zOrd val (algebraMap A L a) = (e : ℤ) * (a.order.toNat : ℤ)) := by
  classical
  let A := PowerSeries F
  let K := FractionRing A
  let : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  let : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : CharZero A := charZero_of_injective_algebraMap (PowerSeries.C_injective (R := F))
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  have : Algebra.IsSeparable K L := inferInstance
  have : IsDedekindDomain (integralClosure A L) := integralClosure.isDedekindDomain A K L
  have : IsFractionRing (integralClosure A L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension A K L (integralClosure A L)
  let B := integralClosure A L
  let 𝔭_X : Ideal A := Ideal.span {PowerSeries.X}
  have h𝔭X_max : 𝔭_X.IsMaximal := by
    rw [show 𝔭_X = IsLocalRing.maximalIdeal A from PowerSeries.maximalIdeal_eq_span_X.symm]
    exact IsLocalRing.maximalIdeal.isMaximal A
  have h𝔭X_prime : 𝔭_X.IsPrime := h𝔭X_max.isPrime
  have hA_to_L_inj : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  have hA_to_B_inj : Function.Injective (algebraMap A B) := fun a₁ a₂ h =>
    hA_to_L_inj (congr_arg Subtype.val h)
  obtain ⟨𝔓, h𝔓_prime, h𝔓_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := B) 𝔭_X (by
      intro x hx
      have hx0 : x = 0 := hA_to_B_inj (hx.trans (map_zero _).symm)
      rw [hx0]; exact 𝔭_X.zero_mem)
  have h𝔓_ne_bot : 𝔓 ≠ ⊥ := by
    intro hbot
    have hX_mem : PowerSeries.X ∈ Ideal.under A 𝔓 := by
      rw [h𝔓_over]; exact Ideal.subset_span (Set.mem_singleton _)
    rw [Ideal.under_def, hbot, Ideal.mem_comap, Ideal.mem_bot] at hX_mem
    exact PowerSeries.X_ne_zero (hA_to_B_inj (hX_mem.trans (map_zero _).symm))
  let v : IsDedekindDomain.HeightOneSpectrum B := ⟨𝔓, h𝔓_prime, h𝔓_ne_bot⟩
  let val : Valuation L ZMult0 := v.valuation L
  have hX_lt1 : val (algebraMap A L PowerSeries.X) < 1 := by
    change v.valuation L (algebraMap B L (algebraMap A B PowerSeries.X)) < 1
    rw [v.valuation_lt_one_iff_mem]
    have hmem : PowerSeries.X ∈ Ideal.under A 𝔓 := by
      rw [h𝔓_over]; exact Ideal.subset_span (Set.mem_singleton _)
    exact hmem
  have hX_L_ne : algebraMap A L PowerSeries.X ≠ 0 := fun h0 =>
    PowerSeries.X_ne_zero (hA_to_L_inj (h0.trans (map_zero _).symm))
  have hX_ord_pos : 0 < zOrd val (algebraMap A L PowerSeries.X) := by
    rw [zOrd_spec val hX_L_ne, ← expZ_zero] at hX_lt1
    by_contra hle; push Not at hle
    exact not_lt_of_ge ((expZ_le_iff 0 _).mpr (by omega)) hX_lt1
  let e : ℕ := (zOrd val (algebraMap A L PowerSeries.X)).toNat
  have he1 : 1 ≤ e := by omega
  have he_eq : (e : ℤ) = zOrd val (algebraMap A L PowerSeries.X) := by dsimp only [e]; omega
  have hint_le1 : ∀ x : L, IsIntegral A x → val x ≤ 1 := fun x hx => by
    let xB : B := ⟨x, hx⟩
    change v.valuation L (algebraMap B L xB) ≤ 1
    exact v.valuation_le_one xB
  have hA_le1 : ∀ a : A, val (algebraMap A L a) ≤ 1 := fun a =>
    hint_le1 (algebraMap A L a) isIntegral_algebraMap
  have hA_ord : ∀ a : A, a ≠ 0 →
      algebraMap A L a ≠ 0 ∧ zOrd val (algebraMap A L a) = (e : ℤ) * (a.order.toNat : ℤ) := by
    intro a ha
    have haL : algebraMap A L a ≠ 0 := fun h0 => ha (hA_to_L_inj (h0.trans (map_zero _).symm))
    refine ⟨haL, ?_⟩
    let u : Aˣ := PowerSeries.Unit_of_divided_by_X_pow_order a
    have hu : a = PowerSeries.X ^ a.order.toNat * (u : A) := by
      have hu_eq : (u : PowerSeries F) = PowerSeries.divXPowOrder a :=
        PowerSeries.Unit_of_divided_by_X_pow_order_nonzero ha
      change a = PowerSeries.X ^ a.order.toNat * (u : PowerSeries F)
      rw [hu_eq, PowerSeries.X_pow_order_mul_divXPowOrder]
    have hu_val : val (algebraMap A L u.1) = 1 := by
      have h1 := hA_le1 u.1
      have h2 := hA_le1 (u⁻¹ : Aˣ).1
      have hmul : algebraMap A L u.1 * algebraMap A L (u⁻¹ : Aˣ).1 = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      have hge1 : 1 ≤ val (algebraMap A L u.1) := by
        calc (1 : ZMult0) = val (algebraMap A L u.1 * algebraMap A L (u⁻¹ : Aˣ).1) := by
                rw [hmul, map_one]
          _ = val (algebraMap A L u.1) * val (algebraMap A L (u⁻¹ : Aˣ).1) := map_mul _ _ _
          _ ≤ val (algebraMap A L u.1) * 1 := mul_le_mul_of_nonneg_left h2 zero_le
          _ = val (algebraMap A L u.1) := mul_one _
      exact le_antisymm h1 hge1
    have huL_ne : algebraMap A L u.1 ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hu_val; exact zero_ne_one hu_val
    have hord_u : zOrd val (algebraMap A L u.1) = 0 :=
      zOrd_eq_of_val_eq val (by rw [hu_val, neg_zero, expZ_zero])
    conv_lhs => rw [hu]
    rw [map_mul, map_pow, zOrd_mul val (pow_ne_zero a.order.toNat hX_L_ne) huL_ne,
      zOrd_pow val hX_L_ne a.order.toNat, hord_u, add_zero, ← he_eq, mul_comm]
  exact ⟨val, e, he1, hint_le1, hA_le1, hA_ord⟩

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
/-- Abstract splitting identity for `splitSkewLast (evalSkew (m+1) (chowForm))` over abstract rings
`L ↪ Ω_q` (avoids concrete `isDefEq` overhead). -/
private lemma split_chow_abstract
    {𝔭 : Ideal (MvPolynomial (Fin 4) (Polynomial ℂ))}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    {L Ω_q : Type*} [CommRing L] [CommRing Ω_q]
    (toL : MvPolynomial (Fin m × Fin 6) (PowerSeries ℂ) →+* L)
    (ιL : L →+* Ω_q) (hιL : Function.Injective ιL)
    (φ_Ω : Omega (Polynomial ℂ) m →+* Ω_q)
    (hR1_compat : ∀ f : R1 (Polynomial ℂ) m,
      ιL (toL (evalSkew m f)) =
        φ_Ω (algebraMap (R1 (Polynomial ℂ) m) (Omega (Polynomial ℂ) m) f)) :
    haveI : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
    letI : Algebra (E1 (Polynomial ℂ) m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
    haveI : FiniteDimensional (E1 (Polynomial ℂ) m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
    ∀ (β : (L1 𝔭 m →ₐ[E1 (Polynomial ℂ) m] Omega (Polynomial ℂ) m) → Fin 4 → L),
      (∀ σ k, ιL (β σ k) = φ_Ω (betaPoint h𝔭 hdim σ k)) →
      (MvPolynomial.map toL) (splitSkewLast m (evalSkew (m + 1) (chowForm h𝔭 hdim))) =
        MvPolynomial.C (toL (evalSkew m (chowLead h𝔭 hdim))) *
          ∏ σ : (L1 𝔭 m →ₐ[E1 (Polynomial ℂ) m] Omega (Polynomial ℂ) m),
            ∑ r : Fin 6, MvPolynomial.X r *
              MvPolynomial.C (plucker (fun k => toL (MvPolynomial.C (gammaPQR k))) (β σ) r) := by
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 (Polynomial ℂ) m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  have : FiniteDimensional (E1 (Polynomial ℂ) m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
  intro β hβ_compat
  let γ_L : Fin 4 → L := fun k => toL (MvPolynomial.C (gammaPQR k))
  let toPoly6 : MvPolynomial (Fin (m + 1) × Fin 6) (PowerSeries ℂ) →+* MvPolynomial (Fin 6) L :=
    (MvPolynomial.map toL).comp (splitSkewLast m)
  apply MvPolynomial.map_injective ιL hιL
  let evLast : MvPolynomial (Fin 4) (Omega (Polynomial ℂ) m) →+* MvPolynomial (Fin 6) Ω_q :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp φ_Ω)
      (fun k : Fin 4 => skewVec (fun r : Fin 6 => MvPolynomial.X r)
        (fun i : Fin 4 => MvPolynomial.C (ιL (γ_L i))) k)
  have hcomp_ev : (MvPolynomial.map ιL).comp (toPoly6.comp (evalSkew (m + 1))) =
      evLast.comp (evalRowsLtOmega (Polynomial ℂ) m).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro p
      change (MvPolynomial.map ιL) (toPoly6 (evalSkew (m + 1) (MvPolynomial.C p))) =
        evLast (evalRowsLtOmega (Polynomial ℂ) m (MvPolynomial.C p))
      rw [evalRowsLtOmega_C]
      dsimp only [evLast, toPoly6]
      rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, evalSkew,
        MvPolynomial.eval₂Hom_C, RingHom.comp_apply, splitSkewLast_C, MvPolynomial.map_C,
        MvPolynomial.map_C]
      have hC : evalSkew m (MvPolynomial.C p) = MvPolynomial.C (polyZToPS p) :=
        MvPolynomial.eval₂Hom_C _ _ p
      have hcompat := hR1_compat (MvPolynomial.C p)
      rw [hC] at hcompat
      rw [IsScalarTower.algebraMap_apply (Polynomial ℂ) (R1 (Polynomial ℂ) m) (Omega (Polynomial ℂ) m),
        MvPolynomial.algebraMap_eq]
      exact congr_arg MvPolynomial.C hcompat
    · rintro ⟨j, k⟩
      change (MvPolynomial.map ιL) (toPoly6 (evalSkew (m + 1) (MvPolynomial.X (j, k)))) =
        evLast (evalRowsLtOmega (Polynomial ℂ) m (MvPolynomial.X (j, k)))
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [evalRowsLtOmega_X_last]
        have h1 : evalSkew (m + 1) (MvPolynomial.X (Fin.last m, k)) =
            skewVec (fun r => MvPolynomial.X (Fin.last m, r))
              (fun i => MvPolynomial.C (gammaPQR i)) k := MvPolynomial.eval₂Hom_X' _ _ _
        rw [h1, skewVec_map, skewVec_map]
        dsimp only [evLast]
        rw [MvPolynomial.eval₂Hom_X']
        have hX : ∀ r : Fin 6, (MvPolynomial.map ιL) (toPoly6 (MvPolynomial.X (Fin.last m, r))) =
            MvPolynomial.X r := fun r => by
          dsimp only [toPoly6]; rw [RingHom.comp_apply, splitSkewLast_X_last, MvPolynomial.map_X,
            MvPolynomial.map_X]
        have hC : ∀ i : Fin 4, (MvPolynomial.map ιL) (toPoly6 (MvPolynomial.C (gammaPQR i))) =
            MvPolynomial.C (ιL (γ_L i)) := fun i => by
          dsimp only [toPoly6, γ_L]; rw [RingHom.comp_apply, splitSkewLast_C, MvPolynomial.map_C,
            MvPolynomial.map_C]
        simp_rw [hX, hC]
      · rw [evalRowsLtOmega_X_castSucc]
        have h1 : evalSkew (m + 1) (MvPolynomial.X (j'.castSucc, k)) =
            skewVec (fun r => MvPolynomial.X (j'.castSucc, r))
              (fun i => MvPolynomial.C (gammaPQR i)) k := MvPolynomial.eval₂Hom_X' _ _ _
        have h2 : evalSkew m (MvPolynomial.X (j', k)) =
            skewVec (fun r => MvPolynomial.X (j', r))
              (fun i => MvPolynomial.C (gammaPQR i)) k := MvPolynomial.eval₂Hom_X' _ _ _
        have hX_cast : (MvPolynomial.map ιL) (toPoly6 (evalSkew (m + 1) (MvPolynomial.X (j'.castSucc, k)))) =
            MvPolynomial.C (ιL (toL (evalSkew m (MvPolynomial.X (j', k))))) := by
          rw [h1, h2, skewVec_map, skewVec_map, skewVec_map, skewVec_map, skewVec_map]
          have hX : ∀ r : Fin 6, (MvPolynomial.map ιL) (toPoly6 (MvPolynomial.X (j'.castSucc, r))) =
              MvPolynomial.C (ιL (toL (MvPolynomial.X (j', r)))) := fun r => by
            dsimp only [toPoly6]
            rw [RingHom.comp_apply, splitSkewLast_X_castSucc, MvPolynomial.map_C, MvPolynomial.map_C]
          have hC : ∀ i : Fin 4, (MvPolynomial.map ιL) (toPoly6 (MvPolynomial.C (gammaPQR i))) =
              MvPolynomial.C (ιL (toL (MvPolynomial.C (gammaPQR i)))) := fun i => by
            dsimp only [toPoly6]
            rw [RingHom.comp_apply, splitSkewLast_C, MvPolynomial.map_C, MvPolynomial.map_C]
          simp_rw [hX, hC]
        rw [hX_cast, hR1_compat]
        dsimp only [evLast]
        rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  have hLHS := RingHom.congr_fun hcomp_ev (chowForm h𝔭 hdim)
  change (MvPolynomial.map ιL) (toPoly6 (evalSkew (m + 1) (chowForm h𝔭 hdim))) =
    evLast (evalRowsLtOmega (Polynomial ℂ) m (chowForm h𝔭 hdim)) at hLHS
  rw [chowForm_splits h𝔭 hdim] at hLHS
  change (MvPolynomial.map ιL) (toPoly6 (evalSkew (m + 1) (chowForm h𝔭 hdim))) = _
  rw [hLHS, map_mul, map_mul, MvPolynomial.map_C, map_prod, splitProd, map_prod]
  refine congr_arg₂ (· * ·) ?_ (Finset.prod_congr rfl fun σ _ => ?_)
  · dsimp only [evLast]
    rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, hR1_compat]
  · rw [map_sum, map_sum]
    have hdot := skewVec_dot_eq_sum_plucker (fun r : Fin 6 => (MvPolynomial.X r : MvPolynomial (Fin 6) Ω_q))
      (fun i => MvPolynomial.C (ιL (γ_L i)))
      (fun i => MvPolynomial.C (ιL (β σ i)))
    have hL : (∑ k : Fin 4, evLast (MvPolynomial.X k * MvPolynomial.C (betaPoint h𝔭 hdim σ k))) =
        ∑ k : Fin 4, skewVec (fun r => MvPolynomial.X r) (fun i => MvPolynomial.C (ιL (γ_L i))) k *
          MvPolynomial.C (ιL (β σ k)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [evLast]
      rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        hβ_compat σ k]
    rw [hL, hdot]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
    refine congr_arg (MvPolynomial.X r * ·) ?_
    exact (plucker_map (MvPolynomial.C.comp ιL) γ_L (β σ) r).symm

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1200000 in
/-- Core valuation-extension package for an admissible prime `𝔭` of dimension `m ≤ 2`. -/
private theorem exists_chow_valuation_data
    {𝔭 : Ideal (MvPolynomial (Fin 4) (Polynomial ℂ))}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) (hm : m ≤ 2) :
    haveI : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
    letI : Algebra (E1 (Polynomial ℂ) m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
    haveI : FiniteDimensional (E1 (Polynomial ℂ) m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
    ∃ (L : Type) (_ : Field L) (val : Valuation L ZMult0) (e : ℕ)
      (φ_PS : PowerSeries ℂ →+* L) (φ_R1 : R1 (Polynomial ℂ) m →+* L)
      (β : (L1 𝔭 m →ₐ[E1 (Polynomial ℂ) m] Omega (Polynomial ℂ) m) → Fin 4 → L)
      (b_max : (L1 𝔭 m →ₐ[E1 (Polynomial ℂ) m] Omega (Polynomial ℂ) m) → L),
      1 ≤ e ∧
      (∀ s : PowerSeries ℂ, val (φ_PS s) ≤ 1) ∧
      (∀ s : PowerSeries ℂ, s ≠ 0 → φ_PS s ≠ 0 ∧ zOrd val (φ_PS s) = (e : ℤ) * (s.order.toNat : ℤ)) ∧
      (∀ f : R1 (Polynomial ℂ) m, f ≠ 0 →
        φ_R1 f ≠ 0 ∧ zOrd val (φ_R1 f) = (e : ℤ) * (psPolyOrd (evalSkew m f) : ℤ)) ∧
      (∀ σ, β σ 0 = 1) ∧
      (∀ k : (L1 𝔭 m →ₐ[E1 (Polynomial ℂ) m] Omega (Polynomial ℂ) m) → Fin 4,
        val (φ_R1 (chowLead h𝔭 hdim) * ∏ σ, β σ (k σ)) ≤ 1) ∧
      (∀ σ, b_max σ ≠ 0) ∧
      (∀ σ r, val (plucker (fun k => φ_PS (gammaPQR k)) (β σ) r) ≤ val (b_max σ)) ∧
      (e : ℤ) * (chowOrd h𝔭 hdim : ℤ) =
        zOrd val (φ_R1 (chowLead h𝔭 hdim)) + ∑ σ, zOrd val (b_max σ) ∧
      (∀ {d : ℕ} {H : MvPolynomial (Fin 4) (Polynomial ℂ)}, H.IsHomogeneous d → H ∈ 𝔭 →
        ∀ σ, MvPolynomial.eval₂ (φ_PS.comp polyZToPS) (β σ) H = 0) ∧
      (∀ {d : ℕ} {H : MvPolynomial (Fin 4) (Polynomial ℂ)} (hH : H.IsHomogeneous d),
        φ_R1 (resultant h𝔭 hdim hH) =
          (φ_R1 (chowLead h𝔭 hdim)) ^ d *
            ∏ σ, MvPolynomial.eval₂ (φ_PS.comp polyZToPS) (β σ) H) ∧
      (∀ H : MvPolynomial (Fin 4) (Polynomial ℂ),
        MvPolynomial.eval₂ (φ_PS.comp polyZToPS) (fun k => φ_PS (gammaPQR k)) H =
          φ_PS (evalPQR4 H)) := by
  classical
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 (Polynomial ℂ) m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  have : FiniteDimensional (E1 (Polynomial ℂ) m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
  have : Algebra.IsSeparable (E1 (Polynomial ℂ) m) (L1 𝔭 m) := L1_isSeparable h𝔭 hdim
  -- Base DVR `A_q = PowerSeries F_q`, fraction field `K_q`, algebraic closure `Ω_q`
  let F_q := FractionRing (MvPolynomial (Fin m × Fin 6) ℂ)
  let A_q := PowerSeries F_q
  let K_q := FractionRing A_q
  let Ω_q := AlgebraicClosure K_q
  let φ_R1_A : R1 (Polynomial ℂ) m →+* A_q := (toFieldPS (Fin m × Fin 6)).comp (evalSkew m)
  have hφ_R1_A_inj : Function.Injective φ_R1_A :=
    (toFieldPS_injective (Fin m × Fin 6)).comp (evalSkew_injective (by omega))
  -- Lift `φ_R1_A` to `φ_E1 : E1 →+* K_q`
  let φ_R1_K : R1 (Polynomial ℂ) m →+* K_q := (algebraMap A_q K_q).comp φ_R1_A
  have hφ_R1_K_inj : Function.Injective φ_R1_K :=
    (IsFractionRing.injective A_q K_q).comp hφ_R1_A_inj
  have hunit_E1 : ∀ y : nonZeroDivisors (R1 (Polynomial ℂ) m), IsUnit (φ_R1_K y) := fun y =>
    isUnit_iff_ne_zero.mpr fun h0 =>
      nonZeroDivisors.ne_zero y.2 (hφ_R1_K_inj (h0.trans (map_zero _).symm))
  let φ_E1 : E1 (Polynomial ℂ) m →+* K_q :=
    IsLocalization.lift (M := nonZeroDivisors (R1 (Polynomial ℂ) m)) hunit_E1
  -- Embed `Omega (Polynomial ℂ) m →+* Ω_q` over `φ_E1` via abstract helper!
  obtain ⟨φ_Ω, hφ_Ω_comm⟩ := exists_lift_algClosure φ_E1
  -- Build finite extension `L_q = K_q({φ_Ω (betaPoint σ k)}) ⊂ Ω_q`
  let S : Set Ω_q := Set.range fun p :
      (L1 𝔭 m →ₐ[E1 (Polynomial ℂ) m] Omega (Polynomial ℂ) m) × Fin 4 =>
    φ_Ω (betaPoint h𝔭 hdim p.1 p.2)
  have hS_fin : S.Finite := Set.finite_range _
  have : Finite S := hS_fin.to_subtype
  have hS_int : ∀ x ∈ S, IsIntegral K_q x := by
    rintro x ⟨⟨σ, k⟩, rfl⟩
    have halg_E : IsIntegral (E1 (Polynomial ℂ) m) (betaPoint h𝔭 hdim σ k) :=
      Algebra.IsIntegral.isIntegral _
    obtain ⟨p, hp_mon, hp_root⟩ := halg_E
    refine ⟨p.map φ_E1, hp_mon.map φ_E1, ?_⟩
    have hmap : Polynomial.eval₂ (algebraMap K_q Ω_q) (φ_Ω (betaPoint h𝔭 hdim σ k)) (p.map φ_E1) =
        φ_Ω (Polynomial.eval₂ (algebraMap (E1 (Polynomial ℂ) m) (Omega (Polynomial ℂ) m))
          (betaPoint h𝔭 hdim σ k) p) := by
      rw [Polynomial.eval₂_map, Polynomial.hom_eval₂]
      congr 1
      ext a
      exact (hφ_Ω_comm a).symm
    change Polynomial.eval₂ (algebraMap K_q Ω_q) (φ_Ω (betaPoint h𝔭 hdim σ k)) (p.map φ_E1) = 0
    rw [hmap, hp_root, map_zero]
  let L_q : IntermediateField K_q Ω_q := IntermediateField.adjoin K_q S
  have : FiniteDimensional K_q L_q := IntermediateField.finiteDimensional_adjoin hS_int
  have : CharZero F_q := charZero_of_injective_algebraMap
    (IsFractionRing.injective (MvPolynomial (Fin m × Fin 6) ℂ) F_q)
  -- Apply abstract Dedekind-domain valuation extension!
  obtain ⟨val, e, he1, hint_le1, hA_le1, hA_ord⟩ :=
    exists_powerSeries_ext_valuation (F := F_q) (L := L_q)
  let : Algebra A_q L_q := ((algebraMap K_q L_q).comp (algebraMap A_q K_q)).toAlgebra
  -- Define `φ_PS`, `φ_R1`, `β` into `L_q`!
  let φ_PS : PowerSeries ℂ →+* L_q :=
    (algebraMap A_q L_q).comp ((toFieldPS (Fin m × Fin 6)).comp MvPolynomial.C)
  let φ_R1 : R1 (Polynomial ℂ) m →+* L_q := (algebraMap A_q L_q).comp φ_R1_A
  let β : (L1 𝔭 m →ₐ[E1 (Polynomial ℂ) m] Omega (Polynomial ℂ) m) → Fin 4 → L_q :=
    fun σ k => ⟨φ_Ω (betaPoint h𝔭 hdim σ k),
      IntermediateField.subset_adjoin K_q S ⟨(σ, k), rfl⟩⟩
  -- Compatibility: `(L_q.val).comp φ_R1 = φ_Ω.comp (algebraMap R1 Ω)`
  have hφ_R1_compat : ∀ f : R1 (Polynomial ℂ) m,
      (φ_R1 f : Ω_q) = φ_Ω (algebraMap (R1 (Polynomial ℂ) m) (Omega (Polynomial ℂ) m) f) := fun f => by
    rw [IsScalarTower.algebraMap_apply (R1 (Polynomial ℂ) m) (E1 (Polynomial ℂ) m) (Omega (Polynomial ℂ) m),
      hφ_Ω_comm]
    change (algebraMap K_q Ω_q) (algebraMap A_q K_q (φ_R1_A f)) =
      (algebraMap K_q Ω_q) (φ_E1 (algebraMap (R1 (Polynomial ℂ) m) (E1 (Polynomial ℂ) m) f))
    congr 1
    exact (IsLocalization.lift_eq hunit_E1 f).symm
  have hφ_z_compat : ∀ p : Polynomial ℂ,
      (φ_PS (polyZToPS p) : Ω_q) = φ_Ω (algebraMap (Polynomial ℂ) (Omega (Polynomial ℂ) m) p) := fun p => by
    have hC : evalSkew m (MvPolynomial.C p) = MvPolynomial.C (polyZToPS p) :=
      MvPolynomial.eval₂Hom_C _ _ p
    have h1 : φ_PS (polyZToPS p) = φ_R1 (MvPolynomial.C p) :=
      congr_arg ((algebraMap A_q L_q).comp (toFieldPS (Fin m × Fin 6))) hC.symm
    rw [h1, hφ_R1_compat (MvPolynomial.C p),
      IsScalarTower.algebraMap_apply (Polynomial ℂ) (R1 (Polynomial ℂ) m) (Omega (Polynomial ℂ) m)]
    rfl
  -- Check `φ_PS` order property
  have hPS_le1 : ∀ s : PowerSeries ℂ, val (φ_PS s) ≤ 1 := fun s => hA_le1 _
  have hPS_ord : ∀ s : PowerSeries ℂ, s ≠ 0 →
      φ_PS s ≠ 0 ∧ zOrd val (φ_PS s) = (e : ℤ) * (s.order.toNat : ℤ) := fun s hs => by
    have hCs : (MvPolynomial.C s : MvPolynomial (Fin m × Fin 6) (PowerSeries ℂ)) ≠ 0 :=
      fun h0 => hs (MvPolynomial.C_eq_zero.mp h0)
    have hts : toFieldPS (Fin m × Fin 6) (MvPolynomial.C s) ≠ 0 :=
      fun h0 => hCs (toFieldPS_injective _ (h0.trans (map_zero _).symm))
    obtain ⟨hne, hord⟩ := hA_ord _ hts
    refine ⟨hne, ?_⟩
    change zOrd val ((algebraMap A_q L_q) (toFieldPS (Fin m × Fin 6) (MvPolynomial.C s))) = _
    rw [hord, toFieldPS_order_eq hCs, psPolyOrd_C]
    rfl
  -- Check `φ_R1` order property
  have hR1_ord : ∀ f : R1 (Polynomial ℂ) m, f ≠ 0 →
      φ_R1 f ≠ 0 ∧ zOrd val (φ_R1 f) = (e : ℤ) * (psPolyOrd (evalSkew m f) : ℤ) := fun f hf => by
    have hev : evalSkew m f ≠ 0 :=
      fun h0 => hf (evalSkew_injective (by omega) (h0.trans (map_zero _).symm))
    have htf : φ_R1_A f ≠ 0 := fun h0 => hf (hφ_R1_A_inj (h0.trans (map_zero _).symm))
    obtain ⟨hne, hord⟩ := hA_ord _ htf
    refine ⟨hne, ?_⟩
    change zOrd val ((algebraMap A_q L_q) (φ_R1_A f)) = _
    rw [hord, show (φ_R1_A f).order = (psPolyOrd (evalSkew m f) : ℕ∞) from toFieldPS_order_eq hev]
    rfl
  -- Check `β σ 0 = 1`
  have hβ0 : ∀ σ, β σ 0 = 1 := fun σ => Subtype.ext (by simp [β, betaPoint])
  -- Check integrality of `c_L * ∏ σ, β σ (k σ)` over `A_q` (hence `val ≤ 1`!)
  have hint : ∀ k : (L1 𝔭 m →ₐ[E1 (Polynomial ℂ) m] Omega (Polynomial ℂ) m) → Fin 4,
      val (φ_R1 (chowLead h𝔭 hdim) * ∏ σ, β σ (k σ)) ≤ 1 := by
    intro k
    have hint_R1 := chowLead_mul_prod_betaPoint_isIntegral h𝔭 hdim k
    obtain ⟨p, hp_mon, hp_root⟩ := hint_R1
    refine hint_le1 _ ⟨p.map φ_R1_A, hp_mon.map φ_R1_A, ?_⟩
    apply Subtype.ext
    have hval_prod : ((φ_R1 (chowLead h𝔭 hdim) * ∏ σ, β σ (k σ) : L_q) : Ω_q) =
        φ_Ω (algebraMap (R1 (Polynomial ℂ) m) (Omega (Polynomial ℂ) m) (chowLead h𝔭 hdim) *
          ∏ σ, betaPoint h𝔭 hdim σ (k σ)) := by
      rw [IntermediateField.coe_mul, map_mul, hφ_R1_compat, IntermediateField.coe_prod, map_prod]
    have hmap : ((Polynomial.eval₂ (algebraMap A_q L_q)
        (φ_R1 (chowLead h𝔭 hdim) * ∏ σ, β σ (k σ)) (p.map φ_R1_A) : L_q) : Ω_q) =
        φ_Ω (Polynomial.eval₂ (algebraMap (R1 (Polynomial ℂ) m) (Omega (Polynomial ℂ) m))
          (algebraMap (R1 (Polynomial ℂ) m) (Omega (Polynomial ℂ) m) (chowLead h𝔭 hdim) *
            ∏ σ, betaPoint h𝔭 hdim σ (k σ)) p) := by
      change L_q.val.toRingHom (Polynomial.eval₂ (algebraMap A_q L_q)
        (φ_R1 (chowLead h𝔭 hdim) * ∏ σ, β σ (k σ)) (p.map φ_R1_A)) = _
      rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, Polynomial.hom_eval₂]
      refine congr_arg₂ (Polynomial.eval₂ · · p) (RingHom.ext fun f => hφ_R1_compat f) hval_prod
    change ((Polynomial.eval₂ (algebraMap A_q L_q)
      (φ_R1 (chowLead h𝔭 hdim) * ∏ σ, β σ (k σ)) (p.map φ_R1_A) : L_q) : Ω_q) = 0
    rw [hmap, hp_root, map_zero]
  -- Check `eval₂ (φ_PS ∘ polyZToPS) (β σ) H = 0` for homogeneous `H ∈ 𝔭`, and resultant splitting!
  have heval_β_compat : ∀ (H : MvPolynomial (Fin 4) (Polynomial ℂ)) (σ),
      ((MvPolynomial.eval₂ (φ_PS.comp polyZToPS) (β σ) H : L_q) : Ω_q) =
        φ_Ω (MvPolynomial.eval₂ (algebraMap (Polynomial ℂ) (Omega (Polynomial ℂ) m))
          (betaPoint h𝔭 hdim σ) H) := fun H σ => by
    change L_q.val.toRingHom (MvPolynomial.eval₂ (φ_PS.comp polyZToPS) (β σ) H) = _
    rw [MvPolynomial.hom_eval₂ H (φ_PS.comp polyZToPS) L_q.val.toRingHom (β σ),
      MvPolynomial.hom_eval₂]
    refine congr_arg₂ (MvPolynomial.eval₂ · · H) (RingHom.ext fun p => hφ_z_compat p) (funext fun k => rfl)
  have hmem_zero : ∀ {d : ℕ} {H : MvPolynomial (Fin 4) (Polynomial ℂ)}, H.IsHomogeneous d → H ∈ 𝔭 →
      ∀ σ, MvPolynomial.eval₂ (φ_PS.comp polyZToPS) (β σ) H = 0 := by
    intro d H hHd hH σ
    apply Subtype.ext
    rw [heval_β_compat, (eval₂_betaPoint_eq_zero_iff h𝔭 hdim σ hHd).mpr hH, map_zero,
      ZeroMemClass.coe_zero]
  have hres_eq : ∀ {d : ℕ} {H : MvPolynomial (Fin 4) (Polynomial ℂ)} (hH : H.IsHomogeneous d),
      φ_R1 (resultant h𝔭 hdim hH) =
        (φ_R1 (chowLead h𝔭 hdim)) ^ d *
          ∏ σ, MvPolynomial.eval₂ (φ_PS.comp polyZToPS) (β σ) H := by
    intro d H hH
    apply Subtype.ext
    rw [hφ_R1_compat, resultant_algebraMap_Omega h𝔭 hdim hH, map_mul, map_pow, map_prod,
      IntermediateField.coe_mul, IntermediateField.coe_pow, IntermediateField.coe_prod,
      hφ_R1_compat]
    refine congr_arg (_ * ·) (Finset.prod_congr rfl fun σ _ => (heval_β_compat H σ).symm)
  have hγ_eval : ∀ H : MvPolynomial (Fin 4) (Polynomial ℂ),
      MvPolynomial.eval₂ (φ_PS.comp polyZToPS) (fun k => φ_PS (gammaPQR k)) H =
        φ_PS (evalPQR4 H) := fun H => by
    rw [evalPQR4, MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂]
  -- Finally, connect `chowOrd h𝔭 hdim` to `polyVal_splitProd` via `splitSkewLast` + `chowForm_splits`!
  let γ_L : Fin 4 → L_q := fun k => φ_PS (gammaPQR k)
  let toL : MvPolynomial (Fin m × Fin 6) (PowerSeries ℂ) →+* L_q :=
    (algebraMap A_q L_q).comp (toFieldPS (Fin m × Fin 6))
  let toPoly6 : MvPolynomial (Fin (m + 1) × Fin 6) (PowerSeries ℂ) →+* MvPolynomial (Fin 6) L_q :=
    (MvPolynomial.map toL).comp (splitSkewLast m)
  have hsplit_chow :
      toPoly6 (evalSkew (m + 1) (chowForm h𝔭 hdim)) =
        MvPolynomial.C (φ_R1 (chowLead h𝔭 hdim)) *
          ∏ σ, ∑ r : Fin 6, MvPolynomial.X r * MvPolynomial.C (plucker γ_L (β σ) r) :=
    split_chow_abstract h𝔭 hdim toL L_q.val.toRingHom L_q.val.injective φ_Ω
      hφ_R1_compat β (fun _ _ => rfl)
  -- Check every factor `plucker γ_L (β σ)` is nonzero (since `ev_chowForm ≠ 0`!)
  have hchow_ne : evalSkew (m + 1) (chowForm h𝔭 hdim) ≠ 0 :=
    evalSkew_chowForm_ne_zero h𝔭 hdim hm
  have hcL_ne : φ_R1 (chowLead h𝔭 hdim) ≠ 0 := (hR1_ord _ (chowLead_ne_zero h𝔭 hdim)).1
  have htoPoly6_ne : toPoly6 (evalSkew (m + 1) (chowForm h𝔭 hdim)) ≠ 0 := by
    obtain ⟨u₀, hu₀_ne, _⟩ := (splitSkewLast_psPolyOrd hchow_ne).2
    intro h0
    have hc0 := congr_arg (fun p : MvPolynomial (Fin 6) L_q => p.coeff u₀) h0
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc0
    dsimp only [toPoly6] at hc0
    rw [RingHom.comp_apply, MvPolynomial.coeff_map] at hc0
    have hts : toFieldPS (Fin m × Fin 6) ((splitSkewLast m (evalSkew (m + 1) (chowForm h𝔭 hdim))).coeff u₀) ≠ 0 :=
      fun h => hu₀_ne (toFieldPS_injective _ (h.trans (map_zero _).symm))
    exact (hA_ord _ hts).1 hc0
  have hpl_ne : ∀ σ, ∃ r : Fin 6, plucker γ_L (β σ) r ≠ 0 := by
    intro σ
    by_contra hall; push Not at hall
    apply htoPoly6_ne
    rw [hsplit_chow]
    have hfac0 : ∑ r : Fin 6, MvPolynomial.X r * MvPolynomial.C (plucker γ_L (β σ) r) = 0 := by
      simp [hall]
    rw [Finset.prod_eq_zero (Finset.mem_univ σ) hfac0, mul_zero]
  -- Apply Gauss's lemma `polyVal_splitProd`!
  obtain ⟨b_max, hb_ne, hb_max, _, hgauss_le, ⟨u_g, hgauss_eq⟩⟩ :=
    polyVal_splitProd val hcL_ne hpl_ne
  -- Compare `polyVal_splitProd` with `splitSkewLast_psPolyOrd` to get `e * chowOrd = zOrd c_L + ∑ zOrd b_max`!
  have hchow_ord_eq : (e : ℤ) * (chowOrd h𝔭 hdim : ℤ) =
      zOrd val (φ_R1 (chowLead h𝔭 hdim)) + ∑ σ, zOrd val (b_max σ) := by
    obtain ⟨hsplit_le, ⟨u_s, hu_s_ne, hu_s_eq⟩⟩ := splitSkewLast_psPolyOrd hchow_ne
    have hprod_ne : φ_R1 (chowLead h𝔭 hdim) * ∏ σ, b_max σ ≠ 0 :=
      mul_ne_zero hcL_ne (Finset.prod_ne_zero_iff.mpr fun σ _ => hb_ne σ)
    -- Show `val (coeff u_s) = expZ (-(e * chowOrd))`
    have hu_s_val : val ((toPoly6 (evalSkew (m + 1) (chowForm h𝔭 hdim))).coeff u_s) =
        expZ (-((e : ℤ) * (chowOrd h𝔭 hdim : ℤ))) := by
      dsimp only [toPoly6]
      rw [RingHom.comp_apply, MvPolynomial.coeff_map]
      have hts : toFieldPS (Fin m × Fin 6) ((splitSkewLast m (evalSkew (m + 1) (chowForm h𝔭 hdim))).coeff u_s) ≠ 0 :=
        fun h => hu_s_ne (toFieldPS_injective _ (h.trans (map_zero _).symm))
      obtain ⟨hne, hord⟩ := hA_ord _ hts
      change val ((algebraMap A_q L_q) (toFieldPS (Fin m × Fin 6) _)) = _
      rw [zOrd_spec val hne, hord, toFieldPS_order_eq hu_s_ne]
      change expZ (-((e : ℤ) * (psPolyOrd ((splitSkewLast m (evalSkew (m + 1) (chowForm h𝔭 hdim))).coeff u_s) : ℤ))) = _
      rw [hu_s_eq]; rfl
    -- Direction 1: `zOrd (c_L * ∏ b_max) ≤ e * chowOrd`
    have hle1 : zOrd val (φ_R1 (chowLead h𝔭 hdim) * ∏ σ, b_max σ) ≤ (e : ℤ) * (chowOrd h𝔭 hdim : ℤ) := by
      have h := hgauss_le u_s
      rw [← hsplit_chow, hu_s_val, zOrd_spec val hprod_ne, expZ_le_iff] at h
      omega
    -- Direction 2: `e * chowOrd ≤ zOrd (c_L * ∏ b_max)`
    have hle2 : (e : ℤ) * (chowOrd h𝔭 hdim : ℤ) ≤ zOrd val (φ_R1 (chowLead h𝔭 hdim) * ∏ σ, b_max σ) := by
      have hu_g_coeff_ne : (splitSkewLast m (evalSkew (m + 1) (chowForm h𝔭 hdim))).coeff u_g ≠ 0 := by
        intro h0
        have hv0 : val ((toPoly6 (evalSkew (m + 1) (chowForm h𝔭 hdim))).coeff u_g) = 0 := by
          dsimp only [toPoly6]; rw [RingHom.comp_apply, MvPolynomial.coeff_map, h0, map_zero, map_zero]
        rw [hsplit_chow] at hv0
        rw [hgauss_eq] at hv0
        exact hprod_ne ((Valuation.zero_iff val).mp hv0)
      have hts : toFieldPS (Fin m × Fin 6) ((splitSkewLast m (evalSkew (m + 1) (chowForm h𝔭 hdim))).coeff u_g) ≠ 0 :=
        fun h => hu_g_coeff_ne (toFieldPS_injective _ (h.trans (map_zero _).symm))
      obtain ⟨hne, hord⟩ := hA_ord _ hts
      have hu_g_val : val ((toPoly6 (evalSkew (m + 1) (chowForm h𝔭 hdim))).coeff u_g) =
          expZ (-((e : ℤ) * (psPolyOrd ((splitSkewLast m (evalSkew (m + 1) (chowForm h𝔭 hdim))).coeff u_g) : ℤ))) := by
        dsimp only [toPoly6]
        rw [RingHom.comp_apply, MvPolynomial.coeff_map]
        change val ((algebraMap A_q L_q) (toFieldPS (Fin m × Fin 6) _)) = _
        rw [zOrd_spec val hne, hord, toFieldPS_order_eq hu_g_coeff_ne]
        rfl
      rw [hsplit_chow, hgauss_eq, zOrd_spec val hprod_ne, expZ_eq_iff] at hu_g_val
      have hle_ord := hsplit_le u_g hu_g_coeff_ne
      have he_nonneg : (0 : ℤ) ≤ (e : ℤ) := Nat.cast_nonneg e
      have hle_z : (chowOrd h𝔭 hdim : ℤ) ≤
          (psPolyOrd ((splitSkewLast m (evalSkew (m + 1) (chowForm h𝔭 hdim))).coeff u_g) : ℤ) :=
        Nat.cast_le.mpr hle_ord
      nlinarith
    rw [← zOrd_prod val Finset.univ b_max (fun σ _ => hb_ne σ),
      ← zOrd_mul val hcL_ne (Finset.prod_ne_zero_iff.mpr fun σ _ => hb_ne σ)]
    exact le_antisymm hle2 hle1
  exact ⟨L_q, inferInstance, val, e, φ_PS, φ_R1, β, b_max, he1, hPS_le1, hPS_ord, hR1_ord,
    hβ0, hint, hb_ne, hb_max, hchow_ord_eq, hmem_zero, hres_eq, hγ_eval⟩

end ValuationBridge

section MainOrderBounds

/-- `polyZDeg (chowLead h𝔭 hdim) ≤ polyZDeg (chowForm h𝔭 hdim)`. -/
lemma polyZDeg_chowLead_le {𝔭 : Ideal (MvPolynomial (Fin 4) (Polynomial ℂ))}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) :
    polyZDeg (chowLead h𝔭 hdim) ≤ polyZDeg (chowForm h𝔭 hdim) := by
  classical
  -- `chowLead` is obtained by setting row `m` to `(1, 0, 0, 0)`, so each coeff is a coeff of `chowForm`!
  let ev := evalLastAtE0 (Polynomial ℂ) m
  have hle : ∀ e : (Fin m × Fin 4) →₀ ℕ,
      ((ev (chowForm h𝔭 hdim)).coeff e).natDegree ≤ polyZDeg (chowForm h𝔭 hdim) := by
    intro e
    conv_lhs => rw [(chowForm h𝔭 hdim).as_sum, map_sum, MvPolynomial.coeff_sum]
    have hsum_deg : ∀ s : Finset ((Fin (m + 1) × Fin 4) →₀ ℕ),
        (∀ u ∈ s, u ∈ (chowForm h𝔭 hdim).support) →
        (∑ u ∈ s, (ev (MvPolynomial.monomial u ((chowForm h𝔭 hdim).coeff u))).coeff e).natDegree ≤
          polyZDeg (chowForm h𝔭 hdim) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert u s hus ih =>
        rw [Finset.sum_insert hus]
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (ih fun v hv =>
          hs v (Finset.mem_insert_of_mem hv)))
        -- Show `ev (monomial u c)` is either `0` or `monomial _ c`
        rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
        have hC : ev (MvPolynomial.C ((chowForm h𝔭 hdim).coeff u)) =
            MvPolynomial.C ((chowForm h𝔭 hdim).coeff u) := by
          dsimp only [ev, evalLastAtE0]; exact MvPolynomial.aeval_C _ _
        rw [hC, MvPolynomial.coeff_C_mul]
        have hprod_01 : ∀ t : Finset (Fin (m + 1) × Fin 4),
            (∃ w : (Fin m × Fin 4) →₀ ℕ,
              ∏ p ∈ t, ev (MvPolynomial.X p ^ u p) = MvPolynomial.monomial w 1) ∨
            ∏ p ∈ t, ev (MvPolynomial.X p ^ u p) = 0 := by
          intro t
          induction t using Finset.induction_on with
          | empty =>
            left; refine ⟨0, ?_⟩; simp
          | @insert p t hpt iht =>
            rw [Finset.prod_insert hpt]
            rcases iht with ⟨w, hw⟩ | h0
            · rw [hw, map_pow]
              rcases p with ⟨j, k⟩
              refine Fin.lastCases ?_ (fun j' => ?_) j
              · dsimp only [ev, evalLastAtE0]
                rw [MvPolynomial.aeval_X, Fin.lastCases_last]
                refine Fin.cases ?_ (fun i => ?_) k
                · rw [Fin.cases_zero, one_pow, one_mul]; exact Or.inl ⟨w, rfl⟩
                · rw [Fin.cases_succ]
                  by_cases hu0 : u (Fin.last m, i.succ) = 0
                  · rw [hu0, pow_zero, one_mul]; exact Or.inl ⟨w, rfl⟩
                  · rw [zero_pow hu0, zero_mul]; exact Or.inr rfl
              · left
                refine ⟨Finsupp.single (j', k) (u (j'.castSucc, k)) + w, ?_⟩
                dsimp only [ev, evalLastAtE0]
                rw [MvPolynomial.aeval_X, Fin.lastCases_castSucc,
                  MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
            · right; rw [h0, mul_zero]
        rcases hprod_01 u.support with ⟨w, hw⟩ | h0
        · rw [hw, MvPolynomial.coeff_monomial]
          split_ifs
          · rw [mul_one, polyZDeg]
            exact Finset.le_sup (f := fun v => ((chowForm h𝔭 hdim).coeff v).natDegree)
              (hs u (Finset.mem_insert_self u s))
          · simp
        · rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, mul_zero, Polynomial.natDegree_zero]
          exact Nat.zero_le _
    exact hsum_deg _ fun u hu => hu
  change polyZDeg (ev (chowForm h𝔭 hdim)) ≤ polyZDeg (chowForm h𝔭 hdim)
  rw [polyZDeg]
  exact Finset.sup_le fun e _ => hle e

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
/-- Invariant prime order bound: if `Δ̃ = X 2 ^ 3 - X 0 * X 3 ^ 2 ∈ 𝔭` (`m ≤ 2`), then
`chowOrd h𝔭 hdim ≤ 3 * polyZDeg (chowForm h𝔭 hdim) + chowDeg h𝔭 hdim`! -/
theorem chowOrd_le_of_mem_delta {𝔭 : Ideal (MvPolynomial (Fin 4) (Polynomial ℂ))}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) (hm : m ≤ 2)
    (hΔ : MvPolynomial.X 2 ^ 3 - MvPolynomial.X 0 * MvPolynomial.X 3 ^ 2 ∈ 𝔭) :
    chowOrd h𝔭 hdim ≤ 3 * polyZDeg (chowForm h𝔭 hdim) + chowDeg h𝔭 hdim := by
  classical
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 (Polynomial ℂ) m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  have : FiniteDimensional (E1 (Polynomial ℂ) m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
  have : Algebra.IsSeparable (E1 (Polynomial ℂ) m) (L1 𝔭 m) := L1_isSeparable h𝔭 hdim
  obtain ⟨L, _, val, e, φ_PS, φ_R1, β, b_max, he1, hPS_le1, hPS_ord, hR1_ord,
    hβ0, hint, hb_ne, hb_max, hchow_eq, hmem_zero, _, hγ_eval⟩ :=
    exists_chow_valuation_data h𝔭 hdim hm
  have hc_ord := hR1_ord (chowLead h𝔭 hdim) (chowLead_ne_zero h𝔭 hdim)
  have hΔ_hom : (MvPolynomial.X 2 ^ 3 - MvPolynomial.X 0 * MvPolynomial.X 3 ^ 2 :
      MvPolynomial (Fin 4) (Polynomial ℂ)).IsHomogeneous 3 := by
    have h1 : (MvPolynomial.X (R := Polynomial ℂ) (2 : Fin 4) ^ 3).IsHomogeneous 3 := by
      simpa using (MvPolynomial.isHomogeneous_X (Polynomial ℂ) (2 : Fin 4)).pow 3
    have h2 : (MvPolynomial.X (R := Polynomial ℂ) (0 : Fin 4) *
        MvPolynomial.X (R := Polynomial ℂ) (3 : Fin 4) ^ 2).IsHomogeneous 3 :=
      (MvPolynomial.isHomogeneous_X (Polynomial ℂ) (0 : Fin 4)).mul
        (by simpa using (MvPolynomial.isHomogeneous_X (Polynomial ℂ) (3 : Fin 4)).pow 2)
    exact h1.sub h2
  have hΔ_γ_ne : evalPQR4 (MvPolynomial.X 2 ^ 3 - MvPolynomial.X 0 * MvPolynomial.X 3 ^ 2) ≠ 0 := by
    intro h0
    have := evalPQR4_delta_order
    rw [h0, PowerSeries.order_zero] at this
    exact ENat.top_ne_one this
  obtain ⟨hΔL_ne, hΔL_ord⟩ := hPS_ord _ hΔ_γ_ne
  have hΔL_val : val (MvPolynomial.eval₂ (φ_PS.comp polyZToPS) (fun k => φ_PS (gammaPQR k))
      (MvPolynomial.X 2 ^ 3 - MvPolynomial.X 0 * MvPolynomial.X 3 ^ 2)) = expZ (-(e : ℤ)) := by
    rw [hγ_eval, zOrd_spec val hΔL_ne, hΔL_ord, evalPQR4_delta_order]
    simp
  have hbound := abstract_delta_bound val (φ_PS.comp polyZToPS) (fun p => hPS_le1 _) he1
    hc_ord.1 hc_ord.2 (by simp [gammaPQR]) (fun k => hPS_le1 _) hβ0 hint hb_ne hb_max
    hchow_eq (hmem_zero hΔ_hom hΔ) hΔL_val
  have hcard : Fintype.card (L1 𝔭 m →ₐ[E1 (Polynomial ℂ) m] Omega (Polynomial ℂ) m) =
      chowDeg h𝔭 hdim := by
    rw [AlgHom.card (E1 (Polynomial ℂ) m) (L1 𝔭 m) (Omega (Polynomial ℂ) m),
      chowDeg_eq_finrank h𝔭 hdim]
  have hlead_ord : psPolyOrd (evalSkew m (chowLead h𝔭 hdim)) ≤ polyZDeg (chowForm h𝔭 hdim) := by
    have hindep : ∀ j : Fin m, ∀ u ∈ (chowLead h𝔭 hdim).support, u (j, 0) = 0 := fun j u hu =>
      indep_u0_of_dvd_chowLead h𝔭 hdim dvd_rfl j u hu
    exact le_trans (evalSkew_indep_u0_ord_le (chowLead_ne_zero h𝔭 hdim) hindep).2
      (polyZDeg_chowLead_le h𝔭 hdim)
  omega

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
/-- **No-Loss Resultant Order Lemma**: if `Q ∉ 𝔭` is homogeneous of degree `D ≥ 1` and there exists
nonzero homogeneous `G ∈ 𝔭` of degree `dG ≤ D` with `(evalPQR4 G).order ≤ (evalPQR4 Q).order`,
then `chowOrd h𝔭 hdim ≤ psPolyOrd (evalSkew m (resultant h𝔭 hdim hQ_hom))`! -/
theorem resultant_order_ge {𝔭 : Ideal (MvPolynomial (Fin 4) (Polynomial ℂ))}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) (hm : m ≤ 2)
    {D : ℕ} (hD : 1 ≤ D) {Q : MvPolynomial (Fin 4) (Polynomial ℂ)}
    (hQ_hom : Q.IsHomogeneous D) (hQ : Q ∉ 𝔭)
    {dG : ℕ} (hdG : dG ≤ D) {G : MvPolynomial (Fin 4) (Polynomial ℂ)}
    (hG_hom : G.IsHomogeneous dG) (hG_mem : G ∈ 𝔭) (hG_ne : G ≠ 0)
    (hord_le : (evalPQR4 G).order ≤ (evalPQR4 Q).order) :
    chowOrd h𝔭 hdim ≤ psPolyOrd (evalSkew m (resultant h𝔭 hdim hQ_hom)) := by
  classical
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 (Polynomial ℂ) m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  have : FiniteDimensional (E1 (Polynomial ℂ) m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
  obtain ⟨L, _, val, e, φ_PS, φ_R1, β, b_max, he1, hPS_le1, hPS_ord, hR1_ord,
    hβ0, hint, hb_ne, hb_max, hchow_eq, hmem_zero, hres_eq, hγ_eval⟩ :=
    exists_chow_valuation_data h𝔭 hdim hm
  have hc_ne : φ_R1 (chowLead h𝔭 hdim) ≠ 0 := (hR1_ord _ (chowLead_ne_zero h𝔭 hdim)).1
  have hres_ne_ord := hR1_ord (resultant h𝔭 hdim hQ_hom) (resultant_ne_zero h𝔭 hdim hQ_hom hQ)
  rw [hres_eq hQ_hom] at hres_ne_ord
  have hQ_ne : Q ≠ 0 := fun h0 => hQ (h0 ▸ 𝔭.zero_mem)
  have hGγ_ne : evalPQR4 G ≠ 0 := evalPQR4_ne_zero_of_isHomogeneous hG_hom hG_ne
  have hQγ_ne : evalPQR4 Q ≠ 0 := evalPQR4_ne_zero_of_isHomogeneous hQ_hom hQ_ne
  obtain ⟨hGL_ne, hGL_ord⟩ := hPS_ord _ hGγ_ne
  obtain ⟨hQL_ne, hQL_ord⟩ := hPS_ord _ hQγ_ne
  have hQG_val : val (MvPolynomial.eval₂ (φ_PS.comp polyZToPS) (fun k => φ_PS (gammaPQR k)) Q) ≤
      val (MvPolynomial.eval₂ (φ_PS.comp polyZToPS) (fun k => φ_PS (gammaPQR k)) G) := by
    rw [hγ_eval, hγ_eval, zOrd_spec val hQL_ne, zOrd_spec val hGL_ne, hQL_ord, hGL_ord, expZ_le_iff]
    have hnat_le : (evalPQR4 G).order.toNat ≤ (evalPQR4 Q).order.toNat := by
      have hneG : (evalPQR4 G).order ≠ ⊤ := PowerSeries.order_eq_top.not.mpr hGγ_ne
      have hneQ : (evalPQR4 Q).order ≠ ⊤ := PowerSeries.order_eq_top.not.mpr hQγ_ne
      rw [← ENat.natCast_toNat hneG, ← ENat.natCast_toNat hneQ] at hord_le
      exact_mod_cast hord_le
    nlinarith
  exact abstract_resultant_bound val (φ_PS.comp polyZToPS) (fun p => hPS_le1 _) he1 hD hdG
    hc_ne (by simp [gammaPQR]) (fun k => hPS_le1 _) hβ0 hint hb_ne hb_max hchow_eq
    hQ_hom hG_hom hres_ne_ord.1 hres_ne_ord.2 (hmem_zero hG_hom hG_mem) hQG_val

/-- Combined order + degree + `z`-degree Bézout descent for `m = m' + 1 ≤ 2`! -/
theorem chowOrd_descent {𝔭 : Ideal (MvPolynomial (Fin 4) (Polynomial ℂ))}
    (h𝔭 : AdmissiblePrime 𝔭) {m' : ℕ} (hdim : HasDim h𝔭 (m' + 1)) (hm : m' + 1 ≤ 2)
    {D : ℕ} (hD : 1 ≤ D) {Q : MvPolynomial (Fin 4) (Polynomial ℂ)}
    (hQ_hom : Q.IsHomogeneous D) (hQ : Q ∉ 𝔭)
    {dG : ℕ} (hdG : dG ≤ D) {G : MvPolynomial (Fin 4) (Polynomial ℂ)}
    (hG_hom : G.IsHomogeneous dG) (hG_mem : G ∈ 𝔭) (hG_ne : G ≠ 0)
    (hord_le : (evalPQR4 G).order ≤ (evalPQR4 Q).order) :
    ∃ (a : Polynomial ℂ) (H_lead : R1 (Polynomial ℂ) (m' + 1)) (n : ℕ)
      (𝔮 : Fin n → Ideal (MvPolynomial (Fin 4) (Polynomial ℂ)))
      (h𝔮 : ∀ k, AdmissiblePrime (𝔮 k))
      (hdim_q : ∀ k, HasDim (h𝔮 k) m')
      (e : Fin n → ℕ),
      a ≠ 0 ∧ H_lead ≠ 0 ∧
      Function.Injective 𝔮 ∧
      (∀ k, 𝔭 ≤ 𝔮 k ∧ Q ∈ 𝔮 k ∧ 1 ≤ e k) ∧
      resultant h𝔭 hdim hQ_hom =
        MvPolynomial.C a * H_lead * ∏ k : Fin n, (chowForm (h𝔮 k) (hdim_q k)) ^ (e k) ∧
      ∑ k : Fin n, e k * chowDeg (h𝔮 k) (hdim_q k) ≤ chowDeg h𝔭 hdim * D ∧
      a.natDegree + polyZDeg H_lead + ∑ k : Fin n, e k * polyZDeg (chowForm (h𝔮 k) (hdim_q k)) ≤
        D * polyZDeg (chowForm h𝔭 hdim) + chowDeg h𝔭 hdim * polyZDeg Q ∧
      chowOrd h𝔭 hdim ≤ a.natDegree + polyZDeg H_lead +
        ∑ k : Fin n, e k * chowOrd (h𝔮 k) (hdim_q k) := by
  obtain ⟨a, H_lead, n, 𝔮, h𝔮, hdim_q, e, ha0, hH0, hHindep, hq_inj, hq_prop, hR_eq, hbez, hzdeg⟩ :=
    resultant_factorization_zDeg h𝔭 hdim hQ_hom hQ
  have hord := resultant_order_ge h𝔭 hdim hm hD hQ_hom hQ hdG hG_hom hG_mem hG_ne hord_le
  have hCa_ev : evalSkew (m' + 1) (MvPolynomial.C a) = MvPolynomial.C (polyZToPS a) :=
    MvPolynomial.eval₂Hom_C _ _ a
  have hCa_ne : evalSkew (m' + 1) (MvPolynomial.C a) ≠ 0 := by
    rw [hCa_ev]
    intro h0
    exact ha0 (polyZToPS_injective ((MvPolynomial.C_eq_zero.mp h0).trans (map_zero _).symm))
  have hH_ev := evalSkew_indep_u0_ord_le hH0 hHindep
  have hq_ev_ne : ∀ k : Fin n, evalSkew (m' + 1) ((chowForm (h𝔮 k) (hdim_q k)) ^ (e k)) ≠ 0 := fun k => by
    rw [map_pow]
    exact pow_ne_zero _ (evalSkew_chowForm_ne_zero (h𝔮 k) (hdim_q k) (by omega))
  have hprod_ev_ne : evalSkew (m' + 1) (∏ k : Fin n, (chowForm (h𝔮 k) (hdim_q k)) ^ (e k)) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => by
      rw [map_pow]; exact pow_ne_zero _ (evalSkew_chowForm_ne_zero (h𝔮 k) (hdim_q k) (by omega))
  have hord_R : psPolyOrd (evalSkew (m' + 1) (resultant h𝔭 hdim hQ_hom)) =
      (polyZToPS a).order.toNat + psPolyOrd (evalSkew (m' + 1) H_lead) +
        ∑ k : Fin n, e k * chowOrd (h𝔮 k) (hdim_q k) := by
    rw [hR_eq, map_mul, map_mul, psPolyOrd_mul (mul_ne_zero hCa_ne hH_ev.1) hprod_ev_ne,
      psPolyOrd_mul hCa_ne hH_ev.1, hCa_ev, psPolyOrd_C, map_prod,
      psPolyOrd_prod Finset.univ (fun k => evalSkew (m' + 1) ((chowForm (h𝔮 k) (hdim_q k)) ^ (e k)))
        (fun k _ => hq_ev_ne k)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_pow, psPolyOrd_pow (evalSkew_chowForm_ne_zero (h𝔮 k) (hdim_q k) (by omega))]
    rfl
  have ha_ord : (polyZToPS a).order.toNat ≤ a.natDegree := polyZToPS_order_le_natDegree ha0
  have hchow_le : chowOrd h𝔭 hdim ≤ a.natDegree + polyZDeg H_lead +
      ∑ k : Fin n, e k * chowOrd (h𝔮 k) (hdim_q k) := by
    have := hH_ev.2
    omega
  exact ⟨a, H_lead, n, 𝔮, h𝔮, hdim_q, e, ha0, hH0, hq_inj, hq_prop, hR_eq, hbez, hzdeg, hchow_le⟩

/-- Dimension-0 order bound: if `m = 0`, `Q ∉ 𝔭` homog of deg `D ≥ 1`, and `G ∈ 𝔭` nonzero homog
of deg `dG ≤ D` with `(evalPQR4 G).order ≤ (evalPQR4 Q).order`, then
`chowOrd h𝔭 hdim ≤ D * polyZDeg (chowForm h𝔭 hdim) + chowDeg h𝔭 hdim * polyZDeg Q`! -/
theorem chowOrd_dim0_le {𝔭 : Ideal (MvPolynomial (Fin 4) (Polynomial ℂ))}
    (h𝔭 : AdmissiblePrime 𝔭) (hdim : HasDim h𝔭 0)
    {D : ℕ} (hD : 1 ≤ D) {Q : MvPolynomial (Fin 4) (Polynomial ℂ)}
    (hQ_hom : Q.IsHomogeneous D) (hQ : Q ∉ 𝔭)
    {dG : ℕ} (hdG : dG ≤ D) {G : MvPolynomial (Fin 4) (Polynomial ℂ)}
    (hG_hom : G.IsHomogeneous dG) (hG_mem : G ∈ 𝔭) (hG_ne : G ≠ 0)
    (hord_le : (evalPQR4 G).order ≤ (evalPQR4 Q).order) :
    chowOrd h𝔭 hdim ≤ D * polyZDeg (chowForm h𝔭 hdim) + chowDeg h𝔭 hdim * polyZDeg Q := by
  obtain ⟨a, ha0, hReq, ha_deg⟩ := resultant_dim0_zDeg h𝔭 hdim hQ_hom hQ
  have hord := resultant_order_ge h𝔭 hdim (by omega) hD hQ_hom hQ hdG hG_hom hG_mem hG_ne hord_le
  rw [hReq, show evalSkew 0 (MvPolynomial.C a) = MvPolynomial.C (polyZToPS a) from
    MvPolynomial.eval₂Hom_C _ _ a, psPolyOrd_C] at hord
  have ha_ord := polyZToPS_order_le_natDegree ha0
  omega

end MainOrderBounds

end Nesterenko1996.ZeroEst
