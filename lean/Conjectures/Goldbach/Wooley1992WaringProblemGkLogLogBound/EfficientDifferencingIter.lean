import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.EfficientDifferencingStep
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.PermissibleExponents
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.ArithmeticBounds

/-!
# Wooley (1992): Iterated Efficient Differencing and Permissible Exponents

Proves that `wooleyDeltaCk k s := wooleyDelta k (1 - 1 / k) s` is a permissible exponent
for the `2s`-th smooth Weyl sum moment `smoothMeanValue k s P ⌊P^η⌋` for all `k ≥ 3` and `s : ℕ`,
by `k`-step downward induction on `auxMeanValue` using constant differencing parameter
`a = 1 / (k + Δ_s)` and `auxMeanValue_step_elim` + `auxMeanValue_terminal`.
-/

namespace Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound

open scoped BigOperators
open Real Finset

/-! ## Section 1: Monotonicity and Base Cases for Smooth Mean Values -/

theorem smoothMeanValue_mono_R {k s P R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) :
    smoothMeanValue k s P R₁ ≤ smoothMeanValue k s P R₂ := by
  rw [smoothMeanValue_eq_card, smoothMeanValue_eq_card]
  have hsub : smoothSet P R₁ ⊆ smoothSet P R₂ := smoothSet_mono_right hR
  have hpi : Fintype.piFinset (fun _ : Fin s => smoothSet P R₁) ⊆
      Fintype.piFinset (fun _ : Fin s => smoothSet P R₂) := by
    intro x hx
    rw [Fintype.mem_piFinset] at hx ⊢
    exact fun i => hsub (hx i)
  have hcard :
      (((Fintype.piFinset (fun _ : Fin s => smoothSet P R₁)) ×ˢ
        (Fintype.piFinset (fun _ : Fin s => smoothSet P R₁))).filter
        (fun p => (∑ i : Fin s, ((p.1 i) ^ k : ℤ)) =
                  (∑ i : Fin s, ((p.2 i) ^ k : ℤ)))).card ≤
      (((Fintype.piFinset (fun _ : Fin s => smoothSet P R₂)) ×ˢ
        (Fintype.piFinset (fun _ : Fin s => smoothSet P R₂))).filter
        (fun p => (∑ i : Fin s, ((p.1 i) ^ k : ℤ)) =
                  (∑ i : Fin s, ((p.2 i) ^ k : ℤ)))).card := by
    refine Finset.card_le_card (fun p hp => ?_)
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hpi hp.1.1, hpi hp.1.2⟩, hp.2⟩
  exact_mod_cast hcard

theorem qFriableSet_mono_left {Q P q : ℕ} (hQP : Q ≤ P) :
    qFriableSet Q q ⊆ qFriableSet P q := by
  intro n hn
  unfold qFriableSet at hn ⊢
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, le_trans hn.1.2 hQP⟩, hn.2⟩

theorem smoothMeanValue_zero (k P R : ℕ) : smoothMeanValue k 0 P R = 1 := by
  unfold smoothMeanValue
  simp

theorem smoothMeanValue_one_le (k P R : ℕ) (hk : 1 ≤ k) :
    smoothMeanValue k 1 P R ≤ (P : ℝ) := by
  rw [smoothMeanValue_eq_card]
  have hcard :
      (((Fintype.piFinset (fun _ : Fin 1 => smoothSet P R)) ×ˢ
        (Fintype.piFinset (fun _ : Fin 1 => smoothSet P R))).filter
        (fun p => (∑ i : Fin 1, ((p.1 i) ^ k : ℤ)) =
                  (∑ i : Fin 1, ((p.2 i) ^ k : ℤ)))).card ≤ P := by
    calc (((Fintype.piFinset (fun _ : Fin 1 => smoothSet P R)) ×ˢ
          (Fintype.piFinset (fun _ : Fin 1 => smoothSet P R))).filter
          (fun p => (∑ i : Fin 1, ((p.1 i) ^ k : ℤ)) =
                    (∑ i : Fin 1, ((p.2 i) ^ k : ℤ)))).card
        ≤ (Finset.Icc 1 P).card := by
          refine Finset.card_le_card_of_injOn (fun p => p.1 0) ?_ ?_
          · intro p hp
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
              Fintype.mem_piFinset] at hp
            have hmem := mem_smoothSet.mp (hp.1.1 0)
            exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hmem.1, hmem.2.1⟩)
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
              Fintype.mem_piFinset, Fin.sum_univ_one] at hp₁ hp₂
            have hpow_inj : ∀ a b : ℕ, ((a ^ k : ℕ) : ℤ) = ((b ^ k : ℕ) : ℤ) → a = b := by
              intro a b hab
              have hab' : a ^ k = b ^ k := by exact_mod_cast hab
              exact Nat.pow_left_injective (by omega : k ≠ 0) hab'
            have h1eq : p₁.1 0 = p₁.2 0 := hpow_inj _ _ hp₁.2
            have h2eq : p₂.1 0 = p₂.2 0 := hpow_inj _ _ hp₂.2
            refine Prod.ext ?_ ?_
            · ext i; fin_cases i; exact heq
            · ext i; fin_cases i; exact h1eq.symm.trans (heq.trans h2eq)
      _ = P := by simp
  exact_mod_cast hcard

/-! ## Section 2: Positivity and Size Bounds for `psiDerivNat` -/

theorem psiDerivNat_pos (k : ℕ) (u : List (ℕ × ℕ)) (z : ℕ)
    (hlen : u.length < k) (hu_pos : ∀ p ∈ u, 1 ≤ p.1) (hz : 1 ≤ z) :
    1 ≤ psiDerivNat k u z := by
  set Q := wooleyPsiPoly k u
  have hdl := wooleyPsiPoly_natDegree_and_leadingCoeff k u (le_of_lt hlen) hu_pos
  have hdeg_pos : 1 ≤ Q.natDegree := by
    have h1 : Q.natDegree = k - u.length := hdl.1
    omega
  have hlc_pos : 0 < Q.leadingCoeff := by
    rw [hdl.2]
    have h1 : 0 < k.descFactorial u.length := Nat.descFactorial_pos.mpr (le_of_lt hlen)
    have h2 : 0 < (u.map Prod.fst).prod := by
      apply List.prod_pos
      intro x hx
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
      exact lt_of_lt_of_le Nat.zero_lt_one (hu_pos q hq)
    positivity
  have hcoeff_nn : ∀ j, 0 ≤ Q.derivative.coeff j := by
    intro j
    rw [Polynomial.coeff_derivative]
    exact mul_nonneg (wooleyPsiPoly_coeff_nonneg k u (j + 1)) (by positivity)
  have heval_ge : (1 : ℤ) ≤ Q.derivative.eval (z : ℤ) := by
    rw [Polynomial.eval_eq_sum_range]
    have hmem : Q.natDegree - 1 ∈ Finset.range (Q.derivative.natDegree + 1) := by
      rw [Finset.mem_range]
      have hdeg_d : Q.derivative.natDegree = Q.natDegree - 1 := by
        refine le_antisymm (Polynomial.natDegree_derivative_le Q) ?_
        refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [Polynomial.coeff_derivative]
        have hsub : Q.natDegree - 1 + 1 = Q.natDegree := by omega
        rw [hsub]
        have hlc_eq : Q.coeff Q.natDegree = Q.leadingCoeff := rfl
        rw [hlc_eq]
        have h1 : ((Q.natDegree - 1 : ℕ) + 1 : ℤ) ≠ 0 := by omega
        exact mul_ne_zero (ne_of_gt hlc_pos) h1
      omega
    have hterm_ge : (1 : ℤ) ≤ Q.derivative.coeff (Q.natDegree - 1) * (z : ℤ) ^ (Q.natDegree - 1) := by
      rw [Polynomial.coeff_derivative]
      have hsub : Q.natDegree - 1 + 1 = Q.natDegree := by omega
      rw [hsub]
      have hlc_eq : Q.coeff Q.natDegree = Q.leadingCoeff := rfl
      rw [hlc_eq]
      have hz1 : (1 : ℤ) ≤ (z : ℤ) ^ (Q.natDegree - 1) := one_le_pow₀ (by exact_mod_cast hz)
      have hdeg1 : (1 : ℤ) ≤ (Q.natDegree : ℤ) := by exact_mod_cast hdeg_pos
      have hmul : (1 : ℤ) ≤ Q.leadingCoeff * ((Q.natDegree - 1 : ℕ) + 1 : ℤ) := by
        have hcast : ((Q.natDegree - 1 : ℕ) + 1 : ℤ) = (Q.natDegree : ℤ) := by exact_mod_cast hsub
        rw [hcast]
        nlinarith
      nlinarith
    have hsum_ge := Finset.single_le_sum
      (f := fun i => Q.derivative.coeff i * (z : ℤ) ^ i)
      (fun i _ => mul_nonneg (hcoeff_nn i) (pow_nonneg (by positivity) i))
      hmem
    exact le_trans hterm_ge hsum_ge
  change 1 ≤ (Q.derivative.eval (z : ℤ)).natAbs
  omega

private noncomputable def coeffSum (Q : Polynomial ℤ) : ℤ :=
  ∑ r ∈ Finset.range (Q.natDegree + 1), Q.coeff r

private theorem coeffSum_nonneg (Q : Polynomial ℤ) (hnn : ∀ j, 0 ≤ Q.coeff j) :
    0 ≤ coeffSum Q :=
  Finset.sum_nonneg (fun r _ => hnn r)

private theorem coeffSum_wooleyDiffStep_le (k h m P : ℕ) (Q : Polynomial ℤ)
    (hP : 1 ≤ P) (hh : h ≤ P) (hm : m ≤ P ^ 2)
    (hdeg : Q.natDegree ≤ k) (hnn : ∀ j, 0 ≤ Q.coeff j) :
    coeffSum (wooleyDiffStep k h m Q) ≤
      ((k + 1 : ℕ) : ℤ) * (2 : ℤ) ^ k * (P : ℤ) ^ (k + 2 * k ^ 2) * coeffSum Q := by
  have hstep_deg : (wooleyDiffStep k h m Q).natDegree ≤ k := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le k, fun r hr => ?_⟩
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le k, fun i hi => ?_⟩
    refine le_trans (Polynomial.natDegree_monomial_le _) ?_
    rw [Finset.mem_range] at hr hi
    omega
  have hsum_eq : coeffSum (wooleyDiffStep k h m Q) =
      ∑ j ∈ Finset.range (k + 1), (wooleyDiffStep k h m Q).coeff j := by
    unfold coeffSum
    refine (Finset.sum_subset (Finset.range_mono (by omega)) (fun j _ hj => ?_))
    rw [Finset.mem_range] at hj
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hsum_eq]
  have hcoeff_expand : ∀ j, (wooleyDiffStep k h m Q).coeff j =
      ∑ r ∈ Finset.range (Q.natDegree + 1),
        ∑ i ∈ Finset.range r,
          if i = j then
            Q.coeff r * (Nat.choose r i : ℤ) * (h : ℤ) ^ (r - i) *
              ((m : ℤ) ^ k) ^ (r - i - 1)
          else 0 := by
    intro j
    unfold wooleyDiffStep
    have hsum : ∀ (S : Finset ℕ) (f : ℕ → Polynomial ℤ), (∑ x ∈ S, f x).coeff j = ∑ x ∈ S, (f x).coeff j :=
      fun S f => map_sum (Polynomial.lcoeff ℤ j) f S
    rw [hsum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [hsum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  simp_rw [hcoeff_expand]
  rw [Finset.sum_comm]
  have houter : (∑ r ∈ Finset.range (Q.natDegree + 1),
      ∑ j ∈ Finset.range (k + 1),
        ∑ i ∈ Finset.range r,
          if i = j then
            Q.coeff r * (Nat.choose r i : ℤ) * (h : ℤ) ^ (r - i) *
              ((m : ℤ) ^ k) ^ (r - i - 1)
          else 0) =
      ∑ r ∈ Finset.range (Q.natDegree + 1),
        ∑ i ∈ Finset.range r,
          Q.coeff r * (Nat.choose r i : ℤ) * (h : ℤ) ^ (r - i) *
            ((m : ℤ) ^ k) ^ (r - i - 1) := by
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hr hi
    have hik : i ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_ite_eq, ite_eq_left_iff]
    intro hne; exact absurd hik hne
  rw [houter]
  have hbound_r : ∀ r ∈ Finset.range (Q.natDegree + 1),
      (∑ i ∈ Finset.range r,
        Q.coeff r * (Nat.choose r i : ℤ) * (h : ℤ) ^ (r - i) *
          ((m : ℤ) ^ k) ^ (r - i - 1)) ≤
      ((k + 1 : ℕ) : ℤ) * (2 : ℤ) ^ k * (P : ℤ) ^ (k + 2 * k ^ 2) * Q.coeff r := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hP1 : (1 : ℤ) ≤ (P : ℤ) := by exact_mod_cast hP
    have hterm : ∀ i ∈ Finset.range r,
        Q.coeff r * (Nat.choose r i : ℤ) * (h : ℤ) ^ (r - i) *
          ((m : ℤ) ^ k) ^ (r - i - 1) ≤
        (2 : ℤ) ^ k * (P : ℤ) ^ (k + 2 * k ^ 2) * Q.coeff r := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hch : (Nat.choose r i : ℤ) ≤ (2 : ℤ) ^ k := by
        have h1 : Nat.choose r i ≤ 2 ^ r := by
          have := Nat.sum_range_choose r
          have hmem : i ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
          exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem) (le_of_eq this)
        have h2 : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast le_trans h1 h2
      have hhp : (h : ℤ) ^ (r - i) ≤ (P : ℤ) ^ k := by
        calc (h : ℤ) ^ (r - i) ≤ (P : ℤ) ^ (r - i) :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast hh) _
          _ ≤ (P : ℤ) ^ k := pow_le_pow_right₀ hP1 (by omega)
      have hmp : ((m : ℤ) ^ k) ^ (r - i - 1) ≤ (P : ℤ) ^ (2 * k ^ 2) := by
        have hmk : (m : ℤ) ^ k ≤ ((P : ℤ) ^ 2) ^ k :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm) k
        have hmk' : (m : ℤ) ^ k ≤ (P : ℤ) ^ (2 * k) := by
          rwa [← pow_mul] at hmk
        calc ((m : ℤ) ^ k) ^ (r - i - 1)
            ≤ ((P : ℤ) ^ (2 * k)) ^ (r - i - 1) := pow_le_pow_left₀ (by positivity) hmk' _
          _ = (P : ℤ) ^ (2 * k * (r - i - 1)) := by rw [← pow_mul]
          _ ≤ (P : ℤ) ^ (2 * k ^ 2) := by
              refine pow_le_pow_right₀ hP1 ?_
              have : r - i - 1 ≤ k := by omega
              calc 2 * k * (r - i - 1) ≤ 2 * k * k := Nat.mul_le_mul_left _ this
                _ = 2 * k ^ 2 := by ring
      have hprod : (Nat.choose r i : ℤ) * (h : ℤ) ^ (r - i) * ((m : ℤ) ^ k) ^ (r - i - 1) ≤
          (2 : ℤ) ^ k * (P : ℤ) ^ (k + 2 * k ^ 2) := by
        rw [pow_add]
        have h12 : (Nat.choose r i : ℤ) * (h : ℤ) ^ (r - i) ≤ (2 : ℤ) ^ k * (P : ℤ) ^ k :=
          mul_le_mul hch hhp (by positivity) (by positivity)
        have h123 := mul_le_mul h12 hmp (by positivity) (by positivity)
        linarith
      calc Q.coeff r * (Nat.choose r i : ℤ) * (h : ℤ) ^ (r - i) * ((m : ℤ) ^ k) ^ (r - i - 1)
          = ((Nat.choose r i : ℤ) * (h : ℤ) ^ (r - i) * ((m : ℤ) ^ k) ^ (r - i - 1)) * Q.coeff r := by
            ring
        _ ≤ ((2 : ℤ) ^ k * (P : ℤ) ^ (k + 2 * k ^ 2)) * Q.coeff r :=
            mul_le_mul_of_nonneg_right hprod (hnn r)
    calc (∑ i ∈ Finset.range r,
            Q.coeff r * (Nat.choose r i : ℤ) * (h : ℤ) ^ (r - i) *
              ((m : ℤ) ^ k) ^ (r - i - 1))
        ≤ ∑ _i ∈ Finset.range r, (2 : ℤ) ^ k * (P : ℤ) ^ (k + 2 * k ^ 2) * Q.coeff r :=
          Finset.sum_le_sum hterm
      _ = (r : ℤ) * ((2 : ℤ) ^ k * (P : ℤ) ^ (k + 2 * k ^ 2) * Q.coeff r) := by
          simp [Finset.sum_const]
      _ ≤ ((k + 1 : ℕ) : ℤ) * ((2 : ℤ) ^ k * (P : ℤ) ^ (k + 2 * k ^ 2) * Q.coeff r) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r ≤ k + 1)) ?_
          exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hnn r)
      _ = ((k + 1 : ℕ) : ℤ) * (2 : ℤ) ^ k * (P : ℤ) ^ (k + 2 * k ^ 2) * Q.coeff r := by ring
  calc (∑ r ∈ Finset.range (Q.natDegree + 1),
          ∑ i ∈ Finset.range r,
            Q.coeff r * (Nat.choose r i : ℤ) * (h : ℤ) ^ (r - i) *
              ((m : ℤ) ^ k) ^ (r - i - 1))
      ≤ ∑ r ∈ Finset.range (Q.natDegree + 1),
          ((k + 1 : ℕ) : ℤ) * (2 : ℤ) ^ k * (P : ℤ) ^ (k + 2 * k ^ 2) * Q.coeff r :=
        Finset.sum_le_sum hbound_r
    _ = ((k + 1 : ℕ) : ℤ) * (2 : ℤ) ^ k * (P : ℤ) ^ (k + 2 * k ^ 2) * coeffSum Q := by
        rw [← Finset.mul_sum]; rfl

theorem psiDerivNat_le_pow (k P : ℕ) (u : List (ℕ × ℕ)) (z : ℕ)
    (hP : 1 ≤ P) (hlen : u.length ≤ k)
    (hu_pos : ∀ p ∈ u, 1 ≤ p.1)
    (hu_bd : ∀ p ∈ u, p.1 ≤ P ∧ p.2 ≤ P ^ 2) (hz : z ≤ P) :
    (psiDerivNat k u z : ℝ) ≤
      (((k : ℝ) * (((k + 1 : ℝ) * (2 : ℝ) ^ k) ^ k))) *
        (P : ℝ) ^ (k * (k + 2 * k ^ 2) + k) := by
  have hcs_ind : ∀ l : List (ℕ × ℕ), l.length ≤ k →
      (∀ p ∈ l, 1 ≤ p.1) → (∀ p ∈ l, p.1 ≤ P ∧ p.2 ≤ P ^ 2) →
      coeffSum (wooleyPsiPoly k l) ≤
        (((k + 1 : ℕ) : ℤ) * (2 : ℤ) ^ k * (P : ℤ) ^ (k + 2 * k ^ 2)) ^ l.length := by
    intro l
    induction l with
    | nil =>
      intro _ _ _
      simp only [wooleyPsiPoly_nil, List.length_nil, pow_zero]
      unfold coeffSum
      rw [Polynomial.natDegree_X_pow]
      rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hr; simp [Polynomial.coeff_X_pow, hr]
      · intro hk; simp at hk
    | cons p rest ih =>
      intro hlen' hpos' hbd'
      rcases p with ⟨h, m⟩
      simp only [List.length_cons] at hlen' ⊢
      have hrest_deg : (wooleyPsiPoly k rest).natDegree ≤ k := by
        have := (wooleyPsiPoly_natDegree_and_leadingCoeff k rest (by omega)
          (fun q hq => hpos' q (List.mem_cons_of_mem _ hq))).1
        omega
      have hrest_bd := ih (by omega)
        (fun q hq => hpos' q (List.mem_cons_of_mem _ hq))
        (fun q hq => hbd' q (List.mem_cons_of_mem _ hq))
      have hhm := hbd' (h, m) (List.mem_cons_self ..)
      have hstep := coeffSum_wooleyDiffStep_le k h m P (wooleyPsiPoly k rest)
        hP hhm.1 hhm.2 hrest_deg (wooleyPsiPoly_coeff_nonneg k rest)
      rw [wooleyPsiPoly, pow_succ']
      exact le_trans hstep (mul_le_mul_of_nonneg_left hrest_bd (by positivity))
  have hcs := hcs_ind u hlen hu_pos hu_bd
  have hbase_ge1 : (1 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * (2 : ℤ) ^ k * (P : ℤ) ^ (k + 2 * k ^ 2) := by
    have h1 : (1 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by omega
    have h2 : (1 : ℤ) ≤ (2 : ℤ) ^ k := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℤ) ≤ (P : ℤ) ^ (k + 2 * k ^ 2) := one_le_pow₀ (by exact_mod_cast hP)
    have h12 : (1 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * (2 : ℤ) ^ k := by nlinarith
    nlinarith
  have hcs_k : coeffSum (wooleyPsiPoly k u) ≤
      (((k + 1 : ℕ) : ℤ) * (2 : ℤ) ^ k * (P : ℤ) ^ (k + 2 * k ^ 2)) ^ k :=
    le_trans hcs (pow_le_pow_right₀ hbase_ge1 hlen)
  set Q := wooleyPsiPoly k u
  have hQdeg : Q.natDegree ≤ k := by
    have h1 : Q.natDegree = k - u.length := (wooleyPsiPoly_natDegree_and_leadingCoeff k u hlen hu_pos).1
    omega
  have hQnn : ∀ j, 0 ≤ Q.coeff j := wooleyPsiPoly_coeff_nonneg k u
  have hderiv_nn : 0 ≤ Q.derivative.eval (z : ℤ) := by
    rw [Polynomial.eval_eq_sum_range]
    refine Finset.sum_nonneg (fun j _ => ?_)
    rw [Polynomial.coeff_derivative]
    exact mul_nonneg (mul_nonneg (hQnn (j + 1)) (by positivity)) (pow_nonneg (by positivity) j)
  have hderiv_le : Q.derivative.eval (z : ℤ) ≤ (k : ℤ) * (P : ℤ) ^ k * coeffSum Q := by
    by_cases h0 : Q.natDegree = 0
    · have hQconst : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hd0 : Q.derivative = 0 := by rw [hQconst, Polynomial.derivative_C]
      rw [hd0, Polynomial.eval_zero]
      exact mul_nonneg (by positivity) (coeffSum_nonneg Q hQnn)
    · rw [Polynomial.eval_eq_sum_range]
      have hdeg_d : Q.derivative.natDegree ≤ Q.natDegree - 1 := Polynomial.natDegree_derivative_le Q
      have hterm_le : ∀ j ∈ Finset.range (Q.derivative.natDegree + 1),
          Q.derivative.coeff j * (z : ℤ) ^ j ≤ (k : ℤ) * (P : ℤ) ^ k * Q.coeff (j + 1) := by
        intro j hj
        rw [Finset.mem_range] at hj
        rw [Polynomial.coeff_derivative]
        have hj1 : j + 1 ≤ k := by omega
        have hzj : (z : ℤ) ^ j ≤ (P : ℤ) ^ k := by
          calc (z : ℤ) ^ j ≤ (P : ℤ) ^ j := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hz) j
            _ ≤ (P : ℤ) ^ k := pow_le_pow_right₀ (by exact_mod_cast hP) (by omega)
        have hjk : ((j : ℤ) + 1) ≤ (k : ℤ) := by exact_mod_cast hj1
        have hmul : ((j : ℤ) + 1) * (z : ℤ) ^ j ≤ (k : ℤ) * (P : ℤ) ^ k :=
          mul_le_mul hjk hzj (by positivity) (by positivity)
        calc Q.coeff (j + 1) * ((j : ℤ) + 1) * (z : ℤ) ^ j
            = (((j : ℤ) + 1) * (z : ℤ) ^ j) * Q.coeff (j + 1) := by ring
          _ ≤ ((k : ℤ) * (P : ℤ) ^ k) * Q.coeff (j + 1) :=
              mul_le_mul_of_nonneg_right hmul (hQnn (j + 1))
      calc (∑ j ∈ Finset.range (Q.derivative.natDegree + 1), Q.derivative.coeff j * (z : ℤ) ^ j)
          ≤ ∑ j ∈ Finset.range (Q.derivative.natDegree + 1), (k : ℤ) * (P : ℤ) ^ k * Q.coeff (j + 1) :=
            Finset.sum_le_sum hterm_le
        _ = (k : ℤ) * (P : ℤ) ^ k * ∑ j ∈ Finset.range (Q.derivative.natDegree + 1), Q.coeff (j + 1) := by
            rw [← Finset.mul_sum]
        _ ≤ (k : ℤ) * (P : ℤ) ^ k * coeffSum Q := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            unfold coeffSum
            have hinj : (Finset.range (Q.derivative.natDegree + 1)).image (· + 1) ⊆
                Finset.range (Q.natDegree + 1) := by
              intro r hr
              rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
              rw [Finset.mem_range] at hj ⊢
              omega
            rw [← Finset.sum_image (f := fun r => Q.coeff r) (fun _ _ _ _ h => by omega)]
            exact Finset.sum_le_sum_of_subset_of_nonneg hinj (fun r _ _ => hQnn r)
  have hnat_le : (psiDerivNat k u z : ℤ) ≤
      (k : ℤ) * (P : ℤ) ^ k *
        (((k + 1 : ℕ) : ℤ) * (2 : ℤ) ^ k * (P : ℤ) ^ (k + 2 * k ^ 2)) ^ k := by
    unfold psiDerivNat
    rw [Int.natAbs_of_nonneg hderiv_nn]
    exact le_trans hderiv_le (mul_le_mul_of_nonneg_left hcs_k (by positivity))
  have hreal : (psiDerivNat k u z : ℝ) ≤
      (k : ℝ) * (P : ℝ) ^ k *
        (((k + 1 : ℝ) * (2 : ℝ) ^ k * (P : ℝ) ^ (k + 2 * k ^ 2))) ^ k := by
    exact_mod_cast hnat_le
  calc (psiDerivNat k u z : ℝ)
      ≤ (k : ℝ) * (P : ℝ) ^ k *
          (((k + 1 : ℝ) * (2 : ℝ) ^ k * (P : ℝ) ^ (k + 2 * k ^ 2))) ^ k := hreal
    _ = ((k : ℝ) * (((k + 1 : ℝ) * (2 : ℝ) ^ k) ^ k)) *
          (P : ℝ) ^ (k * (k + 2 * k ^ 2) + k) := by
        rw [mul_pow, ← pow_mul, mul_comm (k + 2 * k ^ 2) k, pow_add]
        ring

/-! ## Section 3: Algebraic Recurrence Inequalities for `wooleyDeltaCk` -/

/-- Decay factor `c_k = 1 - 1 / k` for Wooley's constant-step iteration. -/
noncomputable def wooleyCk (k : ℕ) : ℝ := 1 - 1 / (k : ℝ)

/-- Permissible exponent sequence `Δ_k(s) = wooleyDelta k (1 - 1 / k) s`. -/
noncomputable def wooleyDeltaCk (k s : ℕ) : ℝ := wooleyDelta k (wooleyCk k) s

theorem wooleyCk_pos {k : ℕ} (hk : 3 ≤ k) : 0 < wooleyCk k := by
  unfold wooleyCk
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have : 1 / (k : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

theorem wooleyCk_le_one {k : ℕ} (hk : 3 ≤ k) : wooleyCk k ≤ 1 := by
  unfold wooleyCk
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have : 0 < 1 / (k : ℝ) := by positivity
  linarith

theorem wooleyDeltaCk_pos {k : ℕ} (hk : 3 ≤ k) (s : ℕ) : 0 < wooleyDeltaCk k s :=
  wooleyDelta_pos hk (wooleyCk_pos hk) (wooleyCk_le_one hk) s

theorem wooleyDeltaCk_le_k {k : ℕ} (hk : 3 ≤ k) (s : ℕ) : wooleyDeltaCk k s ≤ (k : ℝ) :=
  wooleyDelta_le_k hk (wooleyCk_pos hk) (wooleyCk_le_one hk) s

theorem wooleyDeltaCk_succ {k : ℕ} (s : ℕ) :
    wooleyDeltaCk k (s + 1) =
      wooleyDeltaCk k s * (1 - 2 * wooleyCk k / ((k : ℝ) + wooleyDeltaCk k s)) := rfl

theorem wooleyDeltaCk_antitone {k : ℕ} (hk : 3 ≤ k) (s : ℕ) :
    wooleyDeltaCk k (s + 1) ≤ wooleyDeltaCk k s := by
  rw [wooleyDeltaCk_succ]
  have hpos := wooleyDeltaCk_pos hk s
  have hc := wooleyCk_pos hk
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : 0 < (k : ℝ) + wooleyDeltaCk k s := by linarith
  have hfrac : 0 ≤ 2 * wooleyCk k / ((k : ℝ) + wooleyDeltaCk k s) := div_nonneg (by linarith) hden.le
  nlinarith

theorem wooleyDeltaCk_le_one_step {k : ℕ} (hk : 3 ≤ k) {s : ℕ} (hs : 1 ≤ s) :
    wooleyDeltaCk k s ≤ (k : ℝ) - wooleyCk k := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  induction t with
  | zero =>
    rw [wooleyDeltaCk_succ]
    have h0 : wooleyDeltaCk k 0 = (k : ℝ) := rfl
    rw [h0]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp [hk0]
    ring_nf
    exact le_rfl
  | succ t ih =>
    exact le_trans (wooleyDeltaCk_antitone hk (t + 1)) (ih (by omega))

theorem wooleyDeltaCk_diff_le_ck {k : ℕ} (hk : 3 ≤ k) (s : ℕ) :
    wooleyDeltaCk k s - wooleyDeltaCk k (s + 1) ≤ wooleyCk k := by
  rw [wooleyDeltaCk_succ]
  have hpos := wooleyDeltaCk_pos hk s
  have hlek := wooleyDeltaCk_le_k hk s
  have hc := wooleyCk_pos hk
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : 0 < (k : ℝ) + wooleyDeltaCk k s := by linarith
  have hdiff : wooleyDeltaCk k s -
      wooleyDeltaCk k s * (1 - 2 * wooleyCk k / ((k : ℝ) + wooleyDeltaCk k s)) =
      2 * wooleyCk k * wooleyDeltaCk k s / ((k : ℝ) + wooleyDeltaCk k s) := by
    field_simp [hden.ne']
    ring
  rw [hdiff, div_le_iff₀ hden]
  nlinarith

theorem wooleyDeltaCk_diff_le_div {k : ℕ} (hk : 3 ≤ k) (s : ℕ) :
    wooleyDeltaCk k s - wooleyDeltaCk k (s + 1) ≤
      2 * wooleyDeltaCk k (s + 1) / ((k : ℝ) + wooleyDeltaCk k (s + 1) - 2) := by
  set d0 := wooleyDeltaCk k s
  set d1 := wooleyDeltaCk k (s + 1)
  have hd0_pos : 0 < d0 := wooleyDeltaCk_pos hk s
  have hd1_pos : 0 < d1 := wooleyDeltaCk_pos hk (s + 1)
  have hd1_le : d1 ≤ d0 := wooleyDeltaCk_antitone hk s
  have hc0 : 0 < wooleyCk k := wooleyCk_pos hk
  have hc1 : wooleyCk k ≤ 1 := wooleyCk_le_one hk
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden0 : 0 < (k : ℝ) + d0 := by linarith
  have hden1 : 0 < (k : ℝ) + d1 - 2 := by linarith
  have hden2 : 0 < (k : ℝ) + d0 - 2 * wooleyCk k := by linarith
  have hd1_eq : d1 = d0 * ((k : ℝ) + d0 - 2 * wooleyCk k) / ((k : ℝ) + d0) := by
    have hsucc : d1 = d0 * (1 - 2 * wooleyCk k / ((k : ℝ) + d0)) := wooleyDeltaCk_succ s
    rw [hsucc]
    field_simp [hden0.ne']
  have hdiff_eq : d0 - d1 = 2 * wooleyCk k * d1 / ((k : ℝ) + d0 - 2 * wooleyCk k) := by
    rw [hd1_eq]
    field_simp [hden0.ne', hden2.ne']
    ring
  rw [hdiff_eq, div_le_div_iff₀ hden2 hden1]
  have hnum : 2 * wooleyCk k * d1 ≤ 2 * d1 := by nlinarith
  have hden_le : (k : ℝ) + d1 - 2 ≤ (k : ℝ) + d0 - 2 * wooleyCk k := by linarith
  nlinarith

theorem wooleyDeltaCk_lambda_nonneg {k : ℕ} (hk : 3 ≤ k) (s : ℕ) :
    0 ≤ (2 * s : ℝ) - (k : ℝ) + wooleyDeltaCk k s := by
  induction s with
  | zero =>
    change 0 ≤ (2 * (0 : ℕ) : ℝ) - (k : ℝ) + (k : ℝ)
    simp
  | succ s ih =>
    have hdiff := wooleyDeltaCk_diff_le_ck hk s
    have hc1 := wooleyCk_le_one hk
    push_cast
    linarith

private theorem nat_add_one_le_two_pow (r : ℕ) : r + 1 ≤ 2 ^ r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [pow_succ]
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    omega

/-- Key Class-A algebraic bound: for all `k ≥ 3`, `s ≥ 1`, and `r ∈ [0, k - 1]` (representing
`j - 1` where `1 ≤ j ≤ k`),
`(d_{s-1} - d_s) * (d_s + k - r) - 2 * (k - 1 - r) ≤ 2^r * (2 / k) * d_s`. -/
theorem wooleyDeltaCk_t1_bound {k s r : ℕ} (hk : 3 ≤ k) (hs : 1 ≤ s) (hr : r ≤ k - 1) :
    (wooleyDeltaCk k (s - 1) - wooleyDeltaCk k s) * (wooleyDeltaCk k s + (k : ℝ) - (r : ℝ)) -
      2 * ((k : ℝ) - 1 - (r : ℝ)) ≤
      (2 : ℝ) ^ r * (2 / (k : ℝ)) * wooleyDeltaCk k s := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set d0 := wooleyDeltaCk k t
  set d1 := wooleyDeltaCk k (t + 1)
  set δ := d0 - d1
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hd1_pos : 0 < d1 := wooleyDeltaCk_pos hk (t + 1)
  have hd1_lek : d1 ≤ (k : ℝ) := wooleyDeltaCk_le_k hk (t + 1)
  have hd1_le1 : d1 ≤ (k : ℝ) - wooleyCk k := wooleyDeltaCk_le_one_step hk (by omega)
  have hδ_le_ck : δ ≤ wooleyCk k := wooleyDeltaCk_diff_le_ck hk t
  have hδ_le_div : δ ≤ 2 * d1 / ((k : ℝ) + d1 - 2) := wooleyDeltaCk_diff_le_div hk t
  have hr_le : (r : ℝ) ≤ (k : ℝ) - 1 := by
    have : (r : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hr
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
    exact this
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Nat.cast_zero, sub_zero, pow_zero, one_mul]
    have hmul : δ * (d1 + (k : ℝ)) ≤ wooleyCk k * ((k : ℝ) + (k : ℝ)) :=
      mul_le_mul hδ_le_ck (by linarith) (by linarith) (wooleyCk_pos hk).le
    have hck_eq : wooleyCk k * ((k : ℝ) + (k : ℝ)) = 2 * ((k : ℝ) - 1) := by
      unfold wooleyCk; field_simp [hk_pos.ne']; ring
    have hrhs_nn : 0 ≤ 2 / (k : ℝ) * d1 := by positivity
    linarith
  · by_cases hr1 : r = 1
    · subst hr1
      simp only [Nat.cast_one, pow_one]
      have hmul : δ * (d1 + (k : ℝ) - 1) ≤ wooleyCk k * (d1 + (k : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hδ_le_ck (by linarith)
      have hlin : wooleyCk k * (d1 + (k : ℝ) - 1) - 2 * ((k : ℝ) - 1 - 1) ≤
          2 * (2 / (k : ℝ)) * d1 := by
        unfold wooleyCk
        have h1 : d1 ≤ (k : ℝ) - 1 + 1 / (k : ℝ) := by
          unfold wooleyCk at hd1_le1; linarith
        -- Multiply through by k > 0
        suffices h : ((k : ℝ) - 1) * (d1 + (k : ℝ) - 1) - 2 * (k : ℝ) * ((k : ℝ) - 2) ≤ 4 * d1 by
          have hdiv := div_le_div_of_nonneg_right h hk_pos.le
          have hl : (((k : ℝ) - 1) * (d1 + (k : ℝ) - 1) - 2 * (k : ℝ) * ((k : ℝ) - 2)) / (k : ℝ) =
              (1 - 1 / (k : ℝ)) * (d1 + (k : ℝ) - 1) - 2 * ((k : ℝ) - 1 - 1) := by
            field_simp [hk_pos.ne']; ring
          have hr_eq : (4 * d1) / (k : ℝ) = 2 * (2 / (k : ℝ)) * d1 := by ring
          linarith
        have hk_d1 : (k : ℝ) * d1 ≤ (k : ℝ) * ((k : ℝ) - 1) + 1 := by
          have := mul_le_mul_of_nonneg_left h1 hk_pos.le
          have heq : (k : ℝ) * ((k : ℝ) - 1 + 1 / (k : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) + 1 := by
            field_simp [hk_pos.ne']
          linarith
        nlinarith
      linarith
    · have hr2 : 2 ≤ r := by omega
      have hden : 0 < (k : ℝ) + d1 - 2 := by linarith
      have hnum_le : d1 + (k : ℝ) - (r : ℝ) ≤ (k : ℝ) + d1 - 2 := by
        have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
        linarith
      have hmul : δ * (d1 + (k : ℝ) - (r : ℝ)) ≤ 2 * d1 := by
        calc δ * (d1 + (k : ℝ) - (r : ℝ))
            ≤ (2 * d1 / ((k : ℝ) + d1 - 2)) * ((k : ℝ) + d1 - 2) :=
              mul_le_mul hδ_le_div hnum_le (by linarith) (by positivity)
          _ = 2 * d1 := div_mul_cancel₀ _ hden.ne'
      have h2r : (r : ℝ) + 1 ≤ (2 : ℝ) ^ r := by exact_mod_cast nat_add_one_le_two_pow r
      by_cases hcmp : (k : ℝ) ≤ (2 : ℝ) ^ r
      · have h1 : 2 * d1 ≤ (2 : ℝ) ^ r * (2 / (k : ℝ)) * d1 := by
          have : 1 ≤ (2 : ℝ) ^ r / (k : ℝ) := (one_le_div hk_pos).mpr hcmp
          have heq : (2 : ℝ) ^ r * (2 / (k : ℝ)) * d1 = ((2 : ℝ) ^ r / (k : ℝ)) * (2 * d1) := by ring
          rw [heq]; nlinarith
        linarith
      · push Not at hcmp
        have hfac : 0 < 1 - (2 : ℝ) ^ r / (k : ℝ) := by
          rw [sub_pos, div_lt_one hk_pos]; exact hcmp
        have h2 : d1 * (1 - (2 : ℝ) ^ r / (k : ℝ)) ≤ (k : ℝ) - (2 : ℝ) ^ r := by
          calc d1 * (1 - (2 : ℝ) ^ r / (k : ℝ))
              ≤ (k : ℝ) * (1 - (2 : ℝ) ^ r / (k : ℝ)) := mul_le_mul_of_nonneg_right hd1_lek hfac.le
            _ = (k : ℝ) - (2 : ℝ) ^ r := by field_simp [hk_pos.ne']
        have h3 : (k : ℝ) - (2 : ℝ) ^ r ≤ (k : ℝ) - 1 - (r : ℝ) := by linarith
        have h4 : 2 * d1 - (2 : ℝ) ^ r * (2 / (k : ℝ)) * d1 =
            2 * (d1 * (1 - (2 : ℝ) ^ r / (k : ℝ))) := by ring
        linarith

/-- Terminal error bound: `2^{-k} * (d_s * (2 - d_s)) ≤ (2 / k) * d_s`, equivalently
`d_s * (2 - d_s) ≤ 2^k * (2 / k) * d_s`. -/
theorem wooleyDeltaCk_terminal_bound {k s : ℕ} (hk : 3 ≤ k) :
    wooleyDeltaCk k s * (2 - wooleyDeltaCk k s) ≤
      (2 : ℝ) ^ k * (2 / (k : ℝ)) * wooleyDeltaCk k s := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hd_pos : 0 < wooleyDeltaCk k s := wooleyDeltaCk_pos hk s
  have hk2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by
    have := nat_add_one_le_two_pow k
    exact_mod_cast (by omega : k ≤ 2 ^ k)
  have hratio : (1 : ℝ) ≤ (2 : ℝ) ^ k / (k : ℝ) := (one_le_div hk_pos).mpr hk2
  have h1 : 2 - wooleyDeltaCk k s ≤ 2 := by linarith
  have h2 : 2 ≤ (2 : ℝ) ^ k * (2 / (k : ℝ)) := by
    have : (2 : ℝ) ^ k * (2 / (k : ℝ)) = 2 * ((2 : ℝ) ^ k / (k : ℝ)) := by ring
    linarith
  nlinarith

/-- Main threshold for `wooleyDeltaCk`: when `2 * s ≥ k * (log k + log log k + 4)`,
`wooleyDeltaCk k s ≤ 1 / log k`. -/
theorem wooleyDeltaCk_le_inv_log {k s : ℕ} (hk : 3 ≤ k)
    (hs : (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4) ≤ 2 * (s : ℝ)) :
    wooleyDeltaCk k s ≤ 1 / Real.log (k : ℝ) := by
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith [one_lt_log_of_three_le hk]
  have hlog_le : Real.log (k : ℝ) ≤ (k : ℝ) - 1 := Real.log_le_sub_one_of_pos hk_pos
  have hloglog_le : Real.log (Real.log (k : ℝ)) ≤ Real.log (k : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hlog_pos
  -- Bound (log k + log log k + 4) / k ≤ 3 for k ≥ 3
  have hfrac_le : (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4) / (k : ℝ) ≤ 3 := by
    rw [div_le_iff₀ hk_pos]
    linarith
  have hcs_ge : Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 1 ≤
      2 * wooleyCk k * (s : ℝ) / (k : ℝ) := by
    have hdiv : Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4 ≤ 2 * (s : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]; linarith
    have hmul : wooleyCk k * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4) ≤
        wooleyCk k * (2 * (s : ℝ) / (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hdiv (wooleyCk_pos hk).le
    have hlhs : wooleyCk k * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4) =
        (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4) -
        (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) + 4) / (k : ℝ) := by
      unfold wooleyCk; ring
    have hrhs : wooleyCk k * (2 * (s : ℝ) / (k : ℝ)) = 2 * wooleyCk k * (s : ℝ) / (k : ℝ) := by
      ring
    linarith
  have hexp_arg : 1 - 2 * wooleyCk k * (s : ℝ) / (k : ℝ) ≤
      -(Real.log (k : ℝ) + Real.log (Real.log (k : ℝ))) := by linarith
  calc wooleyDeltaCk k s
      ≤ (k : ℝ) * Real.exp (1 - 2 * wooleyCk k * (s : ℝ) / (k : ℝ)) :=
        wooleyDelta_le_exp hk (wooleyCk_pos hk) (wooleyCk_le_one hk) s
    _ ≤ (k : ℝ) * Real.exp (-(Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hk_pos.le
    _ = (k : ℝ) * ((k : ℝ) * Real.log (k : ℝ))⁻¹ := by
        rw [Real.exp_neg, Real.exp_add, Real.exp_log hk_pos, Real.exp_log hlog_pos]
    _ = 1 / Real.log (k : ℝ) := by field_simp [hk_pos.ne', hlog_pos.ne']

/-- Minor-arc threshold for `wooleyDeltaCk`: when `2 * t ≥ k * (log k + 8)`,
`wooleyDeltaCk k t ≤ 1 / 40`. -/
theorem wooleyDeltaCk_le_fortieth {k t : ℕ} (hk : 3 ≤ k)
    (ht : (k : ℝ) * (Real.log (k : ℝ) + 8) ≤ 2 * (t : ℝ)) :
    wooleyDeltaCk k t ≤ 1 / 40 := by
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog_le : Real.log (k : ℝ) ≤ (k : ℝ) - 1 := Real.log_le_sub_one_of_pos hk_pos
  have hfrac_le : (Real.log (k : ℝ) + 8) / (k : ℝ) ≤ 4 := by
    rw [div_le_iff₀ hk_pos]
    linarith
  have hct_ge : Real.log (k : ℝ) + 4 ≤ 2 * wooleyCk k * (t : ℝ) / (k : ℝ) := by
    have hdiv : Real.log (k : ℝ) + 8 ≤ 2 * (t : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]; linarith
    have hmul : wooleyCk k * (Real.log (k : ℝ) + 8) ≤ wooleyCk k * (2 * (t : ℝ) / (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hdiv (wooleyCk_pos hk).le
    have hlhs : wooleyCk k * (Real.log (k : ℝ) + 8) =
        (Real.log (k : ℝ) + 8) - (Real.log (k : ℝ) + 8) / (k : ℝ) := by
      unfold wooleyCk; ring
    have hrhs : wooleyCk k * (2 * (t : ℝ) / (k : ℝ)) = 2 * wooleyCk k * (t : ℝ) / (k : ℝ) := by
      ring
    linarith
  have hexp_arg : 1 - 2 * wooleyCk k * (t : ℝ) / (k : ℝ) ≤ -(Real.log (k : ℝ) + 3) := by linarith
  -- Wait: use e^4 ≥ 40 by requiring log k + 9 or using hfrac_le ≤ 3!
  -- Actually (log k + 8)/k ≤ (k - 1 + 8)/k = 1 + 7/k ≤ 1 + 7/3 = 10/3 < 4,
  -- so with log k + 9 we get log k + 5, or here let's check exp 4 ≥ 40!
  -- Better: (log k + 8) / k ≤ 3 + 1/3? At k=3: (1.1 + 8)/3 = 3.033 > 3!
  -- So log k + 8 - 3.1 = log k + 4.9 -> exp(-3.9) = 1/49.4 < 1/40!
  have hlog3 : Real.log (k : ℝ) ≤ (k : ℝ) - 1 := hlog_le
  have hct_ge' : Real.log (k : ℝ) + 4.7 ≤ 2 * wooleyCk k * (t : ℝ) / (k : ℝ) := by
    have hfrac_le' : (Real.log (k : ℝ) + 8) / (k : ℝ) ≤ 3.3 := by
      rw [div_le_iff₀ hk_pos]
      -- log k + 8 ≤ 3.3 * k for k ≥ 3: since log k ≤ k - 1, k + 7 ≤ 3.3 * k iff 7 ≤ 2.3 * k,
      -- and for k = 3, 2.3 * 3 = 6.9 < 7! Use log k ≤ k/2 + 1/2? No, log 3 < 1.2!
      -- Actually log x ≤ x/e < x/2.5! Since log(x/3) ≤ x/3 - 1, log x ≤ x/3 - 1 + log 3 < x/3 + 0.2!
      have hlog_div : Real.log ((k : ℝ) / 3) ≤ (k : ℝ) / 3 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hlog3_lt : Real.log 3 ≤ 1.2 := by
        have h3 : (3 : ℝ) ≤ Real.exp 1.2 := by
          have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h2 : (1.2 : ℝ) ≤ Real.exp 0.2 := by linarith [Real.add_one_le_exp (0.2 : ℝ)]
          have hmul : (2.7 : ℝ) * 1.2 ≤ Real.exp 1 * Real.exp 0.2 :=
            mul_le_mul h1 h2 (by norm_num) (Real.exp_pos 1).le
          rw [← Real.exp_add] at hmul
          norm_num at hmul ⊢
          linarith
        have h := Real.log_le_log (by norm_num) h3
        rwa [Real.log_exp] at h
      have hlogk : Real.log (k : ℝ) = Real.log ((k : ℝ) / 3) + Real.log 3 := by
        rw [Real.log_div hk_pos.ne' (by norm_num)]; ring
      linarith
    have hdiv : Real.log (k : ℝ) + 8 ≤ 2 * (t : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]; linarith
    have hmul : wooleyCk k * (Real.log (k : ℝ) + 8) ≤ wooleyCk k * (2 * (t : ℝ) / (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hdiv (wooleyCk_pos hk).le
    have hlhs : wooleyCk k * (Real.log (k : ℝ) + 8) =
        (Real.log (k : ℝ) + 8) - (Real.log (k : ℝ) + 8) / (k : ℝ) := by
      unfold wooleyCk; ring
    have hrhs : wooleyCk k * (2 * (t : ℝ) / (k : ℝ)) = 2 * wooleyCk k * (t : ℝ) / (k : ℝ) := by
      ring
    linarith
  have hexp_arg' : 1 - 2 * wooleyCk k * (t : ℝ) / (k : ℝ) ≤ -(Real.log (k : ℝ) + 3.7) := by
    linarith
  have he37 : (40 : ℝ) ≤ Real.exp 3.7 := by
    have hm : (0.95 : ℝ) ≤ Real.exp (-0.05) := by linarith [Real.add_one_le_exp (-0.05 : ℝ)]
    have h6 : (0.95 : ℝ) ^ 6 ≤ (Real.exp (-0.05)) ^ 6 := pow_le_pow_left₀ (by norm_num) hm 6
    have h6eq : (Real.exp (-0.05)) ^ 6 = Real.exp (-0.3) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h6eq] at h6
    have h1' : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h4 : (2.718 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h1' 4
    have h4eq : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h4eq] at h4
    have hprod : (2.718 : ℝ) ^ 4 * (0.95 : ℝ) ^ 6 ≤ Real.exp 4 * Real.exp (-0.3) :=
      mul_le_mul h4 h6 (by positivity) (Real.exp_pos 4).le
    rw [← Real.exp_add] at hprod
    have h37 : (4 : ℝ) + -0.3 = 3.7 := by norm_num
    rw [h37] at hprod
    have hnum : (40 : ℝ) ≤ (2.718 : ℝ) ^ 4 * (0.95 : ℝ) ^ 6 := by norm_num
    linarith
  calc wooleyDeltaCk k t
      ≤ (k : ℝ) * Real.exp (1 - 2 * wooleyCk k * (t : ℝ) / (k : ℝ)) :=
        wooleyDelta_le_exp hk (wooleyCk_pos hk) (wooleyCk_le_one hk) t
    _ ≤ (k : ℝ) * Real.exp (-(Real.log (k : ℝ) + 3.7)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg') hk_pos.le
    _ = (k : ℝ) * ((k : ℝ) * Real.exp 3.7)⁻¹ := by
        rw [Real.exp_neg, Real.exp_add, Real.exp_log hk_pos]
    _ = 1 / Real.exp 3.7 := by field_simp [hk_pos.ne', (Real.exp_pos 3.7).ne']
    _ ≤ 1 / 40 := one_div_le_one_div_of_le (by norm_num) he37

/-! ## Section 4: Iterated Parameter Sets and `k`-Step Downward Induction -/

/-- Iterated parameter set `U_j` starting from `U_0 = {[]}`. -/
def iterParamSet (k P M R : ℕ) : ℕ → Finset (List (ℕ × ℕ))
  | 0 => {[]}
  | j + 1 => nextParamSet k P M R (iterParamSet k P M R j)

theorem iterParamSet_len (k P M R : ℕ) :
    ∀ j : ℕ, ∀ u ∈ iterParamSet k P M R j, u.length = j := by
  intro j
  induction j with
  | zero =>
    intro u hu
    simp [iterParamSet] at hu
    simp [hu]
  | succ j ih =>
    exact nextParamSet_len k P M R j _ ih

theorem iterParamSet_pos (k P M R : ℕ) :
    ∀ j : ℕ, ∀ u ∈ iterParamSet k P M R j, ∀ p ∈ u, 1 ≤ p.1 := by
  intro j
  induction j with
  | zero =>
    intro u hu p hp
    simp [iterParamSet] at hu
    subst hu
    simp at hp
  | succ j ih =>
    exact nextParamSet_pos k P M R _ ih

theorem iterParamSet_mem_bd (k P M R : ℕ) (_hM : 1 ≤ M) (hMR : M * R ≤ P ^ 2) :
    ∀ j : ℕ, ∀ u ∈ iterParamSet k P M R j, ∀ p ∈ u, p.1 ≤ P ∧ p.2 ≤ P ^ 2 := by
  intro j
  induction j with
  | zero =>
    intro u hu p hp
    simp [iterParamSet] at hu
    subst hu
    simp at hp
  | succ j ih =>
    intro u hu p hp
    simp only [iterParamSet, nextParamSet, Finset.mem_image, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_Ioc] at hu
    rcases hu with ⟨⟨⟨h, m⟩, u0⟩, ⟨⟨hh, hm⟩, hu0⟩, rfl⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨le_trans hh.2 (Nat.div_le_self P (M ^ k)), le_trans hm.2 hMR⟩
    · exact ih u0 hu0 p hp'

theorem card_iterParamSet_le (k P M R : ℕ) :
    ∀ j : ℕ, ((iterParamSet k P M R j).card : ℝ) ≤
      (((P / M ^ k : ℕ) : ℝ) * ((M * R : ℕ) : ℝ)) ^ j := by
  intro j
  induction j with
  | zero =>
    simp [iterParamSet]
  | succ j ih =>
    have hnat := card_nextParamSet_le k P M R (iterParamSet k P M R j)
    have hcast : ((iterParamSet k P M R (j + 1)).card : ℝ) ≤
        ((P / M ^ k : ℕ) : ℝ) * ((M * R : ℕ) : ℝ) * ((iterParamSet k P M R j).card : ℝ) := by
      exact_mod_cast hnat
    rw [pow_succ']
    exact le_trans hcast (mul_le_mul_of_nonneg_left ih (by positivity))

theorem card_iterParamSet_snd_le (k P M R : ℕ) :
    ∀ j : ℕ, (((iterParamSet k P M R j).image (List.map Prod.snd)).card : ℝ) ≤
      ((M * R : ℕ) : ℝ) ^ j := by
  intro j
  induction j with
  | zero =>
    simp [iterParamSet]
  | succ j ih =>
    have hnat := card_nextParamSet_snd_le k P M R (iterParamSet k P M R j)
    have hcast : (((iterParamSet k P M R (j + 1)).image (List.map Prod.snd)).card : ℝ) ≤
        ((M * R : ℕ) : ℝ) * (((iterParamSet k P M R j).image (List.map Prod.snd)).card : ℝ) := by
      exact_mod_cast hnat
    rw [pow_succ']
    exact le_trans hcast (mul_le_mul_of_nonneg_left ih (by positivity))

/-- Permissible exponent property for fixed `k, s, d`. -/
def IsPermissible (k s : ℕ) (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∃ C : ℝ, 0 < C ∧ ∀ P : ℕ, 1 ≤ P →
          smoothMeanValue k s P (Nat.floor ((P : ℝ) ^ η)) ≤
            C * (P : ℝ) ^ ((2 * s : ℝ) - (k : ℝ) + d + ε)

/-- Base case `s = 0`: `wooleyDeltaCk k 0 = k` is permissible. -/
theorem isPermissible_zero {k : ℕ} (_hk : 3 ≤ k) : IsPermissible k 0 (wooleyDeltaCk k 0) := by
  intro ε hε
  refine ⟨1, one_pos, le_rfl, fun η _ _ => ⟨1, one_pos, fun P hP => ?_⟩⟩
  rw [smoothMeanValue_zero, one_mul]
  have hexp : (2 * (0 : ℕ) : ℝ) - (k : ℝ) + wooleyDeltaCk k 0 + ε = ε := by
    change (2 * (0 : ℕ) : ℝ) - (k : ℝ) + (k : ℝ) + ε = ε
    ring
  rw [hexp]
  exact Real.one_le_rpow (by exact_mod_cast hP) hε.le

/-- Base case `s = 1`: `wooleyDeltaCk k 1 = k - (1 - 1/k)` is permissible. -/
theorem isPermissible_one {k : ℕ} (hk : 3 ≤ k) : IsPermissible k 1 (wooleyDeltaCk k 1) := by
  intro ε hε
  refine ⟨1, one_pos, le_rfl, fun η _ _ => ⟨1, one_pos, fun P hP => ?_⟩⟩
  rw [one_mul]
  have h1 : smoothMeanValue k 1 P (Nat.floor ((P : ℝ) ^ η)) ≤ (P : ℝ) :=
    smoothMeanValue_one_le k P _ (by omega)
  have hexp : (1 : ℝ) ≤ (2 * (1 : ℕ) : ℝ) - (k : ℝ) + wooleyDeltaCk k 1 + ε := by
    have hval : wooleyDeltaCk k 1 = (k : ℝ) - wooleyCk k := by
      rw [wooleyDeltaCk_succ]
      have h0 : wooleyDeltaCk k 0 = (k : ℝ) := rfl
      rw [h0]
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      field_simp [hk0]; ring
    rw [hval]
    have hc1 := wooleyCk_le_one hk
    push_cast
    linarith
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  calc smoothMeanValue k 1 P (Nat.floor ((P : ℝ) ^ η))
      ≤ (P : ℝ) := h1
    _ = (P : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (P : ℝ) ^ ((2 * (1 : ℕ) : ℝ) - (k : ℝ) + wooleyDeltaCk k 1 + ε) :=
        Real.rpow_le_rpow_of_exponent_le hP1 hexp

set_option maxHeartbeats 2400000 in
/-- Inductive step: from `IsPermissible k (s - 1) (wooleyDeltaCk k (s - 1))` and
`IsPermissible k s (wooleyDeltaCk k s)` with `s ≥ 1`, deduce
`IsPermissible k (s + 1) (wooleyDeltaCk k (s + 1))`. -/
theorem isPermissible_step {k s : ℕ} (hk : 3 ≤ k) (hs : 1 ≤ s)
    (hprev : IsPermissible k (s - 1) (wooleyDeltaCk k (s - 1)))
    (hcurr : IsPermissible k s (wooleyDeltaCk k s)) :
    IsPermissible k (s + 1) (wooleyDeltaCk k (s + 1)) := by
  intro ε hε
  set d0 := wooleyDeltaCk k (s - 1)
  set d1 := wooleyDeltaCk k s
  set d2 := wooleyDeltaCk k (s + 1)
  set lam0 : ℝ := (2 * (s - 1 : ℕ) : ℝ) - (k : ℝ) + d0
  set lam1 : ℝ := (2 * s : ℝ) - (k : ℝ) + d1
  set lam2 : ℝ := (2 * (s + 1 : ℕ) : ℝ) - (k : ℝ) + d2
  set a : ℝ := 1 / ((k : ℝ) + d1)
  set Cstar : ℝ := 2 * (k : ℝ) / ((k : ℝ) + d1)
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hd1_pos : 0 < d1 := wooleyDeltaCk_pos hk s
  have hd1_lek : d1 ≤ (k : ℝ) := wooleyDeltaCk_le_k hk s
  have hden_pos : 0 < (k : ℝ) + d1 := by linarith
  have ha_pos : 0 < a := by positivity
  have hka_lt : (k : ℝ) * a < 1 := by
    dsimp only [a]; rw [mul_one_div, div_lt_one hden_pos]; linarith
  have h1_sub_ka : 0 < 1 - (k : ℝ) * a := by linarith
  have hlam0_nn : 0 ≤ lam0 := wooleyDeltaCk_lambda_nonneg hk (s - 1)
  have hlam1_nn : 0 ≤ lam1 := wooleyDeltaCk_lambda_nonneg hk s
  have hlam2_nn : 0 ≤ lam2 := wooleyDeltaCk_lambda_nonneg hk (s + 1)
  -- Choose small error budget δ so that total slack ≤ ε
  set M_slack : ℝ := 4 * (k : ℝ) + 4 * (s : ℝ) + 10
  have hM_slack_pos : 0 < M_slack := by positivity
  set δ : ℝ := ε / (2 * M_slack)
  have hδ_pos : 0 < δ := by positivity
  -- Obtain η₀ bounds from IH for s - 1 and s with tolerance δ
  obtain ⟨η0_prev, hη0_prev_pos, hη0_prev_le1, hIH_prev⟩ := hprev δ hδ_pos
  obtain ⟨η0_curr, hη0_curr_pos, hη0_curr_le1, hIH_curr⟩ := hcurr δ hδ_pos
  set η_ih : ℝ := min η0_prev η0_curr
  have hη_ih_pos : 0 < η_ih := lt_min hη0_prev_pos hη0_curr_pos
  have hη_ih_le1 : η_ih ≤ 1 := le_trans (min_le_left _ _) hη0_prev_le1
  -- Choose η₀ small enough for both R-scaling and Q_j^{η'} ≥ P^η
  set η₀ : ℝ := min (min (η_ih * (1 - (k : ℝ) * a) / 2) δ) (1 / 2)
  have hη₀_pos : 0 < η₀ := by
    refine lt_min (lt_min ?_ hδ_pos) (by norm_num)
    positivity
  have hη₀_le1 : η₀ ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  refine ⟨η₀, hη₀_pos, hη₀_le1, fun η hη_pos hη_le => ?_⟩
  set η' : ℝ := 2 * η / (1 - (k : ℝ) * a)
  have hη'_pos : 0 < η' := by positivity
  have hη'_le_ih : η' ≤ η_ih := by
    dsimp only [η']
    rw [div_le_iff₀ h1_sub_ka]
    have h1 : η ≤ η_ih * (1 - (k : ℝ) * a) / 2 :=
      le_trans hη_le (le_trans (min_le_left _ _) (min_le_left _ _))
    linarith
  have hη_le_δ : η ≤ δ := le_trans hη_le (le_trans (min_le_left _ _) (min_le_right _ _))
  have hη_le_half : η ≤ 1 / 2 := le_trans hη_le (min_le_right _ _)
  obtain ⟨C_prev, hC_prev_pos, hbd_prev⟩ :=
    hIH_prev η' hη'_pos (le_trans hη'_le_ih (min_le_left _ _))
  obtain ⟨C_curr, hC_curr_pos, hbd_curr⟩ :=
    hIH_curr η' hη'_pos (le_trans hη'_le_ih (min_le_right _ _))
  -- Arithmetic epsilon bounds for Fmax, Nmax, Dk
  set C_poly : ℝ := (k : ℝ) * (((k + 1 : ℝ) * (2 : ℝ) ^ k) ^ k)
  have hC_poly_pos : 0 < C_poly := by positivity
  set C_deg : ℝ := ((k * (k + 2 * k ^ 2) + k + 1 : ℕ) : ℝ)
  have hC_deg_pos : 0 < C_deg := by positivity
  obtain ⟨K_frib, hK_frib_pos, hbd_frib⟩ := card_qFriableSet_le_rpow hC_deg_pos hδ_pos
  obtain ⟨K_omega, hK_omega_pos, hbd_omega⟩ :=
    pow_card_primeFactors_le_rpow (B := k) (by omega) hδ_pos
  obtain ⟨K_div, hK_div_pos, hbd_div⟩ :=
    divisors_card_pow_le_rpow k (div_pos hδ_pos hk_pos)
  -- Threshold P0 so that M = ⌊P^a⌋ ≥ 1, M ≥ P^a / 2, Q_j ≥ P^{(1 - k a)/2} ≥ 1,
  -- M * R ≤ P^2, and C_poly ≤ P^1
  have hP0_exists : ∃ P0 : ℕ, 2 ≤ P0 ∧ ∀ P : ℕ, P0 ≤ P →
      2 ≤ (P : ℝ) ^ a ∧
      2 ≤ (P : ℝ) ^ ((1 - (k : ℝ) * a) / 2) ∧
      C_poly ≤ (P : ℝ) := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ a) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop ha_pos
    have h2 : Filter.Tendsto (fun x : ℝ => x ^ ((1 - (k : ℝ) * a) / 2)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (by positivity)
    obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp (h1.eventually_ge_atTop 2)
    obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.mp (h2.eventually_ge_atTop 2)
    set P0 := max 2 (max (Nat.ceil X1) (max (Nat.ceil X2) (Nat.ceil C_poly)))
    refine ⟨P0, le_max_left _ _, fun P hP => ?_⟩
    have hP_ge1 : X1 ≤ (P : ℝ) :=
      le_trans (Nat.le_ceil X1) (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hP)
    have hP_ge2 : X2 ≤ (P : ℝ) :=
      le_trans (Nat.le_ceil X2) (by exact_mod_cast le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hP)
    have hP_ge3 : C_poly ≤ (P : ℝ) :=
      le_trans (Nat.le_ceil C_poly) (by exact_mod_cast le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hP)
    exact ⟨hX1 _ hP_ge1, hX2 _ hP_ge2, hP_ge3⟩
  obtain ⟨P0, hP0_ge2, hP0_spec⟩ := hP0_exists
  -- Define the target exponent B(j) at depth j ∈ [0, k]
  let B : ℕ → ℝ := fun j =>
    2 * ((j : ℝ) * (1 - ((k : ℝ) - 1) * a)) + lam1 * (1 - (j : ℝ) * a) +
      Cstar + (2 : ℝ) ^ j * (2 / (k : ℝ)) * d1 * a
  -- Downward induction constant C_j for j = k down to 0:
  -- Prove: ∃ C_j > 0, ∀ P ≥ P0, auxMeanValue k s P (P / M^j) R (U_j) ≤ C_j * P^(B j + ε)
  have hdown : ∀ m : ℕ, m ≤ k →
      ∃ Cj : ℝ, 0 < Cj ∧ ∀ P : ℕ, P0 ≤ P →
        let M := Nat.floor ((P : ℝ) ^ a)
        let R := Nat.floor ((P : ℝ) ^ η)
        auxMeanValue k s P (P / M ^ (k - m)) R (iterParamSet k P M R (k - m)) ≤
          Cj * (P : ℝ) ^ (B (k - m) + ε) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      -- Terminal bound at j = k
      set Ck : ℝ := (2 : ℝ) ^ (k * k + 2 * k * s + 2 * s) * K_div
      have hCk_pos : 0 < Ck := by positivity
      refine ⟨Ck, hCk_pos, fun P hP => ?_⟩
      set M := Nat.floor ((P : ℝ) ^ a)
      set R := Nat.floor ((P : ℝ) ^ η)
      set U := iterParamSet k P M R k
      have hP_ge2 : 2 ≤ P := le_trans hP0_ge2 hP
      have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
      have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
      obtain ⟨hPa2, hPmin2, _⟩ := hP0_spec P hP
      have hM_le : (M : ℝ) ≤ (P : ℝ) ^ a := Nat.floor_le (by positivity)
      have hM_ge : (P : ℝ) ^ a / 2 ≤ (M : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((P : ℝ) ^ a)
        linarith
      have hM1 : 1 ≤ M := by
        have : (1 : ℝ) ≤ (M : ℝ) := by linarith
        exact_mod_cast this
      have hR_le : (R : ℝ) ≤ (P : ℝ) ^ η := Nat.floor_le (by positivity)
      have hMR_le : ((M * R : ℕ) : ℝ) ≤ (P : ℝ) ^ (a + η) := by
        rw [Nat.cast_mul, Real.rpow_add hP_pos]
        exact mul_le_mul hM_le hR_le (Nat.cast_nonneg _) (by positivity)
      have hMR_le_P2 : M * R ≤ P ^ 2 := by
        have h1 : ((M * R : ℕ) : ℝ) ≤ (P : ℝ) ^ (2 : ℝ) := by
          refine le_trans hMR_le (Real.rpow_le_rpow_of_exponent_le hP1 ?_)
          have : a < 1 := by
            dsimp only [a]; rw [one_div]; exact inv_lt_one_of_one_lt₀ (by linarith)
          linarith
        rw [Real.rpow_two] at h1
        exact_mod_cast h1
      have hPdivMk_le : ((P / M ^ k : ℕ) : ℝ) ≤ (2 : ℝ) ^ k * (P : ℝ) ^ (1 - (k : ℝ) * a) := by
        have hMpow_ge : ((P : ℝ) ^ a / 2) ^ k ≤ ((M ^ k : ℕ) : ℝ) := by
          push_cast; exact pow_le_pow_left₀ (by positivity) hM_ge k
        have hMpow_pos : (0 : ℝ) < ((M ^ k : ℕ) : ℝ) := by positivity
        have hdiv : ((P / M ^ k : ℕ) : ℝ) ≤ (P : ℝ) / ((M ^ k : ℕ) : ℝ) :=
          Nat.cast_div_le
        have hdiv2 : (P : ℝ) / ((M ^ k : ℕ) : ℝ) ≤ (P : ℝ) / (((P : ℝ) ^ a / 2) ^ k) :=
          div_le_div_of_nonneg_left hP_pos.le (by positivity) hMpow_ge
        have heq : (P : ℝ) / (((P : ℝ) ^ a / 2) ^ k) = (2 : ℝ) ^ k * (P : ℝ) ^ (1 - (k : ℝ) * a) := by
          rw [div_pow, div_div_eq_mul_div, ← Real.rpow_natCast ((P : ℝ) ^ a) k,
            ← Real.rpow_mul hP_pos.le, mul_comm a (k : ℝ), Real.rpow_sub hP_pos, Real.rpow_one]
          ring
        linarith
      have hDk_bound : ∀ u ∈ U, (((u.map Prod.fst).prod.divisors.card ^ k : ℕ) : ℝ) ≤
          K_div * (P : ℝ) ^ δ := by
        intro u hu
        have hu_len : u.length = k := iterParamSet_len k P M R k u hu
        have hu_pos := iterParamSet_pos k P M R k u hu
        have hu_bd := iterParamSet_mem_bd k P M R hM1 hMR_le_P2 k u hu
        have hprod_pos : 1 ≤ (u.map Prod.fst).prod := by
          have : 0 < (u.map Prod.fst).prod := by
            apply List.prod_pos
            intro x hx
            rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
            exact lt_of_lt_of_le Nat.zero_lt_one (hu_pos q hq)
          omega
        have hprod_le : (u.map Prod.fst).prod ≤ P ^ k := by
          have h1 : ∀ l : List (ℕ × ℕ), (∀ q ∈ l, q.1 ≤ P) → (l.map Prod.fst).prod ≤ P ^ l.length := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons q t ih =>
              intro hq
              simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
              exact Nat.mul_le_mul (hq q (List.mem_cons_self ..))
                (ih (fun r hr => hq r (List.mem_cons_of_mem _ hr)))
          rw [← hu_len]
          exact h1 u (fun q hq => (hu_bd q hq).1)
        have hbd1 := hbd_div _ hprod_pos
        have hpow_le : (((u.map Prod.fst).prod : ℕ) : ℝ) ^ (δ / (k : ℝ)) ≤ (P : ℝ) ^ δ := by
          calc (((u.map Prod.fst).prod : ℕ) : ℝ) ^ (δ / (k : ℝ))
              ≤ ((P ^ k : ℕ) : ℝ) ^ (δ / (k : ℝ)) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hprod_le) (by positivity)
            _ = ((P : ℝ) ^ (k : ℝ)) ^ (δ / (k : ℝ)) := by push_cast; rw [Real.rpow_natCast]
            _ = (P : ℝ) ^ δ := by
                rw [← Real.rpow_mul hP_pos.le, mul_div_cancel₀ δ hk_pos.ne']
        exact le_trans hbd1 (mul_le_mul_of_nonneg_left hpow_le hK_div_pos.le)
      have hterm := auxMeanValue_terminal k s P (P / M ^ k) R U
        (iterParamSet_len k P M R k) (iterParamSet_pos k P M R k) hDk_bound (by positivity)
      have hU_card : (U.card : ℝ) ≤ (2 : ℝ) ^ (k * k) * (P : ℝ) ^ ((k : ℝ) * (1 - ((k : ℝ) - 1) * a + η)) := by
        have hc1 := card_iterParamSet_le k P M R k
        have hbase : ((P / M ^ k : ℕ) : ℝ) * ((M * R : ℕ) : ℝ) ≤
            (2 : ℝ) ^ k * (P : ℝ) ^ (1 - ((k : ℝ) - 1) * a + η) := by
          calc ((P / M ^ k : ℕ) : ℝ) * ((M * R : ℕ) : ℝ)
              ≤ ((2 : ℝ) ^ k * (P : ℝ) ^ (1 - (k : ℝ) * a)) * (P : ℝ) ^ (a + η) :=
                mul_le_mul hPdivMk_le hMR_le (Nat.cast_nonneg _) (by positivity)
            _ = (2 : ℝ) ^ k * ((P : ℝ) ^ (1 - (k : ℝ) * a) * (P : ℝ) ^ (a + η)) := by ring
            _ = (2 : ℝ) ^ k * (P : ℝ) ^ (1 - ((k : ℝ) - 1) * a + η) := by
                rw [← Real.rpow_add hP_pos]; congr 2; ring
        calc (U.card : ℝ) ≤ (((P / M ^ k : ℕ) : ℝ) * ((M * R : ℕ) : ℝ)) ^ k := hc1
          _ ≤ ((2 : ℝ) ^ k * (P : ℝ) ^ (1 - ((k : ℝ) - 1) * a + η)) ^ k :=
              pow_le_pow_left₀ (by positivity) hbase k
          _ = (2 : ℝ) ^ (k * k) * (P : ℝ) ^ ((k : ℝ) * (1 - ((k : ℝ) - 1) * a + η)) := by
              rw [mul_pow, ← pow_mul, ← Real.rpow_natCast ((P : ℝ) ^ _) k,
                ← Real.rpow_mul hP_pos.le, mul_comm _ (k : ℝ)]
      have hUsnd_card : ((U.image (List.map Prod.snd)).card : ℝ) ≤ (P : ℝ) ^ ((k : ℝ) * (a + η)) := by
        have hc2 := card_iterParamSet_snd_le k P M R k
        calc ((U.image (List.map Prod.snd)).card : ℝ)
            ≤ ((M * R : ℕ) : ℝ) ^ k := hc2
          _ ≤ ((P : ℝ) ^ (a + η)) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hMR_le k
          _ = (P : ℝ) ^ ((k : ℝ) * (a + η)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le, mul_comm _ (k : ℝ)]
      have hA_card : ((smoothSet (P / M ^ k) R).card : ℝ) ^ (2 * s) ≤
          (2 : ℝ) ^ (2 * k * s) * (P : ℝ) ^ ((2 * s : ℝ) * (1 - (k : ℝ) * a)) := by
        have hsub : (smoothSet (P / M ^ k) R).card ≤ P / M ^ k := by
          have : smoothSet (P / M ^ k) R ⊆ Finset.Icc 1 (P / M ^ k) := Finset.filter_subset _ _
          exact le_trans (Finset.card_le_card this) (by simp)
        have h1 : ((smoothSet (P / M ^ k) R).card : ℝ) ≤ (2 : ℝ) ^ k * (P : ℝ) ^ (1 - (k : ℝ) * a) :=
          le_trans (by exact_mod_cast hsub) hPdivMk_le
        calc ((smoothSet (P / M ^ k) R).card : ℝ) ^ (2 * s)
            ≤ ((2 : ℝ) ^ k * (P : ℝ) ^ (1 - (k : ℝ) * a)) ^ (2 * s) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) h1 (2 * s)
          _ = (2 : ℝ) ^ (2 * k * s) * (P : ℝ) ^ ((2 * s : ℝ) * (1 - (k : ℝ) * a)) := by
              rw [mul_pow, ← pow_mul, ← Real.rpow_natCast ((P : ℝ) ^ _) (2 * s),
                ← Real.rpow_mul hP_pos.le]
              congr 1
              · congr 1; ring
              · congr 1; push_cast; ring
      -- Combine all factors and compare exponents with B k + ε
      have hprod_le :
          (P : ℝ) ^ 2 * (U.card : ℝ) * ((U.image (List.map Prod.snd)).card : ℝ) *
            (K_div * (P : ℝ) ^ δ) * ((smoothSet (P / M ^ k) R).card : ℝ) ^ (2 * s) ≤
          Ck * (P : ℝ) ^ (2 + (k : ℝ) * (1 - ((k : ℝ) - 1) * a + η) + (k : ℝ) * (a + η) +
            δ + (2 * s : ℝ) * (1 - (k : ℝ) * a)) := by
        have h1 : (P : ℝ) ^ 2 * (U.card : ℝ) ≤
            (2 : ℝ) ^ (k * k) * ((P : ℝ) ^ (2 : ℝ) * (P : ℝ) ^ ((k : ℝ) * (1 - ((k : ℝ) - 1) * a + η))) := by
          rw [Real.rpow_two]
          have := mul_le_mul_of_nonneg_left hU_card (sq_nonneg (P : ℝ))
          linarith
        have h2 : (P : ℝ) ^ 2 * (U.card : ℝ) * ((U.image (List.map Prod.snd)).card : ℝ) ≤
            (2 : ℝ) ^ (k * k) * ((P : ℝ) ^ (2 : ℝ) * (P : ℝ) ^ ((k : ℝ) * (1 - ((k : ℝ) - 1) * a + η)) *
              (P : ℝ) ^ ((k : ℝ) * (a + η))) := by
          have := mul_le_mul h1 hUsnd_card (Nat.cast_nonneg _) (by positivity)
          linarith
        have h3 : (P : ℝ) ^ 2 * (U.card : ℝ) * ((U.image (List.map Prod.snd)).card : ℝ) *
            (K_div * (P : ℝ) ^ δ) ≤
            (2 : ℝ) ^ (k * k) * K_div *
              ((P : ℝ) ^ (2 : ℝ) * (P : ℝ) ^ ((k : ℝ) * (1 - ((k : ℝ) - 1) * a + η)) *
                (P : ℝ) ^ ((k : ℝ) * (a + η)) * (P : ℝ) ^ δ) := by
          have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ K_div * (P : ℝ) ^ δ)
          linarith
        have h4 : (P : ℝ) ^ 2 * (U.card : ℝ) * ((U.image (List.map Prod.snd)).card : ℝ) *
            (K_div * (P : ℝ) ^ δ) * ((smoothSet (P / M ^ k) R).card : ℝ) ^ (2 * s) ≤
            ((2 : ℝ) ^ (k * k) * (2 : ℝ) ^ (2 * k * s) * K_div) *
              ((P : ℝ) ^ (2 : ℝ) * (P : ℝ) ^ ((k : ℝ) * (1 - ((k : ℝ) - 1) * a + η)) *
                (P : ℝ) ^ ((k : ℝ) * (a + η)) * (P : ℝ) ^ δ *
                (P : ℝ) ^ ((2 * s : ℝ) * (1 - (k : ℝ) * a))) := by
          have := mul_le_mul h3 hA_card (by positivity) (by positivity)
          linarith
        have hpow_comb :
            (P : ℝ) ^ (2 : ℝ) * (P : ℝ) ^ ((k : ℝ) * (1 - ((k : ℝ) - 1) * a + η)) *
              (P : ℝ) ^ ((k : ℝ) * (a + η)) * (P : ℝ) ^ δ *
              (P : ℝ) ^ ((2 * s : ℝ) * (1 - (k : ℝ) * a)) =
            (P : ℝ) ^ (2 + (k : ℝ) * (1 - ((k : ℝ) - 1) * a + η) + (k : ℝ) * (a + η) +
              δ + (2 * s : ℝ) * (1 - (k : ℝ) * a)) := by
          simp only [← Real.rpow_add hP_pos]
        rw [hpow_comb] at h4
        have hC_le : (2 : ℝ) ^ (k * k) * (2 : ℝ) ^ (2 * k * s) * K_div ≤ Ck := by
          dsimp only [Ck]
          rw [← pow_add]
          refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hK_div_pos.le
        exact le_trans h4 (mul_le_mul_of_nonneg_right hC_le (by positivity))
      -- Compare exponent with B k + ε
      have hexp_le : 2 + (k : ℝ) * (1 - ((k : ℝ) - 1) * a + η) + (k : ℝ) * (a + η) +
          δ + (2 * s : ℝ) * (1 - (k : ℝ) * a) ≤ B k + ε := by
        have hmain_eq :
            2 + (k : ℝ) * (1 - ((k : ℝ) - 1) * a) + (k : ℝ) * a + (2 * s : ℝ) * (1 - (k : ℝ) * a) -
            (2 * ((k : ℝ) * (1 - ((k : ℝ) - 1) * a)) + lam1 * (1 - (k : ℝ) * a) + Cstar) =
            d1 * (2 - d1) * a := by
          dsimp only [lam1, Cstar, a]
          field_simp [hden_pos.ne']
          ring
        have htb := wooleyDeltaCk_terminal_bound (k := k) (s := s) hk
        have htb_a : d1 * (2 - d1) * a ≤ (2 : ℝ) ^ k * (2 / (k : ℝ)) * d1 * a := by
          exact mul_le_mul_of_nonneg_right htb ha_pos.le
        have hslack : 2 * (k : ℝ) * η + δ ≤ ε := by
          have h1 : 2 * (k : ℝ) * η + δ ≤ (2 * (k : ℝ) + 1) * δ := by nlinarith
          have h2 : (2 * (k : ℝ) + 1) * δ ≤ 2 * M_slack * δ := by
            refine mul_le_mul_of_nonneg_right ?_ hδ_pos.le
            dsimp only [M_slack]; linarith
          have h3 : 2 * M_slack * δ = ε := by
            dsimp only [δ]; field_simp [hM_slack_pos.ne']
          linarith
        dsimp only [B]
        linarith
      exact le_trans hterm (le_trans hprod_le
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1 hexp_le) hCk_pos.le))
    | succ m ih =>
      intro hm_le
      have hm_le' : m ≤ k := by omega
      obtain ⟨Cnext, hCnext_pos, hbd_next⟩ := ih hm_le'
      set j := k - (m + 1)
      have hj_lt : j < k := by omega
      have hj_succ : j + 1 = k - m := by omega
      -- Constants for the 3 terms in auxMeanValue_step_elim
      set C1 : ℝ := 4 * (s : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k * j + j) * K_frib ^ 2 * C_prev *
        (2 : ℝ) ^ ((lam0 + δ) * (j : ℝ))
      set C2 : ℝ := 2 * (2 : ℝ) ^ (2 * k * j) * K_omega * C_curr *
        (2 : ℝ) ^ ((lam1 + δ) * ((j + 1 : ℕ) : ℝ))
      set C3 : ℝ := 4 * (2 : ℝ) ^ (k * j) * K_omega * Real.sqrt Cnext * Real.sqrt C_curr *
        (2 : ℝ) ^ ((lam1 + δ) * ((j + 1 : ℕ) : ℝ) / 2)
      refine ⟨C1 + C2 + C3, by positivity, fun P hP => ?_⟩
      dsimp only
      set M := Nat.floor ((P : ℝ) ^ a)
      set R := Nat.floor ((P : ℝ) ^ η)
      set U := iterParamSet k P M R j
      set Q := P / M ^ j
      have hP_ge2 : 2 ≤ P := le_trans hP0_ge2 hP
      have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
      have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
      obtain ⟨hPa2, hPmin2, hCpoly_le⟩ := hP0_spec P hP
      have hM_le : (M : ℝ) ≤ (P : ℝ) ^ a := Nat.floor_le (by positivity)
      have hM_ge : (P : ℝ) ^ a / 2 ≤ (M : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((P : ℝ) ^ a)
        linarith
      have hM1 : 1 ≤ M := by
        have : (1 : ℝ) ≤ (M : ℝ) := by linarith
        exact_mod_cast this
      have hR_le : (R : ℝ) ≤ (P : ℝ) ^ η := Nat.floor_le (by positivity)
      have hMR_le : ((M * R : ℕ) : ℝ) ≤ (P : ℝ) ^ (a + η) := by
        rw [Nat.cast_mul, Real.rpow_add hP_pos]
        exact mul_le_mul hM_le hR_le (Nat.cast_nonneg _) (by positivity)
      have hMR_le_P2 : M * R ≤ P ^ 2 := by
        have h1 : ((M * R : ℕ) : ℝ) ≤ (P : ℝ) ^ (2 : ℝ) := by
          refine le_trans hMR_le (Real.rpow_le_rpow_of_exponent_le hP1 ?_)
          have : a < 1 := by
            dsimp only [a]; rw [one_div]; exact inv_lt_one_of_one_lt₀ (by linarith)
          linarith
        rw [Real.rpow_two] at h1
        exact_mod_cast h1
      -- Q_t = P / M^t bounds for t ∈ {j, j+1}
      have hQt_le : ∀ t : ℕ, t ≤ k →
          ((P / M ^ t : ℕ) : ℝ) ≤ (2 : ℝ) ^ t * (P : ℝ) ^ (1 - (t : ℝ) * a) := by
        intro t _
        have hMpow_ge : ((P : ℝ) ^ a / 2) ^ t ≤ ((M ^ t : ℕ) : ℝ) := by
          push_cast; exact pow_le_pow_left₀ (by positivity) hM_ge t
        have hdiv : ((P / M ^ t : ℕ) : ℝ) ≤ (P : ℝ) / ((M ^ t : ℕ) : ℝ) := Nat.cast_div_le
        have hdiv2 : (P : ℝ) / ((M ^ t : ℕ) : ℝ) ≤ (P : ℝ) / (((P : ℝ) ^ a / 2) ^ t) :=
          div_le_div_of_nonneg_left hP_pos.le (by positivity) hMpow_ge
        have heq : (P : ℝ) / (((P : ℝ) ^ a / 2) ^ t) = (2 : ℝ) ^ t * (P : ℝ) ^ (1 - (t : ℝ) * a) := by
          rw [div_pow, div_div_eq_mul_div, ← Real.rpow_natCast ((P : ℝ) ^ a) t,
            ← Real.rpow_mul hP_pos.le, mul_comm a (t : ℝ), Real.rpow_sub hP_pos, Real.rpow_one]
          ring
        linarith
      have hQt_ge : ∀ t : ℕ, t ≤ k →
          1 ≤ P / M ^ t ∧ R ≤ Nat.floor (((P / M ^ t : ℕ) : ℝ) ^ η') := by
        intro t ht
        have hMpow_le : ((M ^ t : ℕ) : ℝ) ≤ (P : ℝ) ^ ((t : ℝ) * a) := by
          push_cast
          calc (M : ℝ) ^ t ≤ ((P : ℝ) ^ a) ^ t := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le t
            _ = (P : ℝ) ^ ((t : ℝ) * a) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le, mul_comm a (t : ℝ)]
        have hMpow_pos : (0 : ℝ) < ((M ^ t : ℕ) : ℝ) := by positivity
        have hdiv_ge : (P : ℝ) ^ (1 - (t : ℝ) * a) - 1 ≤ ((P / M ^ t : ℕ) : ℝ) := by
          have h1 : (P : ℝ) / ((M ^ t : ℕ) : ℝ) - 1 < ((P / M ^ t : ℕ) : ℝ) := by
            have hmod : P < (P / M ^ t + 1) * M ^ t := by
              have hlt := Nat.lt_div_mul_add (a := P) (b := M ^ t) (by positivity)
              linarith
            have hmodR : (P : ℝ) < (((P / M ^ t : ℕ) : ℝ) + 1) * ((M ^ t : ℕ) : ℝ) := by
              exact_mod_cast hmod
            rw [sub_lt_iff_lt_add, div_lt_iff₀ hMpow_pos]
            exact hmodR
          have h2 : (P : ℝ) ^ (1 - (t : ℝ) * a) ≤ (P : ℝ) / ((M ^ t : ℕ) : ℝ) := by
            rw [Real.rpow_sub hP_pos, Real.rpow_one]
            exact div_le_div_of_nonneg_left hP_pos.le hMpow_pos hMpow_le
          linarith
        have hta_le : (t : ℝ) * a ≤ (k : ℝ) * a :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast ht) ha_pos.le
        have hP_exp_ge : (P : ℝ) ^ ((1 - (k : ℝ) * a) / 2) ≤ ((P / M ^ t : ℕ) : ℝ) := by
          have hsq : ((P : ℝ) ^ ((1 - (k : ℝ) * a) / 2)) ^ 2 = (P : ℝ) ^ (1 - (k : ℝ) * a) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]; congr 1; ring
          have hle1 : (P : ℝ) ^ (1 - (k : ℝ) * a) ≤ (P : ℝ) ^ (1 - (t : ℝ) * a) :=
            Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
          -- Since x := P^{(1-ka)/2} ≥ 2, x^2 - 1 ≥ x!
          have hx : (P : ℝ) ^ ((1 - (k : ℝ) * a) / 2) ≤ (P : ℝ) ^ (1 - (k : ℝ) * a) - 1 := by
            nlinarith only [hsq, hPmin2]
          linarith only [hx, hle1, hdiv_ge]
        have hQt1 : 1 ≤ P / M ^ t := by
          have : (1 : ℝ) ≤ ((P / M ^ t : ℕ) : ℝ) := by linarith
          exact_mod_cast this
        have hR_le_floor : R ≤ Nat.floor (((P / M ^ t : ℕ) : ℝ) ^ η') := by
          refine Nat.floor_mono ?_
          calc (P : ℝ) ^ η
              = ((P : ℝ) ^ ((1 - (k : ℝ) * a) / 2)) ^ η' := by
                rw [← Real.rpow_mul hP_pos.le]
                congr 1
                dsimp only [η']
                field_simp [h1_sub_ka.ne']
            _ ≤ ((P / M ^ t : ℕ) : ℝ) ^ η' :=
                Real.rpow_le_rpow (by positivity) hP_exp_ge hη'_pos.le
        exact ⟨hQt1, hR_le_floor⟩
      -- Bound |U|
      have hU_card : (U.card : ℝ) ≤ (2 : ℝ) ^ (k * j) * (P : ℝ) ^ ((j : ℝ) * (1 - ((k : ℝ) - 1) * a + η)) := by
        have hc1 := card_iterParamSet_le k P M R j
        have hPdivMk_le := hQt_le k le_rfl
        have hbase : ((P / M ^ k : ℕ) : ℝ) * ((M * R : ℕ) : ℝ) ≤
            (2 : ℝ) ^ k * (P : ℝ) ^ (1 - ((k : ℝ) - 1) * a + η) := by
          calc ((P / M ^ k : ℕ) : ℝ) * ((M * R : ℕ) : ℝ)
              ≤ ((2 : ℝ) ^ k * (P : ℝ) ^ (1 - (k : ℝ) * a)) * (P : ℝ) ^ (a + η) :=
                mul_le_mul hPdivMk_le hMR_le (Nat.cast_nonneg _) (by positivity)
            _ = (2 : ℝ) ^ k * ((P : ℝ) ^ (1 - (k : ℝ) * a) * (P : ℝ) ^ (a + η)) := by ring
            _ = (2 : ℝ) ^ k * (P : ℝ) ^ (1 - ((k : ℝ) - 1) * a + η) := by
                rw [← Real.rpow_add hP_pos]; congr 2; ring
        calc (U.card : ℝ) ≤ (((P / M ^ k : ℕ) : ℝ) * ((M * R : ℕ) : ℝ)) ^ j := hc1
          _ ≤ ((2 : ℝ) ^ k * (P : ℝ) ^ (1 - ((k : ℝ) - 1) * a + η)) ^ j :=
              pow_le_pow_left₀ (by positivity) hbase j
          _ = (2 : ℝ) ^ (k * j) * (P : ℝ) ^ ((j : ℝ) * (1 - ((k : ℝ) - 1) * a + η)) := by
              rw [mul_pow, ← pow_mul, ← Real.rpow_natCast ((P : ℝ) ^ _) j,
                ← Real.rpow_mul hP_pos.le, mul_comm _ (j : ℝ)]
      -- Fmax bound
      have hFmax : ∀ u ∈ U, ∀ z ∈ Finset.Icc 1 P,
          ((qFriableSet Q (psiDerivNat k u z)).card : ℝ) ≤ K_frib * (P : ℝ) ^ δ := by
        intro u hu z hz
        rw [Finset.mem_Icc] at hz
        have hu_len : u.length = j := iterParamSet_len k P M R j u hu
        have hu_pos := iterParamSet_pos k P M R j u hu
        have hu_bd := iterParamSet_mem_bd k P M R hM1 hMR_le_P2 j u hu
        have hq_pos : 1 ≤ psiDerivNat k u z := psiDerivNat_pos k u z (by omega) hu_pos hz.1
        have hq_le : (psiDerivNat k u z : ℝ) ≤ (P : ℝ) ^ C_deg := by
          have h1 := psiDerivNat_le_pow k P u z (by omega) (by omega) hu_pos hu_bd hz.2
          have h2 : C_poly * (P : ℝ) ^ (k * (k + 2 * k ^ 2) + k) ≤ (P : ℝ) ^ C_deg := by
            calc C_poly * (P : ℝ) ^ (k * (k + 2 * k ^ 2) + k)
                ≤ (P : ℝ) * (P : ℝ) ^ (k * (k + 2 * k ^ 2) + k) :=
                  mul_le_mul_of_nonneg_right hCpoly_le (by positivity)
              _ = (P : ℝ) ^ (k * (k + 2 * k ^ 2) + k + 1) :=
                  (pow_succ' (P : ℝ) (k * (k + 2 * k ^ 2) + k)).symm
              _ = (P : ℝ) ^ C_deg := by dsimp only [C_deg]; rw [Real.rpow_natCast]
          exact le_trans h1 h2
        have hsub : qFriableSet Q (psiDerivNat k u z) ⊆ qFriableSet P (psiDerivNat k u z) :=
          qFriableSet_mono_left (Nat.div_le_self P (M ^ j))
        calc ((qFriableSet Q (psiDerivNat k u z)).card : ℝ)
            ≤ ((qFriableSet P (psiDerivNat k u z)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
          _ ≤ K_frib * (P : ℝ) ^ δ := hbd_frib P _ (by omega) hq_pos hq_le
      -- Nmax bound
      have hNmax : ∀ m ∈ Finset.Ioc M (M * R),
          ((k ^ m.primeFactors.card : ℕ) : ℝ) ≤ K_omega * (P : ℝ) ^ (2 * δ) := by
        intro m hm
        rw [Finset.mem_Ioc] at hm
        have hm1 : 1 ≤ m := by omega
        have h1 := hbd_omega m hm1
        have hm_le : (m : ℝ) ≤ (P : ℝ) ^ (2 : ℝ) := by
          rw [Real.rpow_two]
          exact_mod_cast le_trans hm.2 hMR_le_P2
        have h2 : (m : ℝ) ^ δ ≤ (P : ℝ) ^ (2 * δ) := by
          calc (m : ℝ) ^ δ ≤ ((P : ℝ) ^ (2 : ℝ)) ^ δ :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le hδ_pos.le
            _ = (P : ℝ) ^ (2 * δ) := by rw [← Real.rpow_mul hP_pos.le]
        rw [Nat.cast_pow]
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hK_omega_pos.le)
      -- Apply auxMeanValue_step_elim
      have hstep := auxMeanValue_step_elim k s P Q R M U (by omega) hs hM1
        (fun u hu => by have := iterParamSet_len k P M R j u hu; omega)
        (iterParamSet_pos k P M R j)
        (by positivity) (by positivity) hFmax hNmax
      -- Rewrite Q / M = P / M^(j+1) and nextParamSet = iterParamSet ... (k - m)
      have hQdiv : Q / M = P / M ^ (k - m) := by
        dsimp only [Q]
        rw [Nat.div_div_eq_div_mul, ← pow_succ, hj_succ]
      have hUnext : nextParamSet k P M R U = iterParamSet k P M R (k - m) := by
        rw [← hj_succ]; rfl
      rw [hQdiv, hUnext] at hstep
      -- Bound S_{s-1}(Q, R) via IH
      have hS_prev : smoothMeanValue k (s - 1) Q R ≤
          C_prev * (2 : ℝ) ^ ((lam0 + δ) * (j : ℝ)) * (P : ℝ) ^ ((lam0 + δ) * (1 - (j : ℝ) * a)) := by
        obtain ⟨hQ1, hR_le_Q⟩ := hQt_ge j (by omega)
        have hQ_le := hQt_le j (by omega)
        calc smoothMeanValue k (s - 1) Q R
            ≤ smoothMeanValue k (s - 1) Q (Nat.floor ((Q : ℝ) ^ η')) := smoothMeanValue_mono_R hR_le_Q
          _ ≤ C_prev * (Q : ℝ) ^ (lam0 + δ) := hbd_prev Q hQ1
          _ ≤ C_prev * ((2 : ℝ) ^ j * (P : ℝ) ^ (1 - (j : ℝ) * a)) ^ (lam0 + δ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Nat.cast_nonneg _) hQ_le (by positivity)) hC_prev_pos.le
          _ = C_prev * (2 : ℝ) ^ ((lam0 + δ) * (j : ℝ)) * (P : ℝ) ^ ((lam0 + δ) * (1 - (j : ℝ) * a)) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_mul hP_pos.le, mul_comm (j : ℝ) (lam0 + δ),
                mul_comm (1 - (j : ℝ) * a) (lam0 + δ)]
              ring
      -- Bound S_s(P / M^(k - m), R) via IH
      have hS_curr : smoothMeanValue k s (P / M ^ (k - m)) R ≤
          C_curr * (2 : ℝ) ^ ((lam1 + δ) * ((j + 1 : ℕ) : ℝ)) *
            (P : ℝ) ^ ((lam1 + δ) * (1 - ((j + 1 : ℕ) : ℝ) * a)) := by
        obtain ⟨hQ1, hR_le_Q⟩ := hQt_ge (k - m) (by omega)
        have hQ_le := hQt_le (k - m) (by omega)
        rw [← hj_succ] at hQ_le ⊢
        calc smoothMeanValue k s (P / M ^ (j + 1)) R
            ≤ smoothMeanValue k s (P / M ^ (j + 1)) (Nat.floor (((P / M ^ (j + 1) : ℕ) : ℝ) ^ η')) :=
              smoothMeanValue_mono_R (by rwa [hj_succ])
          _ ≤ C_curr * ((P / M ^ (j + 1) : ℕ) : ℝ) ^ (lam1 + δ) := hbd_curr _ (by rwa [hj_succ])
          _ ≤ C_curr * ((2 : ℝ) ^ (j + 1) * (P : ℝ) ^ (1 - ((j + 1 : ℕ) : ℝ) * a)) ^ (lam1 + δ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Nat.cast_nonneg _) hQ_le (by positivity)) hC_curr_pos.le
          _ = C_curr * (2 : ℝ) ^ ((lam1 + δ) * ((j + 1 : ℕ) : ℝ)) *
                (P : ℝ) ^ ((lam1 + δ) * (1 - ((j + 1 : ℕ) : ℝ) * a)) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_natCast (2 : ℝ) (j + 1), ← Real.rpow_mul (by norm_num),
                ← Real.rpow_mul hP_pos.le, mul_comm ((j + 1 : ℕ) : ℝ) (lam1 + δ),
                mul_comm (1 - ((j + 1 : ℕ) : ℝ) * a) (lam1 + δ)]
              ring
      -- Bound Term 1 (Class A)
      have hT1 : 4 * (s : ℝ) ^ 2 * (U.card : ℝ) ^ 2 * (P : ℝ) ^ 2 *
          (K_frib * (P : ℝ) ^ δ) ^ 2 * (M : ℝ) ^ 2 * smoothMeanValue k (s - 1) Q R ≤
          C1 * (P : ℝ) ^ (B j + ε) := by
        have hU2 : (U.card : ℝ) ^ 2 ≤
            (2 : ℝ) ^ (2 * k * j) * (P : ℝ) ^ (2 * ((j : ℝ) * (1 - ((k : ℝ) - 1) * a + η))) := by
          calc (U.card : ℝ) ^ 2
              ≤ ((2 : ℝ) ^ (k * j) * (P : ℝ) ^ ((j : ℝ) * (1 - ((k : ℝ) - 1) * a + η))) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hU_card 2
            _ = (2 : ℝ) ^ (2 * k * j) * (P : ℝ) ^ (2 * ((j : ℝ) * (1 - ((k : ℝ) - 1) * a + η))) := by
                rw [mul_pow, ← pow_mul, ← Real.rpow_natCast ((P : ℝ) ^ _) 2,
                  ← Real.rpow_mul hP_pos.le]
                congr 1
                · congr 1; ring
                · congr 1; push_cast; ring
        have hM2 : (M : ℝ) ^ 2 ≤ (P : ℝ) ^ (2 * a) := by
          calc (M : ℝ) ^ 2 ≤ ((P : ℝ) ^ a) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le 2
            _ = (P : ℝ) ^ (2 * a) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]; congr 1; ring
        have hF2 : (K_frib * (P : ℝ) ^ δ) ^ 2 = K_frib ^ 2 * (P : ℝ) ^ (2 * δ) := by
          rw [mul_pow, ← Real.rpow_natCast ((P : ℝ) ^ δ) 2, ← Real.rpow_mul hP_pos.le]
          congr 2; push_cast; ring
        have hprod :
            4 * (s : ℝ) ^ 2 * (U.card : ℝ) ^ 2 * (P : ℝ) ^ 2 *
              (K_frib * (P : ℝ) ^ δ) ^ 2 * (M : ℝ) ^ 2 * smoothMeanValue k (s - 1) Q R ≤
            C1 * (P : ℝ) ^ (2 * ((j : ℝ) * (1 - ((k : ℝ) - 1) * a + η)) + 2 + 2 * δ + 2 * a +
              (lam0 + δ) * (1 - (j : ℝ) * a)) := by
          rw [hF2]
          have h1 := mul_le_mul_of_nonneg_left hU2 (by positivity : 0 ≤ 4 * (s : ℝ) ^ 2)
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (P : ℝ) ^ 2 * (K_frib ^ 2 * (P : ℝ) ^ (2 * δ)))
          have h3 := mul_le_mul h2 hM2 (sq_nonneg _) (by positivity)
          have h4 := mul_le_mul h3 hS_prev (smoothMeanValue_nonneg _ _ _ _) (by positivity)
          have hpow :
              (P : ℝ) ^ (2 * ((j : ℝ) * (1 - ((k : ℝ) - 1) * a + η))) * (P : ℝ) ^ (2 : ℝ) *
                (P : ℝ) ^ (2 * δ) * (P : ℝ) ^ (2 * a) *
                (P : ℝ) ^ ((lam0 + δ) * (1 - (j : ℝ) * a)) =
              (P : ℝ) ^ (2 * ((j : ℝ) * (1 - ((k : ℝ) - 1) * a + η)) + 2 + 2 * δ + 2 * a +
                (lam0 + δ) * (1 - (j : ℝ) * a)) := by
            simp only [← Real.rpow_add hP_pos]
          have h2j : (2 : ℝ) ^ (2 * k * j) ≤ (2 : ℝ) ^ (2 * k * j + j) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hC1_eq : 4 * (s : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k * j) * K_frib ^ 2 * C_prev *
              (2 : ℝ) ^ ((lam0 + δ) * (j : ℝ)) ≤ C1 := by
            dsimp only [C1]
            have h1 := mul_le_mul_of_nonneg_left h2j (by positivity : 0 ≤ 4 * (s : ℝ) ^ 2)
            have h2 := mul_le_mul_of_nonneg_right h1
              (by positivity : 0 ≤ K_frib ^ 2 * C_prev * (2 : ℝ) ^ ((lam0 + δ) * (j : ℝ)))
            linarith only [h2]
          have hrearr :
              4 * (s : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * k * j) *
                (P : ℝ) ^ (2 * ((j : ℝ) * (1 - ((k : ℝ) - 1) * a + η)))) *
                ((P : ℝ) ^ 2 * (K_frib ^ 2 * (P : ℝ) ^ (2 * δ))) * (P : ℝ) ^ (2 * a) *
                (C_prev * (2 : ℝ) ^ ((lam0 + δ) * (j : ℝ)) *
                  (P : ℝ) ^ ((lam0 + δ) * (1 - (j : ℝ) * a))) =
              (4 * (s : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k * j) * K_frib ^ 2 * C_prev *
                (2 : ℝ) ^ ((lam0 + δ) * (j : ℝ))) *
                ((P : ℝ) ^ (2 * ((j : ℝ) * (1 - ((k : ℝ) - 1) * a + η))) * (P : ℝ) ^ (2 : ℝ) *
                  (P : ℝ) ^ (2 * δ) * (P : ℝ) ^ (2 * a) *
                  (P : ℝ) ^ ((lam0 + δ) * (1 - (j : ℝ) * a))) := by
            rw [Real.rpow_two]; ring
          rw [hrearr, hpow] at h4
          have h4' : 4 * (s : ℝ) ^ 2 * (U.card : ℝ) ^ 2 * (P : ℝ) ^ 2 *
              (K_frib ^ 2 * (P : ℝ) ^ (2 * δ)) * (M : ℝ) ^ 2 * smoothMeanValue k (s - 1) Q R ≤
              (4 * (s : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k * j) * K_frib ^ 2 * C_prev *
                (2 : ℝ) ^ ((lam0 + δ) * (j : ℝ))) *
                (P : ℝ) ^ (2 * ((j : ℝ) * (1 - ((k : ℝ) - 1) * a + η)) + 2 + 2 * δ + 2 * a +
                  (lam0 + δ) * (1 - (j : ℝ) * a)) := by
            linarith only [h4]
          exact le_trans h4' (mul_le_mul_of_nonneg_right hC1_eq (by positivity))
        have hexp_le :
            2 * ((j : ℝ) * (1 - ((k : ℝ) - 1) * a + η)) + 2 + 2 * δ + 2 * a +
              (lam0 + δ) * (1 - (j : ℝ) * a) ≤ B j + ε := by
          have hmain :
              2 + 2 * a + lam0 * (1 - (j : ℝ) * a) - (lam1 * (1 - (j : ℝ) * a) + Cstar) =
              ((d0 - d1) * (d1 + (k : ℝ) - (j : ℝ)) - 2 * ((k : ℝ) - 1 - (j : ℝ))) * a := by
            have hs_sub : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
              rw [Nat.cast_sub hs, Nat.cast_one]
            dsimp only [lam0, lam1, Cstar, a]
            rw [hs_sub]
            field_simp [hden_pos.ne']
            ring
          have ht1 := wooleyDeltaCk_t1_bound (k := k) (s := s) (r := j) hk hs (by omega)
          have ht1_a : ((d0 - d1) * (d1 + (k : ℝ) - (j : ℝ)) - 2 * ((k : ℝ) - 1 - (j : ℝ))) * a ≤
              (2 : ℝ) ^ j * (2 / (k : ℝ)) * d1 * a :=
            mul_le_mul_of_nonneg_right ht1 ha_pos.le
          have h1ja_le : 1 - (j : ℝ) * a ≤ 1 := by
            have : 0 ≤ (j : ℝ) * a := by positivity
            linarith
          have hslack : 2 * (j : ℝ) * η + 2 * δ + δ * (1 - (j : ℝ) * a) ≤ ε := by
            have h1 : 2 * (j : ℝ) * η + 2 * δ + δ * (1 - (j : ℝ) * a) ≤ (2 * (k : ℝ) + 3) * δ := by
              have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : j ≤ k)
              have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
              nlinarith only [hj_le, hj0, hη_pos, hη_le_δ, hδ_pos, h1ja_le]
            have h2 : (2 * (k : ℝ) + 3) * δ ≤ 2 * M_slack * δ := by
              refine mul_le_mul_of_nonneg_right ?_ hδ_pos.le
              dsimp only [M_slack]
              have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
              linarith only [hk', hs0]
            have h3 : 2 * M_slack * δ = ε := by dsimp only [δ]; field_simp [hM_slack_pos.ne']
            linarith only [h1, h2, h3]
          dsimp only [B]
          linarith only [hmain, ht1_a, hslack]
        exact le_trans hprod
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1 hexp_le) (by positivity))
      -- Bound Term 2 (Class B diagonal)
      have hT2 : 2 * ((M * R : ℕ) : ℝ) ^ (2 * s - 1) * (U.card : ℝ) *
          (K_omega * (P : ℝ) ^ (2 * δ)) *
          (((M * R : ℕ) : ℝ) * (U.card : ℝ) * (P : ℝ) * smoothMeanValue k s (P / M ^ (k - m)) R) ≤
          C2 * (P : ℝ) ^ (B j + ε) := by
        have hMR_pow : ((M * R : ℕ) : ℝ) ^ (2 * s - 1) * ((M * R : ℕ) : ℝ) =
            ((M * R : ℕ) : ℝ) ^ (2 * s) := by
          rw [← pow_succ]
          congr 1; omega
        have hMR2s : ((M * R : ℕ) : ℝ) ^ (2 * s) ≤ (P : ℝ) ^ ((2 * s : ℝ) * (a + η)) := by
          calc ((M * R : ℕ) : ℝ) ^ (2 * s)
              ≤ ((P : ℝ) ^ (a + η)) ^ (2 * s) := pow_le_pow_left₀ (Nat.cast_nonneg _) hMR_le (2 * s)
            _ = (P : ℝ) ^ ((2 * s : ℝ) * (a + η)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]; congr 1; push_cast; ring
        have hU2 : (U.card : ℝ) ^ 2 ≤
            (2 : ℝ) ^ (2 * k * j) * (P : ℝ) ^ (2 * ((j : ℝ) * (1 - ((k : ℝ) - 1) * a + η))) := by
          calc (U.card : ℝ) ^ 2
              ≤ ((2 : ℝ) ^ (k * j) * (P : ℝ) ^ ((j : ℝ) * (1 - ((k : ℝ) - 1) * a + η))) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hU_card 2
            _ = (2 : ℝ) ^ (2 * k * j) * (P : ℝ) ^ (2 * ((j : ℝ) * (1 - ((k : ℝ) - 1) * a + η))) := by
                rw [mul_pow, ← pow_mul, ← Real.rpow_natCast ((P : ℝ) ^ _) 2,
                  ← Real.rpow_mul hP_pos.le]
                congr 1
                · congr 1; ring
                · congr 1; push_cast; ring
        have hrearr_lhs :
            2 * ((M * R : ℕ) : ℝ) ^ (2 * s - 1) * (U.card : ℝ) * (K_omega * (P : ℝ) ^ (2 * δ)) *
              (((M * R : ℕ) : ℝ) * (U.card : ℝ) * (P : ℝ) * smoothMeanValue k s (P / M ^ (k - m)) R) =
            2 * K_omega * ((M * R : ℕ) : ℝ) ^ (2 * s) * (U.card : ℝ) ^ 2 *
              ((P : ℝ) ^ (1 : ℝ) * (P : ℝ) ^ (2 * δ)) * smoothMeanValue k s (P / M ^ (k - m)) R := by
          rw [← hMR_pow, Real.rpow_one]; ring
        rw [hrearr_lhs]
        have h1 := mul_le_mul_of_nonneg_left hMR2s (by positivity : 0 ≤ 2 * K_omega)
        have h2 := mul_le_mul h1 hU2 (sq_nonneg _) (by positivity)
        have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (P : ℝ) ^ (1 : ℝ) * (P : ℝ) ^ (2 * δ))
        have h4 := mul_le_mul h3 hS_curr (smoothMeanValue_nonneg _ _ _ _) (by positivity)
        have hpow :
            (P : ℝ) ^ ((2 * s : ℝ) * (a + η)) *
              (P : ℝ) ^ (2 * ((j : ℝ) * (1 - ((k : ℝ) - 1) * a + η))) *
              ((P : ℝ) ^ (1 : ℝ) * (P : ℝ) ^ (2 * δ)) *
              (P : ℝ) ^ ((lam1 + δ) * (1 - ((j + 1 : ℕ) : ℝ) * a)) =
            (P : ℝ) ^ ((2 * s : ℝ) * (a + η) + 2 * ((j : ℝ) * (1 - ((k : ℝ) - 1) * a + η)) +
              1 + 2 * δ + (lam1 + δ) * (1 - ((j + 1 : ℕ) : ℝ) * a)) := by
          simp only [← Real.rpow_add hP_pos]; congr 1; ring
        have hrearr_rhs :
            2 * K_omega * (P : ℝ) ^ ((2 * s : ℝ) * (a + η)) *
              ((2 : ℝ) ^ (2 * k * j) * (P : ℝ) ^ (2 * ((j : ℝ) * (1 - ((k : ℝ) - 1) * a + η)))) *
              ((P : ℝ) ^ (1 : ℝ) * (P : ℝ) ^ (2 * δ)) *
              (C_curr * (2 : ℝ) ^ ((lam1 + δ) * ((j + 1 : ℕ) : ℝ)) *
                (P : ℝ) ^ ((lam1 + δ) * (1 - ((j + 1 : ℕ) : ℝ) * a))) =
            C2 * ((P : ℝ) ^ ((2 * s : ℝ) * (a + η)) *
              (P : ℝ) ^ (2 * ((j : ℝ) * (1 - ((k : ℝ) - 1) * a + η))) *
              ((P : ℝ) ^ (1 : ℝ) * (P : ℝ) ^ (2 * δ)) *
              (P : ℝ) ^ ((lam1 + δ) * (1 - ((j + 1 : ℕ) : ℝ) * a))) := by
          dsimp only [C2]; ring
        rw [hrearr_rhs, hpow] at h4
        have hexp_le :
            (2 * s : ℝ) * (a + η) + 2 * ((j : ℝ) * (1 - ((k : ℝ) - 1) * a + η)) +
              1 + 2 * δ + (lam1 + δ) * (1 - ((j + 1 : ℕ) : ℝ) * a) ≤ B j + ε := by
          have hmain : (2 * s : ℝ) * a + 1 + lam1 * (1 - ((j + 1 : ℕ) : ℝ) * a) =
              lam1 * (1 - (j : ℝ) * a) + Cstar := by
            push_cast
            dsimp only [lam1, Cstar, a]
            field_simp [hden_pos.ne']
            ring
          have hDj_nn : 0 ≤ (2 : ℝ) ^ j * (2 / (k : ℝ)) * d1 * a := by positivity
          have h1ja_le : 1 - ((j + 1 : ℕ) : ℝ) * a ≤ 1 := by
            have : 0 ≤ ((j + 1 : ℕ) : ℝ) * a := by positivity
            linarith
          have hslack : (2 * s : ℝ) * η + 2 * (j : ℝ) * η + 2 * δ + δ * (1 - ((j + 1 : ℕ) : ℝ) * a) ≤ ε := by
            have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : j ≤ k)
            have h1 : (2 * s : ℝ) * η + 2 * (j : ℝ) * η + 2 * δ + δ * (1 - ((j + 1 : ℕ) : ℝ) * a) ≤
                (2 * (s : ℝ) + 2 * (k : ℝ) + 3) * δ := by
              have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
              have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
              nlinarith only [hj_le, hj0, hs0, hη_pos, hη_le_δ, hδ_pos, h1ja_le]
            have h2 : (2 * (s : ℝ) + 2 * (k : ℝ) + 3) * δ ≤ 2 * M_slack * δ := by
              refine mul_le_mul_of_nonneg_right ?_ hδ_pos.le
              dsimp only [M_slack]
              have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
              linarith only [hk', hs0]
            have h3 : 2 * M_slack * δ = ε := by dsimp only [δ]; field_simp [hM_slack_pos.ne']
            linarith only [h1, h2, h3]
          dsimp only [B]
          linarith only [hmain, hDj_nn, hslack]
        exact le_trans h4
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1 hexp_le) (by positivity))
      -- Bound Term 3 (Class B recursive)
      have hT3 : 2 * ((M * R : ℕ) : ℝ) ^ (2 * s - 1) * (U.card : ℝ) *
          (K_omega * (P : ℝ) ^ (2 * δ)) *
          (2 * Real.sqrt (auxMeanValue k s P (P / M ^ (k - m)) R (iterParamSet k P M R (k - m))) *
              Real.sqrt (smoothMeanValue k s (P / M ^ (k - m)) R)) ≤
          C3 * (P : ℝ) ^ (B j + ε) := by
        have hMR_pow : ((M * R : ℕ) : ℝ) ^ (2 * s - 1) ≤
            (P : ℝ) ^ (((2 * s - 1 : ℕ) : ℝ) * (a + η)) := by
          calc ((M * R : ℕ) : ℝ) ^ (2 * s - 1)
              ≤ ((P : ℝ) ^ (a + η)) ^ (2 * s - 1) :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hMR_le (2 * s - 1)
            _ = (P : ℝ) ^ (((2 * s - 1 : ℕ) : ℝ) * (a + η)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]; congr 1; ring
        have hsqrt_next :
            Real.sqrt (auxMeanValue k s P (P / M ^ (k - m)) R (iterParamSet k P M R (k - m))) ≤
            Real.sqrt Cnext * (P : ℝ) ^ ((B (j + 1) + ε) / 2) := by
          have h1 : auxMeanValue k s P (P / M ^ (k - m)) R (iterParamSet k P M R (k - m)) ≤
              Cnext * (P : ℝ) ^ (B (j + 1) + ε) := by
            rw [hj_succ]
            exact hbd_next P hP
          calc Real.sqrt (auxMeanValue k s P (P / M ^ (k - m)) R (iterParamSet k P M R (k - m)))
              ≤ Real.sqrt (Cnext * (P : ℝ) ^ (B (j + 1) + ε)) := Real.sqrt_le_sqrt h1
            _ = Real.sqrt Cnext * Real.sqrt ((P : ℝ) ^ (B (j + 1) + ε)) :=
                Real.sqrt_mul hCnext_pos.le _
            _ = Real.sqrt Cnext * (P : ℝ) ^ ((B (j + 1) + ε) / 2) := by
                congr 1
                rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hP_pos.le]; congr 1; ring
        have hsqrt_curr :
            Real.sqrt (smoothMeanValue k s (P / M ^ (k - m)) R) ≤
            Real.sqrt C_curr * (2 : ℝ) ^ ((lam1 + δ) * ((j + 1 : ℕ) : ℝ) / 2) *
              (P : ℝ) ^ ((lam1 + δ) * (1 - ((j + 1 : ℕ) : ℝ) * a) / 2) := by
          calc Real.sqrt (smoothMeanValue k s (P / M ^ (k - m)) R)
              ≤ Real.sqrt (C_curr * (2 : ℝ) ^ ((lam1 + δ) * ((j + 1 : ℕ) : ℝ)) *
                  (P : ℝ) ^ ((lam1 + δ) * (1 - ((j + 1 : ℕ) : ℝ) * a))) := Real.sqrt_le_sqrt hS_curr
            _ = Real.sqrt C_curr * Real.sqrt ((2 : ℝ) ^ ((lam1 + δ) * ((j + 1 : ℕ) : ℝ))) *
                  Real.sqrt ((P : ℝ) ^ ((lam1 + δ) * (1 - ((j + 1 : ℕ) : ℝ) * a))) := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC_curr_pos.le]
            _ = Real.sqrt C_curr * (2 : ℝ) ^ ((lam1 + δ) * ((j + 1 : ℕ) : ℝ) / 2) *
                  (P : ℝ) ^ ((lam1 + δ) * (1 - ((j + 1 : ℕ) : ℝ) * a) / 2) := by
                have h2s : Real.sqrt ((2 : ℝ) ^ ((lam1 + δ) * ((j + 1 : ℕ) : ℝ))) =
                    (2 : ℝ) ^ ((lam1 + δ) * ((j + 1 : ℕ) : ℝ) / 2) := by
                  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; congr 1; ring
                have hPs : Real.sqrt ((P : ℝ) ^ ((lam1 + δ) * (1 - ((j + 1 : ℕ) : ℝ) * a))) =
                    (P : ℝ) ^ ((lam1 + δ) * (1 - ((j + 1 : ℕ) : ℝ) * a) / 2) := by
                  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hP_pos.le]; congr 1; ring
                rw [h2s, hPs]
        have h1 := mul_le_mul_of_nonneg_left hMR_pow (by norm_num : (0 : ℝ) ≤ 2)
        have h2 := mul_le_mul h1 hU_card (Nat.cast_nonneg _) (by positivity)
        have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ K_omega * (P : ℝ) ^ (2 * δ))
        have h4 := mul_le_mul_of_nonneg_left hsqrt_next (by norm_num : (0 : ℝ) ≤ 2)
        have h5 := mul_le_mul h4 hsqrt_curr (Real.sqrt_nonneg _) (by positivity)
        have h6 := mul_le_mul h3 h5 (by positivity) (by positivity)
        have hpow :
            (P : ℝ) ^ (((2 * s - 1 : ℕ) : ℝ) * (a + η)) *
              (P : ℝ) ^ ((j : ℝ) * (1 - ((k : ℝ) - 1) * a + η)) *
              (P : ℝ) ^ (2 * δ) *
              (P : ℝ) ^ ((B (j + 1) + ε) / 2) *
              (P : ℝ) ^ ((lam1 + δ) * (1 - ((j + 1 : ℕ) : ℝ) * a) / 2) =
            (P : ℝ) ^ (((2 * s - 1 : ℕ) : ℝ) * (a + η) +
              (j : ℝ) * (1 - ((k : ℝ) - 1) * a + η) + 2 * δ +
              (B (j + 1) + ε) / 2 + (lam1 + δ) * (1 - ((j + 1 : ℕ) : ℝ) * a) / 2) := by
          simp only [← Real.rpow_add hP_pos]
        have hrearr_rhs :
            2 * (P : ℝ) ^ (((2 * s - 1 : ℕ) : ℝ) * (a + η)) *
              ((2 : ℝ) ^ (k * j) * (P : ℝ) ^ ((j : ℝ) * (1 - ((k : ℝ) - 1) * a + η))) *
              (K_omega * (P : ℝ) ^ (2 * δ)) *
              (2 * (Real.sqrt Cnext * (P : ℝ) ^ ((B (j + 1) + ε) / 2)) *
                (Real.sqrt C_curr * (2 : ℝ) ^ ((lam1 + δ) * ((j + 1 : ℕ) : ℝ) / 2) *
                  (P : ℝ) ^ ((lam1 + δ) * (1 - ((j + 1 : ℕ) : ℝ) * a) / 2))) =
            C3 * ((P : ℝ) ^ (((2 * s - 1 : ℕ) : ℝ) * (a + η)) *
              (P : ℝ) ^ ((j : ℝ) * (1 - ((k : ℝ) - 1) * a + η)) *
              (P : ℝ) ^ (2 * δ) *
              (P : ℝ) ^ ((B (j + 1) + ε) / 2) *
              (P : ℝ) ^ ((lam1 + δ) * (1 - ((j + 1 : ℕ) : ℝ) * a) / 2)) := by
          dsimp only [C3]; ring
        rw [hrearr_rhs, hpow] at h6
        have hexp_le :
            ((2 * s - 1 : ℕ) : ℝ) * (a + η) +
              (j : ℝ) * (1 - ((k : ℝ) - 1) * a + η) + 2 * δ +
              (B (j + 1) + ε) / 2 + (lam1 + δ) * (1 - ((j + 1 : ℕ) : ℝ) * a) / 2 ≤
            B j + ε := by
          have h2s1 : ((2 * s - 1 : ℕ) : ℝ) = 2 * (s : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ 2 * s), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          have hmain :
              (2 * (s : ℝ) - 1) * a + (j : ℝ) * (1 - ((k : ℝ) - 1) * a) +
                B (j + 1) / 2 + lam1 * (1 - ((j + 1 : ℕ) : ℝ) * a) / 2 = B j := by
            dsimp only [B, lam1, Cstar, a]
            rw [pow_succ]
            push_cast
            field_simp [hden_pos.ne', hk_pos.ne']
            ring
          have h1ja_le : 1 - ((j + 1 : ℕ) : ℝ) * a ≤ 1 := by
            have : 0 ≤ ((j + 1 : ℕ) : ℝ) * a := by positivity
            linarith
          have hslack :
              (2 * (s : ℝ) - 1) * η + (j : ℝ) * η + 2 * δ +
                δ * (1 - ((j + 1 : ℕ) : ℝ) * a) / 2 ≤ ε / 2 := by
            have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : j ≤ k)
            have h1 : (2 * (s : ℝ) - 1) * η + (j : ℝ) * η + 2 * δ +
                δ * (1 - ((j + 1 : ℕ) : ℝ) * a) / 2 ≤
                (2 * (s : ℝ) + (k : ℝ) + 3) * δ := by
              have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
              have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
              nlinarith only [hj_le, hj0, hs0, hη_pos, hη_le_δ, hδ_pos, h1ja_le]
            have h2 : (2 * (s : ℝ) + (k : ℝ) + 3) * δ ≤ M_slack * δ := by
              refine mul_le_mul_of_nonneg_right ?_ hδ_pos.le
              dsimp only [M_slack]
              have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
              linarith only [hk', hs0]
            have h3 : M_slack * δ = ε / 2 := by dsimp only [δ]; field_simp [hM_slack_pos.ne']
            linarith only [h1, h2, h3]
          rw [h2s1]
          linarith only [hmain, hslack]
        exact le_trans h6
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1 hexp_le) (by positivity))
      -- Combine hT1, hT2, hT3 into hstep
      have hcomb :
          4 * (s : ℝ) ^ 2 * (U.card : ℝ) ^ 2 * (P : ℝ) ^ 2 *
            (K_frib * (P : ℝ) ^ δ) ^ 2 * (M : ℝ) ^ 2 * smoothMeanValue k (s - 1) Q R +
          2 * ((M * R : ℕ) : ℝ) ^ (2 * s - 1) * (U.card : ℝ) * (K_omega * (P : ℝ) ^ (2 * δ)) *
            (((M * R : ℕ) : ℝ) * (U.card : ℝ) * (P : ℝ) * smoothMeanValue k s (P / M ^ (k - m)) R +
             2 * Real.sqrt (auxMeanValue k s P (P / M ^ (k - m)) R (iterParamSet k P M R (k - m))) *
                 Real.sqrt (smoothMeanValue k s (P / M ^ (k - m)) R)) ≤
          (C1 + C2 + C3) * (P : ℝ) ^ (B j + ε) := by
        rw [mul_add]
        linarith only [hT1, hT2, hT3]
      exact le_trans hstep hcomb
  -- Specialize hdown at m = k (so k - m = 0, Q = P, U = {[]})
  obtain ⟨C0, hC0_pos, hbd0⟩ := hdown k le_rfl
  -- Note B 0 = lam2!
  have hB0 : B 0 = lam2 := by
    dsimp only [B, lam1, lam2, d2, Cstar, a]
    simp only [Nat.cast_zero, zero_mul, sub_zero, mul_one, pow_zero, one_mul]
    have hd1_eq : wooleyDeltaCk k s = d1 := rfl
    rw [wooleyDeltaCk_succ, hd1_eq]
    unfold wooleyCk
    push_cast
    field_simp [hden_pos.ne', hk_pos.ne']
    ring
  -- Absorb finitely many small P ∈ [1, P0) into max(C0, P0^(2*(s+1)))
  set Cfin : ℝ := max C0 ((P0 : ℝ) ^ (2 * (s + 1)))
  have hCfin_pos : 0 < Cfin := lt_of_lt_of_le hC0_pos (le_max_left _ _)
  refine ⟨Cfin, hCfin_pos, fun P hP => ?_⟩
  by_cases hPlarge : P0 ≤ P
  · have h1 := hbd0 P hPlarge
    dsimp only at h1
    simp only [Nat.sub_self, pow_zero, Nat.div_one, iterParamSet] at h1
    rw [hB0] at h1
    have hbase := smoothMeanValue_le_auxMeanValue_nil k s P (Nat.floor ((P : ℝ) ^ η))
    exact le_trans hbase (le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · have hPlt : P ≤ P0 := by omega
    have htriv : smoothMeanValue k (s + 1) P (Nat.floor ((P : ℝ) ^ η)) ≤
        (P : ℝ) ^ (2 * (s + 1)) := smoothMeanValue_le_pow k (s + 1) P _
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    have hrpow_ge1 : (1 : ℝ) ≤ (P : ℝ) ^ (lam2 + ε) := Real.one_le_rpow hP1 (by linarith)
    calc smoothMeanValue k (s + 1) P (Nat.floor ((P : ℝ) ^ η))
        ≤ (P : ℝ) ^ (2 * (s + 1)) := htriv
      _ ≤ (P0 : ℝ) ^ (2 * (s + 1)) := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hPlt) _
      _ ≤ Cfin := le_max_right _ _
      _ = Cfin * 1 := (mul_one _).symm
      _ ≤ Cfin * (P : ℝ) ^ (lam2 + ε) := mul_le_mul_of_nonneg_left hrpow_ge1 hCfin_pos.le

/-! ## Section 5: Main Permissible Exponent Theorem for Wooley (1992) -/

/-- Main Wooley (1992) permissible exponent theorem: for all `k ≥ 3` and `s : ℕ`,
`wooleyDeltaCk k s = wooleyDelta k (1 - 1/k) s` is a permissible exponent for
`smoothMeanValue k s P ⌊P^η⌋`. -/
theorem wooley_permissible_exponent {k : ℕ} (hk : 3 ≤ k) :
    ∀ s : ℕ, IsPermissible k s (wooleyDeltaCk k s) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    match s with
    | 0 => exact isPermissible_zero hk
    | 1 => exact isPermissible_one hk
    | t + 2 =>
      exact isPermissible_step hk (by omega)
        (ih t (by omega)) (ih (t + 1) (by omega))

end Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound
