import Mathlib
import Conjectures.PlanarJacobian.RedLineCollisionBudget.ApproxRootBase

noncomputable section

namespace Conjectures.PlanarJacobian.RedLineCollisionBudgetAux

/-! ### 3. Main Abhyankar–Moh theorem via `s`-adic contraction on `App_d(F)` -/

private lemma residual_bound_Q0 {k : Type*} [Field k] [CharZero k]
    {n d e : ℕ} (hd : 2 ≤ d) (he : 2 ≤ e) (hed : e * d = n)
    {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    {ψ ψ₀ : LaurentSeries k} {m_h M : ℤ}
    (hmh_min : ∀ j : ℤ, j < m_h → ψ.coeff j ≠ 0 → (d : ℤ) ∣ j)
    (hmh_ndvd : ¬ ((d : ℤ) ∣ m_h))
    (hψ₀_coeff : ∀ j : ℤ, ψ₀.coeff j = if j < m_h then ψ.coeff j else 0)
    (α : Fin e → LaurentSeries k)
    (hα_def : ∀ j : Fin e, α j = scaleSeries (ζ ^ (j : ℕ))
      (pow_ne_zero _ (hζ.ne_zero (by nlinarith))) ψ₀)
    (hsep : ∀ i j : Fin e, i ≠ j → α i - α j ≠ 0 ∧ (α i - α j).order < m_h)
    (hH0' : ∀ j : Fin e, (H0Poly α).derivative.eval (α j) ≠ 0 ∧
      ((H0Poly α).derivative.eval (α j)).order = M) :
    let F_s : Polynomial (LaurentSeries k) :=
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (scaleSeries (ζ ^ (i : ℕ))
        (pow_ne_zero _ (hζ.ne_zero (by nlinarith))) ψ))
    normGe α ((F_s - H0Poly α ^ d) /ₘ (H0Poly α ^ (d - 1))) (M + m_h + 1) := by
  classical
  intro F_s
  have hn_pos : 0 < n := by nlinarith
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero hn_pos.ne'
  let σ : Fin n → LaurentSeries k →+* LaurentSeries k :=
    fun i => scaleSeries (ζ ^ (i : ℕ)) (pow_ne_zero _ hζ_ne)
  let ψ₁ : LaurentSeries k := ψ - ψ₀
  have hψ₁_val : valGe ψ₁ m_h := by
    intro j hj
    rw [HahnSeries.coeff_sub, hψ₀_coeff j, ite_eq_left hj, sub_self]
  have hσ_ψ₀_mod : ∀ (j : Fin e) (ℓ : Fin d),
      σ ⟨j.1 + ℓ.1 * e, by
        have h1 : ℓ.1 + 1 ≤ d := ℓ.isLt
        have h2 : (ℓ.1 + 1) * e ≤ d * e := Nat.mul_le_mul_right e h1
        have h3 : j.1 < e := j.isLt
        rw [mul_comm] at hed; linarith⟩ ψ₀ = α j := by
    intro j ℓ
    rw [hα_def j]
    ext r
    simp only [σ, scaleSeries_coeff]
    by_cases hr : r < m_h
    · by_cases hψr : ψ.coeff r = 0
      · simp [hψ₀_coeff r, hr, hψr]
      · congr 1
        have hdj : (d : ℤ) ∣ r := hmh_min r hr hψr
        obtain ⟨q₀, hq₀⟩ := hdj
        have h1 : (ζ ^ (j.1 + ℓ.1 * e)) ^ r = ζ ^ (((j.1 : ℤ) + (ℓ.1 : ℤ) * (e : ℤ)) * r) := by
          rw [← zpow_natCast, ← zpow_mul]; push_cast; rfl
        have h2 : (ζ ^ j.1) ^ r = ζ ^ ((j.1 : ℤ) * r) := by
          rw [← zpow_natCast, ← zpow_mul]
        rw [h1, h2]
        have hexp : ((j.1 : ℤ) + (ℓ.1 : ℤ) * (e : ℤ)) * r =
            (j.1 : ℤ) * r + (n : ℤ) * ((ℓ.1 : ℤ) * q₀) := by
          have hed_z : (e : ℤ) * (d : ℤ) = (n : ℤ) := by exact_mod_cast hed
          rw [hq₀]; linear_combination (ℓ.1 : ℤ) * q₀ * hed_z
        rw [hexp, zpow_add₀ hζ_ne, (hζ.zpow_eq_one_iff_dvd _).mpr (dvd_mul_right _ _), mul_one]
    · simp [hψ₀_coeff r, hr]
  -- Define β j ℓ = σ (j + ℓ e) ψ₁
  let idx : Fin e → Fin d → Fin n := fun j ℓ => ⟨j.1 + ℓ.1 * e, by
    have h1 : ℓ.1 + 1 ≤ d := ℓ.isLt
    have h2 : (ℓ.1 + 1) * e ≤ d * e := Nat.mul_le_mul_right e h1
    have h3 : j.1 < e := j.isLt
    rw [mul_comm] at hed; linarith⟩
  let β : Fin e → Fin d → LaurentSeries k := fun j ℓ => σ (idx j ℓ) ψ₁
  have hβ_val : ∀ j ℓ, valGe (β j ℓ) m_h := fun j ℓ => scaleSeries_valGe _ _ hψ₁_val
  -- Sum of β j ℓ over ℓ : Fin d has valGe _ (m_h + 1)!
  have hβ_sum_val : ∀ j : Fin e, valGe (∑ ℓ : Fin d, β j ℓ) (m_h + 1) := by
    intro j r hr
    by_cases hrm : r < m_h
    · rw [HahnSeries.coeff_sum]
      exact Finset.sum_eq_zero fun ℓ _ => hβ_val j ℓ r hrm
    · have hreq : r = m_h := by omega
      subst r
      rw [HahnSeries.coeff_sum]
      have hterm : ∀ ℓ : Fin d, (β j ℓ).coeff m_h =
          (ζ ^ ((j.1 : ℤ) * m_h) * ψ₁.coeff m_h) * (ζ ^ ((e : ℤ) * m_h)) ^ (ℓ : ℕ) := by
        intro ℓ
        simp only [β, σ, idx, scaleSeries_coeff]
        have h1 : (ζ ^ (j.1 + ℓ.1 * e)) ^ m_h =
            ζ ^ ((j.1 : ℤ) * m_h) * (ζ ^ ((e : ℤ) * m_h)) ^ (ℓ : ℕ) := by
          rw [show (ζ ^ (j.1 + ℓ.1 * e)) ^ m_h = ζ ^ (((j.1 + ℓ.1 * e : ℕ) : ℤ) * m_h) by
              rw [← zpow_natCast, ← zpow_mul],
            show (ζ ^ ((e : ℤ) * m_h)) ^ (ℓ : ℕ) = ζ ^ (((e : ℤ) * m_h) * (ℓ : ℤ)) by
              rw [← zpow_natCast, ← zpow_mul],
            ← zpow_add₀ hζ_ne]
          congr 1; push_cast; ring
        rw [h1]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      let w : k := ζ ^ ((e : ℤ) * m_h)
      have hw_ne1 : w ≠ 1 := by
        intro h1
        have hdvd := (hζ.zpow_eq_one_iff_dvd _).mp h1
        apply hmh_ndvd
        obtain ⟨q₀, hq₀⟩ := hdvd
        have hed_z : (e : ℤ) * (d : ℤ) = (n : ℤ) := by exact_mod_cast hed
        have hmul : (e : ℤ) * m_h = (e : ℤ) * ((d : ℤ) * q₀) := by
          linear_combination hq₀ - q₀ * hed_z
        exact ⟨q₀, mul_left_cancel₀ (by omega : (e : ℤ) ≠ 0) hmul⟩
      have hw_pow : w ^ d = 1 := by
        dsimp only [w]
        rw [← zpow_natCast, ← zpow_mul, hζ.zpow_eq_one_iff_dvd]
        have hed_z : (e : ℤ) * (d : ℤ) = (n : ℤ) := by exact_mod_cast hed
        refine ⟨m_h, ?_⟩
        linear_combination m_h * hed_z
      have hgeom : ∑ ℓ : Fin d, w ^ (ℓ : ℕ) = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun ℓ => w ^ ℓ) d]
        have h1 := geom_sum_mul w d
        rw [hw_pow, sub_self] at h1
        exact (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hw_ne1)
      rw [hgeom, mul_zero]
  -- Define elementary symmetric polynomials eSym j r (0 ≤ r ≤ d)
  let eSym : Fin e → ℕ → LaurentSeries k := fun j r =>
    ∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard r, ∏ ℓ ∈ S, (-β j ℓ)
  have heSym0 : ∀ j : Fin e, eSym j 0 = 1 := by
    intro j; simp [eSym]
  have heSym1_val : ∀ j : Fin e, valGe (eSym j 1) (m_h + 1) := by
    intro j
    have heq : eSym j 1 = -(∑ ℓ : Fin d, β j ℓ) := by
      simp only [eSym, Finset.powersetCard_one, Finset.sum_map, Function.Embedding.coeFn_mk,
        Finset.prod_singleton, Finset.sum_neg_distrib]
    rw [heq]; exact valGe_neg (hβ_sum_val j)
  have heSym_val : ∀ (j : Fin e) (r : ℕ), valGe (eSym j r) ((r : ℤ) * m_h) := by
    intro j r
    apply valGe_sum
    intro S hS
    have hcard : S.card = r := (Finset.mem_powersetCard.mp hS).2
    have hv := valGe_prod S (fun ℓ => -β j ℓ) (fun _ => m_h)
      (fun ℓ _ => valGe_neg (hβ_val j ℓ))
    simpa [hcard] using hv
  -- Factor F_s = ∏_j ∑_{r=0}^d C(eSym j r) * (X - C(α j))^(d - r)
  have hF_prod : F_s = ∏ j : Fin e,
      ∑ r : Fin (d + 1), Polynomial.C (eSym j r.1) * (Polynomial.X - Polynomial.C (α j)) ^ (d - r.1) := by
    -- First reindex Fin n <-> Fin e × Fin d
    have hbij : F_s = ∏ j : Fin e, ∏ ℓ : Fin d, (Polynomial.X - Polynomial.C (σ (idx j ℓ) ψ)) := by
      rw [← Finset.prod_product']
      symm
      refine Finset.prod_bij (fun p _ => idx p.1 p.2) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ⟨j₁, ℓ₁⟩ _ ⟨j₂, ℓ₂⟩ _ heq
        have hv : j₁.1 + ℓ₁.1 * e = j₂.1 + ℓ₂.1 * e := congrArg Fin.val heq
        have hj_eq : j₁.1 = j₂.1 := by
          have := congrArg (· % e) hv
          simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j₁.isLt,
            Nat.mod_eq_of_lt j₂.isLt] using this
        have hℓ_eq : ℓ₁.1 = ℓ₂.1 := by
          have : ℓ₁.1 * e = ℓ₂.1 * e := by omega
          exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < e) this
        exact Prod.ext (Fin.ext hj_eq) (Fin.ext hℓ_eq)
      · intro i _
        have hdiv_lt : i.1 / e < d := by
          have h1 : i.1 < d * e := by rw [mul_comm] at hed; omega
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        refine ⟨(⟨i.1 % e, Nat.mod_lt i.1 (by omega)⟩, ⟨i.1 / e, hdiv_lt⟩), Finset.mem_univ _, ?_⟩
        apply Fin.ext; simp only [idx]
        have := Nat.mod_add_div i.1 e
        rw [mul_comm]; omega
      · intro _ _; rfl
    rw [hbij]
    apply Finset.prod_congr rfl
    intro j _
    -- Expand ∏ ℓ : Fin d, ((X - C(α j)) + C(-β j ℓ))!
    have hterm_eq : ∀ ℓ : Fin d, Polynomial.X - Polynomial.C (σ (idx j ℓ) ψ) =
        (Polynomial.X - Polynomial.C (α j)) + Polynomial.C (-β j ℓ) := by
      intro ℓ
      have hψ_eq : σ (idx j ℓ) ψ = α j + β j ℓ := by
        rw [← hσ_ψ₀_mod j ℓ, show ψ = ψ₀ + ψ₁ by simp [ψ₁], map_add]
      rw [hψ_eq, map_add, map_neg]; ring
    simp_rw [hterm_eq]
    rw [Finset.prod_add]
    -- Group subsets S ⊆ Fin d by S.card ∈ {0..d}!
    have hgroup : ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset,
        (∏ _x ∈ S, (Polynomial.X - Polynomial.C (α j))) *
        (∏ ℓ ∈ Finset.univ \ S, Polynomial.C (-β j ℓ)) =
        ∑ r : Fin (d + 1), Polynomial.C (eSym j r.1) *
          (Polynomial.X - Polynomial.C (α j)) ^ (d - r.1) := by
      -- Substitute T = univ \ S (bijection on powerset Finset.univ)
      have hcomp : ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset,
          (∏ _x ∈ S, (Polynomial.X - Polynomial.C (α j))) *
          (∏ ℓ ∈ Finset.univ \ S, Polynomial.C (-β j ℓ)) =
          ∑ T ∈ (Finset.univ : Finset (Fin d)).powerset,
            Polynomial.C (∏ ℓ ∈ T, (-β j ℓ)) * (Polynomial.X - Polynomial.C (α j)) ^ (d - T.card) := by
        refine Finset.sum_bij (fun S _ => Finset.univ \ S) ?_ ?_ ?_ ?_
        · intro S _; exact Finset.mem_powerset.mpr (Finset.subset_univ _)
        · intro S₁ _ S₂ _ heq
          have := congrArg (fun U => Finset.univ \ U) heq
          simpa using this
        · intro T _
          exact ⟨Finset.univ \ T, Finset.mem_powerset.mpr (Finset.subset_univ _), by simp⟩
        · intro S _
          rw [Finset.prod_const, map_prod, mul_comm]
          congr 2
          have hcard : (Finset.univ \ S).card = (Finset.univ : Finset (Fin d)).card - S.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S)]
          simp only [Finset.card_univ, Fintype.card_fin] at hcard
          have hle : S.card ≤ d := by
            simpa using Finset.card_le_univ S
          omega
      rw [hcomp]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun T : Finset (Fin d) =>
        (⟨T.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ T)⟩ : Fin (d + 1)))
        (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl
      intro r _
      dsimp only [eSym]
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr
      · ext T
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
          Finset.mem_powersetCard, Fin.ext_iff]
      · intro T hT
        have hc : T.card = r.1 := (Finset.mem_powersetCard.mp hT).2
        rw [hc]
    exact hgroup
  -- Expand F_s as sum over tuples r : Fin e → Fin (d + 1), isolate r = 0 (which is H0Poly α ^ d)!
  rw [hF_prod, Fintype.prod_sum]
  have hzero_term : (∏ j : Fin e, Polynomial.C (eSym j (0 : Fin (d + 1)).1) *
      (Polynomial.X - Polynomial.C (α j)) ^ (d - (0 : Fin (d + 1)).1)) = H0Poly α ^ d := by
    simp only [Fin.val_zero, heSym0, map_one, one_mul, Nat.sub_zero, H0Poly, Finset.prod_pow]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin e => (0 : Fin (d + 1)))),
    hzero_term, add_sub_cancel_left]
  -- Now divide the sum by H0Poly α ^ (d - 1) term-by-term!
  have hdiv_sum : (∑ r ∈ (Finset.univ : Finset (Fin e → Fin (d + 1))).erase (fun _ => 0),
        ∏ j : Fin e, Polynomial.C (eSym j (r j).1) *
          (Polynomial.X - Polynomial.C (α j)) ^ (d - (r j).1)) /ₘ (H0Poly α ^ (d - 1)) =
      ∑ r ∈ (Finset.univ : Finset (Fin e → Fin (d + 1))).erase (fun _ => 0),
        (∏ j : Fin e, Polynomial.C (eSym j (r j).1) *
          (Polynomial.X - Polynomial.C (α j)) ^ (d - (r j).1)) /ₘ (H0Poly α ^ (d - 1)) := by
    have hmon := (H0Poly_monic α).pow (d - 1)
    induction ((Finset.univ : Finset (Fin e → Fin (d + 1))).erase (fun _ => 0)) using Finset.induction_on with
    | empty => simp [Polynomial.zero_divByMonic]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, divByMonic_add' hmon, ih]
  rw [hdiv_sum]
  apply normGe_sum
  intro r hr
  have hr_ne0 : r ≠ fun _ => 0 := (Finset.mem_erase.mp hr).1
  let coeff_r : LaurentSeries k := ∏ j : Fin e, eSym j (r j).1
  let poly_r : Polynomial (LaurentSeries k) :=
    ∏ j : Fin e, (Polynomial.X - Polynomial.C (α j)) ^ (d - (r j).1)
  have hterm_fac : (∏ j : Fin e, Polynomial.C (eSym j (r j).1) *
      (Polynomial.X - Polynomial.C (α j)) ^ (d - (r j).1)) = Polynomial.C coeff_r * poly_r := by
    rw [Finset.prod_mul_distrib, map_prod]
  rw [hterm_fac, divByMonic_C_mul' coeff_r ((H0Poly_monic α).pow (d - 1))]
  let R : ℕ := ∑ j : Fin e, (r j).1
  have hR_pos : 1 ≤ R := by
    by_contra h0
    apply hr_ne0
    funext j
    have hle : (r j).1 ≤ R := Finset.single_le_sum (fun x _ => Nat.zero_le (r x).1) (Finset.mem_univ j)
    exact Fin.ext (by simp only [Fin.val_zero]; omega)
  by_cases hR_gt : e < R
  · -- Degree of poly_r is e * d - R < e * (d - 1), so poly_r /ₘ H₀^(d-1) = 0!
    have hdeg_lt : poly_r.degree < (H0Poly α ^ (d - 1)).degree := by
      have hmon_r : poly_r.Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun j _ => (Polynomial.monic_X_sub_C (α j)).pow _)
      have hdeg_r : poly_r.natDegree = e * d - R := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => (Polynomial.monic_X_sub_C (α j)).pow _)]
        simp only [(Polynomial.monic_X_sub_C _).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        have hsum_add : (∑ j : Fin e, (d - (r j).1)) + R = e * d := by
          dsimp only [R]
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ j : Fin e, d - (r j).1 + (r j).1 = d := fun j =>
            Nat.sub_add_cancel (Nat.le_of_lt_succ (r j).isLt)
          simp [h1]
        omega
      have hmon_d : (H0Poly α ^ (d - 1)).Monic := (H0Poly_monic α).pow (d - 1)
      rw [Polynomial.degree_eq_natDegree hmon_r.ne_zero,
        Polynomial.degree_eq_natDegree hmon_d.ne_zero, hdeg_r,
        (H0Poly_monic α).natDegree_pow, H0Poly_natDegree]
      have h1 : (d - 1) * e + e = e * d := by
        calc (d - 1) * e + e = (d - 1 + 1) * e := by ring
          _ = d * e := by rw [Nat.sub_add_cancel (by omega)]
          _ = e * d := mul_comm d e
      have hpos : 0 < (d - 1) * e := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast (by omega : e * d - R < (d - 1) * e)
    rw [Polynomial.divByMonic_eq_zero_iff (H0Poly_monic α |>.pow (d - 1)) |>.mpr hdeg_lt, mul_zero]
    exact normGe_zero α _
  · -- 1 ≤ R ≤ e! Factor poly_r = (∏_{u : Fin k} U u) * H₀^(d - k) where k = max_j (r j)!
    obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ (fun j : Fin e => (r j).1)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let k_max : ℕ := (r j₀).1
    have hk_pos : 1 ≤ k_max := by
      by_contra h0
      dsimp only [k_max] at h0
      apply hr_ne0; funext j
      have := hj₀_max j (Finset.mem_univ j)
      exact Fin.ext (by simp only [Fin.val_zero]; omega)
    have hk_le_d : k_max ≤ d := Nat.le_of_lt_succ (r j₀).isLt
    let m_min : ℕ := d - k_max
    let U : Fin k_max → Polynomial (LaurentSeries k) := fun u =>
      ∏ j ∈ Finset.univ.filter (fun j : Fin e => u.1 < d - (r j).1 - m_min),
        (Polynomial.X - Polynomial.C (α j))
    let c_u : Fin k_max → ℕ := fun u =>
      (Finset.univ.filter (fun j : Fin e => d - (r j).1 - m_min ≤ u.1)).card
    have hpoly_eq : poly_r = (∏ u : Fin k_max, U u) * H0Poly α ^ (d - k_max) := by
      dsimp only [poly_r, U, H0Poly]
      rw [← Finset.prod_pow]
      have hswap : ∏ u : Fin k_max,
          ∏ j ∈ Finset.univ.filter (fun j : Fin e => u.1 < d - (r j).1 - m_min),
            (Polynomial.X - Polynomial.C (α j)) =
          ∏ j : Fin e, (Polynomial.X - Polynomial.C (α j)) ^ (d - (r j).1 - m_min) := by
        have h1 : ∀ u : Fin k_max,
            ∏ j ∈ Finset.univ.filter (fun j : Fin e => u.1 < d - (r j).1 - m_min),
              (Polynomial.X - Polynomial.C (α j)) =
            ∏ j : Fin e, if u.1 < d - (r j).1 - m_min then (Polynomial.X - Polynomial.C (α j)) else 1 := by
          intro u; rw [Finset.prod_filter]
        simp_rw [h1]
        rw [Finset.prod_comm]
        apply Finset.prod_congr rfl
        intro j _
        rw [← Finset.prod_filter, Finset.prod_const]
        congr 1
        have hle : d - (r j).1 - m_min ≤ k_max := by
          have := hj₀_max j (Finset.mem_univ j); omega
        have hcard : (Finset.univ.filter (fun u : Fin k_max => u.1 < d - (r j).1 - m_min)).card =
            d - (r j).1 - m_min := by
          let f : Fin (d - (r j).1 - m_min) → Fin k_max := fun a => ⟨a.1, lt_of_lt_of_le a.isLt hle⟩
          have heq : Finset.univ.filter (fun u : Fin k_max => u.1 < d - (r j).1 - m_min) =
              Finset.univ.image f := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hu; exact ⟨⟨u.1, hu⟩, rfl⟩
            · rintro ⟨a, rfl⟩; exact a.isLt
          rw [heq, Finset.card_image_of_injective (f := f) Finset.univ
            (fun a b hab => Fin.ext (by have h := congrArg Fin.val hab; exact h))]
          exact Fintype.card_fin _
        exact hcard
      rw [hswap, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      rw [← pow_add]
      congr 1
      have := hj₀_max j (Finset.mem_univ j)
      have := Nat.le_of_lt_succ (r j).isLt
      omega
    have hc_pos : ∀ u : Fin k_max, 1 ≤ c_u u := by
      intro u
      have hj0_mem : j₀ ∈ Finset.univ.filter (fun j : Fin e => d - (r j).1 - m_min ≤ u.1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, m_min, k_max]
        omega
      exact Finset.card_pos.mpr ⟨j₀, hj0_mem⟩
    have hc_sum : ∑ u : Fin k_max, c_u u = R := by
      dsimp only [c_u, R]
      have h1 : ∀ u : Fin k_max,
          (Finset.univ.filter (fun j : Fin e => d - (r j).1 - m_min ≤ u.1)).card =
          ∑ j : Fin e, if d - (r j).1 - m_min ≤ u.1 then 1 else 0 := by
        intro u; rw [Finset.card_filter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.card_filter]
      have hle : d - (r j).1 - m_min ≤ k_max := by
        have := hj₀_max j (Finset.mem_univ j); omega
      have hsub : k_max - (d - (r j).1 - m_min) = (r j).1 := by
        have := hj₀_max j (Finset.mem_univ j)
        have := Nat.le_of_lt_succ (r j).isLt
        omega
      let f : Fin (r j).1 → Fin k_max := fun a => ⟨d - (r j).1 - m_min + a.1, by
        have := a.isLt; omega⟩
      have heq : Finset.univ.filter (fun u : Fin k_max => d - (r j).1 - m_min ≤ u.1) =
          Finset.univ.image f := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hu; exact ⟨⟨u.1 - (d - (r j).1 - m_min), by have := u.isLt; omega⟩, Fin.ext (by dsimp [f]; omega)⟩
        · rintro ⟨a, rfl⟩; dsimp [f]; omega
      rw [heq, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
        have := congrArg Fin.val hab; dsimp [f] at this; omega))]
      exact Fintype.card_fin _
    have hU_norm : ∀ u : Fin k_max, normGe α (U u) (M - ((c_u u : ℤ) - 1) * (m_h - 1)) := by
      intro u
      have hU_deg : degLt e (U u) := by
        apply degLt_of_natDegree_lt
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (α j))]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
        have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin e)))
          (p := fun j => u.1 < d - (r j).1 - m_min)
        have hnot : (Finset.univ.filter (fun j : Fin e => ¬ u.1 < d - (r j).1 - m_min)).card = c_u u := by
          congr 1; ext j; simp [not_lt]
        simp only [Finset.card_univ, Fintype.card_fin] at hcomp
        have := hc_pos u
        omega
      refine ⟨hU_deg, fun i => ?_⟩
      rw [Polynomial.eval_prod]
      by_cases hi : u.1 < d - (r i).1 - m_min
      · have h0 : (∏ j ∈ Finset.univ.filter (fun j : Fin e => u.1 < d - (r j).1 - m_min),
            (Polynomial.X - Polynomial.C (α j)).eval (α i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) (by simp)
        rw [h0]; exact valGe_zero _
      · let S_out : Finset (Fin e) :=
          (Finset.univ.erase i).filter (fun j => d - (r j).1 - m_min ≤ u.1)
        have hprod_split : (∏ j ∈ Finset.univ.filter (fun j : Fin e => u.1 < d - (r j).1 - m_min),
              (Polynomial.X - Polynomial.C (α j)).eval (α i)) *
            (∏ j ∈ S_out, (α i - α j)) = (H0Poly α).derivative.eval (α i) := by
          rw [H0Poly_deriv_eval_α]
          have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin e => u.1 < d - (r j).1 - m_min),
              (Polynomial.X - Polynomial.C (α j)).eval (α i)) =
              ∏ j ∈ (Finset.univ.erase i).filter (fun j => u.1 < d - (r j).1 - m_min), (α i - α j) := by
            apply Finset.prod_congr
            · ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
                and_true]
              constructor
              · intro hj; exact ⟨fun h => hi (by subst h; exact hj), hj⟩
              · intro hj; exact hj.2
            · intro j _; simp
          rw [h1, ← Finset.prod_union]
          · congr 1
            ext j; simp only [S_out, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro h; by_cases hlt : u.1 < d - (r j).1 - m_min
              · exact Or.inl ⟨h, hlt⟩
              · exact Or.inr ⟨h, by omega⟩
          · rw [Finset.disjoint_left]
            intro j h1 h2
            have a := (Finset.mem_filter.mp h1).2
            have b := (Finset.mem_filter.mp h2).2
            omega
        have hSout_ne : (∏ j ∈ S_out, (α i - α j)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j hj =>
            (hsep i j (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1.symm).1
        have hSout_card : S_out.card = c_u u - 1 := by
          have hi_mem : i ∈ Finset.univ.filter (fun j : Fin e => d - (r j).1 - m_min ≤ u.1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
          have heq : S_out = (Finset.univ.filter (fun j : Fin e => d - (r j).1 - m_min ≤ u.1)).erase i := by
            ext j; simp [S_out, and_comm]
          rw [heq, Finset.card_erase_of_mem hi_mem]
        have hSout_ord : (∏ j ∈ S_out, (α i - α j)).order ≤ ((c_u u : ℤ) - 1) * (m_h - 1) := by
          rw [order_prod_eq S_out _ (fun j hj =>
            (hsep i j (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1.symm).1)]
          have hle : ∑ j ∈ S_out, (α i - α j).order ≤ ∑ _j ∈ S_out, (m_h - 1) := by
            apply Finset.sum_le_sum
            intro j hj
            have := (hsep i j (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1.symm).2
            omega
          rw [Finset.sum_const, nsmul_eq_mul, hSout_card] at hle
          have hcast : ((c_u u - 1 : ℕ) : ℤ) = (c_u u : ℤ) - 1 := by have := hc_pos u; omega
          rwa [hcast] at hle
        have hdiv_eq : (∏ j ∈ Finset.univ.filter (fun j : Fin e => u.1 < d - (r j).1 - m_min),
            (Polynomial.X - Polynomial.C (α j)).eval (α i)) =
            (H0Poly α).derivative.eval (α i) / (∏ j ∈ S_out, (α i - α j)) :=
          eq_div_of_mul_eq hSout_ne hprod_split
        rw [hdiv_eq]
        have hv := valGe_div (valGe_of_ne_zero (hH0' i).1) hSout_ne rfl
        rw [(hH0' i).2] at hv
        exact valGe_mono hv (by omega)
    -- Apply h0_adic_prod_normGe to U : Fin k_max → Polynomial (LaurentSeries k)!
    obtain ⟨A, hA_eq, hA_norm⟩ := h0_adic_prod_normGe α (by omega) hsep hH0' k_max hk_pos U
      (fun u => M - ((c_u u : ℤ) - 1) * (m_h - 1)) hU_norm
    rw [hpoly_eq, hA_eq, divByMonic_H0_adic_top α (by omega) hk_pos hk_le_d A (fun t => (hA_norm t).1)]
    have htop_norm := hA_norm ⟨k_max - 1, by omega⟩
    have hsum_bound : (∑ u : Fin k_max, (M - ((c_u u : ℤ) - 1) * (m_h - 1))) -
        ((k_max - 1 : ℕ) : ℤ) * (M + m_h - 1) = M - ((R : ℤ) - 1) * (m_h - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hcsum_z : (∑ u : Fin k_max, (c_u u : ℤ)) = (R : ℤ) := by exact_mod_cast hc_sum
      have hk_cast : ((k_max - 1 : ℕ) : ℤ) = (k_max : ℤ) - 1 := by omega
      rw [hcsum_z, hk_cast]; ring
    have htop_clean : normGe α (A ⟨k_max - 1, by omega⟩) (M - ((R : ℤ) - 1) * (m_h - 1)) := by
      dsimp only at htop_norm
      rwa [hsum_bound] at htop_norm
    -- Bound coeff_r = ∏ j, eSym j (r j)
    by_cases hR1 : R = 1
    · -- Unique j* with r j* = 1, all others 0 -> valGe coeff_r (m_h + 1)!
      have hex_j : ∃ j₁ : Fin e, (r j₁).1 = 1 ∧ ∀ j : Fin e, j ≠ j₁ → (r j).1 = 0 := by
        have hex : ∃ j₁ : Fin e, 1 ≤ (r j₁).1 := by
          by_contra h; push Not at h
          have : R = 0 := Finset.sum_eq_zero fun j _ => by have := h j; omega
          omega
        obtain ⟨j₁, hj₁⟩ := hex
        have hsum_split : (r j₁).1 + ∑ j ∈ Finset.univ.erase j₁, (r j).1 = 1 := by
          rw [Finset.add_sum_erase Finset.univ (fun j => (r j).1) (Finset.mem_univ j₁)]
          exact hR1
        refine ⟨j₁, by omega, fun j hj => ?_⟩
        have hle := Finset.single_le_sum (f := fun x : Fin e => (r x).1)
          (fun _ _ => Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        omega
      obtain ⟨j₁, hj₁_eq, hj₁_others⟩ := hex_j
      have hcoeff_eq : coeff_r = eSym j₁ 1 := by
        dsimp only [coeff_r]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁), hj₁_eq]
        have hprod1 : ∏ j ∈ Finset.univ.erase j₁, eSym j (r j).1 = 1 :=
          Finset.prod_eq_one fun j hj => by rw [hj₁_others j (Finset.mem_erase.mp hj).1, heSym0]
        rw [hprod1, mul_one]
      have hcoeff_val : valGe coeff_r (m_h + 1) := hcoeff_eq ▸ heSym1_val j₁
      have hres := normGe_C_mul α hcoeff_val htop_clean
      exact normGe_mono α hres (by rw [hR1]; ring_nf; rfl)
    · -- R ≥ 2: valGe coeff_r (R * m_h)!
      have hR2 : 2 ≤ R := by omega
      have hcoeff_val : valGe coeff_r ((R : ℤ) * m_h) := by
        have hv := valGe_prod Finset.univ (fun j => eSym j (r j).1) (fun j => ((r j).1 : ℤ) * m_h)
          (fun j _ => heSym_val j (r j).1)
        rw [← Finset.sum_mul] at hv
        have hsum_z : (∑ j : Fin e, ((r j).1 : ℤ)) = (R : ℤ) := by exact_mod_cast rfl
        rwa [hsum_z] at hv
      have hres := normGe_C_mul α hcoeff_val htop_clean
      exact normGe_mono α hres (by
        have hR2z : (2 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR2
        nlinarith)

private lemma approx_bound_pow {k : Type*} [Field k]
    {d e : ℕ} (he : 2 ≤ e) (α : Fin e → LaurentSeries k) {m_h M : ℤ}
    (_hL_pos : 0 < M + m_h)
    (hsep : ∀ i j : Fin e, i ≠ j → α i - α j ≠ 0 ∧ (α i - α j).order < m_h)
    (hH0' : ∀ j : Fin e, (H0Poly α).derivative.eval (α j) ≠ 0 ∧
      ((H0Poly α).derivative.eval (α j)).order = M)
    (m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d)
    (δ : Polynomial (LaurentSeries k)) (hδ : normGe α δ (M + m_h)) :
    normGe α ((δ ^ m * H0Poly α ^ (d - m)) /ₘ (H0Poly α ^ (d - 1))) (M + m_h + 1) := by
  let L : ℤ := M + m_h
  obtain ⟨A, hA_eq, hA_norm⟩ := h0_adic_prod_normGe α (by omega) hsep hH0' m (by omega)
    (fun _ => δ) (fun _ => L) (fun _ => hδ)
  have hpow : δ ^ m = ∏ _i : Fin m, δ := by simp
  rw [hpow, hA_eq, divByMonic_H0_adic_top α (by omega) (by omega) hmd A (fun t => (hA_norm t).1)]
  have htop := hA_norm ⟨m - 1, by omega⟩
  dsimp only at htop
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htop
  refine normGe_mono α htop ?_
  have hm_cast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  rw [hm_cast]
  have hm2z : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  nlinarith

private lemma pow_sub_pow_eq_fin_sum {R : Type*} [CommRing R] (x y : R) :
    ∀ m : ℕ, x ^ m - y ^ m = ∑ a : Fin m, (x - y) * x ^ (a : ℕ) * y ^ (m - 1 - (a : ℕ))
  | 0 => by simp
  | m + 1 => by
    rw [Fin.sum_univ_castSucc]
    have hlast : (x - y) * x ^ (Fin.last m : ℕ) * y ^ (m + 1 - 1 - (Fin.last m : ℕ)) =
        (x - y) * x ^ m := by simp
    rw [hlast]
    have htail : ∑ i : Fin m, (x - y) * x ^ (i.castSucc : ℕ) * y ^ (m + 1 - 1 - (i.castSucc : ℕ)) =
        (∑ i : Fin m, (x - y) * x ^ (i : ℕ) * y ^ (m - 1 - (i : ℕ))) * y := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      have hi : m - 1 - i.1 + 1 = m - i.1 := by have := i.isLt; omega
      simp only [Fin.val_castSucc, Nat.add_sub_cancel]
      rw [mul_assoc, mul_assoc, ← pow_succ, hi]; ring
    rw [htail, ← pow_sub_pow_eq_fin_sum x y m]
    ring

private lemma approx_bound_pow_diff {k : Type*} [Field k]
    {d e : ℕ} (he : 2 ≤ e) (α : Fin e → LaurentSeries k) {m_h M : ℤ}
    (_hL_pos : 0 < M + m_h)
    (hsep : ∀ i j : Fin e, i ≠ j → α i - α j ≠ 0 ∧ (α i - α j).order < m_h)
    (hH0' : ∀ j : Fin e, (H0Poly α).derivative.eval (α j) ≠ 0 ∧
      ((H0Poly α).derivative.eval (α j)).order = M)
    (m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d)
    (δ₁ δ₂ : Polynomial (LaurentSeries k)) (ρ : ℤ)
    (h1 : normGe α δ₁ (M + m_h)) (h2 : normGe α δ₂ (M + m_h)) (hdiff : normGe α (δ₁ - δ₂) ρ) :
    normGe α (((δ₁ ^ m - δ₂ ^ m) * H0Poly α ^ (d - m)) /ₘ (H0Poly α ^ (d - 1))) (ρ + 1) := by
  classical
  let L : ℤ := M + m_h
  have hmon_d1 : (H0Poly α ^ (d - 1)).Monic := (H0Poly_monic α).pow (d - 1)
  rw [pow_sub_pow_eq_fin_sum δ₁ δ₂ m, Finset.sum_mul]
  have hdiv_s : (∑ a : Fin m, (δ₁ - δ₂) * δ₁ ^ (a : ℕ) * δ₂ ^ (m - 1 - (a : ℕ)) *
        H0Poly α ^ (d - m)) /ₘ (H0Poly α ^ (d - 1)) =
      ∑ a : Fin m, ((δ₁ - δ₂) * δ₁ ^ (a : ℕ) * δ₂ ^ (m - 1 - (a : ℕ)) *
        H0Poly α ^ (d - m)) /ₘ (H0Poly α ^ (d - 1)) := by
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp [Polynomial.zero_divByMonic]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, divByMonic_add' hmon_d1, ih]
  rw [hdiv_s]
  apply normGe_sum
  intro a _
  let P : Fin m → Polynomial (LaurentSeries k) := fun i =>
    if i.1 = 0 then δ₁ - δ₂ else if i.1 ≤ a.1 then δ₁ else δ₂
  let r : Fin m → ℤ := fun i => if i.1 = 0 then ρ else L
  have hP_norm : ∀ i : Fin m, normGe α (P i) (r i) := by
    intro i; dsimp only [P, r]
    split_ifs
    · exact hdiff
    · exact h1
    · exact h2
  have hprod_eq : ∏ i : Fin m, P i = (δ₁ - δ₂) * δ₁ ^ (a : ℕ) * δ₂ ^ (m - 1 - (a : ℕ)) := by
    have h0mem : (⟨0, by omega⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.mul_prod_erase _ _ h0mem]
    have hP0 : P ⟨0, by omega⟩ = δ₁ - δ₂ := by simp [P]
    rw [hP0, mul_assoc]
    congr 1
    let S1 := (Finset.univ.erase ⟨0, by omega⟩ : Finset (Fin m)).filter (fun i => i.1 ≤ a.1)
    let S2 := (Finset.univ.erase ⟨0, by omega⟩ : Finset (Fin m)).filter (fun i => ¬ i.1 ≤ a.1)
    have hunion : (Finset.univ.erase ⟨0, by omega⟩ : Finset (Fin m)) = S1 ∪ S2 := by
      ext i
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true]
      by_cases hle : i.1 ≤ a.1 <;> simp [hle]
    have hdisj : Disjoint S1 S2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    rw [hunion, Finset.prod_union hdisj]
    have hS1_prod : ∏ i ∈ S1, P i = δ₁ ^ S1.card := by
      calc ∏ i ∈ S1, P i = ∏ _i ∈ S1, δ₁ := by
            apply Finset.prod_congr rfl
            intro i hi
            have hmem := Finset.mem_filter.mp hi
            have h0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hmem.1).1 (Fin.ext h)
            simp only [P, ite_eq_right h0, ite_eq_left hmem.2]
        _ = δ₁ ^ S1.card := Finset.prod_const δ₁
    have hS2_prod : ∏ i ∈ S2, P i = δ₂ ^ S2.card := by
      calc ∏ i ∈ S2, P i = ∏ _i ∈ S2, δ₂ := by
            apply Finset.prod_congr rfl
            intro i hi
            have hmem := Finset.mem_filter.mp hi
            have h0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hmem.1).1 (Fin.ext h)
            simp only [P, ite_eq_right h0, ite_eq_right hmem.2]
        _ = δ₂ ^ S2.card := Finset.prod_const δ₂
    have hS1_card : S1.card = a.1 := by
      let f : Fin a.1 → Fin m := fun x => ⟨x.1 + 1, by have := x.isLt; have := a.isLt; omega⟩
      have heq : S1 = Finset.univ.image f := by
        ext i; simp only [S1, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          true_and, Finset.mem_image]
        constructor
        · intro ⟨hne, hle⟩
          have h0 : i.1 ≠ 0 := fun h => hne (Fin.ext h)
          exact ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
        · rintro ⟨x, rfl⟩
          exact ⟨fun h => by have := congrArg Fin.val h; dsimp [f] at this; omega,
            by dsimp [f]; have := x.isLt; omega⟩
      rw [heq, Finset.card_image_of_injective _ (fun x y h => Fin.ext (by
        have := congrArg Fin.val h; dsimp [f] at this; omega))]
      exact Fintype.card_fin _
    have hS2_card : S2.card = m - 1 - a.1 := by
      have htot := Finset.card_union_of_disjoint hdisj
      rw [← hunion, Finset.card_erase_of_mem h0mem, Finset.card_univ, Fintype.card_fin,
        hS1_card] at htot
      omega
    rw [hS1_prod, hS2_prod, hS1_card, hS2_card]
  obtain ⟨A, hA_eq, hA_norm⟩ := h0_adic_prod_normGe α (by omega) hsep hH0' m (by omega) P r hP_norm
  rw [← hprod_eq, hA_eq, divByMonic_H0_adic_top α (by omega) (by omega) hmd A (fun t => (hA_norm t).1)]
  have htop := hA_norm ⟨m - 1, by omega⟩
  dsimp only at htop
  have hsum_r : ∑ i : Fin m, r i = ρ + ((m - 1 : ℕ) : ℤ) * L := by
    have h0mem : (⟨0, by omega⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0mem]
    have hr0 : r ⟨0, by omega⟩ = ρ := by simp [r]
    rw [hr0]
    congr 1
    calc ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), r i
        = ∑ _i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), L := by
          apply Finset.sum_congr rfl
          intro i hi
          have h0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          simp [r, h0]
      _ = ((m - 1 : ℕ) : ℤ) * L := by
          rw [Finset.sum_const, Finset.card_erase_of_mem h0mem, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_r] at htop
  refine normGe_mono α htop ?_
  have hm_cast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  rw [hm_cast]
  have hm2z : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  nlinarith

/-- Fixed point of the `s`-adic approximate root operator `T` in `B = {δ | normGe α δ (L + 1)}`. -/
private lemma poly_add_pow_split {k : Type*} [Field k]
    (A B : Polynomial (LaurentSeries k)) {d : ℕ} (hd : 2 ≤ d) :
    (A + B) ^ d =
      A ^ d + Polynomial.C (HahnSeries.C (d : k)) * (B * A ^ (d - 1)) +
      ∑ m ∈ Finset.Icc 2 d, Polynomial.C (HahnSeries.C (Nat.choose d m : k)) *
        (B ^ m * A ^ (d - m)) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  rw [add_comm A B, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero]
  have hcast_d : ((d' + 2 : ℕ) : Polynomial (LaurentSeries k)) =
      Polynomial.C (HahnSeries.C ((d' + 2 : ℕ) : k)) := by
    rw [map_natCast, map_natCast]
  have hsum : ∑ x ∈ Finset.range (d' + 1), B ^ (x + 1 + 1) * A ^ (d' + 2 - (x + 1 + 1)) *
        ↑((d' + 2).choose (x + 1 + 1)) =
      ∑ m ∈ Finset.Icc 2 (d' + 2), Polynomial.C (HahnSeries.C (Nat.choose (d' + 2) m : k)) *
        (B ^ m * A ^ (d' + 2 - m)) := by
    refine Finset.sum_bij (fun i _ => i + 2) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
    · intro a _ b _ h; omega
    · intro m hm; rw [Finset.mem_Icc] at hm
      exact ⟨m - 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _
      have hcast : ((Nat.choose (d' + 2) (i + 2) : ℕ) : Polynomial (LaurentSeries k)) =
          Polynomial.C (HahnSeries.C (Nat.choose (d' + 2) (i + 2) : k)) := by
        rw [map_natCast, map_natCast]
      rw [hcast]; ring
  rw [hsum, show d' + 2 - (0 + 1) = d' + 1 by omega]
  simp only [zero_add, pow_one, Nat.choose_one_right]
  rw [hcast_d]
  ring

private lemma exists_fixed_point_approx_root {k : Type*} [Field k] [CharZero k]
    {d e : ℕ} (hd : 2 ≤ d) (he : 2 ≤ e)
    (α : Fin e → LaurentSeries k) {m_h M : ℤ}
    (hL_pos : 0 < M + m_h)
    (hsep : ∀ i j : Fin e, i ≠ j → α i - α j ≠ 0 ∧ (α i - α j).order < m_h)
    (hH0' : ∀ j : Fin e, (H0Poly α).derivative.eval (α j) ≠ 0 ∧
      ((H0Poly α).derivative.eval (α j)).order = M)
    (F_s : Polynomial (LaurentSeries k))
    (_hF_mon : F_s.Monic) (_hF_deg : F_s.natDegree = e * d)
    (hRes : normGe α ((F_s - H0Poly α ^ d) /ₘ (H0Poly α ^ (d - 1))) (M + m_h + 1)) :
    ∃ δ : Polynomial (LaurentSeries k),
      normGe α δ (M + m_h + 1) ∧ IsApproxRoot d e F_s (H0Poly α + δ) := by
  classical
  let L : ℤ := M + m_h
  have hinj : Function.Injective α := fun a b hab => by
    by_contra hne; exact (hsep a b hne).1 (sub_eq_zero.mpr hab)
  have hmon_d1 : (H0Poly α ^ (d - 1)).Monic := (H0Poly_monic α).pow (d - 1)
  let Q0 : Polynomial (LaurentSeries k) → Polynomial (LaurentSeries k) :=
    fun A => A /ₘ (H0Poly α ^ (d - 1))
  have hQ0_add : ∀ A B, Q0 (A + B) = Q0 A + Q0 B := fun _ _ => divByMonic_add' hmon_d1
  have hQ0_sub : ∀ A B, Q0 (A - B) = Q0 A - Q0 B := fun _ _ => divByMonic_sub' hmon_d1
  have hQ0_C_mul : ∀ (c : k) (A : Polynomial (LaurentSeries k)),
      Q0 (Polynomial.C (HahnSeries.C c) * A) = Polynomial.C (HahnSeries.C c) * Q0 A :=
    fun c _ => divByMonic_C_mul' (HahnSeries.C c) hmon_d1
  have hBound1 : ∀ (m : ℕ), 2 ≤ m → m ≤ d →
      ∀ δ, normGe α δ L → normGe α (Q0 (δ ^ m * H0Poly α ^ (d - m))) (L + 1) :=
    fun m hm hmd δ hδ => approx_bound_pow he α hL_pos hsep hH0' m hm hmd δ hδ
  have hBound1_diff : ∀ (m : ℕ), 2 ≤ m → m ≤ d →
      ∀ δ₁ δ₂ ρ, normGe α δ₁ L → normGe α δ₂ L → normGe α (δ₁ - δ₂) ρ →
        normGe α (Q0 ((δ₁ ^ m - δ₂ ^ m) * H0Poly α ^ (d - m))) (ρ + 1) :=
    fun m hm hmd δ₁ δ₂ ρ h1 h2 hdiff =>
      approx_bound_pow_diff he α hL_pos hsep hH0' m hm hmd δ₁ δ₂ ρ h1 h2 hdiff
  -- Define contraction operator T
  let T : Polynomial (LaurentSeries k) → Polynomial (LaurentSeries k) := fun δ =>
    Polynomial.C (HahnSeries.C (d : k)⁻¹) *
      (Q0 (F_s - H0Poly α ^ d) -
        ∑ m ∈ Finset.Icc 2 d, Polynomial.C (HahnSeries.C (Nat.choose d m : k)) *
          Q0 (δ ^ m * H0Poly α ^ (d - m)))
  have hT_maps : ∀ δ, normGe α δ (L + 1) → normGe α (T δ) (L + 1) := by
    intro δ hδ
    have h1 : normGe α (Q0 (F_s - H0Poly α ^ d) -
        ∑ m ∈ Finset.Icc 2 d, Polynomial.C (HahnSeries.C (Nat.choose d m : k)) *
          Q0 (δ ^ m * H0Poly α ^ (d - m))) (L + 1) := by
      apply normGe_sub α hRes
      apply normGe_sum α
      intro m hm
      have hm_b := Finset.mem_Icc.mp hm
      have h1m := normGe_C_mul α (valGe_C (Nat.choose d m : k))
        (hBound1 m hm_b.1 hm_b.2 δ (normGe_mono α hδ (by omega)))
      rw [zero_add] at h1m
      exact h1m
    have h2 := normGe_C_mul α (valGe_C (d : k)⁻¹) h1
    rw [zero_add] at h2
    exact h2
  have hT_contr : ∀ δ₁ δ₂ ρ, normGe α δ₁ (L + 1) → normGe α δ₂ (L + 1) →
      normGe α (δ₁ - δ₂) ρ → normGe α (T δ₁ - T δ₂) (ρ + 1) := by
    intro δ₁ δ₂ ρ h1 h2 hdiff
    have hrew : T δ₁ - T δ₂ =
        Polynomial.C (HahnSeries.C (-(d : k)⁻¹)) *
        ∑ m ∈ Finset.Icc 2 d, Polynomial.C (HahnSeries.C (Nat.choose d m : k)) *
          Q0 ((δ₁ ^ m - δ₂ ^ m) * H0Poly α ^ (d - m)) := by
      dsimp only [T]
      have hterm : ∀ m ∈ Finset.Icc 2 d,
          Polynomial.C (HahnSeries.C (Nat.choose d m : k)) * Q0 (δ₁ ^ m * H0Poly α ^ (d - m)) -
          Polynomial.C (HahnSeries.C (Nat.choose d m : k)) * Q0 (δ₂ ^ m * H0Poly α ^ (d - m)) =
          Polynomial.C (HahnSeries.C (Nat.choose d m : k)) *
            Q0 ((δ₁ ^ m - δ₂ ^ m) * H0Poly α ^ (d - m)) := by
        intro m _
        rw [← mul_sub, ← hQ0_sub, sub_mul]
      rw [← mul_sub, show Q0 (F_s - H0Poly α ^ d) - (∑ m ∈ Finset.Icc 2 d, _) -
          (Q0 (F_s - H0Poly α ^ d) - (∑ m ∈ Finset.Icc 2 d, _)) =
          -((∑ m ∈ Finset.Icc 2 d,
              Polynomial.C (HahnSeries.C (Nat.choose d m : k)) * Q0 (δ₁ ^ m * H0Poly α ^ (d - m))) -
            (∑ m ∈ Finset.Icc 2 d,
              Polynomial.C (HahnSeries.C (Nat.choose d m : k)) * Q0 (δ₂ ^ m * H0Poly α ^ (d - m)))) by ring]
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm]
      simp only [map_neg]
      ring
    rw [hrew]
    have hsum : normGe α (∑ m ∈ Finset.Icc 2 d, Polynomial.C (HahnSeries.C (Nat.choose d m : k)) *
        Q0 ((δ₁ ^ m - δ₂ ^ m) * H0Poly α ^ (d - m))) (ρ + 1) := by
      apply normGe_sum α
      intro m hm
      have hm_b := Finset.mem_Icc.mp hm
      have h1m := normGe_C_mul α (valGe_C (Nat.choose d m : k))
        (hBound1_diff m hm_b.1 hm_b.2 δ₁ δ₂ ρ
          (normGe_mono α h1 (by omega)) (normGe_mono α h2 (by omega)) hdiff)
      rw [zero_add] at h1m
      exact h1m
    have h2 := normGe_C_mul α (valGe_C (-(d : k)⁻¹)) hsum
    rw [zero_add] at h2
    exact h2
  -- Iterate δ_0 = 0, δ_{n+1} = T δ_n
  let δSeq : ℕ → Polynomial (LaurentSeries k) := fun m => Nat.rec 0 (fun _ prev => T prev) m
  have hδ_ball : ∀ m, normGe α (δSeq m) (L + 1) := by
    intro m
    induction m with
    | zero => exact normGe_zero α (L + 1)
    | succ m ih => exact hT_maps (δSeq m) ih
  have hδ_step : ∀ m, normGe α (δSeq (m + 1) - δSeq m) (L + 1 + (m : ℤ)) := by
    intro m
    induction m with
    | zero =>
      simpa [δSeq] using hδ_ball 1
    | succ m ih =>
      have h := hT_contr (δSeq (m + 1)) (δSeq m) (L + 1 + (m : ℤ))
        (hδ_ball (m + 1)) (hδ_ball m) ih
      exact normGe_mono α h (by push_cast; omega)
  -- Convert to coefficient stabilization
  obtain ⟨C₀, C₁, htoCoeff, hfromCoeff⟩ := normGe_coeff_bounds α (by omega) hinj hH0'
  have hstab : ∀ (i : ℕ) (r : ℤ) (m₁ m₂ : ℕ),
      r < L + 1 + (m₁ : ℤ) - C₀ → m₁ ≤ m₂ →
      ((δSeq m₂).coeff i).coeff r = ((δSeq m₁).coeff i).coeff r := by
    intro i r m₁ m₂ hr hle
    induction hle with
    | refl => rfl
    | @step m' hle' ih =>
      have hm1_le : m₁ ≤ m' := hle'
      rw [← ih]
      have hdiff0 : ((δSeq (m' + 1) - δSeq m').coeff i).coeff r = 0 :=
        htoCoeff _ _ (hδ_step m') i r (by omega)
      rw [Polynomial.coeff_sub, HahnSeries.coeff_sub] at hdiff0
      exact sub_eq_zero.mp hdiff0
  -- Define limit polynomial δ* directly from stabilized coefficients!
  let stabIdx : ℤ → ℕ := fun r => (r - (L + 1 - C₀) + 1).toNat
  have hstabIdx_gt : ∀ r : ℤ, r < L + 1 + (stabIdx r : ℤ) - C₀ := by
    intro r; dsimp only [stabIdx]; omega
  let δLimCoeff : ℕ → LaurentSeries k := fun i =>
    { coeff := fun r => ((δSeq (stabIdx r)).coeff i).coeff r
      isPWO_support' := by
        apply (Set.isPWO_iff_isWF.mpr (bddBelow_Ici (a := L + 1 - C₀)).isWF).mono
        intro r hr
        simp only [Function.mem_support, ne_eq] at hr
        by_contra hlt
        simp only [Set.mem_Ici, not_le] at hlt
        exact hr (htoCoeff _ _ (hδ_ball (stabIdx r)) i r hlt) }
  let δStar : Polynomial (LaurentSeries k) :=
    ∑ i ∈ Finset.range e, Polynomial.C (δLimCoeff i) * Polynomial.X ^ i
  have hδStar_deg : degLt e δStar := by
    apply degLt_sum
    intro i hi
    have hilt : i < e := Finset.mem_range.mp hi
    exact degLt_of_natDegree_lt (by
      calc (Polynomial.C (δLimCoeff i) * Polynomial.X ^ i).natDegree
          ≤ (Polynomial.C (δLimCoeff i)).natDegree + (Polynomial.X ^ i).natDegree :=
            Polynomial.natDegree_mul_le
        _ = i := by simp
        _ < e := hilt)
  have hδStar_coeff : ∀ i : ℕ, i < e → δStar.coeff i = δLimCoeff i := by
    intro i hi
    simp only [δStar, poly_finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  have hδStar_close : ∀ N : ℕ, normGe α (δStar - δSeq N) (L + 1 + (N : ℤ) - C₀ - C₁) := by
    intro N
    have hsub_deg : degLt e (δStar - δSeq N) := degLt_sub hδStar_deg (hδ_ball N).1
    apply hfromCoeff _ _ hsub_deg
    intro i hi r hr
    rw [Polynomial.coeff_sub, HahnSeries.coeff_sub, hδStar_coeff i hi]
    dsimp only [δLimCoeff]
    by_cases hle : N ≤ stabIdx r
    · rw [hstab i r N (stabIdx r) hr hle, sub_self]
    · rw [hstab i r (stabIdx r) N (hstabIdx_gt r) (by omega), sub_self]
  have hδStar_ball : normGe α δStar (L + 1) := by
    refine ⟨hδStar_deg, fun j r hr => ?_⟩
    -- Pick N large enough that L + 1 + N - C₀ - C₁ ≥ L + 1
    let N : ℕ := (max 0 (C₀ + C₁)).toNat
    have hN_ge : L + 1 ≤ L + 1 + (N : ℤ) - C₀ - C₁ := by dsimp only [N]; omega
    have hdiff := (hδStar_close N).2 j r (lt_of_lt_of_le hr hN_ge)
    have hseq := (hδ_ball N).2 j r hr
    rw [Polynomial.eval_sub, HahnSeries.coeff_sub, hseq, sub_zero] at hdiff
    exact hdiff
  -- Show T δStar = δStar!
  have hfix : T δStar = δStar := by
    apply sub_eq_zero.mp
    apply eq_zero_of_degLt_eval_eq_zero α (by omega) hinj
    · exact degLt_sub (hT_maps δStar hδStar_ball).1 hδStar_deg
    · intro j
      ext r
      rw [HahnSeries.coeff_zero]
      -- Pick N large enough that r < L + 1 + N - C₀ - C₁
      let N : ℕ := (max 0 (r - (L + 1 - C₀ - C₁) + 1)).toNat
      have hrN : r < L + 1 + (N : ℤ) - C₀ - C₁ := by dsimp only [N]; omega
      have h1 := hT_contr δStar (δSeq N) (L + 1 + (N : ℤ) - C₀ - C₁)
        hδStar_ball (hδ_ball N) (hδStar_close N)
      have h2 := hδStar_close (N + 1)
      have hsplit : T δStar - δStar = (T δStar - δSeq (N + 1)) - (δStar - δSeq (N + 1)) := by ring
      have hnorm : normGe α (T δStar - δStar) (L + 1 + (N : ℤ) - C₀ - C₁) := by
        rw [hsplit]
        exact normGe_sub α (normGe_mono α h1 (by omega))
          (normGe_mono α h2 (by push_cast; omega))
      exact hnorm.2 j r hrN
  -- Check IsApproxRoot d e F_s (H0Poly α + δStar)!
  refine ⟨δStar, hδStar_ball, ?_⟩
  have hδ_lt_H0 : δStar.degree < (H0Poly α).degree := by
    rw [Polynomial.degree_eq_natDegree (H0Poly_monic α).ne_zero, H0Poly_natDegree]
    by_cases h0 : δStar = 0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0]
      exact_mod_cast natDegree_lt_of_degLt (by omega) hδStar_deg
  have hG_mon : (H0Poly α + δStar).Monic := (H0Poly_monic α).add_of_left hδ_lt_H0
  have hG_deg : (H0Poly α + δStar).natDegree = e := by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hδ_lt_H0, H0Poly_natDegree]
  -- Show Q0 (F_s - (H0Poly α + δStar)^d) = 0!
  have hQ0_zero : Q0 (F_s - (H0Poly α + δStar) ^ d) = 0 := by
    have hbin := poly_add_pow_split (H0Poly α) δStar hd
    have hdiff : F_s - (H0Poly α + δStar) ^ d =
        (F_s - H0Poly α ^ d) - Polynomial.C (HahnSeries.C (d : k)) * (δStar * H0Poly α ^ (d - 1)) -
        ∑ m ∈ Finset.Icc 2 d, Polynomial.C (HahnSeries.C (Nat.choose d m : k)) *
          (δStar ^ m * H0Poly α ^ (d - m)) := by rw [hbin]; ring
    rw [hdiff, hQ0_sub, hQ0_sub, hQ0_C_mul]
    have hQ0_lin : Q0 (δStar * H0Poly α ^ (d - 1)) = δStar := by
      dsimp only [Q0]
      rw [mul_comm]
      exact Polynomial.mul_divByMonic_cancel_left δStar hmon_d1
    have hQ0_sum : Q0 (∑ m ∈ Finset.Icc 2 d, Polynomial.C (HahnSeries.C (Nat.choose d m : k)) *
          (δStar ^ m * H0Poly α ^ (d - m))) =
        ∑ m ∈ Finset.Icc 2 d, Polynomial.C (HahnSeries.C (Nat.choose d m : k)) *
          Q0 (δStar ^ m * H0Poly α ^ (d - m)) := by
      induction (Finset.Icc 2 d) using Finset.induction_on with
      | empty => simp [Q0, Polynomial.zero_divByMonic]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hQ0_add, hQ0_C_mul, ih]
    rw [hQ0_lin, hQ0_sum]
    have hd_ne : (d : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfix' : Polynomial.C (HahnSeries.C (d : k)) * T δStar =
        Polynomial.C (HahnSeries.C (d : k)) * δStar := by rw [hfix]
    dsimp only [T] at hfix'
    rw [← mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel₀ hd_ne, map_one, map_one, one_mul] at hfix'
    linear_combination hfix'
  refine ⟨hG_mon, hG_deg, fun j hj => ?_⟩
  have hdeg_lt := (Polynomial.divByMonic_eq_zero_iff hmon_d1).mp hQ0_zero
  by_cases h0 : F_s - (H0Poly α + δStar) ^ d = 0
  · simp [h0]
  · rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hmon_d1.ne_zero,
      (H0Poly_monic α).natDegree_pow, H0Poly_natDegree] at hdeg_lt
    have hnat_lt : (F_s - (H0Poly α + δStar) ^ d).natDegree < (d - 1) * e := by exact_mod_cast hdeg_lt
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma fin_mod_sub_ne_zero {e : ℕ} (i j : Fin e) (hij : i ≠ j) :
    (j.1 + e - i.1) % e ≠ 0 := by
  intro h0
  have hdvd : e ∣ (j.1 + e - i.1) := Nat.dvd_of_mod_eq_zero h0
  apply hij; apply Fin.ext
  have hi := i.isLt; have hj := j.isLt
  obtain ⟨c, hc⟩ := hdvd
  have hlt2 : j.1 + e - i.1 < 2 * e := by omega
  have hc2 : c < 2 := by
    by_contra hge
    have : e * 2 ≤ e * c := Nat.mul_le_mul_left e (by omega)
    omega
  have : c = 0 ∨ c = 1 := by omega
  rcases this with rfl | rfl <;> omega

private lemma abhyankar_moh_sep_H0 {k : Type*} [Field k]
    {n d e : ℕ} (he_ge2 : 2 ≤ e) (he_lt_n : e < n) (hed : e * d = n)
    {ζ : k} (hζ : IsPrimitiveRoot ζ n) (hζ_ne : ζ ≠ 0)
    (ψ ψ₀ : LaurentSeries k) (m_h : ℤ)
    (α : Fin e → LaurentSeries k) (M : ℤ)
    (hα_def : ∀ j : Fin e, α j = scaleSeries (ζ ^ (j : ℕ)) (pow_ne_zero _ hζ_ne) ψ₀)
    (hM_def : M = ∑ j ∈ (Finset.univ : Finset (Fin e)).filter (fun j => j.1 ≠ 0),
      (ψ - scaleSeries (ζ ^ (j : ℕ)) (pow_ne_zero _ hζ_ne) ψ).order)
    (hmh_min : ∀ j : ℤ, j < m_h → ψ.coeff j ≠ 0 → (d : ℤ) ∣ j)
    (hψ₀_coeff : ∀ j : ℤ, ψ₀.coeff j = if j < m_h then ψ.coeff j else 0)
    (hdiff_e : ∀ j : Fin e, j.1 ≠ 0 →
      ∃ (r : ℤ), r < m_h ∧
        (ψ - scaleSeries (ζ ^ (j : ℕ)) (pow_ne_zero _ hζ_ne) ψ) ≠ 0 ∧
        (ψ - scaleSeries (ζ ^ (j : ℕ)) (pow_ne_zero _ hζ_ne) ψ).order = r) :
    (∀ j : Fin e, j.1 ≠ 0 →
      α ⟨0, by omega⟩ - α j ≠ 0 ∧
      (α ⟨0, by omega⟩ - α j).order = (ψ - scaleSeries (ζ ^ (j : ℕ)) (pow_ne_zero _ hζ_ne) ψ).order ∧
      (α ⟨0, by omega⟩ - α j).order < m_h) ∧
    (∀ i j : Fin e, i ≠ j → α i - α j ≠ 0 ∧ (α i - α j).order < m_h) ∧
    (∀ j : Fin e, (H0Poly α).derivative.eval (α j) ≠ 0 ∧
      ((H0Poly α).derivative.eval (α j)).order = M) := by
  classical
  let σ : Fin n → LaurentSeries k →+* LaurentSeries k :=
    fun i => scaleSeries (ζ ^ (i : ℕ)) (pow_ne_zero _ hζ_ne)
  have hα_σ : ∀ j : Fin e, α j = σ ⟨j.1, lt_trans j.isLt he_lt_n⟩ ψ₀ := fun j => hα_def j
  have hα_diff0 : ∀ j : Fin e, j.1 ≠ 0 →
      α ⟨0, by omega⟩ - α j ≠ 0 ∧
      (α ⟨0, by omega⟩ - α j).order = (ψ - scaleSeries (ζ ^ (j : ℕ)) (pow_ne_zero _ hζ_ne) ψ).order ∧
      (α ⟨0, by omega⟩ - α j).order < m_h := by
    intro j hj
    obtain ⟨r, hr_lt, hne, hord⟩ := hdiff_e j hj
    have hα0 : α ⟨0, by omega⟩ = ψ₀ := by rw [hα_def]; ext u; simp
    have hcoeff_eq : ∀ u : ℤ, u < m_h →
        (α ⟨0, by omega⟩ - α j).coeff u = (ψ - scaleSeries (ζ ^ (j : ℕ)) (pow_ne_zero _ hζ_ne) ψ).coeff u := by
      intro u hu
      rw [hα0, hα_def j, HahnSeries.coeff_sub, HahnSeries.coeff_sub]
      simp only [scaleSeries_coeff, hψ₀_coeff u, ite_eq_left hu]
    have hge : valGe (α ⟨0, by omega⟩ - α j) r := by
      intro u hu
      rw [hcoeff_eq u (lt_trans hu hr_lt)]
      exact valGe_of_ne_zero hne u (hord ▸ hu)
    have hne_r : (α ⟨0, by omega⟩ - α j).coeff r ≠ 0 := by
      rw [hcoeff_eq r hr_lt, ← hord, ← HahnSeries.leadingCoeff_eq]
      exact HahnSeries.leadingCoeff_ne_zero.mpr hne
    have hres := order_eq_of_valGe_and_ne hge hne_r
    exact ⟨hres.1, hres.2.trans hord.symm, hres.2 ▸ hr_lt⟩
  have hσ_α : ∀ (i j : Fin e),
      σ ⟨i.1, lt_trans i.isLt he_lt_n⟩ (α j) = α ⟨(i.1 + j.1) % e, Nat.mod_lt _ (by omega)⟩ := by
    intro i j
    rw [hα_σ j, hα_σ]
    ext r
    simp only [σ, scaleSeries_coeff]
    by_cases hr : r < m_h
    · by_cases hψr : ψ.coeff r = 0
      · simp [hψ₀_coeff r, hr, hψr]
      · rw [← mul_assoc]
        congr 1
        have hdj : (d : ℤ) ∣ r := hmh_min r hr hψr
        obtain ⟨q₀, hq₀⟩ := hdj
        have hdiv : i.1 + j.1 = (i.1 + j.1) % e + ((i.1 + j.1) / e) * e := by
          have := Nat.mod_add_div (i.1 + j.1) e; rw [mul_comm]; omega
        have h1 : (ζ ^ i.1) ^ r * (ζ ^ j.1) ^ r = ζ ^ (((i.1 + j.1 : ℕ) : ℤ) * r) := by
          rw [← mul_zpow, ← pow_add, ← zpow_natCast, ← zpow_mul]
        have h2 : (ζ ^ ((i.1 + j.1) % e)) ^ r = ζ ^ ((((i.1 + j.1) % e : ℕ) : ℤ) * r) := by
          rw [← zpow_natCast, ← zpow_mul]
        rw [h1, h2]
        have hexp : (((i.1 + j.1 : ℕ) : ℤ) * r) =
            ((((i.1 + j.1) % e : ℕ) : ℤ) * r) + (n : ℤ) * ((((i.1 + j.1) / e : ℕ) : ℤ) * q₀) := by
          have hdiv_z : ((i.1 + j.1 : ℕ) : ℤ) =
              (((i.1 + j.1) % e : ℕ) : ℤ) + (((i.1 + j.1) / e : ℕ) : ℤ) * (e : ℤ) := by
            exact_mod_cast hdiv
          have hed_z : (e : ℤ) * (d : ℤ) = (n : ℤ) := by exact_mod_cast hed
          rw [hdiv_z, hq₀]; linear_combination (((i.1 + j.1) / e : ℕ) : ℤ) * q₀ * hed_z
        rw [hexp, zpow_add₀ hζ_ne, (hζ.zpow_eq_one_iff_dvd _).mpr (dvd_mul_right _ _), mul_one]
    · simp [hψ₀_coeff r, hr]
  have hsep : ∀ i j : Fin e, i ≠ j → α i - α j ≠ 0 ∧ (α i - α j).order < m_h := by
    intro i j hij
    let r : Fin e := ⟨(j.1 + e - i.1) % e, Nat.mod_lt _ (by omega)⟩
    have hr0 : r.1 ≠ 0 := fin_mod_sub_ne_zero i j hij
    have hshift : α i - α j = σ ⟨i.1, lt_trans i.isLt he_lt_n⟩ (α ⟨0, by omega⟩ - α r) := by
      rw [map_sub, hσ_α, hσ_α]
      congr 1
      · congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
      · congr 1; apply Fin.ext
        have hi := i.isLt; have hj := j.isLt
        dsimp only [r]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i.1 + (j.1 + e - i.1) = j.1 + e by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    rw [hshift]
    have h0 := hα_diff0 r hr0
    have hsc := scaleSeries_order (ζ ^ i.1) (pow_ne_zero _ hζ_ne) h0.1
    exact ⟨hsc.1, hsc.2 ▸ h0.2.2⟩
  have hH0' : ∀ j : Fin e, (H0Poly α).derivative.eval (α j) ≠ 0 ∧
      ((H0Poly α).derivative.eval (α j)).order = M := by
    intro j
    rw [H0Poly_deriv_eval_α]
    have hne : (∏ r ∈ Finset.univ.erase j, (α j - α r)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr => (hsep j r (Finset.mem_erase.mp hr).1.symm).1
    refine ⟨hne, ?_⟩
    rw [order_prod_eq _ _ (fun r hr => (hsep j r (Finset.mem_erase.mp hr).1.symm).1), hM_def]
    refine Finset.sum_bij (fun r _ => (⟨(r.1 + e - j.1) % e, Nat.mod_lt _ (by omega)⟩ : Fin e))
      ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fin_mod_sub_ne_zero j r (Finset.mem_erase.mp hr).1.symm
    · intro r₁ _ r₂ _ heq
      have hv : (r₁.1 + e - j.1) % e = (r₂.1 + e - j.1) % e := congrArg Fin.val heq
      have h1 : (j.1 + (r₁.1 + e - j.1)) % e = (j.1 + (r₂.1 + e - j.1)) % e := by
        rw [Nat.add_mod, hv, ← Nat.add_mod]
      have hj := j.isLt; have hr1 := r₁.isLt; have hr2 := r₂.isLt
      rw [show j.1 + (r₁.1 + e - j.1) = r₁.1 + e by omega,
        show j.1 + (r₂.1 + e - j.1) = r₂.1 + e by omega,
        Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at h1
      exact Fin.ext h1
    · intro u hu
      have hu0 : u.1 ≠ 0 := (Finset.mem_filter.mp hu).2
      let r : Fin e := ⟨(j.1 + u.1) % e, Nat.mod_lt _ (by omega)⟩
      refine ⟨r, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ r⟩, ?_⟩
      · intro hrj
        have hv : (j.1 + u.1) % e = j.1 := congrArg Fin.val hrj
        have hj := j.isLt; have hul := u.isLt
        rcases lt_or_ge (j.1 + u.1) e with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · apply Fin.ext; dsimp only [r]
        have hj := j.isLt; have hul := u.isLt
        rcases lt_or_ge (j.1 + u.1) e with hlt | hge
        · have hmod1 : (j.1 + u.1) % e = j.1 + u.1 := Nat.mod_eq_of_lt hlt
          rw [hmod1, show j.1 + u.1 + e - j.1 = u.1 + e by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hul]
        · have hmod1 : (j.1 + u.1) % e = j.1 + u.1 - e := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
          rw [hmod1, show j.1 + u.1 - e + e - j.1 = u.1 by omega, Nat.mod_eq_of_lt hul]
    · intro r hr
      let u : Fin e := ⟨(r.1 + e - j.1) % e, Nat.mod_lt _ (by omega)⟩
      have hu0 : u.1 ≠ 0 := fin_mod_sub_ne_zero j r (Finset.mem_erase.mp hr).1.symm
      have hshift : α j - α r = σ ⟨j.1, lt_trans j.isLt he_lt_n⟩ (α ⟨0, by omega⟩ - α u) := by
        rw [map_sub, hσ_α, hσ_α]
        congr 1
        · congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt j.isLt]
        · congr 1; apply Fin.ext; dsimp only [u]
          have hj := j.isLt; have hrl := r.isLt
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j.1 + (r.1 + e - j.1) = r.1 + e by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hrl]
      rw [hshift]
      have h0 := hα_diff0 u hu0
      rw [(scaleSeries_order (ζ ^ j.1) (pow_ne_zero _ hζ_ne) h0.1).2, h0.2.1]
  exact ⟨hα_diff0, hsep, hH0'⟩

private lemma abhyankar_moh_eval_bound {k : Type*} [Field k]
    {e : ℕ} (he_ge2 : 2 ≤ e)
    {ζ : k} (hζ_ne : ζ ≠ 0)
    (ψ ψ₀ : LaurentSeries k) (m_h M : ℤ)
    (α : Fin e → LaurentSeries k)
    (hα_def : ∀ j : Fin e, α j = scaleSeries (ζ ^ (j : ℕ)) (pow_ne_zero _ hζ_ne) ψ₀)
    (hψ₁_ord : ψ - ψ₀ ≠ 0 ∧ (ψ - ψ₀).order = m_h)
    (δStar : Polynomial (LaurentSeries k))
    (hα_diff0 : ∀ j : Fin e, j.1 ≠ 0 →
      α ⟨0, by omega⟩ - α j ≠ 0 ∧
      (α ⟨0, by omega⟩ - α j).order = (ψ - scaleSeries (ζ ^ (j : ℕ)) (pow_ne_zero _ hζ_ne) ψ).order ∧
      (α ⟨0, by omega⟩ - α j).order < m_h)
    (hsep : ∀ i j : Fin e, i ≠ j → α i - α j ≠ 0 ∧ (α i - α j).order < m_h)
    (hH0' : ∀ j : Fin e, (H0Poly α).derivative.eval (α j) ≠ 0 ∧
      ((H0Poly α).derivative.eval (α j)).order = M)
    (hM_def : M = ∑ j ∈ (Finset.univ : Finset (Fin e)).filter (fun j => j.1 ≠ 0),
      (ψ - scaleSeries (ζ ^ (j : ℕ)) (pow_ne_zero _ hζ_ne) ψ).order)
    (hδ_norm : normGe α δStar (M + m_h + 1)) :
    ((H0Poly α).eval ψ ≠ 0 ∧ ((H0Poly α).eval ψ).order = M + m_h) ∧
    valGe (δStar.eval ψ) (M + m_h + 1) := by
  classical
  let ψ₁ : LaurentSeries k := ψ - ψ₀
  have hα0 : α ⟨0, by omega⟩ = ψ₀ := by rw [hα_def]; ext u; simp
  have hH0_ψ : (H0Poly α).eval ψ ≠ 0 ∧ ((H0Poly α).eval ψ).order = M + m_h := by
    rw [H0Poly, Polynomial.eval_prod]
    have hterm_ord : ∀ j : Fin e, (Polynomial.X - Polynomial.C (α j)).eval ψ ≠ 0 ∧
        ((Polynomial.X - Polynomial.C (α j)).eval ψ).order =
          if j.1 = 0 then m_h else (ψ - scaleSeries (ζ ^ (j : ℕ)) (pow_ne_zero _ hζ_ne) ψ).order := by
      intro j
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      by_cases hj0 : j.1 = 0
      · rw [ite_eq_left hj0]
        have hαj : α j = ψ₀ := by
          have : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [this, hα0]
        rw [hαj]; exact hψ₁_ord
      · rw [ite_eq_right hj0]
        have hsplit : ψ - α j = (α ⟨0, by omega⟩ - α j) + ψ₁ := by rw [hα0]; simp [ψ₁]
        rw [hsplit]
        have h0 := hα_diff0 j hj0
        have hadd := order_add_eq_left_of_valGe h0.1 (valGe_mono (valGe_of_ne_zero hψ₁_ord.1)
          (by rw [hψ₁_ord.2]; omega))
        exact ⟨hadd.1, hadd.2.trans h0.2.1⟩
    have hprod_ne : (∏ j : Fin e, (Polynomial.X - Polynomial.C (α j)).eval ψ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => (hterm_ord j).1
    refine ⟨hprod_ne, ?_⟩
    rw [order_prod_eq Finset.univ _ (fun j _ => (hterm_ord j).1)]
    calc ∑ j : Fin e, ((Polynomial.X - Polynomial.C (α j)).eval ψ).order
        = ∑ j : Fin e, (if j.1 = 0 then m_h else (ψ - scaleSeries (ζ ^ (j : ℕ)) (pow_ne_zero _ hζ_ne) ψ).order) :=
          Finset.sum_congr rfl (fun j _ => (hterm_ord j).2)
      _ = M + m_h := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin e))]
          simp only [add_comm]
          congr 1
          rw [hM_def]
          have hfilt : (Finset.univ : Finset (Fin e)).erase ⟨0, by omega⟩ =
              (Finset.univ : Finset (Fin e)).filter (fun j => j.1 ≠ 0) := by
            ext j; simp [Fin.ext_iff]
          rw [hfilt]
          apply Finset.sum_congr rfl
          intro j hj
          exact ite_eq_right (Finset.mem_filter.mp hj).2
  have hδ_ψ_val : valGe (δStar.eval ψ) (M + m_h + 1) := by
    have hinj : Function.Injective α := fun a b hab => by
      by_contra hne; exact (hsep a b hne).1 (sub_eq_zero.mpr hab)
    rw [lagrange_interp α (by omega) hinj hδ_norm.1, eval_finset_sum]
    apply valGe_sum
    intro j _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have hne_j : ψ - α j ≠ 0 ∧ (ψ - α j).order ≤ m_h := by
      by_cases hj0 : j.1 = 0
      · have hαj : α j = ψ₀ := by
          have : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [this, hα0]
        rw [hαj]; exact ⟨hψ₁_ord.1, le_of_eq hψ₁_ord.2⟩
      · have h0 := hα_diff0 j hj0
        rw [show ψ - α j = (α ⟨0, by omega⟩ - α j) + ψ₁ by rw [hα0]; simp [ψ₁]]
        have hadd := order_add_eq_left_of_valGe h0.1 (valGe_mono (valGe_of_ne_zero hψ₁_ord.1)
          (by rw [hψ₁_ord.2]; omega))
        exact ⟨hadd.1, le_of_lt (hadd.2 ▸ h0.2.2)⟩
    have hprod_eq : (∏ r ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α r)).eval ψ) =
        (H0Poly α).eval ψ / (ψ - α j) := by
      have h1 : (ψ - α j) * ∏ r ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (α r)).eval ψ =
          (H0Poly α).eval ψ := by
        rw [H0Poly, Polynomial.eval_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        simp
      exact eq_div_of_mul_eq hne_j.1 (by rw [mul_comm]; exact h1)
    rw [hprod_eq]
    have hv1 : valGe (δStar.eval (α j) / (H0Poly α).derivative.eval (α j)) (M + m_h + 1 - M) :=
      valGe_div (hδ_norm.2 j) (hH0' j).1 (hH0' j).2
    have hv2 : valGe ((H0Poly α).eval ψ / (ψ - α j)) (M + m_h - m_h) := by
      have h := valGe_div (valGe_of_ne_zero hH0_ψ.1) hne_j.1 rfl
      rw [hH0_ψ.2] at h
      exact valGe_mono h (by omega)
    exact valGe_mono (valGe_mul hv1 hv2) (by omega)
  exact ⟨hH0_ψ, hδ_ψ_val⟩

private lemma isApproxRoot_substX {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    [Nontrivial S] (x : S) {d e : ℕ} {F G : B k} (h : IsApproxRoot d e F G) :
    IsApproxRoot d e (substX x F) (substX x G) := by
  refine ⟨substX_monic x h.1, by rw [substX_natDegree_of_monic x h.1, h.2.1], fun j hj => ?_⟩
  rw [← map_pow, ← map_sub]
  change ((F - G ^ d).map (Polynomial.aeval x).toRingHom).coeff j = 0
  rw [Polynomial.coeff_map, h.2.2 j hj, map_zero]

private lemma abhyankar_moh_core {k : Type*} [Field k] [CharZero k]
    {n d e : ℕ} (hd_ge2 : 2 ≤ d) (he_ge2 : 2 ≤ e) (he_lt_n : e < n) (hed : e * d = n)
    {ζ : k} (hζ : IsPrimitiveRoot ζ n) (hζ_ne : ζ ≠ 0)
    (F : B k) (hFmon : F.Monic) (hFdeg : F.natDegree = n)
    (sNegN ψ ψ₀ : LaurentSeries k) (m_h M : ℤ)
    (α : Fin e → LaurentSeries k)
    (hα_def : ∀ j : Fin e, α j = scaleSeries (ζ ^ (j : ℕ)) (pow_ne_zero _ hζ_ne) ψ₀)
    (hM_def : M = ∑ j ∈ (Finset.univ : Finset (Fin e)).filter (fun j => j.1 ≠ 0),
      (ψ - scaleSeries (ζ ^ (j : ℕ)) (pow_ne_zero _ hζ_ne) ψ).order)
    (hmh_min : ∀ j : ℤ, j < m_h → ψ.coeff j ≠ 0 → (d : ℤ) ∣ j)
    (hmh_ndvd : ¬ ((d : ℤ) ∣ m_h))
    (hψ₀_coeff : ∀ j : ℤ, ψ₀.coeff j = if j < m_h then ψ.coeff j else 0)
    (hψ₁_ord : ψ - ψ₀ ≠ 0 ∧ (ψ - ψ₀).order = m_h)
    (hdiff_e : ∀ j : Fin e, j.1 ≠ 0 →
      ∃ (r : ℤ), r < m_h ∧
        (ψ - scaleSeries (ζ ^ (j : ℕ)) (pow_ne_zero _ hζ_ne) ψ) ≠ 0 ∧
        (ψ - scaleSeries (ζ ^ (j : ℕ)) (pow_ne_zero _ hζ_ne) ψ).order = r)
    (hL_pos : 0 < M + m_h)
    (hF_fac : substX sNegN F =
      ∏ i : Fin n, (Polynomial.X -
        Polynomial.C (scaleSeries (ζ ^ (i : ℕ)) (pow_ne_zero _ hζ_ne) ψ))) :
    ∃ G : B k, G.Monic ∧ G.natDegree = e ∧ 0 < ((substX sNegN G).eval ψ).order := by
  obtain ⟨hα_diff0, hsep, hH0'⟩ := abhyankar_moh_sep_H0 he_ge2 he_lt_n hed hζ hζ_ne ψ ψ₀ m_h
    α M hα_def hM_def hmh_min hψ₀_coeff hdiff_e
  have hRes : normGe α ((substX sNegN F - H0Poly α ^ d) /ₘ (H0Poly α ^ (d - 1))) (M + m_h + 1) := by
    rw [hF_fac]
    exact residual_bound_Q0 hd_ge2 he_ge2 hed hζ hmh_min hmh_ndvd hψ₀_coeff α hα_def hsep hH0'
  obtain ⟨δStar, hδ_norm, hδ_app⟩ := exists_fixed_point_approx_root hd_ge2 he_ge2 α hL_pos hsep hH0'
    (substX sNegN F) (substX_monic sNegN hFmon)
    (by rw [substX_natDegree_of_monic sNegN hFmon, hFdeg, hed]) hRes
  have hd_unit_poly : IsUnit (d : Polynomial k) := by
    rw [← map_natCast Polynomial.C d]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))).map Polynomial.C
  obtain ⟨G, hG_app⟩ := exists_approx_root d e (by omega) (by omega) hd_unit_poly F hFmon
    (by rw [hFdeg, hed])
  have hG_map_app : IsApproxRoot d e (substX sNegN F) (substX sNegN G) :=
    isApproxRoot_substX sNegN hG_app
  have hd_unit_L : IsUnit (d : LaurentSeries k) := by
    rw [← map_natCast (HahnSeries.C : k →+* LaurentSeries k) d]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))).map HahnSeries.C
  have hG_eq : substX sNegN G = H0Poly α + δStar :=
    approx_root_unique d e (by omega) hd_unit_L hG_map_app hδ_app
  obtain ⟨hH0_ψ, hδ_ψ_val⟩ := abhyankar_moh_eval_bound he_ge2 hζ_ne ψ ψ₀ m_h M α hα_def hψ₁_ord
    δStar hα_diff0 hsep hH0' hM_def hδ_norm
  refine ⟨G, hG_app.1, hG_app.2.1, ?_⟩
  rw [hG_eq, Polynomial.eval_add]
  have hadd := order_add_eq_left_of_valGe hH0_ψ.1 (by rw [hH0_ψ.2]; exact hδ_ψ_val)
  rw [hadd.2, hH0_ψ.2]
  exact hL_pos

private lemma abhyankar_moh_monic {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (p₁ q₁ : Polynomial k) (hp₁_mon : p₁.Monic) (hq₁_mon : q₁.Monic)
    (hn2 : 2 ≤ p₁.natDegree) (hm2 : 2 ≤ q₁.natDegree)
    (hndvd1 : ¬ p₁.natDegree ∣ q₁.natDegree) (hndvd2 : ¬ q₁.natDegree ∣ p₁.natDegree)
    (hX₁ : Polynomial.X ∈ Algebra.adjoin k ({p₁, q₁} : Set (Polynomial k))) : False := by
  obtain ⟨F, t, ζ, hζ, d, e, m_h, hFmon, hFdeg, hFmin, ht_ne, ht_ord, _, ht_p, hF_fac,
      hd_ge2, _, he_ge2, he_lt_n, hed, hmh_min, hmh_supp, hmh_ndvd, hmh_pos, hd_dvd_L,
      hdiff_e, hM_eq⟩ :=
    exists_last_char_data hp₁_mon hq₁_mon hn2 hm2 hndvd1 hndvd2 hX₁
  set n := p₁.natDegree
  have hn_pos : 0 < n := by omega
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero hn_pos.ne'
  let ψ : LaurentSeries k := Polynomial.aeval t q₁
  let ψ₀ : LaurentSeries k :=
    { coeff := fun j => if j < m_h then ψ.coeff j else 0
      isPWO_support' := by
        apply ψ.isPWO_support.mono
        intro j hj
        simp only [Function.mem_support, ne_eq] at hj ⊢
        split_ifs at hj with h
        · exact hj
        · exact absurd rfl hj }
  have hψ₀_coeff : ∀ j : ℤ, ψ₀.coeff j = if j < m_h then ψ.coeff j else 0 := fun _ => rfl
  have hψ₁_ord : ψ - ψ₀ ≠ 0 ∧ (ψ - ψ₀).order = m_h := by
    apply order_eq_of_valGe_and_ne
    · intro j hj; rw [HahnSeries.coeff_sub, hψ₀_coeff j, ite_eq_left hj, sub_self]
    · rw [HahnSeries.coeff_sub, hψ₀_coeff m_h, ite_eq_right (lt_irrefl m_h), sub_zero]
      exact hmh_supp
  let α : Fin e → LaurentSeries k := fun j => scaleSeries (ζ ^ (j : ℕ)) (pow_ne_zero _ hζ_ne) ψ₀
  let M : ℤ := ∑ j ∈ (Finset.univ : Finset (Fin e)).filter (fun j => j.1 ≠ 0),
    (ψ - scaleSeries (ζ ^ (j : ℕ)) (pow_ne_zero _ hζ_ne) ψ).order
  have hL_pos : 0 < M + m_h := by
    change 0 < (∑ j ∈ (Finset.univ : Finset (Fin e)).filter (fun j => j.1 ≠ 0),
      (ψ - scaleSeries (ζ ^ (j : ℕ)) (pow_ne_zero _ hζ_ne) ψ).order) + m_h
    rw [hM_eq]
    obtain ⟨q₀, hq₀⟩ := hd_dvd_L
    have : (m_h + 1 - (n : ℤ)) / (d : ℤ) = q₀ := by
      rw [hq₀, Int.mul_ediv_cancel_left _ (by omega : (d : ℤ) ≠ 0)]
    rw [this]; nlinarith
  let sNegN : LaurentSeries k := HahnSeries.single (-(n : ℤ)) 1
  obtain ⟨G, hG_mon, hG_deg, hG_ord_pos⟩ :=
    abhyankar_moh_core hd_ge2 he_ge2 he_lt_n hed hζ hζ_ne F hFmon hFdeg sNegN ψ ψ₀ m_h M α
      (fun _ => rfl) rfl hmh_min hmh_ndvd hψ₀_coeff hψ₁_ord hdiff_e hL_pos hF_fac
  have hG_poly_ne : evalB p₁ q₁ G ≠ 0 :=
    hFmin G hG_mon.ne_zero (hG_deg ▸ he_lt_n)
  have hG_ord_nonpos : ((substX sNegN G).eval ψ).order ≤ 0 := by
    rw [eval_substX]
    dsimp only [sNegN, ψ]
    rw [← ht_p, ← evalB_aeval_t]
    have h := order_aeval_poly ht_ne ht_ord (evalB p₁ q₁ G) hG_poly_ne
    rw [h.2]; omega
  omega

/-- **Abhyankar–Moh Theorem**: if `k[p, q] = k[t]` over an algebraically closed field of
characteristic `0`, and `deg p, deg q > 0`, then `deg p ∣ deg q` or `deg q ∣ deg p`. -/
theorem abhyankar_moh {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (p q : Polynomial k) (hp : 0 < p.natDegree) (hq : 0 < q.natDegree)
    (hX : Polynomial.X ∈ Algebra.adjoin k ({p, q} : Set (Polynomial k))) :
    p.natDegree ∣ q.natDegree ∨ q.natDegree ∣ p.natDegree := by
  classical
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hndvd1, hndvd2⟩
  have hn2 : 2 ≤ p.natDegree := by
    by_contra hlt; have : p.natDegree = 1 := by omega
    exact hndvd1 (by rw [this]; exact one_dvd _)
  have hm2 : 2 ≤ q.natDegree := by
    by_contra hlt; have : q.natDegree = 1 := by omega
    exact hndvd2 (by rw [this]; exact one_dvd _)
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have hq0 : q ≠ 0 := fun h => by simp [h] at hq
  let p₁ : Polynomial k := Polynomial.C p.leadingCoeff⁻¹ * p
  let q₁ : Polynomial k := Polynomial.C q.leadingCoeff⁻¹ * q
  have hp₁_mon : p₁.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp0)]
  have hq₁_mon : q₁.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq0)]
  have hp₁_deg : p₁.natDegree = p.natDegree :=
    Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0))
  have hq₁_deg : q₁.natDegree = q.natDegree :=
    Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq0))
  have hX₁ : Polynomial.X ∈ Algebra.adjoin k ({p₁, q₁} : Set (Polynomial k)) := by
    have hle : Algebra.adjoin k ({p, q} : Set (Polynomial k)) ≤
        Algebra.adjoin k ({p₁, q₁} : Set (Polynomial k)) := by
      rw [Algebra.adjoin_le_iff]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx
      · rw [hx]
        have heq : p = p.leadingCoeff • p₁ := by
          simp only [p₁, Algebra.smul_def, Polynomial.algebraMap_eq, ← mul_assoc, ← map_mul,
            mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp0), map_one, one_mul]
        rw [heq]
        exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) _
      · rw [hx]
        have heq : q = q.leadingCoeff • q₁ := by
          simp only [q₁, Algebra.smul_def, Polynomial.algebraMap_eq, ← mul_assoc, ← map_mul,
            mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq0), map_one, one_mul]
        rw [heq]
        exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) _
    exact hle hX
  exact abhyankar_moh_monic p₁ q₁ hp₁_mon hq₁_mon (hp₁_deg ▸ hn2) (hq₁_deg ▸ hm2)
    (by rwa [hp₁_deg, hq₁_deg]) (by rwa [hp₁_deg, hq₁_deg]) hX₁

end Conjectures.PlanarJacobian.RedLineCollisionBudgetAux
