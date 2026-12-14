import Mathlib
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleSingular

/-!
# Singular Series Uniform Positivity for Wooley (1992)

Proves Section 3b:
- Partial prime-power sum identity `∑_{l ≤ h} A(p^l, n) = M(p^h, n) / (p^h)^(m-1)`
- Hensel lifting lower bound on `M(p^h, n)` for `m = 4 * k` and `h ≥ henselGamma k p`
- Local factor reality and uniform positivity `χ_p(n).re ≥ p^(-γ(4k-1))`, `χ_p(n).im = 0`
- Finite Euler product convergence and uniform positivity of `singularSeries k (4 * k) n`
-/

namespace Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleAssembly

open scoped BigOperators
open MeasureTheory Finset

/-! ## Section 3b: Hensel Lifting, Local Factors, and Uniform Positivity of `S(n)` -/

/-- Number of solutions `x : Fin m → Fin q` to `∑ i, (x i)^k ≡ n [MOD q]`. -/
def solCount (k m q n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin m → Fin q)).filter
    (fun x => (∑ i : Fin m, (x i).val ^ k) ≡ n [MOD q])).card

/-- Scaling identity for complete exponential sums at prime powers:
`S(p^h, a * p^(h - l)) = p^(h - l) * S(p^l, a)`. -/
lemma completeSum_primePow_mul (k p h l a : ℕ) (hp : p.Prime) (hl : l ≤ h) :
    completeSum k (p ^ h) ((a * p ^ (h - l) : ℕ) : ℤ) =
      ((p ^ (h - l) : ℕ) : ℂ) * completeSum k (p ^ l) (a : ℤ) := by
  have hpl_pos : 0 < p ^ l := pow_pos hp.pos l
  have hph_eq : p ^ h = p ^ (h - l) * p ^ l := by
    rw [← pow_add, Nat.sub_add_cancel hl]
  unfold completeSum
  -- Biject range (p^h) with range (p^(h-l)) ×ˢ range (p^l) via (u, v) ↦ u * p^l + v
  have hsum_bij :
      (∑ r ∈ Finset.range (p ^ h),
          eAdd (((a * p ^ (h - l) : ℕ) : ℤ) * ((r ^ k : ℕ) : ℝ) / ((p ^ h : ℕ) : ℝ))) =
        ∑ uv ∈ Finset.range (p ^ (h - l)) ×ˢ Finset.range (p ^ l),
          eAdd ((a : ℝ) * (((uv.2) ^ k : ℕ) : ℝ) / ((p ^ l : ℕ) : ℝ)) := by
    refine Finset.sum_bij (fun r _ => (r / p ^ l, r % p ^ l)) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_range] at hr
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      refine ⟨?_, Nat.mod_lt r hpl_pos⟩
      rw [Nat.div_lt_iff_lt_mul hpl_pos, ← hph_eq]
      exact hr
    · intro r₁ _ r₂ _ hpair
      have h1 : r₁ / p ^ l = r₂ / p ^ l := congrArg Prod.fst hpair
      have h2 : r₁ % p ^ l = r₂ % p ^ l := congrArg Prod.snd hpair
      have hr1 := Nat.div_add_mod r₁ (p ^ l)
      have hr2 := Nat.div_add_mod r₂ (p ^ l)
      rw [← hr1, ← hr2, h1, h2]
    · intro uv huv
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at huv
      refine ⟨uv.1 * p ^ l + uv.2, ?_, ?_⟩
      · rw [Finset.mem_range, hph_eq]
        have : uv.1 * p ^ l + uv.2 < (uv.1 + 1) * p ^ l := by nlinarith
        have : (uv.1 + 1) * p ^ l ≤ p ^ (h - l) * p ^ l :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · ext
        · dsimp only
          rw [mul_comm, Nat.mul_add_div hpl_pos, Nat.div_eq_of_lt huv.2, Nat.add_zero]
        · dsimp only
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt huv.2]
    · intro r _
      have hpl_ne : ((p ^ l : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpl_pos.ne'
      have hpml_ne : ((p ^ (h - l) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hp.pos _).ne'
      have hdiv_simp :
          (((a * p ^ (h - l) : ℕ) : ℤ) : ℝ) * ((r ^ k : ℕ) : ℝ) / ((p ^ h : ℕ) : ℝ) =
            ((a : ℤ) * ((r ^ k : ℕ) : ℤ) : ℤ) / ((p ^ l : ℕ) : ℝ) := by
        rw [hph_eq]
        push_cast
        have h1 : (p : ℝ) ^ l ≠ 0 := by exact_mod_cast hpl_ne
        have h2 : (p : ℝ) ^ (h - l) ≠ 0 := by exact_mod_cast hpml_ne
        field_simp [h1, h2]
      rw [hdiv_simp]
      have hmod : ((a : ℤ) * ((r ^ k : ℕ) : ℤ)) ≡
          ((a : ℤ) * (((r % p ^ l) ^ k : ℕ) : ℤ)) [ZMOD ((p ^ l : ℕ) : ℤ)] := by
        have hr_mod : (r : ℤ) ≡ ((r % p ^ l : ℕ) : ℤ) [ZMOD ((p ^ l : ℕ) : ℤ)] := by
          exact_mod_cast (Nat.mod_modEq r (p ^ l)).symm
        have hpow_mod := hr_mod.pow k
        have := hpow_mod.mul_left (a : ℤ)
        simpa [Nat.cast_pow] using this
      have heq := eAdd_div_eq_of_modEq hpl_pos hmod
      simpa only [Int.cast_mul, Int.cast_natCast] using heq
  rw [hsum_bij, Finset.sum_product]
  dsimp only
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [Int.cast_natCast]

/-- Sum of `A(p^l, n)` for `0 ≤ l ≤ h` equals `solCount k m (p^h) n / (p^h)^(m-1)`. -/
theorem sum_singularTerm_primePow_eq_card {k m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime)
    (h n : ℕ) :
    (∑ l ∈ Finset.range (h + 1), singularTerm k m (p ^ l) n) =
      ((solCount k m (p ^ h) n : ℕ) : ℂ) / (((p ^ h : ℕ) : ℂ) ^ (m - 1)) := by
  set Q : ℕ := p ^ h
  have hQ_pos : 0 < Q := pow_pos hp.pos h
  have hQ_ne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ_pos.ne'
  -- Step 1: Rewrite ∑_{l ≤ h} A(p^l, n) as Q^(-m) * ∑_{b < Q} S(Q, b)^m * e(-b n / Q)
  have hstep1 :
      (∑ l ∈ Finset.range (h + 1), singularTerm k m (p ^ l) n) =
        ((Q : ℂ)⁻¹) ^ m *
          ∑ b ∈ Finset.range Q,
            completeSum k Q (b : ℤ) ^ m * eAdd (-(b : ℝ) * (n : ℝ) / (Q : ℝ)) := by
    -- Express LHS as a sigma sum over (l, a) with l ≤ h, a < p^l, coprime(a, p^l)
    have hlhs :
        (∑ l ∈ Finset.range (h + 1), singularTerm k m (p ^ l) n) =
          ∑ x ∈ (Finset.range (h + 1)).sigma
              (fun l => (Finset.range (p ^ l)).filter (fun a => Nat.Coprime a (p ^ l))),
            ((Q : ℂ)⁻¹) ^ m *
              (completeSum k Q (((x.2 * p ^ (h - x.1) : ℕ) : ℤ)) ^ m *
                eAdd (-((x.2 * p ^ (h - x.1) : ℕ) : ℝ) * (n : ℝ) / (Q : ℝ))) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl (fun l hl => ?_)
      rw [Finset.mem_range] at hl
      have hl_le : l ≤ h := by omega
      unfold singularTerm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      dsimp only
      rw [completeSum_primePow_mul k p h l a hp hl_le, mul_pow]
      have hQ_eq : (Q : ℂ) = ((p ^ (h - l) : ℕ) : ℂ) * ((p ^ l : ℕ) : ℂ) := by
        dsimp only [Q]; rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hl_le]
      have hpl_ne : ((p ^ l : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hp.pos l).ne'
      have hpml_ne : ((p ^ (h - l) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hp.pos (h - l)).ne'
      have hpow_cancel : ((Q : ℂ)⁻¹) ^ m * ((p ^ (h - l) : ℕ) : ℂ) ^ m = (((p ^ l : ℕ) : ℂ)⁻¹) ^ m := by
        rw [hQ_eq, mul_inv, mul_pow]
        have h1 : (((p ^ (h - l) : ℕ) : ℂ)⁻¹) ^ m * ((p ^ (h - l) : ℕ) : ℂ) ^ m = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hpml_ne, one_pow]
        calc
          (((p ^ (h - l) : ℕ) : ℂ)⁻¹) ^ m * (((p ^ l : ℕ) : ℂ)⁻¹) ^ m * ((p ^ (h - l) : ℕ) : ℂ) ^ m
              = ((((p ^ (h - l) : ℕ) : ℂ)⁻¹) ^ m * ((p ^ (h - l) : ℕ) : ℂ) ^ m) *
                  (((p ^ l : ℕ) : ℂ)⁻¹) ^ m := by ring
          _ = (((p ^ l : ℕ) : ℂ)⁻¹) ^ m := by rw [h1, one_mul]
      have he_eq : eAdd (-((a * p ^ (h - l) : ℕ) : ℝ) * (n : ℝ) / (Q : ℝ)) =
          eAdd (-(a : ℝ) * (n : ℝ) / ((p ^ l : ℕ) : ℝ)) := by
        congr 1
        have hQ_eqR : (Q : ℝ) = ((p ^ (h - l) : ℕ) : ℝ) * ((p ^ l : ℕ) : ℝ) := by
          dsimp only [Q]; rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hl_le]
        have hpl_neR : (p : ℝ) ^ l ≠ 0 := by
          exact_mod_cast (pow_pos hp.pos l).ne'
        have hpml_neR : (p : ℝ) ^ (h - l) ≠ 0 := by
          exact_mod_cast (pow_pos hp.pos (h - l)).ne'
        rw [hQ_eqR]; push_cast; field_simp [hpl_neR, hpml_neR]
      rw [he_eq]
      calc
        (((p ^ l : ℕ) : ℂ)⁻¹) ^ m * (completeSum k (p ^ l) (a : ℤ) ^ m * eAdd (-(a : ℝ) * (n : ℝ) / ((p ^ l : ℕ) : ℝ)))
            = (((Q : ℂ)⁻¹) ^ m * ((p ^ (h - l) : ℕ) : ℂ) ^ m) *
                (completeSum k (p ^ l) (a : ℤ) ^ m * eAdd (-(a : ℝ) * (n : ℝ) / ((p ^ l : ℕ) : ℝ))) := by
              rw [hpow_cancel]
        _ = ((Q : ℂ)⁻¹) ^ m * (((p ^ (h - l) : ℕ) : ℂ) ^ m * completeSum k (p ^ l) (a : ℤ) ^ m *
              eAdd (-(a : ℝ) * (n : ℝ) / ((p ^ l : ℕ) : ℝ))) := by ring
    rw [hlhs, ← Finset.mul_sum]
    congr 1
    -- Biject sigma set with range Q via (l, a) ↦ a * p^(h - l)
    refine Finset.sum_bij (fun x _ => x.2 * p ^ (h - x.1)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hx
      rw [Finset.mem_range]
      have hQ_eq : Q = p ^ x.1 * p ^ (h - x.1) := by
        dsimp only [Q]; rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hQ_eq]
      exact Nat.mul_lt_mul_of_pos_right hx.2.1 (pow_pos hp.pos _)
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
      -- First prove x₁.1 = x₂.1
      have hl_eq : x₁.1 = x₂.1 := by
        by_contra hne
        have hcase : ∀ (l₁ a₁ l₂ a₂ : ℕ), l₁ < l₂ → l₂ ≤ h →
            Nat.Coprime a₁ (p ^ l₁) → Nat.Coprime a₂ (p ^ l₂) →
            a₁ * p ^ (h - l₁) = a₂ * p ^ (h - l₂) → False := by
          intro l₁ a₁ l₂ a₂ hlt hl2 _ hcop2 hmul
          have hdvd1 : p ^ (h - l₂ + 1) ∣ a₁ * p ^ (h - l₁) := by
            refine dvd_mul_of_dvd_right ?_ a₁
            exact pow_dvd_pow p (by omega)
          rw [hmul] at hdvd1
          have hdvd2 : p ∣ a₂ := by
            have hpow : p ^ (h - l₂ + 1) = p * p ^ (h - l₂) := by rw [pow_succ']
            rw [hpow] at hdvd1
            exact (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos _)).mp hdvd1
          have hp_dvd_pl2 : p ∣ p ^ l₂ := dvd_pow_self p (by omega)
          have h1 : p ∣ Nat.gcd a₂ (p ^ l₂) := Nat.dvd_gcd hdvd2 hp_dvd_pl2
          rw [hcop2.gcd_eq_one] at h1
          exact hp.not_dvd_one h1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hcase x₁.1 x₁.2 x₂.1 x₂.2 hlt (by omega) hx₁.2.2 hx₂.2.2 heq
        · exact hcase x₂.1 x₂.2 x₁.1 x₁.2 hgt (by omega) hx₂.2.2 hx₁.2.2 heq.symm
      -- Now x₁.2 = x₂.2
      have ha_eq : x₁.2 = x₂.2 := by
        rw [hl_eq] at heq
        exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) heq
      cases x₁; cases x₂
      simp only at hl_eq ha_eq
      subst hl_eq; subst ha_eq; rfl
    · intro b hb
      rw [Finset.mem_range] at hb
      by_cases hb0 : b = 0
      · subst hb0
        refine ⟨⟨0, 0⟩, ?_, by simp⟩
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
        dsimp only
        exact ⟨by omega, by norm_num, by simp⟩
      · set v : ℕ := b.factorization p
        have hv_lt : v < h := by
          have hdvd : p ^ v ∣ b := Nat.ordProj_dvd b p
          have hle : p ^ v ≤ b := Nat.le_of_dvd (by omega) hdvd
          have hlt_Q : p ^ v < p ^ h := lt_of_le_of_lt hle hb
          by_contra hge
          push Not at hge
          exact not_le_of_gt hlt_Q (Nat.pow_le_pow_right hp.pos hge)
        set l : ℕ := h - v
        set a : ℕ := b / p ^ v
        have hdvd_pv : p ^ v ∣ b := Nat.ordProj_dvd b p
        have ha_mul : a * p ^ v = b := Nat.div_mul_cancel hdvd_pv
        have hhl : h - l = v := by omega
        have ha_lt : a < p ^ l := by
          have hQ_eq : Q = p ^ l * p ^ v := by
            dsimp only [Q]; rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hQ_eq, ← ha_mul] at hb
          exact Nat.lt_of_mul_lt_mul_right hb
        have hnot_p_dvd_a : ¬ p ∣ a := by
          intro hp_dvd
          have hdvd_next : p ^ (v + 1) ∣ b := by
            rw [← ha_mul, pow_succ']
            exact Nat.mul_dvd_mul_right hp_dvd (p ^ v)
          have hle_v : v + 1 ≤ b.factorization p :=
            (hp.pow_dvd_iff_le_factorization hb0).mp hdvd_next
          omega
        have hcop : Nat.Coprime a (p ^ l) :=
          ((hp.coprime_iff_not_dvd.mpr hnot_p_dvd_a).symm).pow_right l
        refine ⟨⟨l, a⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
          dsimp only
          exact ⟨by omega, ha_lt, hcop⟩
        · dsimp only
          rw [hhl, ha_mul]
    · intro _ _; rfl
  rw [hstep1]
  -- Step 2: Expand completeSum k Q b ^ m and swap sums
  have hexpand : ∀ b : ℕ,
      completeSum k Q (b : ℤ) ^ m * eAdd (-(b : ℝ) * (n : ℝ) / (Q : ℝ)) =
        ∑ x : Fin m → Fin Q,
          eAdd ((b : ℝ) * (((∑ i : Fin m, (x i).val ^ k : ℕ) : ℤ) - (n : ℤ) : ℤ) / (Q : ℝ)) := by
    intro b
    have hcomp_fin : completeSum k Q (b : ℤ) =
        ∑ r : Fin Q, eAdd ((b : ℝ) * ((r.val ^ k : ℕ) : ℝ) / (Q : ℝ)) := by
      unfold completeSum
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [Int.cast_natCast]
    rw [hcomp_fin]
    have hpow_prod :
        (∑ r : Fin Q, eAdd ((b : ℝ) * ((r.val ^ k : ℕ) : ℝ) / (Q : ℝ))) ^ m =
          ∏ _i : Fin m, ∑ r : Fin Q, eAdd ((b : ℝ) * ((r.val ^ k : ℕ) : ℝ) / (Q : ℝ)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow_prod, Fintype.prod_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hprod_eAdd :
        (∏ i : Fin m, eAdd ((b : ℝ) * (((x i).val ^ k : ℕ) : ℝ) / (Q : ℝ))) =
          eAdd (∑ i : Fin m, (b : ℝ) * (((x i).val ^ k : ℕ) : ℝ) / (Q : ℝ)) := by
      clear * -
      induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
      | empty => simp [eAdd_zero]
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ih, eAdd_add]
    rw [hprod_eAdd, ← eAdd_add]
    congr 1
    rw [← Finset.sum_div, ← Finset.mul_sum]
    push_cast
    ring
  have hswap :
      (∑ b ∈ Finset.range Q,
          completeSum k Q (b : ℤ) ^ m * eAdd (-(b : ℝ) * (n : ℝ) / (Q : ℝ))) =
        ∑ x : Fin m → Fin Q,
          ∑ b ∈ Finset.range Q,
            eAdd ((b : ℝ) * (((∑ i : Fin m, (x i).val ^ k : ℕ) : ℤ) - (n : ℤ) : ℤ) / (Q : ℝ)) := by
    trans (∑ b ∈ Finset.range Q, ∑ x : Fin m → Fin Q,
        eAdd ((b : ℝ) * (((∑ i : Fin m, (x i).val ^ k : ℕ) : ℤ) - (n : ℤ) : ℤ) / (Q : ℝ)))
    · refine Finset.sum_congr rfl (fun b _ => hexpand b)
    · exact Finset.sum_comm
  rw [hswap]
  -- Step 3: Evaluate inner orthogonality sum over b ∈ range Q
  have horth : ∀ x : Fin m → Fin Q,
      (∑ b ∈ Finset.range Q,
          eAdd ((b : ℝ) * (((∑ i : Fin m, (x i).val ^ k : ℕ) : ℤ) - (n : ℤ) : ℤ) / (Q : ℝ))) =
        if (∑ i : Fin m, (x i).val ^ k) ≡ n [MOD Q] then (Q : ℂ) else 0 := by
    intro x
    set d : ℤ := ((∑ i : Fin m, (x i).val ^ k : ℕ) : ℤ) - (n : ℤ)
    have hdiv_iff : ((Q : ℤ) ∣ d) ↔ ((∑ i : Fin m, (x i).val ^ k) ≡ n [MOD Q]) := by
      dsimp only [d]
      rw [← Int.modEq_iff_dvd, Int.modEq_comm]
      exact Int.natCast_modEq_iff
    by_cases hmod : (∑ i : Fin m, (x i).val ^ k) ≡ n [MOD Q]
    · simp only [hmod, ↓reduceIte]
      have hdvd : (Q : ℤ) ∣ d := hdiv_iff.mpr hmod
      obtain ⟨c, hc⟩ := hdvd
      have hterm : ∀ b ∈ Finset.range Q, eAdd ((b : ℝ) * (d : ℝ) / (Q : ℝ)) = 1 := by
        intro b _
        have hQ_neR : (Q : ℝ) ≠ 0 := by positivity
        have heq : (b : ℝ) * (d : ℝ) / (Q : ℝ) = ((b : ℤ) * c : ℤ) := by
          have hcR : (d : ℝ) = (Q : ℝ) * (c : ℝ) := by exact_mod_cast hc
          rw [hcR]; push_cast; field_simp [hQ_neR]
        rw [heq, eAdd_int]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    · simp only [hmod, ↓reduceIte]
      have hndvd : ¬ (Q : ℤ) ∣ d := fun h => hmod (hdiv_iff.mp h)
      have hzero := sum_eAdd_range_eq_zero hQ_pos hndvd
      convert hzero using 2 with b
      congr 1; ring
  have hsum_x :
      (∑ x : Fin m → Fin Q,
          ∑ b ∈ Finset.range Q,
            eAdd ((b : ℝ) * (((∑ i : Fin m, (x i).val ^ k : ℕ) : ℤ) - (n : ℤ) : ℤ) / (Q : ℝ))) =
        ((solCount k m Q n : ℕ) : ℂ) * (Q : ℂ) := by
    rw [Finset.sum_congr rfl (fun x _ => horth x)]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hsum_x]
  -- Step 4: Simplify Q^(-m) * (solCount * Q) = solCount / Q^(m-1)
  have hm_eq : m = (m - 1) + 1 := by omega
  have hm_pow : ((Q : ℂ)⁻¹) ^ m = ((Q : ℂ)⁻¹) ^ (m - 1) * (Q : ℂ)⁻¹ := by
    conv_lhs => rw [hm_eq, pow_succ]
  rw [hm_pow, div_eq_mul_inv, ← inv_pow]
  have hcancel : (Q : ℂ)⁻¹ * (Q : ℂ) = 1 := inv_mul_cancel₀ hQ_ne
  calc
    ((Q : ℂ)⁻¹) ^ (m - 1) * (Q : ℂ)⁻¹ * (((solCount k m Q n : ℕ) : ℂ) * (Q : ℂ))
        = ((solCount k m Q n : ℕ) : ℂ) * ((Q : ℂ)⁻¹) ^ (m - 1) * ((Q : ℂ)⁻¹ * (Q : ℂ)) := by ring
    _ = ((solCount k m Q n : ℕ) : ℂ) * ((Q : ℂ)⁻¹) ^ (m - 1) := by rw [hcancel, mul_one]

/-- Key binomial divisibility for Hensel lifting of `x^k`:
for `s ≥ henselGamma k p`, `τ = k.factorization p`, and `2 ≤ j ≤ k`,
`p^(s + 1) ∣ Nat.choose k j * (p^(s - τ))^j`. -/
lemma primePow_dvd_choose_mul_pow {k p s j : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hs : henselGamma k p ≤ s) (hj : 2 ≤ j) (hjk : j ≤ k) :
    p ^ (s + 1) ∣ Nat.choose k j * (p ^ (s - k.factorization p)) ^ j := by
  set τ : ℕ := k.factorization p
  have hτ_le_s : τ + 1 ≤ s := by
    unfold henselGamma at hs
    split_ifs at hs with hp2
    · subst hp2; omega
    · omega
  -- If choose k j = 0, trivial
  by_cases hch0 : Nat.choose k j = 0
  · simp [hch0]
  -- Use j * choose k j = k * choose (k - 1) (j - 1)
  have hident : j * Nat.choose k j = k * Nat.choose (k - 1) (j - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (k - 1) (j - 1)
    have hk1 : k - 1 + 1 = k := by omega
    have hj1 : j - 1 + 1 = j := by omega
    rw [hk1, hj1] at h1
    linarith
  have hprod_ne : Nat.choose k j * (p ^ (s - τ)) ^ j ≠ 0 := by
    exact mul_ne_zero hch0 (pow_ne_zero j (pow_ne_zero _ hp.pos.ne'))
  rw [hp.pow_dvd_iff_le_factorization hprod_ne]
  rw [Nat.factorization_mul hch0 (pow_ne_zero j (pow_ne_zero _ hp.pos.ne')),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    hp.factorization_pow, Finsupp.single_eq_same]
  -- Lower bound (choose k j).factorization p via hident
  have hval_ch : τ ≤ (Nat.choose k j).factorization p + j.factorization p := by
    have h1 : (j * Nat.choose k j).factorization p =
        (k * Nat.choose (k - 1) (j - 1)).factorization p := congrArg (fun m => m.factorization p) hident
    have hch1_ne : Nat.choose (k - 1) (j - 1) ≠ 0 := by
      have hpos : 0 < Nat.choose (k - 1) (j - 1) := Nat.choose_pos (by omega)
      omega
    rw [Nat.factorization_mul (by omega) hch0, Nat.factorization_mul (by omega) hch1_ne,
      Finsupp.add_apply, Finsupp.add_apply] at h1
    omega
  -- Upper bound j.factorization p
  have hvj_bound : j.factorization p + 1 ≤ (j - 1) * (s - τ) := by
    set v : ℕ := j.factorization p
    have hpv_le_j : p ^ v ≤ j := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd j p)
    by_cases hp2 : p = 2
    · subst hp2
      have hs2 : 2 ≤ s - τ := by unfold henselGamma at hs; simp only [↓reduceIte] at hs; omega
      have h2v : v ≤ j - 1 := by
        have hlt : v < 2 ^ v := Nat.lt_two_pow_self
        omega
      have hmul : 2 * (j - 1) ≤ (j - 1) * (s - τ) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left (j - 1) hs2
      by_cases hj2 : j = 2
      · subst hj2
        have hv1 : v = 1 := by
          dsimp only [v]
          simpa using Nat.Prime.factorization_self Nat.prime_two
        omega
      · omega
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hs1 : 1 ≤ s - τ := by omega
      have h3v : v + 2 ≤ j := by
        by_cases hj2 : j = 2
        · subst hj2
          have hv0 : v = 0 := by
            dsimp only [v]
            exact Nat.factorization_eq_zero_of_not_dvd (fun h => by
              have := Nat.le_of_dvd (by norm_num) h; omega)
          omega
        · -- For j ≥ 3, prove 3^(j - 1) > j, hence p^(j - 1) > j, hence v < j - 1
          have hpow_gt : ∀ n : ℕ, 3 ≤ n → n < 3 ^ (n - 1) := by
            intro n hn
            induction n with
            | zero => omega
            | succ m ih =>
              by_cases hm3 : m < 3
              · have hm2 : m = 2 := by omega
                subst hm2; norm_num
              · have ihm := ih (by omega)
                have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
                rw [hsub, pow_succ]
                nlinarith
          have hp_gt : j < p ^ (j - 1) :=
            lt_of_lt_of_le (hpow_gt j (by omega)) (Nat.pow_le_pow_left hp3 _)
          have hv_lt : v < j - 1 := by
            by_contra hge
            push Not at hge
            have hle : p ^ (j - 1) ≤ p ^ v := Nat.pow_le_pow_right hp.pos hge
            omega
          omega
      have hmul : j - 1 ≤ (j - 1) * (s - τ) := Nat.le_mul_of_pos_right (j - 1) hs1
      omega
  have hmul_split : j * (s - τ) = (s - τ) + (j - 1) * (s - τ) := by
    have : j = 1 + (j - 1) := by omega
    conv_lhs => rw [this, add_mul, one_mul]
  omega

/-- Single Hensel lifting step for `x^k ≡ target [MOD p^s]` when `¬ p ∣ x` and `s ≥ henselGamma k p`. -/
lemma hensel_lift_step {k p s : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hs : henselGamma k p ≤ s) (x₀ target : ℕ) (hx₀ : ¬ p ∣ x₀)
    (hmod : x₀ ^ k ≡ target [MOD p ^ s]) :
    ∃ t : ℕ, t < p ∧ (x₀ + t * p ^ (s - k.factorization p)) ^ k ≡ target [MOD p ^ (s + 1)] := by
  set τ : ℕ := k.factorization p
  have hτ_lt_s : τ < s := by
    unfold henselGamma at hs
    split_ifs at hs with hp2
    · subst hp2; omega
    · omega
  have hptau_dvd : p ^ τ ∣ k := Nat.ordProj_dvd k p
  set k' : ℕ := k / p ^ τ
  have hk_eq : k = k' * p ^ τ := (Nat.div_mul_cancel hptau_dvd).symm
  have hnot_p_k' : ¬ p ∣ k' := by
    intro hdvd
    have : p ^ (τ + 1) ∣ k := by
      rw [hk_eq, pow_succ']
      exact Nat.mul_dvd_mul_right hdvd (p ^ τ)
    have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp this
    omega
  -- Write target - x₀^k = c * p^s in ℤ
  have hZ : (x₀ : ℤ) ^ k ≡ (target : ℤ) [ZMOD ((p ^ s : ℕ) : ℤ)] := by exact_mod_cast hmod
  rw [Int.modEq_iff_dvd] at hZ
  obtain ⟨c, hc⟩ := hZ
  -- Since ¬ p ∣ k' * x₀^(k-1), k' * x₀^(k-1) is invertible mod p
  have hcop : Nat.Coprime (k' * x₀ ^ (k - 1)) p := by
    have h1 : Nat.Coprime k' p := (hp.coprime_iff_not_dvd.mpr hnot_p_k').symm
    have h2 : Nat.Coprime (x₀ ^ (k - 1)) p := ((hp.coprime_iff_not_dvd.mpr hx₀).symm).pow_left (k - 1)
    exact h1.mul_left h2
  have : NeZero p := ⟨hp.pos.ne'⟩
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime (k' * x₀ ^ (k - 1)) hcop
  let tZ : ZMod p := ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * (c : ZMod p)
  refine ⟨tZ.val, ZMod.val_lt tZ, ?_⟩
  -- Expand (x₀ + t * p^(s - τ))^k modulo p^(s + 1)
  set t : ℕ := tZ.val
  have ht_congr : (k' : ℤ) * (x₀ : ℤ) ^ (k - 1) * (t : ℤ) ≡ c [ZMOD (p : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    have htval : (t : ZMod p) = tZ := ZMod.natCast_zmod_val tZ
    rw [htval]
    have hu : ((k' : ZMod p) * (x₀ : ZMod p) ^ (k - 1)) = (u : ZMod p) := by
      simp [u]
    rw [hu]
    dsimp only [tZ]
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  -- Use binomial expansion in ℕ
  have hbinom : (x₀ + t * p ^ (s - τ)) ^ k =
      ∑ j ∈ Finset.range (k + 1), (t * p ^ (s - τ)) ^ j * x₀ ^ (k - j) * Nat.choose k j := by
    rw [add_comm, add_pow]
    simp only [Nat.cast_id]
  have h0 : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have h1 : 1 ∈ (Finset.range (k + 1)).erase 0 := by
    rw [Finset.mem_erase, Finset.mem_range]; omega
  rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1] at hbinom
  have htail_dvd : p ^ (s + 1) ∣
      ∑ j ∈ ((Finset.range (k + 1)).erase 0).erase 1,
        (t * p ^ (s - τ)) ^ j * x₀ ^ (k - j) * Nat.choose k j := by
    refine Finset.dvd_sum (fun j hj => ?_)
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at hj
    have hdvd := primePow_dvd_choose_mul_pow (j := j) hk hp hs (by omega) (by omega)
    have hrearr : (t * p ^ (s - τ)) ^ j * x₀ ^ (k - j) * Nat.choose k j =
        (Nat.choose k j * (p ^ (s - τ)) ^ j) * (t ^ j * x₀ ^ (k - j)) := by
      rw [mul_pow]; ring
    rw [hrearr]
    exact dvd_mul_of_dvd_left hdvd _
  -- Show the j=0 and j=1 terms match target mod p^(s + 1)
  have hterm0 : (t * p ^ (s - τ)) ^ 0 * x₀ ^ (k - 0) * Nat.choose k 0 = x₀ ^ k := by simp
  have hterm1 : (t * p ^ (s - τ)) ^ 1 * x₀ ^ (k - 1) * Nat.choose k 1 =
      (k' * x₀ ^ (k - 1) * t) * p ^ s := by
    simp only [pow_one, Nat.choose_one_right]
    have hps : p ^ τ * p ^ (s - τ) = p ^ s := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    calc
      t * p ^ (s - τ) * x₀ ^ (k - 1) * k
          = t * p ^ (s - τ) * x₀ ^ (k - 1) * (k' * p ^ τ) := by rw [hk_eq]
      _ = (k' * x₀ ^ (k - 1) * t) * (p ^ τ * p ^ (s - τ)) := by ring
      _ = (k' * x₀ ^ (k - 1) * t) * p ^ s := by rw [hps]
  rw [hterm0, hterm1] at hbinom
  set tailN : ℕ := ∑ j ∈ ((Finset.range (k + 1)).erase 0).erase 1,
    (t * p ^ (s - τ)) ^ j * x₀ ^ (k - j) * Nat.choose k j
  rw [← Int.natCast_modEq_iff, hbinom]
  have htailZ : ((p ^ (s + 1) : ℕ) : ℤ) ∣ (tailN : ℤ) := Int.ofNat_dvd.mpr htail_dvd
  have hdiff_dvd : ((p ^ (s + 1) : ℕ) : ℤ) ∣
      ((target : ℤ) - ((x₀ : ℤ) ^ k + (k' : ℤ) * (x₀ : ℤ) ^ (k - 1) * (t : ℤ) * ((p ^ s : ℕ) : ℤ))) := by
    have h1 : (target : ℤ) - ((x₀ : ℤ) ^ k + (k' : ℤ) * (x₀ : ℤ) ^ (k - 1) * (t : ℤ) * ((p ^ s : ℕ) : ℤ)) =
        (c - (k' : ℤ) * (x₀ : ℤ) ^ (k - 1) * (t : ℤ)) * ((p ^ s : ℕ) : ℤ) := by
      linarith
    rw [h1]
    rw [Int.modEq_iff_dvd] at ht_congr
    have hpow_eq : ((p ^ (s + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ s : ℕ) : ℤ) := by
      push_cast; rw [pow_succ']
    rw [hpow_eq]
    exact mul_dvd_mul_right ht_congr _
  rw [Int.modEq_iff_dvd]
  have hcast_lhs : (((x₀ ^ k + (k' * x₀ ^ (k - 1) * t * p ^ s + tailN) : ℕ) : ℤ)) =
      (x₀ : ℤ) ^ k + ((k' : ℤ) * (x₀ : ℤ) ^ (k - 1) * (t : ℤ) * ((p ^ s : ℕ) : ℤ) + (tailN : ℤ)) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  rw [hcast_lhs]
  have hsplit : (target : ℤ) - ((x₀ : ℤ) ^ k + ((k' : ℤ) * (x₀ : ℤ) ^ (k - 1) * (t : ℤ) * ((p ^ s : ℕ) : ℤ) + (tailN : ℤ))) =
      ((target : ℤ) - ((x₀ : ℤ) ^ k + (k' : ℤ) * (x₀ : ℤ) ^ (k - 1) * (t : ℤ) * ((p ^ s : ℕ) : ℤ))) - (tailN : ℤ) := by ring
  rw [hsplit]
  exact dvd_sub hdiff_dvd htailZ

/-- Iterated Hensel lifting: for any `d : ℕ`, a non-singular solution mod `p^γ` lifts to mod `p^(γ + d)`. -/
lemma hensel_lift_iter {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (x₀ target : ℕ) (hx₀ : ¬ p ∣ x₀)
    (hmod : x₀ ^ k ≡ target [MOD p ^ (henselGamma k p)]) :
    ∀ d : ℕ, ∃ x : ℕ, x < p ^ (henselGamma k p + d) ∧ ¬ p ∣ x ∧
      x ^ k ≡ target [MOD p ^ (henselGamma k p + d)] := by
  intro d
  induction d with
  | zero =>
    refine ⟨x₀ % p ^ (henselGamma k p), Nat.mod_lt _ (pow_pos hp.pos _), ?_, ?_⟩
    · intro hdvd
      have hγ_pos : 1 ≤ henselGamma k p := by unfold henselGamma; split_ifs <;> omega
      have hmod_p : x₀ % p ^ (henselGamma k p) ≡ x₀ [MOD p] :=
        (Nat.mod_modEq x₀ (p ^ (henselGamma k p))).of_dvd (dvd_pow_self p (by omega))
      exact hx₀ ((Nat.ModEq.dvd_iff hmod_p dvd_rfl).mp hdvd)
    · exact ((Nat.mod_modEq x₀ _).pow k).trans hmod
  | succ d ih =>
    obtain ⟨x, _, hnx, hx_mod⟩ := ih
    obtain ⟨t, _, ht_mod⟩ := hensel_lift_step hk hp (by omega : henselGamma k p ≤ henselGamma k p + d)
      x target hnx hx_mod
    set x' : ℕ := x + t * p ^ (henselGamma k p + d - k.factorization p)
    have hpow_ge1 : 1 ≤ henselGamma k p + d - k.factorization p := by
      unfold henselGamma
      split_ifs with hp2
      · subst hp2; omega
      · omega
    have hnx' : ¬ p ∣ x' := by
      intro hdvd
      have hdvd_t : p ∣ t * p ^ (henselGamma k p + d - k.factorization p) :=
        dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) t
      exact hnx ((Nat.dvd_add_left hdvd_t).mp hdvd)
    have hγ_pos : 1 ≤ henselGamma k p + (d + 1) := by unfold henselGamma; split_ifs <;> omega
    refine ⟨x' % p ^ (henselGamma k p + (d + 1)), Nat.mod_lt _ (pow_pos hp.pos _), ?_, ?_⟩
    · intro hdvd
      have hmod_p : x' % p ^ (henselGamma k p + (d + 1)) ≡ x' [MOD p] :=
        (Nat.mod_modEq x' _).of_dvd (dvd_pow_self p (by omega))
      exact hnx' ((Nat.ModEq.dvd_iff hmod_p dvd_rfl).mp hdvd)
    · have heq_exp : henselGamma k p + d + 1 = henselGamma k p + (d + 1) := by omega
      rw [heq_exp] at ht_mod
      exact ((Nat.mod_modEq x' _).pow k).trans ht_mod

/-- Lower bound on `solCount k (4 * k) (p ^ h) n` for `h ≥ henselGamma k p`. -/
theorem solCount_primePow_ge {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    {h : ℕ} (hh : henselGamma k p ≤ h) (n : ℕ) :
    (p ^ (h - henselGamma k p)) ^ (4 * k - 1) ≤ solCount k (4 * k) (p ^ h) n := by
  set γ : ℕ := henselGamma k p
  set d : ℕ := h - γ
  have hγd : γ + d = h := by omega
  obtain ⟨x₀, hx₀0, hsum₀⟩ := exists_nonsingular_sol_mod_primePow hk hp n
  -- For each y : Fin (4 * k - 1) → Fin (p ^ d), lift to a solution mod p^h
  have hlift : ∀ y : Fin (4 * k - 1) → Fin (p ^ d),
      ∃ z : Fin (4 * k) → Fin (p ^ h),
        (∑ i : Fin (4 * k), (z i).val ^ k) ≡ n [MOD p ^ h] ∧
        ∀ j : Fin (4 * k - 1),
          (z ⟨j.val + 1, by omega⟩).val = (x₀ ⟨j.val + 1, by omega⟩ % p ^ γ) + (y j).val * p ^ γ := by
    intro y
    -- Define the lifted coordinates for i ≥ 1
    let w : Fin (4 * k - 1) → ℕ := fun j =>
      (x₀ ⟨j.val + 1, by omega⟩ % p ^ γ) + (y j).val * p ^ γ
    have hw_lt : ∀ j : Fin (4 * k - 1), w j < p ^ h := by
      intro j
      have h1 : x₀ ⟨j.val + 1, by omega⟩ % p ^ γ < p ^ γ := Nat.mod_lt _ (pow_pos hp.pos γ)
      have h2 : (y j).val + 1 ≤ p ^ d := (y j).isLt
      have h3 : p ^ d * p ^ γ = p ^ h := by rw [mul_comm, ← pow_add, hγd]
      have h4 : ((y j).val + 1) * p ^ γ ≤ p ^ d * p ^ γ := Nat.mul_le_mul_right _ h2
      dsimp only [w]
      nlinarith
    have hw_mod : ∀ j : Fin (4 * k - 1), w j ≡ x₀ ⟨j.val + 1, by omega⟩ [MOD p ^ γ] := by
      intro j
      dsimp only [w]
      have h1 : (x₀ ⟨j.val + 1, by omega⟩ % p ^ γ) + (y j).val * p ^ γ ≡
          x₀ ⟨j.val + 1, by omega⟩ % p ^ γ [MOD p ^ γ] := by
        simp [Nat.ModEq, Nat.add_mul_mod_self_right]
      exact h1.trans (Nat.mod_modEq _ _)
    -- Choose target ≡ n - ∑_{j} (w j)^k [MOD p^h]
    set S_tail : ℕ := ∑ j : Fin (4 * k - 1), (w j) ^ k
    -- Pick a natural number target ≥ 0 with S_tail + target ≡ n [MOD p^h]
    set target : ℕ := (n + p ^ h * (S_tail + 1) - S_tail) % p ^ h
    have htarget_add : target + S_tail ≡ n [MOD p ^ h] := by
      have hge : S_tail ≤ n + p ^ h * (S_tail + 1) := by
        have hph1 : 1 ≤ p ^ h := Nat.one_le_pow h p hp.pos
        nlinarith
      have h1 : target + S_tail ≡ (n + p ^ h * (S_tail + 1) - S_tail) + S_tail [MOD p ^ h] :=
        (Nat.mod_modEq _ _).add_right S_tail
      rw [Nat.sub_add_cancel hge] at h1
      have h2 : n + p ^ h * (S_tail + 1) ≡ n [MOD p ^ h] := by
        simp [Nat.ModEq, Nat.add_mul_mod_self_left]
      exact h1.trans h2
    -- Check x₀ 0 ^ k ≡ target [MOD p^γ]
    have hx0_mod : (x₀ ⟨0, by omega⟩) ^ k ≡ target [MOD p ^ γ] := by
      have hsum_split : (∑ i : Fin (4 * k), (x₀ i) ^ k) =
          (x₀ ⟨0, by omega⟩) ^ k + ∑ j : Fin (4 * k - 1), (x₀ ⟨j.val + 1, by omega⟩) ^ k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (4 * k)))]
        congr 1
        refine Finset.sum_bij (fun i hi => ⟨i.val - 1, by
            have hne : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hi).1
            have : i.val ≠ 0 := fun h0 => hne (Fin.ext h0)
            omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ hi₁ i₂ hi₂ h
          have h1 : i₁.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hi₁).1 (Fin.ext h0)
          have h2 : i₂.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hi₂).1 (Fin.ext h0)
          have hv : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro j _
          refine ⟨⟨j.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h0 => by
            have := congrArg Fin.val h0; simp at this, Finset.mem_univ _⟩, Fin.ext (by simp)⟩
        · intro i hi
          have h1 : i.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0)
          congr 2; ext; dsimp only; omega
      have htail_mod : S_tail ≡ ∑ j : Fin (4 * k - 1), (x₀ ⟨j.val + 1, by omega⟩) ^ k [MOD p ^ γ] := by
        dsimp only [S_tail]
        clear * - hw_mod
        induction (Finset.univ : Finset (Fin (4 * k - 1))) using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          exact ((hw_mod a).pow k).add ih
      have htarget_γ : target + S_tail ≡ n [MOD p ^ γ] :=
        htarget_add.of_dvd (pow_dvd_pow p hh)
      have hZ1 : ((x₀ ⟨0, by omega⟩) ^ k : ℤ) + ((S_tail : ℕ) : ℤ) ≡ (n : ℤ) [ZMOD ((p ^ γ : ℕ) : ℤ)] := by
        have h1 : (x₀ ⟨0, by omega⟩) ^ k + S_tail ≡
            (x₀ ⟨0, by omega⟩) ^ k + ∑ j : Fin (4 * k - 1), (x₀ ⟨j.val + 1, by omega⟩) ^ k [MOD p ^ γ] :=
          htail_mod.add_left _
        rw [← hsum_split] at h1
        exact_mod_cast h1.trans hsum₀
      have hZ2 : (target : ℤ) + ((S_tail : ℕ) : ℤ) ≡ (n : ℤ) [ZMOD ((p ^ γ : ℕ) : ℤ)] := by
        exact_mod_cast htarget_γ
      have hZ3 : ((x₀ ⟨0, by omega⟩) ^ k : ℤ) ≡ (target : ℤ) [ZMOD ((p ^ γ : ℕ) : ℤ)] :=
        Int.ModEq.add_right_cancel' ((S_tail : ℕ) : ℤ) (hZ1.trans hZ2.symm)
      exact_mod_cast hZ3
    obtain ⟨x_lift, hx_lt, _, hx_mod⟩ := hensel_lift_iter hk hp (x₀ ⟨0, by omega⟩) target hx₀0 hx0_mod d
    rw [hγd] at hx_lt hx_mod
    let z : Fin (4 * k) → Fin (p ^ h) := fun i =>
      if hi : i.val = 0 then ⟨x_lift, hx_lt⟩
      else ⟨w ⟨i.val - 1, by omega⟩, hw_lt ⟨i.val - 1, by omega⟩⟩
    refine ⟨z, ?_, ?_⟩
    · have hz_sum : (∑ i : Fin (4 * k), (z i).val ^ k) = x_lift ^ k + S_tail := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (4 * k)))]
        have hz0 : (z ⟨0, by omega⟩).val = x_lift := by simp [z]
        rw [hz0]
        congr 1
        dsimp only [S_tail]
        refine Finset.sum_bij (fun i hi => ⟨i.val - 1, by
            have hne : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hi).1
            have : i.val ≠ 0 := fun h0 => hne (Fin.ext h0)
            omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ hi₁ i₂ hi₂ h
          have h1 : i₁.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hi₁).1 (Fin.ext h0)
          have h2 : i₂.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hi₂).1 (Fin.ext h0)
          have hv : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro j _
          refine ⟨⟨j.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h0 => by
            have := congrArg Fin.val h0; simp at this, Finset.mem_univ _⟩, Fin.ext (by simp)⟩
        · intro i hi
          have h1 : i.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0)
          simp only [z, h1, ↓reduceDIte]
      rw [hz_sum]
      exact (hx_mod.add_right S_tail).trans htarget_add
    · intro j
      simp only [z, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      rfl
  -- Choose a witness map f : (Fin (4 * k - 1) → Fin (p ^ d)) → (Fin (4 * k) → Fin (p ^ h))
  choose f hf_sol hf_coord using hlift
  have hf_inj : Function.Injective f := by
    intro y₁ y₂ hEq
    funext j
    have h1 := hf_coord y₁ j
    have h2 := hf_coord y₂ j
    rw [hEq] at h1
    have h3 : (y₁ j).val * p ^ γ = (y₂ j).val * p ^ γ := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos γ) h3)
  have hsub : Finset.univ.image f ⊆
      (Finset.univ : Finset (Fin (4 * k) → Fin (p ^ h))).filter
        (fun x => (∑ i : Fin (4 * k), (x i).val ^ k) ≡ n [MOD p ^ h]) := by
    intro z hz
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_sol y⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
  exact hcard

/-- Local factor `χ_p(n)` is real and uniformly bounded below by `p^(-γ * (4k - 1))`. -/
theorem localFactor_re_ge_and_im_eq_zero {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) (n : ℕ) :
    1 / ((p : ℝ) ^ (henselGamma k p * (4 * k - 1))) ≤ (localFactor k (4 * k) p n).re ∧
      (localFactor k (4 * k) p n).im = 0 := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_singularTerm_le hk
  have hsum_p : Summable (fun l : ℕ => singularTerm k (4 * k) (p ^ l) n) := by
    refine Summable.of_norm_bounded (g := fun l : ℕ => C * (((p : ℝ) ^ 2)⁻¹) ^ l) ?_ ?_
    · have hlt : ((p : ℝ) ^ 2)⁻¹ < 1 := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        rw [inv_lt_one_iff₀]; right; nlinarith
      exact (summable_geometric_of_lt_one (by positivity) hlt).mul_left C
    · intro l
      have h1 := hC (p ^ l) (Nat.one_le_pow l p hp.pos) n
      calc
        ‖singularTerm k (4 * k) (p ^ l) n‖ ≤ C / (((p ^ l : ℕ) : ℝ) ^ 2) := h1
        _ = C * (((p : ℝ) ^ 2)⁻¹) ^ l := by
          push_cast; rw [inv_pow, ← pow_mul, ← pow_mul, mul_comm l 2, div_eq_mul_inv]
  have htend : Filter.Tendsto (fun h : ℕ => ∑ l ∈ Finset.range (h + 1), singularTerm k (4 * k) (p ^ l) n)
      Filter.atTop (nhds (localFactor k (4 * k) p n)) := by
    have h0 := hsum_p.hasSum.tendsto_sum_nat
    exact h0.comp (Filter.tendsto_add_atTop_nat 1)
  have htend_re : Filter.Tendsto (fun h : ℕ => (∑ l ∈ Finset.range (h + 1), singularTerm k (4 * k) (p ^ l) n).re)
      Filter.atTop (nhds (localFactor k (4 * k) p n).re) :=
    (Complex.continuous_re.tendsto _).comp htend
  have htend_im : Filter.Tendsto (fun h : ℕ => (∑ l ∈ Finset.range (h + 1), singularTerm k (4 * k) (p ^ l) n).im)
      Filter.atTop (nhds (localFactor k (4 * k) p n).im) :=
    (Complex.continuous_im.tendsto _).comp htend
  refine ⟨?_, ?_⟩
  · refine ge_of_tendsto htend_re ?_
    filter_upwards [Filter.eventually_ge_atTop (henselGamma k p)] with h hh
    rw [sum_singularTerm_primePow_eq_card (by omega) hp h n]
    have hre_div : (((solCount k (4 * k) (p ^ h) n : ℕ) : ℂ) / (((p ^ h : ℕ) : ℂ) ^ (4 * k - 1))).re =
        ((solCount k (4 * k) (p ^ h) n : ℕ) : ℝ) / (((p ^ h : ℕ) : ℝ) ^ (4 * k - 1)) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
        ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hre_div]
    have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hcnt : ((p ^ (h - henselGamma k p)) ^ (4 * k - 1) : ℝ) ≤
        ((solCount k (4 * k) (p ^ h) n : ℕ) : ℝ) := by
      exact_mod_cast solCount_primePow_ge hk hp hh n
    have hden_pos : (0 : ℝ) < (((p ^ h : ℕ) : ℝ) ^ (4 * k - 1)) := by
      push_cast; positivity
    have hstep : 1 / ((p : ℝ) ^ (henselGamma k p * (4 * k - 1))) =
        ((p ^ (h - henselGamma k p)) ^ (4 * k - 1) : ℝ) / (((p ^ h : ℕ) : ℝ) ^ (4 * k - 1)) := by
      push_cast
      rw [← pow_mul, ← pow_mul]
      have hadd : henselGamma k p * (4 * k - 1) + (h - henselGamma k p) * (4 * k - 1) =
          h * (4 * k - 1) := by
        rw [← add_mul, Nat.add_sub_of_le hh]
      rw [← hadd, pow_add]
      have hp1 : (p : ℝ) ^ (henselGamma k p * (4 * k - 1)) ≠ 0 := by positivity
      have hp2 : (p : ℝ) ^ ((h - henselGamma k p) * (4 * k - 1)) ≠ 0 := by positivity
      field_simp [hp1, hp2]
    rw [hstep]
    exact div_le_div_of_nonneg_right hcnt hden_pos.le
  · refine tendsto_nhds_unique htend_im ?_
    have hzero : ∀ h : ℕ, (∑ l ∈ Finset.range (h + 1), singularTerm k (4 * k) (p ^ l) n).im = 0 := by
      intro h
      rw [sum_singularTerm_primePow_eq_card (by omega) hp h n]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
        ← Complex.ofReal_div, Complex.ofReal_im]
    simp_rw [hzero]
    exact tendsto_const_nhds

/-- Tail bound on `localFactor k (4 * k) p n - 1`: `‖χ_p(n) - 1‖ ≤ 2 * C / p^2`. -/
lemma norm_localFactor_sub_one_le {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ), p.Prime → ∀ (n : ℕ),
      ‖localFactor k (4 * k) p n - 1‖ ≤ 2 * C / ((p : ℝ) ^ 2) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_singularTerm_le hk
  refine ⟨C, hC_pos, fun p hp n => ?_⟩
  have hsum_p : Summable (fun l : ℕ => singularTerm k (4 * k) (p ^ l) n) := by
    refine Summable.of_norm_bounded (g := fun l : ℕ => C * (((p : ℝ) ^ 2)⁻¹) ^ l) ?_ ?_
    · have hlt : ((p : ℝ) ^ 2)⁻¹ < 1 := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        rw [inv_lt_one_iff₀]; right; nlinarith
      exact (summable_geometric_of_lt_one (by positivity) hlt).mul_left C
    · intro l
      have h1 := hC (p ^ l) (Nat.one_le_pow l p hp.pos) n
      calc
        ‖singularTerm k (4 * k) (p ^ l) n‖ ≤ C / (((p ^ l : ℕ) : ℝ) ^ 2) := h1
        _ = C * (((p : ℝ) ^ 2)⁻¹) ^ l := by
          push_cast; rw [inv_pow, ← pow_mul, ← pow_mul, mul_comm l 2, div_eq_mul_inv]
  have hsplit : localFactor k (4 * k) p n - 1 =
      ∑' l : ℕ, singularTerm k (4 * k) (p ^ (l + 1)) n := by
    unfold localFactor
    rw [hsum_p.tsum_eq_zero_add]
    simp [singularTerm_one]
  rw [hsplit]
  have hsum_shift : Summable (fun l : ℕ => singularTerm k (4 * k) (p ^ (l + 1)) n) :=
    hsum_p.comp_injective (fun _ _ h => Nat.succ.inj h)
  have hlt : ((p : ℝ) ^ 2)⁻¹ < 1 := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    rw [inv_lt_one_iff₀]; right; nlinarith
  have hgeom : Summable (fun l : ℕ => (C / ((p : ℝ) ^ 2)) * (((p : ℝ) ^ 2)⁻¹) ^ l) :=
    (summable_geometric_of_lt_one (by positivity) hlt).mul_left _
  have hbound : ‖∑' l : ℕ, singularTerm k (4 * k) (p ^ (l + 1)) n‖ ≤
      ∑' l : ℕ, (C / ((p : ℝ) ^ 2)) * (((p : ℝ) ^ 2)⁻¹) ^ l := by
    calc
      ‖∑' l : ℕ, singularTerm k (4 * k) (p ^ (l + 1)) n‖
          ≤ ∑' l : ℕ, ‖singularTerm k (4 * k) (p ^ (l + 1)) n‖ := norm_tsum_le_tsum_norm hsum_shift.norm
      _ ≤ ∑' l : ℕ, (C / ((p : ℝ) ^ 2)) * (((p : ℝ) ^ 2)⁻¹) ^ l := by
        refine hsum_shift.norm.tsum_le_tsum (fun l => ?_) hgeom
        have h1 := hC (p ^ (l + 1)) (Nat.one_le_pow (l + 1) p hp.pos) n
        calc
          ‖singularTerm k (4 * k) (p ^ (l + 1)) n‖ ≤ C / (((p ^ (l + 1) : ℕ) : ℝ) ^ 2) := h1
          _ = (C / ((p : ℝ) ^ 2)) * (((p : ℝ) ^ 2)⁻¹) ^ l := by
            push_cast
            have hpow : ((p : ℝ) ^ (l + 1)) ^ 2 = (p : ℝ) ^ 2 * ((p : ℝ) ^ 2) ^ l := by
              rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
            rw [hpow, inv_pow]
            field_simp
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt] at hbound
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hinv_le : (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹ ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ 1 - ((p : ℝ) ^ 2)⁻¹ := by
      have h4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      have : ((p : ℝ) ^ 2)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4
      linarith
    have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1
    norm_num at h2
    exact h2
  calc
    ‖∑' l : ℕ, singularTerm k (4 * k) (p ^ (l + 1)) n‖
        ≤ C / (p : ℝ) ^ 2 * (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹ := hbound
    _ ≤ C / (p : ℝ) ^ 2 * 2 := mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = 2 * C / (p : ℝ) ^ 2 := by ring

/-- Elementary Weierstrass inequality: `1 - ∑_{i ∈ s} a i ≤ ∏_{i ∈ s} (1 - a i)` when `0 ≤ a i ≤ 1`. -/
lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    have hx0 : 0 ≤ a x := h0 x (Finset.mem_cons_self x s)
    have hx1 : a x ≤ 1 := h1 x (Finset.mem_cons_self x s)
    have ih' := ih (fun i hi => h0 i (Finset.mem_cons_of_mem hi))
      (fun i hi => h1 i (Finset.mem_cons_of_mem hi))
    have hstep : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left ih' (by linarith)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg (fun i hi => h0 i (Finset.mem_cons_of_mem hi))
    nlinarith

/-- Product monotonicity helper for nonnegative real functions on a Finset. -/
lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hfa : 0 ≤ f a := hf a (Finset.mem_cons_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_cons_self a s)
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_cons_of_mem hi))
    have ih' := ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
      (fun i hi => hfg i (Finset.mem_cons_of_mem hi))
    exact mul_le_mul hfga ih' hprod_nonneg (le_trans hfa hfga)

/-- Predicate: `q ≥ 1` and every prime factor of `q` belongs to the finite set `S`. -/
def isSupportedOn (S : Finset ℕ) (q : ℕ) : Prop :=
  1 ≤ q ∧ ∀ p : ℕ, p.Prime → p ∣ q → p ∈ S

noncomputable instance (S : Finset ℕ) (q : ℕ) : Decidable (isSupportedOn S q) :=
  Classical.propDecidable _

/-- Finite Euler product expansion: for any finite set `S` of primes,
`∏_{p ∈ S} localFactor k (4 * k) p n = ∑'_{q : isSupportedOn S q} singularTerm k (4 * k) q n`. -/
lemma prod_localFactor_eq_tsum_supported {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, localFactor k (4 * k) p n) =
      ∑' q : ℕ, if isSupportedOn S q then singularTerm k (4 * k) q n else 0 := by
  induction S using Finset.cons_induction with
  | empty =>
    rw [Finset.prod_empty]
    have hEq : (fun q : ℕ => if isSupportedOn ∅ q then singularTerm k (4 * k) q n else 0) =
        fun q : ℕ => if q = 1 then singularTerm k (4 * k) 1 n else 0 := by
      funext q
      by_cases hq1 : q = 1
      · subst hq1
        have hsup : isSupportedOn ∅ 1 := ⟨le_rfl, fun p hp hdvd => absurd hdvd hp.not_dvd_one⟩
        simp [hsup]
      · have hnsup : ¬ isSupportedOn ∅ q := by
          intro ⟨hq_pos, hfac⟩
          have hq2 : 2 ≤ q := by omega
          obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
          exact Finset.notMem_empty p (hfac p hp hdvd)
        simp [hq1, hnsup]
    rw [hEq, tsum_ite_eq, singularTerm_one]
  | cons p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_cons_self p S)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_cons_of_mem hr)
    rw [Finset.prod_cons, ih hS']
    -- Summability of both factors
    have hsum_all := summable_singularTerm hk n
    have hsum_S : Summable (fun q : ℕ => if isSupportedOn S q then singularTerm k (4 * k) q n else 0) := by
      refine Summable.of_norm_bounded (g := fun q : ℕ => ‖if q = 0 then (0 : ℂ) else singularTerm k (4 * k) q n‖)
        hsum_all.norm (fun q => ?_)
      by_cases hsup : isSupportedOn S q
      · have hq0 : q ≠ 0 := by have := hsup.1; omega
        simp [hsup, hq0]
      · simp [hsup]
    have hsum_p : Summable (fun l : ℕ => singularTerm k (4 * k) (p ^ l) n) := by
      obtain ⟨C, _, hC⟩ := exists_norm_singularTerm_le hk
      refine Summable.of_norm_bounded (g := fun l : ℕ => C * (((p : ℝ) ^ 2)⁻¹) ^ l) ?_ ?_
      · have hlt : ((p : ℝ) ^ 2)⁻¹ < 1 := by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          rw [inv_lt_one_iff₀]; right; nlinarith
        exact (summable_geometric_of_lt_one (by positivity) hlt).mul_left C
      · intro l
        have h1 := hC (p ^ l) (Nat.one_le_pow l p hp.pos) n
        calc
          ‖singularTerm k (4 * k) (p ^ l) n‖ ≤ C / (((p ^ l : ℕ) : ℝ) ^ 2) := h1
          _ = C * (((p : ℝ) ^ 2)⁻¹) ^ l := by
            push_cast; rw [inv_pow, ← pow_mul, ← pow_mul, mul_comm l 2, div_eq_mul_inv]
    -- Multiply the two tsums
    unfold localFactor
    rw [tsum_mul_tsum_of_summable_norm hsum_p.norm hsum_S.norm]
    -- Summability of target
    have hsum_cons : Summable (fun q : ℕ => if isSupportedOn (Finset.cons p S hpS) q then singularTerm k (4 * k) q n else 0) := by
      refine Summable.of_norm_bounded (g := fun q : ℕ => ‖if q = 0 then (0 : ℂ) else singularTerm k (4 * k) q n‖)
        hsum_all.norm (fun q => ?_)
      by_cases hsup : isSupportedOn (Finset.cons p S hpS) q
      · have hq0 : q ≠ 0 := by have := hsup.1; omega
        simp only [hsup, hq0, ↓reduceIte, le_rfl]
      · simp only [hsup, ↓reduceIte, norm_zero, norm_nonneg]
    -- Restrict both tsums to their supports and biject (l, a) ↦ p^l * a
    let Dom := { x : ℕ × ℕ // isSupportedOn S x.2 }
    let Cod := { q : ℕ // isSupportedOn (Finset.cons p S hpS) q }
    let e : Dom ≃ Cod :=
      { toFun := fun ⟨⟨l, a⟩, ha⟩ =>
          ⟨p ^ l * a, ⟨Nat.mul_pos (pow_pos hp.pos l) ha.1, fun r hr hdvd => by
            rcases hr.dvd_mul.mp hdvd with h1 | h2
            · have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h1)
              subst hrp; exact Finset.mem_cons_self r S
            · exact Finset.mem_cons_of_mem (ha.2 r hr h2)⟩⟩
        invFun := fun ⟨q, hq⟩ =>
          ⟨(q.factorization p, q / p ^ (q.factorization p)),
            ⟨Nat.div_pos (Nat.le_of_dvd hq.1 (Nat.ordProj_dvd q p)) (pow_pos hp.pos _),
             fun r hr hdvd => by
               have hq_ne : q ≠ 0 := by have := hq.1; omega
               have hdvd_q : r ∣ q := dvd_trans hdvd (Nat.div_dvd_of_dvd (Nat.ordProj_dvd q p))
               have hr_mem := hq.2 r hr hdvd_q
               rcases Finset.mem_cons.mp hr_mem with rfl | hrS
               · exfalso
                 have hdvd_next : r ^ (q.factorization r + 1) ∣ q := by
                   rw [pow_succ']
                   have hmul := Nat.mul_dvd_mul_right hdvd (r ^ q.factorization r)
                   rwa [Nat.div_mul_cancel (Nat.ordProj_dvd q r)] at hmul
                 have hle := (hr.pow_dvd_iff_le_factorization hq_ne).mp hdvd_next
                 omega
               · exact hrS⟩⟩
        left_inv := fun ⟨⟨l, a⟩, ha⟩ => by
          apply Subtype.ext
          have ha_ne : a ≠ 0 := by have := ha.1; omega
          have hnot_p_a : ¬ p ∣ a := fun hdvd => hpS (ha.2 p hp hdvd)
          have hv_a : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnot_p_a
          have hv_prod : (p ^ l * a).factorization p = l := by
            rw [Nat.factorization_mul (pow_ne_zero l hp.pos.ne') ha_ne, Finsupp.add_apply,
              hp.factorization_pow, Finsupp.single_eq_same, hv_a, add_zero]
          ext
          · exact hv_prod
          · dsimp only; rw [hv_prod, Nat.mul_div_cancel_left a (pow_pos hp.pos l)]
        right_inv := fun ⟨q, _⟩ => by
          apply Subtype.ext
          dsimp only
          rw [mul_comm, Nat.div_mul_cancel (Nat.ordProj_dvd q p)] }
    -- Rewrite LHS as ∑' x : Dom and RHS as ∑' y : Cod
    have hlhs_sub :
        (∑' x : ℕ × ℕ, singularTerm k (4 * k) (p ^ x.1) n *
            (if isSupportedOn S x.2 then singularTerm k (4 * k) x.2 n else 0)) =
          ∑' x : Dom, singularTerm k (4 * k) (p ^ x.val.1 * x.val.2) n := by
      have h1 : (fun x : ℕ × ℕ => singularTerm k (4 * k) (p ^ x.1) n *
            (if isSupportedOn S x.2 then singularTerm k (4 * k) x.2 n else 0)) =
          fun x : ℕ × ℕ => if isSupportedOn S x.2 then singularTerm k (4 * k) (p ^ x.1 * x.2) n else 0 := by
        funext ⟨l, a⟩
        by_cases ha : isSupportedOn S a
        · simp only [ha, ↓reduceIte]
          have hnot_p_a : ¬ p ∣ a := fun hdvd => hpS (ha.2 p hp hdvd)
          have hcop : Nat.Coprime (p ^ l) a := (hp.coprime_iff_not_dvd.mpr hnot_p_a).pow_left l
          exact (singularTerm_mul_coprime (by omega) (pow_pos hp.pos l) ha.1 hcop n).symm
        · simp [ha]
      rw [h1]
      rw [← tsum_subtype_eq_of_support_subset (s := { x : ℕ × ℕ | isSupportedOn S x.2 })]
      · refine tsum_congr (fun x => ?_)
        have hx : isSupportedOn S x.val.2 := x.property
        simp only [hx, ↓reduceIte]
      · intro x hx
        simp only [Function.mem_support] at hx
        by_contra hnot
        have hnot' : ¬ isSupportedOn S x.2 := hnot
        exact hx (by simp only [hnot', ↓reduceIte])
    have hrhs_sub :
        (∑' q : ℕ, if isSupportedOn (Finset.cons p S hpS) q then singularTerm k (4 * k) q n else 0) =
          ∑' y : Cod, singularTerm k (4 * k) y.val n := by
      rw [← tsum_subtype_eq_of_support_subset (s := { q : ℕ | isSupportedOn (Finset.cons p S hpS) q })]
      · refine tsum_congr (fun y => ?_)
        have hy : isSupportedOn (Finset.cons p S hpS) y.val := y.property
        simp only [hy, ↓reduceIte]
      · intro q hq
        simp only [Function.mem_support] at hq
        by_contra hnot
        have hnot' : ¬ isSupportedOn (Finset.cons p S hpS) q := hnot
        exact hq (by simp only [hnot', ↓reduceIte])
    rw [hlhs_sub, hrhs_sub]
    exact Equiv.tsum_eq e (fun y : Cod => singularTerm k (4 * k) y.val n)

/-- Uniform positivity and reality of the Waring singular series `S_{k, 4k}(n)` for `k ≥ 2`. -/
theorem exists_singularSeries_re_pos {k : ℕ} (hk : 2 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      c ≤ (singularSeries k (4 * k) n).re ∧ (singularSeries k (4 * k) n).im = 0 := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_singularTerm_le hk
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := norm_localFactor_sub_one_le hk
  -- Choose P₀ ≥ 2 large enough that 4 * C₂ / P₀ ≤ 1 / 2 and 2 * C₂ / P₀^2 ≤ 1 / 2
  set P₀ : ℕ := max 2 (Nat.ceil (8 * C₂) + 2)
  have hP₀_ge2 : 2 ≤ P₀ := le_max_left _ _
  have hP₀_big : 8 * C₂ ≤ (P₀ : ℝ) - 1 := by
    have h1 : Nat.ceil (8 * C₂) + 2 ≤ P₀ := le_max_right _ _
    have h2 : 8 * C₂ ≤ (Nat.ceil (8 * C₂) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (8 * C₂) : ℝ) + 2) ≤ (P₀ : ℝ) := by exact_mod_cast h1
    linarith
  -- Uniform lower bound c₁ > 0 for the finite product over primes p ≤ P₀
  set S₀ : Finset ℕ := (Finset.Icc 2 P₀).filter Nat.Prime
  set c₁ : ℝ := ∏ p ∈ S₀, (1 / ((p : ℝ) ^ (henselGamma k p * (4 * k - 1))))
  have hc₁_pos : 0 < c₁ := by
    refine Finset.prod_pos (fun p hp => ?_)
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    positivity
  refine ⟨c₁ / 2, by positivity, fun n => ?_⟩
  -- For every B ≥ P₀, let P(B) = ∏_{p ≤ B, p.Prime} localFactor k (4 * k) p n
  let P : ℕ → ℂ := fun B =>
    ∏ p ∈ (Finset.Icc 2 B).filter Nat.Prime, localFactor k (4 * k) p n
  -- Step 1: Show P B → singularSeries k (4 * k) n as B → ∞
  have hP_tendsto : Filter.Tendsto P Filter.atTop (nhds (singularSeries k (4 * k) n)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- For B ≥ 1, ‖S(n) - P(B)‖ ≤ ∑'_{q > B} C / q^2 ≤ 2 * C / B
    obtain ⟨B₀, hB₀⟩ := exists_nat_gt (2 * C / ε + 1)
    refine ⟨max B₀ 2, fun B hB => ?_⟩
    have hB_ge2 : 2 ≤ B := le_trans (le_max_right _ _) hB
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    rw [dist_eq_norm, norm_sub_rev]
    dsimp only [P]
    rw [prod_localFactor_eq_tsum_supported hk n ((Finset.Icc 2 B).filter Nat.Prime)
      (fun p hp => (Finset.mem_filter.mp hp).2)]
    set S_B : Finset ℕ := (Finset.Icc 2 B).filter Nat.Prime
    have hsum_all := summable_singularTerm hk n
    have hsum_S : Summable (fun q : ℕ => if isSupportedOn S_B q then singularTerm k (4 * k) q n else 0) := by
      refine Summable.of_norm_bounded
        (g := fun q : ℕ => ‖if q = 0 then (0 : ℂ) else singularTerm k (4 * k) q n‖)
        hsum_all.norm (fun q => ?_)
      by_cases hsup : isSupportedOn S_B q
      · have hq0 : q ≠ 0 := by have := hsup.1; omega
        simp [hsup, hq0]
      · simp [hsup]
    unfold singularSeries
    rw [← hsum_all.tsum_sub hsum_S]
    -- Every q ≤ B with q ≥ 1 is supported on S_B, so the difference vanishes for q ≤ B
    have htail_bound :
        ‖∑' q : ℕ, ((if q = 0 then 0 else singularTerm k (4 * k) q n) -
            if isSupportedOn S_B q then singularTerm k (4 * k) q n else 0)‖ ≤
          ∑' q : ℕ, if B < q then C / ((q : ℝ) ^ 2) else 0 := by
      have hsum_all_C : Summable (fun q : ℕ => C / ((q : ℝ) ^ 2)) :=
        ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left C).congr
          (fun q => by simp [div_eq_mul_inv])
      have hsum_rhs : Summable (fun q : ℕ => if B < q then C / ((q : ℝ) ^ 2) else 0) := by
        refine Summable.of_nonneg_of_le (fun q => by split_ifs <;> positivity) (fun q => ?_) hsum_all_C
        split_ifs
        · exact le_rfl
        · positivity
      calc
        ‖∑' q : ℕ, ((if q = 0 then 0 else singularTerm k (4 * k) q n) -
            if isSupportedOn S_B q then singularTerm k (4 * k) q n else 0)‖
            ≤ ∑' q : ℕ, ‖(if q = 0 then 0 else singularTerm k (4 * k) q n) -
                if isSupportedOn S_B q then singularTerm k (4 * k) q n else 0‖ :=
          norm_tsum_le_tsum_norm (hsum_all.sub hsum_S).norm
        _ ≤ ∑' q : ℕ, if B < q then C / ((q : ℝ) ^ 2) else 0 := by
          refine (hsum_all.sub hsum_S).norm.tsum_le_tsum (fun q => ?_) hsum_rhs
          by_cases hq0 : q = 0
          · subst hq0
            have : ¬ isSupportedOn S_B 0 := fun h => by have := h.1; omega
            simp [this]
          · by_cases hqB : q ≤ B
            · have hsup : isSupportedOn S_B q := by
                refine ⟨by omega, fun p hp hdvd => ?_⟩
                rw [Finset.mem_filter, Finset.mem_Icc]
                have hp_le : p ≤ q := Nat.le_of_dvd (by omega) hdvd
                exact ⟨⟨hp.two_le, by omega⟩, hp⟩
              have hnotlt : ¬ B < q := by omega
              simp [hq0, hsup, hnotlt]
            · have hlt : B < q := by omega
              simp only [hq0, hlt, ↓reduceIte]
              by_cases hsup : isSupportedOn S_B q
              · simp [hsup]; positivity
              · simp only [hsup, ↓reduceIte, sub_zero]
                exact hC q (by omega) n
    -- Bound ∑'_{q > B} C / q^2 ≤ 2 * C / B via telescoping 1/(q*(q-1))
    have htele : (∑' q : ℕ, if B < q then C / ((q : ℝ) ^ 2) else 0) ≤ 2 * C / (B : ℝ) := by
      have hsum_all_C : Summable (fun q : ℕ => C / ((q : ℝ) ^ 2)) :=
        ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left C).congr
          (fun q => by simp [div_eq_mul_inv])
      have hshift : (∑' q : ℕ, if B < q then C / ((q : ℝ) ^ 2) else 0) =
          ∑' m : ℕ, C / (((B + 1 + m : ℕ) : ℝ) ^ 2) := by
        have hsum_sub : Summable (fun q : ℕ => if B < q then C / ((q : ℝ) ^ 2) else 0) :=
          Summable.of_nonneg_of_le (fun q => by split_ifs <;> positivity)
            (fun q => by split_ifs; exact le_rfl; positivity) hsum_all_C
        have hsplit := hsum_sub.sum_add_tsum_nat_add (B + 1)
        have hfirst : (∑ i ∈ Finset.range (B + 1), if B < i then C / ((i : ℝ) ^ 2) else 0) = 0 := by
          refine Finset.sum_eq_zero (fun i hi => ?_)
          rw [Finset.mem_range] at hi
          have : ¬ B < i := by omega
          simp [this]
        rw [hfirst, zero_add] at hsplit
        rw [← hsplit]
        refine tsum_congr (fun m => ?_)
        have : B < m + (B + 1) := by omega
        simp only [this, ↓reduceIte]
        congr 2; push_cast; ring
      rw [hshift]
      have hsum_m : Summable (fun m : ℕ => C / (((B + 1 + m : ℕ) : ℝ) ^ 2)) :=
        hsum_all_C.comp_injective (i := fun m : ℕ => B + 1 + m) (fun _ _ h => by dsimp only at h; omega)
      have hsum_t : Summable (fun m : ℕ => C * (1 / ((B + m : ℕ) : ℝ) - 1 / ((B + m + 1 : ℕ) : ℝ))) := by
        have ht : HasSum (fun m : ℕ => 1 / ((B + m : ℕ) : ℝ) - 1 / ((B + m + 1 : ℕ) : ℝ)) (1 / (B : ℝ)) := by
          rw [hasSum_iff_tendsto_nat_of_nonneg]
          · have hsum_N : ∀ N : ℕ,
                (∑ m ∈ Finset.range N, (1 / ((B + m : ℕ) : ℝ) - 1 / ((B + m + 1 : ℕ) : ℝ))) =
                  1 / (B : ℝ) - 1 / ((B + N : ℕ) : ℝ) := by
              intro N
              induction N with
              | zero => simp
              | succ N ih =>
                rw [Finset.sum_range_succ, ih]
                have : B + (N + 1) = B + N + 1 := by omega
                rw [this]; ring
            simp_rw [hsum_N]
            have h0 : Filter.Tendsto (fun N : ℕ => 1 / ((B + N : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
              have h1 : Filter.Tendsto (fun N : ℕ => ((B + N : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
                have := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat B)
                exact this.congr (fun N => by dsimp only [Function.comp_apply]; push_cast; ring)
              exact tendsto_const_nhds.div_atTop h1
            simpa using tendsto_const_nhds.sub h0
          · intro m
            have h1 : ((B + m : ℕ) : ℝ) ≤ ((B + m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : B + m ≤ B + m + 1)
            have h2 : (0 : ℝ) < ((B + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B + m)
            exact sub_nonneg.mpr (one_div_le_one_div_of_le h2 h1)
        exact (ht.mul_left C).summable
      have htsum_t : (∑' m : ℕ, C * (1 / ((B + m : ℕ) : ℝ) - 1 / ((B + m + 1 : ℕ) : ℝ))) = C / (B : ℝ) := by
        have ht : HasSum (fun m : ℕ => 1 / ((B + m : ℕ) : ℝ) - 1 / ((B + m + 1 : ℕ) : ℝ)) (1 / (B : ℝ)) := by
          rw [hasSum_iff_tendsto_nat_of_nonneg]
          · have hsum_N : ∀ N : ℕ,
                (∑ m ∈ Finset.range N, (1 / ((B + m : ℕ) : ℝ) - 1 / ((B + m + 1 : ℕ) : ℝ))) =
                  1 / (B : ℝ) - 1 / ((B + N : ℕ) : ℝ) := by
              intro N
              induction N with
              | zero => simp
              | succ N ih =>
                rw [Finset.sum_range_succ, ih]
                have : B + (N + 1) = B + N + 1 := by omega
                rw [this]; ring
            simp_rw [hsum_N]
            have h0 : Filter.Tendsto (fun N : ℕ => 1 / ((B + N : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
              have h1 : Filter.Tendsto (fun N : ℕ => ((B + N : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
                have := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat B)
                exact this.congr (fun N => by dsimp only [Function.comp_apply]; push_cast; ring)
              exact tendsto_const_nhds.div_atTop h1
            simpa using tendsto_const_nhds.sub h0
          · intro m
            have h1 : ((B + m : ℕ) : ℝ) ≤ ((B + m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : B + m ≤ B + m + 1)
            have h2 : (0 : ℝ) < ((B + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B + m)
            exact sub_nonneg.mpr (one_div_le_one_div_of_le h2 h1)
        rw [(ht.mul_left C).tsum_eq]; ring
      have hle_t : (∑' m : ℕ, C / (((B + 1 + m : ℕ) : ℝ) ^ 2)) ≤
          ∑' m : ℕ, C * (1 / ((B + m : ℕ) : ℝ) - 1 / ((B + m + 1 : ℕ) : ℝ)) := by
        refine hsum_m.tsum_le_tsum (fun m => ?_) hsum_t
        have hpos1 : (0 : ℝ) < ((B + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B + m)
        have hpos2 : (0 : ℝ) < ((B + m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B + m + 1)
        have hsub_eq : 1 / ((B + m : ℕ) : ℝ) - 1 / ((B + m + 1 : ℕ) : ℝ) =
            1 / (((B + m : ℕ) : ℝ) * ((B + m + 1 : ℕ) : ℝ)) := by
          field_simp [hpos1.ne', hpos2.ne']; push_cast; ring
        rw [hsub_eq, mul_one_div]
        refine div_le_div_of_nonneg_left hC_pos.le (by positivity) ?_
        have hcast : ((B + 1 + m : ℕ) : ℝ) = ((B + m + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast, sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : B + m ≤ B + m + 1)) hpos2.le
      have hCB : C / (B : ℝ) ≤ 2 * C / (B : ℝ) := by
        have h0 : 0 ≤ C / (B : ℝ) := by positivity
        linarith [show 2 * C / (B : ℝ) = C / (B : ℝ) + C / (B : ℝ) by ring]
      linarith
    have hlt_eps : 2 * C / (B : ℝ) < ε := by
      have hB_ge : (B₀ : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hB
      have hgt : 2 * C / ε < (B : ℝ) := by linarith
      exact (div_lt_iff₀ hB_pos).mpr (by have := (div_lt_iff₀ hε).mp hgt; linarith)
    exact lt_of_le_of_lt (le_trans htail_bound htele) hlt_eps
  -- Step 2: For every B ≥ P₀, P(B).im = 0 and P(B).re ≥ c₁ / 2
  have hP_re_im : ∀ B : ℕ, P₀ ≤ B → c₁ / 2 ≤ (P B).re ∧ (P B).im = 0 := by
    intro B hB
    have hprod_real : P B = ((∏ p ∈ (Finset.Icc 2 B).filter Nat.Prime, (localFactor k (4 * k) p n).re : ℝ) : ℂ) := by
      dsimp only [P]
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have him := (localFactor_re_ge_and_im_eq_zero hk hpr n).2
      exact Complex.ext rfl (by simp [him])
    rw [hprod_real, Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨?_, rfl⟩
    -- Split (Icc 2 B).filter Prime into S₀ and S₁ = (Icc (P₀ + 1) B).filter Prime
    set S₁ : Finset ℕ := (Finset.Icc (P₀ + 1) B).filter Nat.Prime
    have hdisj : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_left]
      intro p hp0 hp1
      rw [Finset.mem_filter, Finset.mem_Icc] at hp0 hp1
      omega
    have hunion : (Finset.Icc 2 B).filter Nat.Prime = S₀ ∪ S₁ := by
      ext p
      simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro ⟨⟨h2, hB'⟩, hpr⟩
        by_cases hle : p ≤ P₀
        · left; exact ⟨⟨h2, hle⟩, hpr⟩
        · right; exact ⟨⟨by omega, hB'⟩, hpr⟩
      · rintro (⟨⟨h2, hle⟩, hpr⟩ | ⟨⟨hgt, hB'⟩, hpr⟩)
        · exact ⟨⟨h2, by omega⟩, hpr⟩
        · exact ⟨⟨by omega, hB'⟩, hpr⟩
    rw [hunion, Finset.prod_union hdisj]
    have hprod0 : c₁ ≤ ∏ p ∈ S₀, (localFactor k (4 * k) p n).re := by
      refine finset_prod_le_prod_of_nonneg S₀ _ _ (fun p hp => ?_) (fun p hp => ?_)
      · have hpr : p.Prime := (Finset.mem_filter.mp hp).2
        have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        positivity
      · exact (localFactor_re_ge_and_im_eq_zero hk (Finset.mem_filter.mp hp).2 n).1
    have hprod1 : (1 / 2 : ℝ) ≤ ∏ p ∈ S₁, (localFactor k (4 * k) p n).re := by
      -- For each p ∈ S₁, (localFactor p n).re ≥ 1 - 2 * C₂ / p^2
      have hterm : ∀ p ∈ S₁, 1 - 2 * C₂ / ((p : ℝ) ^ 2) ≤ (localFactor k (4 * k) p n).re := by
        intro p hp
        have hpr : p.Prime := (Finset.mem_filter.mp hp).2
        have hbd := hC₂ p hpr n
        have hre_sub : |(localFactor k (4 * k) p n).re - 1| ≤ ‖localFactor k (4 * k) p n - 1‖ := by
          have := Complex.abs_re_le_norm (localFactor k (4 * k) p n - 1)
          simpa using this
        have hle := le_trans hre_sub hbd
        linarith [(abs_le.mp hle).1]
      have ha0 : ∀ p ∈ S₁, 0 ≤ 2 * C₂ / ((p : ℝ) ^ 2) := fun p _ => by positivity
      have ha1 : ∀ p ∈ S₁, 2 * C₂ / ((p : ℝ) ^ 2) ≤ 1 := by
        intro p hp
        have hp_gt : P₀ + 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        have hpR : (P₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : P₀ ≤ p)
        have hP₀_ge1 : (1 : ℝ) ≤ (P₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ P₀)
        have hp_sq : (P₀ : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
        rw [div_le_one (by nlinarith)]
        linarith
      have h1 : ∏ p ∈ S₁, (1 - 2 * C₂ / ((p : ℝ) ^ 2)) ≤ ∏ p ∈ S₁, (localFactor k (4 * k) p n).re :=
        finset_prod_le_prod_of_nonneg S₁ _ _ (fun p hp => by linarith [ha1 p hp]) hterm
      have h2 := one_sub_sum_le_prod_one_sub S₁ (fun p => 2 * C₂ / ((p : ℝ) ^ 2)) ha0 ha1
      -- Bound ∑_{p ∈ S₁} 2 * C₂ / p^2 ≤ 2 * C₂ / P₀ ≤ 1 / 2
      have hsum_le : (∑ p ∈ S₁, 2 * C₂ / ((p : ℝ) ^ 2)) ≤ 1 / 2 := by
        have hsub_Icc : S₁ ⊆ Finset.Icc (P₀ + 1) B := Finset.filter_subset _ _
        have hs1 : (∑ p ∈ S₁, 2 * C₂ / ((p : ℝ) ^ 2)) ≤
            ∑ q ∈ Finset.Icc (P₀ + 1) B, 2 * C₂ / ((q : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc (fun _ _ _ => by positivity)
        have hs2 : (∑ q ∈ Finset.Icc (P₀ + 1) B, 2 * C₂ / ((q : ℝ) ^ 2)) ≤
            ∑ q ∈ Finset.Icc (P₀ + 1) B, 2 * C₂ * (1 / ((q - 1 : ℕ) : ℝ) - 1 / ((q : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum (fun q hq => ?_)
          rw [Finset.mem_Icc] at hq
          have hpos1 : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
          have hpos2 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
          have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hsub_eq : 1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ) = 1 / (((q - 1 : ℕ) : ℝ) * (q : ℝ)) := by
            field_simp [hpos1.ne', hpos2.ne']; rw [hq1]; ring
          rw [hsub_eq, mul_one_div]
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (by linarith) hpos2.le
        have htele_fin : (∑ q ∈ Finset.Icc (P₀ + 1) B,
            2 * C₂ * (1 / ((q - 1 : ℕ) : ℝ) - 1 / ((q : ℕ) : ℝ))) =
            2 * C₂ * (1 / (P₀ : ℝ) - 1 / (B : ℝ)) := by
          rw [← Finset.mul_sum]
          congr 1
          clear * - hB hP₀_ge2
          induction B, hB using Nat.le_induction with
          | base => simp
          | succ m hm ih =>
            have hIcc : Finset.Icc (P₀ + 1) (m + 1) = insert (m + 1) (Finset.Icc (P₀ + 1) m) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : m + 1 ∉ Finset.Icc (P₀ + 1) m := by
              simp only [Finset.mem_Icc]; omega
            rw [hIcc, Finset.sum_insert hnot, ih]
            simp only [Nat.add_sub_cancel]
            ring
        have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
        have hP₀_pos : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast (by omega : 0 < P₀)
        have hle_half : 2 * C₂ * (1 / (P₀ : ℝ) - 1 / (B : ℝ)) ≤ 1 / 2 := by
          have h1 : 2 * C₂ * (1 / (P₀ : ℝ) - 1 / (B : ℝ)) ≤ 2 * C₂ / (P₀ : ℝ) := by
            have : 0 ≤ 2 * C₂ / (B : ℝ) := by positivity
            linarith [show 2 * C₂ * (1 / (P₀ : ℝ) - 1 / (B : ℝ)) = 2 * C₂ / (P₀ : ℝ) - 2 * C₂ / (B : ℝ) by ring]
          have h2 : 2 * C₂ / (P₀ : ℝ) ≤ 1 / 2 := by
            rw [div_le_iff₀ hP₀_pos]
            linarith
          exact le_trans h1 h2
        linarith
      linarith
    have : c₁ * (1 / 2) ≤ (∏ p ∈ S₀, (localFactor k (4 * k) p n).re) *
        (∏ p ∈ S₁, (localFactor k (4 * k) p n).re) :=
      mul_le_mul hprod0 hprod1 (by norm_num) (le_trans hc₁_pos.le hprod0)
    linarith
  -- Step 3: Pass to the limit B → ∞
  refine ⟨?_, ?_⟩
  · refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hP_tendsto) ?_
    filter_upwards [Filter.eventually_ge_atTop P₀] with B hB
    exact (hP_re_im B hB).1
  · refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hP_tendsto) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop P₀] with B hB
    exact (hP_re_im B hB).2.symm

end Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleAssembly
