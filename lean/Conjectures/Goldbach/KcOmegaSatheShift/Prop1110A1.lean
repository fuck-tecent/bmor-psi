import Mathlib
import Conjectures.Goldbach.KcOmegaSatheShift.Spec
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110W

/-!
# Proposition 11.10 (Step 1 and Step 6 assembly) for shifted primes
-/

namespace KcSatheShift

noncomputable section

open Finset Filter
open scoped BigOperators Classical

/-! ## Objects and sub-blocks for `Blk1110A` -/

/-- `Hstar * log x`. -/
def HL (b : ℤ) (x r' : ℕ) : ℝ := Hstar b x r' * Real.log (x : ℝ)

/-- Sum of Prop 11.8 main terms over all chains. -/
def Mfun (flat : Bool) (lam η : ℝ) (b : ℤ) (x k j : ℕ) : ℝ :=
  ∑ J ∈ chains k (BOf x), rhs118 lam η b x (AJ (lam0Of x) b J)
    (cStar flat (lam0Of x) b (BOf x) k (j - 1) J)

/-- `Sb(b) * r•(n)`. -/
def rSel (flat : Bool) (b : ℤ) (n : ℕ) : ℝ :=
  if flat then (if Squarefree n then (1 : ℝ) else 0) * Sbe b n else Sbe b n

/-- `Sb(b) * Σ_{η x ≤ n + b ≤ x, Ω(n) = j} r•(n)`. -/
def Sj (flat : Bool) (η : ℝ) (b : ℤ) (x j : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range (x + Int.natAbs b + 1)).filter (fun n : ℕ =>
      η * (x : ℝ) ≤ (n : ℝ) + (b : ℝ) ∧ (n : ℝ) + (b : ℝ) ≤ (x : ℝ) ∧
        ArithmeticFunction.cardFactors n = j),
    rSel flat b n

/-- Step 1: Proposition 11.8 summed over all chains. -/
def BlkA1 : Prop :=
  ∀ (b : ℤ), b ≠ 0 → ∀ (flat : Bool) (R : ℝ), 0 < R → RCond flat b R →
    ∃ k : ℕ, 1 ≤ k ∧
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi b → ((j : ℝ) - 1 - (varpi b : ℝ)) ≤ R * Real.log (Real.log (x : ℝ)) →
      |(∑ p ∈ primesI η x, Real.log (p : ℝ) *
          Wfun flat lam (lam0Of x) b (BOf x) k (j - 1) x (shiftNat b p)) - Mfun flat lam η b x k j|
        ≤ ε * HL b x (j - 1 - varpi b)

/-- Steps 2--3: upper bound `Mfun ≤ Sj + ε * HL`. -/
def BlkA2U : Prop :=
  ∀ (b : ℤ), b ≠ 0 → ∀ (flat : Bool) (R : ℝ), 0 < R → RCond flat b R →
    ∀ k : ℕ, 1 ≤ k →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi b → ((j : ℝ) - 1 - (varpi b : ℝ)) ≤ R * Real.log (Real.log (x : ℝ)) →
      Mfun flat lam η b x k j ≤ Sj flat η b x j + ε * HL b x (j - 1 - varpi b)

/-- Step 4: lower bound for `Mfun`. -/
def BlkA2L : Prop :=
  ∀ (b : ℤ), b ≠ 0 → ∀ (flat : Bool) (R : ℝ), 0 < R → RCond flat b R →
    ∀ k : ℕ, 1 ≤ k → ∃ γ : ℝ, 0 < γ ∧ ∃ K : ℝ, 1 ≤ K ∧
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi b → ((j : ℝ) - 1 - (varpi b : ℝ)) ≤ R * Real.log (Real.log (x : ℝ)) →
      Sj flat η b x j ≤ Mfun flat lam η b x k j +
        (K * Real.exp (-γ * ((j - 1 - varpi b : ℕ) : ℝ) / 3) + K * lam⁻¹ * Real.exp (-1 / (3 * lam)) + ε)
          * HL b x (j - 1 - varpi b)

/-- Step 5: Selberg--Delange evaluation of `Sj`. -/
def BlkA5 : Prop :=
  ∀ (b : ℤ), b ≠ 0 → ∀ (flat : Bool) (R : ℝ), 0 < R → RCond flat b R →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi b → ((j : ℝ) - 1 - (varpi b : ℝ)) ≤ R * Real.log (Real.log (x : ℝ)) →
      |Sj flat η b x j - (1 - η) * Afun flat b (((j - 1 - varpi b : ℕ) : ℝ) / mb b x) *
          HL b x (j - 1 - varpi b)| ≤ ε * HL b x (j - 1 - varpi b)

/-! ## Common helpers for `Prop1110A*` -/

lemma HL_lower (b : ℤ) (R : ℝ) (hR : 0 < R) (x r : ℕ) (hL : 0 < Real.log (x : ℝ))
    (hL2 : 1 ≤ Real.log (Real.log (x : ℝ))) (hr1 : 1 ≤ r)
    (hrR : (r : ℝ) ≤ R * Real.log (Real.log (x : ℝ)))
    (hm : Real.log (Real.log (x : ℝ)) / 2 ≤ mb b x) :
    Sb b * (x : ℝ) * Real.log (x : ℝ) ^ (-(R * Real.log (2 * R + 1))) / Real.log (x : ℝ) ≤ HL b x r := by
  have hT := mpow_fact_lower R hR (mb b x) (Real.log (Real.log (x : ℝ))) r hL2 hm hr1 hrR
  have hexp : Real.exp (-(R * Real.log (2 * R + 1)) * Real.log (Real.log (x : ℝ))) =
      Real.log (x : ℝ) ^ (-(R * Real.log (2 * R + 1))) := by
    rw [Real.rpow_def_of_pos hL]; ring_nf
  rw [hexp] at hT
  have hfac0 : (0 : ℝ) < Nat.factorial r := by exact_mod_cast Nat.factorial_pos r
  have heq : HL b x r = Sb b * (x : ℝ) * (mb b x ^ r / (Nat.factorial r : ℝ)) / Real.log (x : ℝ) := by
    unfold HL Hstar
    field_simp
  rw [heq]
  apply div_le_div_of_nonneg_right _ hL.le
  exact mul_le_mul_of_nonneg_left hT (mul_nonneg (Sb_nonneg b) (Nat.cast_nonneg _))

lemma ev_logpow_small (k : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x → 1 ≤ Real.log (x : ℝ) ∧
      Real.log (Real.log (x : ℝ)) ^ k ≤ c * Real.log (x : ℝ) := by
  have ho := (Real.isLittleO_pow_log_id_atTop (n := k)).bound hc
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hev := hlog.eventually (ho.and (eventually_ge_atTop (1 : ℝ)))
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hev
  refine ⟨x0, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hx0 x hx
  simp only [Function.comp, id] at h1 h2
  refine ⟨h2, ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log x)] at h1
  exact le_trans (le_abs_self _) h1

lemma card_chains_le (k B : ℕ) (L2 : ℝ) (hB : (B : ℝ) ≤ L2) :
    ((chains k B).card : ℝ) ≤ L2 ^ k := by
  have h1 : (chains k B).card ≤ B ^ k := by
    unfold chains
    refine le_trans (Finset.card_filter_le _ _) ?_
    rw [Finset.card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.choose_le_pow B k
  calc ((chains k B).card : ℝ) ≤ ((B ^ k : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (B : ℝ) ^ k := by push_cast; ring
    _ ≤ L2 ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hB k

lemma sum_lhs_chains (flat : Bool) (lam η : ℝ) (b : ℤ) (x k j : ℕ) :
    (∑ p ∈ primesI η x, Real.log (p : ℝ) *
        Wfun flat lam (lam0Of x) b (BOf x) k (j - 1) x (shiftNat b p)) =
      ∑ J ∈ chains k (BOf x), lhs118 lam η b x (AJ (lam0Of x) b J)
        (cStar flat (lam0Of x) b (BOf x) k (j - 1) J) := by
  unfold Wfun lhs118
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-! ## Step 1: `BlkA1` from `Prop118Stmt` -/

theorem blkA1_of (h118 : Prop118Stmt) : BlkA1 := by
  intro b hb flat R hR _
  set κ : ℝ := R * Real.log (2 * R + 1) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith))
  obtain ⟨k, hk, h118k⟩ := h118 (κ + 2) (by linarith)
  refine ⟨k, hk, fun η hη hη4 lam hl hl8 ε hε => ?_⟩
  obtain ⟨C, hC, xp, hxp⟩ := h118k b hb η hη (by linarith) lam hl hl8
  obtain ⟨xs, hxs⟩ := sb_small b (1 / 2) (by norm_num)
  have hSpos : 0 < Sb b := Sb_pos b
  obtain ⟨xl, hxl⟩ := ev_logpow_small k (ε * Sb b / C) (by positivity)
  refine ⟨max xp (max xs xl), ?_⟩
  intro x hx j hj1 hj2
  have hxp' : xp ≤ x := le_of_max_le_left hx
  have hxs' : xs ≤ x := le_of_max_le_left (le_of_max_le_right hx)
  have hxl' : xl ≤ x := le_of_max_le_right (le_of_max_le_right hx)
  obtain ⟨hL2one, hsb⟩ := hxs x hxs'
  obtain ⟨hL1, hLk⟩ := hxl x hxl'
  set L := Real.log (x : ℝ) with hL
  set L2 := Real.log L with hL2
  have hL0 : 0 < L := by linarith
  have hBL : (BOf x : ℝ) ≤ L2 := BOf_le x hL1
  have hcard := card_chains_le k (BOf x) L2 hBL
  set P : ℝ := L ^ (-κ) with hP
  have hPpos : 0 < P := Real.rpow_pos_of_pos hL0 _
  have hpow : L ^ (-(κ + 2)) = P / L ^ 2 := by
    rw [show -(κ + 2) = -κ + (-2 : ℝ) by ring, Real.rpow_add hL0, Real.rpow_neg hL0.le (2 : ℝ),
      Real.rpow_two, div_eq_mul_inv]
  have hchain : ∀ J ∈ chains k (BOf x),
      |lhs118 lam η b x (AJ (lam0Of x) b J) (cStar flat (lam0Of x) b (BOf x) k (j - 1) J) -
        rhs118 lam η b x (AJ (lam0Of x) b J) (cStar flat (lam0Of x) b (BOf x) k (j - 1) J)|
        ≤ C * (x : ℝ) * (P / L ^ 2) := by
    intro J hJ
    have h := hxp x hxp' J hJ (cStar flat (lam0Of x) b (BOf x) k (j - 1) J)
      (fun d => cStar_abs_le _ _ _ _ _ _ _ d) (fun d hd => cStar_coprime _ _ _ _ _ _ _ d hd)
    rwa [hpow] at h
  have hdiff : |(∑ p ∈ primesI η x, Real.log (p : ℝ) *
        Wfun flat lam (lam0Of x) b (BOf x) k (j - 1) x (shiftNat b p)) - Mfun flat lam η b x k j|
      ≤ ((chains k (BOf x)).card : ℝ) * (C * (x : ℝ) * (P / L ^ 2)) := by
    rw [sum_lhs_chains, Mfun, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum hchain) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  refine le_trans hdiff ?_
  set r' := j - 1 - varpi b with hr'
  have hr'R : (r' : ℝ) ≤ R * L2 := by
    rw [hr', rp_cast j (varpi b) hj1]; exact hj2
  have hm : L2 / 2 ≤ mb b x := by unfold mb; rw [← hL, ← hL2]; linarith
  have hHL := HL_lower b R hR x r' hL0 hL2one hj1 hr'R hm
  have hkey : ((chains k (BOf x)).card : ℝ) * C ≤ ε * Sb b * L := by
    have h1 : L2 ^ k * C ≤ (ε * Sb b / C * L) * C :=
      mul_le_mul_of_nonneg_right hLk hC.le
    have h2 : (ε * Sb b / C * L) * C = ε * Sb b * L := by field_simp
    have h3 : ((chains k (BOf x)).card : ℝ) * C ≤ L2 ^ k * C :=
      mul_le_mul_of_nonneg_right hcard hC.le
    linarith
  have hPdiv : 0 ≤ P * (x : ℝ) / L ^ 2 := by positivity
  calc ((chains k (BOf x)).card : ℝ) * (C * (x : ℝ) * (P / L ^ 2))
      = ((chains k (BOf x)).card : ℝ) * C * (P * (x : ℝ) / L ^ 2) := by ring
    _ ≤ (ε * Sb b * L) * (P * (x : ℝ) / L ^ 2) := mul_le_mul_of_nonneg_right hkey hPdiv
    _ = ε * (Sb b * (x : ℝ) * P / L) := by field_simp
    _ ≤ ε * HL b x r' := mul_le_mul_of_nonneg_left hHL hε.le

/-! ## Step 6: combining Steps 1--5 into `Blk1110A` -/

lemma log_primesI (η : ℝ) (hη : 0 < η) (x p : ℕ) (hp : p ∈ primesI η x) :
    Real.log (x : ℝ) + Real.log η ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ Real.log (x : ℝ) := by
  unfold primesI at hp
  rw [Finset.mem_filter, Finset.mem_range] at hp
  obtain ⟨hpx, hpr, h1⟩ := hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
  have hx0 : (0 : ℝ) < x := by
    have : p ≤ x := by omega
    have : 0 < x := lt_of_lt_of_le hpr.pos this
    exact_mod_cast this
  constructor
  · rw [← Real.log_mul hx0.ne' hη.ne', mul_comm]
    exact Real.log_le_log (by positivity) h1
  · exact Real.log_le_log hp0 (by exact_mod_cast (show p ≤ x by omega))

lemma step6_core {X Y L c H T0 e ε K1 : ℝ} (hL : 0 < L) (hc : 0 < c) (hcL : c ≤ L)
    (hH : 0 ≤ H) (hT0 : T0 ≤ K1) (he : 0 ≤ e) (hε : 0 < ε)
    (hsmall : (K1 + 1) * (L - c) ≤ ε / 2 * c)
    (hYL : X ≤ L * Y) (hYc : c * Y ≤ X)
    (hXu : X ≤ (T0 + ε / 2) * (H * L)) (hXl : (T0 - e - ε / 2) * (H * L) ≤ X)
    (hε1 : ε ≤ 1) :
    |Y - H * T0| ≤ (e + ε) * H := by
  rw [abs_le]
  constructor
  · have h1 : (T0 - e - ε / 2) * H * L ≤ Y * L := by nlinarith
    have h2 : (T0 - e - ε / 2) * H ≤ Y := le_of_mul_le_mul_right h1 hL
    nlinarith
  · have hLc : 0 ≤ L - c := by linarith
    have h3 : (T0 + ε / 2) * (L - c) ≤ (K1 + 1) * (L - c) :=
      mul_le_mul_of_nonneg_right (by linarith) hLc
    have h4 : (T0 + ε / 2) * L ≤ (T0 + ε) * c := by nlinarith
    have h5 : c * Y ≤ c * ((T0 + ε) * H) := by
      have := mul_le_mul_of_nonneg_left h4 hH
      nlinarith
    have h6 : Y ≤ (T0 + ε) * H := le_of_mul_le_mul_left h5 hc
    nlinarith

/-- Common upper radius `Qr R = min (R + 1) ((R + pR R) / 2)`. -/
def Qr (R : ℝ) : ℝ := min (R + 1) ((R + (pR R : ℝ)) / 2)

lemma R_lt_Qr (R : ℝ) : R < Qr R := by
  unfold Qr
  have := lt_pR R
  apply lt_min <;> linarith

lemma Qr_le_Rq (flat : Bool) (R : ℝ) : Qr R ≤ Rq flat R := by
  unfold Qr Rq
  cases flat
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact min_le_right _ _
  · simp only [↓reduceIte]; exact min_le_left _ _

lemma alpha_le_Rq (b : ℤ) (R : ℝ) (hR : 0 < R) (flat : Bool) {x r' : ℕ}
    (hL2 : 1 ≤ Real.log (Real.log (x : ℝ)))
    (hsb : sb b ≤ ((Qr R - R) / Qr R) * Real.log (Real.log (x : ℝ)))
    (hr : (r' : ℝ) ≤ R * Real.log (Real.log (x : ℝ))) :
    0 < mb b x ∧ (r' : ℝ) / mb b x ≤ Rq flat R := by
  have hQ := R_lt_Qr R
  have hQ0 : 0 < Qr R := by linarith
  have hm_ge : (R / Qr R) * Real.log (Real.log (x : ℝ)) ≤ mb b x := by
    unfold mb
    have heq : (Qr R - R) / Qr R * Real.log (Real.log (x : ℝ)) =
        Real.log (Real.log (x : ℝ)) - (R / Qr R) * Real.log (Real.log (x : ℝ)) := by
      field_simp
    linarith
  have hm0 : 0 < mb b x := by
    have : 0 < (R / Qr R) * Real.log (Real.log (x : ℝ)) := by positivity
    linarith
  refine ⟨hm0, le_trans ?_ (Qr_le_Rq flat R)⟩
  rw [div_le_iff₀ hm0]
  have h1 : Qr R * ((R / Qr R) * Real.log (Real.log (x : ℝ))) = R * Real.log (Real.log (x : ℝ)) := by
    field_simp
  have h2 := mul_le_mul_of_nonneg_left hm_ge hQ0.le
  linarith

theorem blk1110A_of_blocks (h1 : BlkA1) (h2u : BlkA2U) (h2l : BlkA2L) (h5 : BlkA5)
    (hE : BlkEuler) : Blk1110A := by
  intro b hb flat R hR hRC
  obtain ⟨k, hk, h1'⟩ := h1 b hb flat R hR hRC
  obtain ⟨γ, hγ, K, hK, h2l'⟩ := h2l b hb flat R hR hRC k hk
  obtain ⟨K1, hK1, hE'⟩ := hE R hR
  refine ⟨k, hk, γ, hγ, K, hK, ?_⟩
  intro η hη hη4 lam hl hl8 ε hε
  set ε0 : ℝ := min ε 1 with hε0
  have hε0p : 0 < ε0 := lt_min hε one_pos
  have hε01 : ε0 ≤ 1 := min_le_right _ _
  have hε0e : ε0 ≤ ε := min_le_left _ _
  set ε' : ℝ := ε0 / 6 with hε'
  have hε'p : 0 < ε' := by positivity
  obtain ⟨x1, hx1⟩ := h1' η hη hη4 lam hl hl8 ε' hε'p
  obtain ⟨x2, hx2⟩ := h2u b hb flat R hR hRC k hk η hη hη4 lam hl hl8 ε' hε'p
  obtain ⟨x3, hx3⟩ := h2l' η hη hη4 lam hl hl8 ε' hε'p
  obtain ⟨x5, hx5⟩ := h5 b hb flat R hR hRC η hη hη4 ε' hε'p
  obtain ⟨x6, hx6⟩ := sb_small b ((Qr R - R) / Qr R) (by
    have := R_lt_Qr R
    exact div_pos (by linarith) (by linarith))
  obtain ⟨x7, hx7⟩ := ev_log_ge ((K1 + 1) * (-Real.log η) / (ε0 / 2) - Real.log η)
  obtain ⟨x8, hx8⟩ := ev_log_ge (1 - Real.log η)
  refine ⟨max (max (max x1 x2) (max x3 x5)) (max (max x6 x7) (max x8 1)), ?_⟩
  intro x hx j hj1 hj2
  have hx1' : x1 ≤ x := by omega
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hx6' : x6 ≤ x := by omega
  have hx7' : x7 ≤ x := by omega
  have hx8' : x8 ≤ x := by omega
  dsimp only
  set r' : ℕ := j - 1 - varpi b with hr'def
  set W : ℕ → ℝ := Wfun flat lam (lam0Of x) b (BOf x) k (j - 1) x with hWdef
  have e1 := hx1 x hx1' j hj1 hj2
  have e2 := hx2 x hx2' j hj1 hj2
  have e3 := hx3 x hx3' j hj1 hj2
  have e5 := hx5 x hx5' j hj1 hj2
  obtain ⟨hL2, hsb⟩ := hx6 x hx6'
  have hr'R : (r' : ℝ) ≤ R * Real.log (Real.log (x : ℝ)) := by
    rw [hr'def, rp_cast j (varpi b) hj1]; exact hj2
  obtain ⟨hm, hαR⟩ := alpha_le_Rq b R hR flat hL2 hsb hr'R
  have hα0 : 0 ≤ (r' : ℝ) / mb b x := div_nonneg (Nat.cast_nonneg _) hm.le
  obtain ⟨hEb, -⟩ := hE' flat b hb hRC
  obtain ⟨-, hA0, hA1⟩ := hEb ((r' : ℝ) / mb b x) hα0 hαR
  generalize hAdef : Afun flat b ((r' : ℝ) / mb b x) = A at hA0 hA1 e5 ⊢
  have hApos : 0 ≤ A := le_trans (by positivity) hA0
  have hT0K : (1 - η) * A ≤ K1 := by
    have : (1 - η) * A ≤ 1 * A := mul_le_mul_of_nonneg_right (by linarith) hApos
    linarith
  have hH : 0 ≤ Hstar b x r' := by
    unfold Hstar
    have hm' : 0 ≤ mb b x := hm.le
    have := Sb_nonneg b
    positivity
  generalize hHdef : Hstar b x r' = H at hH ⊢
  have hHL : HL b x (j - 1 - varpi b) = H * Real.log (x : ℝ) := by
    unfold HL; rw [← hHdef]
  rw [hHL] at e1 e2 e3 e5
  generalize hLdef : Real.log (x : ℝ) = L at e1 e2 e3 e5
  have hLbig : (K1 + 1) * (-Real.log η) / (ε0 / 2) - Real.log η ≤ L := hLdef ▸ hx7 x hx7'
  have hLbig2 : 1 - Real.log η ≤ L := hLdef ▸ hx8 x hx8'
  have hlogη : Real.log η ≤ 0 := Real.log_nonpos hη.le (by linarith)
  have hLpos : 0 < L + Real.log η := by linarith
  have hL : 0 < L := by linarith
  have hsmall : (K1 + 1) * (L - (L + Real.log η)) ≤ ε0 / 2 * (L + Real.log η) := by
    have h : (K1 + 1) * (-Real.log η) / (ε0 / 2) ≤ L + Real.log η := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hW0 : ∀ n, 0 ≤ W n := fun n => Wfun_nonneg _ _ _ _ _ _ _ _ n
  have hYL : (∑ p ∈ primesI η x, Real.log (p : ℝ) * W (shiftNat b p)) ≤
      L * ∑ p ∈ primesI η x, W (shiftNat b p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro p hp
    rw [← hLdef]
    exact mul_le_mul_of_nonneg_right (log_primesI η hη x p hp).2 (hW0 _)
  have hYc : (L + Real.log η) * (∑ p ∈ primesI η x, W (shiftNat b p)) ≤
      ∑ p ∈ primesI η x, Real.log (p : ℝ) * W (shiftNat b p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro p hp
    rw [← hLdef]
    exact mul_le_mul_of_nonneg_right (log_primesI η hη x p hp).1 (hW0 _)
  generalize hXdef : (∑ p ∈ primesI η x, Real.log (p : ℝ) * W (shiftNat b p)) = X at hYL hYc
  have e1x : |X - Mfun flat lam η b x k j| ≤ ε' * (H * L) := by rw [← hXdef]; exact e1
  generalize Mfun flat lam η b x k j = M at e1x e2 e3
  generalize Sj flat η b x j = S at e2 e3 e5
  have hlam1 : lam⁻¹ ≤ lam⁻¹ ^ 2 := by
    have : 1 ≤ lam⁻¹ := by rw [one_le_inv₀ hl]; linarith
    rw [sq]; exact le_mul_of_one_le_left (by positivity) this
  have he0 : 0 ≤ K * Real.exp (-γ * (r' : ℝ) / 3) + K * lam⁻¹ * Real.exp (-1 / (3 * lam)) := by
    have : 0 ≤ lam⁻¹ := by positivity
    positivity
  have heerr : K * Real.exp (-γ * (r' : ℝ) / 3) + K * lam⁻¹ * Real.exp (-1 / (3 * lam)) ≤
      errOf K γ lam r' := by
    unfold errOf
    have : K * lam⁻¹ * Real.exp (-1 / (3 * lam)) ≤ K * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left hlam1 (by linarith)
    linarith
  generalize K * Real.exp (-γ * (r' : ℝ) / 3) + K * lam⁻¹ * Real.exp (-1 / (3 * lam)) = e
    at he0 heerr e3
  have e1' := abs_le.mp e1x
  have e5' := abs_le.mp e5
  have hHLnn : 0 ≤ H * L := mul_nonneg hH hL.le
  have hXu : X ≤ ((1 - η) * A + ε0 / 2) * (H * L) := by
    have h3 : ε' * (H * L) = ε0 / 6 * (H * L) := by rw [hε']
    linarith [e1'.2, e5'.2, e2]
  have hXl : ((1 - η) * A - e - ε0 / 2) * (H * L) ≤ X := by
    have h3 : ε' * (H * L) = ε0 / 6 * (H * L) := by rw [hε']
    linarith [e1'.1, e5'.1, e3]
  have hfin := step6_core hL hLpos (by linarith) hH hT0K he0 hε0p hsmall hYL hYc hXu hXl hε01
  refine le_trans hfin ?_
  apply mul_le_mul_of_nonneg_right _ hH
  linarith

end

end KcSatheShift
