import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110A
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110Bridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core

/-!
# Step 1 of Proposition 11.10 (KOP): `BlkA1` from Proposition 11.8

Proposition 11.8 (`Prop118Stmt`) is applied to every chain `J`, with `A_J` (admissible and
satisfying Hypothesis H by `bridge_AJ`, Lemma 11.7(ii)) and `c⋆ = c⋆•_J`, and summed over the
at most `B^k ≤ L₂^k` chains. The error `L₂^k N L^(-κ-2)` is `o(H⋆ L)`, because
`H⋆ L ≥ N L^(-κ-1)` with `κ = R log(2R+2)` (this is (11.6)).
-/

namespace KcSatheTarget

noncomputable section

open Finset Filter
open scoped BigOperators Classical

namespace KOP

/-! ## Constants -/

lemma C2_ge_half : (1/2:ℝ) ≤ C2 := by
  have hs : Function.mulSupport (fun p : ℕ =>
      if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1) ⊆ {p : ℕ | Nat.Prime p} := by
    intro p hp
    by_contra h
    apply hp
    simp only [Set.mem_setOf_eq] at h
    simp [h]
  have h1 : C2 = ∏' p : Nat.Primes, (if Nat.Prime (p:ℕ) ∧ 2 < (p:ℕ)
      then 1 - 1/(((p:ℕ):ℝ)-1)^2 else 1) := by
    unfold C2
    exact (tprod_subtype_eq_of_mulSupport_subset hs).symm
  have h2 : C2 = ChenCore.twinConst := by
    rw [h1]
    unfold ChenCore.twinConst
    exact tprod_congr fun p => by simp [p.2]
  rw [h2]
  exact ChenCore.twinConst_ge_half

lemma Sstar_ge_one (N : ℕ) : 1 ≤ Sstar N := by
  unfold Sstar
  have hprod : (1:ℝ) ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2) := by
    apply Finset.one_le_prod₀
    intro p hp
    have hp2 : (2:ℝ) < (p:ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hC := C2_ge_half
  nlinarith

/-- (11.6): `m^r / r! ≥ exp(-κ L₂)` with `κ = R log(2R+2)`, once `m ≥ L₂/2`. -/
lemma T_lower (R : ℝ) (hR : 0 < R) {m L2 : ℝ} (r : ℕ) (hr1 : 1 ≤ r) (hrR : (r:ℝ) ≤ R * L2)
    (hm : L2 / 2 ≤ m) :
    Real.exp (-(R * Real.log (2 * R + 2)) * L2) ≤ m ^ r / (Nat.factorial r : ℝ) := by
  set c : ℝ := 1 / (2 * R + 2) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by rw [hc, div_le_one (by linarith)]; linarith
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr1
  have hL2 : 0 ≤ L2 := by
    by_contra h; push Not at h
    have : R * L2 < 0 := mul_neg_of_pos_of_neg hR h
    linarith
  -- `r c ≤ m`
  have hrc : (r:ℝ) * c ≤ m := by
    have h1 : (r:ℝ) * c ≤ R * L2 * c := mul_le_mul_of_nonneg_right hrR hc0.le
    have h2 : R * L2 * c ≤ L2 / 2 := by
      rw [hc, mul_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  -- `r! ≤ r^r`
  have hfac : (Nat.factorial r : ℝ) ≤ (r:ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
  have hfac0 : (0:ℝ) < Nat.factorial r := by exact_mod_cast Nat.factorial_pos r
  have hstep1 : c ^ r ≤ m ^ r / (Nat.factorial r : ℝ) := by
    rw [le_div_iff₀ hfac0]
    calc c ^ r * (Nat.factorial r : ℝ) ≤ c ^ r * (r:ℝ) ^ r :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = ((r:ℝ) * c) ^ r := by ring
      _ ≤ m ^ r := pow_le_pow_left₀ (by positivity) hrc r
  have hstep2 : Real.exp (-(R * Real.log (2 * R + 2)) * L2) ≤ c ^ r := by
    have hlogc : Real.log c = -Real.log (2 * R + 2) := by
      rw [hc, one_div, Real.log_inv]
    have hlogc0 : Real.log c ≤ 0 := Real.log_nonpos hc0.le hc1
    rw [← Real.exp_log (pow_pos hc0 r), Real.log_pow, Real.exp_le_exp, hlogc]
    have : (r:ℝ) * Real.log (2 * R + 2) ≤ R * L2 * Real.log (2 * R + 2) :=
      mul_le_mul_of_nonneg_right hrR (Real.log_nonneg (by linarith))
    nlinarith
  linarith

/-- `B ≤ L₂` -/
lemma BOf_le (Bs : ℝ) (N : ℕ) (hL : 1 ≤ Real.log (N:ℝ)) (hlam : 1 ≤ lam0Of Bs N) :
    (BOf Bs N : ℝ) ≤ Real.log (Real.log (N:ℝ)) := by
  unfold BOf
  set L := Real.log (N:ℝ)
  have hL2 : 0 ≤ Real.log L := Real.log_nonneg hL
  set x := Real.log (L ^ ((1:ℝ)/100) / lam0Of Bs N) / Real.log 2 with hx
  by_cases h0 : 0 ≤ x
  · refine le_trans (Nat.floor_le h0) ?_
    have hLp : 0 < L ^ ((1:ℝ)/100) := Real.rpow_pos_of_pos (by linarith) _
    have h1 : Real.log (L ^ ((1:ℝ)/100) / lam0Of Bs N) ≤ Real.log (L ^ ((1:ℝ)/100)) := by
      apply Real.log_le_log (div_pos hLp (by linarith))
      exact div_le_self hLp.le hlam
    rw [Real.log_rpow (by linarith)] at h1
    have hlog2 : (1/2:ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    rw [hx, div_le_iff₀ (by linarith)]
    nlinarith
  · push Not at h0
    rw [Nat.floor_eq_zero.mpr (by linarith)]
    simpa using hL2

/-! ## The weights `c⋆_J` -/

lemma gJ_le_one (lam0 : ℝ) (N B : ℕ) (J : Finset ℕ) (h : ℕ) : gJ lam0 N B J h ≤ 1 := by
  unfold gJ
  apply mul_le_one₀
  · apply Finset.prod_le_one₀
    · intro i _; split_ifs <;> norm_num
    · intro i _; split_ifs <;> norm_num
  · apply Finset.prod_nonneg; intro i _; positivity
  · apply Finset.prod_le_one₀
    · intro i _; positivity
    · intro i _
      rw [div_le_one (by positivity)]
      have : (0:ℝ) ≤ (omegaI lam0 N i h : ℝ) := Nat.cast_nonneg _
      linarith

lemma cStar_abs_le (flat : Bool) (lam0 : ℝ) (N B k r : ℕ) (J : Finset ℕ) (d : ℕ) :
    |cStar flat lam0 N B k r J d| ≤ 1 := by
  rw [abs_of_nonneg (cStar_nonneg _ _ _ _ _ _ _ _)]
  unfold cStar
  have := gJ_le_one lam0 N B J d
  split_ifs
  · rw [mul_one]; exact this
  · rw [mul_zero]; norm_num
  · rw [mul_one]; exact this
  · norm_num

lemma cStar_coprime (flat : Bool) (lam0 : ℝ) (N B k r : ℕ) (J : Finset ℕ) (d : ℕ)
    (h : cStar flat lam0 N B k r J d ≠ 0) : Nat.Coprime d N := by
  unfold cStar at h
  split_ifs at h with hc
  · exact hc.2
  · exact hc.2
  · exact hc.2
  · exact absurd rfl h

/-! ## Eventual inequalities -/

lemma ev_logpow_small (k : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → 1 ≤ Real.log (N:ℝ) ∧
      Real.log (Real.log (N:ℝ)) ^ k ≤ c * Real.log (N:ℝ) := by
  have ho := (Real.isLittleO_pow_log_id_atTop (n := k)).bound hc
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hev := hlog.eventually (ho.and (eventually_ge_atTop (1:ℝ)))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN0 N hN
  simp only [Function.comp, id] at h1 h2
  refine ⟨h2, ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ Real.log N)] at h1
  exact le_trans (le_abs_self _) h1

/-- `card(chains) ≤ L₂^k` -/
lemma card_chains_le (k B : ℕ) (L2 : ℝ) (hB : (B:ℝ) ≤ L2) :
    ((chains k B).card : ℝ) ≤ L2 ^ k := by
  have h1 : (chains k B).card ≤ B ^ k := by
    unfold chains
    refine le_trans (Finset.card_filter_le _ _) ?_
    rw [Finset.card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.choose_le_pow B k
  calc ((chains k B).card : ℝ) ≤ ((B ^ k : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (B:ℝ) ^ k := by push_cast; ring
    _ ≤ L2 ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hB k

/-! ## Step 1 -/

/-- the left side of (11.15) as a sum over the chains -/
lemma sum_lhs_chains (flat : Bool) (lam η Bs : ℝ) (N k j : ℕ) :
    (∑ p ∈ primesI η N, Real.log (p:ℝ) *
        Wfun flat lam (lam0Of Bs N) N (BOf Bs N) k (j - 1) (N - p)) =
      ∑ J ∈ chains k (BOf Bs N), lhs118 lam η N (AJ (lam0Of Bs N) N J)
        (cStar flat (lam0Of Bs N) N (BOf Bs N) k (j - 1) J) := by
  unfold Wfun lhs118
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

end KOP

open KOP

theorem blkA1_of (h118 : Prop118Stmt) : BlkA1 := by
  intro R hR
  set κ : ℝ := R * Real.log (2 * R + 2) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith))
  obtain ⟨k, hk, hB⟩ := bridge_AJ (κ + 3) (by linarith)
  refine ⟨k, hk, fun η hη hη4 lam hl hl8 => ?_⟩
  obtain ⟨B₂, hB₂, hB'⟩ := hB lam hl (by linarith)
  refine ⟨max B₂ 4, le_max_right _ _, fun Bs hBs ε hε => ?_⟩
  have hBs4 : 4 ≤ Bs := le_trans (le_max_right _ _) hBs
  obtain ⟨Nb, hNb⟩ := hB' Bs (le_trans (le_max_left _ _) hBs) η hη (by linarith)
  obtain ⟨C, hC, Np, hNp⟩ := h118 η hη (by linarith) (99/100) (by norm_num) (by norm_num)
    lam hl hl8 (κ + 3) (by linarith) (κ + 3) (by linarith)
  obtain ⟨Ns, hNs⟩ := sN_small (1/2) (by norm_num)
  obtain ⟨Nl, hNl⟩ := ev_logpow_small k (ε / (2 * C)) (by positivity)
  refine ⟨max (max Nb Np) (max Ns Nl), ?_⟩
  intro N hN flat j hj1 hj2
  have hNb' : Nb ≤ N := by omega
  have hNp' : Np ≤ N := by omega
  have hNs' : Ns ≤ N := by omega
  have hNl' : Nl ≤ N := by omega
  obtain ⟨hL2one, hsN, -⟩ := hNs N hNs'
  obtain ⟨hL1, hLk⟩ := hNl N hNl'
  set L := Real.log (N:ℝ) with hL
  set L2 := Real.log L with hL2
  have hL0 : 0 < L := by linarith
  have hNpos : (0:ℝ) < N := by
    by_contra h; push Not at h
    have : (N:ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [hL, this, Real.log_zero] at hL1; linarith
  -- the chains
  have hlam0 : 1 ≤ lam0Of Bs N := by
    unfold lam0Of; nlinarith
  have hBL : (BOf Bs N : ℝ) ≤ L2 := BOf_le Bs N hL1 hlam0
  have hcard := card_chains_le k (BOf Bs N) L2 hBL
  -- per chain
  set P : ℝ := L ^ (-κ) with hP
  have hPpos : 0 < P := Real.rpow_pos_of_pos hL0 _
  have hpow1 : L ^ (1 - (κ + 3)) = P / L ^ 2 := by
    rw [show (1 - (κ + 3)) = -κ + (-2:ℝ) by ring, Real.rpow_add hL0, Real.rpow_neg hL0.le (2:ℝ),
      Real.rpow_two, div_eq_mul_inv]
  have hpow2 : L ^ (-(κ + 3)) ≤ P / L ^ 2 := by
    rw [show (-(κ + 3)) = -κ + (-3:ℝ) by ring, Real.rpow_add hL0, Real.rpow_neg hL0.le (3:ℝ),
      div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hPpos.le
    have h3 : L ^ (3:ℝ) = L ^ 3 := by exact_mod_cast Real.rpow_natCast L 3
    rw [h3]
    apply inv_anti₀ (by positivity)
    nlinarith
  have hchain : ∀ J ∈ chains k (BOf Bs N),
      |lhs118 lam η N (AJ (lam0Of Bs N) N J) (cStar flat (lam0Of Bs N) N (BOf Bs N) k (j - 1) J) -
        rhs118 lam η N (AJ (lam0Of Bs N) N J) (cStar flat (lam0Of Bs N) N (BOf Bs N) k (j - 1) J)|
        ≤ 2 * C * (N:ℝ) * (P / L ^ 2) := by
    intro J hJ
    obtain ⟨hAdm, hHyp⟩ := hNb N hNb' J hJ
    have h := hNp N hNp' _ hAdm hHyp (cStar flat (lam0Of Bs N) N (BOf Bs N) k (j - 1) J)
      (fun d => cStar_abs_le _ _ _ _ _ _ _ d) (fun d hd => cStar_coprime _ _ _ _ _ _ _ d hd)
    rw [hpow1] at h
    have h2 : C * (N:ℝ) * L ^ (-(κ + 3)) ≤ C * (N:ℝ) * (P / L ^ 2) :=
      mul_le_mul_of_nonneg_left hpow2 (by positivity)
    linarith
  -- sum over the chains
  have hdiff : |(∑ p ∈ primesI η N, Real.log (p:ℝ) *
        Wfun flat lam (lam0Of Bs N) N (BOf Bs N) k (j - 1) (N - p)) - Mfun flat lam η Bs N k j|
      ≤ ((chains k (BOf Bs N)).card : ℝ) * (2 * C * (N:ℝ) * (P / L ^ 2)) := by
    rw [sum_lhs_chains, Mfun, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum hchain) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  refine le_trans hdiff ?_
  -- the lower bound for `H⋆ L`
  set r' := j - 1 - varpi N with hr'
  have hr1 : 1 ≤ r' := hj1
  have hr'R : (r' : ℝ) ≤ R * L2 := by
    have := rp_cast j (varpi N) hj1
    rw [this]; exact hj2
  have hm : L2 / 2 ≤ mN N := by unfold mN; rw [← hL, ← hL2]; linarith
  have hT := T_lower R hR r' hr1 hr'R hm
  have hexpP : Real.exp (-κ * L2) = P := by
    rw [hP, Real.rpow_def_of_pos hL0, hL2]; ring_nf
  rw [show -(R * Real.log (2 * R + 2)) = -κ by rw [hκ], hexpP] at hT
  have hHL : P * (N:ℝ) / L ≤ HL N r' := by
    have hS := Sstar_ge_one N
    have hfac0 : (0:ℝ) < Nat.factorial r' := by exact_mod_cast Nat.factorial_pos r'
    have hT' : P * (Nat.factorial r' : ℝ) ≤ mN N ^ r' := by
      rw [le_div_iff₀ hfac0] at hT; exact hT
    have hm0 : 0 ≤ mN N ^ r' := le_trans (by positivity) hT'
    have heq : HL N r' = Sstar N * (N:ℝ) * mN N ^ r' / ((Nat.factorial r' : ℝ) * L) := by
      unfold HL Hstar
      rw [← hL]
      field_simp
    rw [heq, div_le_div_iff₀ hL0 (by positivity)]
    have h1 : P * (Nat.factorial r' : ℝ) * ((N:ℝ) * L) ≤ mN N ^ r' * ((N:ℝ) * L) :=
      mul_le_mul_of_nonneg_right hT' (by positivity)
    have h2 : mN N ^ r' * ((N:ℝ) * L) ≤ Sstar N * (mN N ^ r' * ((N:ℝ) * L)) :=
      le_mul_of_one_le_left (by positivity) hS
    calc P * (N:ℝ) * ((Nat.factorial r' : ℝ) * L)
        = P * (Nat.factorial r' : ℝ) * ((N:ℝ) * L) := by ring
      _ ≤ Sstar N * (mN N ^ r' * ((N:ℝ) * L)) := h1.trans h2
      _ = Sstar N * (N:ℝ) * mN N ^ r' * L := by ring
  -- combine
  have hkey : ((chains k (BOf Bs N)).card : ℝ) * (2 * C) ≤ ε * L := by
    have : L2 ^ k * (2 * C) ≤ ε / (2 * C) * L * (2 * C) :=
      mul_le_mul_of_nonneg_right hLk (by positivity)
    have h2 : ε / (2 * C) * L * (2 * C) = ε * L := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hcard (by positivity : (0:ℝ) ≤ 2 * C)]
  calc ((chains k (BOf Bs N)).card : ℝ) * (2 * C * (N:ℝ) * (P / L ^ 2))
      = ((chains k (BOf Bs N)).card : ℝ) * (2 * C) * (P * (N:ℝ) / L ^ 2) := by ring
    _ ≤ ε * L * (P * (N:ℝ) / L ^ 2) := mul_le_mul_of_nonneg_right hkey (by positivity)
    _ = ε * (P * (N:ℝ) / L) := by field_simp
    _ ≤ ε * HL N r' := mul_le_mul_of_nonneg_left hHL hε.le

end

end KcSatheTarget
