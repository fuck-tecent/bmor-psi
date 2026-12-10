import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.Spec
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop118
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110
import Conjectures.Goldbach.KcOmegaSatheTarget.Convert

/-!
# Part (A) of `Blk1110All`: Proposition 11.10 / (11.20) at the target (KOP)

`Blk1110A` is the marked-part formula (11.20). Its proof is split as in the paper:
* `BlkA1`  : Step 1 (Proposition 11.8 for every chain, summed over the chains):
             `Σ_p log p W(N-p) = M + o(H L)`, with `M = Mfun` the sum of the main terms.
* `BlkA2U` : Steps 2--3, `M ≤ Σ_{n ∈ I, Ω(n) = j} r•(n) + o(H L)`.
* `BlkA2L` : Step 4, `Σ_{n ∈ I, Ω(n) = j} r•(n) ≤ M + (K e^(-γ r'/3) + K λ⁻¹ e^(-1/(3λ)) + o(1)) H L`.
* `BlkA5`  : Step 5, `Σ_{n ∈ I, Ω(n) = j} r•(n) = (1 - 2η) A•(α) H L + o(H L)` (Lemma 11.3).
The assembly `blk1110A_of_blocks` (Step 6 and the passage from `log p` to `1`) is proved here.
-/

namespace KcSatheTarget

noncomputable section

open Finset Filter
open scoped BigOperators Classical

/-! `Blk1110A` itself is stated in Prop1110.lean (with `errOf`). -/

/-! ## Objects of the proof -/

/-- `H⋆ L` -/
def HL (N r' : ℕ) : ℝ := Hstar N r' * Real.log (N:ℝ)

/-- `M = Σ_J Σ_a Σ_d c⋆_J(d) S(N; ad) π^λ_{ad}(I)`, the sum of the main terms of (11.8) -/
def Mfun (flat : Bool) (lam η Bs : ℝ) (N k j : ℕ) : ℝ :=
  ∑ J ∈ chains k (BOf Bs N), rhs118 lam η N (AJ (lam0Of Bs N) N J)
    (cStar flat (lam0Of Bs N) N (BOf Bs N) k (j - 1) J)

/-- `S*(N) r•(n)` -/
def rSel (flat : Bool) (N n : ℕ) : ℝ :=
  if flat then (if Squarefree n then (1:ℝ) else 0) * SNe N n else SNe N n

/-- `S*(N) Σ_{n ∈ I, Ω(n) = j} r•(n)` -/
def Sj (flat : Bool) (η : ℝ) (N j : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => η * (N:ℝ) ≤ (n:ℝ) ∧ (n:ℝ) ≤ (1 - η) * (N:ℝ) ∧
    ArithmeticFunction.cardFactors n = j), rSel flat N n

/-! ## The blocks -/

/-- Step 1 (Proposition 11.8 for every chain, Lemma 11.7(ii)). -/
def BlkA1 : Prop :=
  ∀ R : ℝ, 0 < R → ∃ k : ℕ, 1 ≤ k ∧
    ∀ η : ℝ, 0 < η → η ≤ 1/4 → ∀ lam : ℝ, 0 < lam → lam ≤ 1/8 →
    ∃ Bs0 : ℝ, 4 ≤ Bs0 ∧ ∀ Bs : ℝ, Bs0 ≤ Bs → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (flat : Bool),
    ∀ j : ℕ, 1 ≤ j - 1 - varpi N → ((j : ℝ) - 1 - (varpi N : ℝ)) ≤ R * Real.log (Real.log (N:ℝ)) →
      |(∑ p ∈ primesI η N, Real.log (p:ℝ) *
          Wfun flat lam (lam0Of Bs N) N (BOf Bs N) k (j - 1) (N - p)) - Mfun flat lam η Bs N k j|
        ≤ ε * HL N (j - 1 - varpi N)

/-- Steps 2--3 (upper bound for `M`). -/
def BlkA2U : Prop :=
  ∀ R : ℝ, 0 < R → ∀ k : ℕ, 1 ≤ k →
    ∀ η : ℝ, 0 < η → η ≤ 1/4 → ∀ lam : ℝ, 0 < lam → lam ≤ 1/8 →
    ∃ Bs0 : ℝ, 4 ≤ Bs0 ∧ ∀ Bs : ℝ, Bs0 ≤ Bs → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (flat : Bool), DivCond flat R N →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi N → ((j : ℝ) - 1 - (varpi N : ℝ)) ≤ R * Real.log (Real.log (N:ℝ)) →
      Mfun flat lam η Bs N k j ≤ Sj flat η N j + ε * HL N (j - 1 - varpi N)

/-- Step 4 (lower bound for `M`; the sets `V_i` of (11.19), Lemmas 11.5(c) and 11.6). -/
def BlkA2L : Prop :=
  ∀ R : ℝ, 0 < R → ∀ k : ℕ, 1 ≤ k → ∃ γ : ℝ, 0 < γ ∧ ∃ K : ℝ, 1 ≤ K ∧
    ∀ η : ℝ, 0 < η → η ≤ 1/4 → ∀ lam : ℝ, 0 < lam → lam ≤ 1/8 →
    ∃ Bs0 : ℝ, 4 ≤ Bs0 ∧ ∀ Bs : ℝ, Bs0 ≤ Bs → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (flat : Bool), DivCond flat R N →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi N → ((j : ℝ) - 1 - (varpi N : ℝ)) ≤ R * Real.log (Real.log (N:ℝ)) →
      Sj flat η N j ≤ Mfun flat lam η Bs N k j +
        (K * Real.exp (-γ * ((j - 1 - varpi N : ℕ) : ℝ) / 3) + K * lam⁻¹ * Real.exp (-1 / (3 * lam)) + ε)
          * HL N (j - 1 - varpi N)

/-- Step 5 (Lemma 11.3 at the two end points of `I`). -/
def BlkA5 : Prop :=
  ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η → η ≤ 1/4 → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (flat : Bool), DivCond flat R N →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi N → ((j : ℝ) - 1 - (varpi N : ℝ)) ≤ R * Real.log (Real.log (N:ℝ)) →
      |Sj flat η N j - (1 - 2 * η) * Afun flat N (((j - 1 - varpi N : ℕ) : ℝ) / mN N) *
          HL N (j - 1 - varpi N)| ≤ ε * HL N (j - 1 - varpi N)

/-! ## Elementary facts -/

namespace KOP

lemma gJ_nonneg (lam0 : ℝ) (N B : ℕ) (J : Finset ℕ) (h : ℕ) : 0 ≤ gJ lam0 N B J h := by
  unfold gJ
  apply mul_nonneg
  · apply Finset.prod_nonneg; intro i _; split_ifs <;> norm_num
  · apply Finset.prod_nonneg; intro i _; positivity

lemma cStar_nonneg (flat : Bool) (lam0 : ℝ) (N B k r : ℕ) (J : Finset ℕ) (d : ℕ) :
    0 ≤ cStar flat lam0 N B k r J d := by
  unfold cStar
  have := gJ_nonneg lam0 N B J d
  split_ifs <;> simp only [mul_one, mul_zero, le_refl, this]

lemma cLam_nonneg (lam : ℝ) (N : ℕ) (cs : ℕ → ℝ) (hcs : ∀ d, 0 ≤ cs d) (n : ℕ) :
    0 ≤ cLam lam N cs n := by
  unfold cLam; split_ifs
  · exact hcs _
  · exact le_refl _

lemma Wfun_nonneg (flat : Bool) (lam lam0 : ℝ) (N B k r n : ℕ) :
    0 ≤ Wfun flat lam lam0 N B k r n := by
  unfold Wfun
  apply Finset.sum_nonneg; intro J _
  apply Finset.sum_nonneg; intro a _
  exact cLam_nonneg _ _ _ (cStar_nonneg _ _ _ _ _ _ _) _

lemma rp_cast (j v : ℕ) (h : 1 ≤ j - 1 - v) : (((j - 1 - v : ℕ) : ℝ)) = (j:ℝ) - 1 - (v:ℝ) := by
  have h1 : v ≤ j - 1 := by omega
  have h2 : 1 ≤ j := by omega
  rw [Nat.cast_sub h1, Nat.cast_sub h2]
  simp

/-- `log N` beats any fixed constant -/
lemma ev_log_ge (c : ℝ) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → c ≤ Real.log (N:ℝ) := by
  have h := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop c)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp h
  exact ⟨N0, fun N hN => hN0 N hN⟩

/-- `log p` on the primes of `I` -/
lemma log_primesI (η : ℝ) (hη : 0 < η) (N p : ℕ) (hp : p ∈ primesI η N) :
    Real.log (N:ℝ) + Real.log η ≤ Real.log (p:ℝ) ∧ Real.log (p:ℝ) ≤ Real.log (N:ℝ) := by
  unfold primesI at hp
  rw [Finset.mem_filter, Finset.mem_range] at hp
  obtain ⟨hpN, hpr, h1, _⟩ := hp
  have hp0 : (0:ℝ) < p := by exact_mod_cast hpr.pos
  have hN0 : (0:ℝ) < N := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le p) hpN)
  constructor
  · rw [← Real.log_mul hN0.ne' hη.ne', mul_comm]
    exact Real.log_le_log (by positivity) h1
  · exact Real.log_le_log hp0 (by exact_mod_cast hpN.le)

/-- the final real-variable step: from `X = Σ log p W` to `Y = Σ W` -/
lemma step6_core {X Y L c H T0 e ε K1 : ℝ} (hL : 0 < L) (hc : 0 < c) (hcL : c ≤ L)
    (hH : 0 ≤ H) (hT0 : T0 ≤ K1) (he : 0 ≤ e) (hε : 0 < ε)
    (hsmall : (K1 + 1) * (L - c) ≤ ε / 2 * c)
    (hYL : X ≤ L * Y) (hYc : c * Y ≤ X)
    (hXu : X ≤ (T0 + ε / 2) * (H * L)) (hXl : (T0 - e - ε / 2) * (H * L) ≤ X)
    (hε1 : ε ≤ 1) :
    |Y - H * T0| ≤ (e + ε) * H := by
  rw [abs_le]
  constructor
  · -- lower bound
    have h1 : (T0 - e - ε / 2) * H * L ≤ Y * L := by nlinarith
    have h2 : (T0 - e - ε / 2) * H ≤ Y := le_of_mul_le_mul_right h1 hL
    nlinarith
  · -- upper bound
    have hLc : 0 ≤ L - c := by linarith
    have h3 : (T0 + ε / 2) * (L - c) ≤ (K1 + 1) * (L - c) :=
      mul_le_mul_of_nonneg_right (by linarith) hLc
    have h4 : (T0 + ε / 2) * L ≤ (T0 + ε) * c := by nlinarith
    have h5 : c * Y ≤ c * ((T0 + ε) * H) := by
      have := mul_le_mul_of_nonneg_left h4 hH
      nlinarith
    have h6 : Y ≤ (T0 + ε) * H := le_of_mul_le_mul_left h5 hc
    nlinarith

end KOP

open KOP

/-! ## Assembly -/

theorem blk1110A_of_blocks (h1 : BlkA1) (h2u : BlkA2U) (h2l : BlkA2L) (h5 : BlkA5)
    (hE : BlkEuler) : Blk1110A := by
  intro R hR
  obtain ⟨k, hk, h1'⟩ := h1 R hR
  obtain ⟨γ, hγ, K, hK, h2l'⟩ := h2l R hR k hk
  obtain ⟨K1, hK1, hE'⟩ := hE R hR
  refine ⟨k, hk, γ, hγ, K, hK, ?_⟩
  intro η hη hη4 lam hl hl8
  obtain ⟨B1, hB1, h1''⟩ := h1' η hη hη4 lam hl hl8
  obtain ⟨B2, hB2, h2u''⟩ := h2u R hR k hk η hη hη4 lam hl hl8
  obtain ⟨B3, hB3, h2l''⟩ := h2l' η hη hη4 lam hl hl8
  refine ⟨max (max B1 B2) B3, le_trans hB1 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro Bs hBs ε hε
  have hBs1 : B1 ≤ Bs := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hBs
  have hBs2 : B2 ≤ Bs := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hBs
  have hBs3 : B3 ≤ Bs := le_trans (le_max_right _ _) hBs
  set ε0 : ℝ := min ε 1 with hε0
  have hε0p : 0 < ε0 := lt_min hε one_pos
  have hε01 : ε0 ≤ 1 := min_le_right _ _
  have hε0e : ε0 ≤ ε := min_le_left _ _
  set ε' : ℝ := ε0 / 6 with hε'
  have hε'p : 0 < ε' := by positivity
  obtain ⟨N1, hN1⟩ := h1'' Bs hBs1 ε' hε'p
  obtain ⟨N2, hN2⟩ := h2u'' Bs hBs2 ε' hε'p
  obtain ⟨N3, hN3⟩ := h2l'' Bs hBs3 ε' hε'p
  obtain ⟨N5, hN5⟩ := h5 R hR η hη hη4 ε' hε'p
  obtain ⟨N6, hN6⟩ := sN_small ((Qr R - R) / Qr R) (by
    have := R_lt_Qr R
    apply div_pos (by linarith) (by linarith))
  obtain ⟨N7, hN7⟩ := ev_log_ge ((K1 + 1) * (-Real.log η) / (ε0 / 2) - Real.log η)
  obtain ⟨N8, hN8⟩ := ev_log_ge (1 - Real.log η)
  refine ⟨max (max (max N1 N2) (max N3 N5)) (max (max N6 N7) (max N8 1)), ?_⟩
  intro N hN flat hdiv j hj1 hj2
  have hNa : N1 ≤ N ∧ N2 ≤ N ∧ N3 ≤ N ∧ N5 ≤ N ∧ N6 ≤ N ∧ N7 ≤ N ∧ N8 ≤ N ∧ 1 ≤ N := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  obtain ⟨hNa1, hNa2, hNa3, hNa5, hNa6, hNa7, hNa9, hNa8⟩ := hNa
  intro r' W
  -- the blocks at `N`
  have e1 := hN1 N hNa1 flat j hj1 hj2
  have e2 := hN2 N hNa2 flat hdiv j hj1 hj2
  have e3 := hN3 N hNa3 flat hdiv j hj1 hj2
  have e5 := hN5 N hNa5 flat hdiv j hj1 hj2
  -- the size of `α` and the bounds for `A`
  obtain ⟨hL2, hsN, -⟩ := hN6 N hNa6
  have hr'R : (r' : ℝ) ≤ R * Real.log (Real.log (N:ℝ)) := by
    have := rp_cast j (varpi N) hj1
    rw [this]; exact hj2
  obtain ⟨hm, hαR⟩ := alpha_le R hR flat hL2 hsN hr'R
  have hα0 : 0 ≤ (r' : ℝ) / mN N := div_nonneg (Nat.cast_nonneg _) hm.le
  obtain ⟨hEb, -⟩ := hE' flat N hNa8 hdiv
  obtain ⟨-, hA0, hA1⟩ := hEb ((r' : ℝ) / mN N) hα0 hαR
  generalize hAdef : Afun flat N ((r' : ℝ) / mN N) = A at hA0 hA1 e5 ⊢
  have hApos : 0 ≤ A := le_trans (by positivity) hA0
  have hT0K : (1 - 2 * η) * A ≤ K1 := by
    have : (1 - 2 * η) * A ≤ 1 * A := mul_le_mul_of_nonneg_right (by linarith) hApos
    linarith
  -- `H ≥ 0`
  have hH : 0 ≤ Hstar N r' := by
    unfold Hstar
    have hm' : 0 ≤ mN N := hm.le
    have := Sstar_nonneg N
    positivity
  generalize hHdef : Hstar N r' = H at hH ⊢
  have hHL : HL N (j - 1 - varpi N) = H * Real.log (N:ℝ) := by
    unfold HL; rw [← hHdef]
  rw [hHL] at e1 e2 e3 e5
  -- `log N`
  generalize hLdef : Real.log (N:ℝ) = L at e1 e2 e3 e5
  have hLbig : (K1 + 1) * (-Real.log η) / (ε0 / 2) - Real.log η ≤ L := hLdef ▸ hN7 N hNa7
  have hLbig2 : 1 - Real.log η ≤ L := hLdef ▸ hN8 N hNa9
  have hlogη : Real.log η ≤ 0 := Real.log_nonpos hη.le (by linarith)
  have hLpos : 0 < L + Real.log η := by linarith
  have hL : 0 < L := by linarith
  have hsmall : (K1 + 1) * (L - (L + Real.log η)) ≤ ε0 / 2 * (L + Real.log η) := by
    have h : (K1 + 1) * (-Real.log η) / (ε0 / 2) ≤ L + Real.log η := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  -- the two sums
  have hW0 : ∀ n, 0 ≤ W n := fun n => Wfun_nonneg _ _ _ _ _ _ _ n
  have hYL : (∑ p ∈ primesI η N, Real.log (p:ℝ) * W (N - p)) ≤ L * ∑ p ∈ primesI η N, W (N - p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro p hp
    rw [← hLdef]
    exact mul_le_mul_of_nonneg_right (log_primesI η hη N p hp).2 (hW0 _)
  have hYc : (L + Real.log η) * (∑ p ∈ primesI η N, W (N - p)) ≤
      ∑ p ∈ primesI η N, Real.log (p:ℝ) * W (N - p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro p hp
    rw [← hLdef]
    exact mul_le_mul_of_nonneg_right (log_primesI η hη N p hp).1 (hW0 _)
  generalize hXdef : (∑ p ∈ primesI η N, Real.log (p:ℝ) * W (N - p)) = X at hYL hYc
  have e1x : |X - Mfun flat lam η Bs N k j| ≤ ε' * (H * L) := by rw [← hXdef]; exact e1
  generalize Mfun flat lam η Bs N k j = M at e1x e2 e3
  generalize Sj flat η N j = S at e2 e3 e5
  -- the error terms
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
  have hXu : X ≤ ((1 - 2 * η) * A + ε0 / 2) * (H * L) := by
    have h3 : ε' * (H * L) = ε0 / 6 * (H * L) := by rw [hε']
    linarith [e1'.2, e5'.2, e2]
  have hXl : ((1 - 2 * η) * A - e - ε0 / 2) * (H * L) ≤ X := by
    have h3 : ε' * (H * L) = ε0 / 6 * (H * L) := by rw [hε']
    linarith [e1'.1, e5'.1, e3]
  have hfin := step6_core hL hLpos (by linarith) hH hT0K he0 hε0p hsmall hYL hYc hXu hXl hε01
  refine le_trans hfin ?_
  · apply mul_le_mul_of_nonneg_right _ hH
    linarith

end

end KcSatheTarget
