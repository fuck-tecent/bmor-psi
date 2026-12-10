import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110W
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110UDefs
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110UTyp
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110U2Aux
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110U23
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110U45

/-!
# Block U of Section 11.9: assembly of the case split (KOD)

`blk1110U_of_parts` derives `Blk1110U` from the four counting statements `U2Stmt`--`U5Stmt`
(cases (2)--(5)) and case (1), in which the weight equals `1` (`KOD.Wfun_eq_one`).
`blk1110U_proof` assembles the four proved cases into `Blk1110U`.
-/

namespace KcSatheTarget

namespace U1110

namespace KOD

noncomputable section

open Finset Filter
open scoped Classical

lemma piSel_eq (flat : Bool) (j N : ℕ) : (piSel flat j N : ℝ) = ((Pset flat j N).card : ℝ) := by
  congr 1
  unfold piSel Pset
  cases flat
  · simp only [Bool.false_eq_true, if_false, piJ]
    congr 1
    apply Finset.filter_congr
    intro p _
    simp
  · simp only [if_true, piJb]
    congr 1
    apply Finset.filter_congr
    intro p _
    constructor
    · rintro ⟨hp, hsq, hc⟩
      refine ⟨hp, ?_, fun _ => hsq⟩
      rw [← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hsq.ne_zero).mpr hsq,
        ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, hc]
    · rintro ⟨hp, hc, hsq⟩
      have hsq' := hsq (by trivial)
      refine ⟨hp, hsq', ?_⟩
      rw [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
        (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hsq'.ne_zero).mpr hsq', hc]

/-- the pair `(e, q)` of a prime `p` of `Pset` -/
lemma pair_spec' {flat : Bool} {j N p : ℕ} (hp : p ∈ Pset flat j N) (hj : 2 ≤ j) :
    p < N ∧ p.Prime ∧ 1 ≤ cofE N p ∧ (Pplus (N - p)).Prime ∧
      cofE N p * Pplus (N - p) = N - p ∧
      (∀ l ∈ (cofE N p).primeFactors, l ≤ Pplus (N - p)) ∧
      ArithmeticFunction.cardFactors (cofE N p) = j - 1 ∧
      (flat = true → Squarefree (N - p)) := by
  obtain ⟨hpN, hpp, hΩ, hsq⟩ := Finset.mem_filter.mp hp
  rw [Finset.mem_range] at hpN
  set n := N - p with hn
  have hn2 : 2 ≤ n := by
    by_contra h
    have : n = 0 ∨ n = 1 := by omega
    rcases this with h0 | h1
    · rw [h0, ArithmeticFunction.cardFactors_zero] at hΩ; omega
    · rw [h1, ArithmeticFunction.cardFactors_one] at hΩ; omega
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hPp : Pplus n = n.primeFactors.max' hne := by unfold Pplus; rw [dif_pos hne]
  have hqmem : Pplus n ∈ n.primeFactors := by rw [hPp]; exact Finset.max'_mem _ _
  have hqmax : ∀ l ∈ n.primeFactors, l ≤ Pplus n := fun l hl => by rw [hPp]; exact Finset.le_max' _ _ hl
  have hqp : (Pplus n).Prime := Nat.prime_of_mem_primeFactors hqmem
  have hqd : Pplus n ∣ n := Nat.dvd_of_mem_primeFactors hqmem
  have hn0 : n ≠ 0 := by omega
  have heq : cofE N p * Pplus n = n := Nat.div_mul_cancel hqd
  have he0 : cofE N p ≠ 0 := by
    intro h0; rw [h0, zero_mul] at heq; exact hn0 heq.symm
  refine ⟨hpN, hpp, Nat.one_le_iff_ne_zero.mpr he0, hqp, heq, ?_, ?_, hsq⟩
  · intro l hl
    apply hqmax
    exact Nat.primeFactors_mono (Dvd.intro _ heq) hn0 hl
  · have h := hΩ
    rw [← heq, ArithmeticFunction.cardFactors_mul he0 hqp.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hqp] at h
    omega

/-- `B ≥ 3k` for large `N` (fixed `B*`) -/
lemma BOf_large (Bs : ℝ) (hBs : 0 < Bs) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, 3 * k ≤ BOf Bs N := by
  have hc : 0 < 1 / ((2 : ℝ) ^ (3 * k + 1) * Bs) := by positivity
  have hlo := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 / 100 by norm_num)).bound hc
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hL.eventually hlo, hL.eventually_ge_atTop (Real.exp 1)] with N hN hN1
  set L := Real.log (N : ℝ)
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hN1
  have hL2 : 1 ≤ Real.log L := by rw [Real.le_log_iff_exp_le hLpos]; exact hN1
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _)] at hN
  have hlam : 0 < lam0Of Bs N := by unfold lam0Of; positivity
  have hX : (2 : ℝ) ^ (3 * k + 1) ≤ L ^ ((1:ℝ) / 100) / lam0Of Bs N := by
    rw [le_div_iff₀ hlam]
    unfold lam0Of
    have := mul_le_mul_of_nonneg_left hN (show (0:ℝ) ≤ (2 : ℝ) ^ (3 * k + 1) * Bs by positivity)
    have he : (2 : ℝ) ^ (3 * k + 1) * Bs * (1 / ((2 : ℝ) ^ (3 * k + 1) * Bs) * L ^ ((1:ℝ) / 100)) =
        L ^ ((1:ℝ) / 100) := by field_simp
    nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ((3 * k + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (L ^ ((1:ℝ) / 100) / lam0Of Bs N) := by
    have := Real.log_le_log (by positivity) hX
    rwa [Real.log_pow] at this
  have h2 : ((3 * k + 1 : ℕ) : ℝ) ≤ Real.log (L ^ ((1:ℝ) / 100) / lam0Of Bs N) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]; exact h1
  have h3 : 3 * k + 1 ≤ BOf Bs N := Nat.le_floor h2
  omega

set_option maxHeartbeats 1000000 in
theorem blk1110U_of_parts (h2 : U2Stmt) (h3 : U3Stmt) (h4 : U4Stmt) (h5 : U5Stmt) : Blk1110U := by
  intro R hR k hk
  obtain ⟨γ2, hγ2, K2, hK2, H2⟩ := h2 R hR k hk
  obtain ⟨_, _, K3, hK3, H3⟩ := h3 R hR k hk
  obtain ⟨_, _, K4, hK4, H4⟩ := h4 R hR k hk
  obtain ⟨_, _, K5, hK5, H5⟩ := h5 R hR k hk
  refine ⟨γ2, hγ2, K2 + K3 + K4 + K5, by linarith only [hK2, hK3, hK4, hK5], ?_⟩
  intro η hη0 hη1 lam hl0 hl1
  obtain ⟨B2, hB2, G2⟩ := H2 η hη0 hη1 lam hl0 hl1
  obtain ⟨B3, _, G3⟩ := H3 η hη0 hη1 lam hl0 hl1
  obtain ⟨B4, _, G4⟩ := H4 η hη0 hη1 lam hl0 hl1
  obtain ⟨B5, _, G5⟩ := H5 η hη0 hη1 lam hl0 hl1
  refine ⟨max (max B2 B3) (max B4 B5), le_trans hB2 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro Bs hBs ε hε
  have hBs2 : B2 ≤ Bs := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hBs
  have hBs3 : B3 ≤ Bs := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hBs
  have hBs4 : B4 ≤ Bs := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hBs
  have hBs5 : B5 ≤ Bs := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hBs
  have hBs0 : 4 ≤ Bs := le_trans hB2 hBs2
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨N2, G2'⟩ := G2 Bs hBs2 (ε / 4) hε4
  obtain ⟨N3, G3'⟩ := G3 Bs hBs3 (ε / 4) hε4
  obtain ⟨N4, G4'⟩ := G4 Bs hBs4 (ε / 4) hε4
  obtain ⟨N5, G5'⟩ := G5 Bs hBs5 (ε / 4) hε4
  have hLtend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N6, hN6⟩ := eventually_atTop.mp
    ((hLtend.eventually_ge_atTop (max ((1 / lam + 1) ^ 2) (Real.exp 1))).and
      (BOf_large Bs (by linarith only [hBs0]) k))
  obtain ⟨N7, hN7⟩ := Hstar_lower R hR
  refine ⟨max (max (max N2 N3) (max N4 (max N5 N6))) N7, ?_⟩
  intro N hN' flat hdiv j hj1 hjR
  have hN7' : N7 ≤ N := le_trans (le_max_right _ _) hN'
  have hN := le_trans (le_max_left _ _) hN'
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN3 : N3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN4 : N4 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN5 : N5 ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hN
  have hN6' : N6 ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hN
  obtain ⟨hLb, hB3k⟩ := hN6 N hN6'
  have c2 := G2' N hN2 flat hdiv j hj1 hjR
  have c3 := G3' N hN3 flat hdiv j hj1 hjR
  have c4 := G4' N hN4 flat hdiv j hj1 hjR
  have c5 := G5' N hN5 flat hdiv j hj1 hjR
  dsimp only
  set r' := j - 1 - varpi N with hr'
  set H := Hstar N r' with hHdef
  set lam0 := lam0Of Bs N with hlam0def
  set B := BOf Bs N with hBdef
  set L := Real.log (N : ℝ) with hLdef
  have hL1 : Real.exp 1 ≤ L := le_trans (le_max_right _ _) hLb
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL1
  have hL1' : 1 ≤ L := le_trans (by linarith only [Real.add_one_le_exp (1:ℝ)]) hL1
  have hNpos : 0 < (N : ℝ) := by
    by_contra h
    push Not at h
    have h0 : (N : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg N)
    rw [hLdef, h0, Real.log_zero] at hLpos
    exact lt_irrefl _ hLpos
  have hN0 : N ≠ 0 := by rintro rfl; simp at hNpos
  have hL2 : 1 ≤ Real.log L := by rw [Real.le_log_iff_exp_le hLpos]; exact hL1
  have hlam0 : 4 ≤ lam0 := by rw [hlam0def, lam0Of]; nlinarith only [hBs0, hL2]
  have hM : MarksBelow lam lam0 N B :=
    marks_below lam Bs N (by linarith only [hlam0, hlam0def]) hLpos hNpos
      (small_pow lam L hl0 hL1' (le_trans (le_max_left _ _) hLb))
  have hkB : k ≤ B := by
    have : 3 * k ≤ B := hB3k; omega
  have hmark : Real.exp (((2:ℕ)^B : ℝ) * lam0) < (N : ℝ) ^ lam := hM B (by omega) le_rfl
  have hj2 : 2 ≤ j := by omega
  have hH0 : 0 ≤ H := by
    obtain ⟨_, hHl⟩ := hN7 N hN7'
    have hv : varpi N ≤ j - 1 := by omega
    have hcast : ((j - 1 - varpi N : ℕ) : ℝ) = (j : ℝ) - 1 - (varpi N : ℝ) := by
      rw [Nat.cast_sub hv, Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    have h := hHl r' hj1 (by rw [hr', hcast]; exact hjR)
    have hC := C2_pos
    have hlow : 0 ≤ 2 * C2 * (N : ℝ) * Real.log (N : ℝ) ^ (-(R * Real.log (2 * R + 1)) - 2) := by
      have := Real.rpow_nonneg (Real.log_natCast_nonneg N) (-(R * Real.log (2 * R + 1)) - 2)
      positivity
    linarith only [h, hlow]
  -- the five classes cover `Pset`
  set P := Pset flat j N with hPdef
  set G1 := P.filter (fun p => p ∈ primesI η N ∧ (N : ℝ) ^ lam < (Pplus (N - p) : ℝ) ∧
    Good lam0 N B k p) with hG1
  set b2 := P.filter (fun p => bad2 flat η lam lam0 B k N j p)
  set b3 := P.filter (fun p => bad3 flat η lam lam0 B k N j p)
  set b4 := P.filter (fun p => bad4 flat η lam lam0 B k N j p)
  set b5 := P.filter (fun p => bad5 flat η lam lam0 B k N j p)
  have hcover : P ⊆ G1 ∪ (b2 ∪ (b3 ∪ (b4 ∪ b5))) := by
    intro p hp
    by_cases hg : Good lam0 N B k p
    · by_cases hq : (N : ℝ) ^ lam < (Pplus (N - p) : ℝ)
      · by_cases h4 : (1 - η) * (N : ℝ) < (p : ℝ)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h4⟩))))
        · by_cases h5 : (p : ℝ) < η * (N : ℝ)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h5, hq, hg.1, hg.2.1⟩))))
          · push Not at h4 h5
            obtain ⟨hpN, hpp, _⟩ := Finset.mem_filter.mp hp
            refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, ?_, hq, hg⟩)
            unfold primesI
            exact Finset.mem_filter.mpr ⟨hpN, hpp, h5, h4⟩
      · push Not at hq
        exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hq⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hg⟩))
  have hcard : (P.card : ℝ) ≤ G1.card + b2.card + b3.card + b4.card + b5.card := by
    have h := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h' := Finset.card_union_le b2 (b3 ∪ (b4 ∪ b5))
    have h'' := Finset.card_union_le b3 (b4 ∪ b5)
    have h''' := Finset.card_union_le b4 b5
    have : P.card ≤ G1.card + b2.card + b3.card + b4.card + b5.card := by omega
    exact_mod_cast this
  -- case (1): `W = 1`
  have hW1 : ∀ p ∈ G1, Wfun flat lam lam0 N B k (j - 1) (N - p) = 1 := by
    intro p hp
    obtain ⟨hpP, _, hqlam, hcop, hev, hfl, hhit⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, _, he1, hqp, heq, hle, hΩ, hsq⟩ := pair_spec' hpP hj2
    rw [← heq]
    have hgap : ∀ i, i + 1 < k → blkB B k i + 3 ≤ blkA B k (i + 1) := by
      intro i _
      have hw : 3 ≤ B / k := by
        rw [Nat.le_div_iff_mul_le (by omega)]; omega
      unfold blkA blkB
      have : (i + 1) * (B / k) = i * (B / k) + B / k := by ring
      omega
    have hhit' : ∀ i, i < k → ∃ h ∈ Hn lam0 N B (cofE N p), blkA B k i ≤ h ∧ h ≤ blkB B k i := by
      intro i hi
      obtain ⟨h, h1, h2, h3⟩ := hhit i hi
      refine ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, h3⟩, h1, h2⟩
      · unfold blkA at h1; omega
      · exact le_trans h2 (blk_le B k i hk hi)
    have htyp := typical_of_blocks lam0 N B (cofE N p) k (blkA B k) (blkB B k) hgap hhit'
    apply Wfun_eq_one flat lam lam0 N B k (j - 1) (cofE N p) (Pplus (N - p)) hN0
      (by linarith only [hlam0]) hk hkB hmark hqp hqlam (by omega) hle hΩ hcop
    · intro hf; have := hsq hf; rw [← heq] at this; exact this.of_mul_left
    · intro l ⟨i, hi1, hiB, hl⟩ hl2
      apply hfl
      have hlp : l.Prime := (Finset.mem_filter.mp hl).2.1
      have hlo : Real.exp (((2:ℕ)^(i-1) : ℝ) * lam0) < (l : ℝ) := (Finset.mem_filter.mp hl).2.2.1
      have hge : Real.exp lam0 ≤ Real.exp (((2:ℕ)^(i-1) : ℝ) * lam0) := by
        apply Real.exp_le_exp.mpr
        have h2p : (1 : ℝ) ≤ ((2:ℕ)^(i-1) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
        nlinarith only [h2p, hlam0]
      refine ⟨l, hlp, lt_of_le_of_lt hge hlo, ?_⟩
      rw [← heq]; exact Dvd.dvd.mul_right hl2 _
    · intro i hi; exact (htyp i (Finset.mem_range.mp hi)).1
  have hG1W : (G1.card : ℝ) ≤ ∑ p ∈ primesI η N, Wfun flat lam lam0 N B k (j - 1) (N - p) := by
    have hsubI : G1 ⊆ primesI η N := fun p hp => (Finset.mem_filter.mp hp).2.1
    calc (G1.card : ℝ) = ∑ p ∈ G1, Wfun flat lam lam0 N B k (j - 1) (N - p) := by
          rw [Finset.sum_congr rfl hW1]; simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsubI
          (fun p _ _ => Wfun_nonneg _ _ _ _ _ _ _ _)
  -- combine
  rw [piSel_eq]
  unfold errOf
  set a := Real.exp (-γ2 * (r' : ℝ) / 3) with ha
  set b := lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) with hb
  have ha0 : 0 ≤ a := (Real.exp_pos _).le
  have hb0 : 0 ≤ b := by positivity
  have c2' : (b2.card : ℝ) ≤ (K2 * a + ε / 4) * H := c2
  have c3' : (b3.card : ℝ) ≤ (K3 * b + ε / 4) * H := by
    have h := c3
    dsimp only at h
    have he : K3 * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) = K3 * b := by rw [hb]; ring
    rw [he] at h; exact h
  have c4' : (b4.card : ℝ) ≤ (K4 * η + ε / 4) * H := c4
  have c5' : (b5.card : ℝ) ≤ (K5 * η + ε / 4) * H := c5
  have e1 : K2 * a * H ≤ (K2 + K3 + K4 + K5) * a * H := by
    apply mul_le_mul_of_nonneg_right _ hH0
    apply mul_le_mul_of_nonneg_right _ ha0
    linarith only [hK3, hK4, hK5]
  have e2 : K3 * b * H ≤ (K2 + K3 + K4 + K5) * b * H := by
    apply mul_le_mul_of_nonneg_right _ hH0
    apply mul_le_mul_of_nonneg_right _ hb0
    linarith only [hK2, hK4, hK5]
  have e3 : (K4 + K5) * η * H ≤ (K2 + K3 + K4 + K5) * η * H := by
    apply mul_le_mul_of_nonneg_right _ hH0
    apply mul_le_mul_of_nonneg_right _ hη0.le
    linarith only [hK2, hK3]
  have hbeq : (K2 + K3 + K4 + K5) * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) = (K2 + K3 + K4 + K5) * b := by
    rw [hb]; ring
  rw [hbeq]
  have hsum_rhs : (K2 * a + ε / 4) * H + (K3 * b + ε / 4) * H + (K4 * η + ε / 4) * H + (K5 * η + ε / 4) * H =
      K2 * a * H + K3 * b * H + (K4 + K5) * η * H + ε * H := by ring
  have hgoal_rhs : ((K2 + K3 + K4 + K5) * a + (K2 + K3 + K4 + K5) * b + (K2 + K3 + K4 + K5) * η + ε) * H =
      (K2 + K3 + K4 + K5) * a * H + (K2 + K3 + K4 + K5) * b * H + (K2 + K3 + K4 + K5) * η * H + ε * H := by ring
  rw [hgoal_rhs]
  linarith only [hcard, hG1W, c2', c3', c4', c5', e1, e2, e3, hsum_rhs]

end

end KOD

end U1110

theorem blk1110U_proof : Blk1110U :=
  U1110.KOD.blk1110U_of_parts U1110.u2_proof U1110.u3_proof U1110.KOD.u4_proof U1110.KOD.u5_proof

end KcSatheTarget
