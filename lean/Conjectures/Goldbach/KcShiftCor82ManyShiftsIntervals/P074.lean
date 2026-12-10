import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P013
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P037
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P057

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Assemble.
Source SHA256 63d69b43bb34ed02c6b33635cbd20b96386553b6b0876a97eec58cd538cf75ae; Git blob 0abaa9d12a7db97d0e9013132b375f4d06f6a684.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# Assembly of Proposition 7.1 from the blocks (KSH)
-/

namespace KcShiftP71

open Finset Filter

theorem F71_support (x : ℝ) (hx : 1 < x) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ)
    (u v : ℕ → ℝ) (huv : ∀ a ∈ Aset71 k lam, 4 * x ^ (3 / 4 : ℝ) ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) :
    ∀ n, F71 x N k lam W u v n ≠ 0 →
      x ^ (1 / 10 : ℝ) < (n : ℝ) ∧ 1 ≤ n ∧ n ≤ Nat.floor x := by
  intro n hn
  unfold F71 at hn
  have hsum : ∑ a ∈ Aset71 k lam, ∑ q ∈ rng x N,
      (if (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a)
        then W (q : ℝ) else 0) ≠ 0 := by
    intro h; apply hn; rw [h, mul_zero]
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  by_cases hc : (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a)
  · obtain ⟨hu4, _, hvx⟩ := huv a ha
    have hx0 : 0 < x := by linarith
    have h1 : x ^ (1 / 10 : ℝ) ≤ x ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
    have h2 : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have hlt : x ^ (1 / 10 : ℝ) < (n : ℝ) := by linarith [hc.2.2.1]
    have hpos : 0 < x ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hx0 _
    refine ⟨hlt, ?_, ?_⟩
    · have : (0 : ℝ) < n := lt_trans hpos hlt
      exact_mod_cast this
    · exact Nat.le_floor (le_trans hc.2.2.2 hvx)
  · rw [if_neg hc] at hq; exact absurd rfl hq

theorem lhs_main_zero_of_V (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ)
    (hV : Vmass71 k lam = 0) :
    lhs71 x N k lam W u v = 0 ∧ main71 x N k lam W u v = 0 := by
  have h := Aset_empty_of_V_zero k lam hV
  unfold lhs71 main71
  rw [h]
  simp

theorem eventually_pow_le (A : ℝ) (hA : 0 < A) :
    ∃ x₃ : ℝ, 3 ≤ x₃ ∧ ∀ x : ℝ, x₃ ≤ x → x ^ (2 / 3 : ℝ) ≤ x * Real.log x ^ (-A) := by
  have hr : (0 : ℝ) < 1 / (3 * A) := by positivity
  have h := (isLittleO_log_rpow_atTop hr).bound (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨x₃, hx₃⟩ := Filter.eventually_atTop.mp (h.and (eventually_ge_atTop (3 : ℝ)))
  refine ⟨max x₃ 3, le_max_right _ _, fun x hx => ?_⟩
  obtain ⟨hb, hx3⟩ := hx₃ x (le_trans (le_max_left _ _) hx)
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  rw [one_mul, Real.norm_of_nonneg hL0.le, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hb
  -- (log x)^A ≤ x^(1/3)
  have hLA : Real.log x ^ A ≤ x ^ (1 / 3 : ℝ) := by
    have := Real.rpow_le_rpow hL0.le hb hA.le
    rwa [← Real.rpow_mul hx0.le, show 1 / (3 * A) * A = 1 / 3 by field_simp] at this
  have hLApos : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hL0 _
  rw [Real.rpow_neg hL0.le]
  have e : x ^ (2 / 3 : ℝ) = x / x ^ (1 / 3 : ℝ) := by
    rw [eq_div_iff (Real.rpow_pos_of_pos hx0 _).ne', ← Real.rpow_add hx0]; norm_num
  rw [e, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hx0.le hLApos hLA

set_option maxHeartbeats 1000000 in
theorem prop71_of_blocks (hVR : VaughanRoughStmt) (hL : LhsStmt) (hII : TypeIIPartStmt)
    (hI : TypeIPartStmt) (hT : TrivialCaseStmt) : (∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (C E : ℝ), 0 < C → 0 < E →
      let F := E + 4 * C - 2 * ζ;
      F > 0 →
      ∀ k : ℕ, 1 ≤ k →
        ι * (k : ℝ) > 2 * F + ϱ →
        let t := F + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F));
        let A₀ := t + 1;
        let A₂ := (E + 10 * A₀ + 1 + A₀ + 4 * C + 4) / 2;
        let B₀ := max (max (12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3)) (10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2))) (600 * (4 * A₂ + 2 * (k : ℝ) + 3) / (1 / 11 : ℝ) ^ 3);
      ∀ A : ℝ, 0 < A →
      ∀ N : ℤ, N ≠ 0 → Even N →
        ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
          let L := Real.log x;
          let Ser := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
          let Sa := fun (N : ℤ) (a : ℕ) => Ser N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
            ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
              let P := fun i : Fin k => (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)));
              let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
              let Aset := (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter inA;
              let Scl := (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3;
            ∀ W : ℝ → ℝ, (∀ t : ℝ, 0 ≤ W t ∧ W t ≤ 1) → (∀ s t : ℝ, s ≤ t → W s ≤ W t) →
              ∀ u v : ℕ → ℝ, (∀ a ∈ Aset, 4 * x ^ (3 / 4 : ℝ) ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
                |(∑ a ∈ Aset, ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u a ≤ (p : ℝ) ∧ (p : ℝ) ≤ v a ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * W (q : ℝ) else 0) - (∑ a ∈ Aset, Sa N a * ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a) then W (q : ℝ) else 0)| ≤ C₀ * (Scl * x * L ^ (3 / 2 - C - E / 2) * Real.log L + x * L ^ (-A))) := by
  intro θ₂ ζ ι ϱ hθ hθ' hθζ hζ hι hιϱ hϱ C E hC hE F hF k hk hιk t A₀ A₂ B₀ A hA N hN hNe
  have hFdef : F = E + 4 * C - 2 * ζ := rfl
  have htdef : t = F + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F)) := rfl
  have hA0def : A₀ = t + 1 := rfl
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hmin : 0 < min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F)) :=
    lt_min one_pos (by linarith)
  have hA0 : 0 < A₀ := by rw [hA0def, htdef]; linarith
  have hB2 : 2 ≤ B₀ := by
    have h12 : 2 ≤ 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3) := by nlinarith
    exact le_trans h12 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBdef : B₀ = B071 θ₂ ζ ι ϱ C E k := rfl
  obtain ⟨Cm, hCm, hM⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  set c := Real.log 2 + 2 * Cm / Real.log 2 with hc
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  set cK := c ^ k with hcK
  have hcK0 : 0 ≤ cK := pow_nonneg hc0 k
  -- common facts for a given x
  have common : ∀ x : ℝ, Real.exp (Real.exp 1) ≤ x → ∀ lam : ℕ → ℝ,
      Fam71 x k lam B₀ θ₂ →
      1 ≤ Real.log x ∧ 1 ≤ Real.log (Real.log x) ∧ 3 ≤ Scl71 k lam ∧
        0 ≤ Vmass71 k lam ∧ Vmass71 k lam ≤ cK := by
    intro x hxe lam hfam
    obtain ⟨hl1, _, hsep⟩ := hfam
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
    have h1 : Real.exp 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hxe
    have hLx : 1 ≤ Real.log x := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlx : 1 ≤ Real.log (Real.log x) := by
      rw [Real.le_log_iff_exp_le (by linarith)]; exact h1
    have hlam1 : 2 ≤ lam 1 := by nlinarith
    have hadm : KcShiftP71.TypeI.Adm k lam := ⟨by linarith, hsep⟩
    have hlamI : ∀ i : Fin k, Real.log 2 ≤ lam ((i : ℕ) + 1) := by
      intro i
      have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
      · rw [h0]; linarith
      · have := KcShiftP71.TypeI.lam_mono hadm 1 ((i : ℕ) + 1) le_rfl (by omega) (by omega)
        linarith
    have hsum : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := by
      refine Finset.sum_nonneg (fun i hi => ?_)
      have hi' := Finset.mem_Icc.mp hi
      exact (KcShiftP71.TypeI.lam_pos hadm i hi'.1 hi'.2).le
    refine ⟨hLx, hlx, ?_, ?_, Vmass_le Cm hCm hM k lam hlamI⟩
    · unfold Scl71
      have : 0 ≤ (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 := div_nonneg hsum hl2.le
      linarith
    · unfold Vmass71
      exact Finset.prod_nonneg (fun i _ => Finset.sum_nonneg (fun ℓ _ => by positivity))
  by_cases htriv : E + 4 * C ≤ 1
  · obtain ⟨C₀, hC₀, x₀, hx₀, H⟩ := hT θ₂ k hθ hθ' hk B₀ hB2 N hN hNe
    refine ⟨C₀, hC₀, max x₀ (Real.exp (Real.exp 1)), le_trans hx₀ (le_max_left _ _), ?_⟩
    intro x hx L Ser Sa lam h1 h2 h3 P inA Aset Scl W hW1 hW2 u v huv
    have hAs : Aset = Aset71 k lam := by
      ext a
      simp only [Aset, Aset71, Finset.mem_filter, inA, InA71, P, markSet71]
    rw [hAs] at huv ⊢
    have hfam : Fam71 x k lam B₀ θ₂ := ⟨h1, h2, h3⟩
    have key := H x (le_trans (le_max_left _ _) hx) lam hfam W u v ⟨hW1, hW2, huv⟩
    show |lhs71 x N k lam W u v - main71 x N k lam W u v| ≤ C₀ * (Scl71 k lam * x *
      Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x) + x * Real.log x ^ (-A))
    obtain ⟨hLx, hlx, hScl, _, _⟩ := common x (le_trans (le_max_right _ _) hx) lam hfam
    have hx0 : 0 < x := by
      have := Real.exp_pos (Real.exp 1); linarith [le_trans (le_max_right _ _) hx]
    have hpow : Real.log x ≤ Real.log x ^ (3 / 2 - C - E / 2) := by
      have he : (1 : ℝ) ≤ 3 / 2 - C - E / 2 := by linarith
      have := Real.rpow_le_rpow_of_exponent_le hLx he
      rwa [Real.rpow_one] at this
    have hX2 : 0 ≤ x * Real.log x ^ (-A) := by positivity
    have hlog0 : 0 ≤ Real.log x := by linarith
    calc |lhs71 x N k lam W u v - main71 x N k lam W u v| ≤ C₀ * x * Real.log x := key
      _ ≤ C₀ * (Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x) +
          x * Real.log x ^ (-A)) := by
        have h1' : x * Real.log x ≤ Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) *
            Real.log (Real.log x) := by
          have hp0 : 0 ≤ Real.log x ^ (3 / 2 - C - E / 2) := by linarith
          have hm := mul_le_mul hpow hlx (by norm_num) hp0
          rw [mul_one] at hm
          have hll : 0 ≤ Real.log (Real.log x) := by linarith
          have hpos : 0 ≤ x * (Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x)) :=
            mul_nonneg hx0.le (mul_nonneg hp0 hll)
          calc x * Real.log x
              ≤ x * (Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x)) :=
                mul_le_mul_of_nonneg_left hm hx0.le
            _ ≤ Scl71 k lam * (x * (Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x))) :=
                le_mul_of_one_le_left hpos (by linarith)
            _ = _ := by ring
        calc C₀ * x * Real.log x = C₀ * (x * Real.log x) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hC₀.le
  · replace htriv := not_le.mp htriv
    set ζ' := (max (max ζ (1 / 2)) θ₂ + min 1 ((E + 4 * C) / 2)) / 2 with hζ'
    have hF' : 0 < E + 4 * C - 2 * ζ := by rw [← hFdef]; exact hF
    have hm1 : max (max ζ (1 / 2)) θ₂ < min 1 ((E + 4 * C) / 2) :=
      max_lt (max_lt (lt_min hζ (by linarith)) (lt_min (by norm_num) (by linarith)))
        (lt_min (by linarith) (by linarith))
    have hlo : max (max ζ (1 / 2)) θ₂ < ζ' := by rw [hζ']; linarith
    have hhi : ζ' < min 1 ((E + 4 * C) / 2) := by rw [hζ']; linarith
    have hz1 : ζ' < 1 := lt_of_lt_of_le hhi (min_le_left _ _)
    have hz2 : ζ' < (E + 4 * C) / 2 := lt_of_lt_of_le hhi (min_le_right _ _)
    have hzζ : ζ < ζ' := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hlo
    have hzh : 1 / 2 < ζ' := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hlo
    have hzθ : θ₂ < ζ' := lt_of_le_of_lt (le_max_right _ _) hlo
    have hzmax : max (1 / 2) (max θ₂ ζ) < ζ' := max_lt hzh (max_lt hzθ hzζ)
    have hyp : Hyp71 θ₂ ζ ι ϱ C E k := ⟨hθ, hθ', hθζ, hζ, hι, hιϱ, hϱ, hC, hE, hF, hk, hιk⟩
    obtain ⟨C₂, hC₂, x₂, hx₂, H2⟩ :=
      hII θ₂ ζ ι ϱ C E ζ' k hyp hzmax hz1 (by linarith) N hN hNe
    obtain ⟨C₁, hC₁, x₁, hx₁, H1⟩ := hI θ₂ ζ' k hθ hθ' hzθ hz1 hk B₀ hB2 A hA N hN hNe
    obtain ⟨xL, hxL, HL⟩ := hL θ₂ ζ' k hθ hzθ hz1 hk B₀ hB2 N hN hNe
    obtain ⟨x₃, hx₃, H3⟩ := eventually_pow_le A hA
    refine ⟨cK * C₂ + cK * C₁ + 1, by positivity,
      max (max (max x₁ x₂) (max xL x₃)) (Real.exp (Real.exp 1)),
      le_trans hx₁ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
    intro x hx L Ser Sa lam h1 h2 h3 P inA Aset Scl W hW1 hW2 u v huv
    have hAs : Aset = Aset71 k lam := by
      ext a
      simp only [Aset, Aset71, Finset.mem_filter, inA, InA71, P, markSet71]
    rw [hAs] at huv ⊢
    have hfam : Fam71 x k lam B₀ θ₂ := ⟨h1, h2, h3⟩
    have hWJ : WJ71 x k lam W u v := ⟨hW1, hW2, huv⟩
    show |lhs71 x N k lam W u v - main71 x N k lam W u v| ≤ (cK * C₂ + cK * C₁ + 1) *
      (Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x) +
        x * Real.log x ^ (-A))
    have hxe : Real.exp (Real.exp 1) ≤ x := le_trans (le_max_right _ _) hx
    have hxm := le_trans (le_max_left _ _) hx
    have hx1' : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxm
    have hx2' : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxm
    have hxL' : xL ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxm
    have hx3' : x₃ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxm
    obtain ⟨hLx, hlx, hScl, hV0, hVK⟩ := common x hxe lam hfam
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
    have hX1 : 0 ≤ Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x) := by
      have : 0 ≤ Real.log x ^ (3 / 2 - C - E / 2) := Real.rpow_nonneg (by linarith) _
      have : 0 ≤ Scl71 k lam := by linarith
      positivity
    have hX2 : 0 ≤ x * Real.log x ^ (-A) := by
      have : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (by linarith) _
      positivity
    by_cases hVz : Vmass71 k lam = 0
    · obtain ⟨e1, e2⟩ := lhs_main_zero_of_V x N k lam W u v hVz
      rw [e1, e2, sub_zero, abs_zero]
      positivity
    have hVpos : 0 < Vmass71 k lam := lt_of_le_of_ne hV0 (Ne.symm hVz)
    set V := Vmass71 k lam with hVdef
    set z := Real.exp (Real.log x ^ ζ') with hz
    set Fn := F71 x N k lam W u v with hFn
    have hx1 : (1 : ℝ) < x := by linarith [Real.add_one_le_exp (1 : ℝ), Real.add_one_le_exp (Real.exp 1)]
    have hU1 : (1 : ℝ) ≤ x ^ (1 / 10 : ℝ) := Real.one_le_rpow hx1.le (by norm_num)
    have hS := hVR (Nat.floor x) z (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ)) hU1 hU1 Fn
      (F71_support x hx1 N k lam W u v huv)
    have hLb := HL x hxL' lam hfam W u v hWJ
    have h1b := H1 x hx1' lam hfam W u v hWJ
    have h2b := H2 x hx2' lam hfam W u v hWJ
    have h3b := H3 x hx3'
    set S := ∑ n ∈ Finset.Icc 1 (Nat.floor x), ArithmeticFunction.vonMangoldt n * Rz z n * Fn n
    set a1 := V * S - lhs71 x N k lam W u v
    set b1 := T1 (Nat.floor x) z (x ^ (1 / 10 : ℝ)) Fn -
      T2 (Nat.floor x) z (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ)) Fn - (1 / V) * main71 x N k lam W u v
    set c1 := T3 (Nat.floor x) z (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ)) Fn
    have hdec : lhs71 x N k lam W u v - main71 x N k lam W u v = -a1 + V * b1 + V * c1 := by
      have hVV : V * (1 / V) = 1 := by field_simp
      simp only [a1, b1, c1]
      rw [hS]
      linear_combination (main71 x N k lam W u v) * hVV
    rw [hdec]
    have ha : |a1| ≤ x * Real.log x ^ (-A) := le_trans hLb h3b
    have hb : V * |b1| ≤ cK * (C₁ * x * Real.log x ^ (-A)) :=
      mul_le_mul hVK h1b (abs_nonneg _) hcK0
    have hc' : V * |c1| ≤ cK * (C₂ * Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) *
        Real.log (Real.log x)) := mul_le_mul hVK h2b (abs_nonneg _) hcK0
    calc |-a1 + V * b1 + V * c1| ≤ |a1| + V * |b1| + V * |c1| := by
          have e1 := abs_add_le (-a1 + V * b1) (V * c1)
          have e2 := abs_add_le (-a1) (V * b1)
          rw [abs_neg] at e2
          rw [abs_mul, abs_of_pos hVpos] at e1 e2
          linarith
      _ ≤ (cK * C₂ + cK * C₁ + 1) *
          (Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x) +
            x * Real.log x ^ (-A)) := by
        nlinarith [mul_nonneg hcK0 hC₂.le, mul_nonneg hcK0 hC₁.le]

end KcShiftP71

end SourcePart001

