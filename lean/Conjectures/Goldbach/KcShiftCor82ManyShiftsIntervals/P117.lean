import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P100
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P116
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P114
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P102
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P113
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P110
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P099
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P109
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P038
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P039
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P013
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P087

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.
Source SHA256 71fa292100d7c87b5bdea13fbe8b16e6820811c0192c65c875409c9d50c2d5a7; Git blob 6ccf98cb8201e81cdec7341dc596793af942c15a.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001


/-!
# Karalis--Cleveland, fixed-shift paper v4, Proposition 7.1 (p. 36)

Proof: Vaughan's identity on rough integers (Main/Vaughan), the Type I part by Brun's sieve and
the Bombieri--Vinogradov theorem (Main/TypeI), and the Type II part by the bilinear estimate at a
fixed shift with the factor of the initial-segment means of `c` (TypeII: Sections 3 to 6 of the paper),
assembled in Main/Assemble and Main/Final.
-/

theorem Conjectures.Goldbach.KcShiftProp71WeightedCount : (∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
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
                |(∑ a ∈ Aset, ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u a ≤ (p : ℝ) ∧ (p : ℝ) ≤ v a ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * W (q : ℝ) else 0) - (∑ a ∈ Aset, Sa N a * ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a) then W (q : ℝ) else 0)| ≤ C₀ * (Scl * x * L ^ (3 / 2 - C - E / 2) * Real.log L + x * L ^ (-A))) :=
  KcShiftP71.prop71_final
    (KcShiftTII.HB.prop33h_of_lem41 KcShiftTII.L41.lem41)
    (KcShiftTII.C2Red.prop34h_of_section5 KcShiftTII.C2Bad.minBadShift
      KcShiftTII.minTransferShift KcShiftTII.C1.minContrShift KcShiftTII.lem51 KcShiftTII.lem52)
    KcShiftP71.TypeI.typeI_proof

namespace KcShiftP71

open Finset Filter

/- The nontrivial parameter range is the only range used by the Cor82 parameters. -/
set_option maxHeartbeats 1000000 in
theorem prop71_of_uniform_blocks (hVR : VaughanRoughStmt)
    (hII : KcCor82Uniform.TypeIIPartUniform) : KcCor82Uniform.Prop71UniformN := by
  intro θ₂ ζ ι ϱ C E k hHyp hNontriv H hH A hA
  obtain ⟨hθ, hθ', hθζ, hζ, hι, hιϱ, hϱ, hC, hE, hF, hk, hιk⟩ := hHyp
  let F := E + 4 * C - 2 * ζ
  let t := F + min 1 ((1 / 2 : ℝ) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F))
  let A₀ := t + 1
  let A₂ := (E + 10 * A₀ + 1 + A₀ + 4 * C + 4) / 2
  let B₀ := B071 θ₂ ζ ι ϱ C E k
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
  have htriv : 1 < E + 4 * C := hNontriv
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
  obtain ⟨Bii, hBii2, hBiibase, hIIB⟩ := hII θ₂ ζ ι ϱ C E ζ' k hyp hzmax hz1 (by linarith) H hH
  let B₂ := max Bii (H + 1)
  have hbase : B₀ ≤ B₂ := hBiibase.trans (le_max_left _ _)
  refine ⟨B₂, hBii2.trans (le_max_left _ _), hbase, ?_⟩
  intro B hBB
  have hBii : Bii ≤ B := (le_max_left _ _).trans hBB
  have hBtwo : 2 ≤ B := (hBii2.trans (le_max_left _ _)).trans hBB
  have hBH : H < B := by
    have := (le_max_right Bii (H + 1)).trans hBB
    linarith
  obtain ⟨C₂, hC₂, x₂, hx₂, H2⟩ := hIIB B hBii
  obtain ⟨C₁, hC₁, x₁, hx₁, H1⟩ := TypeI.typeI_uniform_small_shift θ₂ ζ' k
    hθ hθ' hzθ hz1 hk B hBtwo A hA
  obtain ⟨xL, hxL, HL⟩ := lhs_uniform_geometric θ₂ ζ' k hθ hzθ hz1 hk B hBtwo
  obtain ⟨xr, hxr3, hrange⟩ := KcCor82Uniform.uniform_shift_ranges H ζ' B hH (by linarith) hBH
  obtain ⟨x₃, hx₃, H3⟩ := eventually_pow_le A hA
  let xbase := max (max (max x₁ x₂) (max xL x₃)) (Real.exp (Real.exp 1))
  have hxbase3 : 3 ≤ xbase :=
    hx₁.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨cK * C₂ + cK * C₁ + 1, by positivity, max xbase xr,
    hxbase3.trans (le_max_left _ _), ?_⟩
  intro x hxall N hN hNe hNlog lam hfamStrong W u v hWJ
  have hx : xbase ≤ x := (le_max_left _ _).trans hxall
  have hxr : xr ≤ x := (le_max_right _ _).trans hxall
  have hxePre : Real.exp (Real.exp 1) ≤ x := (le_max_right _ _).trans hx
  have hxposPre : 0 < x := (Real.exp_pos _).trans_le hxePre
  have hLexpPre : Real.exp 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxposPre]
    exact hxePre
  have hloglogPre : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hfam : Fam71 x k lam B₀ θ₂ :=
    ⟨(mul_le_mul_of_nonneg_right (hbase.trans hBB) hloglogPre).trans hfamStrong.1, hfamStrong.2⟩
  have huv := hWJ.2.2
  show |lhs71 x N k lam W u v - main71 x N k lam W u v| ≤ (cK * C₂ + cK * C₁ + 1) *
    (Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x) +
      x * Real.log x ^ (-A))
  have hshift := hrange x hxr N hNlog (lam 1) hfamStrong.1
  have hNX : (N.natAbs : ℝ) ≤ x :=
    hshift.2.2.1.trans (by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le
      (by linarith [hxbase3.trans hx] : 1 ≤ x) (by norm_num : (1 / 10 : ℝ) ≤ 1)))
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
  have hLb := HL x hxL' N hN hNe hNX lam hfamStrong W u v hWJ
  have h1b := H1 x hx1' N hN hNe lam hfamStrong hshift.1 hshift.2.1 hshift.2.2.1 W u v hWJ
  have h2b := H2 x hx2' N hN hNe hNlog lam hfamStrong W u v hWJ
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

namespace KcCor82Uniform

theorem prop71_uniformN : Prop71UniformN :=
  KcShiftP71.prop71_of_uniform_blocks KcShiftP71.vaughanRough
    (KcShiftP71.T2.typeIIPart_uniformN
      (KcShiftTII.F.perronSigma_uniformN
        (KcShiftTII.HA.thm23hSigma_uniformN
          (KcShiftTII.HB.prop33h_uniformN KcShiftTII.L41.lem41)
          (KcShiftTII.C2Red.prop34h_uniformN KcShiftTII.lem51 KcShiftTII.lem52)))
      KcShiftP71.sigma_primes)

end KcCor82Uniform

end SourcePart001

