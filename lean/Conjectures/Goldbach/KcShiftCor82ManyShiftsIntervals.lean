import Main
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P117
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.FinalReduction
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.UniformCor73
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.SourceFamily
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.Parameters

section PackedUniformInput

open scoped BigOperators

namespace KcShiftCor82

private theorem canonical_scl_le (k : ℕ) (B x : ℝ) (hB : 0 ≤ B)
    (hlog : 1 ≤ Real.log (Real.log x)) :
    KcShiftP71.Scl71 k (canonicalLam B x) ≤
      ((k : ℝ) * (7 : ℝ) ^ k * B / Real.log 2 + 3) * Real.log (Real.log x) := by
  classical
  let Q : ℝ := (k : ℝ) * (7 : ℝ) ^ k * B
  let ell : ℝ := Real.log (Real.log x)
  have he : 0 ≤ ell := by dsimp only [ell]; linarith
  have hterm (i : ℕ) (hi : i ∈ Finset.Icc 1 k) :
      canonicalLam B x i ≤ (7 : ℝ) ^ k * B * ell := by
    have hp : (7 : ℝ) ^ (i - 1) ≤ (7 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) (by have := Finset.mem_Icc.mp hi; omega)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hB) he
  have hsum : (∑ i ∈ Finset.Icc 1 k, canonicalLam B x i) ≤ Q * ell := by
    calc
      _ ≤ ∑ _i ∈ Finset.Icc 1 k, (7 : ℝ) ^ k * B * ell := Finset.sum_le_sum hterm
      _ = Q * ell := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        dsimp only [Q]
        ring
  change (∑ i ∈ Finset.Icc 1 k, canonicalLam B x i) / Real.log 2 + 3 ≤
    (Q / Real.log 2 + 3) * ell
  calc
    _ ≤ (Q * ell) / Real.log 2 + 3 * ell := by
      exact add_le_add (div_le_div_of_nonneg_right hsum (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)
        (by dsimp only [ell]; linarith)
    _ = _ := by ring

private theorem canonical_eventually (k : ℕ) (B θ e r : ℝ) (hB : 0 < B)
    (hθ : 0 < θ) (her : e < r) :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
      1 < Real.log x ∧ 1 ≤ Real.log (Real.log x) ∧
      canonicalLam B x k ≤ (Real.log x) ^ θ ∧
      (Real.log (Real.log x)) ^ 2 ≤ (Real.log x) ^ (r - e) := by
  let Q : ℝ := (7 : ℝ) ^ (k - 1) * B
  have hQ : 0 < Q := mul_pos (pow_pos (by norm_num) _) hB
  have hgap : 0 < r - e := by linarith
  have hsmall := (isLittleO_log_rpow_rpow_atTop 1 hθ).bound (one_div_pos.mpr hQ)
  have hsq := (isLittleO_log_rpow_rpow_atTop 2 hgap).bound (show (0 : ℝ) < 1 by norm_num)
  have hb : ∀ᶠ L : ℝ in Filter.atTop,
      1 < L ∧ 1 ≤ Real.log L ∧ Q * Real.log L ≤ L ^ θ ∧
        (Real.log L) ^ 2 ≤ L ^ (r - e) := by
    filter_upwards [hsmall, hsq, Filter.eventually_ge_atTop (max 2 (Real.exp 1))]
      with L hm hs hL
    have hL2 : 2 ≤ L := (le_max_left _ _).trans hL
    have hLp : 0 < L := by linarith
    have hL1 : 1 ≤ L := by linarith
    have hell : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hLp).mpr
      ((le_max_right _ _).trans hL)
    have hell0 : 0 ≤ Real.log L := by linarith
    have hm' : Real.log L ≤ (1 / Q) * L ^ θ := by
      simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hell0,
        abs_of_nonneg (Real.rpow_nonneg hLp.le _)] using hm
    have hs' : (Real.log L) ^ 2 ≤ L ^ (r - e) := by
      simpa only [Real.rpow_ofNat, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log L)),
        abs_of_nonneg (Real.rpow_nonneg hLp.le _), one_mul] using hs
    refine ⟨by linarith, hell, ?_, hs'⟩
    calc
      Q * Real.log L ≤ Q * ((1 / Q) * L ^ θ) := mul_le_mul_of_nonneg_left hm' hQ.le
      _ = L ^ θ := by field_simp [hQ.ne']
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp (Real.tendsto_log_atTop.eventually hb)
  refine ⟨x₁, ?_⟩
  intro x hx
  obtain ⟨hL, hell, hq, hs⟩ := hx₁ x hx
  exact ⟨hL, hell, hq, hs⟩

theorem uniform_input_of_cor73 (hCor : KcShiftCor73Proof.UniformCor73) : UniformInput := by
  classical
  intro D β γ Ash hD hβ hβγ hAsh k hk
  have hγ : 0 < γ := lt_of_le_of_lt hβ hβγ
  obtain ⟨θ₂, ζ, ι, ϱ, C, E, hθ₂, hθhalf, hθζ, hζ1, hi, hρ0, hρ1,
    hC, hE, hF, hk1, hkF, hE5, hgap⟩ :=
    KcShiftCor82Parameters.exists_parameters D γ hD hγ k hk
  have hHyp : KcShiftP71.Hyp71 θ₂ ζ ι ϱ C E k :=
    ⟨hθ₂, hθhalf, hθζ, hζ1, hi, hρ0, hρ1, hC, hE, hF, hk1, hkF⟩
  have hE4 : 1 < E + 4 * C := by linarith
  let Aerr : ℝ := D + γ + 3
  have hAerr : 0 < Aerr := by dsimp only [Aerr]; linarith
  obtain ⟨B₂, hB₂, _, hB⟩ := hCor θ₂ ζ ι ϱ C E k hHyp hE4 Ash hAsh Aerr hAerr
  refine ⟨B₂, hB₂, ?_⟩
  intro B hBB
  have hBpos : 0 < B := by linarith [hB₂.trans hBB]
  obtain ⟨C₀, hC₀, x₀, hx₀, hc⟩ := hB B hBB
  let e : ℝ := 5 / 2 - C - E / 2
  let r : ℝ := -D - γ
  obtain ⟨x₁, hx₁⟩ := canonical_eventually k B θ₂ e r hBpos hθ₂ hgap
  let S : ℝ := (k : ℝ) * (7 : ℝ) ^ k * B / Real.log 2 + 3
  have hS : 0 < S := by dsimp only [S]; positivity
  let U : ℝ := C₀ * (S + 1)
  refine ⟨U, mul_pos hC₀ (by linarith), max x₀ x₁, hx₀.trans (le_max_left _ _), ?_⟩
  intro x hx N hN hEven hNA u v huv
  have hxc : x₀ ≤ x := (le_max_left _ _).trans hx
  have hx3 : 3 ≤ x := hx₀.trans hxc
  have hxp : 0 < x := by linarith
  obtain ⟨hL, hell, hLam, hlogSq⟩ := hx₁ x ((le_max_right _ _).trans hx)
  let L := Real.log x
  have hLp : 0 < L := by dsimp only [L]; linarith
  have hFam : KcShiftP71.Fam71 x k (canonicalLam B x) B θ₂ := by
    refine ⟨?_, hLam, (canonical_adm k hBpos hL).2⟩
    simp only [canonicalLam, Nat.sub_self, pow_zero, one_mul] <;> exact le_rfl
  let ue : ℕ → ℝ := fun a => if a ∈ mset k B x then u a else 0
  let ve : ℕ → ℝ := fun a => if a ∈ mset k B x then v a else 0
  have hExt : ∀ a ∈ KcShiftP71.Aset71 k (canonicalLam B x),
      0 ≤ ue a ∧ ue a ≤ ve a ∧ ve a ≤ x := by
    intro a _
    by_cases ha : a ∈ mset k B x
    · simpa only [ue, ve, if_pos ha] using huv a ha
    · simp only [ue, ve, if_neg ha]
      exact ⟨le_rfl, le_rfl, hxp.le⟩
  have hSource := hc x hxc N hN hEven hNA (canonicalLam B x) hFam ue ve hExt
  have hsub := mset_subset_source hBpos hL (k := k)
  have hTarget : (∑ a ∈ mset k B x, |intervalError x N a (u a) (v a)|) ≤
      C₀ * (KcShiftP71.Scl71 k (canonicalLam B x) * x * L ^ e * Real.log L +
        x * L ^ (-Aerr)) := by
    calc
      _ = ∑ a ∈ mset k B x, |intervalError x N a (ue a) (ve a)| := by
        apply Finset.sum_congr rfl
        intro a ha
        simp only [ue, ve, if_pos ha]
      _ ≤ ∑ a ∈ KcShiftP71.Aset71 k (canonicalLam B x),
          |intervalError x N a (ue a) (ve a)| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => abs_nonneg _)
      _ ≤ _ := hSource
  have hScl : KcShiftP71.Scl71 k (canonicalLam B x) ≤ S * Real.log L :=
    canonical_scl_le k B x hBpos.le hell
  have hlead : KcShiftP71.Scl71 k (canonicalLam B x) * L ^ e * Real.log L ≤ S * L ^ r := by
    calc
      _ ≤ (S * Real.log L) * L ^ e * Real.log L :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hScl (Real.rpow_nonneg hLp.le _)) (by linarith)
      _ = S * ((Real.log L) ^ 2 * L ^ e) := by ring
      _ ≤ S * (L ^ (r - e) * L ^ e) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hlogSq (Real.rpow_nonneg hLp.le _)) hS.le
      _ = S * L ^ r := by
        rw [← Real.rpow_add hLp]
        congr 2
        ring
  have htail : L ^ (-Aerr) ≤ L ^ r :=
    Real.rpow_le_rpow_of_exponent_le (by dsimp only [L]; linarith)
      (by dsimp only [Aerr, r]; linarith)
  refine hTarget.trans ?_
  calc
    C₀ * (KcShiftP71.Scl71 k (canonicalLam B x) * x * L ^ e * Real.log L + x * L ^ (-Aerr)) =
        C₀ * x * (KcShiftP71.Scl71 k (canonicalLam B x) * L ^ e * Real.log L + L ^ (-Aerr)) := by ring
    _ ≤ C₀ * x * (S * L ^ r + L ^ r) :=
      mul_le_mul_of_nonneg_left (add_le_add hlead htail) (mul_nonneg hC₀.le hxp.le)
    _ = U * x * L ^ (-D - γ) := by dsimp only [U, r]; ring

theorem uniform_input_of_prop71 (hWeighted : KcCor82Uniform.Prop71UniformN) : UniformInput :=
  uniform_input_of_cor73 (KcShiftCor73Proof.assembled_cor73_uniform hWeighted)

end KcShiftCor82

end PackedUniformInput

section PackedAssignedEntry

open scoped BigOperators

theorem Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals :
let mult := fun (k : ℕ) (B x : ℝ) (a : ℕ) => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧ (∀ i : Fin k, (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧ (f i : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i;
let mset := fun (k : ℕ) (B x : ℝ) => @Finset.filter ℕ (mult k B x) (Classical.decPred (mult k B x)) (Finset.range (Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3)) + 1));
let Ser := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
let Sa := fun (N : ℤ) (a : ℕ) => Ser N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
let Rw := fun (x : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) => ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * Real.log (q : ℝ) else 0;
∀ (D β γ Ash : ℝ), 0 ≤ D → 0 ≤ β → β < γ → 0 ≤ Ash →
  ∀ k : ℕ, (k : ℝ) > 7 + 4 * (D + γ) →
    ∃ B₂ : ℝ, 2 ≤ B₂ ∧ ∀ B : ℝ, B₂ ≤ B →
      ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
        ∀ Ns : Finset ℤ, ((Ns.card : ℝ) ≤ (Real.log x) ^ β) →
          (∀ N ∈ Ns, N ≠ 0 ∧ Even N ∧ (N.natAbs : ℝ) ≤ (Real.log x) ^ Ash) →
            ∃ E : Finset ℕ, E ⊆ mset k B x ∧
              (∑ a ∈ E, (1 : ℝ) / (a : ℝ)) ≤ C * (Real.log x) ^ (-((γ - β) / 2)) ∧
              ∀ a ∈ mset k B x, a ∉ E → ∀ N ∈ Ns, ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ x →
                |Rw x N a u v - Sa N a * (v - u) / (a : ℝ)| ≤ (Real.log x) ^ (-D - (γ - β) / 2) * Sa N a * x / (a : ℝ) := by
  classical
  change KcShiftCor82.Result
  exact KcShiftCor82.result_of_uniform_l1
    (KcShiftCor82.uniform_input_of_prop71 KcCor82Uniform.prop71_uniformN)

end PackedAssignedEntry

