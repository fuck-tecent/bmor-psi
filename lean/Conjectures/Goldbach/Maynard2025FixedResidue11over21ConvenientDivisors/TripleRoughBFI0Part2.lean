import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughBFI0Part1
namespace Conjectures.Goldbach.Maynard11over21.TripleRoughBFI0
open Finset MeasureTheory Set Filter
open DistributionSwitch DistributionSwitch.Additive DistributionSwitch.Double
open Erdos287 Erdos287.DIBilinear Erdos287.DIMellin
open Conjectures.Goldbach.Maynard11over21
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFICompletion
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFIReduction
open scoped BigOperators Topology ComplexConjugate SchwartzMap FourierTransform
noncomputable section
private lemma coprime_of_mul_add_eq {q r e c dl : ℕ}
    (hcop : c.Coprime dl) (heq : q * (r * e) + dl = c) :
    c.Coprime (q * e) ∧ dl.Coprime (q * e) ∧ c.Coprime (r * e) ∧ dl.Coprime (r * e) := by
  have h2 : dl.Coprime (q * (r * e)) := by
    have htmp : (q * (r * e) + dl).Coprime dl := heq ▸ hcop
    exact Nat.coprime_add_self_right.mp htmp.symm
  have h1 : c.Coprime (q * (r * e)) := by
    rw [← heq, add_comm]
    exact (Nat.coprime_add_self_right.mpr h2.symm).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Nat.Coprime.mul_right (Nat.Coprime.coprime_mul_right_right h1)
      (Nat.Coprime.coprime_mul_left_right (Nat.Coprime.coprime_mul_left_right h1))
  · exact Nat.Coprime.mul_right (Nat.Coprime.coprime_mul_right_right h2)
      (Nat.Coprime.coprime_mul_left_right (Nat.Coprime.coprime_mul_left_right h2))
  · exact Nat.Coprime.coprime_mul_left_right h1
  · exact Nat.Coprime.coprime_mul_left_right h2


def dyadicRBlock (a' : ℤ) (g : ℕ) (Q E M K L Δ : ℝ) (s_h : ℤ) (H_cur R_cur : ℕ)
    (η lam : ℕ → ℂ) : ℂ :=
  ∑ r' ∈ (Finset.Ioc R_cur (2 * R_cur)).filter (fun r' => g ∣ r'),
    ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊,
      ∑ d ∈ dyadicIoc K,
        ∑ e ∈ sqfreeDyadic E,
          ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
              c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
              ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
              Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)),
            let q := g * ((c - d * ℓ) / (r' * e))
            ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
              (convSeq K L η lam c * star (η d) * star (lam ℓ)) *
              ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
                  SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
                  recipPhase c a' h r' e d ℓ


private lemma continuous_finset_sum_loc {α : Type*} (s : Finset α)
    {f : α → ℝ → ℂ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x => ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [continuous_const]
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih (fun b hb => hf b (Finset.mem_cons_of_mem hb)))


private lemma integrable_finset_sum_loc {α : Type*} {μ : Measure ℝ} (s : Finset α)
    {f : α → ℝ → ℂ} (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun x => ∑ a ∈ s, f a x) μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih (fun b hb => hf b (Finset.mem_cons_of_mem hb)))


private lemma integral_finset_sum_loc {α : Type*} {μ : Measure ℝ} (s : Finset α)
    {f : α → ℝ → ℂ} (hf : ∀ a ∈ s, Integrable (f a) μ) :
    (∫ x, ∑ a ∈ s, f a x ∂μ) = ∑ a ∈ s, ∫ x, f a x ∂μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_cons_self a s)
    have hs_int : Integrable (fun x => ∑ b ∈ s, f b x) μ :=
      integrable_finset_sum_loc s fun b hb => hf b (Finset.mem_cons_of_mem hb)
    rw [MeasureTheory.integral_add ha_int hs_int, ih (fun b hb => hf b (Finset.mem_cons_of_mem hb))]


private lemma integrable_inv_one_add_abs_div_sq {M : ℝ} (hM : 0 < M) :
    Integrable (fun x : ℝ => (1 + |x| / M) ^ (-2 : ℝ)) ∧
      (∫ x : ℝ, (1 + |x| / M) ^ (-2 : ℝ)) = 2 * M := by
  obtain ⟨hint, heval⟩ := integrable_inv_one_add_abs_sq
  have heq : (fun x : ℝ => (1 + |x| / M) ^ (-2 : ℝ)) =
      fun x : ℝ => (1 + |x / M|) ^ (-2 : ℝ) := by
    funext x; rw [abs_div, abs_of_pos hM]
  rw [heq]
  have hint' : Integrable (fun x : ℝ => (1 + |x / M|) ^ (-2 : ℝ)) := by
    simpa only [div_eq_mul_inv] using hint.comp_mul_right' (inv_ne_zero hM.ne')
  refine ⟨hint', ?_⟩
  rw [Measure.integral_comp_div (fun y : ℝ => (1 + |y|) ^ (-2 : ℝ)) M, abs_of_pos hM, smul_eq_mul, heval]
  ring


private lemma tripleE2DyadBlock_mobius_expand {a : ℤ} (ha : a ≠ 0)
    {Q E M K L Δ : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hΔ : 0 < Δ)
    (s_h : ℤ) (H_cur : ℕ) (η lam : ℕ → ℂ) :
    tripleE2DyadBlock a Q E M K L Δ s_h H_cur (convSeq K L η lam) =
      ∑ g ∈ a.natAbs.divisors, (ArithmeticFunction.moebius g : ℂ) *
        ∑ e ∈ sqfreeDyadic E, ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊,
          ∑ d ∈ dyadicIoc K, ∑ ℓ ∈ dyadicIoc L,
            ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q =>
                g ∣ q ∧ c.Coprime (q * e) ∧ (d * ℓ).Coprime (q * e) ∧ c.Coprime (d * ℓ) ∧
                ((q * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
                Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)),
              ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
                (convSeq K L η lam c * star (η d) * star (lam ℓ)) *
                ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                  (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
                    SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
                    recipPhase c (s_h * a) h ((c - d * ℓ) / (q * e)) e d ℓ := by
  have hKpos : 0 < K := by linarith
  have hLpos : 0 < L := by linarith
  have ha0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha

  have hmu_div : ∀ k : ℕ, 1 ≤ k →
      (∑ d ∈ k.divisors, ArithmeticFunction.moebius d) = if k = 1 then 1 else 0 := by
    intro k hk
    have hconv := congrArg (fun f : ArithmeticFunction ℤ => f k) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun d e =>
      ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)] at hconv
    have hsimp : (∑ d ∈ k.divisors,
        ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (k / d)) =
        ∑ d ∈ k.divisors, ArithmeticFunction.moebius d := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hne : k / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd))
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (by omega) (Nat.dvd_of_mem_divisors hd)))).ne'
      simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hne]
    rw [hsimp, ArithmeticFunction.one_apply] at hconv; exact hconv
  have hmob_ind : ∀ q : ℕ, (if Nat.Coprime q a.natAbs then (1 : ℂ) else 0) =
      ∑ g ∈ a.natAbs.divisors, if g ∣ q then (ArithmeticFunction.moebius g : ℂ) else 0 := by
    intro q
    have hgcd : a.natAbs.divisors.filter (fun g => g ∣ q) = (Nat.gcd q a.natAbs).divisors := by
      ext g; simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      exact ⟨fun ⟨⟨hg, _⟩, hq⟩ => ⟨⟨hq, hg⟩, Nat.gcd_ne_zero_right ha0⟩,
        fun ⟨⟨hq, hg⟩, _⟩ => ⟨⟨hg, ha0⟩, hq⟩⟩
    rw [← Finset.sum_filter, hgcd]
    have h0 := hmu_div (Nat.gcd q a.natAbs) (Nat.gcd_pos_of_pos_right q (Nat.pos_of_ne_zero ha0))
    have hcast : (∑ g ∈ (Nat.gcd q a.natAbs).divisors, (ArithmeticFunction.moebius g : ℂ)) =
        ((∑ g ∈ (Nat.gcd q a.natAbs).divisors, ArithmeticFunction.moebius g : ℤ) : ℂ) := by push_cast; rfl
    rw [hcast, h0]; unfold Nat.Coprime; split_ifs <;> simp

  unfold tripleE2DyadBlock
  have hexp_mob : (∑ e ∈ sqfreeDyadic E,
        ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
          ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
            ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
              ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
                  Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
                  ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                  Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ n₂ < n₁),
                convSeq K L η lam n₁ * star (convSeq K L η lam n₂) *
                  ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                    (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
                      SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
                      recipPhase n₁ (s_h * a) h ((n₁ - n₂) / (q * e)) e 1 n₂) =
      ∑ g ∈ a.natAbs.divisors, (ArithmeticFunction.moebius g : ℂ) *
        ∑ e ∈ sqfreeDyadic E, ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊,
          ∑ d ∈ dyadicIoc K, ∑ ℓ ∈ dyadicIoc L,
            ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q =>
                g ∣ q ∧ c.Coprime (q * e) ∧ (d * ℓ).Coprime (q * e) ∧ c.Coprime (d * ℓ) ∧
                ((q * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
                Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)),
              ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
                (convSeq K L η lam c * star (η d) * star (lam ℓ)) *
                ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                  (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
                    SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
                    recipPhase c (s_h * a) h ((c - d * ℓ) / (q * e)) e d ℓ := by

    have hinner_eq : ∀ e ∈ sqfreeDyadic E,
        (∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
          ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
            ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
              ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
                  Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
                  ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                  Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ n₂ < n₁),
                convSeq K L η lam n₁ * star (convSeq K L η lam n₂) *
                  ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                    (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
                      SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
                      recipPhase n₁ (s_h * a) h ((n₁ - n₂) / (q * e)) e 1 n₂) =
        ∑ g ∈ a.natAbs.divisors, (ArithmeticFunction.moebius g : ℂ) *
          ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ∑ d ∈ dyadicIoc K, ∑ ℓ ∈ dyadicIoc L,
            ∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q =>
                g ∣ q ∧ c.Coprime (q * e) ∧ (d * ℓ).Coprime (q * e) ∧ c.Coprime (d * ℓ) ∧
                ((q * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
                Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)),
              ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
                (convSeq K L η lam c * star (η d) * star (lam ℓ)) *
                ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                  (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
                    SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
                    recipPhase c (s_h * a) h ((c - d * ℓ) / (q * e)) e d ℓ := by
      intro e _
      rw [Finset.sum_filter]
      have h1 : ∀ q ∈ Finset.Icc 1 ⌊3 * Q⌋₊,
          (if Nat.Coprime q a.natAbs then
            ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
              ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
                ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
                    Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
                    ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                    Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ n₂ < n₁),
                  convSeq K L η lam n₁ * star (convSeq K L η lam n₂) *
                    ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                      (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
                        SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
                        recipPhase n₁ (s_h * a) h ((n₁ - n₂) / (q * e)) e 1 n₂
          else 0) =
          ∑ g ∈ a.natAbs.divisors, (ArithmeticFunction.moebius g : ℂ) *
            ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ∑ d ∈ dyadicIoc K, ∑ ℓ ∈ dyadicIoc L,
              if g ∣ q ∧ c.Coprime (q * e) ∧ (d * ℓ).Coprime (q * e) ∧ c.Coprime (d * ℓ) ∧
                  ((q * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
                  Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ) then
                ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
                  (convSeq K L η lam c * star (η d) * star (lam ℓ)) *
                  ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                    (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
                      SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
                      recipPhase c (s_h * a) h ((c - d * ℓ) / (q * e)) e d ℓ
              else 0 := by
        intro q _
        have hstep1 : (if Nat.Coprime q a.natAbs then (1 : ℂ) else 0) *
            (((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
              ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
                ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
                    Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
                    ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                    Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ n₂ < n₁),
                  convSeq K L η lam n₁ * star (convSeq K L η lam n₂) *
                    ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                      (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
                        SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
                        recipPhase n₁ (s_h * a) h ((n₁ - n₂) / (q * e)) e 1 n₂) =
            if Nat.Coprime q a.natAbs then
              ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
                ∑ n₁ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₁ => Nat.Coprime n₁ (q * e)),
                  ∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
                      Nat.Coprime n₂ (q * e) ∧ Nat.Coprime n₁ n₂ ∧
                      ((q * e : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧
                      Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| ∧ n₂ < n₁),
                    convSeq K L η lam n₁ * star (convSeq K L η lam n₂) *
                      ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                        (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
                          SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
                          recipPhase n₁ (s_h * a) h ((n₁ - n₂) / (q * e)) e 1 n₂
            else 0 := by split_ifs <;> simp
        rw [← hstep1, hmob_ind q, Finset.sum_mul]

        have hconv_n2 : ∀ c : ℕ,
            (∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
                Nat.Coprime n₂ (q * e) ∧ Nat.Coprime c n₂ ∧
                ((q * e : ℕ) : ℤ) ∣ ((c : ℤ) - (n₂ : ℤ)) ∧
                Δ ≤ |(c : ℝ) - (n₂ : ℝ)| ∧ n₂ < c),
              convSeq K L η lam c * star (convSeq K L η lam n₂) *
                ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                  (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
                    SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
                    recipPhase c (s_h * a) h ((c - n₂) / (q * e)) e 1 n₂) =
            ∑ d ∈ dyadicIoc K, ∑ ℓ ∈ dyadicIoc L,
              if (d * ℓ).Coprime (q * e) ∧ c.Coprime (d * ℓ) ∧
                  ((q * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
                  Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ) then
                convSeq K L η lam c * star (η d) * star (lam ℓ) *
                  ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                    (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
                      SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
                      recipPhase c (s_h * a) h ((c - d * ℓ) / (q * e)) e d ℓ
              else 0 := by
          intro c
          set G : ℕ → ℂ := fun n₂ =>
            if Nat.Coprime n₂ (q * e) ∧ Nat.Coprime c n₂ ∧
                ((q * e : ℕ) : ℤ) ∣ ((c : ℤ) - (n₂ : ℤ)) ∧
                Δ ≤ |(c : ℝ) - (n₂ : ℝ)| ∧ n₂ < c then
              convSeq K L η lam c *
                ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                  (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
                    SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
                    recipPhase c (s_h * a) h ((c - n₂) / (q * e)) e 1 n₂
            else 0
          have hlhs_G : (∑ n₂ ∈ (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊).filter (fun n₂ =>
                Nat.Coprime n₂ (q * e) ∧ Nat.Coprime c n₂ ∧
                ((q * e : ℕ) : ℤ) ∣ ((c : ℤ) - (n₂ : ℤ)) ∧
                Δ ≤ |(c : ℝ) - (n₂ : ℝ)| ∧ n₂ < c),
              convSeq K L η lam c * star (convSeq K L η lam n₂) *
                ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                  (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
                    SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
                    recipPhase c (s_h * a) h ((c - n₂) / (q * e)) e 1 n₂) =
              ∑ n₂ ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, star (convSeq K L η lam n₂) * G n₂ := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n₂ _ => ?_
            dsimp only [G]; split_ifs <;> ring
          rw [hlhs_G]
          have hstar_conv : (∑ n₂ ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, star (convSeq K L η lam n₂) * G n₂) =
              ∑ d ∈ dyadicIoc K, ∑ ℓ ∈ dyadicIoc L, star (η d) * star (lam ℓ) * G (d * ℓ) := by
            have hconj := convSeq_sum_eq hKpos.le hLpos.le (fun d => star (η d)) (fun ℓ => star (lam ℓ)) G
            rw [← hconj]
            refine Finset.sum_congr rfl fun n₂ _ => ?_
            congr 1; unfold convSeq; simp only [star_sum]; refine Finset.sum_congr rfl fun d _ =>
              Finset.sum_congr rfl fun ℓ _ => by split_ifs <;> simp [star_mul']
          rw [hstar_conv]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun ℓ _ => ?_
          dsimp only [G]
          have hΔ_iff : (Δ ≤ |(c : ℝ) - ((d * ℓ : ℕ) : ℝ)| ∧ d * ℓ < c) ↔
              Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ) := by
            constructor
            · rintro ⟨h1, hlt⟩
              have hpos : (0 : ℝ) < (c : ℝ) - ((d * ℓ : ℕ) : ℝ) := by
                have : ((d * ℓ : ℕ) : ℝ) < (c : ℝ) := by exact_mod_cast hlt
                linarith
              rwa [abs_of_pos hpos] at h1
            · intro h1
              have hpos : (0 : ℝ) < (c : ℝ) - ((d * ℓ : ℕ) : ℝ) := by linarith
              refine ⟨by rwa [abs_of_pos hpos], ?_⟩
              exact_mod_cast (show ((d * ℓ : ℕ) : ℝ) < (c : ℝ) by linarith)
          have hrp1 : ∀ h : ℤ, recipPhase c (s_h * a) h ((c - d * ℓ) / (q * e)) e 1 (d * ℓ) =
              recipPhase c (s_h * a) h ((c - d * ℓ) / (q * e)) e d ℓ := fun h => by
            unfold recipPhase; simp only [one_mul]
          split_ifs with h1 h2 h3
          · simp_rw [hrp1]; ring
          · exact absurd ⟨h1.1, h1.2.1, h1.2.2.1, hΔ_iff.mp h1.2.2.2⟩ h2
          · exact absurd ⟨h3.1, h3.2.1, h3.2.2.1, hΔ_iff.mpr h3.2.2.2⟩ h1
          · ring
        refine Finset.sum_congr rfl fun g _ => ?_
        split_ifs with hg
        · congr 1
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          split_ifs with hc
          · rw [hconv_n2 c, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            split_ifs with h1 h2 h3
            · ring
            · exact absurd ⟨hg, hc, h1⟩ h2
            · exact absurd h3.2.2 h1
            · simp
          · rw [mul_zero]; symm
            refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun ℓ _ => ?_
            have hnot : ¬ (g ∣ q ∧ c.Coprime (q * e) ∧ (d * ℓ).Coprime (q * e) ∧ c.Coprime (d * ℓ) ∧
                ((q * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧ Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)) :=
              fun h => hc h.2.1
            simp only [hnot, ↓reduceIte]
        · rw [zero_mul]; symm
          rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun c _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun d _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun ℓ _ => ?_
          have hnot : ¬ (g ∣ q ∧ c.Coprime (q * e) ∧ (d * ℓ).Coprime (q * e) ∧ c.Coprime (d * ℓ) ∧
              ((q * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧ Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)) :=
            fun h => hg h.1
          simp only [hnot, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl hinner_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => by rw [← Finset.mul_sum]
  exact hexp_mob


private lemma dyadicRBlock_comm_sum {a' : ℤ} {g K_R : ℕ} {Q E M K L Δ : ℝ} {s_h : ℤ} {H_cur : ℕ}
    (η lam : ℕ → ℂ) :
    (∑ k ∈ (Finset.range K_R).filter (fun k => (g : ℝ) * Δ / (10 * Q * E) ≤ ((2 ^ k : ℕ) : ℝ)),
      dyadicRBlock a' g Q E M K L Δ s_h H_cur (2 ^ k) η lam) =
      ∑ e ∈ sqfreeDyadic E, ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊,
        ∑ d ∈ dyadicIoc K, ∑ ℓ ∈ dyadicIoc L,
          ∑ k ∈ (Finset.range K_R).filter (fun k => (g : ℝ) * Δ / (10 * Q * E) ≤ ((2 ^ k : ℕ) : ℝ)),
            ∑ r' ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter (fun r' =>
                g ∣ r' ∧ c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
                ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
                Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)),
              let q := g * ((c - d * ℓ) / (r' * e))
              ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
                (convSeq K L η lam c * star (η d) * star (lam ℓ)) *
                ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                  (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
                    SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
                    recipPhase c a' h r' e d ℓ := by
  unfold dyadicRBlock
  let T (r' c d e ℓ : ℕ) : ℂ :=
    let q := g * ((c - d * ℓ) / (r' * e))
    ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
      (convSeq K L η lam c * star (η d) * star (lam ℓ)) *
      ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
        (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
          SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
          recipPhase c a' h r' e d ℓ
  let F (e c d ℓ r' : ℕ) : ℂ :=
    if g ∣ r' ∧ c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
        ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
        Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ) then T r' c d e ℓ else 0
  have hl : ∀ k, (∑ r' ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter (fun r' => g ∣ r'),
        ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ∑ d ∈ dyadicIoc K, ∑ e ∈ sqfreeDyadic E,
          ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
              c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
              ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
              Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)), T r' c d e ℓ) =
      ∑ e ∈ sqfreeDyadic E, ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊,
        ∑ d ∈ dyadicIoc K, ∑ ℓ ∈ dyadicIoc L,
          ∑ r' ∈ Finset.Ioc (2 ^ k) (2 * 2 ^ k), F e c d ℓ r' := by
    intro k
    have h1 : ∀ r', (∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ∑ d ∈ dyadicIoc K, ∑ e ∈ sqfreeDyadic E,
          ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
              c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
              ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
              Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)), T r' c d e ℓ) =
        ∑ e ∈ sqfreeDyadic E, ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊,
          ∑ d ∈ dyadicIoc K, ∑ ℓ ∈ dyadicIoc L,
            if c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
                ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
                Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ) then T r' c d e ℓ else 0 := by
      intro r'
      simp_rw [Finset.sum_filter]
      have hswap_e : ∀ c : ℕ, (∑ d ∈ dyadicIoc K, ∑ e ∈ sqfreeDyadic E, ∑ ℓ ∈ dyadicIoc L,
            if c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
                ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
                Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ) then T r' c d e ℓ else 0) =
          ∑ e ∈ sqfreeDyadic E, ∑ d ∈ dyadicIoc K, ∑ ℓ ∈ dyadicIoc L,
            if c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
                ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
                Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ) then T r' c d e ℓ else 0 := fun _ => Finset.sum_comm
      simp_rw [hswap_e]; exact Finset.sum_comm
    rw [Finset.sum_filter]
    have h2 : (∑ r' ∈ Finset.Ioc (2 ^ k) (2 * 2 ^ k),
          if g ∣ r' then ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ∑ d ∈ dyadicIoc K, ∑ e ∈ sqfreeDyadic E,
            ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
                c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
                ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
                Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)), T r' c d e ℓ else 0) =
        ∑ r' ∈ Finset.Ioc (2 ^ k) (2 * 2 ^ k), ∑ e ∈ sqfreeDyadic E, ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊,
          ∑ d ∈ dyadicIoc K, ∑ ℓ ∈ dyadicIoc L, F e c d ℓ r' := by
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [h1 r']; dsimp only [F]
      split_ifs with hg'
      · refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun ℓ _ => by simp [hg']
      · symm; refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun c _ =>
          Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun ℓ _ => by simp [hg']
    rw [h2]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
  rw [Finset.sum_congr rfl fun k _ => hl k]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_filter]



private lemma q_to_r_bij_single {a : ℤ} {Q E M K L Δ : ℝ} {s_h : ℤ} {H_cur g e c d ℓ : ℕ}
    (hQ : 1 ≤ Q) (hE : 1 ≤ E) (_hK : 1 ≤ K) (_hL : 1 ≤ L) (hΔ : 0 < Δ) (hQE_Δ : 12 * Q * E ≤ Δ)
    (hg_pos : 0 < g) (hg_le : g ≤ a.natAbs) (hga_eq : ((s_h * a) / (g : ℤ)) * (g : ℤ) = s_h * a)
    (he_lo : E < (e : ℝ)) (he_hi : (e : ℝ) ≤ 2 * E) (hc_hi : (c : ℝ) ≤ 4 * K * L)
    (η lam : ℕ → ℂ) :
    let K_R := Nat.log 2 ⌊8 * (a.natAbs : ℝ) * K * L / (Q * E)⌋₊ + 1
    (∑ q ∈ (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q =>
        g ∣ q ∧ c.Coprime (q * e) ∧ (d * ℓ).Coprime (q * e) ∧ c.Coprime (d * ℓ) ∧
        ((q * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧ Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)),
      ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
        (convSeq K L η lam c * star (η d) * star (lam ℓ)) *
        ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
          (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
            SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
            recipPhase c (s_h * a) h ((c - d * ℓ) / (q * e)) e d ℓ) =
      ∑ k ∈ (Finset.range K_R).filter (fun k => (g : ℝ) * Δ / (10 * Q * E) ≤ ((2 ^ k : ℕ) : ℝ)),
        ∑ r' ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter (fun r' =>
            g ∣ r' ∧ c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
            ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
            Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)),
          let q := g * ((c - d * ℓ) / (r' * e))
          ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
            (convSeq K L η lam c * star (η d) * star (lam ℓ)) *
            ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
              (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
                SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
                recipPhase c ((s_h * a) / (g : ℤ)) h r' e d ℓ := by
  intro K_R
  have hQpos : 0 < Q := by linarith
  have hEpos : 0 < E := by linarith
  set Kset := (Finset.range K_R).filter (fun k => (g : ℝ) * Δ / (10 * Q * E) ≤ ((2 ^ k : ℕ) : ℝ))
  set Qfin := (Finset.Icc 1 ⌊3 * Q⌋₊).filter (fun q =>
    g ∣ q ∧ c.Coprime (q * e) ∧ (d * ℓ).Coprime (q * e) ∧ c.Coprime (d * ℓ) ∧
    ((q * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧ Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ))
  set Rfin := (Kset.biUnion (fun k => Finset.Ioc (2 ^ k) (2 * 2 ^ k))).filter (fun r' =>
    g ∣ r' ∧ c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
    ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧ Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ))
  have hrhs_bi : (∑ k ∈ Kset, ∑ r' ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter (fun r' =>
        g ∣ r' ∧ c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
        ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
        Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)),
      let q := g * ((c - d * ℓ) / (r' * e))
      ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
        (convSeq K L η lam c * star (η d) * star (lam ℓ)) *
        ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
          (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
            SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
            recipPhase c ((s_h * a) / (g : ℤ)) h r' e d ℓ) =
      ∑ r' ∈ Rfin,
        let q := g * ((c - d * ℓ) / (r' * e))
        ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
          (convSeq K L η lam c * star (η d) * star (lam ℓ)) *
          ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
            (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
              SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
              recipPhase c ((s_h * a) / (g : ℤ)) h r' e d ℓ := by
    have hdisj : (Kset : Set ℕ).PairwiseDisjoint (fun k => Finset.Ioc (2 ^ k) (2 * 2 ^ k)) := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro r' h1 h2
      obtain ⟨a1, b1⟩ := Finset.mem_Ioc.mp h1
      obtain ⟨a2, b2⟩ := Finset.mem_Ioc.mp h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : 2 * 2 ^ k₁ ≤ 2 ^ k₂ := by
          have : k₁ + 1 ≤ k₂ := hlt
          calc 2 * 2 ^ k₁ = 2 ^ (k₁ + 1) := by rw [pow_succ]; ring
            _ ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) this
        omega
      · have hle : 2 * 2 ^ k₂ ≤ 2 ^ k₁ := by
          have : k₂ + 1 ≤ k₁ := hgt
          calc 2 * 2 ^ k₂ = 2 ^ (k₂ + 1) := by rw [pow_succ]; ring
            _ ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by norm_num) this
        omega
    symm
    dsimp only [Rfin]
    rw [Finset.sum_filter, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun k _ => (Finset.sum_filter _ _).symm
  rw [hrhs_bi]
  have hQ_nz : (∑ q ∈ Qfin,
      ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
        (convSeq K L η lam c * star (η d) * star (lam ℓ)) *
        ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
          (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
            SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
            recipPhase c (s_h * a) h ((c - d * ℓ) / (q * e)) e d ℓ) =
      ∑ q ∈ Qfin.filter (fun q : ℕ => SwitchSqrt.bumpFun ((q : ℝ) / Q) ≠ 0),
        ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
          (convSeq K L η lam c * star (η d) * star (lam ℓ)) *
          ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
            (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
              SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
              recipPhase c (s_h * a) h ((c - d * ℓ) / (q * e)) e d ℓ := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot => ?_
    have hb0 : SwitchSqrt.bumpFun ((q : ℝ) / Q) = 0 := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hq, hne⟩)
    simp [hb0]
  have hR_nz : (∑ r' ∈ Rfin,
      let q := g * ((c - d * ℓ) / (r' * e))
      ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
        (convSeq K L η lam c * star (η d) * star (lam ℓ)) *
        ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
          (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
            SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
            recipPhase c ((s_h * a) / (g : ℤ)) h r' e d ℓ) =
      ∑ r' ∈ Rfin.filter (fun r' : ℕ => SwitchSqrt.bumpFun (((g * ((c - d * ℓ) / (r' * e)) : ℕ) : ℝ) / Q) ≠ 0),
        let q := g * ((c - d * ℓ) / (r' * e))
        ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
          (convSeq K L η lam c * star (η d) * star (lam ℓ)) *
          ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
            (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
              SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
              recipPhase c ((s_h * a) / (g : ℤ)) h r' e d ℓ := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun r' hr' hnot => ?_
    have hb0 : SwitchSqrt.bumpFun (((g * ((c - d * ℓ) / (r' * e)) : ℕ) : ℝ) / Q) = 0 := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hr', hne⟩)
    dsimp only; rw [hb0]; simp
  rw [hQ_nz, hR_nz]
  refine Finset.sum_bij (fun q _ => g * ((c - d * ℓ) / (q * e))) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hq_mem, hbnz⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_Icc, hgdvd, _, _, hcop_cdl, hdvd, hΔ_le⟩ := Finset.mem_filter.mp hq_mem
    have hlt : d * ℓ < c := by exact_mod_cast (show ((d * ℓ : ℕ) : ℝ) < (c : ℝ) by linarith)
    have hq_lo : Q / 2 < (q : ℝ) := by
      have h1 : (1 / 2 : ℝ) < (q : ℝ) / Q := by by_contra hle; exact hbnz (SwitchSqrt.bumpFun_eq_zero_of_le (not_lt.mp hle))
      linarith [(lt_div_iff₀ hQpos).mp h1]
    have hq_hi : (q : ℝ) < 5 * Q / 2 := by
      have h1 : (q : ℝ) / Q < 5 / 2 := by by_contra hge; exact hbnz (SwitchSqrt.bumpFun_eq_zero_of_ge (not_lt.mp hge))
      linarith [(div_lt_iff₀ hQpos).mp h1]
    obtain ⟨q', rfl⟩ := hgdvd
    set r0 := (c - d * ℓ) / (g * q' * e)
    have heq_mul : g * q' * e * r0 + d * ℓ = c := h5TripleRoughBFI0_nat_mul_div_add_of_int_dvd hlt hdvd
    have hr0_pos : 0 < r0 := by
      by_contra h0; have hr0z : r0 = 0 := Nat.eq_zero_of_not_pos h0
      rw [hr0z, mul_zero, zero_add] at heq_mul; omega
    have hq'_pos : 0 < q' := by
      have h1 := (Finset.mem_Icc.mp hq_Icc).1
      by_contra h0; have hq0 : q' = 0 := Nat.eq_zero_of_not_pos h0
      rw [hq0, mul_zero] at h1; exact Nat.not_succ_le_zero 0 h1
    have he_pos : 0 < e := by exact_mod_cast (show (0 : ℝ) < (e : ℝ) by linarith)
    set r' := g * r0
    have hr'e_mul : q' * (r' * e) + d * ℓ = c := by
      have h1 : q' * (r' * e) = g * q' * e * r0 := by dsimp only [r']; ring
      omega
    have hr'e_dvd : ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) :=
      ⟨(q' : ℤ), by have := congrArg (fun n : ℕ => (n : ℤ)) hr'e_mul; push_cast at this ⊢; linarith⟩
    have hq_back : g * ((c - d * ℓ) / (r' * e)) = g * q' := by
      have hsub : c - d * ℓ = (r' * e) * q' := by
        have h1 : (r' * e) * q' = q' * (r' * e) := mul_comm _ _
        omega
      rw [hsub, Nat.mul_div_cancel_left q' (Nat.mul_pos (Nat.mul_pos hg_pos hr0_pos) he_pos)]
    have hcop_all := coprime_of_mul_add_eq hcop_cdl hr'e_mul
    have hmul_real : ((g * q' : ℕ) : ℝ) * ((r' * e : ℕ) : ℝ) = (g : ℝ) * ((c : ℝ) - ((d * ℓ : ℕ) : ℝ)) := by
      have hsub : c - d * ℓ = g * q' * e * r0 := by omega
      have hnat : (g * q') * (r' * e) = g * (c - d * ℓ) := by rw [hsub]; dsimp only [r']; ring
      have hcast := congrArg (fun n : ℕ => (n : ℝ)) hnat
      push_cast at hcast ⊢
      rw [Nat.cast_sub hlt.le] at hcast; push_cast at hcast; linarith
    have hr'_lo : (g : ℝ) * Δ / (5 * Q * E) < (r' : ℝ) := by
      have h1 : (g : ℝ) * Δ ≤ ((g * q' : ℕ) : ℝ) * ((r' * e : ℕ) : ℝ) := by
        rw [hmul_real]; exact mul_le_mul_of_nonneg_left hΔ_le (Nat.cast_nonneg g)
      have h2 : ((g * q' : ℕ) : ℝ) * ((r' * e : ℕ) : ℝ) < (5 * Q / 2) * ((r' : ℝ) * (2 * E)) := by
        push_cast
        have hr'pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast (Nat.mul_pos hg_pos hr0_pos)
        calc ((g : ℝ) * (q' : ℝ)) * ((r' : ℝ) * (e : ℝ))
            < (5 * Q / 2) * ((r' : ℝ) * (e : ℝ)) := mul_lt_mul_of_pos_right (by push_cast at hq_hi; exact hq_hi) (by positivity)
          _ ≤ (5 * Q / 2) * ((r' : ℝ) * (2 * E)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he_hi hr'pos.le) (by positivity)
      have h3 : (g : ℝ) * Δ < (r' : ℝ) * (5 * Q * E) := by linarith
      exact (div_lt_iff₀ (by positivity)).mpr h3
    have hr'_hi : (r' : ℝ) < 8 * (g : ℝ) * K * L / (Q * E) := by
      have h1 : ((g * q' : ℕ) : ℝ) * ((r' * e : ℕ) : ℝ) ≤ (g : ℝ) * (4 * K * L) := by
        rw [hmul_real]; exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (d * ℓ) (α := ℝ)]) (Nat.cast_nonneg g)
      have h2 : (Q / 2) * ((r' : ℝ) * E) < ((g * q' : ℕ) : ℝ) * ((r' * e : ℕ) : ℝ) := by
        push_cast
        have hr'pos : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast (Nat.mul_pos hg_pos hr0_pos)
        calc (Q / 2) * ((r' : ℝ) * E)
            < ((g : ℝ) * (q' : ℝ)) * ((r' : ℝ) * E) := mul_lt_mul_of_pos_right (by push_cast at hq_lo; exact hq_lo) (by positivity)
          _ < ((g : ℝ) * (q' : ℝ)) * ((r' : ℝ) * (e : ℝ)) := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left he_lo hr'pos) (by positivity)
      have h3 : (r' : ℝ) * (Q * E) < 8 * (g : ℝ) * K * L := by linarith
      exact (lt_div_iff₀ (by positivity)).mpr h3
    have hr'_ge2 : 2 ≤ r' := by
      have h2 : (2 : ℝ) < (r' : ℝ) := by
        have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
        have h1 : (2 : ℝ) ≤ (g : ℝ) * Δ / (5 * Q * E) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith
        linarith
      exact_mod_cast h2.le
    set k := Nat.log 2 (r' - 1)
    have hk_mem_Ioc : r' ∈ Finset.Ioc (2 ^ k) (2 * 2 ^ k) := by
      have hlo : 2 ^ k ≤ r' - 1 := Nat.pow_log_le_self 2 (by omega)
      have hhi : r' - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two (r' - 1)
      rw [pow_succ] at hhi
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hk_mem_Kset : k ∈ Kset := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · have hr'le : r' - 1 ≤ ⌊8 * (a.natAbs : ℝ) * K * L / (Q * E)⌋₊ := by
          refine Nat.le_floor ?_
          have hga : (g : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast hg_le
          have hsub : ((r' - 1 : ℕ) : ℝ) ≤ (r' : ℝ) := by exact_mod_cast Nat.sub_le r' 1
          calc ((r' - 1 : ℕ) : ℝ) ≤ (r' : ℝ) := hsub
            _ ≤ 8 * (g : ℝ) * K * L / (Q * E) := hr'_hi.le
            _ ≤ 8 * (a.natAbs : ℝ) * K * L / (Q * E) := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        exact Nat.lt_succ_of_le (Nat.log_mono_right hr'le)
      · have h2k : (r' : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hk_mem_Ioc).2
        linarith [show (g : ℝ) * Δ / (10 * Q * E) = ((g : ℝ) * Δ / (5 * Q * E)) / 2 by ring]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨k, hk_mem_Kset, hk_mem_Ioc⟩,
      dvd_mul_right g r0, hcop_all.2.2.1, hcop_cdl, hcop_all.2.2.2, hr'e_dvd, hΔ_le⟩, ?_⟩
    rwa [hq_back]
  · intro q₁ hq₁ q₂ hq₂ heq_r
    obtain ⟨hq1_m, _⟩ := Finset.mem_filter.mp hq₁
    obtain ⟨hq2_m, _⟩ := Finset.mem_filter.mp hq₂
    obtain ⟨hq1_Icc, hgd1, _, _, _, hdvd1, hΔ1⟩ := Finset.mem_filter.mp hq1_m
    obtain ⟨hq2_Icc, hgd2, _, _, _, hdvd2, _⟩ := Finset.mem_filter.mp hq2_m
    have hlt : d * ℓ < c := by exact_mod_cast (show ((d * ℓ : ℕ) : ℝ) < (c : ℝ) by linarith)
    have h1 := h5TripleRoughBFI0_nat_mul_div_add_of_int_dvd hlt hdvd1
    have h2 := h5TripleRoughBFI0_nat_mul_div_add_of_int_dvd hlt hdvd2
    have hdiv_eq : (c - d * ℓ) / (q₁ * e) = (c - d * ℓ) / (q₂ * e) :=
      Nat.eq_of_mul_eq_mul_left hg_pos heq_r
    have hr_pos : 0 < (c - d * ℓ) / (q₁ * e) := by
      by_contra h0; have hrz : (c - d * ℓ) / (q₁ * e) = 0 := Nat.eq_zero_of_not_pos h0
      rw [hrz, mul_zero, zero_add] at h1; omega
    have he_pos : 0 < e := by exact_mod_cast (show (0 : ℝ) < (e : ℝ) by linarith)
    have hmul_eq : (q₁ * e) * ((c - d * ℓ) / (q₁ * e)) = (q₂ * e) * ((c - d * ℓ) / (q₁ * e)) := by
      rw [← hdiv_eq] at h2; omega
    exact Nat.eq_of_mul_eq_mul_right he_pos (Nat.eq_of_mul_eq_mul_right hr_pos hmul_eq)
  · intro r' hr'
    obtain ⟨hr'_m, hbnz⟩ := Finset.mem_filter.mp hr'
    obtain ⟨hr'_bi, hgdvd, _, hcop_cdl, _, hdvd, hΔ_le⟩ := Finset.mem_filter.mp hr'_m
    have hlt : d * ℓ < c := by exact_mod_cast (show ((d * ℓ : ℕ) : ℝ) < (c : ℝ) by linarith)
    obtain ⟨r0, rfl⟩ := hgdvd
    set q' := (c - d * ℓ) / (g * r0 * e)
    have heq_mul : g * r0 * e * q' + d * ℓ = c := h5TripleRoughBFI0_nat_mul_div_add_of_int_dvd hlt hdvd
    have hq'_pos : 0 < q' := by
      by_contra h0; have hq0 : q' = 0 := Nat.eq_zero_of_not_pos h0
      rw [hq0, mul_zero, zero_add] at heq_mul; omega
    have hr0_pos : 0 < r0 := by
      obtain ⟨k, _, hk_Ioc⟩ := Finset.mem_biUnion.mp hr'_bi
      have h1 := (Finset.mem_Ioc.mp hk_Ioc).1
      by_contra h0; have hr0z : r0 = 0 := Nat.eq_zero_of_not_pos h0
      rw [hr0z, mul_zero] at h1; exact Nat.not_lt_zero _ h1
    have he_pos : 0 < e := by exact_mod_cast (show (0 : ℝ) < (e : ℝ) by linarith)
    set q := g * q'
    have hqe_mul : q * (r0 * e) + d * ℓ = c := by
      have h1 : q * (r0 * e) = g * r0 * e * q' := by dsimp only [q]; ring
      omega
    have hqe_dvd : ((q * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) :=
      ⟨(r0 : ℤ), by have := congrArg (fun n : ℕ => (n : ℤ)) hqe_mul; push_cast at this ⊢; linarith⟩
    have hq_hi : (q : ℝ) < 5 * Q / 2 := by
      have h1 : (q : ℝ) / Q < 5 / 2 := by by_contra hge; exact hbnz (SwitchSqrt.bumpFun_eq_zero_of_ge (not_lt.mp hge))
      linarith [(div_lt_iff₀ hQpos).mp h1]
    have hq_Icc : q ∈ Finset.Icc 1 ⌊3 * Q⌋₊ :=
      Finset.mem_Icc.mpr ⟨Nat.mul_pos hg_pos hq'_pos, Nat.le_floor (by linarith)⟩
    have hcop_all := coprime_of_mul_add_eq hcop_cdl hqe_mul
    have hr'_back : g * ((c - d * ℓ) / (q * e)) = g * r0 := by
      have hsub : c - d * ℓ = (q * e) * r0 := by
        have h1 : (q * e) * r0 = g * r0 * e * q' := by dsimp only [q]; ring
        omega
      rw [hsub, Nat.mul_div_cancel_left r0 (Nat.mul_pos (Nat.mul_pos hg_pos hq'_pos) he_pos)]
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hq_Icc, dvd_mul_right g q', hcop_all.1, hcop_all.2.1,
      hcop_cdl, hqe_dvd, hΔ_le⟩, hbnz⟩, hr'_back⟩
  · intro q hq
    obtain ⟨hq_m, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_Icc, hgdvd, _, _, _, hdvd, hΔ_le⟩ := Finset.mem_filter.mp hq_m
    have hlt : d * ℓ < c := by exact_mod_cast (show ((d * ℓ : ℕ) : ℝ) < (c : ℝ) by linarith)
    obtain ⟨q', rfl⟩ := hgdvd
    set r0 := (c - d * ℓ) / (g * q' * e)
    have heq_mul : g * q' * e * r0 + d * ℓ = c := h5TripleRoughBFI0_nat_mul_div_add_of_int_dvd hlt hdvd
    have hr0_pos : 0 < r0 := by
      by_contra h0; have hr0z : r0 = 0 := Nat.eq_zero_of_not_pos h0
      rw [hr0z, mul_zero, zero_add] at heq_mul; omega
    have he_pos : 0 < e := by exact_mod_cast (show (0 : ℝ) < (e : ℝ) by linarith)
    have hq_back : g * ((c - d * ℓ) / (g * r0 * e)) = g * q' := by
      have hsub : c - d * ℓ = (g * r0 * e) * q' := by
        have h1 : (g * r0 * e) * q' = g * q' * e * r0 := by ring
        omega
      rw [hsub, Nat.mul_div_cancel_left q' (Nat.mul_pos (Nat.mul_pos hg_pos hr0_pos) he_pos)]
    dsimp only
    rw [hq_back]
    refine congrArg ((((SwitchSqrt.bumpFun (((g * q' : ℕ) : ℝ) / Q) / ((g * q' : ℕ) : ℝ) : ℝ) : ℂ) *
        (convSeq K L η lam c * star (η d) * star (lam ℓ))) * ·)
      (Finset.sum_congr rfl fun h _ => congrArg (((DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
        SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / ((g * q' : ℕ) : ℝ))) * ·) ?_)
    unfold recipPhase
    split_ifs with hc0
    · have : NeZero c := ⟨hc0.ne'⟩
      refine congrArg ZMod.stdAddChar (congrArg (· * _) ?_)
      have h1 : ((s_h * a) * h : ℤ) * ((r0 * e : ℕ) : ℤ) =
          (((s_h * a) / (g : ℤ)) * h : ℤ) * (((g * r0) * e : ℕ) : ℤ) := by
        calc ((s_h * a) * h : ℤ) * ((r0 * e : ℕ) : ℤ)
            = (((s_h * a) / (g : ℤ)) * (g : ℤ) * h) * ((r0 * e : ℕ) : ℤ) := by rw [hga_eq]
          _ = (((s_h * a) / (g : ℤ)) * h : ℤ) * (((g * r0) * e : ℕ) : ℤ) := by push_cast; ring
      have h2 := congrArg (fun t : ℤ => (t : ZMod c)) h1
      simpa only [Int.cast_mul, Int.cast_natCast] using h2
    · rfl



theorem tripleE2DyadBlock_eq_sum_dyadicRBlock {a : ℤ} (ha : a ≠ 0)
    {Q E M K L Δ : ℝ} (hQ : 1 ≤ Q) (hE : 1 ≤ E) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hΔ : 0 < Δ) (hQE_Δ : 12 * Q * E ≤ Δ)
    {s_h : ℤ} (_hs : s_h.natAbs = 1) (H_cur : ℕ) (η lam : ℕ → ℂ) :
    let K_R := Nat.log 2 ⌊8 * (a.natAbs : ℝ) * K * L / (Q * E)⌋₊ + 1
    tripleE2DyadBlock a Q E M K L Δ s_h H_cur (convSeq K L η lam) =
      ∑ g ∈ a.natAbs.divisors, (ArithmeticFunction.moebius g : ℂ) *
        ∑ k ∈ (Finset.range K_R).filter (fun k => (g : ℝ) * Δ / (10 * Q * E) ≤ ((2 ^ k : ℕ) : ℝ)),
          dyadicRBlock ((s_h * a) / (g : ℤ)) g Q E M K L Δ s_h H_cur (2 ^ k) η lam := by
  intro K_R
  have ha0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  rw [tripleE2DyadBlock_mobius_expand ha hK hL hΔ s_h H_cur η lam]
  refine Finset.sum_congr rfl fun g hg => ?_
  refine congrArg ((ArithmeticFunction.moebius g : ℂ) * ·) ?_
  have hg_dvd : g ∣ a.natAbs := Nat.dvd_of_mem_divisors hg
  have hg_pos : 0 < g := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero ha0 hg_dvd)
  have hg_le : g ≤ a.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hg_dvd
  have hga_eq : ((s_h * a) / (g : ℤ)) * (g : ℤ) = s_h * a := by
    have hdvdZ : (g : ℤ) ∣ s_h * a := dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hg_dvd) s_h
    exact Int.ediv_mul_cancel hdvdZ
  rw [dyadicRBlock_comm_sum]
  refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun c hc =>
    Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun ℓ _ => ?_
  have he_lo : E < (e : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _)
    (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1)
  have he_hi : (e : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).2).trans
    (Nat.floor_le (by positivity))
  have hc_hi : (c : ℝ) ≤ 4 * K * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hc).2).trans (Nat.floor_le (by positivity))
  exact q_to_r_bij_single hQ hE hK hL hΔ hQE_Δ hg_pos hg_le hga_eq he_lo he_hi hc_hi η lam


private lemma dyadicRBlock_peetre_cs_bound {C_sep : ℝ} (hCsep : 0 < C_sep)
    (hpeetre : ∀ {u A B_y M_A M_B : ℝ}, u ∈ Set.Icc ((1 : ℝ) / 5) 5 →
      1 ≤ M_A → 1 ≤ M_B → 0 ≤ A → A ≤ M_A → 0 ≤ B_y → B_y ≤ M_B →
      ∀ ξ η : ℝ, ‖peetreKernel u A B_y ξ η‖ ≤
        C_sep * (1 + |ξ| / M_A) ^ (-2 : ℝ) * (1 + |η| / M_B) ^ (-2 : ℝ))
    {a' : ℤ} {g : ℕ} {Q E K L Δ M_lam B_sq u ω t_f : ℝ} {H_cur R_cur : ℕ}
    {η lam : ℕ → ℂ}
    (hg : 1 ≤ g) (hQ : 1 ≤ Q) (hE : 1 ≤ E) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hΔ : 0 < Δ) (hΔ_hi : Δ ≤ K * L / 2)
    (hR_lo : (g : ℝ) * Δ / (10 * Q * E) ≤ (R_cur : ℝ))
    (hMlam : 0 ≤ M_lam) (hu : u ∈ Set.Icc ((1 : ℝ) / 5) 5)
    (hlam : ∀ ℓ ∈ dyadicIoc L, ‖lam ℓ‖ ≤ M_lam)
    (hsq_bd : ∀ (w_rel : ℕ → ℕ → ℕ → ℂ),
      (∀ r e ℓ, ‖w_rel r e ℓ‖ ≤ M_lam) →
      (R_cur : ℝ) * reducedOuterSq a' E K L R_cur H_cur ω w_rel ≤ B_sq) :
    ‖∑ r' ∈ (Finset.Ioc R_cur (2 * R_cur)).filter (fun r' => g ∣ r'),
        ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊,
          ∑ d ∈ dyadicIoc K,
            (convSeq K L η lam c * star (η d) *
              SwitchSqrt.eC (t_f * Real.log (((⌊(c : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (d : ℝ)))) *
            ∑ e ∈ sqfreeDyadic E,
              ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
                  c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
                  ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ))),
                let A := (g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ))
                let B_y := (g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))
                let t_c := (c : ℝ) / (K * L)
                let t_d := (d : ℝ) / K
                (SwitchSqrt.bumpC (A * t_c - B_y * t_d) * SwitchSqrt.bumpC (u * (A * t_c - B_y * t_d))) *
                  (star (lam ℓ) * SwitchSqrt.eC (-(t_f * Real.log (ℓ : ℝ)))) *
                  ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                    DistributionSwitch.positiveFreqWeight H_cur ω h *
                      recipPhase c a' h r' e d ℓ‖ ≤
      (800 * C_sep) * (K * L / Δ) ^ 2 *
        Real.sqrt ((∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ‖convSeq K L η lam c‖ ^ 2) *
          (∑ d ∈ dyadicIoc K, ‖η d‖ ^ 2) * B_sq) := by
  have hQpos : 0 < Q := by linarith
  have hEpos : 0 < E := by linarith
  have hKpos : 0 < K := by linarith
  have hLpos : 0 < L := by linarith
  have hKLpos : 0 < K * L := by positivity
  have hKL1 : 1 ≤ K * L := by nlinarith
  set S_α : ℝ := ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ‖convSeq K L η lam c‖ ^ 2
  set S_η : ℝ := ∑ d ∈ dyadicIoc K, ‖η d‖ ^ 2
  have hSα_nn : 0 ≤ S_α := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSη_nn : 0 ≤ S_η := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set M_A : ℝ := 10 * K * L / Δ
  set M_B : ℝ := 20 * K * L / Δ
  have hMA1 : 1 ≤ M_A := by dsimp only [M_A]; rw [le_div_iff₀ hΔ]; linarith
  have hMB1 : 1 ≤ M_B := by dsimp only [M_B]; rw [le_div_iff₀ hΔ]; linarith
  let G_t_val : ℂ :=
    ∑ r' ∈ (Finset.Ioc R_cur (2 * R_cur)).filter (fun r' => g ∣ r'),
      ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊,
        ∑ d ∈ dyadicIoc K,
          (convSeq K L η lam c * star (η d) *
            SwitchSqrt.eC (t_f * Real.log (((⌊(c : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (d : ℝ)))) *
          ∑ e ∈ sqfreeDyadic E,
            ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
                c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
                ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ))),
              let A := (g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ))
              let B_y := (g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))
              let t_c := (c : ℝ) / (K * L)
              let t_d := (d : ℝ) / K
              (SwitchSqrt.bumpC (A * t_c - B_y * t_d) * SwitchSqrt.bumpC (u * (A * t_c - B_y * t_d))) *
                (star (lam ℓ) * SwitchSqrt.eC (-(t_f * Real.log (ℓ : ℝ)))) *
                ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                  DistributionSwitch.positiveFreqWeight H_cur ω h *
                    recipPhase c a' h r' e d ℓ
  change ‖G_t_val‖ ≤ _

  let H_xy (ξ η_f : ℝ) : ℂ :=
    ∑ r' ∈ (Finset.Ioc R_cur (2 * R_cur)).filter (fun r' => g ∣ r'),
      ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊,
        ∑ d ∈ dyadicIoc K,
          (convSeq K L η lam c * star (η d) *
            SwitchSqrt.eC (t_f * Real.log (((⌊(c : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (d : ℝ))) *
            SwitchSqrt.eC (ξ * ((c : ℝ) / (K * L))) *
            SwitchSqrt.eC (η_f * ((d : ℝ) / K))) *
          ∑ e ∈ sqfreeDyadic E,
            ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
                c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
                ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ))),
              peetreKernel u ((g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ)))
                ((g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))) ξ η_f *
              (star (lam ℓ) * SwitchSqrt.eC (-(t_f * Real.log (ℓ : ℝ)))) *
              ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                DistributionSwitch.positiveFreqWeight H_cur ω h *
                  recipPhase c a' h r' e d ℓ
  obtain ⟨hint_A, heval_A⟩ := integrable_inv_one_add_abs_div_sq (show 0 < M_A by linarith)
  obtain ⟨hint_B, heval_B⟩ := integrable_inv_one_add_abs_div_sq (show 0 < M_B by linarith)
  have hAB_bd : ∀ r' ∈ (Finset.Ioc R_cur (2 * R_cur)).filter (fun r' => g ∣ r'),
      ∀ e ∈ sqfreeDyadic E, ∀ ℓ ∈ dyadicIoc L,
      0 ≤ (g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ)) ∧
      (g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ)) ≤ M_A ∧
      0 ≤ (g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ)) ∧
      (g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ)) ≤ M_B := by
    intro r' hr' e he ℓ hℓ
    have hr'_gt : (R_cur : ℝ) < (r' : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr').1).1
    have he_gt : E < (e : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _)
      (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1)
    have hℓ_hi : (ℓ : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hℓ).2).trans (Nat.floor_le (by positivity))
    have hden_ge : (g : ℝ) * Δ / 10 ≤ Q * (r' : ℝ) * (e : ℝ) := by
      have h1 : Q * (R_cur : ℝ) * E ≤ Q * (r' : ℝ) * (e : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr'_gt.le hQpos.le) he_gt.le hEpos.le (by positivity)
      have h2 : (g : ℝ) * Δ / 10 ≤ Q * (R_cur : ℝ) * E := by
        have := (div_le_iff₀ (show (0 : ℝ) < 10 * Q * E by positivity)).mp hR_lo
        linarith
      exact h2.trans h1
    have hA_le : (g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ)) ≤ M_A := by
      dsimp only [M_A]
      calc (g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ))
          ≤ (g : ℝ) * (K * L) / ((g : ℝ) * Δ / 10) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = 10 * K * L / Δ := by
            have hgne : (g : ℝ) ≠ 0 := by exact_mod_cast (show 0 < g by omega).ne'
            field_simp [hgne, hΔ.ne']
    refine ⟨by positivity, hA_le, by positivity, ?_⟩
    dsimp only [M_B]
    calc (g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))
        ≤ (g : ℝ) * K * (2 * L) / (Q * (r' : ℝ) * (e : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ_hi (by positivity)) (by positivity)
      _ = 2 * ((g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ))) := by ring
      _ ≤ 2 * (10 * K * L / Δ) := mul_le_mul_of_nonneg_left hA_le (by norm_num)
      _ = 20 * K * L / Δ := by ring

  have hHxy_bd : ∀ ξ η_f : ℝ,
      ‖H_xy ξ η_f‖ ≤
        (C_sep * (1 + |ξ| / M_A) ^ (-2 : ℝ) * (1 + |η_f| / M_B) ^ (-2 : ℝ)) *
          Real.sqrt (S_α * S_η * B_sq) := by
    intro ξ η_f
    set env : ℝ := C_sep * (1 + |ξ| / M_A) ^ (-2 : ℝ) * (1 + |η_f| / M_B) ^ (-2 : ℝ)
    have henv_pos : 0 < env := by dsimp only [env]; positivity
    let w_rel (r' e ℓ : ℕ) : ℂ :=
      if r' ∈ (Finset.Ioc R_cur (2 * R_cur)).filter (fun r' => g ∣ r') ∧
          e ∈ sqfreeDyadic E ∧ ℓ ∈ dyadicIoc L then
        (peetreKernel u ((g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ)))
            ((g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))) ξ η_f / (env : ℂ)) *
          (star (lam ℓ) * SwitchSqrt.eC (-(t_f * Real.log (ℓ : ℝ))))
      else 0
    have hw_rel_bd : ∀ r' e ℓ, ‖w_rel r' e ℓ‖ ≤ M_lam := by
      intro r' e ℓ; dsimp only [w_rel]
      split_ifs with hmem
      · obtain ⟨hr', he, hℓ⟩ := hmem
        obtain ⟨hA0, hAM, hB0, hBM⟩ := hAB_bd r' hr' e he ℓ hℓ
        have hp := hpeetre hu hMA1 hMB1 hA0 hAM hB0 hBM ξ η_f
        have hkp : ‖peetreKernel u ((g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ)))
            ((g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))) ξ η_f / (env : ℂ)‖ ≤ 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg henv_pos.le, div_le_one henv_pos]
          exact hp
        have hec1 : ‖SwitchSqrt.eC (-(t_f * Real.log (ℓ : ℝ)))‖ = 1 := by
          rw [← phase_eq_eC]; unfold Additive.phase; exact Complex.norm_exp_I_mul_ofReal _
        rw [norm_mul, norm_mul, norm_star, hec1, mul_one]
        exact (mul_le_mul hkp (hlam ℓ hℓ) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      · rw [norm_zero]; exact hMlam

    set Box := ((Finset.Ioc R_cur (2 * R_cur)).filter (fun r' => g ∣ r')) ×ˢ
      (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊ ×ˢ dyadicIoc K)
    let f_cs (p : ℕ × ℕ × ℕ) : ℂ :=
      convSeq K L η lam p.2.1 * star (η p.2.2) *
        SwitchSqrt.eC (t_f * Real.log (((⌊(p.2.1 : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (p.2.2 : ℝ))) *
        SwitchSqrt.eC (ξ * ((p.2.1 : ℝ) / (K * L))) *
        SwitchSqrt.eC (η_f * ((p.2.2 : ℝ) / K))
    let g_cs (p : ℕ × ℕ × ℕ) : ℂ :=
      ∑ e ∈ sqfreeDyadic E,
        ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
            p.2.1.Coprime (p.1 * e) ∧ p.2.1.Coprime (p.2.2 * ℓ) ∧ (p.2.2 * ℓ).Coprime (p.1 * e) ∧
            ((p.1 * e : ℕ) : ℤ) ∣ ((p.2.1 : ℤ) - ((p.2.2 * ℓ : ℕ) : ℤ))),
          w_rel p.1 e ℓ *
            ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
              DistributionSwitch.positiveFreqWeight H_cur ω h *
                recipPhase p.2.1 a' h p.1 e p.2.2 ℓ
    have hHxy_eq : H_xy ξ η_f = (env : ℂ) * ∑ p ∈ Box, f_cs p * g_cs p := by
      dsimp only [H_xy, Box]
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r' hr' => ?_
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only [f_cs, g_cs]
      rw [mul_left_comm (env : ℂ)]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hℓ_mem := (Finset.mem_filter.mp hℓ).1
      dsimp only [w_rel]
      simp only [hr', he, hℓ_mem, and_self, ↓reduceIte]
      have henv_ne : (env : ℂ) ≠ 0 := by exact_mod_cast henv_pos.ne'
      field_simp [henv_ne]
    rw [hHxy_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg henv_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ henv_pos.le
    have hcs : ‖∑ p ∈ Box, f_cs p * g_cs p‖ ≤
        Real.sqrt (∑ p ∈ Box, ‖f_cs p‖ ^ 2) * Real.sqrt (∑ p ∈ Box, ‖g_cs p‖ ^ 2) := by
      have hsq : (∑ p ∈ Box, ‖f_cs p‖ * ‖g_cs p‖) ^ 2 ≤
          (∑ p ∈ Box, ‖f_cs p‖ ^ 2) * (∑ p ∈ Box, ‖g_cs p‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Box (fun p => ‖f_cs p‖) (fun p => ‖g_cs p‖)
      calc ‖∑ p ∈ Box, f_cs p * g_cs p‖
          ≤ ∑ p ∈ Box, ‖f_cs p‖ * ‖g_cs p‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => by rw [norm_mul])
        _ = Real.sqrt ((∑ p ∈ Box, ‖f_cs p‖ * ‖g_cs p‖) ^ 2) :=
            (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm
        _ ≤ Real.sqrt ((∑ p ∈ Box, ‖f_cs p‖ ^ 2) * (∑ p ∈ Box, ‖g_cs p‖ ^ 2)) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (∑ p ∈ Box, ‖f_cs p‖ ^ 2) * Real.sqrt (∑ p ∈ Box, ‖g_cs p‖ ^ 2) :=
            Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
    have hF_sq : (∑ p ∈ Box, ‖f_cs p‖ ^ 2) ≤ (R_cur : ℝ) * (S_α * S_η) := by
      dsimp only [Box]
      rw [Finset.sum_product]
      have hinner_f : ∀ r' : ℕ, (∑ p ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊ ×ˢ dyadicIoc K, ‖f_cs (r', p)‖ ^ 2) =
          S_α * S_η := by
        intro r'; rw [Finset.sum_product]
        have hpt : ∀ c d, ‖f_cs (r', c, d)‖ ^ 2 = ‖convSeq K L η lam c‖ ^ 2 * ‖η d‖ ^ 2 := by
          intro c d; dsimp only [f_cs]
          have he1 : ‖SwitchSqrt.eC (t_f * Real.log (((⌊(c : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (d : ℝ)))‖ = 1 := by
            rw [← phase_eq_eC]; unfold Additive.phase; exact Complex.norm_exp_I_mul_ofReal _
          have he2 : ‖SwitchSqrt.eC (ξ * ((c : ℝ) / (K * L)))‖ = 1 := by
            rw [← phase_eq_eC]; unfold Additive.phase; exact Complex.norm_exp_I_mul_ofReal _
          have he3 : ‖SwitchSqrt.eC (η_f * ((d : ℝ) / K))‖ = 1 := by
            rw [← phase_eq_eC]; unfold Additive.phase; exact Complex.norm_exp_I_mul_ofReal _
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_star, he1, he2, he3, mul_one, mul_one, mul_one, mul_pow]
        simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul]
        rfl
      simp_rw [hinner_f, Finset.sum_const, nsmul_eq_mul]
      have hcard_r : (((Finset.Ioc R_cur (2 * R_cur)).filter (fun r' => g ∣ r')).card : ℝ) ≤ (R_cur : ℝ) := by
        have h1 : ((Finset.Ioc R_cur (2 * R_cur)).filter (fun r' => g ∣ r')).card ≤ R_cur := by
          have := Finset.card_filter_le (Finset.Ioc R_cur (2 * R_cur)) (fun r' => g ∣ r')
          rw [Nat.card_Ioc] at this; omega
        exact_mod_cast h1
      exact mul_le_mul_of_nonneg_right hcard_r (mul_nonneg hSα_nn hSη_nn)
    have hG_sq : (∑ p ∈ Box, ‖g_cs p‖ ^ 2) ≤ reducedOuterSq a' E K L R_cur H_cur ω w_rel := by
      dsimp only [Box]; unfold reducedOuterSq
      rw [Finset.sum_product]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun r' => g ∣ r') (Finset.Ioc R_cur (2 * R_cur)))
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (cWeight_nonneg _)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (DICutoff.phi_bounds _ _).1 (sq_nonneg _))) |>.trans' ?_
      refine Finset.sum_le_sum fun r' _ => ?_
      rw [Finset.sum_product]
      have hsub_c : Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊ ⊆ Finset.Icc 1 ⌊5 * (K * L)⌋₊ := by
        intro c hc
        have hfl1 : 1 ≤ ⌊K * L⌋₊ := Nat.le_floor (by exact_mod_cast hKL1)
        have h1 := (Finset.mem_Ioc.mp hc).1
        have h2 := (Finset.mem_Ioc.mp hc).2
        have hle : ⌊4 * K * L⌋₊ ≤ ⌊5 * (K * L)⌋₊ := Nat.floor_mono (by linarith)
        exact Finset.mem_Icc.mpr ⟨by omega, h2.trans hle⟩
      have hsub_d : dyadicIoc K ⊆ Finset.Icc 1 ⌊5 * K⌋₊ := by
        intro d hd
        have hfl1 : 1 ≤ ⌊K⌋₊ := Nat.le_floor (by exact_mod_cast hK)
        have h1 := (Finset.mem_Ioc.mp hd).1
        have h2 := (Finset.mem_Ioc.mp hd).2
        have hle : ⌊2 * K⌋₊ ≤ ⌊5 * K⌋₊ := Nat.floor_mono (by linarith)
        exact Finset.mem_Icc.mpr ⟨by omega, h2.trans hle⟩
      refine (Finset.sum_le_sum fun c hc => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_c fun _ _ _ => mul_nonneg (cWeight_nonneg _)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (DICutoff.phi_bounds _ _).1 (sq_nonneg _)))
      have hc_Icc : (c : ℝ) / (K * L) ∈ Set.Icc (1 : ℝ) 4 := by
        have hlo : K * L < (c : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast (Finset.mem_Ioc.mp hc).1)
        have hhi : (c : ℝ) ≤ 4 * K * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hc).2).trans (Nat.floor_le (by positivity))
        exact ⟨(one_le_div hKLpos).mpr hlo.le, (div_le_iff₀ hKLpos).mpr (by linarith)⟩
      have hcw1 : 1 ≤ cWeight ((c : ℝ) / (K * L)) := cWeight_ge_one_of_Icc hc_Icc
      have hd_sum : (∑ d ∈ dyadicIoc K, ‖g_cs (r', c, d)‖ ^ 2) ≤
          ∑ d ∈ Finset.Icc 1 ⌊5 * K⌋₊, DICutoff.phi DICutoff.order ((d : ℝ) / K) * ‖g_cs (r', c, d)‖ ^ 2 := by
        refine (Finset.sum_le_sum fun d hd => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_d fun _ _ _ => mul_nonneg (DICutoff.phi_bounds _ _).1 (sq_nonneg _))
        have hd_Icc : (d : ℝ) / K ∈ Set.Icc (1 : ℝ) 4 := by
          have hlo : K < (d : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast (Finset.mem_Ioc.mp hd).1)
          have hhi : (d : ℝ) ≤ 2 * K := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd).2).trans (Nat.floor_le (by positivity))
          exact ⟨(one_le_div hKpos).mpr hlo.le, (div_le_iff₀ hKpos).mpr (by linarith)⟩
        rw [DICutoff.phi_eq_one hd_Icc, one_mul]
      calc ∑ d ∈ dyadicIoc K, ‖g_cs (r', c, d)‖ ^ 2
          ≤ 1 * ∑ d ∈ Finset.Icc 1 ⌊5 * K⌋₊, DICutoff.phi DICutoff.order ((d : ℝ) / K) * ‖g_cs (r', c, d)‖ ^ 2 := by
            rw [one_mul]; exact hd_sum
        _ ≤ cWeight ((c : ℝ) / (K * L)) * _ :=
            mul_le_mul_of_nonneg_right hcw1 (Finset.sum_nonneg fun _ _ => mul_nonneg (DICutoff.phi_bounds _ _).1 (sq_nonneg _))
    have houter_nn : 0 ≤ reducedOuterSq a' E K L R_cur H_cur ω w_rel := by
      unfold reducedOuterSq
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (cWeight_nonneg _) (Finset.sum_nonneg fun _ _ => mul_nonneg (DICutoff.phi_bounds _ _).1 (sq_nonneg _))
    calc ‖∑ p ∈ Box, f_cs p * g_cs p‖
        ≤ Real.sqrt ((R_cur : ℝ) * (S_α * S_η)) * Real.sqrt (reducedOuterSq a' E K L R_cur H_cur ω w_rel) :=
          hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hF_sq) (Real.sqrt_le_sqrt hG_sq) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = Real.sqrt ((S_α * S_η) * ((R_cur : ℝ) * reducedOuterSq a' E K L R_cur H_cur ω w_rel)) := by
          rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
      _ ≤ Real.sqrt (S_α * S_η * B_sq) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hsq_bd w_rel hw_rel_bd) (mul_nonneg hSα_nn hSη_nn))

  have hint_term_y : ∀ (r' c d e ℓ : ℕ) (ξ : ℝ),
      r' ∈ (Finset.Ioc R_cur (2 * R_cur)).filter (fun r' => g ∣ r') → e ∈ sqfreeDyadic E → ℓ ∈ dyadicIoc L →
      Integrable (fun η_f : ℝ =>
        (convSeq K L η lam c * star (η d) *
          SwitchSqrt.eC (t_f * Real.log (((⌊(c : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (d : ℝ))) *
          SwitchSqrt.eC (ξ * ((c : ℝ) / (K * L))) *
          SwitchSqrt.eC (η_f * ((d : ℝ) / K))) *
        (peetreKernel u ((g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ)))
            ((g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))) ξ η_f *
          (star (lam ℓ) * SwitchSqrt.eC (-(t_f * Real.log (ℓ : ℝ)))) *
          ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
            DistributionSwitch.positiveFreqWeight H_cur ω h * recipPhase c a' h r' e d ℓ)) := by
    intro r' c d e ℓ ξ hr' he hℓ
    obtain ⟨hA0, hAM, hB0, hBM⟩ := hAB_bd r' hr' e he ℓ hℓ
    set A := (g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ))
    set B_y := (g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))
    set K_c : ℂ := (convSeq K L η lam c * star (η d) *
      SwitchSqrt.eC (t_f * Real.log (((⌊(c : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (d : ℝ))) *
      SwitchSqrt.eC (ξ * ((c : ℝ) / (K * L)))) *
      (star (lam ℓ) * SwitchSqrt.eC (-(t_f * Real.log (ℓ : ℝ)))) *
      ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
        DistributionSwitch.positiveFreqWeight H_cur ω h * recipPhase c a' h r' e d ℓ
    have hmeas_pk : AEStronglyMeasurable (fun η_f : ℝ => peetreKernel u A B_y ξ η_f) := by
      unfold peetreKernel
      have hjoint : Continuous (fun p : (ℝ × ℝ) × ℝ =>
          SwitchSqrt.bumpHat p.1.1 * SwitchSqrt.bumpHat p.1.2 *
            DistributionSwitch.columnDensity (1 / 4) 1 (ξ - (p.1.1 + u * p.1.2) * A) *
            SwitchSqrt.bumpHat (p.2 + (p.1.1 + u * p.1.2) * B_y)) := by
        have hbh := SwitchSqrt.bumpHatSchwartz.continuous
        have hcd := continuous_columnDensity_quarter
        exact (((hbh.comp (continuous_fst.comp continuous_fst)).mul
          (hbh.comp (continuous_snd.comp continuous_fst))).mul (hcd.comp (by fun_prop))).mul
          (hbh.comp (by fun_prop))
      have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ =>
          ∫ v₂ : ℝ, SwitchSqrt.bumpHat q.2 * SwitchSqrt.bumpHat v₂ *
            DistributionSwitch.columnDensity (1 / 4) 1 (ξ - (q.2 + u * v₂) * A) *
            SwitchSqrt.bumpHat (q.1 + (q.2 + u * v₂) * B_y)) := by
        have hcont2 : Continuous (fun p : (ℝ × ℝ) × ℝ =>
            SwitchSqrt.bumpHat p.1.2 * SwitchSqrt.bumpHat p.2 *
              DistributionSwitch.columnDensity (1 / 4) 1 (ξ - (p.1.2 + u * p.2) * A) *
              SwitchSqrt.bumpHat (p.1.1 + (p.1.2 + u * p.2) * B_y)) := by
          have hbh := SwitchSqrt.bumpHatSchwartz.continuous
          have hcd := continuous_columnDensity_quarter
          exact (((hbh.comp (continuous_snd.comp continuous_fst)).mul (hbh.comp continuous_snd)).mul
            (hcd.comp (by fun_prop))).mul (hbh.comp (by fun_prop))
        exact hcont2.aestronglyMeasurable.integral_prod_right'
      exact h1.integral_prod_right'
    have hec : Continuous (fun η_f : ℝ => SwitchSqrt.eC (η_f * ((d : ℝ) / K))) := by
      have : Continuous SwitchSqrt.eC := by unfold SwitchSqrt.eC; fun_prop
      exact this.comp (continuous_id.mul continuous_const)
    have hmeas : AEStronglyMeasurable (fun η_f : ℝ =>
        (convSeq K L η lam c * star (η d) *
          SwitchSqrt.eC (t_f * Real.log (((⌊(c : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (d : ℝ))) *
          SwitchSqrt.eC (ξ * ((c : ℝ) / (K * L))) *
          SwitchSqrt.eC (η_f * ((d : ℝ) / K))) *
        (peetreKernel u A B_y ξ η_f * (star (lam ℓ) * SwitchSqrt.eC (-(t_f * Real.log (ℓ : ℝ)))) *
          ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
            DistributionSwitch.positiveFreqWeight H_cur ω h * recipPhase c a' h r' e d ℓ)) := by
      convert ((continuous_const (y := K_c)).mul hec).aestronglyMeasurable.mul hmeas_pk using 1
      funext η_f; dsimp only [Pi.mul_apply, K_c]; ring
    refine (hint_B.const_mul (‖K_c‖ * (C_sep * (1 + |ξ| / M_A) ^ (-2 : ℝ)))).mono' hmeas
      (Eventually.of_forall fun η_f => ?_)
    have heq_t : (convSeq K L η lam c * star (η d) *
          SwitchSqrt.eC (t_f * Real.log (((⌊(c : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (d : ℝ))) *
          SwitchSqrt.eC (ξ * ((c : ℝ) / (K * L))) *
          SwitchSqrt.eC (η_f * ((d : ℝ) / K))) *
        (peetreKernel u A B_y ξ η_f * (star (lam ℓ) * SwitchSqrt.eC (-(t_f * Real.log (ℓ : ℝ)))) *
          ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
            DistributionSwitch.positiveFreqWeight H_cur ω h * recipPhase c a' h r' e d ℓ) =
        (K_c * SwitchSqrt.eC (η_f * ((d : ℝ) / K))) * peetreKernel u A B_y ξ η_f := by dsimp only [K_c]; ring
    rw [heq_t, norm_mul, norm_mul,
      show ‖SwitchSqrt.eC (η_f * ((d : ℝ) / K))‖ = 1 by rw [← phase_eq_eC]; unfold Additive.phase; exact Complex.norm_exp_I_mul_ofReal _,
      mul_one]
    exact (mul_le_mul_of_nonneg_left (hpeetre hu hMA1 hMB1 hA0 hAM hB0 hBM ξ η_f) (norm_nonneg K_c)).trans_eq (by ring)
  have hint_term_x : ∀ (r' c d e ℓ : ℕ),
      r' ∈ (Finset.Ioc R_cur (2 * R_cur)).filter (fun r' => g ∣ r') → e ∈ sqfreeDyadic E → ℓ ∈ dyadicIoc L →
      Integrable (fun ξ : ℝ => ∫ η_f : ℝ,
        (convSeq K L η lam c * star (η d) *
          SwitchSqrt.eC (t_f * Real.log (((⌊(c : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (d : ℝ))) *
          SwitchSqrt.eC (ξ * ((c : ℝ) / (K * L))) *
          SwitchSqrt.eC (η_f * ((d : ℝ) / K))) *
        (peetreKernel u ((g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ)))
            ((g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))) ξ η_f *
          (star (lam ℓ) * SwitchSqrt.eC (-(t_f * Real.log (ℓ : ℝ)))) *
          ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
            DistributionSwitch.positiveFreqWeight H_cur ω h * recipPhase c a' h r' e d ℓ)) := by
    intro r' c d e ℓ hr' he hℓ
    obtain ⟨hA0, hAM, hB0, hBM⟩ := hAB_bd r' hr' e he ℓ hℓ
    set A := (g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ))
    set B_y := (g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))
    set K_c : ℂ := (convSeq K L η lam c * star (η d) *
      SwitchSqrt.eC (t_f * Real.log (((⌊(c : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (d : ℝ)))) *
      (star (lam ℓ) * SwitchSqrt.eC (-(t_f * Real.log (ℓ : ℝ)))) *
      ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
        DistributionSwitch.positiveFreqWeight H_cur ω h * recipPhase c a' h r' e d ℓ
    have hmeas_pk2 : AEStronglyMeasurable (fun q : ℝ × ℝ => peetreKernel u A B_y q.1 q.2) := by
      unfold peetreKernel
      have h1 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ =>
          ∫ v₂ : ℝ, SwitchSqrt.bumpHat p.2 * SwitchSqrt.bumpHat v₂ *
            DistributionSwitch.columnDensity (1 / 4) 1 (p.1.1 - (p.2 + u * v₂) * A) *
            SwitchSqrt.bumpHat (p.1.2 + (p.2 + u * v₂) * B_y)) := by
        have hcont2 : Continuous (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
            SwitchSqrt.bumpHat p.1.2 * SwitchSqrt.bumpHat p.2 *
              DistributionSwitch.columnDensity (1 / 4) 1 (p.1.1.1 - (p.1.2 + u * p.2) * A) *
              SwitchSqrt.bumpHat (p.1.1.2 + (p.1.2 + u * p.2) * B_y)) := by
          have hbh := SwitchSqrt.bumpHatSchwartz.continuous
          have hcd := continuous_columnDensity_quarter
          exact (((hbh.comp (continuous_snd.comp continuous_fst)).mul (hbh.comp continuous_snd)).mul
            (hcd.comp (by fun_prop))).mul (hbh.comp (by fun_prop))
        exact hcont2.aestronglyMeasurable.integral_prod_right'
      exact h1.integral_prod_right'
    have hmeas_int : AEStronglyMeasurable (fun ξ : ℝ => ∫ η_f : ℝ,
        (convSeq K L η lam c * star (η d) *
          SwitchSqrt.eC (t_f * Real.log (((⌊(c : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (d : ℝ))) *
          SwitchSqrt.eC (ξ * ((c : ℝ) / (K * L))) *
          SwitchSqrt.eC (η_f * ((d : ℝ) / K))) *
        (peetreKernel u A B_y ξ η_f * (star (lam ℓ) * SwitchSqrt.eC (-(t_f * Real.log (ℓ : ℝ)))) *
          ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
            DistributionSwitch.positiveFreqWeight H_cur ω h * recipPhase c a' h r' e d ℓ)) := by
      have hec : Continuous SwitchSqrt.eC := by unfold SwitchSqrt.eC; fun_prop
      have hjoint : AEStronglyMeasurable (fun q : ℝ × ℝ =>
          (K_c * SwitchSqrt.eC (q.1 * ((c : ℝ) / (K * L))) * SwitchSqrt.eC (q.2 * ((d : ℝ) / K))) *
            peetreKernel u A B_y q.1 q.2) :=
        ((continuous_const.mul (hec.comp (continuous_fst.mul continuous_const))).mul
          (hec.comp (continuous_snd.mul continuous_const))).aestronglyMeasurable.mul hmeas_pk2
      convert hjoint.integral_prod_right' using 1
      funext ξ; refine integral_congr_ae (Eventually.of_forall fun η_f => ?_); dsimp only [K_c]; ring
    refine (hint_A.const_mul (‖K_c‖ * C_sep * (2 * M_B))).mono' hmeas_int (Eventually.of_forall fun ξ => ?_)
    have hint_y := hint_term_y r' c d e ℓ ξ hr' he hℓ
    have hdom_y : Integrable (fun η_f : ℝ => (‖K_c‖ * C_sep * (1 + |ξ| / M_A) ^ (-2 : ℝ)) * (1 + |η_f| / M_B) ^ (-2 : ℝ)) :=
      hint_B.const_mul _
    calc ‖∫ η_f : ℝ, _‖
        ≤ ∫ η_f : ℝ, ‖_‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ η_f : ℝ, (‖K_c‖ * C_sep * (1 + |ξ| / M_A) ^ (-2 : ℝ)) * (1 + |η_f| / M_B) ^ (-2 : ℝ) := by
          refine integral_mono hint_y.norm hdom_y fun η_f => ?_
          have heq_t : (convSeq K L η lam c * star (η d) *
                SwitchSqrt.eC (t_f * Real.log (((⌊(c : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (d : ℝ))) *
                SwitchSqrt.eC (ξ * ((c : ℝ) / (K * L))) *
                SwitchSqrt.eC (η_f * ((d : ℝ) / K))) *
              (peetreKernel u A B_y ξ η_f * (star (lam ℓ) * SwitchSqrt.eC (-(t_f * Real.log (ℓ : ℝ)))) *
                ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                  DistributionSwitch.positiveFreqWeight H_cur ω h * recipPhase c a' h r' e d ℓ) =
              (K_c * SwitchSqrt.eC (ξ * ((c : ℝ) / (K * L))) * SwitchSqrt.eC (η_f * ((d : ℝ) / K))) *
                peetreKernel u A B_y ξ η_f := by dsimp only [K_c]; ring
          rw [heq_t, norm_mul, norm_mul, norm_mul,
            show ‖SwitchSqrt.eC (ξ * ((c : ℝ) / (K * L)))‖ = 1 by rw [← phase_eq_eC]; unfold Additive.phase; exact Complex.norm_exp_I_mul_ofReal _,
            show ‖SwitchSqrt.eC (η_f * ((d : ℝ) / K))‖ = 1 by rw [← phase_eq_eC]; unfold Additive.phase; exact Complex.norm_exp_I_mul_ofReal _,
            mul_one, mul_one]
          exact (mul_le_mul_of_nonneg_left (hpeetre hu hMA1 hMB1 hA0 hAM hB0 hBM ξ η_f) (norm_nonneg K_c)).trans_eq (by ring)
      _ = (‖K_c‖ * C_sep * (2 * M_B)) * (1 + |ξ| / M_A) ^ (-2 : ℝ) := by
          rw [integral_const_mul, heval_B]; ring
  have hGt_Hxy : G_t_val = ∫ ξ : ℝ, ∫ η_f : ℝ, H_xy ξ η_f := by
    have hHxy_expand : ∀ ξ η_f : ℝ, H_xy ξ η_f =
        ∑ r' ∈ (Finset.Ioc R_cur (2 * R_cur)).filter (fun r' => g ∣ r'),
          ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊,
            ∑ d ∈ dyadicIoc K,
              ∑ e ∈ sqfreeDyadic E,
                ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
                    c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
                    ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ))),
                  (convSeq K L η lam c * star (η d) *
                    SwitchSqrt.eC (t_f * Real.log (((⌊(c : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (d : ℝ))) *
                    SwitchSqrt.eC (ξ * ((c : ℝ) / (K * L))) *
                    SwitchSqrt.eC (η_f * ((d : ℝ) / K))) *
                  (peetreKernel u ((g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ)))
                      ((g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))) ξ η_f *
                    (star (lam ℓ) * SwitchSqrt.eC (-(t_f * Real.log (ℓ : ℝ)))) *
                    ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                      DistributionSwitch.positiveFreqWeight H_cur ω h * recipPhase c a' h r' e d ℓ) := by
      intro ξ η_f; dsimp only [H_xy]
      refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
    have hinner_pull : ∀ ξ : ℝ, (∫ η_f : ℝ, H_xy ξ η_f) =
        ∑ r' ∈ (Finset.Ioc R_cur (2 * R_cur)).filter (fun r' => g ∣ r'),
          ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊,
            ∑ d ∈ dyadicIoc K,
              ∑ e ∈ sqfreeDyadic E,
                ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
                    c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
                    ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ))),
                  ∫ η_f : ℝ,
                    (convSeq K L η lam c * star (η d) *
                      SwitchSqrt.eC (t_f * Real.log (((⌊(c : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (d : ℝ))) *
                      SwitchSqrt.eC (ξ * ((c : ℝ) / (K * L))) *
                      SwitchSqrt.eC (η_f * ((d : ℝ) / K))) *
                    (peetreKernel u ((g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ)))
                        ((g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))) ξ η_f *
                      (star (lam ℓ) * SwitchSqrt.eC (-(t_f * Real.log (ℓ : ℝ)))) *
                      ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                        DistributionSwitch.positiveFreqWeight H_cur ω h * recipPhase c a' h r' e d ℓ) := by
      intro ξ; simp_rw [hHxy_expand ξ]
      rw [integral_finset_sum_loc _ (fun r' hr' => integrable_finset_sum_loc _ fun c _ =>
        integrable_finset_sum_loc _ fun d _ => integrable_finset_sum_loc _ fun e he =>
        integrable_finset_sum_loc _ fun ℓ hℓ => hint_term_y r' c d e ℓ ξ hr' he (Finset.mem_filter.mp hℓ).1)]
      refine Finset.sum_congr rfl fun r' hr' => ?_
      rw [integral_finset_sum_loc _ (fun c _ => integrable_finset_sum_loc _ fun d _ =>
        integrable_finset_sum_loc _ fun e he => integrable_finset_sum_loc _ fun ℓ hℓ =>
        hint_term_y r' c d e ℓ ξ hr' he (Finset.mem_filter.mp hℓ).1)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_finset_sum_loc _ (fun d _ => integrable_finset_sum_loc _ fun e he =>
        integrable_finset_sum_loc _ fun ℓ hℓ => hint_term_y r' c d e ℓ ξ hr' he (Finset.mem_filter.mp hℓ).1)]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [integral_finset_sum_loc _ (fun e he => integrable_finset_sum_loc _ fun ℓ hℓ =>
        hint_term_y r' c d e ℓ ξ hr' he (Finset.mem_filter.mp hℓ).1)]
      refine Finset.sum_congr rfl fun e he => ?_
      exact integral_finset_sum_loc _ (fun ℓ hℓ => hint_term_y r' c d e ℓ ξ hr' he (Finset.mem_filter.mp hℓ).1)
    simp_rw [hinner_pull]
    rw [integral_finset_sum_loc _ (fun r' hr' => integrable_finset_sum_loc _ fun c _ =>
      integrable_finset_sum_loc _ fun d _ => integrable_finset_sum_loc _ fun e he =>
      integrable_finset_sum_loc _ fun ℓ hℓ => hint_term_x r' c d e ℓ hr' he (Finset.mem_filter.mp hℓ).1)]
    dsimp only [G_t_val]
    refine Finset.sum_congr rfl fun r' hr' => ?_
    rw [integral_finset_sum_loc _ (fun c _ => integrable_finset_sum_loc _ fun d _ =>
      integrable_finset_sum_loc _ fun e he => integrable_finset_sum_loc _ fun ℓ hℓ =>
      hint_term_x r' c d e ℓ hr' he (Finset.mem_filter.mp hℓ).1)]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [integral_finset_sum_loc _ (fun d _ => integrable_finset_sum_loc _ fun e he =>
      integrable_finset_sum_loc _ fun ℓ hℓ => hint_term_x r' c d e ℓ hr' he (Finset.mem_filter.mp hℓ).1)]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mul_sum, integral_finset_sum_loc _ (fun e he => integrable_finset_sum_loc _ fun ℓ hℓ =>
      hint_term_x r' c d e ℓ hr' he (Finset.mem_filter.mp hℓ).1)]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.mul_sum, integral_finset_sum_loc _ (fun ℓ hℓ =>
      hint_term_x r' c d e ℓ hr' he (Finset.mem_filter.mp hℓ).1)]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have htc : (c : ℝ) / (K * L) ∈ Set.Icc (1 : ℝ) 4 := by
      have hlo : K * L < (c : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast (Finset.mem_Ioc.mp hc).1)
      have hhi : (c : ℝ) ≤ 4 * K * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hc).2).trans (Nat.floor_le (by positivity))
      exact ⟨(one_le_div hKLpos).mpr hlo.le, (div_le_iff₀ hKLpos).mpr (by linarith)⟩
    have htd : (d : ℝ) / K ∈ Set.Icc (1 : ℝ) 2 := by
      have hlo : K < (d : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast (Finset.mem_Ioc.mp hd).1)
      have hhi : (d : ℝ) ≤ 2 * K := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd).2).trans (Nat.floor_le (by positivity))
      exact ⟨(one_le_div hKpos).mpr hlo.le, (div_le_iff₀ hKpos).mpr (by linarith)⟩
    set K_c : ℂ := (convSeq K L η lam c * star (η d) *
      SwitchSqrt.eC (t_f * Real.log (((⌊(c : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (d : ℝ)))) *
      (star (lam ℓ) * SwitchSqrt.eC (-(t_f * Real.log (ℓ : ℝ)))) *
      ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
        DistributionSwitch.positiveFreqWeight H_cur ω h * recipPhase c a' h r' e d ℓ
    set A := (g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ))
    set B_y := (g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))
    set t_c := (c : ℝ) / (K * L)
    set t_d := (d : ℝ) / K
    have hsep := peetre_2d_separation (u := u) (A := A) (B_y := B_y) htc htd
    calc (convSeq K L η lam c * star (η d) *
            SwitchSqrt.eC (t_f * Real.log (((⌊(c : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (d : ℝ)))) *
          ((SwitchSqrt.bumpC (A * t_c - B_y * t_d) * SwitchSqrt.bumpC (u * (A * t_c - B_y * t_d))) *
            (star (lam ℓ) * SwitchSqrt.eC (-(t_f * Real.log (ℓ : ℝ)))) *
            ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
              DistributionSwitch.positiveFreqWeight H_cur ω h * recipPhase c a' h r' e d ℓ)
        = K_c * (SwitchSqrt.bumpC (A * t_c - B_y * t_d) * SwitchSqrt.bumpC (u * (A * t_c - B_y * t_d))) := by
            dsimp only [K_c]; ring
      _ = K_c * ∫ ξ : ℝ, ∫ η_f : ℝ, peetreKernel u A B_y ξ η_f *
            (SwitchSqrt.eC (ξ * t_c) * SwitchSqrt.eC (η_f * t_d)) := by rw [hsep]
      _ = ∫ ξ : ℝ, ∫ η_f : ℝ, K_c * (peetreKernel u _ _ ξ η_f *
            (SwitchSqrt.eC (ξ * ((c : ℝ) / (K * L))) * SwitchSqrt.eC (η_f * ((d : ℝ) / K)))) := by
          rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          dsimp only; rw [← integral_const_mul]
      _ = ∫ ξ : ℝ, ∫ η_f : ℝ, _ := by
          refine integral_congr_ae (Eventually.of_forall fun ξ => integral_congr_ae (Eventually.of_forall fun η_f => ?_))
          dsimp only [K_c]; ring

  rw [hGt_Hxy]
  have hint_Hxy_y : ∀ ξ : ℝ, Integrable (fun η_f : ℝ => H_xy ξ η_f) := by
    intro ξ
    have hsum := integrable_finset_sum_loc ((Finset.Ioc R_cur (2 * R_cur)).filter (fun r' => g ∣ r')) fun r' hr' =>
      integrable_finset_sum_loc (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊) fun c _ =>
      integrable_finset_sum_loc (dyadicIoc K) fun d _ =>
      integrable_finset_sum_loc (sqfreeDyadic E) fun e he =>
      integrable_finset_sum_loc ((dyadicIoc L).filter (fun ℓ =>
          c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
          ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)))) fun ℓ hℓ =>
        hint_term_y r' c d e ℓ ξ hr' he (Finset.mem_filter.mp hℓ).1
    refine hsum.congr (Eventually.of_forall fun η_f => ?_)
    dsimp only [H_xy]
    refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by rw [Finset.mul_sum]
  have hint_Hxy_x : Integrable (fun ξ : ℝ => ∫ η_f : ℝ, H_xy ξ η_f) := by
    have hsum := integrable_finset_sum_loc ((Finset.Ioc R_cur (2 * R_cur)).filter (fun r' => g ∣ r')) fun r' hr' =>
      integrable_finset_sum_loc (Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊) fun c _ =>
      integrable_finset_sum_loc (dyadicIoc K) fun d _ =>
      integrable_finset_sum_loc (sqfreeDyadic E) fun e he =>
      integrable_finset_sum_loc ((dyadicIoc L).filter (fun ℓ =>
          c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
          ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)))) fun ℓ hℓ =>
        hint_term_x r' c d e ℓ hr' he (Finset.mem_filter.mp hℓ).1
    refine hsum.congr (Eventually.of_forall fun ξ => ?_)
    symm
    have hHxy_e : ∀ η_f : ℝ, H_xy ξ η_f =
        ∑ r' ∈ (Finset.Ioc R_cur (2 * R_cur)).filter (fun r' => g ∣ r'),
          ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ∑ d ∈ dyadicIoc K,
            ∑ e ∈ sqfreeDyadic E,
              ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
                  c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
                  ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ))),
                (convSeq K L η lam c * star (η d) *
                  SwitchSqrt.eC (t_f * Real.log (((⌊(c : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (d : ℝ))) *
                  SwitchSqrt.eC (ξ * ((c : ℝ) / (K * L))) *
                  SwitchSqrt.eC (η_f * ((d : ℝ) / K))) *
                (peetreKernel u ((g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ)))
                    ((g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))) ξ η_f *
                  (star (lam ℓ) * SwitchSqrt.eC (-(t_f * Real.log (ℓ : ℝ)))) *
                  ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                    DistributionSwitch.positiveFreqWeight H_cur ω h * recipPhase c a' h r' e d ℓ) := by
      intro η_f; dsimp only [H_xy]
      refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by rw [Finset.mul_sum]
    simp_rw [hHxy_e]
    rw [integral_finset_sum_loc _ (fun r' hr' => integrable_finset_sum_loc _ fun c _ =>
      integrable_finset_sum_loc _ fun d _ => integrable_finset_sum_loc _ fun e he =>
      integrable_finset_sum_loc _ fun ℓ hℓ => hint_term_y r' c d e ℓ ξ hr' he (Finset.mem_filter.mp hℓ).1)]
    refine Finset.sum_congr rfl fun r' hr' => ?_
    rw [integral_finset_sum_loc _ (fun c _ => integrable_finset_sum_loc _ fun d _ =>
      integrable_finset_sum_loc _ fun e he => integrable_finset_sum_loc _ fun ℓ hℓ =>
      hint_term_y r' c d e ℓ ξ hr' he (Finset.mem_filter.mp hℓ).1)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_finset_sum_loc _ (fun d _ => integrable_finset_sum_loc _ fun e he =>
      integrable_finset_sum_loc _ fun ℓ hℓ => hint_term_y r' c d e ℓ ξ hr' he (Finset.mem_filter.mp hℓ).1)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [integral_finset_sum_loc _ (fun e he => integrable_finset_sum_loc _ fun ℓ hℓ =>
      hint_term_y r' c d e ℓ ξ hr' he (Finset.mem_filter.mp hℓ).1)]
    refine Finset.sum_congr rfl fun e he => ?_
    exact integral_finset_sum_loc _ (fun ℓ hℓ => hint_term_y r' c d e ℓ ξ hr' he (Finset.mem_filter.mp hℓ).1)
  have hinner_bd : ∀ ξ : ℝ, ‖∫ η_f : ℝ, H_xy ξ η_f‖ ≤
      (2 * M_B * C_sep * Real.sqrt (S_α * S_η * B_sq)) * (1 + |ξ| / M_A) ^ (-2 : ℝ) := by
    intro ξ
    have hdom_y : Integrable (fun η_f : ℝ =>
        (C_sep * (1 + |ξ| / M_A) ^ (-2 : ℝ) * Real.sqrt (S_α * S_η * B_sq)) * (1 + |η_f| / M_B) ^ (-2 : ℝ)) :=
      hint_B.const_mul _
    calc ‖∫ η_f : ℝ, H_xy ξ η_f‖
        ≤ ∫ η_f : ℝ, ‖H_xy ξ η_f‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ η_f : ℝ, (C_sep * (1 + |ξ| / M_A) ^ (-2 : ℝ) * Real.sqrt (S_α * S_η * B_sq)) *
            (1 + |η_f| / M_B) ^ (-2 : ℝ) :=
          integral_mono (hint_Hxy_y ξ).norm hdom_y fun η_f => (hHxy_bd ξ η_f).trans_eq (by ring)
      _ = (2 * M_B * C_sep * Real.sqrt (S_α * S_η * B_sq)) * (1 + |ξ| / M_A) ^ (-2 : ℝ) := by
          rw [integral_const_mul, heval_B]; ring
  have hdom_x : Integrable (fun ξ : ℝ =>
      (2 * M_B * C_sep * Real.sqrt (S_α * S_η * B_sq)) * (1 + |ξ| / M_A) ^ (-2 : ℝ)) :=
    hint_A.const_mul _
  calc ‖∫ ξ : ℝ, ∫ η_f : ℝ, H_xy ξ η_f‖
      ≤ ∫ ξ : ℝ, ‖∫ η_f : ℝ, H_xy ξ η_f‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : ℝ, (2 * M_B * C_sep * Real.sqrt (S_α * S_η * B_sq)) * (1 + |ξ| / M_A) ^ (-2 : ℝ) :=
        integral_mono hint_Hxy_x.norm hdom_x hinner_bd
    _ = 4 * C_sep * M_A * M_B * Real.sqrt (S_α * S_η * B_sq) := by
        rw [integral_const_mul, heval_A]; ring
    _ = (800 * C_sep) * (K * L / Δ) ^ 2 * Real.sqrt (S_α * S_η * B_sq) := by
        dsimp only [M_A, M_B]; ring



theorem dyadicRBlock_bound :
    ∃ C_sep : ℝ, 0 < C_sep ∧
      ∀ {a' : ℤ} {g : ℕ} {Q E M K L Δ M_lam B_sq : ℝ} {s_h : ℤ} {H_cur R_cur : ℕ}
        {η lam : ℕ → ℂ},
        1 ≤ g → 1 ≤ Q → 1 ≤ E → 0 < M → 1 ≤ K → 1 ≤ L → 0 < Δ → Δ ≤ K * L / 2 →
        s_h.natAbs = 1 →
        1 ≤ H_cur → 1 ≤ R_cur → (g : ℝ) * Δ / (10 * Q * E) ≤ (R_cur : ℝ) →
        0 ≤ M_lam → 0 ≤ B_sq →
        (∀ ℓ ∈ dyadicIoc L, ‖lam ℓ‖ ≤ M_lam) →
        (∀ (ω : ℝ) (w_rel : ℕ → ℕ → ℕ → ℂ),
          |ω| ≤ 5 * M / Q →
          (∀ r e ℓ, ‖w_rel r e ℓ‖ ≤ M_lam) →
          (R_cur : ℝ) * reducedOuterSq a' E K L R_cur H_cur ω w_rel ≤ B_sq) →
        ‖dyadicRBlock a' g Q E M K L Δ s_h H_cur R_cur η lam‖ ≤
          (4000 * C_sep / Q) * (28 + 2 * Real.log (32 * K * L)) * (K * L / Δ) ^ 2 *
            Real.sqrt ((∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ‖convSeq K L η lam c‖ ^ 2) *
              (∑ d ∈ dyadicIoc K, ‖η d‖ ^ 2) * B_sq) := by
  obtain ⟨C_sep, hCsep, hpeetre⟩ := peetreKernel_envelope
  refine ⟨C_sep, hCsep, ?_⟩
  intro a' g Q E M K L Δ M_lam B_sq s_h H_cur R_cur η lam
    hg hQ hE hM hK hL hΔ hΔ_hi hs_h hH hR hR_lo hMlam hBsq hlam hsq_bd
  have hQpos : 0 < Q := by linarith
  have hEpos : 0 < E := by linarith
  have hKpos : 0 < K := by linarith
  have hLpos : 0 < L := by linarith
  have hKLpos : 0 < K * L := by positivity
  have hKL1 : 1 ≤ K * L := by nlinarith
  set S_α : ℝ := ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ‖convSeq K L η lam c‖ ^ 2
  set S_η : ℝ := ∑ d ∈ dyadicIoc K, ‖η d‖ ^ 2
  have hSα_nn : 0 ≤ S_α := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSη_nn : 0 ≤ S_η := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set δ : ℝ := 1 / (32 * K * L)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; rw [div_le_one (by positivity)]; linarith
  obtain ⟨hFT_int, hFT_L1⟩ := fourier_trap_integrable_and_L1 hδ_pos hδ_le1

  let F_u (u : ℝ) : ℂ :=
    ∑ r' ∈ (Finset.Ioc R_cur (2 * R_cur)).filter (fun r' => g ∣ r'),
      ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊,
        ∑ d ∈ dyadicIoc K,
          ∑ e ∈ sqfreeDyadic E,
            ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
                c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
                ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
                Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)),
              let A := (g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ))
              let B_y := (g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))
              let t_c := (c : ℝ) / (K * L)
              let t_d := (d : ℝ) / K
              (SwitchSqrt.bumpC (A * t_c - B_y * t_d) * SwitchSqrt.bumpC (u * (A * t_c - B_y * t_d))) *
                (convSeq K L η lam c * star (η d) * star (lam ℓ)) *
                ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                  DistributionSwitch.positiveFreqWeight H_cur (-(s_h : ℝ) * M * u / Q) h *
                    recipPhase c a' h r' e d ℓ
  have hFu_eq : dyadicRBlock a' g Q E M K L Δ s_h H_cur R_cur η lam =
      (1 / (Q : ℂ)) * ∫ u in Set.Icc ((1 : ℝ) / 5) 5, F_u u := by
    let term_u : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℂ := fun r' c d e ℓ u =>
      (SwitchSqrt.bumpC (((g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ))) * ((c : ℝ) / (K * L)) -
          ((g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))) * ((d : ℝ) / K)) *
        SwitchSqrt.bumpC (u * (((g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ))) * ((c : ℝ) / (K * L)) -
          ((g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))) * ((d : ℝ) / K)))) *
        (convSeq K L η lam c * star (η d) * star (lam ℓ)) *
        ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
          DistributionSwitch.positiveFreqWeight H_cur (-(s_h : ℝ) * M * u / Q) h *
            recipPhase c a' h r' e d ℓ
    have hcont_term : ∀ (r' c d e ℓ : ℕ), Continuous (term_u r' c d e ℓ) := by
      intro r' c d e ℓ
      dsimp only [term_u]
      have hbc : Continuous SwitchSqrt.bumpC := SwitchSqrt.bumpC_contDiff.continuous
      have hec : Continuous SwitchSqrt.eC := by unfold SwitchSqrt.eC; fun_prop
      have h1 : Continuous (fun u : ℝ => SwitchSqrt.bumpC (u * (((g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ))) *
          ((c : ℝ) / (K * L)) - ((g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))) * ((d : ℝ) / K)))) :=
        hbc.comp (continuous_id.mul continuous_const)
      have h2 : Continuous (fun u : ℝ => ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
          DistributionSwitch.positiveFreqWeight H_cur (-(s_h : ℝ) * M * u / Q) h * recipPhase c a' h r' e d ℓ) := by
        refine continuous_finset_sum_loc _ fun h _ => ?_
        unfold DistributionSwitch.positiveFreqWeight
        exact (continuous_const.mul (hec.comp (by fun_prop))).mul continuous_const
      exact ((continuous_const.mul h1).mul continuous_const).mul h2
    have hint_loc : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ),
        (∀ i ∈ s, Continuous (f i)) →
        (∫ u in Set.Icc ((1 : ℝ) / 5) 5, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in Set.Icc ((1 : ℝ) / 5) 5, f i u :=
      fun {_ι} s f hf => integral_finset_sum_loc s fun i hi => (hf i hi).continuousOn.integrableOn_Icc
    have hc_e : ∀ r' c d e : ℕ, Continuous (fun u => ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
        c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
        ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
        Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)), term_u r' c d e ℓ u) :=
      fun r' c d e => continuous_finset_sum_loc _ fun ℓ _ => hcont_term r' c d e ℓ
    have hc_d : ∀ r' c d : ℕ, Continuous (fun u => ∑ e ∈ sqfreeDyadic E, ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
        c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
        ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
        Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)), term_u r' c d e ℓ u) :=
      fun r' c d => continuous_finset_sum_loc _ fun e _ => hc_e r' c d e
    have hc_c : ∀ r' c : ℕ, Continuous (fun u => ∑ d ∈ dyadicIoc K, ∑ e ∈ sqfreeDyadic E, ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
        c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
        ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
        Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)), term_u r' c d e ℓ u) :=
      fun r' c => continuous_finset_sum_loc _ fun d _ => hc_d r' c d
    have hc_r : ∀ r' : ℕ, Continuous (fun u => ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊,
        ∑ d ∈ dyadicIoc K, ∑ e ∈ sqfreeDyadic E, ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
        c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
        ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
        Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)), term_u r' c d e ℓ u) :=
      fun r' => continuous_finset_sum_loc _ fun c _ => hc_c r' c
    unfold dyadicRBlock
    have hF_rw : (∫ u in Set.Icc ((1 : ℝ) / 5) 5, F_u u) =
        ∑ r' ∈ (Finset.Ioc R_cur (2 * R_cur)).filter (fun r' => g ∣ r'),
          ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊,
            ∑ d ∈ dyadicIoc K,
              ∑ e ∈ sqfreeDyadic E,
                ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
                    c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
                    ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
                    Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)),
                  ∫ u in Set.Icc ((1 : ℝ) / 5) 5, term_u r' c d e ℓ u := by
      have hF_def : ∀ u : ℝ, F_u u = ∑ r' ∈ (Finset.Ioc R_cur (2 * R_cur)).filter (fun r' => g ∣ r'),
          ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊, ∑ d ∈ dyadicIoc K, ∑ e ∈ sqfreeDyadic E,
            ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
                c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
                ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
                Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)), term_u r' c d e ℓ u := fun _ => rfl
      simp_rw [hF_def]
      refine (hint_loc _ (fun (r' : ℕ) u => ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊,
          ∑ d ∈ dyadicIoc K, ∑ e ∈ sqfreeDyadic E, ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
            c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
            ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
            Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)), term_u r' c d e ℓ u) fun r' _ => hc_r r').trans ?_
      refine Finset.sum_congr rfl fun r' _ => ?_
      refine (hint_loc _ (fun (c : ℕ) u => ∑ d ∈ dyadicIoc K, ∑ e ∈ sqfreeDyadic E,
          ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
            c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
            ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
            Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)), term_u r' c d e ℓ u) fun c _ => hc_c r' c).trans ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      refine (hint_loc _ (fun (d : ℕ) u => ∑ e ∈ sqfreeDyadic E, ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
            c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
            ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
            Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)), term_u r' c d e ℓ u) fun d _ => hc_d r' c d).trans ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      refine (hint_loc _ (fun (e : ℕ) u => ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
            c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
            ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
            Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)), term_u r' c d e ℓ u) fun e _ => hc_e r' c d e).trans ?_
      refine Finset.sum_congr rfl fun e _ => ?_
      exact hint_loc _ (fun (ℓ : ℕ) u => term_u r' c d e ℓ u) fun ℓ _ => hcont_term r' c d e ℓ
    rw [hF_rw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' hr' => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    dsimp only [term_u]
    obtain ⟨_, _, _, _, hdvd, hΔ_le⟩ := Finset.mem_filter.mp hℓ
    have hlt : d * ℓ < c := by exact_mod_cast (show ((d * ℓ : ℕ) : ℝ) < (c : ℝ) by linarith)
    have hr'_pos : 0 < r' := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr').1).1; omega
    have he_pos : 0 < e := by
      have : E < (e : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _)
        (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1)
      exact_mod_cast (show (0 : ℝ) < (e : ℝ) by linarith)
    set q : ℕ := g * ((c - d * ℓ) / (r' * e))
    have hmul_eq : r' * e * ((c - d * ℓ) / (r' * e)) + d * ℓ = c := h5TripleRoughBFI0_nat_mul_div_add_of_int_dvd hlt hdvd
    have hq_pos : 0 < q := by
      have hdiv_pos : 0 < (c - d * ℓ) / (r' * e) := by
        by_contra h0; have hz : (c - d * ℓ) / (r' * e) = 0 := Nat.eq_zero_of_not_pos h0
        rw [hz, mul_zero, zero_add] at hmul_eq; omega
      exact Nat.mul_pos (by omega) hdiv_pos
    have hq_div_eq : (q : ℝ) / Q =
        ((g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ))) * ((c : ℝ) / (K * L)) -
        ((g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))) * ((d : ℝ) / K) := by
      have hcast := congrArg (fun n : ℕ => (n : ℝ)) hmul_eq
      push_cast at hcast
      have hqR : (q : ℝ) * ((r' : ℝ) * (e : ℝ)) = (g : ℝ) * ((c : ℝ) - (d : ℝ) * (ℓ : ℝ)) := by
        dsimp only [q]; push_cast
        have h1 : (r' : ℝ) * (e : ℝ) * (((c - d * ℓ) / (r' * e) : ℕ) : ℝ) = (c : ℝ) - (d : ℝ) * (ℓ : ℝ) := by linarith
        calc ((g : ℝ) * (((c - d * ℓ) / (r' * e) : ℕ) : ℝ)) * ((r' : ℝ) * (e : ℝ))
            = (g : ℝ) * ((r' : ℝ) * (e : ℝ) * (((c - d * ℓ) / (r' * e) : ℕ) : ℝ)) := by ring
          _ = (g : ℝ) * ((c : ℝ) - (d : ℝ) * (ℓ : ℝ)) := by rw [h1]
      have hr'ne : (r' : ℝ) ≠ 0 := by exact_mod_cast hr'_pos.ne'
      have hene : (e : ℝ) ≠ 0 := by exact_mod_cast he_pos.ne'
      field_simp [hQpos.ne', hr'ne, hene, hKpos.ne', hLpos.ne']
      linarith

    have hpull_h : (1 / (Q : ℂ)) * ∫ u in Set.Icc ((1 : ℝ) / 5) 5,
          (SwitchSqrt.bumpC (((g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ))) * ((c : ℝ) / (K * L)) -
              ((g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))) * ((d : ℝ) / K)) *
            SwitchSqrt.bumpC (u * (((g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ))) * ((c : ℝ) / (K * L)) -
              ((g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))) * ((d : ℝ) / K)))) *
            (convSeq K L η lam c * star (η d) * star (lam ℓ)) *
            ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
              DistributionSwitch.positiveFreqWeight H_cur (-(s_h : ℝ) * M * u / Q) h *
                recipPhase c a' h r' e d ℓ =
        ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) *
          (convSeq K L η lam c * star (η d) * star (lam ℓ)) *
          ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
            (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
              SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) *
              recipPhase c a' h r' e d ℓ := by
      simp_rw [← hq_div_eq, Finset.mul_sum]
      rw [hint_loc (DistributionSwitch.positiveFreq H_cur) (fun h u =>
            SwitchSqrt.bumpC ((q : ℝ) / Q) * SwitchSqrt.bumpC (u * ((q : ℝ) / Q)) *
              (convSeq K L η lam c * star (η d) * star (lam ℓ)) *
              (DistributionSwitch.positiveFreqWeight H_cur (-(s_h : ℝ) * M * u / Q) h *
                recipPhase c a' h r' e d ℓ)) (fun h _ => by
        have hbc : Continuous SwitchSqrt.bumpC := SwitchSqrt.bumpC_contDiff.continuous
        have hec : Continuous SwitchSqrt.eC := by unfold SwitchSqrt.eC; fun_prop
        unfold DistributionSwitch.positiveFreqWeight
        exact ((continuous_const.mul (hbc.comp (continuous_id.mul continuous_const))).mul continuous_const).mul
          ((continuous_const.mul (hec.comp (by fun_prop))).mul continuous_const)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      have hbh_int := bumpFun_mul_bumpHat_div_q_eq_integral hq_pos hQpos (M := M) (s_h * h)
      have hfactor : (∫ u in Set.Icc ((1 : ℝ) / 5) 5,
            SwitchSqrt.bumpC ((q : ℝ) / Q) * SwitchSqrt.bumpC (u * ((q : ℝ) / Q)) *
              (convSeq K L η lam c * star (η d) * star (lam ℓ)) *
              (DistributionSwitch.positiveFreqWeight H_cur (-(s_h : ℝ) * M * u / Q) h *
                recipPhase c a' h r' e d ℓ)) =
          ((convSeq K L η lam c * star (η d) * star (lam ℓ)) *
            (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
            recipPhase c a' h r' e d ℓ) *
            ∫ u in Set.Icc ((1 : ℝ) / 5) 5,
              SwitchSqrt.bumpC ((q : ℝ) / Q) * SwitchSqrt.bumpC ((q : ℝ) / Q * u) *
                SwitchSqrt.eC (-((s_h * h : ℤ) : ℝ) * M * u / Q) := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
        unfold DistributionSwitch.positiveFreqWeight
        have hec_eq : SwitchSqrt.eC ((h : ℝ) * (-(s_h : ℝ) * M * u / Q)) =
            SwitchSqrt.eC (-((s_h * h : ℤ) : ℝ) * M * u / Q) := by
          congr 1; push_cast; ring
        rw [hec_eq, mul_comm u ((q : ℝ) / Q)]; ring
      rw [hfactor]
      have hq_cast : ((SwitchSqrt.bumpFun ((q : ℝ) / Q) / (q : ℝ) : ℝ) : ℂ) =
          ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) / (q : ℂ) := by push_cast; rfl
      calc (1 / (Q : ℂ)) * (((convSeq K L η lam c * star (η d) * star (lam ℓ)) *
              (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
              recipPhase c a' h r' e d ℓ) *
            ∫ u in Set.Icc ((1 : ℝ) / 5) 5, _)
          = ((convSeq K L η lam c * star (η d) * star (lam ℓ)) *
              (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
              recipPhase c a' h r' e d ℓ) *
            ((1 / (Q : ℂ)) * ∫ u in Set.Icc ((1 : ℝ) / 5) 5, _) := by ring
        _ = ((convSeq K L η lam c * star (η d) * star (lam ℓ)) *
              (DistributionSwitch.dyadPhi ((h : ℝ) / (H_cur : ℝ)) : ℂ) *
              recipPhase c a' h r' e d ℓ) *
            (((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
              (SwitchSqrt.bumpHat (((s_h * h : ℤ) : ℝ) * M / (q : ℝ)) / (q : ℂ))) := by rw [← hbh_int]
        _ = _ := by rw [hq_cast]; ring
    exact hpull_h.symm

  have hFu_bd : ∀ u ∈ Set.Icc ((1 : ℝ) / 5) 5,
      ‖F_u u‖ ≤ (800 * C_sep) * (28 + 2 * Real.log (32 * K * L)) * (K * L / Δ) ^ 2 *
        Real.sqrt (S_α * S_η * B_sq) := by
    intro u hu
    set ω : ℝ := -(s_h : ℝ) * M * u / Q

    let G_t (t_f : ℝ) : ℂ :=
      ∑ r' ∈ (Finset.Ioc R_cur (2 * R_cur)).filter (fun r' => g ∣ r'),
        ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊,
          ∑ d ∈ dyadicIoc K,
            (convSeq K L η lam c * star (η d) *
              SwitchSqrt.eC (t_f * Real.log (((⌊(c : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (d : ℝ)))) *
            ∑ e ∈ sqfreeDyadic E,
              ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
                  c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
                  ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ))),
                let A := (g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ))
                let B_y := (g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))
                let t_c := (c : ℝ) / (K * L)
                let t_d := (d : ℝ) / K
                (SwitchSqrt.bumpC (A * t_c - B_y * t_d) * SwitchSqrt.bumpC (u * (A * t_c - B_y * t_d))) *
                  (star (lam ℓ) * SwitchSqrt.eC (-(t_f * Real.log (ℓ : ℝ)))) *
                  ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                    DistributionSwitch.positiveFreqWeight H_cur ω h *
                      recipPhase c a' h r' e d ℓ
    have hGt_eq : F_u u = ∫ t_f : ℝ, 𝓕 (trap δ) t_f * G_t t_f := by
      have hint_term : ∀ (r' c d e ℓ : ℕ), Integrable (fun t_f : ℝ =>
          𝓕 (trap δ) t_f * (SwitchSqrt.eC (t_f * Real.log (((⌊(c : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (d : ℝ))) *
            SwitchSqrt.eC (-(t_f * Real.log (ℓ : ℝ)))) *
            ((SwitchSqrt.bumpC (((g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ))) * ((c : ℝ) / (K * L)) -
                ((g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))) * ((d : ℝ) / K)) *
              SwitchSqrt.bumpC (u * (((g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ))) * ((c : ℝ) / (K * L)) -
                ((g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))) * ((d : ℝ) / K)))) *
              (convSeq K L η lam c * star (η d) * star (lam ℓ)) *
              ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                DistributionSwitch.positiveFreqWeight H_cur ω h * recipPhase c a' h r' e d ℓ)) := by
        intro r' c d e ℓ
        set K_c : ℂ :=
          (SwitchSqrt.bumpC (((g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ))) * ((c : ℝ) / (K * L)) -
              ((g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))) * ((d : ℝ) / K)) *
            SwitchSqrt.bumpC (u * (((g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ))) * ((c : ℝ) / (K * L)) -
              ((g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))) * ((d : ℝ) / K)))) *
            (convSeq K L η lam c * star (η d) * star (lam ℓ)) *
            ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
              DistributionSwitch.positiveFreqWeight H_cur ω h * recipPhase c a' h r' e d ℓ
        have hec : Continuous SwitchSqrt.eC := by unfold SwitchSqrt.eC; fun_prop
        have hcont_f : Continuous (fun t_f : ℝ =>
            (SwitchSqrt.eC (t_f * Real.log (((⌊(c : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (d : ℝ))) *
              SwitchSqrt.eC (-(t_f * Real.log (ℓ : ℝ)))) * K_c) :=
          ((hec.comp (continuous_id.mul continuous_const)).mul (hec.comp (continuous_id.mul continuous_const).neg)).mul continuous_const
        have hmeas : AEStronglyMeasurable (fun t_f : ℝ =>
            𝓕 (trap δ) t_f * (SwitchSqrt.eC (t_f * Real.log (((⌊(c : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (d : ℝ))) *
              SwitchSqrt.eC (-(t_f * Real.log (ℓ : ℝ)))) * K_c) :=
          (hFT_int.aestronglyMeasurable.mul hcont_f.aestronglyMeasurable).congr
            (Eventually.of_forall fun t_f => by dsimp only [Pi.mul_apply]; ring)
        refine (hFT_int.norm.mul_const ‖K_c‖).mono' hmeas (Eventually.of_forall fun t_f => ?_)
        have he1 : ‖SwitchSqrt.eC (t_f * Real.log (((⌊(c : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (d : ℝ)))‖ = 1 := by
          rw [← phase_eq_eC]; unfold Additive.phase; exact Complex.norm_exp_I_mul_ofReal _
        have he2 : ‖SwitchSqrt.eC (-(t_f * Real.log (ℓ : ℝ)))‖ = 1 := by
          rw [← phase_eq_eC]; unfold Additive.phase; exact Complex.norm_exp_I_mul_ofReal _
        rw [norm_mul, norm_mul, norm_mul, he1, he2, mul_one, mul_one]
      have hGt_expand : ∀ t_f : ℝ, 𝓕 (trap δ) t_f * G_t t_f =
          ∑ r' ∈ (Finset.Ioc R_cur (2 * R_cur)).filter (fun r' => g ∣ r'),
            ∑ c ∈ Finset.Ioc ⌊K * L⌋₊ ⌊4 * K * L⌋₊,
              ∑ d ∈ dyadicIoc K,
                ∑ e ∈ sqfreeDyadic E,
                  ∑ ℓ ∈ (dyadicIoc L).filter (fun ℓ =>
                      c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
                      ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ))),
                    𝓕 (trap δ) t_f * (SwitchSqrt.eC (t_f * Real.log (((⌊(c : ℝ) - Δ⌋₊ : ℝ) + 1 / 2) / (d : ℝ))) *
                      SwitchSqrt.eC (-(t_f * Real.log (ℓ : ℝ)))) *
                      ((SwitchSqrt.bumpC (((g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ))) * ((c : ℝ) / (K * L)) -
                          ((g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))) * ((d : ℝ) / K)) *
                        SwitchSqrt.bumpC (u * (((g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ))) * ((c : ℝ) / (K * L)) -
                          ((g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))) * ((d : ℝ) / K)))) *
                        (convSeq K L η lam c * star (η d) * star (lam ℓ)) *
                        ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
                          DistributionSwitch.positiveFreqWeight H_cur ω h * recipPhase c a' h r' e d ℓ) := by
        intro t_f; dsimp only [G_t]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ => by ring
      simp_rw [hGt_expand]
      rw [integral_finset_sum_loc _ (fun r' _ => integrable_finset_sum_loc _ fun c _ =>
        integrable_finset_sum_loc _ fun d _ => integrable_finset_sum_loc _ fun e _ =>
        integrable_finset_sum_loc _ fun ℓ _ => hint_term r' c d e ℓ)]
      dsimp only [F_u]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [integral_finset_sum_loc _ (fun c _ => integrable_finset_sum_loc _ fun d _ =>
        integrable_finset_sum_loc _ fun e _ => integrable_finset_sum_loc _ fun ℓ _ => hint_term r' c d e ℓ)]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [integral_finset_sum_loc _ (fun d _ => integrable_finset_sum_loc _ fun e _ =>
        integrable_finset_sum_loc _ fun ℓ _ => hint_term r' c d e ℓ)]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [integral_finset_sum_loc _ (fun e _ => integrable_finset_sum_loc _ fun ℓ _ => hint_term r' c d e ℓ)]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [integral_finset_sum_loc _ (fun ℓ _ => hint_term r' c d e ℓ)]
      have hfil : (dyadicIoc L).filter (fun ℓ =>
            c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
            ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)) ∧
            Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)) =
          ((dyadicIoc L).filter (fun ℓ =>
            c.Coprime (r' * e) ∧ c.Coprime (d * ℓ) ∧ (d * ℓ).Coprime (r' * e) ∧
            ((r' * e : ℕ) : ℤ) ∣ ((c : ℤ) - ((d * ℓ : ℕ) : ℤ)))).filter (fun ℓ =>
            Δ ≤ (c : ℝ) - ((d * ℓ : ℕ) : ℝ)) := by
        ext ℓ; simp only [Finset.mem_filter]; tauto
      rw [hfil, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hℓ_mem := (Finset.mem_filter.mp hℓ).1
      rw [integral_mul_const, ← delta_indicator_eq_fourier hK hL hΔ.le hΔ_hi hc hd hℓ_mem]
      split_ifs <;> ring
    have hω_bd : |ω| ≤ 5 * M / Q := by
      dsimp only [ω]
      have hsh_abs : |(s_h : ℝ)| = 1 := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, hs_h]; norm_num
      have hu_pos : 0 ≤ u := by linarith [hu.1]
      rw [abs_div, abs_mul, abs_mul, abs_neg, hsh_abs, one_mul, abs_of_pos hM, abs_of_nonneg hu_pos, abs_of_pos hQpos]
      exact div_le_div_of_nonneg_right (by nlinarith [hu.2]) hQpos.le
    have hGt_bd : ∀ t_f : ℝ,
        ‖G_t t_f‖ ≤ (800 * C_sep) * (K * L / Δ) ^ 2 * Real.sqrt (S_α * S_η * B_sq) := fun t_f =>
      dyadicRBlock_peetre_cs_bound hCsep hpeetre hg hQ hE hK hL hΔ hΔ_hi hR_lo hMlam hu hlam (hsq_bd ω · hω_bd)

    rw [hGt_eq]
    have hGt_cont : Continuous G_t := by
      have hec : Continuous SwitchSqrt.eC := by unfold SwitchSqrt.eC; fun_prop
      refine continuous_finset_sum_loc _ fun r' _ => continuous_finset_sum_loc _ fun c _ =>
        continuous_finset_sum_loc _ fun d _ => ?_
      exact (continuous_const.mul (hec.comp (continuous_id.mul continuous_const))).mul
        (continuous_finset_sum_loc _ fun e _ => continuous_finset_sum_loc _ fun ℓ _ =>
          (continuous_const.mul (continuous_const.mul (hec.comp (continuous_id.mul continuous_const).neg))).mul continuous_const)
    set B_t : ℝ := (800 * C_sep) * (K * L / Δ) ^ 2 * Real.sqrt (S_α * S_η * B_sq)
    have hint_fG : Integrable (fun t_f : ℝ => 𝓕 (trap δ) t_f * G_t t_f) :=
      (hFT_int.norm.mul_const B_t).mono' (hFT_int.aestronglyMeasurable.mul hGt_cont.aestronglyMeasurable)
        (Eventually.of_forall fun t_f => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hGt_bd t_f) (norm_nonneg _))
    have hlog_eq : 1 / δ = 32 * K * L := by dsimp only [δ]; field_simp
    calc ‖∫ t_f : ℝ, 𝓕 (trap δ) t_f * G_t t_f‖
        ≤ ∫ t_f : ℝ, ‖𝓕 (trap δ) t_f * G_t t_f‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t_f : ℝ, ‖𝓕 (trap δ) t_f‖ * B_t :=
          integral_mono hint_fG.norm (hFT_int.norm.mul_const B_t) fun t_f => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hGt_bd t_f) (norm_nonneg _)
      _ = (∫ t_f : ℝ, ‖𝓕 (trap δ) t_f‖) * B_t := integral_mul_const _ _
      _ ≤ (28 + 2 * Real.log (32 * K * L)) * B_t := by
          rw [← hlog_eq]; exact mul_le_mul_of_nonneg_right hFT_L1 (by dsimp only [B_t]; positivity)
      _ = (800 * C_sep) * (28 + 2 * Real.log (32 * K * L)) * (K * L / Δ) ^ 2 * Real.sqrt (S_α * S_η * B_sq) := by
          dsimp only [B_t]; ring

  rw [hFu_eq, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hQpos.le]
  have hFu_cont : Continuous F_u := by
    have hbc : Continuous SwitchSqrt.bumpC := SwitchSqrt.bumpC_contDiff.continuous
    have hec : Continuous SwitchSqrt.eC := by unfold SwitchSqrt.eC; fun_prop
    refine continuous_finset_sum_loc _ fun r' _ => continuous_finset_sum_loc _ fun c _ =>
      continuous_finset_sum_loc _ fun d _ => continuous_finset_sum_loc _ fun e _ =>
      continuous_finset_sum_loc _ fun ℓ _ => ?_
    have h1 : Continuous (fun u : ℝ => SwitchSqrt.bumpC (u * (((g : ℝ) * (K * L) / (Q * (r' : ℝ) * (e : ℝ))) *
        ((c : ℝ) / (K * L)) - ((g : ℝ) * K * (ℓ : ℝ) / (Q * (r' : ℝ) * (e : ℝ))) * ((d : ℝ) / K)))) :=
      hbc.comp (continuous_id.mul continuous_const)
    have h2 : Continuous (fun u : ℝ => ∑ h ∈ DistributionSwitch.positiveFreq H_cur,
        DistributionSwitch.positiveFreqWeight H_cur (-(s_h : ℝ) * M * u / Q) h * recipPhase c a' h r' e d ℓ) := by
      refine continuous_finset_sum_loc _ fun h _ => ?_
      unfold DistributionSwitch.positiveFreqWeight
      exact (continuous_const.mul (hec.comp (by fun_prop))).mul continuous_const
    exact ((continuous_const.mul h1).mul continuous_const).mul h2
  set B_u : ℝ := (800 * C_sep) * (28 + 2 * Real.log (32 * K * L)) * (K * L / Δ) ^ 2 * Real.sqrt (S_α * S_η * B_sq)
  have hBu_nn : 0 ≤ B_u := by
    have hlog0 : 0 ≤ Real.log (32 * K * L) := Real.log_nonneg (by linarith)
    dsimp only [B_u]; positivity
  have hvol : volume.real (Set.Icc ((1 : ℝ) / 5) 5) ≤ 5 := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hint_u : ‖∫ u in Set.Icc ((1 : ℝ) / 5) 5, F_u u‖ ≤ 5 * B_u := by
    calc ‖∫ u in Set.Icc ((1 : ℝ) / 5) 5, F_u u‖
        ≤ ∫ u in Set.Icc ((1 : ℝ) / 5) 5, ‖F_u u‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ _u in Set.Icc ((1 : ℝ) / 5) 5, B_u :=
          MeasureTheory.setIntegral_mono_on hFu_cont.norm.continuousOn.integrableOn_Icc
            (integrableOn_const (by simp)) measurableSet_Icc hFu_bd
      _ = volume.real (Set.Icc ((1 : ℝ) / 5) 5) * B_u := by rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      _ ≤ 5 * B_u := mul_le_mul_of_nonneg_right hvol hBu_nn
  calc (1 / Q) * ‖∫ u in Set.Icc ((1 : ℝ) / 5) 5, F_u u‖
      ≤ (1 / Q) * (5 * B_u) := mul_le_mul_of_nonneg_left hint_u (by positivity)
    _ = (4000 * C_sep / Q) * (28 + 2 * Real.log (32 * K * L)) * (K * L / Δ) ^ 2 *
          Real.sqrt (S_α * S_η * B_sq) := by dsimp only [B_u]; ring





end
end Conjectures.Goldbach.Maynard11over21.TripleRoughBFI0
