import Mathlib
import Conjectures.Erdos.P731.Part16
import Conjectures.Erdos.P731.Part30

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripMeanLedger ===
section
/-!
# Explicit parameter ledger for the strip mean

This file discharges the remaining elementary bookkeeping needed to turn the
per-prime mean estimates into uniform estimates over a strip of primes.  The
single polynomial budget

`3 * (5000 * bump0Lip * (d+1)^5 / eta^2) ≤ p`

simultaneously guarantees every levelwise positivity condition in the lower
mean estimate and makes its relative error nonnegative.
-/

namespace Erdos731

open scoped BigOperators

/-
The global smoothness budget dominates each levelwise Lipschitz constant.
-/
lemma phiLip_le_total_budget (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (d j : ℕ) (hj : j ∈ Finset.Icc 1 d) :
    phiLip (StripMinorant.epsj eta j)
      ≤ StripMinorant.bump0Lip * 5000 * ((d : ℝ) + 1) ^ 5 / eta ^ 2 := by
  -- Apply the lemma phiLip_epsj_eq to rewrite phiLip (StripMinorant.epsj eta j).
  rw [phiLip_epsj_eq eta heta0 heta1 j];
  gcongr;
  · exact mul_nonneg ( StripMinorant.bump0Lip_nonneg ) ( by norm_num );
  · exact_mod_cast Nat.le_trans ( Nat.pow_le_pow_left ( Nat.succ_le_succ ( Finset.mem_Icc.mp hj |>.2 ) ) 4 ) ( Nat.pow_le_pow_right ( by linarith ) ( by linarith ) )

/-
A single lower bound on `p` implies all levelwise hypotheses needed by
`periodMean_wp_ge_Ad`.
-/
lemma phiLip_le_p_mul_aj_of_budget (eta : ℝ) (heta0 : 0 < eta)
    (heta1 : eta ≤ 1 / 100) (p d : ℕ)
    (hbudget : 3 * (StripMinorant.bump0Lip * 5000 * ((d : ℝ) + 1) ^ 5 / eta ^ 2)
      ≤ (p : ℝ)) :
    ∀ j ∈ Finset.Icc 1 d,
      phiLip (StripMinorant.epsj eta j) ≤ (p : ℝ) * StripMinorant.aj eta j := by
  intro j hj
  have h_total_budget : phiLip (StripMinorant.epsj eta j) ≤ (StripMinorant.bump0Lip * 5000 * ((d : ℝ) + 1) ^ 5 / eta ^ 2) := by
    convert phiLip_le_total_budget eta heta0 heta1 d j hj using 1
  have h_aj_ge_third : (1 : ℝ) / 3 ≤ StripMinorant.aj eta j := aj_ge_third heta1 j
  have h_phiLip_le_p : phiLip (StripMinorant.epsj eta j) ≤ (p : ℝ) / 3 := by
    linarith;
  nlinarith

/-
Fully explicit lower half of `eq:strip-mean-explicit`.  Under the one
polynomial prime-size budget, the complete-period mean differs from `A_d` by at
most the displayed relative loss.
-/
theorem periodMean_wp_explicit_lower (eta : ℝ) (heta0 : 0 < eta)
    (heta1 : eta ≤ 1 / 100) (p : ℕ) (hp : 0 < p) (d : ℕ)
    (hpd : 1 / (p : ℝ) ≤ StripMinorant.epsj eta d)
    (hbudget : 3 * (StripMinorant.bump0Lip * 5000 * ((d : ℝ) + 1) ^ 5 / eta ^ 2)
      ≤ (p : ℝ)) :
    StripMinorant.Ad eta d *
        (1 - 3 * ((StripMinorant.bump0Lip * 5000 * ((d : ℝ) + 1) ^ 5 / eta ^ 2)
          / (p : ℝ)))
      ≤ periodMean (p ^ d) (wp eta p d) := by
  refine' le_trans _ ( periodMean_wp_ge_Ad eta heta0 heta1 p hp d hpd _ );
  · gcongr;
    · exact le_of_lt ( StripMinorant.Ad_pos heta0 heta1 d );
    · convert sum_phiLip_le eta heta0 heta1 d using 1;
  · apply phiLip_le_p_mul_aj_of_budget eta heta0 heta1 p d hbudget

/-
The same explicit lower estimate for the dyadic block average, including
only the unavoidable incomplete-period factor `1/2`.
-/
theorem avg_wp_explicit_lower_of_budget (eta : ℝ) (heta0 : 0 < eta)
    (heta1 : eta ≤ 1 / 100) (p : ℕ) (hp : 0 < p) (d X : ℕ) (hX : 0 < X)
    (hpd : 1 / (p : ℝ) ≤ StripMinorant.epsj eta d)
    (hqX : ((p ^ d : ℕ) / X : ℝ) ≤ 1 / 8)
    (hbudget : 3 * (StripMinorant.bump0Lip * 5000 * ((d : ℝ) + 1) ^ 5 / eta ^ 2)
      ≤ (p : ℝ)) :
    (1 / 2) * StripMinorant.Ad eta d *
        (1 - 3 * ((StripMinorant.bump0Lip * 5000 * ((d : ℝ) + 1) ^ 5 / eta ^ 2)
          / (p : ℝ)))
      ≤ avg X (wp eta p d) := by
  refine' le_trans _ ( Erdos731.avg_wp_ge_explicit eta heta0 heta1 p hp d X hX hpd hqX _ );
  · gcongr;
    · exact mul_nonneg ( by norm_num ) ( le_of_lt ( Erdos731.StripMinorant.Ad_pos heta0 heta1 d ) );
    · exact sum_phiLip_le eta heta0 heta1 d;
  · apply Erdos731.phiLip_le_p_mul_aj_of_budget eta heta0 heta1 p d hbudget

/-
A convenient constant-factor form of the complete-period mean estimate.
If the prime dominates six times the total smoothness budget, then the mean lies
between `A_d/2` and `e A_d`.
-/
theorem periodMean_wp_uniform_sandwich (eta : ℝ) (heta0 : 0 < eta)
    (heta1 : eta ≤ 1 / 100) (p : ℕ) (hp : 0 < p) (d : ℕ)
    (hpd : 1 / (p : ℝ) ≤ StripMinorant.epsj eta d)
    (hbudget : 6 * (StripMinorant.bump0Lip * 5000 * ((d : ℝ) + 1) ^ 5 / eta ^ 2)
      ≤ (p : ℝ)) :
    (1 / 2) * StripMinorant.Ad eta d ≤ periodMean (p ^ d) (wp eta p d) ∧
      periodMean (p ^ d) (wp eta p d) ≤ Real.exp 1 * StripMinorant.Ad eta d := by
  have h_lower := periodMean_wp_explicit_lower eta heta0 heta1 p hp d hpd ( by linarith );
  have h_upper := periodMean_wp_explicit_upper eta heta0 heta1 p hp d hpd;
  refine' ⟨ _, _ ⟩;
  · refine' le_trans _ h_lower;
    rw [ mul_comm ] ; gcongr;
    · exact le_of_lt ( StripMinorant.Ad_pos heta0 heta1 d );
    · rw [ mul_div, le_sub_comm, div_le_iff₀ ] <;> first | positivity | linarith;
  · refine' le_trans h_upper _;
    rw [ mul_comm ] ; gcongr;
    · exact le_of_lt ( StripMinorant.Ad_pos heta0 heta1 d );
    · rw [ mul_div, div_le_iff₀ ] <;> first | positivity | linarith;

/-
Constant-factor mean estimate summed over an arbitrary finite strip of
primes.  This is the finite-sum form used in the scale comparison for `M_d`.
-/
theorem sum_periodMean_wp_uniform_sandwich (eta : ℝ) (heta0 : 0 < eta)
    (heta1 : eta ≤ 1 / 100) (P : Finset ℕ) (d : ℕ)
    (hp : ∀ p ∈ P, 0 < p)
    (hpd : ∀ p ∈ P, 1 / (p : ℝ) ≤ StripMinorant.epsj eta d)
    (hbudget : ∀ p ∈ P,
      6 * (StripMinorant.bump0Lip * 5000 * ((d : ℝ) + 1) ^ 5 / eta ^ 2)
        ≤ (p : ℝ)) :
    (P.card : ℝ) * ((1 / 2) * StripMinorant.Ad eta d)
        ≤ ∑ p ∈ P, periodMean (p ^ d) (wp eta p d) ∧
      (∑ p ∈ P, periodMean (p ^ d) (wp eta p d))
        ≤ (P.card : ℝ) * (Real.exp 1 * StripMinorant.Ad eta d) := by
  constructor;
  · refine' le_trans _ ( Finset.sum_le_sum fun p hp' => ( periodMean_wp_uniform_sandwich eta heta0 heta1 p ( hp p hp' ) d ( hpd p hp' ) ( hbudget p hp' ) ) |>.1 ) ; norm_num;
  · convert Finset.sum_le_sum fun p hpP => periodMean_wp_uniform_sandwich eta heta0 heta1 p ( hp p hpP ) d ( hpd p hpP ) ( hbudget p hpP ) |> And.right using 1;
    norm_num

end Erdos731
end

-- === Erdos731.StripConcreteOrthogonality ===
section
/-!
# Discrete character orthogonality for the concrete Fourier box

The moving-base frequencies `boxFreq p d K m` satisfy `p^d · boxFreq ∈ ℤ`, so the
additive characters `n ↦ expChar (n · boxFreq)` are `p^d`-periodic and pairwise
orthogonal over a complete period.  This gives the exact discrete identity

  `∑_{n<p^d} expChar (n · boxFreq p d K m) = [m = 0] · p^d`

(when `2K < p`, so nonzero modes have a nonzero, sub-unit frequency), and hence
the **center identity**: the complete-period discrete mean of the truncated
Fourier product `W_p` equals the model mass `A_d`.
-/

namespace Erdos731

open scoped BigOperators Real
open Classical

/-- `p^d · boxFreq p d K m` is an integer (an explicit digit combination). -/
theorem pd_boxFreq_int (p d K : ℕ) (hp : 0 < p) (m : FourierIndex d K) :
    (p : ℝ) ^ d * boxFreq p d K m
      = ((∑ i : Fin d, fourierDigit m i * (p : ℤ) ^ (d - (i.1 + 1)) : ℤ) : ℝ) := by
  rw [boxFreq, Finset.mul_sum]; push_cast
  apply Finset.sum_congr rfl; intro i _
  have hi : i.1 + 1 ≤ d := i.2
  rw [pow_sub₀ (p:ℝ) (by positivity) hi]; ring

/-- `expChar (n · t) = expChar t ^ n`. -/
theorem expChar_mul_nat (t : ℝ) (n : ℕ) : expChar ((n:ℝ) * t) = (expChar t) ^ n := by
  unfold expChar; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- The character at `boxFreq` is a `p^d`-th root of unity. -/
theorem expChar_boxFreq_pow_pd (p d K : ℕ) (hp : 0 < p) (m : FourierIndex d K) :
    (expChar (boxFreq p d K m)) ^ (p ^ d) = 1 := by
  unfold expChar
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨∑ i : Fin d, fourierDigit m i * (p : ℤ) ^ (d - (i.1 + 1)), ?_⟩
  have hkey := pd_boxFreq_int p d K hp m
  push_cast
  rw [show ((p:ℂ)^d) * (2 * (Real.pi:ℂ) * Complex.I * (boxFreq p d K m))
        = (2 * (Real.pi:ℂ) * Complex.I) * ((p:ℂ)^d * (boxFreq p d K m : ℂ)) by ring,
     show ((p:ℂ)^d * (boxFreq p d K m : ℂ)) = (((p:ℝ)^d * boxFreq p d K m : ℝ) : ℂ) by
        push_cast; ring,
     hkey]
  push_cast; ring

/-- For a nonzero mode with `2K < p`, the character at `boxFreq` is not `1`
(the frequency is nonzero and has absolute value `< 1`). -/
theorem expChar_boxFreq_ne_one (p d K : ℕ) (hp : 1 < p) (hK : 2 * K < p)
    (m : FourierIndex d K) (hm : m ≠ zeroFourierIndex d K) :
    expChar (boxFreq p d K m) ≠ 1 := by
  have hθne : boxFreq p d K m ≠ 0 := fun h0 =>
    hm (boxFreq_injective p d K (by omega) (by omega) (by rw [h0, boxFreq_zero]))
  have hbound : |boxFreq p d K m| ≤ 1 / 2 := by
    have h1 := boxFreq_abs_le p d K hp m
    have hp1 : (1:ℝ) < p := by exact_mod_cast hp
    have hK1 : (2:ℝ) * (K:ℝ) ≤ (p:ℝ) - 1 := by
      have hn : (2 * K + 1 : ℕ) ≤ p := hK
      have h2 : (2:ℝ) * (K:ℝ) + 1 ≤ (p:ℝ) := by exact_mod_cast hn
      linarith
    have h2 : (K : ℝ) / ((p:ℝ) - 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  intro hone
  unfold expChar at hone
  rw [Complex.exp_eq_one_iff] at hone
  obtain ⟨k, hk⟩ := hone
  have hne : (2 * (Real.pi:ℂ) * Complex.I) ≠ 0 := by
    simp [Complex.I_ne_zero, Real.pi_ne_zero]
  have heq : (2 * (Real.pi:ℂ) * Complex.I) * (boxFreq p d K m : ℂ)
       = (2 * (Real.pi:ℂ) * Complex.I) * (k : ℂ) := by rw [hk]; ring
  have hθk : (boxFreq p d K m : ℝ) = (k : ℝ) := by
    have := mul_left_cancel₀ hne heq; exact_mod_cast this
  rw [hθk] at hbound hθne
  have hk0 : k ≠ 0 := by exact_mod_cast hθne
  have hk1 : (1:ℝ) ≤ |(k:ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
  linarith

/-- **Discrete character orthogonality over a complete period.** -/
theorem sum_expChar_boxFreq (p d K : ℕ) (hp : 1 < p) (hK : 2 * K < p)
    (m : FourierIndex d K) :
    ∑ n ∈ Finset.range (p ^ d), expChar ((n:ℝ) * boxFreq p d K m)
      = if m = zeroFourierIndex d K then ((p ^ d : ℕ) : ℂ) else 0 := by
  simp_rw [expChar_mul_nat]
  by_cases hm : m = zeroFourierIndex d K
  · subst hm; rw [if_pos rfl]
    have hz : expChar (boxFreq p d K (zeroFourierIndex d K)) = 1 := by
      rw [boxFreq_zero]; unfold expChar; simp
    rw [hz]; simp
  · rw [if_neg hm, geom_sum_eq (expChar_boxFreq_ne_one p d K hp hK m hm),
      expChar_boxFreq_pow_pd p d K (by omega) m]
    simp

/-- **The center identity.**  The complete-period discrete mean of the truncated
Fourier product `W_p` equals the model mass `A_d`. -/
theorem periodMean_re_WpProduct_eq_Ad (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (p d K : ℕ) (hp : 1 < p) (hK : 2 * K < p) :
    periodMean (p ^ d) (fun n => (WpProduct eta p d K n).re) = StripMinorant.Ad eta d := by
  have hq : 0 < ((p ^ d : ℕ) : ℝ) := by positivity
  have hqne : ((p ^ d : ℕ) : ℝ) ≠ 0 := hq.ne'
  have hsumre : ∑ n ∈ Finset.range (p ^ d), (WpProduct eta p d K n).re
      = (∑ n ∈ Finset.range (p ^ d), WpProduct eta p d K n).re := by
    rw [Complex.re_sum]
  have hcomplex : ∑ n ∈ Finset.range (p ^ d), WpProduct eta p d K n
      = ((StripMinorant.Ad eta d * ((p ^ d : ℕ) : ℝ) : ℝ) : ℂ) := by
    simp_rw [WpProduct_eq_WpFourier, WpFourier]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_expChar_boxFreq p d K hp hK, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (zeroFourierIndex d K)
        (fun m => boxCoeff eta d K m * ((p ^ d : ℕ) : ℂ))]
    simp only [Finset.mem_univ, if_true, boxCoeff_zero_eq_Ad eta heta0 heta1 d K]
    push_cast; ring
  unfold periodMean
  rw [hsumre, hcomplex, Complex.ofReal_re]
  field_simp

end Erdos731
end

-- === Erdos731.StripConcretePaperPackets ===
section
/-!
# The packet partition used in the paper

The word “terminal” in the paper refers specifically to modes whose *leading*
nonzero coordinate is the final coordinate `d`; modes led earlier are handled
by the two-coordinate packet argument, even when the immediate next digit is
zero.  This file records that precise partition for the concrete Fourier box.
It complements the support-cardinality partition in
`StripConcretePacketPartition`.
-/

namespace Erdos731

open Classical

/-- A nonzero mode is paper-terminal when its leading coordinate is `d`. -/
def IsPaperTerminal {d K : ℕ} (m : FourierIndex d K) : Prop :=
  ∃ hm : m ≠ zeroFourierIndex d K, (firstNonzero m hm).1 + 1 = d

/-- The paper's terminal block: modes led in the final coordinate. -/
noncomputable def paperTerminalModes (d K : ℕ) : Finset (FourierIndex d K) :=
  (nonzeroModes d K).filter IsPaperTerminal

/-- Modes led before the final coordinate, to which two-coordinate packets apply. -/
noncomputable def paperNonterminalModes (d K : ℕ) : Finset (FourierIndex d K) :=
  (nonzeroModes d K).filter fun m => ¬ IsPaperTerminal m

/-
The paper-terminal and paper-nonterminal mode sets are disjoint.
-/
theorem disjoint_paperTerminal_paperNonterminal (d K : ℕ) :
    Disjoint (paperTerminalModes d K) (paperNonterminalModes d K) := by
  exact Finset.disjoint_filter.mpr fun _ _ _ _ => by tauto;

/-
The two paper packet families exhaust all nonzero concrete modes.
-/
theorem paperTerminal_union_paperNonterminal (d K : ℕ) :
    paperTerminalModes d K ∪ paperNonterminalModes d K = nonzeroModes d K := by
  ext m; by_cases hm : m = zeroFourierIndex d K <;> simp +decide [ *, Finset.mem_union ] ;
  · unfold paperTerminalModes paperNonterminalModes nonzeroModes; aesop;
  · unfold paperTerminalModes paperNonterminalModes nonzeroModes; simp +decide [ hm ] ;
    exact Classical.em _

/-
Membership in the terminal family gives the exact final-coordinate condition.
-/
theorem mem_paperTerminalModes_iff {d K : ℕ} {m : FourierIndex d K} :
    m ∈ paperTerminalModes d K ↔
      ∃ hm : m ≠ zeroFourierIndex d K, (firstNonzero m hm).1 + 1 = d := by
  unfold paperTerminalModes IsPaperTerminal;
  unfold nonzeroModes; aesop;

/-
A paper-nonterminal mode is nonzero and has room for a second packet coordinate.
-/
theorem mem_paperNonterminalModes_iff {d K : ℕ} {m : FourierIndex d K} :
    m ∈ paperNonterminalModes d K ↔
      ∃ hm : m ≠ zeroFourierIndex d K, (firstNonzero m hm).1 + 1 < d := by
  constructor <;> intro h;
  · unfold paperNonterminalModes at h;
    simp_all +decide [ IsPaperTerminal ];
    exact ⟨ Finset.ne_of_mem_erase h.1, lt_of_le_of_ne ( Nat.succ_le_of_lt ( Fin.is_lt _ ) ) ( h.2 _ ) ⟩;
  · refine' Finset.mem_filter.mpr ⟨ mem_nonzeroModes.mpr h.choose, _ ⟩;
    rintro ⟨ hm, hm' ⟩ ; linarith [ h.choose_spec ] ;

/-
Concrete packet-center estimate for every member of the paper's
nonterminal family.
-/
theorem paperNonterminal_boxFreq_packet_center {p d K : ℕ} (hp : 2 ≤ p)
    {m : FourierIndex d K} (hmodes : m ∈ paperNonterminalModes d K) :
    ∃ (hm : m ≠ zeroFourierIndex d K),
      let r := (firstNonzero m hm).1 + 1
      |boxFreq p d K m -
          (concreteDigitFn m r / (p : ℝ) ^ r +
            concreteDigitFn m (r + 1) / (p : ℝ) ^ (r + 1))| ≤
        2 * (K : ℝ) / (p : ℝ) ^ (r + 2) := by
  -- Apply the theorem `boxFreq_packet_center` with the given parameters.
  apply mem_paperNonterminalModes_iff.mp hmodes |> fun ⟨hm, hnext⟩ => ⟨hm, boxFreq_packet_center hp m hm hnext⟩

/-
Concrete exact terminal frequency for every member of the paper's terminal family.
-/
theorem paperTerminal_boxFreq_eq {p d K : ℕ}
    {m : FourierIndex d K} (hmodes : m ∈ paperTerminalModes d K) :
    boxFreq p d K m = concreteDigitFn m d / (p : ℝ) ^ d := by
  obtain ⟨hm, hlast⟩ := mem_paperTerminalModes_iff.mp hmodes;
  have h_terminal : IsTerminalMode m hm := by
    refine' Finset.eq_empty_of_forall_notMem fun i hi => _;
    exact not_lt_of_ge ( Nat.le_of_lt_succ <| by linarith [ Fin.is_lt i, Fin.is_lt ( firstNonzero m hm ), Finset.mem_filter.mp hi, Finset.mem_filter.mp ( Finset.mem_filter.mp hi |>.1 ) ] ) ( Finset.mem_filter.mp hi |>.2 );
  convert boxFreq_last_terminal_eq m hm h_terminal hlast using 1

/-
Split an arbitrary sum over nonzero modes according to the exact packet
partition used in the paper.
-/
theorem sum_nonzeroModes_eq_paper_packets
    {d K : ℕ} {R : Type*} [AddCommMonoid R]
    (f : FourierIndex d K → R) :
    ∑ m ∈ nonzeroModes d K, f m =
      (∑ m ∈ paperTerminalModes d K, f m) +
      ∑ m ∈ paperNonterminalModes d K, f m := by
  rw [ ← Finset.sum_union ( disjoint_paperTerminal_paperNonterminal d K ), paperTerminal_union_paperNonterminal d K ]

/-
The concrete centered Fourier polynomial split according to the paper's
terminal/nonterminal packet families.
-/
theorem WpProduct_sub_Ad_paper_packet_split (eta : ℝ) (heta0 : 0 < eta)
    (heta1 : eta ≤ 1 / 100) (p d K n : ℕ) :
    WpProduct eta p d K n - (StripMinorant.Ad eta d : ℂ) =
      (∑ m ∈ paperTerminalModes d K,
        boxCoeff eta d K m * expChar ((n : ℝ) * boxFreq p d K m)) +
      ∑ m ∈ paperNonterminalModes d K,
        boxCoeff eta d K m * expChar ((n : ℝ) * boxFreq p d K m) := by
  rw [Erdos731.WpProduct_sub_Ad eta heta0 heta1 p d K n]
  exact Erdos731.sum_nonzeroModes_eq_paper_packets _

end Erdos731
end
