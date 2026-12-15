import Conjectures.Goldbach.FfsumGap.GapSplice

/- Fixed depth sums in characteristic two. Adapted from Changlong Du,
OurGoldbachProofs/char2-twin-primes-goldbach 2e6d1e78, Part64.
Source mapping and MIT and Apache notices accompany the main file. -/


/- Source Part64PrimeReduction -/
namespace SuperPolyChar2.Gap
variable [Lag]

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part46f Part46h1 Part63.MovingPrimePower
open scoped Classical

noncomputable section

variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
theorem short_add_mem {n : ℕ} (hn : 0 < n) {H Q : K[X]}
    (hm : H.Monic) (hd : H.natDegree = n)
    (hQ : Q ∈ monics K (n-gapN)) : Q + H ∈ monics K n := by
  obtain ⟨hq, hqd⟩ := mem_monic_layer.mp hQ
  have hlt : Q.degree < H.degree := by
    rw [degree_eq_natDegree hq.ne_zero, degree_eq_natDegree hm.ne_zero, hqd, hd]
    exact_mod_cast (Nat.sub_lt hn gap_pos)
  rw [add_comm]
  exact mem_monic_layer.mpr
    ⟨hm.add_of_left hlt, (natDegree_add_eq_left_of_degree_lt hlt).trans hd⟩

set_option maxHeartbeats 4000000 in
omit [Fintype K] in
theorem gate_of_unequal_primes {n : ℕ} (hn : 0 < n) {Q H : K[X]}
    (qm : Q.Monic) (qd : Q.natDegree = n-gapN) (qi : Irreducible Q)
    (pm : (Q + H).Monic) (pd : (Q + H).natDegree = n)
    (pi : Irreducible (Q + H)) : IsCoprime H Q := by
  apply IsCoprime.symm
  apply qi.coprime_iff_not_dvd.mpr
  intro hdiv
  have e := eq_of_monic_of_associated qm pm (qi.associated_of_dvd pi (dvd_add dvd_rfl hdiv))
  have hne : n-gapN ≠ n := (Nat.sub_lt hn gap_pos).ne
  exact hne (qd.symm.trans ((congrArg natDegree e).trans pd))

set_option maxHeartbeats 4000000 in
theorem primeMass_sum_eq_count {n : ℕ} (hn : 0 < n) {H : K[X]}
    (hm : H.Monic) (hd : H.natDegree = n) :
    (∑ Q ∈ monics K (n-gapN),
        if IsCoprime H Q then primeMass (n-gapN) Q * primeMass n (Q + H) else 0) =
      (n : ℝ) * ((n-gapN : ℕ) : ℝ) * SuperPolyChar2.Gap.count n H := by
  calc
    _ = ∑ _Q ∈ shortPrimePairs n H, (n : ℝ) * ((n-gapN : ℕ) : ℝ) := by
      rw [shortPrimePairs, sum_filter]
      apply sum_congr rfl
      intro Q hQ
      have hP := short_add_mem hn hm hd hQ
      by_cases hq : Irreducible Q <;> by_cases hp : Irreducible (Q + H)
      · obtain ⟨qm, qd⟩ := mem_monic_layer.mp hQ
        obtain ⟨pm, pd⟩ := mem_monic_layer.mp hP
        simp [primeMass, gate_of_unequal_primes hn qm qd hq pm pd hp, hq, hp, hP, mul_comm]
      · simp [primeMass, hq, hp]
      · simp [primeMass, hq, hp]
      · simp [primeMass, hq, hp]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, SuperPolyChar2.Gap.count, mul_comm]

end
end SuperPolyChar2.Gap


/- Source Part64PowerTail -/
namespace SuperPolyChar2.Gap
variable [Lag]

open Polynomial Finset Filter GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part46f Part46h1 Part63.MovingPrimePower Part53AdditiveVaughanArithmetic
open scoped Classical Topology

noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem weighted_power_row {r : ℕ} (hr : 0 < r) {C : ℝ} (hC : 0 < C)
    (w : K[X] → ℝ) (hw : ∀ F, |w F| ≤ C) :
    |(∑ F ∈ monics K r, Lambda F * w F) -
      ∑ F ∈ monics K r, primeMass r F * w F| ≤
      C * ((r : ℝ) * (Real.sqrt (qK K)) ^ r) := by
  let phase : K[X] → ℝ := fun F => w F / C
  have hp (F : K[X]) : |phase F| ≤ 1 := by
    dsimp only [phase]
    rw [abs_div, abs_of_pos hC, div_le_iff₀ hC, one_mul]
    exact hw F
  have h := Part63.GenericPowerTail.additive_proper_prime_power_error phase hp hr
  have e₁ : C * (∑ F ∈ monics K r, (mangoldt F : ℝ) * phase F) =
      ∑ F ∈ monics K r, Lambda F * w F := by
    rw [mul_sum]
    apply sum_congr rfl
    intro F _
    simp only [phase, Lambda]
    field_simp
  have e₂ : C * ((r : ℝ) * ∑ P ∈ monicIrredFinsetK K r, phase P) =
      ∑ F ∈ monics K r, primeMass r F * w F := by
    have e : (monics K r).filter Irreducible = monicIrredFinsetK K r := rfl
    rw [← e, sum_filter, mul_sum, mul_sum]
    apply sum_congr rfl
    intro F _
    by_cases hi : Irreducible F
    · simp only [primeMass, ite_eq_left hi, phase]
      field_simp
    · simp [primeMass, hi]
  rw [← e₁, ← e₂, ← mul_sub, abs_mul, abs_of_pos hC]
  exact mul_le_mul_of_nonneg_left h hC.le

set_option maxHeartbeats 4000000 in
def mixedMangoldt (n : ℕ) (H : K[X]) : ℝ :=
  ∑ Q ∈ monics K (n-gapN), if IsCoprime H Q then Lambda Q * Lambda (Q + H) else 0

set_option maxHeartbeats 4000000 in
theorem forward_gap {n : ℕ} (hn : gapN < n) {H : K[X]} (ha : Gap.Admissible n H) :
    |mixedMangoldt n H -
      ∑ Q ∈ monics K (n-gapN), if IsCoprime H Q then
        primeMass (n-gapN) Q * Lambda (Q+H) else 0| ≤
      (n:ℝ) * (((n-gapN:ℕ):ℝ) * (Real.sqrt (qK K)) ^ (n-gapN)) := by
  let w : K[X] → ℝ := fun Q =>
    if Q ∈ monics K (n-gapN) ∧ IsCoprime H Q then Lambda (Q+H) else 0
  have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hw (Q : K[X]) : |w Q| ≤ n := by
    unfold w
    split
    · rename_i h
      exact Lambda_bound (by omega) (short_add_mem (by omega) ha.1 ha.2.1 h.1)
    · simp [hnp.le]
  have eq (A : K[X] → ℝ) :
      (∑ Q ∈ monics K (n-gapN), A Q * w Q) =
        ∑ Q ∈ monics K (n-gapN), if IsCoprime H Q then A Q * Lambda (Q+H) else 0 := by
    apply sum_congr rfl
    intro Q hQ
    by_cases hJ : IsCoprime H Q <;> simp [w, hJ, hQ]
  have h := weighted_power_row (r := n-gapN) (by omega) hnp w hw
  rw [eq, eq] at h
  exact h

end
end SuperPolyChar2.Gap


/- Source Part64PowerTailEnd -/
namespace SuperPolyChar2.Gap
variable [Lag]

open Polynomial Finset Filter GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part46f Part63.MovingPrimePower
open scoped Classical Topology

noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
private theorem reflect_filter_sum {n : ℕ} (hn : 0 < n) {H : K[X]}
    (hm : H.Monic) (hd : H.natDegree = n) (f : K[X] → ℝ) :
    (∑ Q ∈ monics K (n-gapN), f (Q+H)) =
      ∑ G ∈ (monics K n).filter (fun G => G+H ∈ monics K (n-gapN)), f G := by
  have inv (Q : K[X]) : Q+H+H = Q := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  refine sum_bij' (fun Q _ => Q+H) (fun G _ => G+H) ?_ ?_
    (fun Q _ => inv Q) (fun G _ => inv G) (fun _ _ => rfl)
  · intro Q hQ
    exact Finset.mem_filter.mpr ⟨short_add_mem hn hm hd hQ, by rwa [inv]⟩
  · intro G hG
    exact (Finset.mem_filter.mp hG).2

set_option maxHeartbeats 4000000 in
theorem reverse_gap {n : ℕ} (hn : gapN < n) {H : K[X]} (ha : Admissible n H) :
    |(∑ Q ∈ monics K (n-gapN), if IsCoprime H Q then
      primeMass (n-gapN) Q * Lambda (Q+H) else 0) -
      ∑ Q ∈ monics K (n-gapN), if IsCoprime H Q then
        primeMass (n-gapN) Q * primeMass n (Q+H) else 0| ≤
      (((n-gapN:ℕ):ℝ) * (n:ℝ)) * (Real.sqrt (qK K)) ^ n := by
  let w : K[X] → ℝ := fun G =>
    if G + H ∈ monics K (n-gapN) ∧ IsCoprime H (G+H) then primeMass (n-gapN) (G+H) else 0
  have hnp : (0:ℝ) < ((n-gapN:ℕ):ℝ) := by exact_mod_cast (show 0 < n-gapN by omega)
  have hw (G : K[X]) : |w G| ≤ ((n-gapN:ℕ):ℝ) := by
    unfold w primeMass
    split
    · split <;> simp
    · simp
  have inv (P : K[X]) : P+H+H=P := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have eq (A : K[X] → ℝ) :
      (∑ G ∈ monics K n, A G * w G) =
        ∑ Q ∈ monics K (n-gapN), if IsCoprime H Q then primeMass (n-gapN) Q * A (Q+H) else 0 := by
    let f : K[X] → ℝ := fun G => if IsCoprime H (G+H) then primeMass (n-gapN) (G+H) * A G else 0
    calc
      _ = ∑ G ∈ (monics K n).filter (fun G => G+H ∈ monics K (n-gapN)), f G := by
        rw [sum_filter]
        apply sum_congr rfl
        intro G _
        by_cases hm : G+H ∈ monics K (n-gapN) <;>
          by_cases hj : IsCoprime H (G+H) <;> simp [w, f, hm, hj, mul_comm]
      _ = ∑ Q ∈ monics K (n-gapN), f (Q+H) := (reflect_filter_sum (by omega) ha.1 ha.2.1 f).symm
      _ = _ := by
        apply sum_congr rfl
        intro Q _
        simp only [f, inv]
  have h := weighted_power_row (r := n) (by omega) hnp w hw
  rw [eq, eq, ← mul_assoc] at h
  exact h

set_option maxHeartbeats 4000000 in
theorem mixed_power_error {n : ℕ} (hn : gapN < n) {H : K[X]} (ha : Admissible n H) :
    |mixedMangoldt n H - (n : ℝ) * ((n-gapN:ℕ):ℝ) * Gap.count n H| ≤
      2 * ((n : ℝ)^2 * (Real.sqrt (qK K))^n) := by
  have F := forward_gap hn ha
  have R := reverse_gap hn ha
  rw [primeMass_sum_eq_count (by omega) ha.1 ha.2.1] at R
  have scale1 : (1:ℝ) ≤ Real.sqrt (qK K) := Real.one_le_sqrt.mpr
    (by linarith [qK_cast_ge_two (K:=K)])
  have hd : ((n-gapN:ℕ):ℝ) ≤ n := by exact_mod_cast (Nat.sub_le n gapN)
  have hp := pow_le_pow_right₀ scale1 (Nat.sub_le n gapN)
  apply (abs_sub_le _ _ _).trans ((add_le_add F R).trans ?_)
  rw [pow_two, two_mul]
  simp only [mul_assoc]
  gcongr

end
end SuperPolyChar2.Gap


/- Source Part64AssemblyAlgebra -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Part63 Part63.S94Splice Part46f Part46h1
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance AssemblyAlgebrafintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

set_option maxHeartbeats 4000000 in
def compactCorrelation (x : ℝ) (n : ℕ) (H : K[X]) : ℝ :=
  movingGatedBracket (n-gapN) H
    (movingSmoothWeight (n-gapN) (s86SmoothDegreeWeight x (n-gapN)))
    (movingSmoothWeight n (s86SmoothDegreeWeight x n))

set_option maxHeartbeats 4000000 in
theorem compactCorrelation_channels (x : ℝ) {n : ℕ} (hn : gapN < n) {H : K[X]}
    (hm : H.Monic) (hd : H.natDegree=n) :
    let N := n-gapN
    let D₀ := movingSmoothDivisor (K:=K) N (s86SmoothDegreeWeight x N)
    let D₁ := movingSmoothDivisor (K:=K) n (s86SmoothDegreeWeight x n)
    let G₀ := movingSmoothCofactor (K:=K) N (s86SmoothDegreeWeight x N)
    let G₁ := movingSmoothCofactor (K:=K) n (s86SmoothDegreeWeight x n)
    let C₀ := movingSmoothDivisor (K:=K) N (hWeight x N)
    let C₁ := movingSmoothDivisor (K:=K) n (hWeight x n)
    let B := movingGatedBracket N H
    compactCorrelation x n H =
      B D₀ movingLambda + B movingLambda D₁ - B D₀ D₁ - B C₀ D₁ - B D₀ C₁ + B G₀ G₁ := by
  dsimp only
  unfold compactCorrelation movingGatedBracket
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro Q _
  by_cases hq : IsCoprime H Q.val
  · simp only [ite_eq_left hq]
    have hQ : Q.val ∈ monics K (n-gapN) := mem_monic_layer.mpr Q.property
    have hP := short_add_mem (by omega) hm hd hQ
    have a := movingSmoothWeight_complement (by omega : 0<n-gapN) hQ (s86SmoothDegreeWeight x (n-gapN))
    have b := movingSmoothWeight_complement (by omega : 0<n) hP (s86SmoothDegreeWeight x n)
    rw [movingSmoothWeight_eq_sub, actual_divisor_collar x (by omega) hQ] at a
    rw [movingSmoothWeight_eq_sub, actual_divisor_collar x (by omega) hP] at b
    rw [a,b,movingSmoothWeight_eq_sub,movingSmoothWeight_eq_sub]
    ring
  · simp [hq]
end
end SuperPolyChar2.Gap


/- Source Part64AssemblyShell -/
namespace SuperPolyChar2.Gap
variable [Lag]

open Polynomial Finset Filter Part63 Part63.S94Splice Part63.S86CaseTwo Part46f Part46h1
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section
noncomputable local instance AssemblyShellfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
def divisorPair (x : ℝ) (n : ℕ) (H : K[X]) (a b : DivisorWeightKind) : ℝ :=
  movingGatedBracket (n-gapN) H (movingSmoothDivisor (n-gapN) (divisorWeight a x (n-gapN)))
    (movingSmoothDivisor n (divisorWeight b x n))

set_option maxHeartbeats 4000000 in
def unequalDivisorShell (x : ℝ) (n : ℕ) (H : K[X]) : ℝ :=
  divisorPair x n H .collar .fixed + divisorPair x n H .collar .rem -
  divisorPair x n H .collar .rev + divisorPair x n H .fixed .collar +
  divisorPair x n H .rem .collar - divisorPair x n H .rev .collar +
  divisorPair x n H .collar .collar

set_option maxHeartbeats 4000000 in
def criticalLeft (x : ℝ) (n : ℕ) (H : K[X]) : ℝ :=
  movingGatedBracket (n-gapN) H (movingSmoothCollar (n-gapN) (s86SmoothDegreeWeight x (n-gapN)))
    (fixedGammaUnnormalized n)

set_option maxHeartbeats 4000000 in
def criticalRight (x : ℝ) (n : ℕ) (H : K[X]) : ℝ :=
  movingGatedBracket (n-gapN) H (fixedGammaUnnormalized (n-gapN))
    (movingSmoothCollar n (s86SmoothDegreeWeight x n))

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
private theorem mixedMangoldt_eq (n : ℕ) (H : K[X]) :
    mixedMangoldt n H = movingGatedBracket (n-gapN) H movingLambda movingLambda := by
  rw [mixedMangoldt, movingGatedBracket, monics,
    sum_image Subtype.val_injective.injOn]
  rfl

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
theorem unequal_exact_gap (x : ℝ) {n : ℕ} (hn : gapN < n) {H : K[X]} (ha : Admissible n H) :
    mixedMangoldt n H - compactCorrelation x n H =
      - criticalLeft x n H - criticalRight x n H + unequalDivisorShell x n H := by
  rw [mixedMangoldt_eq]
  unfold compactCorrelation criticalLeft criticalRight unequalDivisorShell divisorPair movingGatedBracket
  simp only [← sum_add_distrib, ← sum_sub_distrib, ← sum_neg_distrib, divisorWeight]
  apply sum_congr rfl
  intro Q _
  have hQ : Q.val ∈ monics K (n-gapN) := mem_monic_layer.mpr Q.property
  have hP := short_add_mem (by omega) ha.1 ha.2.1 hQ
  by_cases hq : IsCoprime H Q.val
  · simp only [ite_eq_left hq]
    have w₀ := movingSmoothWeight_complement (by omega : 0<n-gapN) hQ (s86SmoothDegreeWeight x (n-gapN))
    have w₁ := movingSmoothWeight_complement (by omega : 0<n) hP (s86SmoothDegreeWeight x n)
    rw [w₀, w₁, fixed_low_splice, fixed_low_splice]
    rw [← actual_fixedGamma (n-gapN) (by omega) hQ, ← actual_fixedGamma n (by omega) hP]
    rw [cofactor_eq_divisor_reverse (n-gapN) (uWeight x (n-gapN)) Q.val, cofactor_eq_divisor_reverse n (uWeight x n) (Q.val + H)]
    rw [actual_divisor_collar x (by omega) hQ, actual_divisor_collar x (by omega) hP]
    ring
  · simp [hq]

end
end SuperPolyChar2.Gap


/- Source Part64AssemblyLimit -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter Part63 Part63.S94Splice Part46f
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section
noncomputable local instance AssemblyLimitfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
def CompactLimit (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ, 20000 < x → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H →
      dist (compactCorrelation x n H / scale n H) 1 < ε

set_option maxHeartbeats 4000000 in
def MixedOneLimit (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ, 20000 < x → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H →
      dist (movingGatedBracket (n-gapN) H
        (movingSmoothDivisor (n-gapN) (s86SmoothDegreeWeight x (n-gapN))) movingLambda /
        scale n H) 1 < ε

set_option maxHeartbeats 4000000 in
def MixedTwoLimit (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ, 20000 < x → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H →
      dist (movingGatedBracket (n-gapN) H movingLambda
        (movingSmoothDivisor n (s86SmoothDegreeWeight x n)) / scale n H) 1 < ε

set_option maxHeartbeats 4000000 in
def CofactorLimit (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ x : ℝ, 20000 < x → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H →
      |movingGatedBracket (n-gapN) H
        (movingSmoothCofactor (n-gapN) (s86SmoothDegreeWeight x (n-gapN)))
        (movingSmoothCofactor n (s86SmoothDegreeWeight x n))| / scale n H < ε

set_option maxHeartbeats 4000000 in
def CollarComparison (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 20000 < x → ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H →
    dist (mixedMangoldt n H / scale n H) (compactCorrelation x n H / scale n H) ≤
      C * smoothCollarRate x

set_option maxHeartbeats 4000000 in
theorem goldbach_scale_pos {n : ℕ} {H : K[X]} (ha : Admissible n H) : 0 < scale n H :=
  mul_pos (pow_pos (qK_cast_pos (K:=K)) _)
    ((show (0:ℝ) < 1/9 by norm_num).trans_le (movingSingular_ge_ninth ha.2.2))

set_option maxHeartbeats 4000000 in
private theorem sub_abs_le (x y : ℝ) : |x-y| ≤ |x|+|y| := by
  simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le x 0 y

set_option maxHeartbeats 4000000 in
theorem compact_limit_of_channels (L : MixedOneLimit K) (R : MixedTwoLimit K)
    (B : CofactorLimit K) : CompactLimit K := by
  intro x hx ε he
  have hp : 0 < ε/7 := by positivity
  filter_upwards [L x hx _ hp, R x hx _ hp, B x hx _ hp,
    unequal_ch1 (K:=K) x hx _ hp, unequal_collar_left (K:=K) .low x hx _ hp,
    unequal_collar_right (K:=K) .low x hx _ hp, eventually_gt_atTop gapN]
    with n hL hR hB h1 hC₀ hC₁ hn
  intro H ha
  let S := scale n H
  let br := movingGatedBracket (n-gapN) H
  let D₀ := movingSmoothDivisor (K:=K) (n-gapN) (s86SmoothDegreeWeight x (n-gapN))
  let D₁ := movingSmoothDivisor (K:=K) n (s86SmoothDegreeWeight x n)
  let G₀ := movingSmoothCofactor (K:=K) (n-gapN) (s86SmoothDegreeWeight x (n-gapN))
  let G₁ := movingSmoothCofactor (K:=K) n (s86SmoothDegreeWeight x n)
  let C₀ := movingSmoothDivisor (K:=K) (n-gapN) (hWeight x (n-gapN))
  let C₁ := movingSmoothDivisor (K:=K) n (hWeight x n)
  let a := br D₀ movingLambda / S - 1
  let b := br movingLambda D₁ / S - 1
  let c := br D₀ D₁ / S - 1
  let d := br C₀ D₁ / S
  let e := br D₀ C₁ / S
  let f := br G₀ G₁ / S
  have ea : |a| < ε/7 := by simpa only [Real.dist_eq] using hL H ha
  have eb : |b| < ε/7 := by simpa only [Real.dist_eq] using hR H ha
  have ec : |c| < ε/7 := by simpa only [Real.dist_eq, divisorWeight] using h1 H ha
  have ed : |d| < ε/7 := by simpa only [Real.dist_eq, sub_zero, divisorWeight] using hC₀ H ha
  have ee : |e| < ε/7 := by simpa only [Real.dist_eq, sub_zero, divisorWeight] using hC₁ H ha
  have ef : |f| < ε/7 := by
    unfold f S
    rw [abs_div,abs_of_pos (goldbach_scale_pos ha)]
    exact hB H ha
  have id : compactCorrelation x n H / S - 1 = a+b-c-d-e+f := by
    rw [compactCorrelation_channels x hn ha.1 ha.2.1]
    dsimp only [S,br,D₀,D₁,G₀,G₁,C₀,C₁,a,b,c,d,e,f]
    ring
  change dist (compactCorrelation x n H / S) 1 < ε
  rw [Real.dist_eq,id]
  have hab := abs_add_le a b
  have habc := sub_abs_le (a+b) c
  have habcd := sub_abs_le (a+b-c) d
  have habcde := sub_abs_le (a+b-c-d) e
  have habcdef := abs_add_le (a+b-c-d-e) f
  linarith only [ea,eb,ec,ed,ee,ef,hab,habc,habcd,habcde,habcdef,he]

set_option maxHeartbeats 4000000 in
theorem uniform_limit_of_mangoldt
    (h : ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      ∀ H : K[X], Admissible n H → dist (mixedMangoldt n H / scale n H) 1 < ε) :
    UniformLimit K := by
  intro ε he
  have hq : (0:ℝ) < qK K := qK_cast_pos (K:=K)
  have half : 0 < ε/2 := by positivity
  have ht := (Part63.MovingPrimePower.power_bound_tendsto (K:=K)).const_mul ((qK K : ℝ)^gapN)
  rw [mul_zero] at ht
  have hsmall := ht.eventually (gt_mem_nhds (show 0 < ε/18 by positivity))
  filter_upwards [h (ε/2) half, hsmall, eventually_gt_atTop gapN]
    with n hm hs hn
  intro H ha
  let E : ℝ := 2 * ((n:ℝ)^2 * (Real.sqrt (qK K))^n)
  have eq : (qK K : ℝ)^n = (qK K : ℝ)^(n-gapN) * (qK K:ℝ)^gapN := by
    conv_lhs => rw [show n = n-gapN+gapN by omega, pow_add]
  have qr (y : ℝ) : (qK K : ℝ)^gapN * (y / (qK K : ℝ)^n) = y / (qK K : ℝ)^(n-gapN) := by
    rw [eq]
    field_simp
  have hs' : E / (qK K : ℝ)^(n-gapN) < ε/18 := by
    change (qK K : ℝ)^gapN * (E / (qK K : ℝ)^n) < ε/18 at hs
    rwa [qr] at hs
  have s : 0 < Part63.movingSingular H :=
    ((show (0:ℝ) < 1/9 by norm_num).trans_le (movingSingular_ge_ninth ha.2.2))
  have es : E / scale n H < ε/2 := by
    rw [scale, ← div_div, div_lt_iff₀ s]
    apply hs'.trans_le
    calc
      ε/18 = (ε/2) * (1/9) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (movingSingular_ge_ninth ha.2.2) half.le
  have hdiff :
      dist (mixedMangoldt n H / scale n H)
        ((n:ℝ)*((n-gapN:ℕ):ℝ)*Gap.count n H/scale n H) < ε/2 := by
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (goldbach_scale_pos ha)]
    exact (div_le_div_of_nonneg_right (mixed_power_error hn ha) (goldbach_scale_pos ha).le).trans_lt es
  have htri := dist_triangle ((n:ℝ)*((n-gapN:ℕ):ℝ)*Gap.count n H/scale n H)
    (mixedMangoldt n H / scale n H) 1
  rw [dist_comm _ (mixedMangoldt n H / scale n H)] at htri
  linarith only [htri,hdiff,hm H ha]

set_option maxHeartbeats 4000000 in
theorem uniform_limit_of_actual_channels (L : MixedOneLimit K) (R : MixedTwoLimit K)
    (B : CofactorLimit K) (A : CollarComparison K) : UniformLimit K := by
  obtain ⟨C,hC⟩ := A
  exact uniform_limit_of_mangoldt
    (uniform_from_smooth_compact_collar (C:=C) (compact_limit_of_channels L R B) hC)

end
end SuperPolyChar2.Gap


/- Source Part64AssemblyCollar -/
namespace SuperPolyChar2.Gap
variable [Lag]

open Polynomial Filter Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
def CriticalCollarBound (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 20000 < x → ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H →
    |criticalLeft x n H| / scale n H + |criticalRight x n H| / scale n H ≤ C * smoothCollarRate x

set_option maxHeartbeats 4000000 in
private theorem subnorm (a b : ℝ) : |a-b| ≤ |a|+|b| := by
  simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le a 0 b

set_option maxHeartbeats 4000000 in
theorem unequal_shell_limit (x : ℝ) (hx : 20000 < x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H →
      |unequalDivisorShell x n H / scale n H| < ε := by
  have hp : 0 < ε/8 := by positivity
  filter_upwards [
    unequal_collar_left (K:=K) .fixed x hx _ hp, unequal_collar_left (K:=K) .rem x hx _ hp,
    unequal_collar_left (K:=K) .rev x hx _ hp, unequal_collar_right (K:=K) .fixed x hx _ hp,
    unequal_collar_right (K:=K) .rem x hx _ hp, unequal_collar_right (K:=K) .rev x hx _ hp,
    unequal_collar_left (K:=K) .collar x hx _ hp]
    with n h₁ h₂ h₃ h₄ h₅ h₆ h₇
  intro H ha
  let s := scale n H
  let a := divisorPair x n H .collar .fixed / s
  let b := divisorPair x n H .collar .rem / s
  let c := divisorPair x n H .collar .rev / s
  let d := divisorPair x n H .fixed .collar / s
  let e := divisorPair x n H .rem .collar / s
  let f := divisorPair x n H .rev .collar / s
  let g := divisorPair x n H .collar .collar / s
  have ea : |a| < ε/8 := by simpa only [a,s,divisorPair,Real.dist_eq,sub_zero] using h₁ H ha
  have eb : |b| < ε/8 := by simpa only [b,s,divisorPair,Real.dist_eq,sub_zero] using h₂ H ha
  have ec : |c| < ε/8 := by simpa only [c,s,divisorPair,Real.dist_eq,sub_zero] using h₃ H ha
  have ed : |d| < ε/8 := by simpa only [d,s,divisorPair,Real.dist_eq,sub_zero] using h₄ H ha
  have ee : |e| < ε/8 := by simpa only [e,s,divisorPair,Real.dist_eq,sub_zero] using h₅ H ha
  have ef : |f| < ε/8 := by simpa only [f,s,divisorPair,Real.dist_eq,sub_zero] using h₆ H ha
  have eg : |g| < ε/8 := by simpa only [g,s,divisorPair,Real.dist_eq,sub_zero] using h₇ H ha
  have hi : unequalDivisorShell x n H / s = a+b-c+d+e-f+g := by
    simp only [unequalDivisorShell,a,b,c,d,e,f,g,add_div,sub_div]
  change |unequalDivisorShell x n H / s| < ε
  rw [hi]
  have h₁ := abs_add_le a b
  have h₂ := subnorm (a+b) c
  have h₃ := abs_add_le (a+b-c) d
  have h₄ := abs_add_le (a+b-c+d) e
  have h₅ := subnorm (a+b-c+d+e) f
  have h₆ := abs_add_le (a+b-c+d+e-f) g
  linarith only [ea,eb,ec,ed,ee,ef,eg,h₁,h₂,h₃,h₄,h₅,h₆,he]

set_option maxHeartbeats 4000000 in
theorem collar_comparison_of_bound (hc : CriticalCollarBound K) : CollarComparison K := by
  obtain ⟨C,hC⟩ := hc
  refine ⟨C+1, fun x hx => ?_⟩
  have hpos : 0 < smoothCollarRate x :=
    div_pos (Real.log_pos ((show (1:ℝ) ≤ 20000 by norm_num).trans_lt hx))
      (Real.rpow_pos_of_pos ((show (0:ℝ) ≤ 20000 by norm_num).trans_lt hx) _)
  filter_upwards [hC x hx, unequal_shell_limit (K:=K) x hx hpos, eventually_gt_atTop gapN]
    with n hc' hs hn
  intro H ha
  have hq := goldbach_scale_pos ha
  rw [Real.dist_eq, ← sub_div, unequal_exact_gap x hn ha, add_div, sub_div, neg_div]
  calc
    _ ≤ |- (criticalLeft x n H / scale n H) - criticalRight x n H / scale n H| +
        |unequalDivisorShell x n H / scale n H| := abs_add_le _ _
    _ ≤ |criticalLeft x n H| / scale n H +
        |criticalRight x n H| / scale n H + |unequalDivisorShell x n H / scale n H| := by
      have u := subnorm (-(criticalLeft x n H / scale n H)) (criticalRight x n H / scale n H)
      rw [abs_neg, abs_div, abs_div, abs_of_pos hq] at u
      exact add_le_add_left u _
    _ ≤ (C+1) * smoothCollarRate x := by
      rw [add_mul,one_mul]
      exact add_le_add (hc' H ha) (hs H ha).le

end
end SuperPolyChar2.Gap


/- Source Part64ExistenceProjection -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Filter GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology

set_option maxHeartbeats 4000000 in
theorem eventually_witnesses_of_uniformLimit {K : Type*}
    [Field K] [Fintype K] [CharP K 2] (u : UniformLimit K) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ H : K[X], Admissible n H →
      ∃ P Q : K[X], P.Monic ∧ Q.Monic ∧ Irreducible P ∧ Irreducible Q ∧
        P.natDegree = n ∧ Q.natDegree = n-gapN ∧ H = P + Q := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (u 1 (by norm_num))
  refine ⟨max N 2, le_max_right _ _, fun n hn H ha => ?_⟩
  refine witnesses_of_count_pos (Nat.pos_of_ne_zero ?_)
  intro hz
  have h := hN n ((le_max_left _ _).trans hn) H ha
  simp [hz, Real.dist_eq] at h

end SuperPolyChar2.Gap
