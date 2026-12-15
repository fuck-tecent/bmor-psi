import Conjectures.Goldbach.FfsumGap.GapCorner

/- Fixed depth sums in characteristic two. Adapted from Changlong Du,
OurGoldbachProofs/char2-twin-primes-goldbach 2e6d1e78, Part64.
Source mapping and MIT and Apache notices accompany the main file. -/


/- Source Part64Definitions -/
namespace SuperPolyChar2.Gap
variable [Lag]

open Polynomial Filter GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology

noncomputable section

variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
def Admissible (n : ℕ) (H : K[X]) : Prop :=
  H.Monic ∧ H.natDegree = n ∧ (qK K = 2 → (X * (X + 1) : K[X]) ∣ H)

set_option maxHeartbeats 4000000 in
def shortPrimePairs (n : ℕ) (H : K[X]) : Finset K[X] :=
  (Part46f.monics K (n-gapN)).filter
    fun Q => Irreducible Q ∧ Q + H ∈ Part46f.monics K n ∧ Irreducible (Q + H)

set_option maxHeartbeats 4000000 in
def count (n : ℕ) (H : K[X]) : ℕ := (shortPrimePairs n H).card

set_option maxHeartbeats 4000000 in
def scale [CharP K 2] (n : ℕ) (H : K[X]) : ℝ :=
  (qK K : ℝ) ^ (n-gapN) * Part63.movingSingular H

set_option maxHeartbeats 4000000 in
def UniformLimit (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ H : K[X], Admissible n H →
      dist ((n : ℝ) * ((n-gapN : ℕ) : ℝ) * count n H / scale n H) 1 < ε

set_option maxHeartbeats 4000000 in
theorem witnesses_of_count_pos [CharP K 2] {n : ℕ} {H : K[X]}
    (hc : 0 < count n H) :
    ∃ P Q : K[X], P.Monic ∧ Q.Monic ∧ Irreducible P ∧ Irreducible Q ∧
      P.natDegree = n ∧ Q.natDegree = n-gapN ∧ H = P + Q := by
  obtain ⟨Q, hQ⟩ := Finset.card_pos.mp hc
  unfold shortPrimePairs at hQ
  obtain ⟨hQm, hQi, hPm, hPi⟩ := Finset.mem_filter.mp hQ
  obtain ⟨hQmo, hQd⟩ := Part46h1.mem_monic_layer.mp hQm
  obtain ⟨hPmo, hPd⟩ := Part46h1.mem_monic_layer.mp hPm
  refine ⟨Q + H, Q, hPmo, hQmo, hPi, hQi, hPd, hQd, ?_⟩
  rw [add_comm Q H, add_assoc, CharTwo.add_self_eq_zero, add_zero]

end
end SuperPolyChar2.Gap


/- Source Part64CollarPair -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2CS
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S94Ch3 SuperPolyChar2.Part63.S94Splice
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance CollarPairfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

set_option maxHeartbeats 4000000 in
def clip (k : ℕ) (w : ℕ→ℝ) (i : ℕ) : ℝ := if i≤k then w i else 0

set_option maxHeartbeats 4000000 in
theorem clip_companion {k n : ℕ} (kn : k≤n) {w : ℕ→ℝ}
    (hw : Companion k w) : Companion n (clip k w) := by
  refine ⟨ite_eq_right (show ¬ n+1≤k by omega),fun d => ?_⟩
  rw [clip]
  split
  · have kℝ : (k:ℝ)≤n := by exact_mod_cast kn
    exact (hw.2 d).trans (by linarith only [kℝ])
  · rw [abs_zero]
    positivity

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
theorem clip_divisor {k n : ℕ} (kn : k≤n) (w : ℕ→ℝ) (F : K[X]) :
    movingSmoothDivisor n (clip k w) F = movingSmoothDivisor k w F := by
  unfold movingSmoothDivisor
  simp only [clip,ite_mul,zero_mul,←sum_filter]
  rw [show (range (n+1)).filter (fun i => i≤k) = range (k+1) from by
    ext i
    simp only [mem_filter,mem_range]; omega]

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
theorem bracket_right_linear {I : Type*} (m : ℕ) (H : K[X]) (S : Finset I) (w : I→ℝ)
    (A : K[X]→ℝ) (B : I→K[X]→ℝ) :
    movingGatedBracket m H A (fun F => ∑ i∈S,w i*B i F) =
      ∑ i∈S,w i*movingGatedBracket m H A (B i) := by
  unfold movingGatedBracket
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro F _
  by_cases hf : IsCoprime H F.val
  · simp only [hf,ite_true]
    exact sum_congr rfl (fun i _ => by ring)
  · simp only [hf,ite_false,mul_zero,sum_const_zero]

omit [CharP K 2] in

theorem unequal_row_expansion (n : ℕ) (H : K[X]) (w v : ℕ→ℝ) :
    movingGatedBracket (n-gapN) H (movingSmoothDivisor n w) (movingSmoothDivisor n v) =
      ∑ p∈fullBox n,w p.1*v p.2*rowCell (n-gapN) H p.1 p.2 := by
  unfold movingSmoothDivisor fullBox rowCell
  rw [movingGatedBracket_linear_left,sum_product]
  apply sum_congr rfl
  intro i _
  rw [bracket_right_linear]
  simp only [mul_sum,mul_assoc]

set_option maxHeartbeats 4000000 in
def PairSupport (n : ℕ) (w v : ℕ→ℝ) : Prop :=
  ∀ i j : ℕ, i≤n → j≤n → w i≠0 → v j≠0 →
    i+j+n/2500 ≤ n-gapN ∨
      (499*n ≤ 1000*i ∧ 1000*i ≤ 501*n ∧ 499*n ≤ 1000*j ∧ 1000*j ≤ 501*n)

set_option maxHeartbeats 4000000 in
theorem corner_to_mul {n d : ℕ} (hn : 0<n) (hc : InCorner n d) :
    499*n ≤ 1000*d ∧ 1000*d ≤ 501*n := by
  have nr : 0<(n:ℝ) := by exact_mod_cast hn
  have L := (le_div_iff₀ nr).mp hc.1
  have U := (div_le_iff₀ nr).mp hc.2
  constructor
  · exact_mod_cast (show (499:ℝ)*n≤1000*d by linarith only [L])
  · exact_mod_cast (show (1000:ℝ)*d≤501*n by linarith only [U])

set_option maxHeartbeats 4000000 in
theorem unequal_error_exp (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ H : K[X], H.Monic → H.natDegree=n → ∀ w v : ℕ→ℝ,
      Companion n w → Companion n v → PairSupport n w v →
      |movingGatedBracket (n-gapN) H (movingSmoothDivisor n w) (movingSmoothDivisor n v) /
          (qK K:ℝ)^(n-gapN)-idealWeighted n H w v| ≤ C*(n:ℝ)^4*(qK K:ℝ)^(-(7/20000:ℝ)*n) := by
  obtain ⟨C,c0,T⟩ := unequal_cell_uniform K
  refine ⟨C,c0,?_⟩
  filter_upwards [T,eventually_ge_atTop 1] with n TN N
  intro H hm hd w v hw hv supp
  let R := C*(qK K:ℝ)^(-(7/20000:ℝ)*n)
  let B := ((n:ℝ)/2)^2*R
  have B0 : 0≤B := by unfold B R; positivity
  let A := fullBox n
  have e : movingGatedBracket (n-gapN) H (movingSmoothDivisor n w) (movingSmoothDivisor n v) /
          (qK K:ℝ)^(n-gapN)-idealWeighted n H w v =
          ∑ p∈A, w p.1*v p.2*errorCell (n-gapN) H p.1 p.2 := by
    rw [unequal_row_expansion,sum_div,idealWeighted,←sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    unfold errorCell
    ring
  rw [e]
  have cardR : (A.card:ℝ)≤(2*n:ℝ)^2 := by
    have a : A.card=(n+1)^2 := by simp [A,fullBox,pow_two]
    exact_mod_cast (a.trans_le (Nat.pow_le_pow_left (by omega) 2) : A.card≤(2*n)^2)
  calc
    _ ≤ ∑ p∈A, |w p.1*v p.2*errorCell (n-gapN) H p.1 p.2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p∈A, B := by
      apply sum_le_sum
      intro p hp
      by_cases wi : w p.1=0
      · simpa only [wi,zero_mul,abs_zero] using B0
      by_cases vj : v p.2=0
      · simpa only [vj,mul_zero,zero_mul,abs_zero] using B0
      obtain ⟨I,J⟩ := mem_product.mp hp
      have Z := TN H hm hd p.1 p.2
        (supp p.1 p.2 (Nat.lt_succ_iff.mp (mem_range.mp I)) (Nat.lt_succ_iff.mp (mem_range.mp J)) wi vj)
      unfold B R
      rw [abs_mul,abs_mul,pow_two]
      exact mul_le_mul (mul_le_mul (hw.2 _) (hv.2 _) (abs_nonneg _) (by positivity)) Z
        (abs_nonneg _) (by positivity)
    _ ≤ (2*n:ℝ)^2*B := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right cardR B0
    _ = _ := by unfold B R; ring

set_option maxHeartbeats 4000000 in
private theorem pow_exp_zero {b : ℝ} (b₀ : 0<b) (r : ℕ) (C : ℝ) :
    Tendsto (fun n : ℕ => C*(n:ℝ)^r*Real.exp (-b*n)) atTop (𝓝 0) := by
  have L := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r:ℝ) b b₀).comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_apply,Real.rpow_natCast,mul_assoc,mul_zero] using L.const_mul C

set_option maxHeartbeats 4000000 in
theorem unequal_error_small (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (ε : ℝ) (e₀ : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      ∀ H : K[X], H.Monic → H.natDegree=n → ∀ w v : ℕ→ℝ,
      Companion n w → Companion n v → PairSupport n w v →
      |movingGatedBracket (n-gapN) H (movingSmoothDivisor n w) (movingSmoothDivisor n v) /
          (qK K:ℝ)^(n-gapN)-idealWeighted n H w v| < ε := by
  obtain ⟨C,_,HF⟩ := unequal_error_exp K
  let b := (7/20000:ℝ)*Real.log (qK K)
  have q₁ : 1<(qK K:ℝ) := by linarith [qK_cast_ge_two (K:=K)]
  have b₀ : 0<b := mul_pos (by norm_num) (Real.log_pos q₁)
  filter_upwards [HF,(pow_exp_zero b₀ 4 C).eventually (gt_mem_nhds e₀)] with n hn he
  intro H hm hd w v hw hv hS
  apply lt_of_le_of_lt (hn H hm hd w v hw hv hS)
  rw [Real.rpow_def_of_pos (qK_cast_pos (K:=K)),
    show Real.log (qK K)*(-(7/20000:ℝ)*n) = -b*n by unfold b; ring]
  exact he

end
end SuperPolyChar2.Gap


/- Source Part64CollarEuler -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S94Ch3 SuperPolyChar2.Part63.S94Splice
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
private theorem diff_abs {n : ℕ} {w : ℕ→ℝ} (h : Companion n w) (i : ℕ) :
    |EulerSummation.diff w i| ≤ n := by
  unfold EulerSummation.diff
  have e : |w i-w (i+1)| ≤ |w i| + |w (i+1)| := by simpa using abs_sub_le (w i) 0 (w (i+1))
  exact e.trans ((add_le_add (h.2 i) (h.2 (i+1))).trans_eq (by ring))

set_option maxHeartbeats 4000000 in
def EulerPlateau (n : ℕ) (w v : ℕ→ℝ) (t : ℝ) : Prop :=
  ∀ i j : ℕ, i+j<n/5 → EulerSummation.diff w i*EulerSummation.diff v j = t

set_option maxHeartbeats 4000000 in
theorem ideal_plateau_bound {n : ℕ} {H : K[X]} (hn : 0<n) (ha : Admissible n H)
    {w v : ℕ→ℝ} (hw : Companion n w) (hv : Companion n v) {t : ℝ} (ht : |t| ≤ 1)
    (plateau : EulerPlateau n w v t) :
    |idealWeighted n H w v - t*movingSingular H| ≤
      ((n:ℝ)^2+2)*Real.exp (ch1EulerConst K*(n:ℝ)^((1:ℝ)/4))/(ch2EulerR K)^(n/5) := by
  let R := ch2EulerR K
  let T := Real.exp (ch1EulerConst K*(n:ℝ)^((1:ℝ)/4))
  let Δ := EulerSummation.diff w
  let Θ := EulerSummation.diff v
  let A := ch1Cum H
  let S := range (n+1)
  have r1 : 1<R := ch2_eulerR_pos (K:=K)
  have r₀ : 0<R := zero_lt_one.trans r1
  rw [ideal_eq_raw ha.1.ne_zero, ch1_raw_sbp ha.1.ne_zero _ _ hw.1 hv.1]
  change |(∑ i∈S,∑ j∈S, Δ i*Θ j*A i j)-t*movingSingular H| ≤ _
  let Z := ∑ i∈S,∑ j∈S,A i j
  have eq : (∑ i∈S,∑ j∈S, Δ i*Θ j*A i j)-t*Z =
      ∑ i∈S,∑ j∈S,(Δ i*Θ j-t)*A i j := by
    unfold Z
    simp only [mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have per (i j : ℕ) :
      |(Δ i*Θ j-t)*A i j| * R^(n/5) ≤ ((n:ℝ)^2+1)*(|A i j| * R^(i+j)) := by
    by_cases hh : i+j<n/5
    · rw [show Δ i*Θ j=t from plateau i j hh,sub_self,zero_mul,abs_zero,zero_mul]
      positivity
    · rw [abs_mul,mul_assoc]
      apply mul_le_mul _ (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ r1.le (le_of_not_gt hh)) (abs_nonneg _)) (by positivity) (by positivity)
      apply (show |Δ i*Θ j-t| ≤ |Δ i*Θ j| + |t| from by
        simpa using abs_sub_le (Δ i*Θ j) 0 t).trans
      rw [abs_mul,pow_two]
      exact add_le_add
        (mul_le_mul (diff_abs hw i) (diff_abs hv j) (abs_nonneg _) (Nat.cast_nonneg _)) ht
  have e1 : |(∑ i∈S,∑ j∈S, Δ i*Θ j*A i j)-t*Z| ≤ ((n:ℝ)^2+1)*T/R^(n/5) := by
    rw [eq]
    apply (le_div_iff₀ (pow_pos r₀ _)).mpr
    apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (pow_nonneg r₀.le _)).trans
    rw [sum_mul]
    have hs : (∑ i∈S, |∑ j∈S,(Δ i*Θ j-t)*A i j| * R^(n/5)) ≤
        ((n:ℝ)^2+1)*(∑ i∈S,∑ j∈S,|A i j| * R^(i+j)) := by
      simp only [mul_sum]
      apply sum_le_sum
      intro i _
      apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (pow_nonneg r₀.le _)).trans
      rw [sum_mul]
      exact sum_le_sum (fun j _ => per i j)
    exact hs.trans (mul_le_mul_of_nonneg_left
      (ch1_euler_weighted_bound ha.1.ne_zero hn.ne' ha.2.1.le) (by positivity))
  have e2 : |t*Z-t*movingSingular H| ≤ T/R^(n/5) := by
    rw [←mul_sub,abs_mul]
    calc
      _ ≤ 1 * (T/R^(n+1)) :=
        mul_le_mul ht (by
          rw [abs_sub_comm]
          exact ch1_jointEuler_tail ha.1.ne_zero ha.2.2 hn.ne' ha.2.1.le)
          (abs_nonneg _) (by norm_num)
      _ ≤ _ := by
        rw [one_mul]
        exact div_le_div_of_nonneg_left (by positivity)
          (pow_pos r₀ _) (pow_le_pow_right₀ r1.le (by omega))
  rw [show (∑ i∈S,∑ j∈S, Δ i*Θ j*A i j)-t*movingSingular H =
      ((∑ i∈S,∑ j∈S,Δ i*Θ j*A i j)-t*Z)+(t*Z-t*movingSingular H) by ring]
  exact ((abs_add_le _ _).trans (add_le_add e1 e2)).trans_eq (by ring)

set_option maxHeartbeats 4000000 in
private theorem euler_envelope_zero {R : ℝ} (r1 : 1<R) (C : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℝ)^2+2)*Real.exp (C*(n:ℝ)^((1:ℝ)/4))/R^(n/5))
      atTop (𝓝 0) := by
  let L := Real.log R/12
  let D := max C 0
  have l₀ : 0<L := div_pos (Real.log_pos r1) (by norm_num)
  have d₀ : 0≤D := le_max_right _ _
  have r₀ := zero_lt_one.trans r1
  let z := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2:ℕ):ℝ) L l₀).comp tendsto_natCast_atTop_atTop
  have Z : Tendsto (fun n : ℕ => 3*(n:ℝ)^2*Real.exp (-L*n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.rpow_natCast,mul_assoc,mul_zero] using z.const_mul (3:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Z
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop (max (30:ℕ) ⌈(D/L)^2⌉₊)] with n hn
    have N := (le_max_left ..).trans hn
    have n₁ : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    have Dn : (D/L)^2≤n :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right (30:ℕ) ⌈(D/L)^2⌉₊).trans hn)
    have dB : D≤Real.sqrt n * L :=
      (div_le_iff₀ l₀).mp ((Real.le_sqrt (div_nonneg d₀ l₀.le) (by positivity)).mpr Dn)
    have expo : C*(n:ℝ)^((1:ℝ)/4) ≤ L*(n:ℝ) := calc
      _ ≤ D*(n:ℝ)^((1:ℝ)/4) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ D*Real.sqrt n := by
        rw [Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n₁ (by norm_num)) d₀
      _ ≤ (Real.sqrt n*L)*Real.sqrt n := mul_le_mul_of_nonneg_right dB (Real.sqrt_nonneg _)
      _ = _ := by rw [show (Real.sqrt n*L)*Real.sqrt n=L*(Real.sqrt n)^2 by ring,Real.sq_sqrt (by positivity)]
    have adm : (n:ℝ)≤6*((n/5:ℕ):ℝ) := by exact_mod_cast (show n≤6*(n/5) by omega)
    have den : Real.exp (2*L*(n:ℝ))≤R^(n/5) := by
      rw [←Real.rpow_natCast,Real.rpow_def_of_pos r₀]
      apply Real.exp_le_exp.mpr
      have rr := mul_le_mul_of_nonneg_left adm (Real.log_pos r1).le
      dsimp only [L]
      linarith only [rr]
    have hn₂ : ((n:ℝ)^2+2) ≤ 3*(n:ℝ)^2 := by nlinarith only [n₁]
    calc
      _ ≤ (3*(n:ℝ)^2)*Real.exp (L*n)/R^(n/5) :=
        div_le_div_of_nonneg_right (mul_le_mul hn₂ (Real.exp_le_exp.mpr expo) (by positivity)
          (by positivity)) (by positivity)
      _ ≤ (3*(n:ℝ)^2)*Real.exp (L*n)/Real.exp (2*L*n) :=
        div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) den
      _ = _ := by
        rw [mul_div_assoc,←Real.exp_sub]
        congr 2
        ring

set_option maxHeartbeats 4000000 in
theorem unequal_pair_plateau_limit (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (ε : ℝ) (e₀ : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], Admissible n H →
      ∀ w v : ℕ→ℝ, ∀ t : ℝ, Companion n w → Companion n v →
      PairSupport n w v → |t| ≤ 1 → EulerPlateau n w v t →
      dist (movingGatedBracket (n-gapN) H (movingSmoothDivisor n w) (movingSmoothDivisor n v) /
        scale n H) t < ε := by
  have e : 0<ε/20 := by positivity
  have L := (euler_envelope_zero (ch2_eulerR_pos (K:=K)) (ch1EulerConst K)).eventually (gt_mem_nhds e)
  filter_upwards [unequal_error_small K (ε/20) e,L,eventually_ge_atTop 1] with n KN J N
  intro H ha w v t hw hv supp ht he
  let Q := (qK K:ℝ)^(n-gapN)
  let σ := movingSingular H
  let B := movingGatedBracket (n-gapN) H (movingSmoothDivisor n w) (movingSmoothDivisor n v)
  let I := idealWeighted n H w v
  have q₀ : 0<Q := pow_pos (qK_cast_pos (K:=K)) _
  have s₁ : (1:ℝ)/9≤σ := movingSingular_ge_ninth ha.2.2
  have s₀ : 0<σ := by linarith
  have a : |B/Q-I| < ε/20 := KN H ha.1 ha.2.1 w v hw hv supp
  have b : |I-t*σ| < ε/20 := (ideal_plateau_bound (show 0<n by omega) ha hw hv ht he).trans_lt J
  rw [Real.dist_eq]
  change |B/(Q*σ)-t| < ε
  rw [show B/(Q*σ)-t = ((B/Q-I)+(I-t*σ))/σ by field_simp [q₀.ne',s₀.ne']; ring,
    abs_div,abs_of_pos s₀]
  apply (div_lt_iff₀ s₀).mpr
  have bb := abs_add_le (B/Q-I) (I-t*σ)
  have tS := mul_le_mul_of_nonneg_left s₁ e₀.le
  linarith only [a,b,bb,tS,e₀]

end
end SuperPolyChar2.Gap


/- Source Part64CollarSplice -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S94Ch3 SuperPolyChar2.Part63.S94Splice
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

inductive DivisorWeightKind
  | low | fixed | rem | rev | collar

set_option maxHeartbeats 4000000 in
def divisorWeight (s : DivisorWeightKind) (x : ℝ) (k : ℕ) : ℕ→ℝ :=
  match s with
  | .low => s86SmoothDegreeWeight x k
  | .fixed => gWeight k
  | .rem => uWeight x k
  | .rev => reverseWeight k (uWeight x k)
  | .collar => hWeight x k

set_option maxHeartbeats 4000000 in
theorem companion_divisorWeight (s : DivisorWeightKind) {x : ℝ} (hx : 20000<x)
    {k : ℕ} (hk : 0<k) : Companion k (divisorWeight s x k) := by
  have gp := gap_pos
  cases s
  · exact companion_w x k
  · exact companion_g hk
  · exact companion_u x hk
  · exact companion_reverse_u hx hk
  · exact companion_H hx hk

set_option maxHeartbeats 4000000 in
private theorem ne_clip {k i : ℕ} {w : ℕ→ℝ} (h : clip k w i≠0) :
    i≤k ∧ w i≠0 := by
  have gp := gap_pos
  by_cases hi : i≤k
  · exact ⟨hi,by simpa only [clip,ite_eq_left hi] using h⟩
  · exact (h (ite_eq_right hi)).elim

set_option maxHeartbeats 4000000 in
private theorem low_nonzero {x : ℝ} {k d : ℕ} (h : s86SmoothDegreeWeight x k d≠0) :
    2*d<k := by
  have gp := gap_pos
  by_contra! B
  have z : (k:ℝ)≤2*d := by exact_mod_cast B
  exact h (by unfold s86SmoothDegreeWeight halfWeight
              rw [max_eq_left (by linarith only [z] : (k:ℝ)/2-d≤0),zero_mul])

set_option maxHeartbeats 4000000 in
private theorem low_early {x : ℝ} (hx : 20000<x) {n k i : ℕ}
    (hn : 50000*gapN ≤ n) (hk : n-gapN≤k) (h : i<n/5) :
    EulerSummation.diff (clip k (s86SmoothDegreeWeight x k)) i = 1 := by
  have gp := gap_pos
  unfold EulerSummation.diff
  rw [clip,ite_eq_left (show i≤k by omega), clip,ite_eq_left (show i+1≤k by omega)]
  exact ch2_smooth_early_diff (by linarith only [hx]) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
private theorem collar_early {x : ℝ} (hx : 20000<x) {n k i : ℕ}
    (hn : 50000*gapN ≤ n) (hk : n-gapN≤k) (h : i<n/5) :
    EulerSummation.diff (clip k (hWeight x k)) i = 0 := by
  have gp := gap_pos
  unfold EulerSummation.diff
  rw [clip,ite_eq_left (show i≤k by omega), clip,ite_eq_left (show i+1≤k by omega)]
  exact hDiff_zero_left hx (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem two_low_support {x : ℝ} {n k l : ℕ} (hn : 50000*gapN ≤ n)
    (hk : k≤n) (hl : l≤n) :
    PairSupport n (clip k (s86SmoothDegreeWeight x k)) (clip l (s86SmoothDegreeWeight x l)) := by
  have gp := gap_pos
  intro i j _ _ hi hj
  have L := low_nonzero (ne_clip hi).2
  have U := low_nonzero (ne_clip hj).2
  by_cases h : i+j+n/2500≤n-gapN
  · exact Or.inl h
  · exact Or.inr ⟨by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
theorem pair_support_symm {n : ℕ} {w v : ℕ→ℝ} (h : PairSupport n w v) :
    PairSupport n v w := by
  have gp := gap_pos
  intro i j hi hj vi wj
  rcases h j i hj hi wj vi with a | ⟨l₁,r₁,l₂,r₂⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨l₂,r₂,l₁,r₁⟩

set_option maxHeartbeats 4000000 in
theorem collar_partner_support (s : DivisorWeightKind) {x : ℝ} (hx : 20000<x)
    {n k l : ℕ} (hn : 50000*gapN ≤ n) (hk : n-gapN≤k ∧ k≤n) (hl : n-gapN≤l ∧ l≤n) :
    PairSupport n (clip k (hWeight x k)) (clip l (divisorWeight s x l)) := by
  have gp := gap_pos
  intro i j _ _ wi vj
  obtain ⟨ik,wi⟩ := ne_clip wi
  obtain ⟨jl,vj⟩ := ne_clip vj
  have n0 : 0<n := by omega
  have k0 : 0<k := by omega
  have I := corner_to_mul n0 (collar_in_corner hx hn hk ik wi)
  cases s
  · change s86SmoothDegreeWeight x l j≠0 at vj
    have D := low_nonzero vj
    let U := (hWeight_support hx k0 ik wi).2
    have kR : 0<(k:ℝ) := by exact_mod_cast k0
    have kN : (k:ℝ)≤n := by exact_mod_cast hk.2
    have IR := (div_lt_iff₀ kR).mp U
    have In : 10000*i≤5001*n := by
      exact_mod_cast (show (10000:ℝ)*i≤5001*n by linarith only [IR,kN])
    by_cases h : i+j+n/2500≤n-gapN
    · exact Or.inl h
    · exact Or.inr ⟨I.1,I.2,by omega,by omega⟩
  · exact Or.inl (collar_splice_pure hx hn hk hl ik wi vj)
  · have J := corner_to_mul n0 (remainder_in_corner hx hn hl vj)
    exact Or.inr ⟨I.1,I.2,J.1,J.2⟩
  · have J := corner_to_mul n0 (reversed_remainder_in_corner hx hn hl jl vj)
    exact Or.inr ⟨I.1,I.2,J.1,J.2⟩
  · have J := corner_to_mul n0 (collar_in_corner hx hn hl jl vj)
    exact Or.inr ⟨I.1,I.2,J.1,J.2⟩

set_option maxHeartbeats 4000000 in
def DivisorPairLimit (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (p r : DivisorWeightKind) (target : ℝ) : Prop :=
  ∀ x : ℝ, 20000<x → ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
    ∀ H : K[X], Admissible n H →
      dist (movingGatedBracket (n-gapN) H
        (movingSmoothDivisor (n-gapN) (divisorWeight p x (n-gapN)))
        (movingSmoothDivisor n (divisorWeight r x n))/scale n H) target < ε

set_option maxHeartbeats 4000000 in
theorem unequal_ch1 : DivisorPairLimit K .low .low 1 := by
  have gp := gap_pos
  intro x hx ε e
  filter_upwards [unequal_pair_plateau_limit K ε e, eventually_ge_atTop (50000*gapN)] with n U N
  intro H ha
  let w := clip (n-gapN) (s86SmoothDegreeWeight x (n-gapN))
  let v := clip n (s86SmoothDegreeWeight x n)
  have p : EulerPlateau n w v 1 := by
    intro i j h
    change EulerSummation.diff (clip (n-gapN) (s86SmoothDegreeWeight x (n-gapN))) i *
      EulerSummation.diff (clip n (s86SmoothDegreeWeight x n)) j=1
    rw [low_early hx N (show n-gapN≤n-gapN by omega) (show i<n/5 by omega),
      low_early hx N (show n-gapN≤n by omega) (show j<n/5 by omega),one_mul]
  have L := U H ha w v 1
    (clip_companion (by omega) (companion_w x (n-gapN)))
    (clip_companion (by omega) (companion_w x n))
    (two_low_support N (by omega) (by omega)) (by norm_num) p
  rw [show movingSmoothDivisor n w = movingSmoothDivisor (n-gapN) (s86SmoothDegreeWeight x (n-gapN)) from
      funext (clip_divisor (by omega) _),
    show movingSmoothDivisor n v = movingSmoothDivisor n (s86SmoothDegreeWeight x n) from
      funext (clip_divisor (by omega) _)] at L
  exact L

set_option maxHeartbeats 4000000 in
theorem unequal_collar_left (s : DivisorWeightKind) : DivisorPairLimit K .collar s 0 := by
  have gp := gap_pos
  intro x hx ε e
  filter_upwards [unequal_pair_plateau_limit K ε e, eventually_ge_atTop (50000*gapN)] with n U N
  intro H ha
  let w := clip (n-gapN) (hWeight x (n-gapN))
  let v := clip n (divisorWeight s x n)
  have p : EulerPlateau n w v 0 := by
    intro i j h
    change EulerSummation.diff (clip (n-gapN) (hWeight x (n-gapN))) i * EulerSummation.diff v j=0
    rw [collar_early hx N (show n-gapN≤n-gapN by omega) (show i<n/5 by omega),zero_mul]
  have L := U H ha w v 0
    (clip_companion (by omega) (companion_H hx (by omega)))
    (clip_companion (by omega) (companion_divisorWeight s hx (by omega)))
    (collar_partner_support s hx N ⟨by omega,by omega⟩ ⟨by omega,by omega⟩) (by norm_num) p
  rw [show movingSmoothDivisor n w = movingSmoothDivisor (n-gapN) (hWeight x (n-gapN)) from
      funext (clip_divisor (by omega) _),
    show movingSmoothDivisor n v = movingSmoothDivisor n (divisorWeight s x n) from
      funext (clip_divisor (by omega) _)] at L
  exact L

set_option maxHeartbeats 4000000 in
theorem unequal_collar_right (s : DivisorWeightKind) : DivisorPairLimit K s .collar 0 := by
  have gp := gap_pos
  intro x hx ε e
  filter_upwards [unequal_pair_plateau_limit K ε e, eventually_ge_atTop (50000*gapN)] with n U N
  intro H ha
  let w := clip (n-gapN) (divisorWeight s x (n-gapN))
  let v := clip n (hWeight x n)
  have p : EulerPlateau n w v 0 := by
    intro i j h
    change EulerSummation.diff w i * EulerSummation.diff (clip n (hWeight x n)) j=0
    rw [collar_early hx N (show n-gapN≤n by omega) (show j<n/5 by omega),mul_zero]
  have L := U H ha w v 0
    (clip_companion (by omega) (companion_divisorWeight s hx (by omega)))
    (clip_companion (by omega) (companion_H hx (by omega)))
    (pair_support_symm (collar_partner_support s hx N ⟨by omega,by omega⟩ ⟨by omega,by omega⟩))
    (by norm_num) p
  rw [show movingSmoothDivisor n w = movingSmoothDivisor (n-gapN) (divisorWeight s x (n-gapN)) from
      funext (clip_divisor (by omega) _),
    show movingSmoothDivisor n v = movingSmoothDivisor n (hWeight x n) from
      funext (clip_divisor (by omega) _)] at L
  exact L

end
end SuperPolyChar2.Gap
