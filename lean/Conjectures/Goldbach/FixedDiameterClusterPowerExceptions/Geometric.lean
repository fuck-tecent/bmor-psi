import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.GeometricDefs
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Harmonic

/-!
# A geometric one-dimensional sieve weight

The first cutoff containing a modulus determines its weight. Two geometric sums
of nested indicators give the linear lower bound and quadratic upper bounds
without needing a lower bound for the mass of an individual annulus.
-/
noncomputable section

namespace FixedCluster

open Finset Filter

namespace Geo

private def step : ℕ → (ℕ → ℕ) → ℕ → ℝ
  | 0, _, _ => 0
  | J + 1, z, n => if n ≤ z 0 then 1 else step J (fun i => z (i+1)) n / 2

private lemma step_bounds (J : ℕ) (z : ℕ → ℕ) (n : ℕ) :
    0 ≤ step J z n ∧ step J z n ≤ 1 := by
  induction J generalizing z with
  | zero => simp [step]
  | succ J ih =>
    rw [step]
    split
    · simp
    · obtain ⟨h₀,h₁⟩ := ih (fun i => z (i+1))
      constructor <;> linarith

private lemma step_antitone (J : ℕ) (z : ℕ → ℕ) :
    Antitone (step J z) := by
  induction J generalizing z with
  | zero => intro n m _; simp [step]
  | succ J ih =>
    intro n m hnm
    rw [step, step]
    by_cases hn : n ≤ z 0
    · rw [ite_eq_left hn]
      split
      · exact le_rfl
      · linarith [(step_bounds J (fun i => z (i+1)) m).2]
    · rw [ite_eq_right hn, ite_eq_right (show ¬ m ≤ z 0 by omega)]
      exact div_le_div_of_nonneg_right (ih _ hnm) (by norm_num)

private lemma step_one {J : ℕ} (hJ : 0 < J) {z : ℕ → ℕ} {n : ℕ}
    (hn : n ≤ z 0) : step J z n = 1 := by
  cases J with
  | zero => omega
  | succ J => simp [step, hn]

private lemma step_mem {J n : ℕ} {z : ℕ → ℕ}
    (h : step J z n ≠ 0) : ∃ i < J, n ≤ z i := by
  induction J generalizing z with
  | zero => simp [step] at h
  | succ J ih =>
    by_cases hn : n ≤ z 0
    · exact ⟨0, Nat.succ_pos _, hn⟩
    · rw [step, ite_eq_right hn] at h
      obtain ⟨i,hi,hz⟩ := ih (z := fun k => z (k+1)) (fun he => h (by rw [he, zero_div]))
      exact ⟨i+1,Nat.succ_lt_succ hi,hz⟩

private def layers (t : ℝ) (J : ℕ) (z : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ range J, if n ≤ z i then t^i else 0

private lemma layers_succ (t : ℝ) (J : ℕ) (z : ℕ → ℕ) (n : ℕ) :
    layers t (J+1) z n =
    (if n ≤ z 0 then 1 else 0) + t * layers t J (fun i => z (i+1)) n := by
  unfold layers
  rw [sum_range_succ', pow_zero, add_comm, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  split <;> simp [pow_succ, mul_comm]

private lemma layers_nonneg (t : ℝ) (ht : 0 ≤ t) (J : ℕ) (z : ℕ → ℕ) (n : ℕ) :
    0 ≤ layers t J z n := by
  apply sum_nonneg
  intro i _
  split <;> positivity

private lemma half_sum_le (J : ℕ) : (∑ i ∈ range J, (1/2:ℝ)^i) ≤ 2 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ]
    rw [← sum_mul, pow_zero]
    linarith

private lemma linear_le (J : ℕ) (z : ℕ → ℕ) (n : ℕ) :
    layers (1/2) J z n ≤ 2 * step J z n := by
  induction J generalizing z with
  | zero => simp [layers,step]
  | succ J ih =>
    by_cases hn : n ≤ z 0
    · rw [step, ite_eq_left hn, mul_one]
      refine le_trans ?_ (half_sum_le (J+1))
      apply sum_le_sum
      intro i _
      split <;> [exact le_rfl; positivity]
    · rw [layers_succ, step, ite_eq_right hn, ite_eq_right hn]
      linarith [ih (fun i => z (i+1))]

private lemma step_sq_le (J : ℕ) (z : ℕ → ℕ) (n : ℕ) :
    step J z n ^ 2 ≤ layers (1/4) J z n := by
  induction J generalizing z with
  | zero => simp [layers,step]
  | succ J ih =>
    rw [step, layers_succ]
    split
    · linarith [layers_nonneg (1/4) (by norm_num) J (fun i => z (i+1)) n]
    · linarith [ih (fun i => z (i+1))]

private lemma domain_cut {R u : ℕ} (hu : u ≤ R) (W : ℕ) :
    (gDomain W R).filter (fun n => n ≤ u) = gDomain W u := by
  ext n
  simp only [gDomain, mem_filter, mem_Icc]
  exact ⟨fun ⟨⟨⟨h,_⟩,hh⟩,hl⟩ => ⟨⟨h,hl⟩,hh⟩,
         fun ⟨⟨h,hl⟩,hh⟩ => ⟨⟨⟨h,hl.trans hu⟩,hh⟩,hl⟩⟩

private lemma domain_lower {W R n : ℕ} (hn : n ∈ gDomain W R) : 1 ≤ n :=
  (mem_Icc.mp (mem_filter.mp hn).1).1

private lemma domain_upper {W R n : ℕ} (hn : n ∈ gDomain W R) : n ≤ R :=
  (mem_Icc.mp (mem_filter.mp hn).1).2

private lemma integral_layers {W R J : ℕ} {z : ℕ → ℕ} (hz : ∀ i < J, z i ≤ R)
    (t : ℝ) (h : ℕ → ℝ) :
    (∑ n ∈ gDomain W R, layers t J z n / (n.totient:ℝ) * h n) =
      ∑ i ∈ range J, t^i * ∑ n ∈ gDomain W (z i), 1 / (n.totient:ℝ) * h n := by
  unfold layers
  simp_rw [sum_div, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← domain_cut (hz i (mem_range.mp hi)), sum_filter, mul_sum]
  apply sum_congr rfl
  intro n _
  split <;> ring

private lemma total_layers {W R J : ℕ} {z : ℕ → ℕ} (hz : ∀ i < J, z i ≤ R) (t : ℝ) :
    (∑ n ∈ gDomain W R, layers t J z n / (n.totient:ℝ)) =
      ∑ i ∈ range J, t^i * A W (z i) := by
  simpa only [mul_one, A, gDomain] using integral_layers (W := W) hz t (fun _ => 1)

private lemma tau_lb {W R J : ℕ} {z : ℕ → ℕ} (hJ : 0 < J) (hz : z 0 ≤ R) :
    A W (z 0) ≤ tau W R (step J z) := by
  have hsub : gDomain W (z 0) ⊆ gDomain W R := by
    rw [← domain_cut hz]
    exact filter_subset _ _
  calc
    A W (z 0) = ∑ n ∈ gDomain W (z 0), (step J z n)^2 / (n.totient:ℝ) := by
      apply sum_congr rfl
      intro n hn
      rw [step_one hJ (domain_upper hn), one_pow]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)

private lemma tau_ge_one {W R J : ℕ} {z : ℕ → ℕ} (hJ : 0 < J) (hz : z 0 ≤ R)
    (h : 1 ≤ z 0) : 1 ≤ tau W R (step J z) := by
  refine le_trans ?_ (tau_lb hJ hz)
  have hmem : 1 ∈ gDomain W (z 0) := by simp [gDomain,h]
  have he := single_le_sum (f := fun n => 1 / (n.totient:ℝ))
    (fun n (_ : n ∈ gDomain W (z 0)) => by positivity) hmem
  simpa only [Nat.totient_one, Nat.cast_one, div_one, A, gDomain] using he

private lemma tau_le_lam (W R J : ℕ) (z : ℕ → ℕ) :
    tau W R (step J z) ≤ lam W R (step J z) := by
  apply sum_le_sum
  intro n _
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sq]
  exact mul_le_of_le_one_right (step_bounds J z n).1 (step_bounds J z n).2

private lemma lam_lb {W R J : ℕ} {z : ℕ → ℕ} (hz : ∀ i < J, z i ≤ R)
    {B : ℝ} (hl : ∀ i < J, (2:ℝ)^i * B / 2 ≤ A W (z i)) :
    (J : ℝ) * B / 4 ≤ lam W R (step J z) := by
  suffices h : (J : ℝ) * (B / 2) ≤ 2 * lam W R (step J z) by linarith
  calc
    (J : ℝ) * (B / 2) = ∑ _i ∈ range J, B / 2 := by simp
    _ ≤ ∑ i ∈ range J, (1/2:ℝ)^i * A W (z i) := by
      apply sum_le_sum
      intro i hi
      calc
        (B : ℝ) / 2 = (1/2:ℝ)^i * (2^i * B / 2) := by
          rw [div_pow, one_pow]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hl i (mem_range.mp hi)) (by positivity)
    _ ≤ _ := by
      rw [← total_layers hz, lam, mul_sum]
      apply sum_le_sum
      intro n _
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (linear_le J z n) (by positivity)

private lemma tau_ub {W R J : ℕ} {z : ℕ → ℕ} (hz : ∀ i < J, z i ≤ R)
    {V : ℝ} (hV : 0 ≤ V) (hu : ∀ i < J, A W (z i) ≤ (2:ℝ)^i * V) :
    tau W R (step J z) ≤ 2 * V := by
  calc
    tau W R (step J z) ≤ ∑ n ∈ gDomain W R, layers (1/4) J z n / (n.totient:ℝ) := by
      apply sum_le_sum
      intro n _
      exact div_le_div_of_nonneg_right (step_sq_le J z n) (by positivity)
    _ ≤ (∑ i ∈ range J, (1/2:ℝ)^i) * V := by
      rw [total_layers hz, sum_mul]
      apply sum_le_sum
      intro i hi
      calc
        (1/4:ℝ)^i * A W (z i) ≤ (1/4:ℝ)^i * (2^i * V) :=
          mul_le_mul_of_nonneg_left (hu i (mem_range.mp hi)) (by positivity)
        _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (half_sum_le J) hV

private lemma moment_ub {W R J : ℕ} {z : ℕ → ℕ} (hz : ∀ i < J, z i ≤ R)
    {V U : ℝ} (hU : 0 ≤ U) (hu : ∀ i < J, A W (z i) ≤ (2:ℝ)^i * V)
    (hlog : ∀ i < J, Real.log (z i) ≤ 2^i * U) :
    gMoment W R (step J z) ≤ (J:ℝ) * (V * U) := by
  calc
    gMoment W R (step J z) ≤
        ∑ n ∈ gDomain W R, layers (1/4) J z n / (n.totient:ℝ) * Real.log n := by
      apply sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (step_sq_le J z n) (by positivity))
        (Real.log_nonneg (by exact_mod_cast domain_lower hn))
    _ ≤ ∑ _i ∈ range J, V * U := by
      rw [integral_layers hz (1/4) (fun n => Real.log n)]
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      calc
        (1/4:ℝ)^i * (∑ n ∈ gDomain W (z i), 1 / (n.totient:ℝ) * Real.log n)
            ≤ (1/4:ℝ)^i * (A W (z i) * (2^i * U)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [A, sum_mul]
              apply sum_le_sum
              intro n hn
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact (Real.log_le_log (by exact_mod_cast domain_lower hn)
                (by exact_mod_cast domain_upper hn)).trans (hlog i hi')
        _ ≤ (1/4:ℝ)^i * (2^i * V * (2^i * U)) := by
              gcongr
              exact hu i hi'
        _ = _ := by
              rw [mul_mul_mul_comm, ← mul_assoc, ← mul_pow, ← mul_pow]
              norm_num
    _ = _ := by simp

/-! The layer endpoints lie between two explicit powers. -/

private lemma exp_floor_log {u : ℝ} (hu : 2 ≤ u) :
    2 ≤ ⌊Real.exp u⌋₊ ∧ u / 2 ≤ Real.log ⌊Real.exp u⌋₊ ∧ Real.log ⌊Real.exp u⌋₊ ≤ u := by
  have h₁ : 2 ≤ Real.exp (u/2) := by linarith [Real.add_one_le_exp (u/2)]
  have h₂ : Real.exp (u/2) ≤ (⌊Real.exp u⌋₊ : ℝ) := by
    have he : Real.exp (u/2) ^ 2 = Real.exp u := by
      rw [sq, ← Real.exp_add]; ring_nf
    nlinarith [Nat.lt_floor_add_one (Real.exp u)]
  have hp := (Real.exp_pos _).trans_le h₂
  refine ⟨by exact_mod_cast h₁.trans h₂, ?_, ?_⟩
  · exact (Real.le_log_iff_exp_le hp).2 h₂
  · exact (Real.log_le_iff_le_exp hp).2 (Nat.floor_le (Real.exp_pos _).le)

private def cuts (U : ℝ) (i : ℕ) := ⌊Real.exp (2 ^ i * U)⌋₊

private lemma cuts_log {U : ℝ} (hu : 2 ≤ U) (i : ℕ) :
    2 ≤ cuts U i ∧ 2^i * U / 2 ≤ Real.log (cuts U i) ∧
      Real.log (cuts U i) ≤ 2^i * U := by
  exact exp_floor_log (hu.trans (le_mul_of_one_le_left (by linarith)
    (one_le_pow₀ (by norm_num))))

private lemma cuts_support {U : ℝ} {R J i : ℕ} (hu : 2 ≤ U)
    (hR : 8 * 2^J * U ≤ Real.log R) (hr : 0 < R) (hi : i < J) :
    cuts U i ^ 8 ≤ R := by
  have hp : 0 < (cuts U i : ℝ) := by
    exact_mod_cast Nat.zero_lt_of_lt (cuts_log hu i).1
  have he : (cuts U i : ℝ) ^ 8 ≤ R := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    calc
      8 * Real.log (cuts U i) ≤ 8 * (2^i * U) :=
        mul_le_mul_of_nonneg_left (cuts_log hu i).2.2 (by norm_num)
      _ ≤ 8 * 2^J * U := by
        rw [← mul_assoc]
        have : 0 < U := by linarith
        gcongr
        · norm_num
      _ ≤ _ := hR
  exact_mod_cast he

private lemma cuts_mass {U : ℝ} {W : ℕ} (hu : 2 ≤ U) (hw : 0 < W)
    (hs : ∀ p ∈ W.primeFactors, p ≤ cuts U 0) (i : ℕ) :
    2^i * (U * W.totient / W) / 2 ≤ A W (cuts U i) ∧
    A W (cuts U i) ≤ 2^i * (20 * (U * W.totient / W)) := by
  have ⟨h₀,h₁,h₂⟩ := cuts_log hu i
  have hm : cuts U 0 ≤ cuts U i := by
    unfold cuts
    apply Nat.floor_mono
    rw [Real.exp_le_exp, pow_zero, one_mul]
    exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  constructor
  · refine le_trans ?_ (A_lower hw (by omega : 1 ≤ cuts U i))
    calc
      _ = (2^i * U / 2) * W.totient / W := by ring
      _ ≤ _ := by gcongr
  · refine le_trans (A_upper_explicit hw h₀ (fun p hp => (hs _ hp).trans hm)) ?_
    calc
      _ ≤ 20 * (2^i * U * W.totient / W) := by gcongr
      _ = _ := by ring

/-! We choose the number of layers first. Every sufficiently large dimension
then permits all the layers to be kept below the eighth root of the level. -/

private lemma gain_algebra {M B U J K t l x w : ℝ} (hB : 0 ≤ B)
    (hJ : 0 ≤ J) (hK : 0 ≤ K) (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hM : 819200000 * M ≤ J) (hT : 0 ≤ t) (ht : t ≤ 40 * B)
    (hl : J * B / 4 ≤ l) (hsize : x ≤ 2000 * (640 * K * J * U))
    (hcancel : B * w = U) :
    M * t * x ≤ K * l ^ 2 * w := by
  have hm : M ≤ J / 819200000 := by linarith
  calc
    M * t * x ≤ (J / 819200000) * t * x := by gcongr
    _ ≤ J / 819200000 * (40 * B) * (2000 * (640 * K * J * U)) := by gcongr
    _ = K * (J * B / 4) ^ 2 * w := by rw [← hcancel]; ring
    _ ≤ _ := by gcongr

private lemma finite_pack {M U : ℝ} {J K X W R : ℕ}
    (hJ : 0 < J) (hM : 819200000 * M ≤ J) (hK : (2:ℝ)^J ≤ K)
    (hU : 2 ≤ U) (hr : 0 < R) (hw : 0 < W)
    (hs : ∀ p ∈ W.primeFactors, p ≤ cuts U 0)
    (he : 640 * (K:ℝ) * J * U = Real.log R)
    (hx : 0 ≤ Real.log X) (hxR : Real.log X ≤ 2000 * Real.log R) :
    GeometricPack M K X W R (step J (cuts U)) := by
  let z := cuts U
  let B := U * W.totient / W
  have hu : 0 < U := by linarith
  have ht := Nat.totient_pos.mpr hw
  have hb : 0 < B := by unfold B; positivity
  have h₁ : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have h₂ : 8 * 2^J * U ≤ Real.log R := by
    rw [← he]
    apply mul_le_mul_of_nonneg_right _ hu.le
    calc
      8 * (2:ℝ)^J ≤ 640 * (K:ℝ) := by gcongr; norm_num
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h₁
  have h₃ : ∀ i < J, z i ^ 8 ≤ R := fun _ hi => cuts_support hU h₂ hr hi
  have hz : ∀ i < J, z i ≤ R :=
    fun i hi => (Nat.le_self_pow (by decide : 8 ≠ 0) (z i)).trans (h₃ i hi)
  have hz₀ : 1 ≤ z 0 := le_trans (by decide : 1 ≤ 2) (cuts_log hU 0).1
  have hlo : ∀ i < J, 2^i * B / 2 ≤ A W (z i) :=
    fun i _ => (cuts_mass hU hw hs i).1
  have hup : ∀ i < J, A W (z i) ≤ 2^i * (20 * B) :=
    fun i _ => (cuts_mass hU hw hs i).2
  have hq := tau_ge_one (W := W) hJ (hz 0 hJ) hz₀
  refine ⟨fun n => (step_bounds _ _ n).1, fun n => (step_bounds _ _ n).2, step_one hJ hz₀,
    step_antitone _ _, ?_, hq, tau_le_lam _ _ _ _, ?_, ?_⟩
  · intro n hn
    obtain ⟨i,hi,hni⟩ := step_mem hn
    exact (Nat.pow_le_pow_left hni 8).trans (h₃ i hi)
  · have hlo' : B / 2 ≤ tau W R (step J z) := by
      simpa only [pow_zero, one_mul] using (hlo 0 hJ).trans (tau_lb hJ (hz 0 hJ))
    calc
      (K:ℝ) * gMoment W R (step J z) ≤ K * (J * (20 * B * U)) :=
        mul_le_mul_of_nonneg_left
          (moment_ub hz hu.le hup (fun i _ => (cuts_log hU i).2.2)) (by positivity)
      _ = B / 2 * Real.log R / 16 := by rw [← he]; ring
      _ ≤ tau W R (step J z) * Real.log R / 16 := by
        have : 0 ≤ Real.log R := by rw [← he]; positivity
        gcongr
  · refine gain_algebra (U := U) hb.le (by positivity) (by positivity) hx (by positivity) hM
      (zero_le_one.trans hq) ?_ (lam_lb hz hlo) ?_ ?_
    · simpa only [show 2 * (20 * B) = 40 * B by ring] using
        tau_ub hz (show 0 ≤ 20 * B by positivity) hup
    · rwa [he]
    · unfold B
      field_simp

private lemma wheel_fit {L U : ℝ} {X : ℕ} (hu : 2 ≤ U)
    (hL : 8000 * L ≤ U) (hx : Real.log X ≤ 2000 * (L * U)) :
    ∀ p ∈ (primorial ⌊Real.log X / 100000⌋₊).primeFactors, p ≤ cuts U 0 := by
  have he : Real.exp (U/2) ^ 2 = Real.exp U := by
    rw [sq, ← Real.exp_add]; ring_nf
  have h₁ : (U/2)^2 ≤ Real.exp U := by
    rw [← he]
    have h₀ : 0 ≤ U / 2 := by linarith
    exact pow_le_pow_left₀ h₀ (by linarith [Real.add_one_le_exp (U/2)]) _
  have h₂ : Real.log X / 100000 ≤ Real.exp U := by
    nlinarith only [sq_nonneg (U/2),hx,h₁,mul_le_mul_of_nonneg_right hL (show 0 ≤ U by linarith)]
  rw [primeFactors_primorial]
  intro p hm
  refine (Nat.mem_primesLE.mp hm).1.trans ?_
  unfold cuts
  rw [pow_zero, one_mul]
  exact Nat.floor_mono h₂

private lemma pack_eventually {M : ℝ} {K J : ℕ}
    (hJ : 0 < J) (hM : 819200000 * M ≤ J) (hK : (2:ℝ)^J ≤ K) :
    ∀ᶠ X : ℕ in atTop, ∃ g, GeometricPack M K X (primorial ⌊Real.log X / 100000⌋₊)
      ⌊(X : ℝ)^(1/1000:ℝ)⌋₊ g := by
  let L := 640 * (K:ℝ) * J
  have hk : 0 < (K:ℝ) := lt_of_lt_of_le (by positivity) hK
  have hL : 0 < L := by unfold L; positivity
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually
    (eventually_ge_atTop (max 2000 (2000 * (max 2 (8000 * L) * L))))] with X hX hx
  obtain ⟨hx₁,hx₂⟩ := max_le_iff.mp hx
  let R := ⌊(X : ℝ)^(1/1000:ℝ)⌋₊
  have hre : R = ⌊Real.exp (Real.log X * (1/1000:ℝ))⌋₊ := by
    unfold R
    rw [Real.rpow_def_of_pos (by exact_mod_cast hX)]
  have ⟨hr,hrl,_⟩ := exp_floor_log (u := Real.log X * (1/1000:ℝ)) (by linarith)
  rw [← hre] at hr hrl
  have hsize : Real.log X ≤ 2000 * Real.log R := by linarith
  let U := Real.log R / L
  have hu : max 2 (8000 * L) ≤ U := (le_div_iff₀ hL).mpr (by linarith)
  have he : L * U = Real.log R := mul_div_cancel₀ _ hL.ne'
  have hpos : 0 ≤ Real.log X := by linarith
  refine ⟨_, finite_pack hJ hM hK (le_of_max_le_left hu)
    (by omega : 0 < R) (primorial_pos _) ?_ he hpos hsize⟩
  exact wheel_fit (le_of_max_le_left hu) (le_of_max_le_right hu) (by rwa [he])

end Geo

/-- For any fixed gain, all sufficiently large dimensions have a decreasing
weight with small logarithmic first moment, uniformly for all large scales. -/
theorem geometric_pack (M : ℝ) : ∀ᶠ K : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
    ∃ g, GeometricPack M K X (primorial ⌊Real.log X / 100000⌋₊)
      ⌊(X : ℝ)^(1/1000:ℝ)⌋₊ g := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 0 (819200000 * M))
  obtain ⟨h₀,h₁⟩ := max_lt_iff.mp hJ
  filter_upwards [eventually_ge_atTop (2^J : ℕ)] with K hK
  exact Geo.pack_eventually (J := J) (by exact_mod_cast h₀) h₁.le (by exact_mod_cast hK)

end FixedCluster
