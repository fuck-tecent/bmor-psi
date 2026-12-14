import Conjectures.Goldbach.Ogp12SmallPrimes.Endpoint

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux

open Finset Filter
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (moduli tau mem_moduli one_le_tau harmonic_majorant log_large power_saving)
noncomputable section

def cap (X : ℝ) (q : ℕ) := 50 * Real.log X * X * (tau q ^ 4 / q)

def envelope (b : ℕ) (X : ℝ) (N q c : ℕ) := min (cap X q)
  (2 * (∑ i ∈ range (N + 1), error b (node X N i) q c) + cap X q / N)

variable {θ E X y η ξ : ℝ} {b N q : ℕ}

lemma cap_lower (hx : 1 ≤ X) (hq : 1 ≤ q) : 16 * Real.log X * X / q ≤ cap X q := by
  have hl := Real.log_nonneg hx
  have hx0 : 0 ≤ X := zero_le_one.trans hx
  rw [cap, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (by linarith [mul_nonneg hl hx0] : 16 * Real.log X * X ≤ 50 * Real.log X * X).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_tau hq)))

theorem cap_moment (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (C : ℝ) :
    ∃ k : ℕ, ∀ᶠ X : ℝ in atTop, ∑ q ∈ moduli X θ, tau q ^ C * cap X q ≤ X * Real.log X ^ k := by
  let d := ⌈C + 4⌉₊
  let m := 2 ^ d
  refine ⟨2 + m, ?_⟩
  filter_upwards [eventually_gt_atTop 1, log_large 1, log_large (50 * 2 ^ m)] with X hx hl hc
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  obtain ⟨hN, hNX⟩ := modulus_range hx.le hθ hθ'
  have hN' : 0 < (⌊X ^ θ⌋₊ : ℝ) := Nat.cast_pos.mpr hN
  calc
    _ ≤ 50 * Real.log X * X * ∑ q ∈ moduli X θ, tau q ^ d / q := by
      rw [mul_sum]
      refine sum_le_sum fun q hq => ?_
      have ht := one_le_tau (mem_Icc.mp hq).1
      have ht' : 0 < tau q := zero_lt_one.trans_le ht
      rw [cap, mul_left_comm, ← mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)
      simpa only [Real.rpow_add ht', Real.rpow_natCast, Real.rpow_ofNat] using
        Real.rpow_le_rpow_of_exponent_le ht (Nat.le_ceil (C + 4))
    _ ≤ 50 * Real.log X * X * (2 * Real.log X) ^ m := by
      refine mul_le_mul_of_nonneg_left ((harmonic_majorant hN d).trans ?_) (by positivity)
      exact pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hN)))
        (by linarith [Real.log_le_log hN' hNX]) _
    _ = X * (50 * 2 ^ m) * Real.log X * Real.log X ^ m := by rw [mul_pow]; ring
    _ ≤ X * Real.log X * Real.log X * Real.log X ^ m := by gcongr
    _ = _ := by rw [pow_add]; ring

lemma error_cap (hb : 1 ≤ b) (hx : 1 ≤ X) (hl : 1 ≤ Real.log X) (hq : 1 ≤ q)
    (hqx : (q : ℝ) ≤ X) (hy : y ≤ X) (hc : error b X 1 0 ≤ X) (c : ℕ) :
    error b y q c ≤ cap X q := by
  have hx0 : 0 ≤ X := zero_le_one.trans hx
  have hl0 : 0 ≤ Real.log X := Real.log_nonneg hx
  have h1 : |model b X 1 0| ≤ 17 * Real.log X * X := by
    have h := primeLog_bound hb hx (q := 1) le_rfl (by simpa using hx) 0
    rw [Nat.cast_one, div_one] at h
    rw [error, abs_le] at hc
    rw [abs_le]
    constructor <;> linarith [le_mul_of_one_le_left hx0 hl, primeLog_nonneg b X 1 0]
  have hm : |model b y q c| ≤ |model b X q c| := by
    rw [model, model, abs_mul, abs_mul, abs_of_nonneg (Gaussian.unweightedIntegral_nonneg y),
      abs_of_nonneg (Gaussian.unweightedIntegral_nonneg X)]
    exact mul_le_mul_of_nonneg_left (Gaussian.unweightedIntegral_mono hy) (abs_nonneg _)
  have hinc := (primeLog_mono hb q c hy).trans (primeLog_bound hb hx hq hqx c)
  have hle : 16 * Real.log X * X / q ≤ 16 * Real.log X * X * (tau q ^ 4 / q) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (one_le_tau hq))) (by positivity)
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (primeLog_nonneg _ _ _ _)]
  refine (add_le_add (hinc.trans hle) (hm.trans ((model_bound b c X hq).trans
    (mul_le_mul_of_nonneg_right h1 (by positivity))))).trans_eq ?_
  unfold cap; ring

lemma error_zero (hb : 1 ≤ b) (q c : ℕ) : error b 0 q c = 0 := by
  have hz : Gaussian.unweightedIntegral 0 = 0 := by
    unfold Gaussian.unweightedIntegral
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    refine MeasureTheory.integral_eq_zero_of_ae (Eventually.of_forall fun v => ?_)
    exact ite_eq_right (by nlinarith [Set.mem_Ici.mp hu, sq_nonneg v])
  simp only [error, primeLog, primes_empty hb (by norm_num : (0 : ℝ) < 4), sum_empty,
    model, hz, mul_zero, sub_zero, abs_zero]

lemma between (hb : 1 ≤ b) {s t : ℝ} (hs : s ≤ y) (ht : y ≤ t) (q c : ℕ) :
    error b y q c ≤ error b s q c + error b t q c + (primeLog b t q c - primeLog b s q c) := by
  have hsy := primeLog_mono hb q c hs
  have hyt := primeLog_mono hb q c ht
  have hlo := le_abs_self (primeLog b s q c - model b s q c)
  have hhi := neg_le_abs (primeLog b t q c - model b t q c)
  have hneg := abs_nonneg (primeLog b s q c - model b s q c)
  have hpos := abs_nonneg (primeLog b t q c - model b t q c)
  unfold error
  rcases le_total 0 (scale b q c) with h | h
  · have hm : Monotone fun u => model b u q c := fun _ _ he =>
      mul_le_mul_of_nonneg_left (Gaussian.unweightedIntegral_mono he) h
    rw [abs_le]; constructor <;> linarith [hm hs, hm ht]
  · have hm : Antitone fun u => model b u q c := fun _ _ he =>
      mul_le_mul_of_nonpos_left (Gaussian.unweightedIntegral_mono he) h
    rw [abs_le]; constructor <;> linarith [hm hs, hm ht,
      le_abs_self (primeLog b t q c - model b t q c), neg_le_abs (primeLog b s q c - model b s q c)]

theorem envelope_bound (hb : 1 ≤ b) (hx : 1 ≤ X) (hl : 1 ≤ Real.log X) (hq : 1 ≤ q)
    (hn : 1 ≤ N) (hqn : (q : ℝ) ≤ X / N) (hy : 0 ≤ y) (hyX : y ≤ X)
    (hc : error b X 1 0 ≤ X) (c : ℕ) : error b y q c ≤ envelope b X N q c := by
  have hx' : 0 < X := zero_lt_one.trans_le hx
  have hn' : 1 ≤ (N : ℝ) := Nat.one_le_cast.mpr hn
  refine le_min (error_cap hb hx hl hq (hqn.trans (div_le_self hx'.le hn')) hyX hc c) ?_
  obtain ⟨i, hi, j, hj, hlo, hhi, hd⟩ := node_cover hx' hy hyX hn
  have he (k : ℕ) (hk : k ∈ range (N + 1)) :
      error b (node X N k) q c ≤ ∑ r ∈ range (N + 1), error b (node X N r) q c :=
    single_le_sum (f := fun r => error b (node X N r) q c) (fun _ _ => abs_nonneg _) hk
  have ht : node X N j ≤ X := (node_range hx' hn hj).elim
    (fun h => h.trans_le hx'.le) And.right
  have hs : 0 ≤ node X N i := by unfold node; positivity
  rw [two_mul]
  refine (between hb hlo hhi q c).trans (add_le_add (add_le_add (he i hi) (he j hj)) ?_)
  refine (prime_increment hb hx hq hs (hlo.trans hhi) ht hd hqn c).trans ?_
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (cap_lower hx hq) (Nat.cast_nonneg N))
  ring

lemma transfer {S : ℕ → Prop} (hη : 0 < η) (hξ : 0 ≤ ξ) (hθ : θ ≤ η * ξ) (hE : 0 ≤ E)
    (h : Endpoint ξ (2 * E) S) (j : ℕ) : ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, X ^ η ≤ Y → Y ≤ X →
    ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E → S b → ∀ c : ℕ → ℕ,
    ∑ q ∈ moduli X θ, error b Y q (c q) ≤ X / Real.log X ^ j := by
  obtain ⟨T, ht⟩ := eventually_atTop.mp (h (j + 1))
  filter_upwards [eventually_gt_atTop 1, log_large ((η ^ 2)⁻¹), log_large ((η ^ (j + 1))⁻¹),
    (tendsto_rpow_atTop hη).eventually (eventually_ge_atTop T)] with X hx hl hl' hT
  intro Y hy hyX b hb hbx hS c
  have hx' : 0 < X := by linarith
  have hl₀ := Real.log_pos hx
  have hxy : X ^ θ ≤ Y ^ ξ := by
    refine (Real.rpow_le_rpow_of_exponent_le hx.le hθ).trans ?_
    rw [Real.rpow_mul hx'.le]
    exact Real.rpow_le_rpow (by positivity) hy hξ
  have hs : moduli X θ ⊆ moduli Y ξ := Icc_subset_Icc le_rfl (Nat.floor_mono hxy)
  have hlog : η * Real.log X ≤ Real.log Y := by
    rw [← Real.log_rpow hx']
    exact Real.log_le_log (by positivity) hy
  have hpow : Real.log X ^ j ≤ Real.log Y ^ (j + 1) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hlog (j + 1))
    rw [mul_pow, pow_succ (Real.log X), mul_left_comm]
    exact le_mul_of_one_le_right (by positivity) ((inv_le_iff_one_le_mul₀' (by positivity)).mp hl')
  have hby : (b : ℝ) ≤ Real.log Y ^ (2 * E) := by
    rw [Real.rpow_mul ((by positivity : 0 ≤ η * Real.log X).trans hlog), Real.rpow_two]
    refine hbx.trans (Real.rpow_le_rpow hl₀.le ?_ hE)
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hlog 2)
    rw [mul_pow, sq (Real.log X), mul_left_comm]
    exact le_mul_of_one_le_right hl₀.le ((inv_le_iff_one_le_mul₀' (by positivity)).mp hl)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans ?_
  refine (ht Y (hT.trans hy) b hb hby hS c).trans ?_
  exact (div_le_div_of_nonneg_right hyX ((pow_pos hl₀ j).le.trans hpow)).trans
    (div_le_div_of_nonneg_left hx'.le (pow_pos hl₀ _) hpow)

def Covers (b : ℕ) (X θ : ℝ) (c : ℕ → ℕ) (B : ℕ → ℝ) : Prop :=
  ∀ q ∈ moduli X θ, B q ≤ cap X q ∧ ∀ y : ℝ, 0 ≤ y → y ≤ X → error b y q (c q) ≤ B q

theorem mesh {S : ℕ → Prop} (hθ : 0 ≤ θ) (hθ' : θ ≤ η) (hη : 0 < η) (hη' : η < 1) (hξ : 0 ≤ ξ)
    (hle : θ ≤ η * ξ) (hE : 0 ≤ E) (h : Endpoint ξ (2 * E) S) (j : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E → S b → ∀ c : ℕ → ℕ,
    ∃ B : ℕ → ℝ, Covers b X θ c B ∧ ∑ q ∈ moduli X θ, B q ≤ X / Real.log X ^ j := by
  obtain ⟨k, hk⟩ := cap_moment hθ (hθ'.trans hη'.le) 0
  let m := k + j + 1
  filter_upwards [eventually_gt_atTop 1, log_large 7, hk, power_saving hη' 3 m 0,
    transfer hη hξ hle hE h (m + j + 1), transfer hη hξ hle hE h 0] with X hx hl hcap hpow he he0
  intro b hb hbx hS c
  let N := ⌊Real.log X ^ m⌋₊ + 1
  have hx' : 0 < X := by linarith
  have hl' := Real.log_pos hx
  have hn : 1 ≤ N := Nat.succ_pos _
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : Real.log X ^ m ≤ (N : ℝ) := by
    unfold N; push_cast; exact (Nat.lt_floor_add_one _).le
  have hn₂ : (N : ℝ) + 1 ≤ 3 * Real.log X ^ m := by
    unfold N; push_cast
    linarith [Nat.floor_le (pow_pos hl' m).le, one_le_pow₀ (show 1 ≤ Real.log X by linarith) (n := m)]
  have hr : X ^ η ≤ X / N := by
    rw [pow_zero, div_one] at hpow
    rw [le_div_iff₀ hn', mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith : (N : ℝ) ≤ 3 * Real.log X ^ m)
      (by positivity)) hpow
  have hsmall : error b X 1 0 ≤ X := by
    have ha := he0 X (hr.trans (div_le_self hx'.le (Nat.one_le_cast.mpr hn))) le_rfl b hb hbx hS (fun _ => 0)
    rw [pow_zero, div_one] at ha
    refine le_trans ?_ ha
    have hq : 1 ∈ moduli X θ := mem_Icc.mpr ⟨le_rfl, (modulus_range hx.le hθ (hθ'.trans hη'.le)).1⟩
    exact single_le_sum (f := fun q => error b X q 0) (fun _ _ => abs_nonneg _) hq
  refine ⟨fun q => envelope b X N q (c q), ?_, ?_⟩
  · intro q hq
    obtain ⟨hq, hqx⟩ := (mem_moduli hx.le).mp hq
    have hqn := hqx.trans ((Real.rpow_le_rpow_of_exponent_le hx.le hθ').trans hr)
    exact ⟨min_le_left _ _, fun y hy hyX => envelope_bound hb hx.le (by linarith) hq hn hqn hy hyX hsmall _⟩
  · simp only [Real.rpow_zero, one_mul] at hcap
    refine (sum_le_sum fun q _ => min_le_right (cap X q)
      (2 * (∑ i ∈ range (N + 1), error b (node X N i) q (c q)) + cap X q / N)).trans ?_
    rw [sum_add_distrib, ← sum_div, ← mul_sum, sum_comm]
    refine le_trans ?_ (mesh_algebra hx' hl k j m rfl hn₁ hn₂)
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (div_le_div_of_nonneg_right hcap hn'.le)
    refine le_trans (b := ∑ _i ∈ range (N + 1), X / Real.log X ^ (m + j + 1)) ?_
      (le_of_eq (by rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]))
    refine sum_le_sum fun i hi => ?_
    rcases node_range hx' hn hi with hz | ⟨hlow, hupp⟩
    · simp only [hz, error_zero hb, sum_const_zero]; positivity
    · exact he _ (hr.trans hlow) hupp b hb hbx hS c

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux
