import Mathlib

open MeasureTheory

namespace KernelFive

lemma two_bound : Real.rpow 2 2.04 ≤ 5 := by
  change (2 : ℝ) ^ (2.04 : ℝ) ≤ 5
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (show 4 ≠ 0 by decide)).mp
  rw [← Real.rpow_mul_natCast (by norm_num)]
  calc
    _ ≤ (2 : ℝ) ^ ((9 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ ≤ _ := by rw [Real.rpow_natCast]; norm_num

variable {B C : ℝ} {W : ℝ → ℝ}

lemma pair_bound (hB : 1 ≤ B) (hC : 0 < C)
    (hw : ∀ x, 0 ≤ x → 0 ≤ W x ∧ W x ≤ C * B)
    (ht : ∀ x, 1 ≤ x → W x ≤ C / (B * Real.rpow x 2.04))
    {y z t : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (ht1 : 1 ≤ t) (hs : 2*t ≤ y+z) :
    W y * W z ≤ C^2 / t ^ (2.04 : ℝ) := by
  have hb : 0 < B := by linarith
  have hp : 0 < t := by linarith
  have aux : ∀ u v : ℝ, t ≤ u → 0 ≤ v → W u * W v ≤ C^2 / t ^ (2.04 : ℝ) := by
    intro u v hu hv
    have hu' := ht1.trans hu
    have hu0 : 0 < u := hp.trans_le hu
    calc
      _ ≤ C / (B * u ^ (2.04 : ℝ)) * (C * B) :=
        mul_le_mul (ht u hu') (hw v hv).2 (hw v hv).1 (by positivity)
      _ = C^2 / u ^ (2.04 : ℝ) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (Real.rpow_le_rpow hp.le hu (by norm_num))
  rcases le_total t y with h|h
  · exact aux y z h hz
  · rw [mul_comm]; exact aux z y (by linarith) hy

noncomputable def prodW (W : ℝ → ℝ) (k d x : ℝ) := W (d*x) * W (d*(k-x))

lemma prod_est (hB : 1 ≤ B) (hC : 0 < C) (hm : Measurable W)
    (hw : ∀ x, 0 ≤ x → 0 ≤ W x ∧ W x ≤ C * B)
    (ht : ∀ x, 1 ≤ x → W x ≤ C / (B * Real.rpow x 2.04))
    (μ : Measure ℝ) [IsFiniteMeasure μ] {k d : ℝ} (hd : 0 ≤ d) :
    let M := ∫ _ in Set.Icc 0 k, (1 : ℝ) ∂μ
    let H := ∫ x in Set.Icc 0 k, prodW W k d x ∂μ
    IntegrableOn (prodW W k d) (Set.Icc 0 k) μ ∧
    0 ≤ H ∧ H ≤ C^2*B^2*M ∧
    ∀ t : ℝ, 1 ≤ t → 2*t ≤ d*k → H ≤ C^2 / t ^ (2.04 : ℝ) * M := by
  intro M H
  have point : ∀ x ∈ Set.Icc 0 k, 0 ≤ prodW W k d x ∧ prodW W k d x ≤ C^2*B^2 := by
    intro x hx
    obtain ⟨ha, ha'⟩ := hw _ (mul_nonneg hd hx.1)
    obtain ⟨hb, hb'⟩ := hw _ (mul_nonneg hd (sub_nonneg.mpr hx.2))
    exact ⟨mul_nonneg ha hb, (mul_le_mul ha' hb' hb (ha.trans ha')).trans_eq (by ring)⟩
  have hi : IntegrableOn (prodW W k d) (Set.Icc 0 k) μ := by
    apply (integrable_const (C^2*B^2)).mono'
    · unfold prodW
      exact ((hm.comp (by fun_prop : Measurable fun x : ℝ => d*x)).mul
        (hm.comp (by fun_prop : Measurable fun x : ℝ => d*(k-x)))).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (point x hx).1]
    exact (point x hx).2
  have upper (R : ℝ) (hr : ∀ x ∈ Set.Icc 0 k, prodW W k d x ≤ R) : H ≤ R*M := by
    unfold M
    rw [← integral_const_mul]
    apply integral_mono_ae hi (integrable_const _)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simpa only [mul_one] using hr x hx
  refine ⟨hi, integral_nonneg_of_ae ?_, upper _ (fun x hx => (point x hx).2), ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using (point x hx).1
  intro t ht1 htk
  apply upper
  intro x hx
  exact pair_bound hB hC hw ht (mul_nonneg hd hx.1) (mul_nonneg hd (sub_nonneg.mpr hx.2))
    ht1 (by linarith)

end KernelFive

open KernelFive

lemma scaled_bound {B C M H R : ℝ} (hB : 1 ≤ B) (hM : 0 ≤ M)
    (hR : 1 ≤ R) (hb : H ≤ C^2*B^2*M)
    (ht : ∀ t : ℝ, 1 ≤ t → 2*t ≤ R → H ≤ C^2 / t ^ (2.04 : ℝ) * M) :
    H * R ^ (2.04 : ℝ) ≤ 5*C^2*B^2*M ∧
    (2 ≤ R → H * R ^ (2.04 : ℝ) ≤ 5*C^2*M) := by
  have hr : 0 < R := by linarith
  have sharp (h : 2 ≤ R) : H * R ^ (2.04 : ℝ) ≤ 5*C^2*M := by
    have hh := ht (R/2) (by linarith) (by linarith)
    rw [Real.div_rpow hr.le (by norm_num)] at hh
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hr.le _)
      _ = (2 : ℝ) ^ (2.04 : ℝ)*C^2*M := by field_simp
      _ ≤ _ := by gcongr; exact two_bound
  refine ⟨?_, sharp⟩
  rcases le_total 2 R with h|h
  · apply (sharp h).trans
    have hsq : 1 ≤ B^2 := one_le_pow₀ hB
    simpa only [mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (show 0 ≤ 5*C^2 by positivity)) hM
  · have hp : R ^ (2.04 : ℝ) ≤ 5 :=
      (Real.rpow_le_rpow hr.le h (by norm_num : (0 : ℝ) ≤ 2.04)).trans two_bound
    exact (mul_le_mul hb hp (by positivity) (by positivity)).trans_eq (by ring)

lemma decay_bound {τ k H Z M : ℝ} (hk : 0 < k)
    (h : H * (Real.exp τ * k) ^ (2.04 : ℝ) ≤ Z*M) :
    Real.exp τ * H ≤ Z * Real.exp (-1.04*τ) * (M / k ^ (2.04 : ℝ)) := by
  rw [Real.mul_rpow (Real.exp_pos _).le hk.le, ← Real.exp_mul] at h
  rw [show (-1.04:ℝ)*τ = τ - τ * 2.04 by ring, Real.exp_sub]
  field_simp
  linarith only [h]

set_option maxHeartbeats 2000000 in
theorem Conjectures.Goldbach.FixedEvenRatiosDilatedKernelFive : (by
  classical
  exact ∀ (B C T c N v r K : ℝ) (W : ℝ → ℝ)
    (D P : ℕ → MeasureTheory.Measure ℝ),
    1 ≤ B → 0 < C → 0 < c → 2 ≤ N → 0 ≤ v → 0 ≤ r → 0 ≤ K →
    6 * C^2 * T ≤ c * B → Measurable W →
    (∀ x, 0 ≤ x → 0 ≤ W x ∧ W x ≤ C * B) →
    (∀ x, 1 ≤ x → W x ≤ C / (B * Real.rpow x 2.04)) →
    (∀ k, MeasureTheory.IsFiniteMeasure (D k) ∧ MeasureTheory.IsFiniteMeasure (P k)) →
    let mass := fun (μ : ℕ → MeasureTheory.Measure ℝ) (k : ℕ) =>
      ∫ _ : ℝ in Set.Icc 0 (k : ℝ), (1 : ℝ) ∂(μ k)
    let m := fun j : ℕ =>
      (mass D (j+1) + mass P (j+1)) / Real.rpow ((j : ℝ) + 1) 2.04
    Summable m → (∑' j, m j) ≤ T →
    let L := Real.log N
    mass D 1 ≤ v * L^2 * r / N^2 + K * L^3 / Real.sqrt N →
    c * B ≤ (∫ x in Set.Icc (0 : ℝ) 1, W x * W (1-x) ∂(P 1)) →
    let J := fun (μ : ℕ → MeasureTheory.Measure ℝ) (τ : ℝ) (j : ℕ) =>
      let k := j + 1
      let a := Real.exp τ
      ∫ x in Set.Icc (0 : ℝ) (k : ℝ), a *
        (W (a*x) * W (a*((k : ℝ)-x)) -
          2 * W (2*a*x) * W (2*a*((k : ℝ)-x))) ∂(μ k)
    let U := fun μ τ => ∑' j, J μ τ j
    c * B / 2 ≤ U P 0 ∧
    U D 0 ≤ 5*C^2*T + C^2*B^2*(v*L^2*r/N^2 + K*L^3/Real.sqrt N) ∧
    (∀ τ : ℝ, 0 ≤ τ → Summable (J D τ) ∧ Summable (J P τ) ∧
      |U D τ| + |U P τ| ≤ 24*C^2*B^2*T*Real.exp (-1.04*τ))) := by
  classical
  intro B C T c N v r K W D P hB hC hc hN hv hr hK hbudget hmeas hw ht hfin
  intro mass m hsum hT L hD hP J U
  have hb : 0 < B := by linarith
  have hm0 (μ : ℕ → Measure ℝ) (k : ℕ) : 0 ≤ mass μ k :=
    integral_nonneg (fun _ => zero_le_one)
  have hm (j : ℕ) : 0 ≤ m j := by
    exact div_nonneg (add_nonneg (hm0 D _) (hm0 P _))
      (Real.rpow_nonneg (by positivity) _)
  let H := fun (μ : ℕ → Measure ℝ) (d : ℝ) (j : ℕ) =>
    ∫ x in Set.Icc (0 : ℝ) ((j+1 : ℕ) : ℝ),
      prodW W ((j+1 : ℕ) : ℝ) d x ∂(μ (j+1))
  have row (μ : ℕ → Measure ℝ) (hf : ∀ k, IsFiniteMeasure (μ k))
      (hμ : ∀ k, mass μ k ≤ mass D k + mass P k) (τ : ℝ) (hτ : 0 ≤ τ) (j : ℕ) :
      |J μ τ j| ≤ 5*C^2*B^2*Real.exp (-1.04*τ) * m j ∧
      (τ = 0 →
        (if j = 0 then H μ 1 0 else 0) - 2*C^2*m j ≤ J μ 0 j ∧
        J μ 0 j ≤ (if j = 0 then C^2*B^2*mass μ 1 else 0) + 5*C^2*m j) := by
    let k : ℝ := ((j+1 : ℕ) : ℝ)
    let a := Real.exp τ
    have hk : 1 ≤ k := by unfold k; simp
    have hk0 : 0 < k := by linarith
    have ha : 1 ≤ a := Real.one_le_exp hτ
    have ha0 : 0 < a := Real.exp_pos _
    have hak : 1 ≤ a*k := one_le_mul_of_one_le_of_one_le ha hk
    have : IsFiniteMeasure (μ (j+1)) := hf _
    obtain ⟨hi, hp, hbnd, htail⟩ := prod_est hB hC hmeas hw ht (μ (j+1)) (k := k) ha0.le
    obtain ⟨hi', hp', _, htail'⟩ := prod_est hB hC hmeas hw ht (μ (j+1)) (k := k)
      (show 0 ≤ 2*a by positivity)
    have heq : J μ τ j = a * H μ a j - 2 * (a * H μ (2*a) j) := by
      change (∫ x in Set.Icc 0 k, a * (W (a*x)*W (a*(k-x)) -
        2*W (2*a*x)*W (2*a*(k-x))) ∂(μ (j+1))) = _
      simp_rw [mul_assoc (2:ℝ) (W _) (W _)]
      change (∫ x in Set.Icc 0 k, a * (prodW W k a x - 2 * prodW W k (2*a) x) ∂(μ (j+1))) = _
      rw [integral_const_mul, integral_sub hi (hi'.const_mul 2), integral_const_mul]
      unfold H prodW
      dsimp [k]
      ring
    have hq : mass μ (j+1) / k ^ (2.04 : ℝ) ≤ m j := by
      unfold m
      rw [show (j:ℝ)+1 = k by simp [k]]
      exact div_le_div_of_nonneg_right (hμ _) (by positivity)
    obtain ⟨hgen, hsharp⟩ := scaled_bound hB (hm0 μ (j+1)) hak hbnd htail
    have hsecond : H μ (2*a) j * (a*k) ^ (2.04 : ℝ) ≤ C^2 * mass μ (j+1) := by
      apply (le_div_iff₀ (by positivity : 0 < (a*k) ^ (2.04 : ℝ))).mp
      rw [mul_div_right_comm]
      exact htail' (a*k) hak (by linarith)
    have h1 : a * H μ a j ≤ 5*C^2*B^2*Real.exp (-1.04*τ)*m j :=
      (decay_bound hk0 hgen).trans (mul_le_mul_of_nonneg_left hq (by positivity))
    have h2 : a * H μ (2*a) j ≤ C^2*Real.exp (-1.04*τ)*m j :=
      (decay_bound hk0 hsecond).trans (mul_le_mul_of_nonneg_left hq (by positivity))
    have hn1 : 0 ≤ a * H μ a j := mul_nonneg ha0.le hp
    have hn2 : 0 ≤ a * H μ (2*a) j := mul_nonneg ha0.le hp'
    constructor
    · rw [heq, abs_le]
      have h3 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hB)
        (show 0 ≤ C^2*Real.exp (-1.04*τ)*m j from
          mul_nonneg (by positivity) (hm j))
      constructor <;> linarith only [hn1, hn2, h1, h2, h3]
    intro hzero
    subst τ
    simp only [a, Real.exp_zero, mul_zero, mul_one, one_mul] at heq h2 hn1 hn2 hsharp
    rw [heq]
    have hpos := mul_nonneg (show 0 ≤ 5*C^2 by positivity) (hm j)
    by_cases hj : j = 0
    · subst j
      have hh : H μ 1 0 ≤ C^2*B^2*mass μ 1 := by
        simpa only [a, Real.exp_zero] using hbnd
      simp only [ite_true]
      constructor <;> linarith only [h2, hn2, hh, hpos]
    · have hk2 : 2 ≤ k := by
        unfold k
        exact_mod_cast (show 2 ≤ j+1 by omega)
      have hs : H μ 1 j ≤ 5*C^2*m j := by
        apply le_trans _ (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 5*C^2))
        rw [← mul_div_assoc]
        apply (le_div_iff₀ (by positivity)).mpr
        exact hsharp hk2
      simp only [ite_eq_right hj]
      constructor <;> linarith only [h2, hn2, hn1, hs]
  have rowD := row D (fun k => (hfin k).1) (fun k => le_add_of_nonneg_right (hm0 P k))
  have rowP := row P (fun k => (hfin k).2) (fun k => le_add_of_nonneg_left (hm0 D k))
  have bound (μ : ℕ → Measure ℝ) (τ : ℝ)
      (hh : ∀ j, |J μ τ j| ≤ 5*C^2*B^2*Real.exp (-1.04*τ) * m j) :
      Summable (J μ τ) ∧ |U μ τ| ≤ 5*C^2*B^2*Real.exp (-1.04*τ)*T := by
    let A := 5*C^2*B^2*Real.exp (-1.04*τ)
    have hn (j : ℕ) : ‖J μ τ j‖ ≤ A * m j := by rw [Real.norm_eq_abs]; exact hh j
    have hs : Summable (J μ τ) := Summable.of_norm_bounded (hsum.mul_left A) hn
    refine ⟨hs, ?_⟩
    rw [← Real.norm_eq_abs]
    apply (norm_tsum_le_tsum_norm hs.norm).trans
    apply (hs.norm.tsum_le_tsum hn (hsum.mul_left A)).trans
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hT (by unfold A; positivity)
  have bdD (τ : ℝ) (hτ : 0 ≤ τ) := bound D τ (fun j => (rowD τ hτ j).1)
  have bdP (τ : ℝ) (hτ : 0 ≤ τ) := bound P τ (fun j => (rowP τ hτ j).1)
  refine ⟨?_, ?_, ?_⟩
  · have hh : c*B ≤ H P 1 0 := by simpa [H, prodW] using hP
    have low : H P 1 0 - 2*C^2*(∑' j, m j) ≤ U P 0 :=
      hasSum_le (fun j => ((rowP 0 le_rfl j).2 rfl).1)
        ((hasSum_ite_eq (0 : ℕ) (H P 1 0)).sub (hsum.hasSum.mul_left (2*C^2)))
        (bdP 0 le_rfl).1.hasSum
    have ht' := mul_le_mul_of_nonneg_left hT (sq_nonneg C)
    linarith only [low, hh, ht', hbudget, mul_pos hc hb]
  · have up : U D 0 ≤ C^2*B^2*mass D 1 + 5*C^2*(∑' j, m j) :=
      hasSum_le (fun j => ((rowD 0 le_rfl j).2 rfl).2)
        (bdD 0 le_rfl).1.hasSum
        ((hasSum_ite_eq (0 : ℕ) (C^2*B^2*mass D 1)).add (hsum.hasSum.mul_left (5*C^2)))
    apply up.trans
    rw [add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left hT (by positivity))
      (mul_le_mul_of_nonneg_left hD (by positivity))
  · intro τ hτ
    obtain ⟨hsD, huD⟩ := bdD τ hτ
    obtain ⟨hsP, huP⟩ := bdP τ hτ
    refine ⟨hsD, hsP, ?_⟩
    have hT0 := (tsum_nonneg hm).trans hT
    have hp : 0 ≤ C^2*B^2*T*Real.exp (-1.04*τ) := by positivity
    linarith only [huD, huP, hp]
