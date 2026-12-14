import Conjectures.Goldbach.Ogp12ErdosDistinct.Moments

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset Filter Topology
noncomputable section

def Endpoint (θ : ℝ) : Prop := ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ → ℕ,
  ∑ q ∈ moduli X θ, err X q (c q) ≤ X / Real.log X ^ j

def Varying (θ : ℝ) : Prop := ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (c : ℕ → ℕ) (y : ℕ → ℝ),
  (∀ q ∈ moduli X θ, 0 ≤ y q ∧ y q ≤ X) →
  ∑ q ∈ moduli X θ, err (y q) q (c q) ≤ X / Real.log X ^ j

lemma zero_err (q c : ℕ) : err 0 q c = 0 := by
  have h : pairs 0 q c = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    simpa using norm_mem hz
  simp [err, mass, h, mainTerm, area_zero]

def node (X : ℝ) (N i : ℕ) : ℝ := (i : ℝ) * X / N

lemma node_range {X : ℝ} (hx : 0 < X) {N : ℕ} (hn : 1 ≤ N) {i : ℕ} (hi : i ∈ range (N + 1)) :
    node X N i = 0 ∨ X / N ≤ node X N i ∧ node X N i ≤ X := by
  rcases i.eq_zero_or_pos with rfl | hi'
  · left; simp [node]
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  right
  constructor
  · exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hx.le (Nat.one_le_cast.mpr hi')) hn'.le
  · rw [node, div_le_iff₀ hn', mul_comm X]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))) hx.le

lemma node_cover {X y : ℝ} (hx : 0 < X) (hy : 0 ≤ y) (hyX : y ≤ X) {N : ℕ} (hn : 1 ≤ N) :
    ∃ i ∈ range (N + 1), ∃ j ∈ range (N + 1),
      node X N i ≤ y ∧ y ≤ node X N j ∧ node X N j - node X N i ≤ X / N := by
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  let r := y * N / X
  have hr : 0 ≤ r := by unfold r; positivity
  have hrN : r ≤ N := (div_le_iff₀ hx).mpr (by rw [mul_comm (N : ℝ)]; gcongr)
  have hl := Nat.floor_le hr
  have hu := Nat.le_ceil r
  refine ⟨⌊r⌋₊, mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp (hl.trans hrN))),
    ⌈r⌉₊, mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_le.mpr hrN)), ?_, ?_, ?_⟩
  · rw [node, div_le_iff₀ hn']
    exact (le_div_iff₀ hx).mp hl
  · rw [node, le_div_iff₀ hn']
    exact (div_le_iff₀ hx).mp hu
  · rw [node, node, ← sub_div, ← sub_mul]
    apply div_le_div_of_nonneg_right _ hn'.le
    apply mul_le_of_le_one_left hx.le
    have hh : ⌈r⌉₊ ≤ ⌊r⌋₊ + 1 := Nat.ceil_le.mpr (by
      push_cast; exact (Nat.lt_floor_add_one r).le)
    have hr' := (Nat.cast_le (α := ℝ)).mpr hh
    push_cast at hr'
    linarith

lemma mesh_single {X y : ℝ} (hx : 0 < X) (hy : 0 ≤ y) (hyX : y ≤ X) {N q : ℕ}
    (hn : 1 ≤ N) (hq : 1 ≤ q) (c : ℕ) : err y q c ≤
    2 * (∑ i ∈ range (N + 1), err (node X N i) q c) + total X q c / N := by
  obtain ⟨i, hi, j, hj, hl, hu, hd⟩ := node_cover hx hy hyX hn
  have h (k : ℕ) (hk : k ∈ range (N + 1)) :
      err (node X N k) q c ≤ ∑ i ∈ range (N + 1), err (node X N i) q c :=
    single_le_sum (f := fun r => err (node X N r) q c) (fun _ _ => abs_nonneg _) hk
  have hdiff : mainTerm (node X N j) q c - mainTerm (node X N i) q c ≤ total X q c / N := by
    have hi0 : 0 ≤ node X N i := by unfold node; positivity
    have ha := (area_increment hi0 (hl.trans hu)).trans (mul_le_mul_of_nonneg_left hd Real.pi_pos.le)
    rw [total, mainTerm, mainTerm, ← mul_sub, mul_assoc]
    refine (mul_le_mul_of_nonneg_left ha (density_nonneg hq c)).trans ?_
    rw [← mul_div_assoc]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (mass_nonneg _ _ _)) (by positivity)
  have hsum : 0 ≤ ∑ i ∈ range (N + 1), err (node X N i) q c := sum_nonneg fun _ _ => abs_nonneg _
  have hlow := (abs_le.mp (h i hi)).1
  have hhigh := (abs_le.mp (h j hj)).2
  rw [err, abs_le]
  constructor
  · linarith only [hlow, hdiff, hsum, mass_mono q c hl, main_mono hq c hu]
  · linarith only [hhigh, hdiff, hsum, mass_mono q c hu, main_mono hq c hl]

lemma mesh_sum {X θ : ℝ} (hx : 0 < X) {N : ℕ} (hn : 1 ≤ N)
    (c : ℕ → ℕ) (y : ℕ → ℝ) (hy : ∀ q ∈ moduli X θ, 0 ≤ y q ∧ y q ≤ X) :
    ∑ q ∈ moduli X θ, err (y q) q (c q) ≤
      2 * (∑ i ∈ range (N + 1), ∑ q ∈ moduli X θ, err (node X N i) q (c q)) +
      (∑ q ∈ moduli X θ, total X q (c q)) / N := by
  rw [sum_comm (s := range (N + 1)), mul_sum, sum_div, ← sum_add_distrib]
  exact sum_le_sum fun q hq => mesh_single hx (hy q hq).1 (hy q hq).2 hn (mem_Icc.mp hq).1 (c q)

theorem endpoint_transfer {θ η ξ : ℝ} (hη : 0 < η) (hξ : 0 ≤ ξ) (hθ : θ ≤ η * ξ)
    (h : Endpoint ξ) (j : ℕ) : ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, X ^ η ≤ Y → Y ≤ X →
      ∀ c : ℕ → ℕ, ∑ q ∈ moduli X θ, err Y q (c q) ≤ X / Real.log X ^ j := by
  obtain ⟨T, ht⟩ := eventually_atTop.mp (h (j + 1))
  filter_upwards [eventually_gt_atTop 1, log_large 1, log_large ((η ^ (j + 1))⁻¹),
    (tendsto_rpow_atTop hη).eventually (eventually_ge_atTop T)] with X hx hl hl' hT
  intro Y hy hyX c
  have hx' : 0 < X := by linarith
  have hl₀ : 0 < Real.log X := by linarith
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
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans ?_
  refine (ht Y (hT.trans hy) c).trans ?_
  exact (div_le_div_of_nonneg_right hyX ((pow_pos hl₀ j).le.trans hpow)).trans
    (div_le_div_of_nonneg_left hx'.le (pow_pos hl₀ _) hpow)

lemma mesh_algebra {X L N : ℝ} (hx : 0 < X) (hl : 7 ≤ L) (k j m : ℕ) (hm : m = k + j + 1)
    (hn : L ^ m ≤ N) (hn' : N + 1 ≤ 3 * L ^ m) :
    2 * ((N + 1) * (X / L ^ (m + j + 1))) + X * L ^ k / N ≤ X / L ^ j := by
  have hl' : 0 < L := by linarith
  calc
    _ ≤ 2 * ((3 * L ^ m) * (X / L ^ (m + j + 1))) + X * L ^ k / L ^ m := by gcongr
    _ = 7 * X / L ^ (j + 1) := by
      rw [Nat.add_assoc m, pow_add L m, hm, Nat.add_assoc k, pow_add L k]
      field_simp
      ring
    _ ≤ _ := by rw [pow_succ]; field_simp; linarith

theorem varying_of_endpoint {θ η ξ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hη : 0 < η)
    (hη' : η < 1) (hξ : 0 ≤ ξ) (hle : θ ≤ η * ξ) (h : Endpoint ξ) : Varying θ := by
  obtain ⟨k, hk⟩ := total_moment
  intro j
  let m := k + j + 1
  filter_upwards [eventually_gt_atTop 1, log_large 7, hk, power_saving hη' 3 m 0,
    endpoint_transfer hη hξ hle h (m + j + 1)] with X hx hl htot hpow he
  intro c y hy
  let N := ⌊Real.log X ^ m⌋₊ + 1
  have hx' : 0 < X := by linarith
  have hl' : 0 < Real.log X := by linarith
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
  obtain ⟨hq, hqx⟩ := modulus_range hx.le hθ hθ'
  have ht := htot _ hq hqx c
  refine (mesh_sum hx' hn c y hy).trans (le_trans ?_ (mesh_algebra hx' hl k j m rfl hn₁ hn₂))
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (div_le_div_of_nonneg_right ht hn'.le)
  refine le_trans (b := ∑ _i ∈ range (N + 1), X / Real.log X ^ (m + j + 1)) ?_
    (le_of_eq (by rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]))
  refine sum_le_sum fun i hi => ?_
  rcases node_range hx' hn hi with hz | ⟨hlow, hupp⟩
  · simp only [hz, zero_err, sum_const_zero]; positivity
  · exact he _ (hr.trans hlow) hupp c

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
