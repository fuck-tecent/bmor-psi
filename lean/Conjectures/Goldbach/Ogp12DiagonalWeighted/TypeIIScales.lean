import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIIEnergy

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset Filter Topology
noncomputable section

structure Scales (X R A B F L : ℝ) : Prop where
  log : 1000000 ≤ L
  big : L ^ 1000 ≤ F
  side : F ^ 5 ≤ B
  moduli : 1 ≤ R
  width : F ^ 100 * R * B ≤ A
  fourth : F ^ 100 * R ^ 4 ≤ A * B
  size : A ^ 2 * B ^ 2 = X
  divisor : ∀ u : ℕ, 0 < u → (u : ℝ) ≤ X → tau u ≤ F
  quarter : ∀ u : ℕ, 0 < u → (u : ℝ) ≤ X → tau u ^ 4 ≤ L * u
  logs : 1 + Real.log X ≤ L

variable {X R A B F L : ℝ}

lemma pow_coeff {C : ℝ} {i j : ℕ} (hl : 1000000 ≤ L) (hc : C ≤ 1000000) (hij : i < j) :
    C * L ^ i ≤ L ^ j := by
  have h₁ : 1 ≤ L := by linarith
  exact (mul_le_mul_of_nonneg_right (hc.trans hl) (by positivity : 0 ≤ L ^ i)).trans
    ((pow_succ' L i).symm.le.trans (pow_le_pow_right₀ h₁ hij))

lemma Scales.log_one (s : Scales X R A B F L) : 1 ≤ L := by linarith [s.log]

lemma Scales.large (s : Scales X R A B F L) : L ≤ F :=
  (le_self_pow₀ s.log_one (by decide : (1000 : ℕ) ≠ 0)).trans s.big

lemma Scales.ones (s : Scales X R A B F L) :
    1 ≤ L ∧ 1 ≤ F ∧ 1 ≤ B ∧ 1 ≤ R ∧ 1 ≤ A ∧ 1 ≤ X := by
  have hl := s.log_one
  have hf := hl.trans s.large
  have hb := (one_le_pow₀ hf).trans s.side
  have hr := s.moduli
  have ha := (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hf) hr) hb).trans s.width
  exact ⟨hl, hf, hb, hr, ha,
    s.size ▸ one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) (one_le_pow₀ hb)⟩

lemma Scales.absorb (s : Scales X R A B F L) (i j k : ℕ) (C : ℝ) (hc : C ≤ 1000000)
    (hi : i < 1000) (hj : j < k) : C * L ^ i * F ^ j ≤ F ^ k := by
  have hf := s.log_one.trans s.large
  exact (mul_le_mul_of_nonneg_right ((pow_coeff s.log hc hi).trans s.big)
    (by positivity : 0 ≤ F ^ j)).trans
    ((pow_succ' F j).symm.le.trans (pow_le_pow_right₀ hf hj))

lemma Scales.small (s : Scales X R A B F L) : F ^ 4 * R ^ 2 ≤ X := by
  obtain ⟨_, hf, hb, hr, ha, _⟩ := s.ones
  calc
    _ = (F ^ 2 * R) ^ 2 := by ring
    _ ≤ A ^ 2 * B ^ 2 := by
      refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg A) (one_le_pow₀ hb))
      refine pow_le_pow_left₀ (by positivity) (le_trans ?_ s.width) _
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ F ^ 100 * R) hb)
      gcongr; norm_num
    _ = _ := s.size

def packetWidth (R A B L : ℝ) : ℝ := L * R * B / A

lemma Scales.width_le (s : Scales X R A B F L) : packetWidth R A B L ≤ 1 := by
  obtain ⟨hl, hf, hb, hr, ha, _⟩ := s.ones
  rw [packetWidth, div_le_iff₀ (by positivity), one_mul]
  exact le_trans (by gcongr; exact s.large.trans (le_self_pow₀ hf (by decide))) s.width

lemma Scales.mid_size (s : Scales X R A B F L) (h : B ≤ R * L ^ 16) : F ^ 90 * R ^ 3 ≤ A := by
  obtain ⟨hl, hf, hb, hr, ha, _⟩ := s.ones
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < B)).mp
  calc
    _ ≤ F ^ 90 * R ^ 3 * (R * L ^ 16) := by gcongr
    _ ≤ F ^ 100 * R ^ 4 := by
      linarith only [mul_le_mul_of_nonneg_right
        (s.absorb 16 90 100 1 (by norm_num) (by decide) (by decide))
        (by positivity : 0 ≤ R ^ 4)]
    _ ≤ _ := s.fourth

set_option maxRecDepth 4096 in
lemma Scales.low_bound (s : Scales X R A B F L) {u h : ℕ} (hu : 0 < u)
    (hu' : (u : ℝ) ≤ F ^ 4 * R ^ 2) (hh : 1 ≤ h)
    (he : (u : ℝ) ≤ 18 * L ^ 20 * (h : ℝ) ^ 2 ∨ B ^ 2 ≤ 2 * L ^ 20 * (h : ℝ)) :
    L ^ 20 * tau u ≤ (h : ℝ) ∨ (u : ℝ) ≤ L ^ 320 ∧ (h : ℝ) ≤ L ^ 140 := by
  obtain ⟨hl, hf, hb, _, _, _⟩ := s.ones
  have ht := s.divisor _ hu (hu'.trans s.small)
  have hh' : 0 < (h : ℝ) := by positivity
  rcases he with h₁ | h₁
  · rcases le_or_gt (h : ℝ) (L ^ 140) with h₂ | h₂
    · right; refine ⟨h₁.trans ?_, h₂⟩
      calc
        _ ≤ 18 * L ^ 20 * (L ^ 140) ^ 2 := by gcongr
        _ = 18 * L ^ 300 := by ring
        _ ≤ _ := pow_coeff s.log (by norm_num) (by decide)
    left
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) hh'.le
    rw [mul_pow]
    calc
      _ ≤ (L ^ 20) ^ 4 * (L * (18 * L ^ 20 * (h : ℝ) ^ 2)) := by
        exact mul_le_mul_of_nonneg_left
          ((s.quarter u hu (hu'.trans s.small)).trans
            (mul_le_mul_of_nonneg_left h₁ (by positivity)))
          (by positivity)
      _ = 18 * L ^ 101 * (h : ℝ) ^ 2 := by ring
      _ ≤ (h : ℝ) ^ 2 * (h : ℝ) ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          ((pow_coeff s.log (by norm_num) (by decide : 101 < 140)).trans
            (h₂.le.trans (le_self_pow₀ (Nat.one_le_cast.mpr hh) (by decide)))) (sq_nonneg _)
      _ = _ := by ring
  · left
    have he : 2 * L ^ 40 * F ^ 1 ≤ F ^ 5 :=
      s.absorb 40 1 5 2 (by norm_num) (by decide) (by decide)
    rw [pow_one] at he
    have he' := (he.trans s.side).trans (le_self_pow₀ hb (by decide : (2 : ℕ) ≠ 0))
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * L ^ 20)).mp
    linarith only [he', h₁, mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * L ^ 40)]

lemma logarithmic_power {δ : ℝ} (hδ : 0 < δ) (C : ℝ) (j : ℕ) :
    ∀ᶠ X : ℝ in atTop, C * Real.log X ^ j ≤ X ^ δ := by
  have h : Tendsto (fun X : ℝ => C * (Real.log X ^ j / X ^ δ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Real.rpow_natCast] using (tendsto_const_nhds (x := C)).mul
      (isLittleO_log_rpow_rpow_atTop (↑j) hδ).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop 0, (tendsto_order.mp h).2 1 zero_lt_one] with X hx he
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at he
  exact he.le

lemma small_divisors {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, 0 < n →
    (n : ℝ) ≤ X → tau n ≤ X ^ δ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / δ)
  have hk' : 0 < k := Nat.cast_pos.mp ((by positivity : 0 < 2 / δ).trans hk)
  let j := 2 ^ k
  filter_upwards [eventually_gt_atTop 1, log_large 1, logarithmic_power zero_lt_one (2 ^ j) j]
    with X hx hl he
  intro n hn hn'
  rw [Real.rpow_one] at he
  have h : (1 + Real.log X) ^ j ≤ X := by
    rw [← mul_pow] at he
    exact (pow_le_pow_left₀ (by linarith) (by linarith : 1 + Real.log X ≤ 2 * Real.log X) j).trans he
  have hx' : 0 < X := by linarith
  apply le_of_pow_le_pow_left₀ hk'.ne' (by positivity)
  calc
    _ ≤ ∑ i ∈ Icc 1 ⌊X⌋₊, tau i ^ k := single_le_sum (fun i _ => by unfold tau; positivity)
      (mem_Icc.mpr ⟨hn, Nat.le_floor hn'⟩)
    _ ≤ X * (1 + Real.log X) ^ j := tau_moment hx.le k
    _ ≤ X ^ (2 : ℝ) := by rw [Real.rpow_two, sq]; exact mul_le_mul_of_nonneg_left h hx'.le
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hx'.le]
      exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith [(div_lt_iff₀ hδ).mp hk])

lemma log_dominate (a C : ℝ) {i j : ℕ} (hij : i < j) :
    ∀ᶠ X : ℝ in atTop, C * (a + Real.log X) ^ i ≤ Real.log X ^ j := by
  filter_upwards [log_large 1, log_large |a|, log_large (C * 2 ^ i)] with X hl ha hc
  have hl' : 0 < Real.log X := by linarith
  have ha' := abs_le.mp ha
  have he : 0 ≤ a + Real.log X := by linarith
  rcases le_or_gt C 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans (by positivity)
  calc
    _ ≤ C * (2 * Real.log X) ^ i := by gcongr; linarith
    _ = C * 2 ^ i * Real.log X ^ i := by rw [mul_pow, mul_assoc]
    _ ≤ Real.log X * Real.log X ^ i := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := (pow_succ' _ _).symm.le.trans (pow_le_pow_right₀ hl hij)

def slack (θ : ℝ) : ℝ := (1 / 8 - θ) / 1000

structure Ambient (X θ G F L : ℝ) : Prop where
  size : 1 ≤ X
  logs : 1 ≤ Real.log X
  fine : 2 ≤ G
  cutoff : G ^ 4 ≤ L
  large : 1000000 ≤ L
  big : L ^ 1000 ≤ F
  scale : F = X ^ slack θ
  minor : ∀ u : ℕ, 0 < u → (u : ℝ) ≤ X → tau u ≤ F
  quarter : ∀ u : ℕ, 0 < u → (u : ℝ) ≤ X → tau u ^ 4 ≤ L * u
  log : 66 * Real.log X ≤ L

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma ambient {θ : ℝ} (hθ : θ < 1 / 8) {j : ℕ} (hj : 300 ≤ j) : ∀ᶠ X : ℝ in atTop,
    Ambient X θ (Real.log X ^ j) (X ^ slack θ) ((Real.log X ^ j) ^ 24) := by
  have hδ : 0 < slack θ := by unfold slack; linarith
  filter_upwards [eventually_gt_atTop 1, log_large 1000000, small_divisors hδ,
    logarithmic_power hδ 1 (j * 24 * 1000),
    log_dominate 1 1 (by omega : 16 < j * 24)] with X hx hl hs he hq
  have hl' : 1 ≤ Real.log X := by linarith
  have hx' : 0 < X := by linarith
  have hj₁ : Real.log X ≤ Real.log X ^ j := le_self_pow₀ hl' (by omega)
  have hj₂ : Real.log X ^ j ≤ (Real.log X ^ j) ^ 24 :=
    le_self_pow₀ (one_le_pow₀ hl') (by decide)
  rw [one_mul, pow_mul, pow_mul] at he
  rw [one_mul, pow_mul] at hq
  refine ⟨hx.le, hl', by linarith, pow_le_pow_right₀ (one_le_pow₀ hl') (by decide),
    hl.trans (hj₁.trans hj₂), he, rfl, hs, ?_, ?_⟩
  · intro u hu hu'
    have hi : 1 ≤ ⌊X⌋₊ := Nat.floor_pos.mpr hx.le
    have h : tau u ^ 4 / u ≤ (1 + Real.log ⌊X⌋₊) ^ 16 :=
      le_trans (single_le_sum (f := fun n => tau n ^ 4 / n)
        (fun n _ => by unfold tau; positivity)
        (mem_Icc.mpr ⟨hu, Nat.le_floor hu'⟩)) (harmonic_majorant hi 4)
    apply (div_le_iff₀ (by positivity : 0 < (u : ℝ))).mp
    have hlog := Real.log_nonneg (Nat.one_le_cast.mpr hi : 1 ≤ (⌊X⌋₊ : ℝ))
    exact h.trans ((pow_le_pow_left₀ (by positivity) (add_le_add_right (Real.log_le_log
      (by positivity) (Nat.floor_le hx'.le)) 1) 16).trans hq)
  · have he' : 66 * Real.log X ≤ Real.log X ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hl]) (by linarith only [hl])
    exact he'.trans ((pow_le_pow_right₀ hl' (by omega : 2 ≤ j)).trans hj₂)

lemma ambient_with_const {θ : ℝ} (hθ : θ < 1 / 8) {j : ℕ} (hj : 300 ≤ j) (C : ℝ) :
    ∀ᶠ X : ℝ in atTop,
      Ambient X θ (Real.log X ^ j) (X ^ slack θ) ((Real.log X ^ j) ^ 24) ∧
      C ≤ Real.log X ^ j := by
  filter_upwards [ambient hθ hj, log_large (max 1 C)] with X hA hC
  have hl1 : 1 ≤ Real.log X := (le_max_left 1 C).trans hC
  exact ⟨hA, (le_max_right 1 C).trans (hC.trans (le_self_pow₀ hl1 (by omega)))⟩

lemma Ambient.scales {θ G : ℝ} (e : Ambient X θ G F L) (hθ : θ < 1 / 8)
    (hr : 1 ≤ R) (hr' : R ≤ X ^ θ) (ha : 0 < A) (hb : 0 < B)
    (hsize : A ^ 2 * B ^ 2 = X) (hlo : X ^ (1 / 8 - θ) ≤ B ^ 2)
    (hhi : B ^ 2 ≤ X ^ (3 / 8 : ℝ)) :
    Scales X R A B F L ∧ X ^ (1 / 2 : ℝ) ≤ A ^ 2 := by
  have hx := e.size
  have hx' : 0 < X := by linarith
  have hB : B ≤ X ^ (3 / 16 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rwa [← Real.rpow_mul_natCast hx'.le, show (3 / 16 : ℝ) * (↑(2 : ℕ) : ℝ) = 3 / 8 by norm_num]
  have hA : X ^ (5 / 16 : ℝ) ≤ A := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) ha.le
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < B ^ 2)).mp
    rw [hsize, ← Real.rpow_mul_natCast hx'.le]
    refine (mul_le_mul_of_nonneg_left hhi
      (by positivity : 0 ≤ X ^ ((5 / 16 : ℝ) * (↑(2 : ℕ) : ℝ)))).trans_eq ?_
    rw [← Real.rpow_add hx',
      show (5 / 16 : ℝ) * (↑(2 : ℕ) : ℝ) + 3 / 8 = 1 by norm_num, Real.rpow_one]
  have hAB : A * B = X ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← hsize, ← mul_pow, Real.sqrt_sq (by positivity)]
  refine ⟨⟨e.large, e.big, ?_, hr, ?_, ?_, hsize, e.minor, e.quarter,
    by linarith [e.log, e.logs]⟩, ?_⟩
  · rw [e.scale]
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hb.le
    rw [← pow_mul, ← Real.rpow_mul_natCast hx'.le]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hx (by unfold slack; push_cast; linarith)) hlo
  · rw [e.scale, ← Real.rpow_mul_natCast hx'.le]
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hr' (by positivity)) hB hb.le
      (by positivity)) ?_
    rw [← Real.rpow_add hx', ← Real.rpow_add hx']
    exact (Real.rpow_le_rpow_of_exponent_le hx (by unfold slack; push_cast; linarith)).trans hA
  · rw [hAB, e.scale, ← Real.rpow_mul_natCast hx'.le]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr' 4)
      (by positivity)) ?_
    rw [← Real.rpow_mul_natCast hx'.le, ← Real.rpow_add hx']
    exact Real.rpow_le_rpow_of_exponent_le hx (by unfold slack; push_cast; linarith)
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hA 2)
    rw [← Real.rpow_mul_natCast hx'.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

-- Logarithmic binning (general exponent `k`, instantiated at `k = 8` and `k = 12`)

def binK (k : ℕ) (G : ℝ) (n : ℕ) : ℕ := ⌊G ^ k * Real.log n⌋₊

def binsK (k : ℕ) (X G : ℝ) : Finset ℕ := range (⌊G ^ k * Real.log X⌋₊ + 1)

lemma binK_mem (k : ℕ) {G : ℝ} (hg : 0 ≤ G) {n : ℕ} (hn : 0 < n) (hn' : (n : ℝ) ≤ X) :
    binK k G n ∈ binsK k X G :=
  mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) hn') (by positivity))))

lemma binK_lower (k : ℕ) {G : ℝ} (hg : 0 < G) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (he : binK k G m = binK k G n) :
    (n : ℝ) - n / G ^ k ≤ m := by
  have hp : 0 < (n : ℝ) := by positivity
  have hm' : 0 < (m : ℝ) := by positivity
  have h₁ := Nat.lt_floor_add_one (G ^ k * Real.log n)
  unfold binK at he
  rw [← he] at h₁
  have h₂ := Nat.floor_le (mul_nonneg (by positivity : 0 ≤ G ^ k)
    (Real.log_nonneg (Nat.one_le_cast.mpr hm : 1 ≤ (m : ℝ))))
  have h₃ := Real.log_le_sub_one_of_pos (div_pos hm' hp)
  rw [Real.log_div hm'.ne' hp.ne', le_sub_iff_add_le, le_div_iff₀ hp] at h₃
  rw [sub_le_comm, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ G ^ k),
    mul_lt_mul_of_pos_right h₁ hp, mul_le_mul_of_nonneg_right h₂ hp.le]

lemma binsK_size (k : ℕ) {G : ℝ} (hg : 1 ≤ G) (hl : 0 ≤ Real.log X) (hl' : Real.log X ≤ G) :
    ((binsK k X G).card : ℝ) ≤ 2 * G ^ (k + 1) := by
  rw [binsK, card_range, Nat.cast_add, Nat.cast_one]
  have h := (Nat.floor_le (by positivity : 0 ≤ G ^ k * Real.log X)).trans
    (mul_le_mul_of_nonneg_left hl' (by positivity))
  rw [← pow_succ] at h
  linarith [one_le_pow₀ hg (n := k + 1)]

def bin (G : ℝ) (n : ℕ) : ℕ := binK 12 G n
def bins (X G : ℝ) : Finset ℕ := binsK 12 X G

lemma bin_mem {G : ℝ} (hg : 0 ≤ G) {n : ℕ} (hn : 0 < n) (hn' : (n : ℝ) ≤ X) : bin G n ∈ bins X G :=
  binK_mem 12 hg hn hn'

lemma bin_lower {G : ℝ} (hg : 0 < G) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (he : bin G m = bin G n) : (n : ℝ) - n / G ^ 12 ≤ m :=
  binK_lower 12 hg hm hn he

lemma bins_size {G : ℝ} (hg : 1 ≤ G) (hl : 0 ≤ Real.log X) (hl' : Real.log X ≤ G) :
    ((bins X G).card : ℝ) ≤ 2 * G ^ 13 :=
  binsK_size 12 hg hl hl'

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
