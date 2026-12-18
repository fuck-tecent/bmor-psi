import Mathlib
import Conjectures.Erdos.P1101.BlockSampling
import Conjectures.Erdos.P1101.BlockEnergy
import Conjectures.Erdos.P1101.BlockLattice
import Conjectures.Erdos.P1101.TensorRecords

open scoped Classical BigOperators
open Filter

namespace Conjectures.Erdos.P1101
noncomputable section

variable {K m j d s r : ℕ} {δ ξ α : ℝ} {U Q : Finset ℕ}

namespace GeoParams

def rVal (K : ℕ) := 4 * K

def gVal (K : ℕ) := exclusionRate (rVal K)

def gammaVal (K : ℕ) := gVal K / (32 * (rVal K : ℝ))

def JVal (K : ℕ) := ⌊(K : ℝ) / gammaVal K⌋₊ + 1

def epsVal (K : ℕ) (δ : ℝ) := min δ 1 / ((4 : ℝ) ^ (JVal K + 3) * ((JVal K + 1 : ℕ) : ℝ))

def aVal (K : ℕ) := 1 / (1000 * ((JVal K + 1 : ℕ) : ℝ) ^ 2)

def thetaVal (K : ℕ) := 2 * aVal K * (JVal K : ℝ)

def HVal (K : ℕ) (δ : ℝ) := max (16 * (JVal K + 2)) ⌈(K : ℝ) / (aVal K * epsVal K δ)⌉₊

def DVal (K : ℕ) (δ : ℝ) := max 4 ⌈64 * (K : ℝ) * (HVal K δ : ℝ) / gVal K⌉₊

def MVal (K : ℕ) (δ : ℝ) := max 1 ⌈1000 * (K : ℝ) * (HVal K δ : ℝ) * ((DVal K δ : ℝ) ^ JVal K)⌉₊

def betaVal (K : ℕ) (δ : ℝ) := gVal K / (128 * (MVal K δ : ℝ))

def cStarVal (K : ℕ) (δ : ℝ) := gVal K / (16 * (MVal K δ : ℝ))

theorem r_pos (hK : 1 ≤ K) : 0 < rVal K := by unfold rVal; omega

theorem g_pos (K : ℕ) : 0 < gVal K := by unfold gVal exclusionRate; positivity

theorem gamma_pos (hK : 1 ≤ K) : 0 < gammaVal K :=
  div_pos (g_pos K) (mul_pos (by norm_num) (Nat.cast_pos.mpr (r_pos hK)))

theorem J_pos (K : ℕ) : 1 ≤ JVal K := Nat.succ_pos _

theorem eps_pos (K : ℕ) (hδ : 0 < δ) : 0 < epsVal K δ := by unfold epsVal; positivity

theorem a_pos (K : ℕ) : 0 < aVal K := by unfold aVal; positivity

theorem theta_pos (K : ℕ) : 0 < thetaVal K :=
  mul_pos (mul_pos (by norm_num) (a_pos K)) (Nat.cast_pos.mpr (J_pos K))

theorem H_lower (K : ℕ) (δ : ℝ) : 16 * (JVal K + 2) ≤ HVal K δ := le_max_left _ _

theorem D_lower (K : ℕ) (δ : ℝ) : 4 ≤ DVal K δ := le_max_left _ _

theorem M_pos (K : ℕ) (δ : ℝ) : 1 ≤ MVal K δ := le_max_left _ _

theorem H_pos (K : ℕ) (δ : ℝ) : 0 < HVal K δ := by have := H_lower K δ; omega

theorem D_pos (K : ℕ) (δ : ℝ) : 0 < DVal K δ := by have := D_lower K δ; omega

theorem beta_pos (K : ℕ) (δ : ℝ) : 0 < betaVal K δ :=
  div_pos (g_pos K) (mul_pos (by norm_num) (Nat.cast_pos.mpr (M_pos K δ)))

theorem cStar_pos (K : ℕ) (δ : ℝ) : 0 < cStarVal K δ :=
  div_pos (g_pos K) (mul_pos (by norm_num) (Nat.cast_pos.mpr (M_pos K δ)))

theorem M_lower (K : ℕ) (δ : ℝ) : 1000 * K * HVal K δ * DVal K δ ^ JVal K ≤ MVal K δ := by
  refine le_trans ?_ (le_max_right _ _)
  exact_mod_cast Nat.le_ceil (1000 * (K : ℝ) * (HVal K δ : ℝ) * (DVal K δ : ℝ) ^ JVal K)

def sched (hK : 1 ≤ K) (hm : 2 * MVal K δ ≤ m) : BlockSchedule where
  J := JVal K
  D := DVal K δ
  H := HVal K δ
  M := MVal K δ
  m := m
  K := K
  hK := hK
  hD := D_lower K δ
  hH := H_lower K δ
  hM := M_lower K δ
  hm := hm

theorem gamma_mul_J (hK : 1 ≤ K) : (K : ℝ) < gammaVal K * (JVal K : ℝ) := by
  rw [mul_comm, ← div_lt_iff₀ (gamma_pos hK), JVal, Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _

theorem two_gamma_r (hK : 1 ≤ K) : 2 * gammaVal K * (rVal K : ℝ) = gVal K / 16 := by
  have hr := r_pos hK
  unfold gammaVal
  field_simp
  ring

theorem g_le (K : ℕ) : gVal K ≤ 1 / 1000 := by
  unfold gVal exclusionRate
  apply one_div_le_one_div_of_le (by norm_num)
  exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by simp))

theorem g_small (hK : 1 ≤ K) : gVal K ≤ 1 / 10000 := by
  have hr : (4 : ℝ) ≤ rVal K := by exact_mod_cast (show 4 ≤ rVal K by unfold rVal; omega)
  unfold gVal exclusionRate
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith

theorem a_le (K : ℕ) : aVal K ≤ 1 / 1000 := by
  unfold aVal
  apply one_div_le_one_div_of_le (by norm_num)
  exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by simp))

theorem a_lt_quarter (K : ℕ) : aVal K < 1 / 4 := (a_le K).trans_lt (by norm_num)

theorem theta_bound (K : ℕ) : thetaVal K * ((JVal K + 1 : ℕ) : ℝ) ≤ 1 / 500 := by
  unfold thetaVal aVal
  push_cast
  field_simp
  linarith

theorem theta_depth (hd : d ≤ JVal K + 1) : thetaVal K * (d : ℝ) ≤ 1 / 500 :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (theta_pos K).le).trans (theta_bound K)

theorem radius_nonneg (hd : d ≤ JVal K + 1) : 0 ≤ 1 / 20 - thetaVal K * (d : ℝ) := by
  linarith only [theta_depth hd]

theorem exp_sum_lt (K : ℕ) : gVal K + aVal K * (JVal K : ℝ) + 1 / 2 < 3 / 4 := by
  have ht : thetaVal K ≤ 1 / 500 := by simpa using theta_depth (K := K) (d := 1) (by omega)
  unfold thetaVal at ht
  linarith only [g_le K, ht]

theorem charge_bound (K : ℕ) (hδ : 0 < δ) : (K : ℝ) / ((HVal K δ : ℝ) * aVal K) ≤ epsVal K δ := by
  have hH : (K : ℝ) / (aVal K * epsVal K δ) ≤ (HVal K δ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr (H_pos K δ)) (a_pos K))]
  linarith only [(div_le_iff₀ (mul_pos (a_pos K) (eps_pos K hδ))).mp hH]

theorem D_margin (K : ℕ) (δ : ℝ) :
    2 * (K : ℝ) * (HVal K δ : ℝ) / (DVal K δ : ℝ) ≤ gVal K / 32 := by
  have hD : 64 * (K : ℝ) * (HVal K δ : ℝ) / gVal K ≤ (DVal K δ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  rw [div_le_iff₀ (Nat.cast_pos.mpr (D_pos K δ))]
  linarith only [(div_le_iff₀ (g_pos K)).mp hD]

theorem final_prob_bound (K : ℕ) (hδ : 0 < δ) :
    ((4 : ℝ) ^ (JVal K + 1) * ((JVal K + 1 : ℕ) : ℝ) + (JVal K : ℝ)) * epsVal K δ ≤ δ := by
  have hx : (JVal K : ℝ) ≤ (4 : ℝ) ^ (JVal K + 1) * ((JVal K + 1 : ℕ) : ℝ) := by
    apply le_trans (Nat.cast_le.mpr (Nat.le_succ _))
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  refine le_trans (b := min δ 1) ?_ (min_le_left _ _)
  calc
    _ ≤ ((4 : ℝ) ^ (JVal K + 3) * ((JVal K + 1 : ℕ) : ℝ)) * epsVal K δ := by
      apply mul_le_mul_of_nonneg_right _ (eps_pos K hδ).le
      rw [show JVal K + 3 = (JVal K + 1) + 2 by omega, pow_add (4 : ℝ) (JVal K + 1) 2]
      linarith only [hx, Nat.cast_nonneg (α := ℝ) (JVal K)]
    _ = _ := by unfold epsVal; rw [mul_div_cancel₀ _ (by positivity)]

theorem cStar_eq (K : ℕ) (δ : ℝ) : cStarVal K δ = 8 * betaVal K δ := by
  unfold cStarVal betaVal
  ring

theorem beta_bound (hK : 1 ≤ K) (δ : ℝ) : betaVal K δ ≤ 1 / 1280000 := by
  have hM : (1 : ℝ) ≤ MVal K δ := by exact_mod_cast M_pos K δ
  rw [betaVal, div_le_iff₀ (by positivity)]
  linarith only [g_small hK, hM]

theorem cStar_bound (hK : 1 ≤ K) (δ : ℝ) : cStarVal K δ ≤ 1 / 160000 := by
  rw [cStar_eq]
  linarith only [beta_bound hK δ]

theorem beta_lt_cStar (hK : 1 ≤ K) (δ : ℝ) : 3 * betaVal K δ < 1 / 500 := by
  have hsmall : 3 * betaVal K δ ≤ 3 / 1280000 := by linarith only [beta_bound hK δ]
  exact hsmall.trans_lt (by norm_num)

theorem beta_lt_cost (K : ℕ) (δ : ℝ) : betaVal K δ < cStarVal K δ := by
  rw [cStar_eq]
  linarith only [beta_pos K δ]

theorem initial_margin (hK : 1 ≤ K) (δ : ℝ) :
    cStarVal K δ ≤ 1 / 100 - 1 / 500 - 3 * betaVal K δ := by
  linarith only [beta_lt_cStar hK δ, cStar_bound hK δ]

theorem s_room (B : BlockSchedule) : 4 * B.s_total ≤ B.m := by have := B.s_quarter; omega

theorem all_c_lower (B : BlockSchedule) (j : ℕ) : (B.m : ℝ) / (2 * (B.M : ℝ)) ≤ B.c j := by
  have hM := B.M_pos
  have hD := B.hD
  have hlast : B.c B.J ≤ B.c j := by
    rw [B.c_last, BlockSchedule.c]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact_mod_cast B.c_last_mul.trans (Nat.mul_le_mul_left _ hlast)

theorem initial_charge (B : BlockSchedule) :
    2 * (B.K : ℝ) * (B.H : ℝ) * (B.c 0 : ℝ) ≤ (B.m : ℝ) / 500 := by
  have hK := B.hK
  have hbound := (Nat.le_div_iff_mul_le (by omega : 0 < 500 * B.K)).mp B.initial_bound
  have hreal : 2 * (B.H : ℝ) * B.c 0 * (500 * (B.K : ℝ)) ≤ B.m := by exact_mod_cast hbound
  linarith only [hreal]

theorem vertical_reserve (hd : d ≤ JVal K + 1) (hQ : m ≤ 4 * Q.card) :
    12 / 1000 * (m : ℝ) ≤ (1 / 20 - thetaVal K * d) * (Q.card : ℝ) := by
  have hq : (m : ℝ) ≤ 4 * (Q.card : ℝ) := by exact_mod_cast hQ
  linarith only [hq, mul_le_mul_of_nonneg_right (theta_depth hd) (Nat.cast_nonneg (α := ℝ) Q.card)]

theorem initial_exponent_margin (hK : 1 ≤ K) (hm : 2 * MVal K δ ≤ m)
    (hd : d ≤ JVal K + 1) (hQ : m ≤ 4 * Q.card) :
    cStarVal K δ * m ≤ -3 * betaVal K δ * m - 2 * (K : ℝ) * HVal K δ * (sched hK hm).c 0 +
      (1 / 20 - thetaVal K * d) * (Q.card : ℝ) := by
  have hcharge : 2 * (K : ℝ) * HVal K δ * (sched hK hm).c 0 ≤ (m : ℝ) / 500 :=
    initial_charge (sched hK hm)
  linarith only [vertical_reserve hd hQ, hcharge, Nat.cast_nonneg (α := ℝ) m,
    mul_le_mul_of_nonneg_right (initial_margin hK δ) (Nat.cast_nonneg (α := ℝ) m)]

theorem carry_exponent_margin (hK : 1 ≤ K) {prev curr : ℝ}
    (hprev : (m : ℝ) / (2 * (MVal K δ : ℝ)) ≤ prev) (hstep : curr = prev / DVal K δ) :
    cStarVal K δ * m ≤ -3 * betaVal K δ * m - 2 * (K : ℝ) * HVal K δ * curr +
      (gVal K / 2 - 2 * gammaVal K * rVal K) * prev := by
  have hp : 0 ≤ prev := le_trans (by positivity) hprev
  have hc : 2 * (K : ℝ) * HVal K δ * curr ≤ gVal K / 32 * prev := by
    rw [hstep, ← mul_div_assoc, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (D_margin K δ) hp
  have hg := g_pos K
  rw [two_gamma_r hK, cStar_eq]
  calc
    _ ≤ 23 * betaVal K δ * m := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (beta_pos K δ).le) (Nat.cast_nonneg _)
    _ = -3 * betaVal K δ * m + 13 * gVal K / 32 * ((m : ℝ) / (2 * (MVal K δ : ℝ))) := by
      unfold betaVal
      ring
    _ ≤ -3 * betaVal K δ * m + 13 * gVal K / 32 * prev := by gcongr
    _ ≤ _ := by linarith only [hc]

theorem sched_carry_exponent_margin (hK : 1 ≤ K) (hm : 2 * MVal K δ ≤ m)
    (hj : 1 ≤ j) (hJ : j ≤ JVal K) :
    cStarVal K δ * m ≤ -3 * betaVal K δ * m - 2 * (K : ℝ) * HVal K δ * (sched hK hm).c j +
      (gVal K / 2 - 2 * gammaVal K * rVal K) * (sched hK hm).c (j - 1) := by
  apply carry_exponent_margin hK (all_c_lower (sched hK hm) (j - 1))
  have hprev : j - 1 < (sched hK hm).J := by change j - 1 < JVal K; omega
  have he := (sched hK hm).c_step hprev
  rw [Nat.sub_add_cancel hj] at he
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (D_pos K δ).ne'), mul_comm]
  exact_mod_cast he.symm

def lamExp (K : ℕ) (δ α : ℝ) (m s d : ℕ) :=
  α * s - betaVal K δ * m - 1 - thetaVal K * d

theorem reserve_exponent {cnt block : ℕ} (ha : 0 ≤ α) (haK : α ≤ (K : ℝ))
    (hcnt : cnt ≤ s + 2 * HVal K δ * block) (hsize : cnt ≤ m)
    (hdepth : 1 + thetaVal K * d + 2 * gammaVal K * j ≤ betaVal K δ * m) :
    -3 * betaVal K δ * m - 2 * (K : ℝ) * HVal K δ * block ≤
      lamExp K δ α m s d + (-2 * gammaVal K) * j - (α + betaVal K δ) * cnt := by
  have hcnt' : (cnt : ℝ) ≤ (s : ℝ) + 2 * (HVal K δ : ℝ) * block := by exact_mod_cast hcnt
  unfold lamExp
  linarith only [hdepth, mul_le_mul_of_nonneg_left hcnt' ha,
    mul_le_mul_of_nonneg_right haK (by positivity : 0 ≤ 2 * (HVal K δ : ℝ) * block),
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsize) (beta_pos K δ).le]

end GeoParams

def SparseResidueAt (A r : ℕ) (c σ : ℝ) (m : ℕ) : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (L : Grid V) (f : V) (B : Finset ℕ),
    locallyFiniteGrid L → isStable L → f ∈ L →
    throughCost L f ((m : ℝ) ^ (c * (m : ℝ))) → ‖f‖ ≤ (m : ℝ) ^ (A * m) →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → Nat.Coprime a b) →
    (∀ b ∈ B, (m : ℝ) ^ ((1 : ℝ) / 2) ≤ (b : ℝ)) →
    (∀ b ∈ B, residuePlane L f r ((m : ℝ) ^ exclusionRate r) b) →
    (B.card : ℝ) < (m : ℝ) ^ (1 + σ)

section Divisors

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {A0 : Grid V} {f0 : V} {X Y c : ℝ} {y : ℕ}

theorem bgTestPasses_iff : bgTestPasses A0 f0 r X Y y ↔
    ∀ b : ℕ, b ∣ y → Y ≤ (b : ℝ) → ¬ residuePlane (cleanGrid A0) (cleanMap A0 f0) r X b := Iff.rfl

theorem not_bgTestPasses_iff : ¬ bgTestPasses A0 f0 r X Y y ↔
    ∃ b : ℕ, b ∣ y ∧ Y ≤ (b : ℝ) ∧ residuePlane (cleanGrid A0) (cleanMap A0 f0) r X b := by
  simp only [bgTestPasses_iff, not_forall, exists_prop, not_not]

theorem bad_divisor_set (hpair : (U : Set ℕ).Pairwise Nat.Coprime) (hY : 1 < Y) (A0 : Grid V)
    (f0 : V) (r : ℕ) (X : ℝ) : ∃ B : Finset ℕ,
    B.card = (U.filter (fun y => ¬ bgTestPasses A0 f0 r X Y y)).card ∧
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → Nat.Coprime a b) ∧ (∀ b ∈ B, Y ≤ (b : ℝ)) ∧
    (∀ b ∈ B, residuePlane (cleanGrid A0) (cleanMap A0 f0) r X b) := by
  let bad := U.filter (fun y => ¬ bgTestPasses A0 f0 r X Y y)
  have hs : bad ⊆ U := Finset.filter_subset _ _
  have hpick : ∀ y ∈ bad, ∃ b : ℕ, b ∣ y ∧ Y ≤ (b : ℝ) ∧
      residuePlane (cleanGrid A0) (cleanMap A0 f0) r X b :=
    fun _ hy => not_bgTestPasses_iff.mp (Finset.mem_filter.mp hy).2
  choose! pick hdvd hlarge hplane using hpick
  have hinj : Set.InjOn pick (bad : Set ℕ) := by
    intro a ha b hb he
    by_contra hne
    have hcommon := Nat.dvd_gcd (hdvd a ha) (show pick a ∣ b by rw [he]; exact hdvd b hb)
    rw [(hpair (hs ha) (hs hb) hne).gcd_eq_one] at hcommon
    have heq := Nat.eq_one_of_dvd_one hcommon
    have hlt := hY.trans_le (hlarge a ha)
    simp [heq] at hlt
  refine ⟨bad.image pick, Finset.card_image_of_injOn hinj, ?_, ?_, ?_⟩
  · intro a ha b hb hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact Nat.Coprime.of_dvd (hdvd x hx) (hdvd y hy)
      (hpair (hs hx) (hs hy) (fun h => hne (congrArg pick h)))
  · intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    exact hlarge x hx
  · intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    exact hplane x hx

theorem bad_pool_card_lt_of_sparse (hm : 2 ≤ m) (hpair : (U : Set ℕ).Pairwise Nat.Coprime)
    (hA : locallyFiniteGrid A0) (hf : f0 ∈ A0) (hheight : ‖f0‖ ≤ (m : ℝ) ^ (2 * K * m))
    (hcost : throughCost A0 f0 ((m : ℝ) ^ (c * (m : ℝ))))
    (hsparse : SparseResidueAt (2 * K) r c (ξ / 2) m) :
    ((U.filter (fun y => ¬ bgTestPasses A0 f0 r ((m : ℝ) ^ exclusionRate r)
      ((m : ℝ) ^ ((1 : ℝ) / 2)) y)).card : ℝ) < (m : ℝ) ^ (1 + ξ / 2) := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hY := Real.one_lt_rpow hm' (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨B, hcard, hcop, hlarge, hres⟩ := bad_divisor_set hpair hY A0 f0 r ((m : ℝ) ^ exclusionRate r)
  obtain ⟨hfin, hstable⟩ := grid_clean hA
  have hnorm : ‖cleanMap A0 f0‖ ≤ ‖f0‖ := by simpa using grid_clean_small A0 f0
  rw [← hcard]
  exact hsparse (cleanGrid A0) (cleanMap A0 f0) B hfin hstable ⟨f0, hf, rfl⟩
    (grid_clean_cost hA hcost) (hnorm.trans hheight) hcop hlarge hres

end Divisors

namespace GeoParams

def XVal (K m : ℕ) := (m : ℝ) ^ gVal K

def YVal (m : ℕ) := (m : ℝ) ^ ((1 : ℝ) / 2)

def bVal (K m : ℕ) := (m : ℝ) ^ aVal K

def R0Val (m : ℕ) := (m : ℝ) ^ (-(1 : ℝ) / 4)

def tVal (K m : ℕ) := (m : ℝ) ^ (-2 * gammaVal K)

def rhoVal (K m : ℕ) := (m : ℝ) ^ (-gammaVal K)

def lamVal (K : ℕ) (δ α : ℝ) (m s d : ℕ) := (m : ℝ) ^ lamExp K δ α m s d

def radVal (K m d : ℕ) := (m : ℝ) ^ (1 / 20 - thetaVal K * d)

theorem real_one_lt (hm : 2 ≤ m) : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)

theorem X_gt_one (K : ℕ) (hm : 2 ≤ m) : 1 < XVal K m := Real.one_lt_rpow (real_one_lt hm) (g_pos K)

theorem Y_gt_one (hm : 2 ≤ m) : 1 < YVal m := Real.one_lt_rpow (real_one_lt hm) (by norm_num)

theorem b_gt_one (K : ℕ) (hm : 2 ≤ m) : 1 < bVal K m := Real.one_lt_rpow (real_one_lt hm) (a_pos K)

theorem t_pos (K : ℕ) (hm : 2 ≤ m) : 0 < tVal K m := by unfold tVal; positivity

theorem rho_pos (K : ℕ) (hm : 2 ≤ m) : 0 < rhoVal K m := by unfold rhoVal; positivity

theorem R0_pos (hm : 2 ≤ m) : 0 < R0Val m := by unfold R0Val; positivity

theorem lam_pos (K : ℕ) (δ α : ℝ) (hm : 2 ≤ m) (s d : ℕ) : 0 < lamVal K δ α m s d := by
  unfold lamVal
  positivity

theorem rad_pos (K : ℕ) (hm : 2 ≤ m) (d : ℕ) : 0 < radVal K m d := by unfold radVal; positivity

theorem b_mul_R0 (K : ℕ) (hm : 2 ≤ m) : bVal K m * R0Val m < 1 := by
  rw [bVal, R0Val, ← Real.rpow_add (by positivity)]
  exact Real.rpow_lt_one_of_one_lt_of_neg (real_one_lt hm) (by linarith only [a_lt_quarter K])

theorem t_le_one (hK : 1 ≤ K) (hm : 2 ≤ m) : tVal K m ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (real_one_lt hm).le (by linarith only [gamma_pos hK])

theorem rho_le_one (hK : 1 ≤ K) (hm : 2 ≤ m) : rhoVal K m ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (real_one_lt hm).le (neg_nonpos.mpr (gamma_pos hK).le)

theorem short_rank_bound (K : ℕ) (hm : 2 ≤ m) : R0Val m ^ (rVal K + 1) * (m : ℝ) ^ K < 1 := by
  rw [R0Val, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast _ K,
    ← Real.rpow_add (by positivity)]
  apply Real.rpow_lt_one_of_one_lt_of_neg (real_one_lt hm)
  unfold rVal
  push_cast
  linarith

theorem transfer_bound (K : ℕ) (hm : 2 ≤ m) :
    XVal K m * bVal K m ^ JVal K * YVal m ≤ (m : ℝ) ^ ((3 : ℝ) / 4) := by
  rw [XVal, bVal, YVal, ← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (real_one_lt hm).le (exp_sum_lt K).le

theorem theta_scale (K m : ℕ) :
    (m : ℝ) ^ (-thetaVal K) = bVal K m ^ (-2 * (JVal K : ℤ)) := by
  rw [bVal, ← Real.rpow_mul_intCast (by positivity)]
  unfold thetaVal
  push_cast
  congr 1
  ring

theorem lam_step (K : ℕ) (δ α : ℝ) (hm : 2 ≤ m) (s d : ℕ) :
    lamVal K δ α m s (d + 1) = (m : ℝ) ^ (-thetaVal K) * lamVal K δ α m s d := by
  rw [lamVal, lamVal, ← Real.rpow_add (by positivity)]
  unfold lamExp
  push_cast
  congr 1
  ring

theorem rad_step (K : ℕ) (hm : 2 ≤ m) (d : ℕ) :
    radVal K m (d + 1) = (m : ℝ) ^ (-thetaVal K) * radVal K m d := by
  rw [radVal, radVal, ← Real.rpow_add (by positivity)]
  push_cast
  congr 1
  ring

theorem rad_bound (K : ℕ) (hm : 2 ≤ m) (d : ℕ) : radVal K m d ≤ (m : ℝ) ^ ((3 : ℝ) / 4) := by
  apply Real.rpow_le_rpow_of_exponent_le (real_one_lt hm).le
  linarith only [mul_nonneg (theta_pos K).le (Nat.cast_nonneg (α := ℝ) d)]

theorem rho_final (hK : 1 ≤ K) (hm : 2 ≤ m) :
    rhoVal K m ^ JVal K * R0Val m * (m : ℝ) ^ K < 1 := by
  rw [rhoVal, R0Val, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast _ K,
    ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
  exact Real.rpow_lt_one_of_one_lt_of_neg (real_one_lt hm) (by linarith only [gamma_mul_J hK])

theorem exclusion_gap (hK : 1 ≤ K) (hM : 2 * MVal K δ ≤ m) :
    (m : ℝ) ^ (betaVal K δ * m) < XVal K m ^ (((sched hK hM).c (JVal K) : ℝ) / 2) := by
  have hm : 2 ≤ m := by have := M_pos K δ; omega
  have hlo : (m : ℝ) / (2 * (MVal K δ : ℝ)) ≤ ((sched hK hM).c (JVal K) : ℝ) :=
    all_c_lower (sched hK hM) _
  rw [XVal, ← Real.rpow_mul (by positivity)]
  apply Real.rpow_lt_rpow_of_exponent_lt (real_one_lt hm)
  calc
    _ < 32 * betaVal K δ * m := by
      linarith only [mul_pos (beta_pos K δ) (by positivity : (0 : ℝ) < m)]
    _ = gVal K * (((m : ℝ) / (2 * (MVal K δ : ℝ))) / 2) := by unfold betaVal; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlo (by norm_num)) (g_pos K).le

theorem axis_height (hm : 2 ≤ m) (hs : s ≤ m) (hK : 1 ≤ K) (ha : α ≤ (K : ℝ))
    (δ : ℝ) (d j : ℕ) :
    (m : ℝ) ^ (K * m) * lamVal K δ α m s d * tVal K m ^ j ≤ (m : ℝ) ^ (2 * K * m) := by
  rw [lamVal, tVal, ← Real.rpow_natCast _ (K * m), ← Real.rpow_natCast _ (2 * K * m),
    ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_add (by positivity),
    ← Real.rpow_add (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le (real_one_lt hm).le
  unfold lamExp
  push_cast
  linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) s),
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) (Nat.cast_nonneg (α := ℝ) K),
    mul_nonneg (gamma_pos hK).le (Nat.cast_nonneg (α := ℝ) j),
    mul_nonneg (theta_pos K).le (Nat.cast_nonneg (α := ℝ) d),
    mul_nonneg (beta_pos K δ).le (Nat.cast_nonneg (α := ℝ) m)]

theorem eventual_power {ex : ℝ} (hex : 0 < ex) (bound : ℝ) :
    ∀ᶠ m : ℕ in atTop, bound ≤ (m : ℝ) ^ ex :=
  ((tendsto_rpow_atTop hex).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop bound)

theorem clue_square_eventually : ∀ᶠ m : ℕ in atTop,
    (m : ℝ) ^ (-2 : ℤ) + (m : ℝ) * ((m : ℝ) ^ ((1 : ℝ) / 20)) ^ 2 *
      ((m : ℝ) ^ ((-1 : ℝ) + 1 / 20000)) ^ 2 ≤ R0Val m ^ 2 := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventual_power (by norm_num : (0 : ℝ) < 1 / 4) 2]
    with m hm hpow
  have hm' := (real_one_lt hm).le
  have hv : (m : ℝ) * ((m : ℝ) ^ ((1 : ℝ) / 20)) ^ 2 *
      ((m : ℝ) ^ ((-1 : ℝ) + 1 / 20000)) ^ 2 = (m : ℝ) ^ ((-8999 : ℝ) / 10000) := by
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast (by positivity)]
    conv => lhs; lhs; lhs; rw [← Real.rpow_one (m : ℝ)]
    rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
    norm_num
  rw [hv, ← Real.rpow_intCast]
  calc
    _ ≤ (m : ℝ) ^ ((-3 : ℝ) / 4) + (m : ℝ) ^ ((-3 : ℝ) / 4) := by
      apply add_le_add <;> exact Real.rpow_le_rpow_of_exponent_le hm' (by norm_num)
    _ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) * (m : ℝ) ^ ((-3 : ℝ) / 4) := by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by
      rw [R0Val, ← Real.rpow_add (by positivity), ← Real.rpow_mul_natCast (by positivity)]
      norm_num

theorem depth_eventually (K : ℕ) (δ : ℝ) : ∀ᶠ m : ℕ in atTop,
    1 + thetaVal K * ((JVal K + 1 : ℕ) : ℝ) + 2 * gammaVal K * JVal K ≤ betaVal K δ * m := by
  let bound := 1 + thetaVal K * ((JVal K + 1 : ℕ) : ℝ) + 2 * gammaVal K * JVal K
  have ht : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (bound / betaVal K δ))] with m hm
  rw [mul_comm (betaVal K δ)]
  exact (div_le_iff₀ (beta_pos K δ)).mp hm

theorem supply_eventually {ε : ℝ} (he : 0 < ε) (hξ : 0 < ξ) : ∀ᶠ m : ℕ in atTop,
    (m : ℝ) ^ (1 + ξ / 2) ≤ ε * ((m : ℝ) ^ (1 + ξ) - (m : ℝ)) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventual_power (half_pos hξ) 2,
    eventual_power (half_pos hξ) (2 / ε)] with m hm htwo heps
  have heq : (m : ℝ) ^ (1 + ξ) = (m : ℝ) ^ (1 + ξ / 2) * (m : ℝ) ^ (ξ / 2) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1
    ring
  have hbase : (m : ℝ) ≤ (m : ℝ) ^ (1 + ξ / 2) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (real_one_lt hm).le
      (by linarith : (1 : ℝ) ≤ 1 + ξ / 2)
  have hnon : 0 ≤ (m : ℝ) ^ (1 + ξ / 2) := by positivity
  have hroom : 2 * (m : ℝ) ≤ (m : ℝ) ^ (1 + ξ) := by
    rw [heq]
    linarith only [hbase, mul_le_mul_of_nonneg_left htwo hnon]
  have hmain : 2 * (m : ℝ) ^ (1 + ξ / 2) ≤ ε * (m : ℝ) ^ (1 + ξ) := by
    rw [heq]
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp heps) hnon]
  linarith only [hmain, mul_le_mul_of_nonneg_left hroom he.le]

theorem prod_lower (hm : 2 ≤ m) (hU : ∀ y ∈ U, (m : ℝ) ^ α ≤ (y : ℝ)) :
    (m : ℝ) ^ (α * U.card) ≤ (prodOf U : ℝ) := by
  rw [Real.rpow_mul_natCast (by positivity), prodOf, Nat.cast_prod,
    ← Finset.prod_const (s := U)]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) hU

theorem prod_upper (hm : 2 ≤ m) (hU : ∀ y ∈ U, (y : ℝ) ≤ (m : ℝ) ^ α) :
    (prodOf U : ℝ) ≤ (m : ℝ) ^ (α * U.card) := by
  rw [Real.rpow_mul_natCast (by positivity), prodOf, Nat.cast_prod,
    ← Finset.prod_const (s := U)]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) hU

theorem prod_height (hm : 2 ≤ m) (hcount : Q.card ≤ m) (hQ : ∀ q ∈ Q, (q : ℝ) ≤ (m : ℝ) ^ K) :
    (prodOf Q : ℝ) ≤ (m : ℝ) ^ (K * m) := by
  rw [prodOf, Nat.cast_prod, pow_mul]
  refine le_trans (b := ((m : ℝ) ^ K) ^ Q.card) ?_ (pow_le_pow_right₀
    (one_le_pow₀ (real_one_lt hm).le) hcount)
  rw [← Finset.prod_const (s := Q)]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) hQ

theorem clue_horizontal {L : ℕ} (hm : 2 ≤ m) (hcard : U.card = s)
    (hU : ∀ y ∈ U, (m : ℝ) ^ α ≤ (y : ℝ)) (hL : (L : ℝ) ≤ (m : ℝ) ^ (betaVal K δ * m)) :
    lamVal K δ α m s 0 * L / prodOf U ≤ (m : ℝ) ^ (-1 : ℤ) := by
  have hprod := prod_lower hm hU
  rw [hcard] at hprod
  have hl := lam_pos K δ α hm s 0
  refine (div_le_div₀ (by positivity : 0 ≤ lamVal K δ α m s 0 * (m : ℝ) ^ (betaVal K δ * m))
    (mul_le_mul_of_nonneg_left hL hl.le) (by positivity) hprod).trans_eq ?_
  rw [lamVal, ← Real.rpow_add (by positivity), ← Real.rpow_sub (by positivity), ← Real.rpow_intCast]
  unfold lamExp
  push_cast
  congr 1
  ring

end GeoParams

open GeoParams

structure GeoLarge (K : ℕ) (δ ξ : ℝ) (m : ℕ) : Prop where
  hK : 1 ≤ K
  hδ : 0 < δ
  hξ : 0 < ξ
  hm : 2 ≤ m
  hM : 2 * MVal K δ ≤ m
  sample_room : 4 * (sched hK hM).s_total ≤ m
  top_le : (sched hK hM).top 0 ≤ m
  pool_growth : (m : ℝ) < (m : ℝ) ^ (1 + ξ)
  short : bVal K m * R0Val m < 1
  rank_small : R0Val m ^ (rVal K + 1) * (m : ℝ) ^ K < 1
  t_le : tVal K m ≤ 1
  rho_le : rhoVal K m ≤ 1
  transfer : XVal K m * bVal K m ^ JVal K * YVal m ≤ (m : ℝ) ^ ((3 : ℝ) / 4)
  depth_scale : (m : ℝ) ^ (-thetaVal K) = bVal K m ^ (-2 * (JVal K : ℤ))
  rho_last : rhoVal K m ^ JVal K * R0Val m * (m : ℝ) ^ K < 1
  exclusion : (m : ℝ) ^ (betaVal K δ * m) < XVal K m ^ (((sched hK hM).c (JVal K) : ℝ) / 2)
  height_pos : 1 ≤ BlockEnergy.energyHeight m
  height_lower : 2 * m + 1 ≤ 2 ^ BlockEnergy.energyHeight m
  energy_error : (rVal K : ℝ) * (BlockEnergy.energyHeight m : ℝ) *
    (2 : ℝ) ^ (-(BlockEnergy.energyHeight m : ℤ)) ≤ epsVal K δ
  energy_contract : tVal K m ^ 2 *
    (1 + (rVal K : ℝ) * (4 + 32 * (BlockEnergy.energyHeight m : ℝ) ^ 2)) ≤ rhoVal K m ^ 2
  clue_sq : (m : ℝ) ^ (-2 : ℤ) + (m : ℝ) * ((m : ℝ) ^ ((1 : ℝ) / 20)) ^ 2 *
    ((m : ℝ) ^ ((-1 : ℝ) + 1 / 20000)) ^ 2 ≤ R0Val m ^ 2
  axis : ∀ α : ℝ, α ≤ (K : ℝ) → ∀ d j : ℕ,
    (m : ℝ) ^ (K * m) * lamVal K δ α m (sched hK hM).s_total d * tVal K m ^ j ≤ (m : ℝ) ^ (2 * K * m)
  depth : 1 + thetaVal K * ((JVal K + 1 : ℕ) : ℝ) + 2 * gammaVal K * JVal K ≤ betaVal K δ * m
  rad : ∀ d : ℕ, radVal K m d ≤ (m : ℝ) ^ ((3 : ℝ) / 4)
  supply : (m : ℝ) ^ (1 + ξ / 2) ≤ epsVal K δ * ((m : ℝ) ^ (1 + ξ) - (m : ℝ))

theorem exists_geo_m0 (hK : 1 ≤ K) (hδ : 0 < δ) (hξ : 0 < ξ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, GeoLarge K δ ξ m := by
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_ge_atTop (2 * MVal K δ),
    BlockEnergy.energy_threshold (rVal K) (gamma_pos hK) (eps_pos K hδ), clue_square_eventually,
    depth_eventually K δ, supply_eventually (eps_pos K hδ) hξ] with m hm hM he hsq hdepth htail
  have hgrowth : (m : ℝ) < (m : ℝ) ^ (1 + ξ) := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (real_one_lt hm)
      (by linarith : (1 : ℝ) < 1 + ξ)
  exact ⟨hK, hδ, hξ, hm, hM, s_room (sched hK hM), (sched hK hM).top_zero_le, hgrowth,
    b_mul_R0 K hm, short_rank_bound K hm, t_le_one hK hm, rho_le_one hK hm, transfer_bound K hm,
    theta_scale K m, rho_final hK hm, exclusion_gap hK hM, he.1, he.2.1, he.2.2.1, he.2.2.2, hsq,
    fun _ ha => axis_height hm (sched hK hM).s_le_m hK ha δ, hdepth, rad_bound K hm, htail⟩

namespace GeoLarge

variable (large : GeoLarge K δ ξ m)

def schedule := sched large.hK large.hM

include large in
theorem m_lt_card (hU : (m : ℝ) ^ (1 + ξ) ≤ (U.card : ℝ)) : m < U.card := by
  exact_mod_cast large.pool_growth.trans_le hU

theorem top_lt_card (hU : (m : ℝ) ^ (1 + ξ) ≤ (U.card : ℝ)) : large.schedule.top 0 < U.card :=
  large.top_le.trans_lt (large.m_lt_card hU)

theorem supply_bound (hU : (m : ℝ) ^ (1 + ξ) ≤ (U.card : ℝ)) :
    (m : ℝ) ^ (1 + ξ / 2) ≤ epsVal K δ * ((U.card - large.schedule.top 0 : ℕ) : ℝ) := by
  rw [Nat.cast_sub (large.top_lt_card hU).le]
  apply large.supply.trans
  exact mul_le_mul_of_nonneg_left (sub_le_sub hU (Nat.cast_le.mpr large.top_le)) (eps_pos K large.hδ).le

theorem bad_pool_le_of_sparse {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {A0 : Grid V} {f0 : V} (hU : (m : ℝ) ^ (1 + ξ) ≤ (U.card : ℝ))
    (hpair : (U : Set ℕ).Pairwise Nat.Coprime) (hA : locallyFiniteGrid A0) (hf : f0 ∈ A0)
    (hheight : ‖f0‖ ≤ (m : ℝ) ^ (2 * K * m))
    (hcost : throughCost A0 f0 ((m : ℝ) ^ (cStarVal K δ * m)))
    (hsparse : SparseResidueAt (2 * K) (rVal K) (cStarVal K δ) (ξ / 2) m) :
    ((U.filter (fun y => ¬ bgTestPasses A0 f0 (rVal K) (XVal K m) (YVal m) y)).card : ℝ) ≤
      epsVal K δ * ((U.card - large.schedule.top 0 : ℕ) : ℝ) :=
  (bad_pool_card_lt_of_sparse large.hm hpair hA hf hheight hcost hsparse).le.trans (large.supply_bound hU)

include large in
theorem depth_bound (hd : d ≤ JVal K + 1) (hj : j ≤ JVal K) :
    1 + thetaVal K * d + 2 * gammaVal K * j ≤ betaVal K δ * m := by
  refine le_trans ?_ large.depth
  have htheta := theta_pos K
  have hgamma := gamma_pos large.hK
  gcongr

include large in
theorem rad_le {q : ℕ} (ha : (3 : ℝ) / 4 ≤ α) (hq : (m : ℝ) ^ α ≤ q) (d : ℕ) : radVal K m d ≤ q :=
  (large.rad d).trans ((Real.rpow_le_rpow_of_exponent_le (real_one_lt large.hm).le ha).trans hq)

include large in
theorem transfer_le {p y : ℕ} (ha : (3 : ℝ) / 4 ≤ α) (hy : (m : ℝ) ^ α ≤ y)
    (hp : (p : ℝ) ≤ bVal K m ^ JVal K) : XVal K m * (p : ℝ) * YVal m ≤ y := by
  refine le_trans ?_ (large.transfer.trans
    ((Real.rpow_le_rpow_of_exponent_le (real_one_lt large.hm).le ha).trans hy))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (zero_le_one.trans
    (X_gt_one K large.hm).le)) (zero_le_one.trans (Y_gt_one large.hm).le)

theorem axis_bound (hQ : ∀ q ∈ Q, (q : ℝ) ≤ (m : ℝ) ^ K) (hcount : Q.card ≤ m)
    (ha : α ≤ (K : ℝ)) (d j : ℕ) :
    (prodOf Q : ℝ) * lamVal K δ α m large.schedule.s_total d * tVal K m ^ j ≤ (m : ℝ) ^ (2 * K * m) := by
  refine le_trans ?_ (large.axis α ha d j)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (prod_height large.hm hcount hQ)
    (lam_pos K δ α large.hm _ d).le) (pow_nonneg (t_pos K large.hm).le _)

theorem clue_bound {T : Finset ℕ} {L : ℕ} (hcard : T.card = large.schedule.s_total)
    (hT : ∀ y ∈ T, (m : ℝ) ^ α ≤ (y : ℝ)) (hL : (L : ℝ) ≤ (m : ℝ) ^ (betaVal K δ * m))
    (hcount : Q.card ≤ m) :
    (lamVal K δ α m large.schedule.s_total 0 * L / prodOf T) ^ 2 +
      (Q.card : ℝ) * radVal K m 0 ^ 2 * ((m : ℝ) ^ ((-1 : ℝ) + 1 / 20000)) ^ 2 ≤ R0Val m ^ 2 := by
  apply le_trans _ large.clue_sq
  apply add_le_add
  · have hp := lam_pos K δ α large.hm large.schedule.s_total 0
    refine (pow_le_pow_left₀ (by positivity) (clue_horizontal large.hm hcard hT hL) 2).trans_eq ?_
    rw [show (-2 : ℤ) = -1 * (2 : ℕ) by norm_num, zpow_mul, zpow_natCast]
  · rw [radVal, Nat.cast_zero, mul_zero, sub_zero]
    gcongr

include large in
theorem size_bound (ha : (3 : ℝ) / 4 ≤ α) : XVal K m * bVal K m ^ JVal K * YVal m ≤ (m : ℝ) ^ α :=
  large.transfer.trans (Real.rpow_le_rpow_of_exponent_le (real_one_lt large.hm).le ha)

include large in
theorem clue_rpow :
    ((m : ℝ) ^ (-1 : ℝ)) ^ 2 + (m : ℝ) * ((m : ℝ) ^ ((1 : ℝ) / 20)) ^ 2 *
      ((m : ℝ) ^ ((-1 : ℝ) + 1 / 20000)) ^ 2 ≤ R0Val m ^ 2 := by
  have heq : ((m : ℝ) ^ (-1 : ℝ)) ^ 2 = (m : ℝ) ^ (-2 : ℤ) := by
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_intCast]
    norm_num
  rw [heq]
  exact large.clue_sq

theorem order_bound {count : ℕ} (hc : large.schedule.c (JVal K) ≤ 2 * count) :
    (m : ℝ) ^ (betaVal K δ * m) < XVal K m ^ count := by
  have he : (large.schedule.c (JVal K) : ℝ) / 2 ≤ (count : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
    exact_mod_cast hc
  rw [← Real.rpow_natCast _ count]
  exact large.exclusion.trans_le (Real.rpow_le_rpow_of_exponent_le (X_gt_one K large.hm).le he)

theorem orders : (m : ℝ) ^ (betaVal K δ * m) < XVal K m ^ ((large.schedule.c (JVal K) + 1) / 2) := by
  apply large.order_bound
  omega

include large in
theorem budget : (4 ^ (JVal K + 1) * (JVal K + 1 : ℕ) + JVal K : ℝ) * epsVal K δ ≤ δ := by
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    final_prob_bound K large.hδ

theorem top_reserve (ha : (3 : ℝ) / 4 ≤ α) (haK : α ≤ (K : ℝ))
    (hd : d ≤ JVal K + 1) (hj : j ≤ JVal K) :
    -3 * betaVal K δ * m - 2 * (K : ℝ) * HVal K δ * large.schedule.c j ≤
      lamExp K δ α m large.schedule.s_total d + (-2 * gammaVal K) * j -
        (α + betaVal K δ) * large.schedule.top j := by
  have hJ : j ≤ large.schedule.J := hj
  have hcount : large.schedule.top j ≤ large.schedule.s_total + 2 * HVal K δ * large.schedule.c j :=
    Nat.add_le_add_right (large.schedule.l_le_s (hJ.trans (Nat.le_succ _))) _
  have hsize : large.schedule.top j ≤ m :=
    (large.schedule.top_anti (Nat.zero_le _) hJ).trans large.top_le
  exact reserve_exponent (by linarith only [ha]) haK hcount hsize (large.depth_bound hd hj)

theorem init_cost (ha : (3 : ℝ) / 4 ≤ α) (haK : α ≤ (K : ℝ)) :
    cStarVal K δ * m ≤ lamExp K δ α m large.schedule.s_total (JVal K + 1) +
      (1 / 20 - thetaVal K * ((JVal K + 1 : ℕ) : ℝ)) * ((m : ℝ) / 4) -
      (α + betaVal K δ) * large.schedule.top 0 := by
  have hr := large.top_reserve ha haK (le_refl (JVal K + 1)) (Nat.zero_le _)
  rw [Nat.cast_zero, mul_zero, add_zero] at hr
  have hv : 12 / 1000 * (m : ℝ) ≤
      (1 / 20 - thetaVal K * ((JVal K + 1 : ℕ) : ℝ)) * ((m : ℝ) / 4) := by
    linarith only [mul_le_mul_of_nonneg_right (theta_bound K) (Nat.cast_nonneg (α := ℝ) m)]
  have hc : 2 * (K : ℝ) * HVal K δ * large.schedule.c 0 ≤ (m : ℝ) / 500 :=
    initial_charge large.schedule
  linarith only [hr, hv, hc, Nat.cast_nonneg (α := ℝ) m,
    mul_le_mul_of_nonneg_right (initial_margin large.hK δ) (Nat.cast_nonneg (α := ℝ) m)]

theorem carry_cost (ha : (3 : ℝ) / 4 ≤ α) (haK : α ≤ (K : ℝ)) (j : ℕ) (hj : j < JVal K) :
    cStarVal K δ * m ≤ -2 * gammaVal K * ((j + 1 : ℕ) : ℝ) +
      lamExp K δ α m large.schedule.s_total (JVal K + 1) - (α + betaVal K δ) * large.schedule.top (j + 1) +
      -2 * gammaVal K * ((rVal K * large.schedule.c j : ℕ) : ℝ) + gVal K * ((large.schedule.c j : ℝ) / 2) := by
  have hr := large.top_reserve ha haK (le_refl (JVal K + 1)) (Nat.succ_le_of_lt hj)
  have he : cStarVal K δ * m ≤ -3 * betaVal K δ * m - 2 * (K : ℝ) * HVal K δ * large.schedule.c (j + 1) +
      (gVal K / 2 - 2 * gammaVal K * rVal K) * large.schedule.c j :=
    sched_carry_exponent_margin large.hK large.hM (Nat.succ_pos j) (Nat.succ_le_of_lt hj)
  rw [Nat.cast_mul]
  linarith only [hr, he]

end GeoLarge

end
end Conjectures.Erdos.P1101
