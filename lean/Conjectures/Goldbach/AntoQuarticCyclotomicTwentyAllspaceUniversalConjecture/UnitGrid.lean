import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Cone
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Mertens

/- Adapted from @zhengjieji, Seven, 12 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 20, degree eight and four positions. -/
open Seven Filter NumberField CMGold
open scoped Classical
section

namespace Twenty
noncomputable section

def shellSplitBase (m : ℕ) (z : O) : ℕ := 20 + (frozenLevel m).absNorm + nrm z

def shellSplit (m : ℕ) (z : O) (T : ℕ) : Finset ℕ :=
  splitLevel (shellSplitBase m z) (splitScale (shellY T))

theorem shellSplit_allowed (m : ℕ) {z : O} (hz : z ≠ 0) (T : ℕ) :
    splitAllowed m z (shellSplit m z T) := by
  intro p hp
  have hn : 20 ≤ shellSplitBase m z := by unfold shellSplitBase; omega
  obtain ⟨hh,h7,hr,_⟩ := splitLevel_data hn p hp
  have hl : shellSplitBase m z < p := (Finset.mem_filter.mp hp).2
  unfold shellSplitBase at hl
  have hw : 0 < (frozenLevel m).absNorm := absNorm_pos (frozenLevel_ne m)
  have hzn : 0 < nrm z := Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hz)
  exact ⟨hh,h7,hr,fun h => (not_le.mpr (by omega)) (Nat.le_of_dvd hw h),
    fun h => (not_le.mpr (by omega)) (Nat.le_of_dvd hzn h)⟩

theorem shellSplit_bounds (m : ℕ) {z : O} (hz : z ≠ 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      splitAllowed m z (shellSplit m z T) ∧
      (splitCost m (shellSplit m z T) : ℝ) ≤ shellBudget T ∧
      ∀ D : Finset ℕ, D ⊆ shellSplit m z T → (shellSplit m z T).card ≤ D.card + 1 →
      (splitScale (shellY T) / 4 ≤ Real.log (splitB D : ℝ) ∧
        Real.log (splitB D : ℝ) ≤ splitScale (shellY T)) ∧
      c ≤ splitEta D * Real.sqrt (Real.log (Real.log (shellY T:ℝ))) ∧
      splitEta D * Real.sqrt (Real.log (Real.log (shellY T:ℝ))) ≤ C := by
  obtain ⟨c,C,hc,hC,h⟩ := splitScale_bounds (shellSplitBase m z)
  have hW : 0 < (frozenLevel m).absNorm := absNorm_pos (frozenLevel_ne m)
  have hcost := splitScale_level_norm (shellSplitBase m z) _ hW
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [shellY_tendsto.eventually hcost, shellY_tendsto.eventually h] with T h₁ h₂
  exact ⟨shellSplit_allowed m hz T,h₁,h₂⟩

lemma coneCost_split (W : Ideal O) {D : Finset ℕ} (hp : ∀ p ∈ D, Nat.Prime p) (X : ℕ) :
    coneCost W D X =
      (Nat.card (O ⧸ W)ˣ : ℝ) * (splitB D * splitEta D) * Real.log (X : ℝ) := by
  rw [coneCost, splitB_mul_splitEta hp]

end
end Twenty
end

-- UnitGrid
section
open NumberField CMGold Filter
open scoped Classical BigOperators
namespace Twenty
noncomputable section

def unitIndices (H : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (0 : ℤ) H ×ˢ Finset.Icc (0 : ℤ) H

theorem mem_unitIndices {i : ℤ × ℤ} {H : ℕ} :
    i ∈ unitIndices H ↔ (0 ≤ i.1 ∧ i.1 ≤ H) ∧ (0 ≤ i.2 ∧ i.2 ≤ H) := by
  simp only [unitIndices, Finset.mem_product, Finset.mem_Icc]

theorem unitIndices_card (H : ℕ) : (unitIndices H).card = (H + 1)^2 := by
  simp [unitIndices, Finset.card_product, Int.card_Icc, sq]

theorem unitIndices_mono {A B : ℕ} (h : A ≤ B) : unitIndices A ⊆ unitIndices B := by
  intro i hi
  rw [mem_unitIndices] at hi ⊢
  omega

theorem unitIndices_add {A B : ℕ} {i j : ℤ × ℤ} (hi : i ∈ unitIndices A)
    (hj : j ∈ unitIndices B) : i + j ∈ unitIndices (A + B) := by
  rw [mem_unitIndices] at hi hj ⊢
  rw [Prod.fst_add, Prod.snd_add]
  omega

def unitGridConst : ℝ :=
  max 1 (max (max (house (realUnit₁ : K)) (house (realUnit₂ : K)))
    (max (cubicHeight realUnit₁) (cubicHeight realUnit₂)))

lemma unitGridConst_one : 1 ≤ unitGridConst := le_max_left _ _
lemma unitGridConst_pos : 0 < unitGridConst := zero_lt_one.trans_le unitGridConst_one

def unitIndexCost (m : ℕ) : ℝ := 100000000 * m * unitGridConst

theorem unitIndexCost_pos {m : ℕ} (hm : 0 < m) : 0 < unitIndexCost m :=
  mul_pos (by positivity) unitGridConst_pos

def unitRadius (m T : ℕ) : ℕ := ⌊Real.log T / unitIndexCost m⌋₊
def unitSquare (m T : ℕ) := unitIndices (unitRadius m T)
def unitSquare₂ (m T : ℕ) := unitIndices (unitRadius m T + unitRadius m T)
def unitPool (m T : ℕ) := (unitSquare m T).image fun i => (unitScale m i : O)

lemma unitSquare_sub (m T : ℕ) : unitSquare m T ⊆ unitSquare₂ m T :=
  unitIndices_mono (Nat.le_add_right _ _)

lemma unitSquare_add {m T : ℕ} {a i : ℤ × ℤ} (ha : a ∈ unitSquare m T)
    (hi : i ∈ unitSquare m T) : i + a ∈ unitSquare₂ m T := unitIndices_add hi ha

lemma unitSquare_card (m T : ℕ) : (unitSquare m T).card = (unitRadius m T + 1)^2 :=
  unitIndices_card _

lemma unitSquare₂_card (m T : ℕ) : (unitSquare₂ m T).card ≤ 4 * (unitSquare m T).card := by
  rw [unitSquare_card, unitSquare₂, unitIndices_card]
  rw [show 4 = (2 : ℕ)^2 by decide, ← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

lemma unitPool_card {m : ℕ} (hm : 0 < m) (T : ℕ) :
    (unitPool m T).card = (unitSquare m T).card :=
  Finset.card_image_of_injective _ (fun _ _ h => unitScale_injective hm (Units.ext h))

lemma unitPool_units (m T : ℕ) : ∀ u ∈ unitPool m T, IsUnit u := by
  intro u hu
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  exact (unitScale m i).isUnit

lemma unitSquare_size {m : ℕ} (hm : 0 < m) (T : ℕ) :
    (Real.log T / unitIndexCost m)^2 ≤ ((unitSquare m T).card : ℝ) ∧
      ((unitSquare m T).card : ℝ) ≤ (Real.log T / unitIndexCost m + 1)^2 := by
  have hc := unitIndexCost_pos hm
  have hl := Real.log_natCast_nonneg T
  rw [unitSquare_card, Nat.cast_pow, Nat.cast_add, Nat.cast_one, unitRadius]
  exact ⟨pow_le_pow_left₀ (div_nonneg hl hc.le) (Nat.lt_floor_add_one _).le _,
    pow_le_pow_left₀ (by positivity) (add_le_add_left (Nat.floor_le (by positivity)) _) _⟩

private lemma unitSquare₂_norm {m : ℕ} (hm : 0 < m) {T : ℕ} {i : ℤ × ℤ}
    (hi : i ∈ unitSquare₂ m T) (σ : O →+* ℂ)
    (h₁ : ‖σ realUnit₁‖ ≤ unitGridConst) (h₂ : ‖σ realUnit₂‖ ≤ unitGridConst) :
    ‖σ (unitScale m i)‖ ≤ Real.exp (Real.log T / 25000000) := by
  obtain ⟨⟨hp, hp'⟩, ⟨hq, hq'⟩⟩ := mem_unitIndices.mp hi
  let p := i.1.toNat
  let q := i.2.toNat
  have he : unitScale m i = (realUnit₁ ^ p * realUnit₂ ^ q) ^ m := by
    rw [unitScale, unitPair, ← zpow_natCast realUnit₁, ← zpow_natCast realUnit₂]
    simp only [p, q, Int.toNat_of_nonneg hp, Int.toNat_of_nonneg hq]
  have hsum : p + q ≤ 4 * unitRadius m T := by unfold p q; omega
  have hf : (unitRadius m T : ℝ) * unitIndexCost m ≤ Real.log T := by
    rw [← le_div_iff₀ (unitIndexCost_pos hm)]
    exact Nat.floor_le (div_nonneg (Real.log_natCast_nonneg T) (unitIndexCost_pos hm).le)
  have hb : unitGridConst ≤ Real.exp unitGridConst :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [he, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, map_pow, map_mul, map_pow, map_pow, norm_pow, norm_mul,
    norm_pow, norm_pow]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h₁.trans hb) p)
      (pow_le_pow_left₀ (norm_nonneg _) (h₂.trans hb) q) (by positivity) (by positivity)) m).trans ?_
  rw [← pow_add, ← pow_mul, ← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_mul]
  have hc := unitGridConst_pos
  have hsum' : ((p + q : ℕ) : ℝ) ≤ 4 * unitRadius m T := by exact_mod_cast hsum
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum'
    (Nat.cast_nonneg m)) hc.le).trans ?_
  unfold unitIndexCost at hf
  linarith only [hf]

theorem unitSquare₂_conjugates_small {m : ℕ} (hm : 0 < m) {T : ℕ} {i : ℤ × ℤ}
    (hi : i ∈ unitSquare₂ m T) (σ : K →+* ℂ) :
    ‖σ (unitScale m i : O)‖ ≤ Real.exp (Real.log T / 25000000) :=
  unitSquare₂_norm hm hi (σ.comp (algebraMap O K))
    ((norm_embedding_le_house _ σ).trans
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)))
    ((norm_embedding_le_house _ σ).trans
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)))

theorem unitSquare₂_height_small {m : ℕ} (hm : 0 < m) {T : ℕ} {i : ℤ × ℤ}
    (hi : i ∈ unitSquare₂ m T) :
    cubicHeight (unitScale m i) ≤ Real.exp (Real.log T / 25000000) := by
  have h₁ : cubicHeight realUnit₁ ≤ unitGridConst :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h₂ : cubicHeight realUnit₂ ≤ unitGridConst :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  simp only [cubicHeight, max_le_iff] at h₁ h₂ ⊢
  exact ⟨unitSquare₂_norm hm hi _ h₁.1 h₂.1, unitSquare₂_norm hm hi _ h₁.2.1 h₂.2.1,
    unitSquare₂_norm hm hi _ h₁.2.2.1 h₂.2.2.1, unitSquare₂_norm hm hi _ h₁.2.2.2 h₂.2.2.2⟩

lemma unitGrid_exp_le (T : ℕ) : Real.exp (Real.log T / 25000000) ≤ Real.exp (Real.log T / 8) :=
  Real.exp_le_exp.mpr (by linarith only [Real.log_natCast_nonneg T])

theorem unitSquare₂_conjugates {m : ℕ} (hm : 0 < m) {T : ℕ} {i : ℤ × ℤ}
    (hi : i ∈ unitSquare₂ m T) (σ : K →+* ℂ) :
    ‖σ (unitScale m i : O)‖ ≤ Real.exp (Real.log T / 8) :=
  (unitSquare₂_conjugates_small hm hi σ).trans (unitGrid_exp_le T)

theorem unitSquare₂_height {m : ℕ} (hm : 0 < m) {T : ℕ} {i : ℤ × ℤ}
    (hi : i ∈ unitSquare₂ m T) :
    cubicHeight (unitScale m i) ≤ Real.exp (Real.log T / 8) :=
  (unitSquare₂_height_small hm hi).trans (unitGrid_exp_le T)

theorem unitSquare₂_constant {m : ℕ} (hm : 0 < m) {T : ℕ} {i : ℤ × ℤ}
    (hi : i ∈ unitSquare₂ m T) (z : O) (σ : K →+* ℂ) :
    ‖σ (unitFrequency m z i)‖ ≤ house (z : K) * Real.exp (Real.log T / 25000000) := by
  rw [unitFrequency, RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, norm_mul]
  exact mul_le_mul (norm_embedding_le_house _ σ)
    (unitSquare₂_conjugates_small hm hi σ) (norm_nonneg _) (house_nonneg _)

/-- A common eighth-root scale to track the different windows. -/
def unitRoom (T : ℕ) := Real.exp (Real.log T / 8)

lemma unitRoom_one (T : ℕ) : 1 ≤ unitRoom T :=
  Real.one_le_exp_iff.mpr (div_nonneg (Real.log_natCast_nonneg T) (by norm_num))

lemma unitRoom_pos (T : ℕ) : 0 < unitRoom T := Real.exp_pos _

lemma unitRoom_pow {T : ℕ} (ht : 0 < T) : unitRoom T ^ 8 = T := by
  rw [unitRoom, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0),
    Real.exp_log (by positivity)]

lemma unitRoom_tendsto : Tendsto unitRoom atTop atTop :=
  Real.tendsto_exp_atTop.comp ((Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num : (0:ℝ) < 8))

theorem unitSquare₂_card_room {m T : ℕ} (hm : 0 < m) (hT : 2 ≤ unitRoom T) :
    ((unitSquare₂ m T).card : ℝ) ≤ unitRoom T ^ 2 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hc : 32 ≤ unitIndexCost m := by
    have h₀ := mul_le_mul_of_nonneg_left hm' (by norm_num : (0:ℝ) ≤ 32)
    rw [mul_one] at h₀
    exact h₀.trans ((mul_le_mul_of_nonneg_right (by norm_num : (32 : ℝ) ≤ 100000000)
      (Nat.cast_nonneg m)).trans (le_mul_of_one_le_right (by positivity) unitGridConst_one))
  have hr : (unitRadius m T : ℝ) * 32 ≤ Real.log T := by
    refine (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans ?_
    rw [← le_div_iff₀ (unitIndexCost_pos hm)]
    exact Nat.floor_le (div_nonneg (Real.log_natCast_nonneg T) (unitIndexCost_pos hm).le)
  rw [unitSquare₂, unitIndices_card, Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  have he : Real.log T / 8 + 1 ≤ unitRoom T := Real.add_one_le_exp _
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem unitSquare₂_frequency {m T : ℕ} (hm : 0 < m) {z : O} (hz : house (z : K) ≤ unitRoom T)
    (σ : K →+* ℂ) (i : ℤ × ℤ) (hi : i ∈ unitSquare₂ m T) :
    ‖σ (unitFrequency m z i)‖ ≤ unitRoom T ^ 2 := by
  rw [unitFrequency, RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, norm_mul, sq]
  exact mul_le_mul ((norm_embedding_le_house _ σ).trans hz)
    (unitSquare₂_conjugates hm hi σ) (norm_nonneg _) (unitRoom_pos _).le

theorem unitSquare₂_inj {m T : ℕ} (hm : 0 < m) {z : O}
    (hz : house (z : K) ≤ unitRoom T) (hT : 2 ≤ unitRoom T)
    {n D : ℕ} (hn : 4 * unitRoom T ^ 4 < n) (hD : (D : ℝ) ≤ unitRoom T ^ 2)
    {s : Finset (ℤ × ℤ)} (hs : s ⊆ unitSquare₂ m T) :
    Set.InjOn (gridMap n) (shortWindow s (unitFrequency m z) D) ∧
      Set.InjOn (gridMap n) (sparseDifferences s (unitFrequency m z)) := by
  have hcard : (s.card : ℝ) ≤ unitRoom T ^ 2 :=
    (Nat.cast_le.mpr (Finset.card_le_card hs)).trans (unitSquare₂_card_room hm hT)
  have h₁ : 2 * D * unitRoom T ^ 2 < n := by
    refine lt_of_le_of_lt ?_ hn
    nlinarith only [mul_le_mul_of_nonneg_right hD (sq_nonneg (unitRoom T)), sq_nonneg (unitRoom T ^ 2)]
  have h₂ : 4 * s.card * unitRoom T ^ 2 < n := by
    refine lt_of_le_of_lt ?_ hn
    nlinarith only [mul_le_mul_of_nonneg_right hcard (sq_nonneg (unitRoom T))]
  have h := principal_grid_moments (x := unitFrequency m z) (sq_nonneg _)
    (fun σ i hi => unitSquare₂_frequency hm hz σ i (hs hi)) h₁ h₂
  exact ⟨h.mono Set.subset_union_left, h.mono Set.subset_union_right⟩

theorem unitSquare_inj_eventually (m : ℕ) (hm : 0 < m) (z : O)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ T : ℕ in atTop, ∀ n : ℕ, a * T ≤ n →
      ∀ D : ℕ, (D : ℝ) ≤ unitRoom T ^ 2 →
      ∀ s ⊆ unitSquare₂ m T,
        Set.InjOn (gridMap n) (shortWindow s (unitFrequency m z) D) ∧
        Set.InjOn (gridMap n) (sparseDifferences s (unitFrequency m z)) := by
  have hp := (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp unitRoom_tendsto
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    hp.eventually (eventually_gt_atTop (4 / a)),
    unitRoom_tendsto.eventually (eventually_ge_atTop (house (z : K))),
    unitRoom_tendsto.eventually (eventually_ge_atTop 2)] with T hT h₁ hz h₂ n hn D hD s hs
  refine unitSquare₂_inj hm hz h₂ (lt_of_lt_of_le ?_ hn) hD hs
  have hb : 4 < a * unitRoom T ^ 4 := (div_lt_iff₀' ha).mp h₁
  refine (mul_lt_mul_of_pos_right hb (pow_pos (unitRoom_pos T) 4)).trans_eq ?_
  rw [mul_assoc, ← pow_add, show 4 + 4 = 8 by decide, unitRoom_pow hT]

theorem unitSquare₂_displacement (m : ℕ) (hm : 0 < m) (z : O) (a : Fin 4 → O) :
    ∀ᶠ T : ℕ in atTop, ∀ i j, ∀ g ∈ unitSquare₂ m T,
      ht (displacement z a i j (unitScale m g : O)) ≤ unitRoom T ^ 2 := by
  let c := fun p : Fin 4 × Fin 4 => 2 * geoConst K * ‖emb (z * (a p.2 - a p.1))‖
  obtain ⟨B, hB⟩ := (Set.finite_range c).bddAbove
  filter_upwards [unitRoom_tendsto.eventually (eventually_ge_atTop B)] with T hT i j g hg
  have hle : 2 * geoConst K * ‖emb (z * (a j - a i))‖ ≤ unitRoom T :=
    (hB (Set.mem_range_self (i,j))).trans hT
  have hU : ‖emb (unitScale m g : O)‖ ≤ unitRoom T :=
    (pi_norm_le_iff_of_nonneg (unitRoom_pos T).le).mpr
      fun w => unitSquare₂_conjugates hm hg w.embedding
  have h' : ‖emb ((unitScale m g : O) - 1)‖ ≤ 2 * unitRoom T := by
    rw [emb_sub, emb_one]
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [unitRoom_one T])
  refine (ht_le_norm_emb _).trans ?_
  rw [displacement, emb_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left h' (norm_nonneg _))) (geoConst_pos K).le).trans ?_
  rw [sq]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hle (unitRoom_pos T).le)

theorem unitPool_displacement (m : ℕ) (hm : 0 < m) (z : O) (a : Fin 4 → O) :
    ∀ᶠ T : ℕ in atTop, ∀ i j, ∀ u ∈ unitPool m T,
      ht (displacement z a i j u) ≤ unitRoom T ^ 2 := by
  filter_upwards [unitSquare₂_displacement m hm z a] with T ht i j u hu
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hu
  exact ht i j g (unitSquare_sub _ _ hg)

theorem unitPool_lattice {R : Type*} [CommRing R] (φ : O →+* R)
    (m T : ℕ) (z : O) (a : Fin 4 → O) (ha : ∀ j, starO (a j) = a j) :
    ∀ i j, ∀ u ∈ unitPool m T, displacement z a i j u ∈ coneLattice (frozenLevel m) z φ := by
  intro i j u hu
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hu
  exact coneLattice_displacement φ _ ha (starO_unitScale _ _)
    ((coneE_mem _ _).mp (unitScale_frozen m g)).2 i j

theorem gridMap_eq_of_ht {n : ℕ} {x y : O} (hlt : ht (x - y) < n)
    (he : gridMap n x = gridMap n y) : x = y := by
  obtain ⟨v, hv⟩ : (n : O) ∣ x - y :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  by_contra hne
  have hv0 : v ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hv
    exact hne (sub_eq_zero.mp hv)
  rw [hv, show (n : O) * v = (n : ℤ) • v by rw [zsmul_eq_mul, Int.cast_natCast],
    ht_zsmul, Int.cast_natCast, Nat.abs_cast] at hlt
  exact hlt.not_ge (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_ht hv0))

lemma enlarged_close {z : O} {a : Fin 4 → O} {s U : Finset O} {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ i j, ∀ u ∈ U, ht (displacement z a i j u) ≤ B)
    {x : O} (hx : x ∈ enlarged z a s U) : ∃ y ∈ s, ht (x - y) ≤ B := by
  rcases Finset.mem_union.mp hx with h|h
  · exact ⟨x, h, by rw [sub_self, ht_zero]; exact hB⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨u, hu, hu'⟩ := Finset.mem_biUnion.mp hj
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu'
  exact ⟨y, hy, by rw [add_sub_cancel_left]; exact hd i j u hu⟩

/-- Uniform in the location of the cell, even if the cell itself is far
outside a chosen system of representatives for the quotient. -/
theorem enlarged_grid_inj {z : O} {a : Fin 4 → O} {U : Finset O} {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ i j, ∀ u ∈ U, ht (displacement z a i j u) ≤ B) {n h : ℕ}
    (hn : (h : ℝ) + 2 * B < n) (b : ConeIndex) :
    Set.InjOn (gridMap n) (↑(enlarged z a (coneCell h b) U) : Set O) := by
  intro x hx y hy he
  obtain ⟨x', hx', hx₁⟩ := enlarged_close hB hd hx
  obtain ⟨y', hy', hy₁⟩ := enlarged_close hB hd hy
  apply gridMap_eq_of_ht _ he
  rw [show x - y = (x - x') + (x' - y') - (y - y') by ring]
  refine (ht_sub_le _ _).trans_lt ?_
  linarith only [ht_add_le (x - x') (x' - y'), coneCell_ht hx' hy', hx₁, hy₁, hn]

namespace ConeSelection

variable {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)

def lattice := coneLattice (frozenLevel m) z (splitTuple q.φ)
def cell := coneCell h q.n
def price := dedekindZeta_residue K * coneCost (frozenLevel m) q.D (shellX T)
def density := ((frozenLevel m).absNorm : ℝ) * splitB q.D / q.price

theorem D_prime (p : ℕ) (hp : p ∈ q.D) : Nat.Prime p := (q.hS p (q.hD hp)).1

theorem lattice_index : q.lattice.index = (frozenLevel m).absNorm * splitB q.D := by
  have hu := (splitTuple_unit q.φ (fun p => q.D_prime p p.property)
    (z := z) (fun p => (q.hS p (q.hD p.property)).2.2.2.2)).2
  rw [lattice, coneLattice_index _ q.A q.hA hu, halfRing_card _ q.D_prime, splitB]

theorem price_pos (ht : 0 < T) : 0 < q.price := by
  let _ : Finite (O ⧸ frozenLevel m) :=
    (Ideal.absNorm_ne_zero_iff _).mp (absNorm_pos (frozenLevel_ne m)).ne'
  have hc := dedekindZeta_residue_pos K
  have hw : 0 < Nat.card (O ⧸ frozenLevel m)ˣ := Nat.card_pos
  have hb := splitB_pos q.D_prime
  have he := splitEta_pos q.D_prime
  have hx : 1 < shellX T :=
    one_lt_pow₀ (show 1 < 8 * T by omega) (by decide : 8 ≠ 0)
  have hl : 0 < Real.log (shellX T : ℝ) := Real.log_pos (by exact_mod_cast hx)
  rw [price, coneCost_split _ q.D_prime]
  positivity

theorem density_pos (ht : 0 < T) : 0 < q.density :=
  div_pos (mul_pos (Nat.cast_pos.mpr (absNorm_pos (frozenLevel_ne m)))
    (Nat.cast_pos.mpr (splitB_pos q.D_prime))) (q.price_pos ht)

def P (i : Fin 4) (x : O) : ℝ :=
  if x ∈ q.cell then latticeWeight q.lattice (shiftedPosition z q.b₀ i) x else 0

lemma P_prime (i : Fin 4) (x : O) (hx : q.P i x ≠ 0) :
    Prime (x + (q.b₀ + z * positions realPeriod i)) := by
  unfold P at hx
  split at hx
  · exact (latticeWeight_ne_zero.mp hx).2
  · exact (hx rfl).elim

lemma P_support (i : Fin 4) (x : O) (hx : x ∉ q.cell) : q.P i x = 0 :=
  ite_eq_right hx

lemma P_indicator (i : Fin 4) (x : O) : q.P i x = 0 ∨ q.P i x = 1 := by
  unfold P latticeWeight
  split
  · split <;> simp
  · simp

abbrev Γ (n : ℕ) := O ⧸ principalGrid n

def Δ (n : ℕ) : AddSubgroup (Γ n) := q.lattice.map (gridMap n)
def F (n : ℕ) (i : Fin 4) : Γ n → ℝ := liftWeights (gridMap n) q.cell (q.P i)

theorem Δ_card {n : ℕ} (hn : principalGrid n ≤ spanI (coneLevel (frozenLevel m) q.D)) :
    Nat.card (q.Δ n) * ((frozenLevel m).absNorm * splitB q.D) = n ^ 8 := by
  have hk : (gridMap n).ker ≤ q.lattice := by
    intro x hx
    apply coneLattice_level _ q.A q.hA z
    exact hn (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  have hs : Function.Surjective (gridMap n) := qModMk_surjective _
  rw [← q.lattice_index, ← AddSubgroup.index_map_eq _ hs hk, Δ,
    AddSubgroup.card_mul_index, ← principal_grid_norm, Ideal.absNorm_apply,
    Submodule.cardQuot_apply]

theorem F_support (n : ℕ) (i : Fin 4) (y : Γ n) (hy : y ∉ q.Δ n) : q.F n i y = 0 := by
  unfold F liftWeights
  refine Finset.sum_eq_zero fun x hx => ?_
  split
  · rename_i he
    rw [P, ite_eq_left hx]
    by_contra! hn
    exact hy ⟨x, (latticeWeight_ne_zero.mp hn).1, he⟩
  · rfl

theorem F_indicator {n : ℕ} (hi : Set.InjOn (gridMap n) (↑q.cell : Set O))
    (i : Fin 4) (y : Γ n) : q.F n i y = 0 ∨ q.F n i y = 1 := by
  by_cases hy : y ∈ q.cell.image (gridMap n)
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [F, lift_at _ _ _ (q.P_support i) x (fun t ht he => hi ht hx he)]
    exact q.P_indicator i x
  · refine Or.inl (Finset.sum_eq_zero fun x hx => ite_eq_right fun he => ?_)
    exact hy (Finset.mem_image.mpr ⟨x,hx,he⟩)

theorem F_mass (n : ℕ) [Fintype (Γ n)] :
    totalMass (q.F n) =
      ∑ i, ∑ x ∈ q.cell, latticeWeight q.lattice (shiftedPosition z q.b₀ i) x := by
  unfold totalMass F liftWeights
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), P, ite_eq_left hx]

theorem displacement_mem (n : ℕ) :
    ∀ i j, ∀ u ∈ unitPool m T,
      gridMap n (displacement z (positions realPeriod) i j u) ∈ q.Δ n := by
  intro i j u hu
  exact ⟨_, unitPool_lattice (splitTuple q.φ) m T z _ starO_position i j u hu, rfl⟩

private theorem mass_numeric {n h M p ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 1000)
    (hn : 0 ≤ n) (hh : n ≤ 1001 / 1000 * h)
    (hl : 4 * (1 - 2 * ε) * h ^ 8 ≤ (1 + ε) * p * M) :
    3.94 * n ^ 8 ≤ p * M := by
  apply le_of_mul_le_mul_left _ (show 0 < 1 + ε by positivity)
  have hpow := pow_le_pow_left₀ hn hh 8
  rw [mul_pow] at hpow
  have hnum : (1 + ε) * (3.94 * ((1001/1000 : ℝ) ^ 8)) ≤ 4 * (1 - 2 * ε) := by
    linarith only [he']
  calc
    _ ≤ (1 + ε) * (3.94 * ((1001/1000 : ℝ) ^ 8 * h ^ 8)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity)
    _ ≤ 4 * (1 - 2 * ε) * h ^ 8 := by
      rw [← mul_assoc (3.94 : ℝ), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hnum (by positivity)
    _ ≤ _ := hl.trans_eq (mul_assoc _ _ _)

theorem F_mass_lower {n : ℕ} [Fintype (Γ n)] (ht : 0 < T)
    (he : 0 < ε) (he' : ε ≤ 1 / 1000)
    (hj : principalGrid n ≤ spanI (coneLevel (frozenLevel m) q.D))
    (hn : (n : ℝ) ≤ 1001 / 1000 * h) :
    (3.94 : ℝ) * q.density * Fintype.card (q.Δ n) ≤ totalMass (q.F n) := by
  have hc : (Fintype.card (q.Δ n) : ℝ) *
      ((frozenLevel m).absNorm * (splitB q.D : ℝ)) = (n : ℝ)^8 := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast q.Δ_card hj
  have hlow : 4 * (1 - 2 * ε) * (h : ℝ)^8 ≤
      (1 + ε) * q.price * totalMass (q.F n) := by
    rw [F_mass, price, ← mul_assoc]
    exact q.hmass
  have hn' := mass_numeric he he' (Nat.cast_nonneg n) hn hlow
  rw [density, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (q.price_pos ht),
    mul_assoc (3.94 : ℝ), mul_comm _ (Fintype.card (q.Δ n) : ℝ), hc,
    mul_comm (totalMass _)]
  exact hn'

theorem cell_injective {n : ℕ} (hi : Set.InjOn (gridMap n)
    (↑(enlarged z (positions realPeriod) q.cell (unitPool m T)) : Set O)) :
    Set.InjOn (gridMap n) (↑q.cell : Set O) :=
  hi.mono fun _ hx => Finset.mem_union_left _ hx

theorem spectral_identity {n : ℕ} [Fintype (Γ n)] (hi : Set.InjOn (gridMap n)
    (↑(enlarged z (positions realPeriod) q.cell (unitPool m T)) : Set O)) :
    (𝔼 ξ, spectralPower (q.F n) ξ) = totalMass (q.F n) :=
  spectralPower_of_indicator _ (q.F_indicator (q.cell_injective hi))

/-- The remaining analytic target, at the exact normalization of the finite quotient. -/
theorem represents_of_loss {n : ℕ} [Fintype (Γ n)] (ht : 0 < T)
    (he : 0 < ε) (he' : ε ≤ 1 / 1000)
    (hj : principalGrid n ≤ spanI (coneLevel (frozenLevel m) q.D))
    (hn : (n : ℝ) ≤ 1001 / 1000 * h)
    (hi : Set.InjOn (gridMap n)
      (↑(enlarged z (positions realPeriod) q.cell (unitPool m T)) : Set O))
    (hl : (𝔼 ξ, loss (gridMap n) z (positions realPeriod) (unitPool m T) (q.F n) ξ) ≤
      3.93 * q.density * totalMass (q.F n)) : Represents z := by
  have hu : (unitPool m T).Nonempty :=
    (Finset.card_pos.mp (by rw [unitSquare_card]; positivity : 0 < (unitSquare m T).card)).image _
  have h := edge_positive (gridMap n) z (positions realPeriod) hu (q.F n)
    (q.F_support n) (q.displacement_mem n) (q.density_pos ht) (q.F_mass_lower ht he he' hj hn) hl
  exact represents_of_edge_pos (gridMap n) z q.b₀ (positions realPeriod) q.cell (unitPool m T)
    q.P (positions_units realPeriod period_equation) (unitPool_units m T) q.P_prime q.P_support
    (grid_displacement _ _ _ _ hi) h

end ConeSelection

structure UnitGridChoice {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S) where
  n : ℕ
  finite : Finite (ConeSelection.Γ n)
  level : principalGrid n ≤ spanI (coneLevel (frozenLevel m) q.D)
  lo : (h : ℝ) + 2 * unitRoom T ^ 2 < n
  hi : (n : ℝ) ≤ h + 5 * unitRoom T ^ 4
  size : (n : ℝ) ≤ 1001 / 1000 * h
  inj : Set.InjOn (gridMap n)
    (↑(enlarged z (positions realPeriod) q.cell (unitPool m T)) : Set O)
  short : ∀ n' : ℕ, h ≤ n' → ∀ D : ℕ, (D : ℝ) ≤ unitRoom T ^ 2 →
    ∀ s ⊆ unitSquare₂ m T,
      Set.InjOn (gridMap n') (shortWindow s (unitFrequency m z) D) ∧
      Set.InjOn (gridMap n') (sparseDifferences s (unitFrequency m z))

theorem unit_grid_eventually {m : ℕ} (hm : 0 < m) (z : O) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ T : ℕ in atTop, ∀ h : ℕ, a * T ≤ h →
      ∀ {S : Finset ℕ} {ε δ c C : ℝ} (q : ConeSelection m z ε δ c C T h S),
        Nonempty (UnitGridChoice q) := by
  have hp := (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp unitRoom_tendsto
  filter_upwards [eventually_gt_atTop 0, hp.eventually (eventually_ge_atTop (5000 / a)),
    shellBudget_sq, unitPool_displacement m hm z (positions realPeriod),
    unitSquare_inj_eventually m hm z ha] with T ht hlarge hb hd hi h hh S ε δ c C q
  have hr := unitRoom_pos T
  have hpow := unitRoom_pow ht
  have hs : shellBudget T ≤ 3 * unitRoom T ^ 4 := by
    apply le_of_sq_le_sq _ (by positivity)
    refine hb.trans ?_
    rw [← hpow]
    nlinarith only [pow_pos hr 8]
  have hsmall : 5000 * unitRoom T ^ 4 ≤ (h : ℝ) := by
    have he : 5000 ≤ a * unitRoom T ^ 4 := (div_le_iff₀' ha).mp hlarge
    apply le_trans _ hh
    refine (mul_le_mul_of_nonneg_right he (pow_pos hr 4).le).trans_eq ?_
    rw [mul_assoc, ← pow_add, show 4 + 4 = 8 by decide, hpow]
  let J := spanI (coneLevel (frozenLevel m) q.D)
  have hJ : 0 < J.absNorm := absNorm_pos (spanI_eq_zero.not.mpr q.hd)
  have hJ' : (J.absNorm : ℝ) ≤ 3 * unitRoom T ^ 4 := by
    unfold J
    rw [absNorm_spanI, coneLevel_norm]
    exact (Nat.cast_le.mpr (splitCost_mono q.hS q.hD)).trans (q.hbudget.trans hs)
  obtain ⟨n, hn, hn', hj, hf⟩ := principal_grid_choose J hJ
    (by positivity : 0 ≤ (h : ℝ) + 2 * unitRoom T ^ 2)
  have hu : (n : ℝ) ≤ h + 5 * unitRoom T ^ 4 := by
    have hle : unitRoom T ^ 2 ≤ unitRoom T ^ 4 :=
      pow_le_pow_right₀ (unitRoom_one T) (by decide)
    linarith only [hJ', hn', hle]
  have hsize : (n : ℝ) ≤ 1001 / 1000 * h := by linarith only [hu, hsmall]
  exact ⟨⟨n, hf, hj, hn, hu, hsize, enlarged_grid_inj (sq_nonneg _) hd hn _,
    fun n' hn' => hi n' (hh.trans (Nat.cast_le.mpr hn'))⟩⟩

def gridSide (δ : ℝ) (T : ℕ) := ⌊δ * (8 * T)⌋₊

theorem gridSide_bounds {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ T : ℕ in atTop, 0 < gridSide δ T ∧ 4 * δ * T ≤ gridSide δ T ∧
      (gridSide δ T : ℝ) ≤ δ * (8 * T) := by
  have ht : Tendsto (fun T : ℕ => (4 * δ) * T) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with T hT
  change 1 ≤ 4 * δ * T at hT
  have hl : 4 * δ * T ≤ gridSide δ T := by
    unfold gridSide
    linarith only [hT, Nat.lt_floor_add_one (δ * (8 * T))]
  exact ⟨by exact_mod_cast zero_lt_one.trans_le (hT.trans hl), hl, Nat.floor_le (by positivity)⟩

/-- Every sufficiently large scale admits the same fixed-side choice,
a split level with at most one deletion, and a compatible quotient. -/
theorem unit_grid_selection {m : ℕ} (hm : 0 < m) {z : O} (hz : z ≠ 0)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 1000) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      ∃ q : ConeSelection m z ε δ c C T (gridSide δ T) (shellSplit m z T),
        Nonempty (UnitGridChoice q) := by
  obtain ⟨δ, c, C, hδ, hc, hC, h⟩ := cone_selection m z he (by linarith)
  obtain ⟨_, _, _, _, hs⟩ := shellSplit_bounds m hz
  refine ⟨δ, c, C, hδ, hc, hC, ?_⟩
  filter_upwards [h, hs, gridSide_bounds hδ, unit_grid_eventually hm z
    (by positivity : 0 < 4 * δ)] with T hT hS hside hg
  obtain ⟨q⟩ := hT _ hside.1 hside.2.2 (shellSplit m z T) hS.1 hS.2.1
  exact ⟨q, hg _ hside.2.1 q⟩

end
end Twenty
end

-- FiberUnit
section
open Filter NumberField CMGold
open scoped Classical
namespace Twenty
noncomputable section

def unitIndicesEquiv (H : ℕ) : (Fin (H+1) × Fin (H+1)) ≃ ↥(unitIndices H) where
  toFun i := ⟨((i.1.val : ℤ), (i.2.val : ℤ)), mem_unitIndices.mpr (by dsimp; omega)⟩
  invFun i :=
    let hi := mem_unitIndices.mp i.property
    (⟨i.val.1.toNat, by omega⟩, ⟨i.val.2.toNat, by omega⟩)
  left_inv i := by apply Prod.ext <;> apply Fin.ext <;> simp
  right_inv i := by
    have hi := mem_unitIndices.mp i.property
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> omega

def unitPoolEquiv {m : ℕ} (hm : 0 < m) (T : ℕ) :
    (Fin (unitRadius m T + 1) × Fin (unitRadius m T + 1)) ≃ ↥(unitPool m T) :=
  (unitIndicesEquiv (unitRadius m T)).trans (Equiv.ofBijective
    (fun i : ↥(unitSquare m T) => (⟨(unitScale m i.val : O), Finset.mem_image.mpr
      ⟨i.val, i.property, rfl⟩⟩ : ↥(unitPool m T))) (by
      constructor
      · exact fun _ _ h => Subtype.ext (unitScale_injective hm (Units.ext (congrArg Subtype.val h)))
      · intro u
        obtain ⟨i,hi,he⟩ := Finset.mem_image.mp u.property
        exact ⟨⟨i,hi⟩, Subtype.ext he⟩))

theorem unitSide_tendsto {m : ℕ} (hm : 0 < m) :
    Tendsto (fun T => unitRadius m T + 1) atTop atTop := by
  have h := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
    (unitIndexCost_pos hm)
  exact tendsto_atTop_mono (fun T => Nat.le_succ (unitRadius m T))
    (tendsto_nat_floor_atTop.comp h)

variable {I : Type*} {F : I → Type*} [∀ i, Field (F i)]
variable {A : Type*} [AddCommGroup A]

def unitResidues (φ : ∀ i, O →+* F i) (z : O) : O →+ (∀ i, F i) where
  toFun x i := φ i x / φ i z
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [add_div]

lemma unitResidues_mul (φ : ∀ i, O →+* F i) {z : O} (hz : ∀ i, φ i z ≠ 0) (x : O) :
    unitResidues φ z (z*x) = fun i => φ i x := by
  funext i
  change φ i (z*x) / φ i z = _
  rw [map_mul, mul_div_cancel_left₀ _ (hz i)]

lemma unitResidues_unit (φ : ∀ i, O →+* F i) {z : O} (hz : ∀ i, φ i z ≠ 0)
    (d : O) (m : ℕ) (i : ℤ × ℤ) :
    unitResidues φ z (unitFrequency m (z*d) i) =
      fiberUnitLabel (coordinateProjection (unitScaleHom m) φ) (fun j => φ j d)
        ((coordinateGroupMap (unitScaleHom m) φ).rangeRestrict (Multiplicative.ofAdd i)) := by
  rw [unitFrequency, mul_assoc, unitResidues_mul φ hz]
  funext j
  exact map_mul (φ j) d _

theorem unit_edge_labels {m : ℕ} (hm : 0 < m) (T : ℕ) (π : O →+ A) (z : O)
    (a : Fin 4 → O) (i j : Fin 4) :
    edgeLabels π z a (unitPoolEquiv hm T) i j =
      fun w => unitQ π m (z * (a j - a i)) (unitIndicesEquiv (unitRadius m T) w) := rfl


variable [Fintype I] [DecidableEq I] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    [Fintype A]

set_option maxHeartbeats 1000000 in
theorem FiberParameters.unit_event {a C ε K v ρ B : ℝ} {M : ℕ}
    (p : FiberParameters a C ε K v ρ B M)
    {m : ℕ} (hm : 0 < m) (T : ℕ) (π : O →+ A) (z : O)
    (r : Fin 4 → O) (i j : Fin 4) (hd : IsUnit (r j - r i))
    (φ : ∀ i, O →+* F i) (hz : ∀ i, φ i z ≠ 0)
    (q : A →+ (∀ i, F i)) (hq : ∀ x, q (π x) = unitResidues φ z x)
    (b : ∀ i, F i) (P : A → ℂ) (hP : ∀ x, q x + b ∉ fiberUnits F → P x = 0)
    {S : ℝ} (hS : 0 ≤ S) (hC : 0 ≤ C)
    (hloc : ∀ y ∈ fiberUnits F, fiberMass q b P y ≤ C*S / Fintype.card (∀ i, (F i)ˣ))
    {N : ℕ} (hB : B ≤ (N:ℝ))
    (horder : ∀ i, N < orderOf (Units.map (φ i).toMonoidHom (unitScale m (1,0))))
    (hweight : B ≤ residueH F)
    (hsmall : (M : ℝ) * (ρ + fiberBoxError (∀ i, (F i)ˣ)
        (unitRadius m T + 1) (unitRadius m T + 1)) ≤ 1 / 2)
    {t : ℝ} (ht : 0 ≤ t)
    (htail : fiberWeight P (fiberTableEvent (unitSquare m T) (unitQ π m (z * (r j - r i)))
        (unitQ (unitResidues φ z) m (z * (r j - r i))) M (4*v*t*(unitSquare m T).card)) ≤
      C*S/(v * Real.sqrt v)) :
    fiberWeight P (fiberEvent (edgeLabels π z r (unitPoolEquiv hm T) i j) (a*t)) ≤ ε * S := by
  let σ := coordinateGroupMap (unitScaleHom m) φ
  let : Fintype σ.range := Fintype.ofFinite _
  have hcard : (Fintype.card σ.range : ℝ) ≤ Fintype.card (∀ i, (F i)ˣ) := by
    exact_mod_cast Fintype.card_le_of_injective (fun x : σ.range => x.val) Subtype.val_injective
  refine p.event (s := unitSquare m T) (unitIndicesEquiv (unitRadius m T))
    q b P hP hS hC hloc (coordinateProjection (unitScaleHom m) φ)
    (fun k => φ k (r j - r i)) (fun k => (hd.map (φ k)).ne_zero)
    (fun k => hB.trans (coordinateProjection_card (unitScaleHom m) φ
      (Multiplicative.ofAdd (1,0)) horder k)) hweight
    (unitQ π m (z * (r j - r i))) (unitQ (unitResidues φ z) m (z * (r j - r i)))
    (fun _ _ => hq _) σ.rangeRestrict σ.rangeRestrict_surjective 1 ?_ ?_ _ ht ?_ htail
  · intro w
    rw [one_mul, unitQ, hq]
    exact unitResidues_unit φ hz (r j - r i) m _
  · apply le_trans _ hsmall
    unfold fiberBoxError
    gcongr
  · intro ξ hξ
    exact (Finset.mem_filter.mp hξ).2

end
end Twenty
end

-- RayFiber
section
open Filter NumberField CMGold
open scoped Classical BigOperators
namespace Twenty
noncomputable section

section Rays

variable {R : Type*} [CommRing R] {W : Ideal O} {d : O}
    (A : QMod d ≃+* (O ⧸ W) × R × R) (b : (O ⧸ W)ˣ) (u v : Rˣ)

/-- The common quotient of the two conjugate components. -/
def rayParameter (a : QMod d) : R := (↑u⁻¹ : R) * (A a).2.1

lemma rayParameter_value (x : Rˣ) :
    rayParameter A u ((coneCRTUnits A).symm (b,u*x,v*x)) = (x : R) := by
  have h := (coneCRTUnits A).apply_symm_apply (b,u*x,v*x)
  have he : (A ((coneCRTUnits A).symm (b,u*x,v*x))).2.1 = (u : R) * x :=
    congrArg (fun p => p.2.1.val) h
  rw [rayParameter, he, ← mul_assoc, u.inv_mul, one_mul]

def raySlice (f : R → ℝ) (t : ℝ) : Set (QMod d) :=
  {a | a ∈ coneRays A b u v ∧ f (rayParameter A u a) = t}

theorem raySlice_stable (φ : O →+* R)
    (hA : ∀ x : O, A (qModMk d x) = (Ideal.Quotient.mk W x, φ x, φ (starO x)))
    (f : R → ℝ) (t : ℝ) {E : Subgroup Oˣ} (hE : E ≤ coneE W)
    (hf : ∀ e ∈ E, ∀ r : R, f (r * φ e) = f r) :
    ∀ e ∈ E, ∀ a, a * qModMk d e ∈ raySlice A b u v f t ↔ a ∈ raySlice A b u v f t := by
  intro e he a
  have hh : rayParameter A u (a * qModMk d e) = rayParameter A u a * φ e := by
    simp only [rayParameter, map_mul, hA, Prod.snd_mul, Prod.fst_mul, mul_assoc]
  simp only [raySlice, Set.mem_ofPred_eq, coneRays_stable A φ hA b u v e (hE he), hh, hf e he]

theorem raySlice_volume [Fintype Rˣ] [Fintype (QMod d)ˣ] (f : R → ℝ) (t : ℝ) :
    rayVolume (raySlice A b u v f t) = (Finset.univ.filter fun r : Rˣ => f r = t).card := by
  unfold rayVolume
  symm
  refine Finset.card_bij (fun x _ => (coneCRTUnits A).symm (b,u*x,v*x)) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x,rfl⟩,
      (congrArg f (rayParameter_value A b u v x)).trans (Finset.mem_filter.mp hx).2⟩
  · intro x _ y _ h
    exact mul_left_cancel (Prod.mk.inj (Prod.mk.inj ((coneCRTUnits A).symm.injective h)).2).1
  · intro a ha
    obtain ⟨_,⟨x,hx⟩,hh⟩ := Finset.mem_filter.mp ha
    rw [← hx, rayParameter_value] at hh
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩, Units.val_injective hx⟩

/-- An upper bound on invariant subsets also controls nonnegative functions
of the common parameter, with the uniform average over all unit values. -/
theorem ray_weighted [Fintype Rˣ] [Fintype (QMod d)ˣ] (φ : O →+* R)
    (hA : ∀ x : O, A (qModMk d x) = (Ideal.Quotient.mk W x, φ x, φ (starO x)))
    {E : Subgroup Oˣ} (hE : E ≤ coneE W)
    (f : R → ℝ) (hf : ∀ e ∈ E, ∀ r : R, f (r * φ e) = f r) (hf0 : ∀ r, 0 ≤ f r)
    {ι : Type*} (s : Finset ι) (x : ι → QMod d) (hs : ∀ i ∈ s, x i ∈ coneRays A b u v)
    {V : ℝ}
    (hbound : ∀ C : Set (QMod d), (∀ r ∈ C, IsUnit r) →
       (∀ e ∈ E, ∀ a, a * qModMk d e ∈ C ↔ a ∈ C) →
        ((s.filter fun i => x i ∈ C).card : ℝ) ≤ V * rayVolume C) :
    (∑ i ∈ s, f (rayParameter A u (x i))) ≤ V * ∑ r : Rˣ, f r := by
  let B := Finset.univ.image (fun r : Rˣ => f r)
  have hmem (i) (hi : i ∈ s) : f (rayParameter A u (x i)) ∈ B := by
    obtain ⟨r,hr⟩ := hs i hi
    rw [← hr, rayParameter_value]
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
  have h₁ (t : ℝ) :
      (∑ i ∈ s, if f (rayParameter A u (x i)) = t then f (rayParameter A u (x i)) else 0) ≤
      V * ∑ r : Rˣ, if f r = t then f r else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    have hu := hbound (raySlice A b u v f t) (fun r hr => coneRays_unit A b u v r hr.1)
      (raySlice_stable A b u v φ hA f t hE hf)
    rw [raySlice_volume, show (s.filter fun i => x i ∈ raySlice A b u v f t) =
      s.filter (fun i => f (rayParameter A u (x i)) = t) from
        Finset.filter_congr (fun i hi => and_iff_right (hs i hi))] at hu
    rw [Finset.sum_congr rfl (g := fun _ => t) (fun _ hr => (Finset.mem_filter.mp hr).2),
      Finset.sum_congr (s₁ := Finset.univ.filter fun r : Rˣ => f r = t)
        rfl (g := fun _ => t) (fun _ hr => (Finset.mem_filter.mp hr).2),
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
    by_cases ht : t ∈ B
    · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp ht
      exact mul_le_mul_of_nonneg_right hu (hf0 _)
    · have h₁' : (s.filter fun i => f (rayParameter A u (x i)) = t) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i hi h => ht (h ▸ hmem i hi)
      have h₂' : (Finset.univ.filter fun r : Rˣ => f r = t) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun r hr h => ht (Finset.mem_image.mpr ⟨r,hr,h⟩)
      simp [h₁', h₂']
  have h := Finset.sum_le_sum (s := B) (fun t _ => h₁ t)
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_comm (s := B) (t := Finset.univ)] at h
  simp only [Finset.sum_ite_eq] at h
  have hl : (∑ i ∈ s, if f (rayParameter A u (x i)) ∈ B then f (rayParameter A u (x i)) else 0) =
      ∑ i ∈ s, f (rayParameter A u (x i)) := Finset.sum_congr rfl fun i hi => ite_eq_left (hmem i hi)
  have hr (r : Rˣ) : f r ∈ B := Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩
  simpa only [hl, hr, ite_true] using h

end Rays


section Return

theorem residue_expect_map {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (π : G →* H) (hπ : Function.Surjective π) (f : H → ℝ) :
    (𝔼 g : G, f (π g)) = 𝔼 h : H, f h := by
  have he (h : H) : (𝔼 g : G, f (π g)) = 𝔼 g : G, f (h * π g) := by
    obtain ⟨g,rfl⟩ := hπ h
    symm
    exact Fintype.expect_equiv (Equiv.mulLeft g) _ _ fun x => congrArg f (map_mul π g x).symm
  have hh (g : G) : (𝔼 h : H, f (h * π g)) = 𝔼 h : H, f h :=
    Fintype.expect_equiv (Equiv.mulRight (π g)) _ _ fun _ => rfl
  calc
    _ = 𝔼 h : H, 𝔼 g : G, f (h * π g) := by simp_rw [← he]; rw [Fintype.expect_const]
    _ = _ := by rw [Finset.expect_comm]; simp_rw [hh]; rw [Fintype.expect_const]

variable {I G : Type*} [Fintype I] [DecidableEq I] [CommGroup G] [Fintype G]
    {F : I → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (π : ∀ i, G →* (F i)ˣ) (d : ∀ i, F i)

lemma fiber_return_nonneg (y : ∀ i, F i) :
    0 ≤ fiberReturn (fiberUnitLabel π d) (fiberUnits F) y := by
  refine Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => ?_
  split <;> norm_num

/-- The physical Schur weight is constant on the multiplicative orbits. -/
theorem fiber_return_mul (y : ∀ i, F i) (g : G) :
    fiberReturn (fiberUnitLabel π d) (fiberUnits F) (fun i => y i * (π i g : F i)) =
      fiberReturn (fiberUnitLabel π d) (fiberUnits F) y := by
  symm
  refine Fintype.expect_equiv (Equiv.mulRight g) _ _ fun x =>
    Fintype.expect_equiv (Equiv.mulRight g) _ _ fun z => ?_
  have h (a : G) : Equiv.mulRight g a = a * g := rfl
  simp only [fiber_units_mem, Pi.add_apply, Pi.sub_apply, fiberUnitLabel, h,
    map_mul, Units.val_mul]
  have he (i : I) :
      y i * (π i g : F i) +
        (d i * ((π i x : F i) * ↑(π i g)) - d i * ((π i z : F i) * ↑(π i g))) ≠ 0 ↔
      y i + (d i * ↑(π i x) - d i * ↑(π i z)) ≠ 0 := by
    rw [← mul_assoc, ← mul_assoc, ← sub_mul, ← add_mul]
    simp only [ne_eq, mul_eq_zero, (π i g).ne_zero, or_false]
  simp only [he]

variable {R : Type*} [CommRing R] [Fintype Rˣ]
    {W : Ideal O} {a : O} [Fintype (QMod a)ˣ]

set_option maxHeartbeats 700000 in
theorem ray_return_bound (A : QMod a ≃+* (O ⧸ W) × R × R) (b : (O ⧸ W)ˣ) (u v : Rˣ)
    (φ : O →+* R)
    (hA : ∀ x : O, A (qModMk a x) = (Ideal.Quotient.mk W x, φ x, φ (starO x)))
    {E : Subgroup Oˣ} (hE : E ≤ coneE W)
    (ψ : ∀ i, R →+* F i)
    (hψ : Function.Surjective (coordinateGroupMap (MonoidHom.id Rˣ) ψ))
    (hstable : ∀ e ∈ E, ∃ g : G, ∀ i, ψ i (φ e) = (π i g : F i))
    (hd : ∀ i, d i ≠ 0)
    {B : ℝ} (hB : 0 < B) (hcard : ∀ i, B ≤ (Nat.card (π i).range : ℝ))
    {ι : Type*} (s : Finset ι) (x : ι → QMod a) (hs : ∀ i ∈ s, x i ∈ coneRays A b u v)
    {V : ℝ} (hV : 0 ≤ V)
    (hbound : ∀ C : Set (QMod a), (∀ r ∈ C, IsUnit r) →
       (∀ e ∈ E, ∀ a', a' * qModMk a e ∈ C ↔ a' ∈ C) →
        ((s.filter fun i => x i ∈ C).card : ℝ) ≤ V * rayVolume C) :
    (∑ i ∈ s, fiberReturn (fiberUnitLabel π d) (fiberUnits F)
        (fun j => ψ j (rayParameter A u (x i)))) ≤
      V * Fintype.card Rˣ * (Real.exp (-residueH F / 2) + 2 / B) := by
  let f (r : R) := fiberReturn (fiberUnitLabel π d) (fiberUnits F) (fun i => ψ i r)
  have hf (e : Oˣ) (he : e ∈ E) (r : R) : f (r * φ e) = f r := by
    obtain ⟨g,hg⟩ := hstable e he
    simp only [f, map_mul, hg]
    exact fiber_return_mul π d _ g
  have hu : (𝔼 r : Rˣ, f r) ≤ Real.exp (-residueH F / 2) + 2 / B :=
    (residue_expect_map _ hψ (fun y => fiberReturn (fiberUnitLabel π d) (fiberUnits F)
      (fiberUnitVal y))).trans_le (fiber_unit_average π d hd hB hcard)
  refine (ray_weighted A b u v φ hA hE f hf (fun _ => fiber_return_nonneg _ _ _)
    s x hs hbound).trans ?_
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀' (by positivity)] at hu
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hu hV

end Return

end
end Twenty
end
