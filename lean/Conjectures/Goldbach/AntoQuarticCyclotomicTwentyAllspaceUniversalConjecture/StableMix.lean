import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.StableClasses
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Cube

/- Adapted from @zhengjieji, Parts 12, 13, 17 and 28 (108bb05fa).
   Goldbach community proofs, Apache License 2.0.
   https://www.apache.org/licenses/LICENSE-2.0
   A direct sieve for individual residues avoids a finite-index
   hypothesis on the two distinguished units of conductor 20. -/

open NumberField CMGold Finset Filter
open scoped Classical BigOperators Topology
open Seven (oneDegreePrimes mem_oneDegreePrimes oneDegreeBand mem_oneDegreeBand prime_of_prime_norm)

noncomputable section
namespace Twenty
namespace RayBound

def Uniform (T : ℕ) : Prop := ∀ {G : Type} [AddCommGroup G] [Fintype G]
    (τ : O →+ G), Function.Surjective τ → (∀ a, τ a = 0 → ∀ b, τ (a*b) = 0) →
    Fintype.card G ≤ T^2 → ∀ y z : G,
    |(𝔼 u : CubeDraw T 8, if τ (cubeSum u) + y = z then (1:ℝ) else 0) -
      1/(Fintype.card G : ℝ)| ≤ 1/(T:ℝ) * (1/(Fintype.card G:ℝ))

lemma uniform_eventually : ∀ᶠ T : ℕ in atTop, Uniform T := by
  let g := 2 * geoConst K + 1
  have hg := geoConst_pos K
  have hg' : 0 < g := by unfold g; positivity
  filter_upwards [eventually_gt_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((32*g)^8))]
    with T ht hl
  have ht' : (1:ℝ) < T := by exact_mod_cast ht
  have ht₀ : (0:ℝ) < T := by linarith only [ht']
  have hT : 0 < T := by omega
  let H := ⌈Real.sqrt T⌉₊
  let B := ⌈geoConst K * H⌉₊
  have hr : 1 ≤ Real.sqrt T := Real.one_le_sqrt.mpr ht'.le
  have hh : (H : ℝ) ≤ 2 * Real.sqrt T := by
    exact (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le.trans (by linarith only [hr])
  have hb : (B : ℝ) ≤ g * Real.sqrt T := by
    unfold g
    refine (Nat.ceil_lt_add_one (show 0 ≤ geoConst K * H by positivity)).le.trans ?_
    linarith only [mul_le_mul_of_nonneg_left hh hg.le,hr]
  have hH : T ≤ H ^ 2 := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow]
    exact (Real.sqrt_le_iff.mp (show Real.sqrt T ≤ H from Nat.le_ceil _)).2
  have hH' : T^2 < H^8 := by
    calc
      _ < T^4 := pow_lt_pow_right₀ ht (by decide)
      _ ≤ (H^2)^4 := Nat.pow_le_pow_left hH _
      _ = _ := by rw [← pow_mul]
  intro G _ _ τ hs hm hc y z
  refine (cube_uniform τ hs hm (hc.trans_lt hH') hT
    (show geoConst K * H ≤ B from Nat.le_ceil _) 8 y z).trans ?_
  have hG : 0 < (Fintype.card G:ℝ) := by positivity
  have hc' : (Fintype.card G:ℝ) ≤ (T:ℝ)^2 := by exact_mod_cast hc
  calc
    _ ≤ (32 * B / (T:ℝ))^8 := pow_le_pow_left₀ (cubeLoss_nonneg _ _) (cubeLoss_le _ _ hT) _
    _ ≤ (32 * (g * Real.sqrt T) / (T:ℝ))^8 := by gcongr
    _ = (32*g)^8 * (T:ℝ)^4 / T^8 := by
      rw [← mul_assoc,div_pow,mul_pow,show (Real.sqrt T)^8 = (T:ℝ)^4 by
        rw [show 8 = 2*4 by decide,pow_mul,Real.sq_sqrt ht₀.le]]
    _ ≤ (T:ℝ) * T^4 / T^8 := by gcongr
    _ = 1/(T:ℝ) * (1/(T:ℝ)^2) := by field_simp
    _ ≤ _ := by gcongr

variable {T a : ℕ} {R₀ R : ℝ} {d : O} {J : Finset (Ideal O)}

lemma level_bound (hp : ∀ P ∈ J, Prime P) (h : Fourth.logCost J ≤ Real.log T)
    (ht : 0 < T) : (level J).absNorm ≤ T := by
  have h' := Real.exp_le_exp.mpr h
  rw [Fourth.logCost,Real.exp_sum,Real.exp_log (Nat.cast_pos.mpr ht)] at h'
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [level,map_prod,Nat.cast_prod]
  refine le_trans (le_of_eq ?_) h'
  exact prod_congr rfl fun P hP =>
    (Real.exp_log (Nat.cast_pos.mpr (absNorm_pos (hp P hP).ne_zero))).symm

def weight (T : ℕ) (v : O) (y : QMod d) (u : CubeDraw T 8) : ℝ :=
  (nrm d : ℝ) / Fintype.card (CubeDraw T 8) *
    if qModMk d (v + cubeSum u) = y then 1 else 0

def bad (T : ℕ) (v : O) (P : Ideal O) (u : CubeDraw T 8) : ℝ :=
  if v + cubeSum u ∈ P then 1 else 0

lemma weight_nonneg (v : O) (y : QMod d) (u : CubeDraw T 8) :
    0 ≤ weight T v y u := by unfold weight; split <;> positivity

lemma bad_mem (v : O) (P : Ideal O) (u : CubeDraw T 8) : bad T v P u ∈ Set.Icc (0:ℝ) 1 := by
  unfold bad; split <;> simp

lemma crt_surj (h : IsCoprime (spanI d) (level J)) :
    Function.Surjective ((qModMk d).prod (Ideal.Quotient.mk (level J))) := by
  intro y
  obtain ⟨x,hx⟩ := (Ideal.quotientInfEquivQuotientProd _ _ h).surjective y
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨u,hx⟩

lemma weight_sum (v : O) (y : QMod d) (hp : ∀ P ∈ J, Prime P) :
    (∑ u : CubeDraw T 8, weight T v y u * ∏ P ∈ J, bad T v P u) =
    (nrm d : ℝ) * (𝔼 u : CubeDraw T 8, if qModMk d (v + cubeSum u) = y ∧
      v + cubeSum u ∈ level J then (1:ℝ) else 0) := by
  have he (u : CubeDraw T 8) :
      weight T v y u * ∏ P ∈ J, bad T v P u =
        (nrm d : ℝ) / Fintype.card (CubeDraw T 8) *
          if qModMk d (v + cubeSum u) = y ∧ v + cubeSum u ∈ level J then (1:ℝ) else 0 := by
    unfold weight bad
    rw [prod_ite_zero,prod_const_one]
    by_cases hy : qModMk d (v + cubeSum u) = y
    · simp [hy,level_mem hp]
    simp only [false_and, hy, ite_false, mul_zero, zero_mul]
  simp_rw [he]
  rw [Fintype.expect_eq_sum_div_card,← mul_sum]
  ring

set_option maxHeartbeats 500000 in
lemma crt_estimate (ht : 0 < T) (hu : Uniform T) (hd : d ≠ 0) (hn : nrm d ≤ T)
    (v : O) (y : QMod d) (hJ : J ⊆ band R₀ R d) (hc : Fourth.logCost J ≤ Real.log T) :
    |(∑ u : CubeDraw T 8, weight T v y u * ∏ P ∈ J, bad T v P u) -
      ∏ P ∈ J, 1/(P.absNorm:ℝ)| ≤ 1/(T:ℝ) * ∏ P ∈ J, 1/(P.absNorm:ℝ) := by
  have hp : ∀ P ∈ J, Prime P := fun P hP => band_prime (hJ hP)
  let _ := fintypeQMod hd
  let _ : Finite (O ⧸ level J) :=
    (Ideal.absNorm_ne_zero_iff _).mp (absNorm_pos (level_ne hp)).ne'
  let _ : Fintype (O ⧸ level J) := Fintype.ofFinite _
  let G := QMod d × (O ⧸ level J)
  let τ : O →+* G := (qModMk d).prod (Ideal.Quotient.mk (level J))
  have hcard : Fintype.card G = nrm d * (level J).absNorm := by
    rw [← Nat.card_eq_fintype_card,Nat.card_prod,natCard_qMod,
      ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  have hbound : Fintype.card G ≤ T^2 := by
    rw [hcard,sq]
    exact Nat.mul_le_mul hn (level_bound hp hc ht)
  have hm (a : O) (ha : τ a = 0) (b : O) : τ (a*b) = 0 := by rw [map_mul,ha,zero_mul]
  have h := hu τ.toAddMonoidHom (crt_surj (band_coprime hJ)) hm hbound (τ v) (y,0)
  have he (u : CubeDraw T 8) :
      (@ite ℝ (τ.toAddMonoidHom (cubeSum u) + τ v = (y,0)) (Classical.propDecidable _) 1 0) =
        if qModMk d (v + cubeSum u) = y ∧ v + cubeSum u ∈ level J then 1 else 0 := by
    have he' : τ.toAddMonoidHom (cubeSum u) + τ v = (y,0) ↔
        qModMk d (v + cubeSum u) = y ∧ v + cubeSum u ∈ level J := by
      change τ _ + τ _ = _ ↔ _
      rw [← map_add,add_comm]
      change (_,Ideal.Quotient.mk (level J) (v + cubeSum u)) = (_,_) ↔ _
      rw [Prod.mk.injEq,Ideal.Quotient.eq_zero_iff_mem]
    simp only [he']
  have hn' : (0:ℝ) < nrm d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hd))
  have he' : (nrm d:ℝ) * (1 / (Fintype.card G : ℝ)) = ∏ P ∈ J, 1/(P.absNorm:ℝ) := by
    rw [hcard, level, map_prod, Nat.cast_mul, Nat.cast_prod, prod_div_distrib, prod_const_one]
    field_simp
  simp_rw [he] at h
  rw [weight_sum v y hp, ← he', ← mul_sub, abs_mul, abs_of_pos hn', mul_left_comm (1/(T:ℝ))]
  exact mul_le_mul_of_nonneg_left h hn'.le

end RayBound
end Twenty
end
