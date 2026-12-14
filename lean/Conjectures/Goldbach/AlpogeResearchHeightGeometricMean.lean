import Conjectures.Goldbach.AlpogeResearchHeightPairTail
import Conjectures.Goldbach.AlpogeResearchNormCubicSupport

/-!
# The mean radical loss

Group the primitive splits according to the integer part of log(R/N),
using level zero also below N. The uniform cardinal estimate for pairs
of radical constraints pays at most an exponential factor in the level.
The summand decays by the reciprocal factor. The ABC estimate controls
the endpoint in level zero.
-/

noncomputable section
namespace Goldbach.MeanLoss
open Filter Real Goldbach.Splits Goldbach.SplitFamily

def R (N x : ℕ) : ℝ := rad (x*(N-x)*N)
def level (N x : ℕ) := ⌊log (R N x) - log (N : ℝ)⌋₊
def ratio (N x : ℕ) : ℝ := ((x*(N-x) : ℕ) : ℝ) / R N x

structure Split (N x : ℕ) : Prop where
  pos : 0 < x
  lt : x < N
  cp : x.Coprime N

lemma coprime_rad {m n : ℕ} (h : m.Coprime n) : rad (m*n) = rad m * rad n := by
  have he : rad (m.gcd n) * rad (m*n) = rad m * rad n :=
    Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul m n id
  rw [h.gcd_eq_one, show rad 1 = 1 by simp [rad], one_mul] at he
  exact he

variable {N x j : ℕ} {δ : ℝ}

lemma Split.product_pos (h : Split N x) : 0 < x*(N-x)*N :=
  Nat.mul_pos (Nat.mul_pos h.pos (Nat.sub_pos_of_lt h.lt)) (h.pos.trans h.lt)

lemma Split.rad_pos (h : Split N x) : 0 < R N x :=
  Nat.cast_pos.mpr (Goldbach.Splits.rad_pos h.product_pos)

lemma Split.low (h : Split N x) (hj : level N x = j) : Low N ((j:ℝ)+1) x := by
  have hh : weight N x ≤ log (R N x) := by
    have hp := Goldbach.Splits.rad_pos h.pos
    have hn := Goldbach.Splits.rad_pos (Nat.sub_pos_of_lt h.lt)
    have hN := Goldbach.Splits.rad_pos (h.pos.trans h.lt)
    unfold weight R
    rw [← log_mul (by positivity) (by positivity),
      coprime_rad (h.cp.mul_left ((Nat.coprime_self_sub_left h.lt.le).mpr h.cp)),
      coprime_rad ((Nat.coprime_sub_self_right h.lt.le).mpr h.cp), Nat.cast_mul, Nat.cast_mul]
    exact log_le_log (by positivity)
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hN))
  refine ⟨h.pos, h.lt, h.cp, ?_⟩
  subst j
  unfold level
  linarith only [hh, Nat.lt_floor_add_one (log (R N x) - log (N : ℝ))]

lemma Split.level_le (h : Split N x) : level N x ≤ ⌊2 * log (N : ℝ)⌋₊ := by
  have hn := h.pos.trans h.lt
  have hm : rad (x*(N-x)*N) ≤ N^3 := by
    refine (Nat.le_of_dvd h.product_pos (Nat.prod_primeFactors_dvd _)).trans ?_
    rw [pow_succ, sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h.lt.le (Nat.sub_le _ _))
  have hr := log_le_log h.rad_pos (show R N x ≤ (N:ℝ)^3 by unfold R; exact_mod_cast hm)
  rw [log_pow] at hr
  push_cast at hr
  exact Nat.floor_mono (by linarith : log (R N x) - log (N : ℝ) ≤ 2 * log (N : ℝ))

lemma abc_level (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ x, Split N x → log (N : ℝ) ≤ (1+δ) * log (R N x) := by
  obtain ⟨N₀, h₀⟩ := Conjectures.Goldbach.AlpogeResearchNormCubicSupportAux.lower
    Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
    0 1 1 1 one_pos one_pos one_pos δ hδ
  filter_upwards [eventually_ge_atTop N₀] with N hN
  intro x h
  have he : x + (N-x) = N := Nat.add_sub_of_le h.lt.le
  have ht : (N : ℝ) ≤ (R N x)^(1+δ) := by
    have hu := h₀ N hN x (N-x) N (rad (x*(N-x)*N)) h.pos (Nat.sub_pos_of_lt h.lt)
      ((Nat.coprime_sub_self_right h.lt.le).mpr h.cp) he (by simp) (by simp [Conjectures.Goldbach.AlpogeResearchNormCubicSupportAux.rad, rad])
    exact (pow_one (N : ℝ)) ▸ hu
  rw [← log_rpow h.rad_pos]
  exact log_le_log (Nat.cast_pos.mpr (h.pos.trans h.lt)) ht

lemma Split.term (h : Split N x) (hδ : 0 < δ) (hj : level N x = j)
    (ha : log (N : ℝ) ≤ (1+δ)*log (R N x)) :
    ratio N x ≤ exp ((1+δ)*log (N : ℝ) - j) := by
  have hn := h.pos.trans h.lt
  have hn' : 0 < (N : ℝ) := by positivity
  have hb : (j : ℝ) ≤ log (R N x) - log (N : ℝ) + δ * log (N : ℝ) := by
    subst j
    unfold level
    by_cases hc : 0 ≤ log (R N x) - log (N : ℝ)
    · exact (Nat.floor_le hc).trans (le_add_of_nonneg_right
        (mul_nonneg hδ.le (log_nonneg (by exact_mod_cast hn))))
    · rw [Nat.floor_eq_zero.mpr (by linarith only [hc]), Nat.cast_zero]
      linarith only [ha, mul_nonpos_of_nonneg_of_nonpos hδ.le (le_of_not_ge hc)]
  unfold ratio
  have hh : ((x*(N-x) : ℕ) : ℝ) ≤ (N : ℝ)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul h.lt.le (Nat.sub_le N x)
  refine (div_le_div_of_nonneg_right hh h.rad_pos.le).trans ?_
  rw [← log_le_iff_le_exp (div_pos (by positivity) h.rad_pos), log_div (by positivity)
    h.rad_pos.ne', log_pow]
  push_cast
  linarith only [hb]

lemma block {c : ℕ} (hδ : 0 < δ) (hl : 1 ≤ log (N : ℝ))
    (ha : ∀ x, Split N x → log (N : ℝ) ≤ (1+δ)*log (R N x))
    (hc : ∀ (u : ℝ) (s : Finset ℕ), (∀ x ∈ s, Low N u x) →
      s.card ≤ c * (bin (exp (u + δ * log (N : ℝ))) N + 1))
    (s : Finset ℕ) (hs : ∀ x ∈ s, Split N x ∧ level N x = j) :
    ∑ x ∈ s, ratio N x ≤ (2*c) * log (N : ℝ) * exp (1 + (1+2*δ)*log (N : ℝ)) := by
  let L := log (N : ℝ)
  let T := (j : ℝ) + 1 + δ * L
  let U := (1+δ)*L - j
  have hl₀ : 0 ≤ L := zero_le_one.trans hl
  have hb := hc ((j:ℝ)+1) s (fun x hx => (hs x hx).1.low (hs x hx).2)
  have hh : (s.card : ℝ) ≤ c * ((bin (exp T) N : ℝ) + 1) := by
    have hb' : s.card ≤ c * (bin (exp T) N + 1) := hb
    exact_mod_cast hb'
  have h1 : 1 ≤ exp T * L := one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp (by unfold T; positivity)) hl
  have hf : (bin (exp T) N : ℝ) ≤ exp T * L :=
    Nat.floor_le (mul_nonneg (exp_pos _).le hl₀)
  calc
    _ ≤ ∑ _x ∈ s, exp U :=
      Finset.sum_le_sum fun x hx => (hs x hx).1.term hδ (hs x hx).2 (ha x (hs x hx).1)
    _ = (s.card : ℝ) * exp U := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (c * (exp T * L + exp T * L)) * exp U := by
      exact mul_le_mul_of_nonneg_right
        (hh.trans (mul_le_mul_of_nonneg_left (add_le_add hf h1) (by positivity))) (exp_pos _).le
    _ = _ := by
      rw [show 1 + (1+2*δ)*log (N : ℝ) = T+U by unfold T U L; ring, exp_add T U]
      unfold L
      ring

lemma overhead {δ : ℝ} (hδ : 0 < δ) (c : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      ((⌊2 * log (N : ℝ)⌋₊ + 1 : ℕ) : ℝ) *
        (2 * (c : ℝ) * log (N : ℝ) * exp (1 + (1+2*δ)*log (N : ℝ))) ≤
          (N : ℝ) ^ (1+4*δ) := by
  have hb := (isLittleO_log_rpow_atTop hδ).bound zero_lt_one
  have hc := ((isLittleO_log_rpow_atTop hδ).const_mul_left (6 * (c : ℝ) * exp 1)).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hb,
    tendsto_natCast_atTop_atTop.eventually hc,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with N h1 h2 hl hn
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  change 1 ≤ log (N : ℝ) at hl
  have hl₀ := zero_le_one.trans hl
  have h3 : log (N : ℝ) ≤ (N : ℝ)^δ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hl₀, abs_of_nonneg
      (by positivity : 0 ≤ (N : ℝ)^δ), one_mul] using h1
  have h4 : 6 * (c : ℝ) * exp 1 * log (N : ℝ) ≤ (N : ℝ)^δ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ 6 * (c : ℝ) * exp 1 * log (N : ℝ)), abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)^δ),
      one_mul] using h2
  have hd : ((⌊2 * log (N : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * log (N : ℝ) := by
    push_cast
    linarith only [hl, Nat.floor_le (by positivity : 0 ≤ 2 * log (N : ℝ))]
  refine le_trans (mul_le_mul_of_nonneg_right hd (by positivity)) ?_
  rw [exp_add, mul_comm (1+2*δ), ← rpow_def_of_pos hp,
    show 1+4*δ = (δ+δ)+(1+2*δ) by ring, rpow_add hp (δ+δ) (1+2*δ), rpow_add hp δ δ]
  convert mul_le_mul_of_nonneg_right (mul_le_mul h4 h3 hl₀ (by positivity))
    (by positivity : 0 ≤ (N : ℝ)^(1+2*δ)) using 1
  ring

theorem estimate {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ s : Finset ℕ, (∀ x ∈ s, Split N x) →
      ∑ x ∈ s, ratio N x ≤ (N : ℝ) ^ (1+ε) := by
  let δ := ε / 4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨c, hc⟩ := uniform_card hδ
  filter_upwards [hc, abc_level hδ, overhead hδ c,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with N hn ha hb hl
  intro s hs
  have f (x : ℕ) (hx : x ∈ s) : level N x ∈ Finset.range (⌊2 * log (N : ℝ)⌋₊ + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hs x hx).level_le)
  rw [show 4*δ = ε by unfold δ; ring] at hb
  rw [← Finset.sum_fiberwise_of_maps_to f]
  refine le_trans ?_ hb
  rw [← nsmul_eq_mul, ← Finset.card_range (⌊2 * log (N : ℝ)⌋₊ + 1), ← Finset.sum_const]
  rw [Finset.card_range]
  refine Finset.sum_le_sum fun j _ => block (j := j) hδ hl ha hn _ ?_
  intro x hx
  exact ⟨hs x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩

end Goldbach.MeanLoss
end

theorem Conjectures.Goldbach.AlpogeResearchHeightGeometricMean : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let R : ℕ → ℝ := fun n => ((∏ p ∈ n.primeFactors, p : ℕ):ℝ)
    let L := Real.log (N:ℝ)
    let A := (Finset.Icc (1:ℕ) (N-1)).filter fun x => x.Coprime N
    (∑ x ∈ A, ((x*(N-x):ℕ):ℝ)/R (x*(N-x)*N)) ≤ (N:ℝ)^(1+ε)) := by
  classical
  intro ε hε
  obtain ⟨N₀, h⟩ := Filter.eventually_atTop.1 (Goldbach.MeanLoss.estimate hε)
  refine ⟨N₀, fun N hN _ => ?_⟩
  dsimp only
  apply h N hN
  intro x hx
  obtain ⟨hx, hc⟩ := Finset.mem_filter.mp hx
  obtain ⟨hp, hl⟩ := Finset.mem_Icc.mp hx
  exact ⟨hp, by omega, hc⟩
