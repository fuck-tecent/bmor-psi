import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C002PrimeTwist
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C013Erase

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Erase.Waves
/-! # Unmarking the largest wave pairing

The maximizing wave is selected from the unweighted word alone.
A single real array per possible word is therefore enough, regardless
of the size of the finite wave family.
-/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators
namespace Chowla.Law

variable {P : ℕ} {C : Obs} {D : Finset (Fin P → ℝ)}
variable {J : Type*} [Fintype J] [Nonempty J]

lemma primeGap_same_row (hs : (primes P).Nonempty) (a : ℕ → ℝ) (X n : ℕ) :
    (P : ℝ) * primeGap P (fun _ => a) n =
      ∑ i : Fin P, (markMean P X (n+i.val) - 1) * a i.val := by
  rw [primeGap, expect_comm]
  calc
    _ = ∑ v ∈ range P, 𝔼 p ∈ primes P, (Erase.mark p (n+v) - 1) * a v := by
      simpa only [card_range] using card_mul_expect (range P)
        (fun v => 𝔼 p ∈ primes P, (Erase.mark p (n+v) - 1) * a v)
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun i _ => ?_
      rw [← expect_mul, expect_sub_distrib, expect_const hs, markMean]

namespace WaveCode

/-- Test the real supporting wave for a dictionary entry. Only the
amplitude is clipped, to allow unused entries outside the unit ball. -/
def array (W : J → Fin P → ℂ) (d : ↥D) (_p v : ℕ) : ℝ :=
  if h : v < P then
    clip (d.val ⟨v,h⟩) * selectedWave W d.val ⟨v,h⟩
  else 0

lemma abs_array (W : J → Fin P → ℂ) (hW : ∀ j i, ‖W j i‖ ≤ 1)
    (d : ↥D) (p : ℕ) (_hp : p ∈ primes P) (v : ℕ) (hv : v ∈ range P) :
    |array W d p v| ≤ 1 := by
  rw [array, dite_eq_left (mem_range.mp hv), abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    ((abs_selectedWave_le W _ _).trans (hW _ _))).trans (abs_clip _)

/-- Pick the observed word, without any residue information in the entry. -/
def pick (hD : Slides P C D) (X n : ℕ) : ↥D := ⟨word P C X n, hD X n⟩

lemma array_pick (W : J → Fin P → ℂ) (hC : UnitBound C) (hD : Slides P C D)
    (X n : ℕ) (i : Fin P) :
    array W (pick hD X n) 0 i.val =
      C X (n+i.val) * waveTest W (fun _ _ => 1) C i X n := by
  rw [array, dite_eq_left i.isLt]
  have hw : (waveWord (fun _ _ => 1) C X n : Fin P → ℝ) = word P C X n := by
    funext i
    exact one_mul _
  simp only [pick, word, clip_eq_of_abs_le_one (hC _ _), waveTest, hw, one_mul]

lemma gap_support (hs : (primes P).Nonempty) (W : J → Fin P → ℂ)
    (hC : UnitBound C) (hD : Slides P C D) (X n : ℕ) :
    waveMax W (fun _ _ => 1) C X n - waveMax W (markMean P) C X n ≤
      (P:ℝ) * |primeGap P (array W (pick hD X n)) n| := by
  let g : Obs := fun X n => markMean P X n * C X n
  have hg : waveMax W (fun _ _ => 1) g X n = waveMax W (markMean P) C X n := by
    have hw : (waveWord (fun _ _ => 1) g X n : Fin P → ℝ) = waveWord (markMean P) C X n := by
      funext i
      exact one_mul _
    simp only [waveMax, hw]
  rw [← hg]
  apply (waveMax_sub_le W (fun _ _ => 1) C g X n).trans
  calc
    _ = -((P : ℝ) * primeGap P (array W (pick hD X n)) n) := by
      have hr : array W (pick hD X n) = (fun _ => array W (pick hD X n) 0) := rfl
      rw [hr, primeGap_same_row hs _ X n, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [array_pick W hC hD]
      dsimp only [g]
      ring
    _ ≤ _ := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) (Nat.cast_nonneg _)

end WaveCode

/-- Integral comparison of unnormalized maxima. The price only involves
the number of words, independently of the number of waves. -/
theorem I_waveMax_sub_markMean (u : Cut) (b : ℕ) (hP : 0 < P) (hs : (primes P).Nonempty)
    (hC : UnitBound C) (hD : Slides P C D) (W : J → Fin P → ℂ)
    (hW : ∀ j i, ‖W j i‖ ≤ 1) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    I u b (waveMax W (fun _ _ => 1) C) - I u b (waveMax W (markMean P) C) ≤
      P * (b * Erase.price (primes P).card D.card t) := by
  have h₁ := (bdd_const 1).waveMax hC.bdd W
  have hm : Bdd (markMean P) := ⟨2*P, markMean_bound P⟩
  have h₂ := hm.waveMax hC.bdd W
  have hA := WaveCode.abs_array (D := D) W hW
  have hG := (bdd_primeGap hP hs hA (WaveCode.pick hD)).abs
  rw [← I_sub u b h₁ h₂]
  apply (I_mono u b (h₁.sub h₂) ((bdd_const (P : ℝ)).mul hG)
    (WaveCode.gap_support hs W hC hD)).trans
  rw [I_const_mul u b _ hG]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he := I_abs_primeGap u b hP hs hA (WaveCode.pick hD) ht ht'
  rw [Fintype.card_coe] at he
  exact he

/-- The normalized form of the unmarking estimate for wave maxima. -/
theorem I_waveMax_one_le_markMean (u : Cut) (b : ℕ) (hP : 0 < P) (hs : (primes P).Nonempty)
    (hC : UnitBound C) (hD : Slides P C D) (W : J → Fin P → ℂ)
    (hW : ∀ j i, ‖W j i‖ ≤ 1) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    I u b (waveMax W (fun _ _ => 1) C) / P ≤ I u b (waveMax W (markMean P) C) / P +
      b * Erase.price (primes P).card D.card t := by
  have hp : 0 < (P : ℝ) := by exact_mod_cast hP
  rw [add_comm, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hp, mul_comm _ (P : ℝ)]
  exact I_waveMax_sub_markMean u b hP hs hC hD W hW ht ht'

end Chowla.Law
end
end

-- Chowla.Law.Criterion
/-! # The ordinary correlation estimate at a prime scale -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

variable {u : Cut} {s : Finset ℕ} {P : ℕ} {f g C : Obs}
  {t η r ε K : ℝ} {D : Finset (Fin P → ℝ)}

def correlation (u : Cut) (s : Finset ℕ) : ℝ :=
  I u 1 (fun _ n => ∏ h ∈ s, L (n+h))

theorem unmarked_small {J : Type*} [Fintype J] [Nonempty J]
    (hP : 0 < P) (hne : (primes P).Nonempty)
    (hC : UnitBound C) (hD : Slides P C D)
    (W : J → Fin P → ℂ) (hW : ∀ i j, ‖W i j‖ ≤ 1)
    (hw : I u (2*P) (waveMax W (markMean P) C) ≤ 16*η*P^2)
    (hr : 0 < r) (hr' : r ≤ 1 / 3)
    (hp : Erase.price (primes P).card D.card r ≤ η)
    (hK : 0 < K) (h : ∀ X n, |unmarked P s C X n| ≤
       ε + K/P * waveMax W (fun _ _ => 1) C X n) :
    |I u (2*P) (unmarked P s C)| ≤ (2*ε + 18*K*η)*P := by
  have hdiff := I_waveMax_sub_markMean u (2*P) hP hne hC hD W hW hr hr'
  push_cast at hdiff
  have h₁ : I u (2*P) (waveMax W (fun _ _ => 1) C) ≤ 18*η*P^2 := by
    have hp' := mul_le_mul_of_nonneg_left hp (sq_nonneg (P:ℝ))
    linarith only [hdiff, hw, hp']
  have hb := bdd_unmarked P s hC
  have hv := (bdd_const 1).waveMax hC.bdd W
  have ha := (bdd_const (K/P)).mul hv
  apply (abs_I_le _ _ hb).trans
  apply (I_mono u (2*P) hb.abs ((bdd_const ε).add ha) h).trans
  rw [I_add _ _ (bdd_const ε) ha, I_const, I_const_mul _ _ _ hv, Nat.cast_mul, Nat.cast_ofNat]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ K/P by positivity))).trans
  exact le_of_eq (by field_simp)

theorem marked_small (hP : 0 < P) (hne : (primes P).Nonempty)
    (hC : UnitBound C) (hD : Slides P C D)
    (hr : 0 < r) (hr' : r ≤ 1 / 3)
    (hp : Erase.price (primes P).card ((2*P+2) * D.card^(2*s.sup id + 1)) r ≤ η)
    (hu : |I u (2*P) (unmarked P s C)| ≤ (2*ε + 18*K*η)*P) :
    |I u (2*P) (marked P s C) / (P:ℝ)| ≤ 2*ε + (18*K+2)*η := by
  rw [abs_div, Nat.abs_cast, div_le_iff₀ (by positivity : (0:ℝ) < P)]
  have hm := I_marked_sub_unmarked u s hP hne hC hD hr hr'
  have h := abs_sub_abs_le_abs_sub (I u (2*P) (marked P s C)) (I u (2*P) (unmarked P s C))
  have hb := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg P : (0:ℝ) ≤ P)
  linarith only [h,hm,hu,hb]

theorem bound_at_scale {J : Type*} [Fintype J] [Nonempty J]
    (hP : 0 < P) (hne : (primes P).Nonempty)
    (hC : UnitBound C) (hD : Slides P C D)
    (hη : 0 < η) (hg : Fit u 2 g (η^2)) (hcost : recoveryCost u P g C ≤ η)
    (hr : 0 < r) (hr' : r ≤ 1 / 3)
    (hp : Erase.price (primes P).card D.card r ≤ η)
    (hp' : Erase.price (primes P).card ((2*P+2) * D.card^(2*s.sup id + 1)) r ≤ η)
    (W : J → Fin P → ℂ) (hW : ∀ i j, ‖W i j‖ ≤ 1)
    (hw : I u (2*P) (waveMax W (markMean P) (fun _ n => L n)) ≤ η * P^2)
    (hK : 0 < K)
    (h : ∀ X n, |unmarked P s C X n| ≤ ε + K/P * waveMax W (fun _ _ => 1) C X n) :
    |correlation u s| ≤ 2*ε + (5*s.card + 18*K + 2)*η := by
  let t := η / (8*(P:ℝ)^3 + 1)
  have ht : 0 < t := by unfold t; positivity
  have htη : t ≤ η :=
    div_le_self hη.le (le_add_of_nonneg_left (by positivity))
  have hb : t * (8*(P:ℝ)^3 + 1) ≤ η :=
    (div_mul_cancel₀ _ (by positivity : 8*(P:ℝ)^3 + 1 ≠ 0)).le
  obtain ⟨f,hf,hfS,hfP,hc⟩ := refine_prediction s hP ht htη hg hC hcost
  have hpred := hf.wave_prediction hP ht htη hb hfP hC hc W hW hw
  have hclear := unmarked_small hP hne hC hD W hW hpred hr hr' hp hK h
  have hmark := marked_small hP hne hC hD hr hr' hp' hclear
  have hl := (hf.restrict (show 1 ≤ 4*P by omega)).products ht s
    (Exterior.shift_of_differences hfS)
  have ha := product_recovery u s hP hne hf.bound hC
  have ha' := (abs_sub_abs_le_abs_sub _ _).trans ha
  have hl' := (abs_sub_abs_le_abs_sub _ _).trans hl
  have h₁ := mul_le_mul_of_nonneg_left htη (Nat.cast_nonneg s.card : (0:ℝ) ≤ _)
  have h₂ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg s.card : (0:ℝ) ≤ _)
  unfold correlation
  push_cast at hl'
  linarith only [hmark, ha', hl', h₁, h₂]

end Chowla.Law
end
end

-- Chowla.Law.Deduction
/-! # From prime scales to ordinary cutoffs -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

def PrimeCount : Prop :=
  ∀ᶠ P : ℕ in atTop, (P:ℝ) ≤ 8 * Real.log P * (primes P).card

theorem correlation_eq_zero (u : Cut) (s : Finset ℕ) (hcount : PrimeCount)
    (hr : Recovery u) (hd : Detection u s) : correlation u s = 0 := by
  by_contra h
  let ε := |correlation u s| / 4
  have he : 0 < ε := div_pos (abs_pos.mpr h) (by norm_num)
  obtain ⟨K,hK,det⟩ := hd ε he
  let B := 5*(s.card:ℝ) + 18*K + 2
  have hB : 0 < B := by unfold B; positivity
  let η := ε / B
  have hη : 0 < η := div_pos he hB
  obtain ⟨a,t,ha,ht,ht',prices⟩ := eventually_prices s hη
  unfold PrimeCount at hcount
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((eventually_gt_atTop 0).and (hcount.and (prices.and (det η hη))))
  obtain ⟨P,hP,C,D,g,hC,hD,hcard,hg,hcost⟩ := hr _ (lt_min ha hη) N
  obtain ⟨hP',hcnt,hprices,hdet⟩ := hN P hP
  have hne : (primes P).Nonempty := by
    by_contra hem
    have hp : P = 0 := by simpa [not_nonempty_iff_eq_empty.mp hem] using hcnt
    exact hP'.ne' hp
  have hd' : 0 < D.card := card_pos.mpr ⟨_, hD 0 0⟩
  obtain ⟨hp,hp'⟩ := hprices hcnt D.card hd' (hcard.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
  obtain ⟨d,W,hW,hw,hdet'⟩ := hdet C D hC hD
  have hh := bound_at_scale hP' hne hC hD hη
    (hg.weaken (pow_le_pow_left₀ (lt_min ha hη).le (min_le_right _ _) 2))
    (hcost.trans (min_le_right _ _)) ht ht' hp hp' W hW hw hK hdet'
  change |correlation u s| ≤ 2*ε + B*η at hh
  have hη' : B*η = ε := mul_div_cancel₀ _ hB.ne'
  have hε' : 4*ε = |correlation u s| := by dsimp [ε]; ring
  linarith only [hh,hη',hε',he]

theorem correlation_shift (u : Cut) (s : Finset ℕ) (a : ℕ) :
    correlation u (s.image (fun i => a+i)) = correlation u s := by
  unfold correlation
  have hi : Set.InjOn (fun i : ℕ => a+i) (s : Set ℕ) :=
    fun _ _ _ _ e => Nat.add_left_cancel e
  rw [← I_shift u 1 (unit_L.prod_shifts s).bdd a]
  simp only [prod_image hi, Nat.add_assoc]

/-- The two ordinary law estimates imply vanishing at every cutoff. -/
theorem shifted_of_recovery_detection (hcount : PrimeCount)
    (hr : ∀ u : Cut, Recovery u)
    (hd : ∀ (u : Cut) (s : Finset ℕ), 0 ∈ s → Detection u s) :
    ShiftChowla := by
  intro s hs
  let a := s.min' hs
  let S := s.image (fun i => i - a)
  have hz : 0 ∈ S := mem_image.mpr ⟨a, min'_mem _ _, Nat.sub_self _⟩
  have he : S.image (fun i => a+i) = s := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      rwa [Nat.add_sub_of_le (show a ≤ k from min'_le s k hk)]
    exact fun hi => mem_image.mpr ⟨i-a, mem_image.mpr ⟨i,hi,rfl⟩,
      Nat.add_sub_of_le (show a ≤ i from min'_le s i hi)⟩
  rw [tendsto_iff_ultrafilter]
  intro U hU
  let u : Cut := ⟨U,hU⟩
  have h : correlation u s = 0 := by
    rw [← he, correlation_shift]
    exact correlation_eq_zero u S hcount (hr u) (hd u S hz)
  have hi := tendsto_I u 1 (unit_L.prod_shifts s).bdd
  unfold correlation at h
  rw [h] at hi
  unfold raw at hi
  simpa only [mean, one_mul] using hi

end Chowla.Law
end
end

-- Chowla.LogWeight.Powers
/-! # Summing the uniform power savings over the hyperbola -/

noncomputable section
open Finset Filter
namespace Chowla.LogWeight

private theorem fourth (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (1/4:ℝ)) ^ 4 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private theorem third (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (1/4:ℝ)) ^ 3 = x ^ (3/4:ℝ) := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private theorem diff_bound (i : ℕ) :
    (((i+1:ℕ):ℝ) ^ (3/4:ℝ))⁻¹ ≤
      4 * ((((i+1:ℕ):ℝ) ^ (1/4:ℝ)) - (i:ℝ) ^ (1/4:ℝ)) := by
  let a := ((i+1:ℕ):ℝ) ^ (1/4:ℝ)
  let b := (i:ℝ) ^ (1/4:ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have h : b ≤ a := Real.rpow_le_rpow (by positivity) (by simp) (by norm_num)
  rw [← third _ (by positivity)]
  change (a^3)⁻¹ ≤ 4 * (a-b)
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  have he : a^4 - b^4 = 1 := by
    unfold a b
    rw [fourth _ (by positivity), fourth _ (by positivity)]
    simp
  calc
    _ = (a-b) * (a^3 + a^2*b + a*b^2 + b^3) := by rw [← he]; ring
    _ ≤ (a-b) * (4*a^3) := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h)
      linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb h 2) ha.le,
        pow_le_pow_left₀ hb h 3]
    _ = _ := by ring

theorem hyperbola (x : ℕ) :
    (∑ m ∈ Icc 1 x, ((x:ℝ) / m) ^ (3/4:ℝ)) ≤ 4 * (x:ℝ) := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [Nat.add_comm 1]
  calc
    _ ≤ ∑ i ∈ range x, (4 * (x:ℝ) ^ (3/4:ℝ)) *
        ((((i+1:ℕ):ℝ) ^ (1/4:ℝ)) - (i:ℝ) ^ (1/4:ℝ)) := by
      refine sum_le_sum fun i _ => ?_
      rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left (diff_bound i) (by positivity : 0 ≤ (x:ℝ)^(3/4:ℝ))).trans_eq
        (by ring)
    _ = _ := by
      rw [← mul_sum, sum_range_sub (fun i : ℕ => (i:ℝ) ^ (1/4:ℝ)),
        Nat.cast_zero, Real.zero_rpow (by norm_num), sub_zero, ← third _ (by positivity),
        mul_assoc, ← pow_succ, fourth _ (by positivity)]

theorem log_deficit (x : ℕ) :
    (∑ i ∈ Icc 1 x, (Real.log x - Real.log i)) ≤ 8 * (x:ℝ) := by
  calc
    _ ≤ ∑ i ∈ Icc 1 x, 2 * ((x:ℝ) / i) ^ (3/4:ℝ) := by
      refine sum_le_sum fun i hi => ?_
      have hi₀ := (mem_Icc.mp hi).1
      have hx := hi₀.trans (mem_Icc.mp hi).2
      rw [← Real.log_div (by positivity) (by positivity)]
      have h := Real.log_le_rpow_div (x := (x:ℝ)/i) (by positivity) (by norm_num : (0:ℝ) < 3/4)
      linarith only [h, show 0 ≤ ((x:ℝ)/i)^(3/4:ℝ) by positivity]
    _ ≤ _ := by rw [← mul_sum]; linarith only [hyperbola x]

end Chowla.LogWeight
end

-- Chowla.LogWeight.Convolution
/-! # The elementary log-weighted convolution for Liouville twists

For any constant c the kernel (λ Λ + c)χ convolved with λχ gives
λχ log plus c χ times the sum of λ over divisors. This last divisor
sum has absolute value at most one by multiplication over prime powers.
-/

noncomputable section
open Finset Filter
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta
namespace Chowla.LogWeight

private theorem alternating (k : ℕ) :
    let a := ∑ i ∈ range k, (-1:ℤ)^i
    0 ≤ a ∧ a ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    dsimp only at ih ⊢
    rw [sum_range_succ']
    simp only [pow_succ, mul_neg, mul_one, sum_neg_distrib, pow_zero]
    omega

theorem divisor_sum_le (n : ℕ) :
    0 ≤ ∑ d ∈ n.divisors, ArithmeticFunction.liouville d ∧
      ∑ d ∈ n.divisors, ArithmeticFunction.liouville d ≤ 1 := by
  refine Nat.recOnPrimeCoprime ?_ ?_ ?_ n
  · simp
  · intro p k hp
    rw [Nat.sum_divisors_prime_pow hp]
    simp only [ArithmeticFunction.liouville_apply (pow_ne_zero _ hp.ne_zero),
      ArithmeticFunction.cardFactors_pow, ArithmeticFunction.cardFactors_apply_prime hp, mul_one]
    exact alternating _
  intro a b _ _ hab ha hb
  have h := (ArithmeticFunction.isMultiplicative_liouville.mul
    ArithmeticFunction.isMultiplicative_zeta.natCast).map_mul_of_coprime hab
  simp only [ArithmeticFunction.coe_mul_zeta_apply] at h
  rw [h]
  exact ⟨mul_nonneg ha.1 hb.1, (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans_eq (one_mul _)⟩

theorem sum_hyperbola {A : Type*} [AddCommMonoid A] (f : ℕ → ℕ → A) (x : ℕ) :
    ∑ n ∈ Icc 1 x, ∑ d ∈ n.divisors, f d (n / d) =
    ∑ d ∈ Icc 1 x, ∑ m ∈ Icc 1 (x/d), f d m := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun a => ⟨a.2,a.1 / a.2⟩)
    (fun a => ⟨a.1*a.2,a.1⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨n,d⟩ h
    simp only [mem_sigma, mem_Icc] at h ⊢
    have hd := Nat.pos_of_mem_divisors h.2
    have hdn := Nat.le_of_dvd h.1.1 (Nat.dvd_of_mem_divisors h.2)
    exact ⟨⟨hd,hdn.trans h.1.2⟩,Nat.div_pos hdn hd,Nat.div_le_div_right h.1.2⟩
  · rintro ⟨d,m⟩ h
    simp only [mem_sigma, mem_Icc] at h ⊢
    have hd : 0 < d := h.1.1
    have hm : 0 < m := h.2.1
    have hx := (Nat.le_div_iff_mul_le hd).mp h.2.2
    rw [Nat.mul_comm] at hx
    exact ⟨⟨Nat.mul_pos hd hm,hx⟩,Nat.mem_divisors.mpr
      ⟨dvd_mul_right _ _,(Nat.mul_pos hd hm).ne'⟩⟩
  · rintro ⟨n,d⟩ h
    have hd := Nat.dvd_of_mem_divisors (mem_sigma.mp h).2
    simp [Nat.mul_div_cancel' hd]
  · rintro ⟨d,m⟩ h
    have hd : 0 < d := (mem_Icc.mp (mem_sigma.mp h).1).1
    simp [Nat.mul_div_cancel_left _ hd]

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

def coeff (n : ℕ) : ℂ := (L n : ℂ) * χ n
def kernel (c : ℂ) (n : ℕ) : ℂ := ((L n : ℂ) * (Λ n : ℂ) + c) * χ n
def correction (c : ℂ) (n : ℕ) : ℂ :=
  c * χ n * (∑ d ∈ n.divisors, (L d : ℂ))

theorem norm_L (n : ℕ) : ‖(L n : ℂ)‖ ≤ 1 := by
  by_cases h : n = 0
  · simp [h,L]
  simp [L,ArithmeticFunction.liouville_apply h]

theorem coeff_one (n : ℕ) : ‖coeff χ n‖ ≤ 1 := by
  rw [coeff, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_L _)).trans (χ.norm_le_one _)

theorem coeff_mul (d m : ℕ) : coeff χ (d*m) = coeff χ d * coeff χ m := by
  simp only [coeff, L, ArithmeticFunction.liouville_apply_mul, Int.cast_mul,
    Complex.ofReal_mul, Nat.cast_mul, map_mul]
  ring

theorem norm_correction (c : ℂ) (n : ℕ) : ‖correction χ c n‖ ≤ ‖c‖ := by
  have h : ‖∑ d ∈ n.divisors, (L d : ℂ)‖ ≤ 1 := by
    simp only [L, ← Complex.ofReal_sum, ← Int.cast_sum, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by exact_mod_cast (divisor_sum_le n).1)]
    exact_mod_cast (divisor_sum_le n).2
  rw [correction, norm_mul, norm_mul]
  exact (mul_le_of_le_one_right (by positivity) h).trans
    (mul_le_of_le_one_right (by positivity) (χ.norm_le_one _))

theorem identity (c : ℂ) (n : ℕ) :
    coeff χ n * (Real.log n : ℂ) =
      (∑ d ∈ n.divisors, coeff χ d * kernel χ c (n/d)) - correction χ c n := by
  have h : ∑ d ∈ n.divisors, (Λ (n/d) : ℂ) = (Real.log n : ℂ) := by
    rw [← Nat.sum_divisorsAntidiagonal (fun _ m => (Λ m : ℂ)),
      Nat.sum_divisorsAntidiagonal' (fun _ m => (Λ m : ℂ)), ← Complex.ofReal_sum,
      ArithmeticFunction.vonMangoldt_sum]
  rw [eq_sub_iff_add_eq, ← h, correction, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hn := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hχ : χ (d:ℕ) * χ (n/d:ℕ) = χ n := by rw [← map_mul, ← Nat.cast_mul, hn]
  have hL : (L d : ℂ) * (L (n/d) : ℂ) = (L n : ℂ) := by
    simp only [L, ← Complex.ofReal_mul, ← Int.cast_mul, ← ArithmeticFunction.liouville_apply_mul, hn]
  simp only [kernel, coeff, ← hχ, ← hL]
  ring

theorem weighted_sum (c : ℂ) (x : ℕ) :
    (∑ n ∈ Icc 1 x, coeff χ n * (Real.log n : ℂ)) =
    (∑ d ∈ Icc 1 x, coeff χ d * ∑ m ∈ Icc 1 (x/d), kernel χ c m) -
    ∑ n ∈ Icc 1 x, correction χ c n := by
  simp_rw [identity χ c, sum_sub_distrib, mul_sum]
  rw [sum_hyperbola (fun d m => coeff χ d * kernel χ c m)]

end Chowla.LogWeight
end

-- Chowla.LogWeight.Estimate
/-! # Cancellation of the log-weighted Liouville sum -/

noncomputable section
open Finset Filter Complex
open scoped ArithmeticFunction.vonMangoldt
namespace Chowla.LogWeight

variable {q : ℕ} {χ : DirichletCharacter ℂ q} {c : ℂ} {K : ℝ}

/-- The kernel estimate needed on the shorter variable of the convolution. -/
structure Saving (χ : DirichletCharacter ℂ q) (c : ℂ) (K : ℝ) : Prop where
  base : 1 ≤ K
  center : ‖c‖ ≤ K
  estimate : ∀ x : ℕ, 1 ≤ x → ‖∑ n ∈ Icc 1 x, kernel χ c n‖ ≤ K * (x:ℝ)^(3/4:ℝ)

theorem Saving.weighted (h : Saving χ c K) (x : ℕ) :
    ‖∑ n ∈ Icc 1 x, coeff χ n * (Real.log n : ℂ)‖ ≤ 5*K*x := by
  have hK : 0 ≤ K := zero_le_one.trans h.base
  have hc : ‖∑ n ∈ Icc 1 x, correction χ c n‖ ≤ K*x := by
    refine (norm_sum_le_of_le (Icc 1 x) (fun n _ => (norm_correction χ c n).trans h.center)).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_comm]
  rw [weighted_sum χ c]
  refine (norm_sub_le _ _).trans (le_trans (add_le_add ?_ hc)
    (show K*(4*x)+K*x ≤ 5*K*x by ring_nf; exact le_rfl))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hyperbola x) hK)
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun d hd => ?_
  have h₀ : 1 ≤ x/d := Nat.div_pos (mem_Icc.mp hd).2 (mem_Icc.mp hd).1
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (coeff_one _ _)).trans
    ((h.estimate _ h₀).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) Nat.cast_div_le (by norm_num)) hK))

def phase (s : ℝ) (n : ℕ) := (n:ℂ)^((s:ℂ)*I)
def sequence (χ : DirichletCharacter ℂ q) (s : ℝ) (n : ℕ) := coeff χ n * phase s n

theorem phase_exp (s : ℝ) {n : ℕ} (hn : 0 < n) :
    phase s n = exp (((Real.log n * s : ℝ):ℂ)*I) := by
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [phase, cpow_def_of_ne_zero hn', ofReal_mul, ofReal_log (by positivity), ofReal_natCast, mul_assoc]

theorem phase_norm (s : ℝ) {n : ℕ} (hn : 0 < n) : ‖phase s n‖ = 1 := by
  rw [phase_exp s hn, norm_exp_ofReal_mul_I]

theorem sequence_one (χ : DirichletCharacter ℂ q) (s : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖sequence χ s n‖ ≤ 1 := by
  rw [sequence, norm_mul, phase_norm s hn, mul_one]
  exact coeff_one _ _

theorem sequence_mul (χ : DirichletCharacter ℂ q) (s : ℝ) (d n : ℕ) :
    sequence χ s (d*n) = sequence χ s d * sequence χ s n := by
  simp only [sequence, phase, coeff_mul, Nat.cast_mul, natCast_mul_natCast_cpow]
  ring

private theorem arc (t : ℝ) : ‖exp ((t:ℂ)*I) - 1‖ ≤ 2 * |t| := by
  by_cases h : |t| ≤ 1
  · have he : ‖(t:ℂ)*I‖ = |t| := by simp
    exact (norm_exp_sub_one_le (he.le.trans h)).trans_eq (by rw [he])
  refine (norm_sub_le _ _).trans ?_
  rw [norm_exp_ofReal_mul_I, norm_one]
  linarith

theorem phase_step (s : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖phase s (n+1) - phase s n‖ ≤ 2*|s| / n := by
  let t := (Real.log (n+1) - Real.log n) * s
  have he : phase s (n+1) - phase s n = phase s n * (exp ((t:ℂ)*I) - 1) := by
    rw [mul_sub, mul_one, phase_exp s (Nat.succ_pos _), phase_exp s hn, ← exp_add]
    congr 2
    unfold t
    push_cast
    ring
  rw [he, norm_mul, phase_norm s hn, one_mul]
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hlog : Real.log (n+1) - Real.log n ≤ 1 / n := by
    rw [← Real.log_div (by positivity) hn'.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    rw [add_div, div_self hn'.ne']
    ring
  have hpos : 0 ≤ Real.log (n+1) - Real.log n :=
    sub_nonneg.mpr (Real.log_le_log hn' (le_add_of_nonneg_right zero_le_one))
  refine (arc t).trans ?_
  unfold t
  rw [abs_mul, abs_of_nonneg hpos]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog (abs_nonneg _))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Chowla.LogWeight
end

-- Chowla.LogWeight.Abel
/-! # Twisting and removal of the logarithmic weight

Summation by parts costs at most a linear factor in the frequency.
The log deficit on a subinterval is bounded by its sum over the complete
initial segment, so the estimate holds uniformly in the lower endpoint.
-/

noncomputable section
open Finset Filter Complex
open scoped ArithmeticFunction.vonMangoldt
namespace Chowla.LogWeight

variable {q : ℕ} {χ : DirichletCharacter ℂ q} {c : ℂ} {K : ℝ}

private theorem start (f : ℕ → ℂ) (hf : f 0 = 0) (x : ℕ) :
    ∑ n ∈ Icc 1 x, f n = ∑ n ∈ range (x+1), f n := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sub _ (by omega)]
  simp [hf]

theorem Saving.twisted (h : Saving χ c K) (s : ℝ) (x : ℕ) :
    ‖∑ n ∈ Icc 1 x, sequence χ s n * (Real.log n : ℂ)‖ ≤ 10*K*(1+|s|)*x := by
  have hK : 0 ≤ K := zero_le_one.trans h.base
  by_cases hx : x = 0
  · simp [hx]
  let g (n : ℕ) := coeff χ n * (Real.log n : ℂ)
  have h0 : g 0 = 0 := by simp [g]
  have hp (y : ℕ) : ‖∑ n ∈ range (y+1), g n‖ ≤ 5*K*y :=
    (congrArg norm (start g h0 y).symm).le.trans (h.weighted _)
  have he : (∑ n ∈ Icc 1 x, sequence χ s n * (Real.log n : ℂ)) =
      ∑ n ∈ Ico 1 (x+1), phase s n • g n := by
    rw [Ico_add_one_right_eq_Icc]
    exact sum_congr rfl fun n _ => by rw [smul_eq_mul, sequence]; unfold g; ring
  rw [he, sum_Ico_by_parts _ _ (by omega)]
  simp only [Nat.add_sub_cancel, sum_range_one, h0, mul_zero, sub_zero, smul_eq_mul]
  have h₁ : ‖phase s x * ∑ n ∈ range (x+1), g n‖ ≤ 5*K*x := by
    rw [norm_mul, phase_norm s (Nat.pos_of_ne_zero hx), one_mul]
    exact hp x
  refine (norm_sub_le _ _).trans ((add_le_add h₁ (show
    ‖∑ i ∈ Ico 1 x, (phase s (i+1)-phase s i) * ∑ n ∈ range (i+1), g n‖ ≤
        (x:ℝ) * (10*K*|s|) from ?_)).trans ?_)
  swap
  · linarith only [mul_nonneg hK (Nat.cast_nonneg x : (0:ℝ) ≤ x)]
  refine (norm_sum_le_of_le _ (fun i hi => show
    ‖(phase s (i+1)-phase s i) * ∑ n ∈ range (i+1), g n‖ ≤ 10*K*|s| from ?_)).trans ?_
  swap
  · rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
  have hi' : 0 < i := (mem_Ico.mp hi).1
  rw [norm_mul]
  exact (mul_le_mul (phase_step s hi') (hp i) (norm_nonneg _) (by positivity)).trans_eq
    (by field_simp; ring)

theorem interval_of_prefix (f : ℕ → ℂ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Icc a b, f n = (∑ n ∈ Icc 1 b, f n) - ∑ n ∈ Icc 1 (a-1), f n := by
  simp only [← Ico_add_one_right_eq_Icc, Nat.sub_add_cancel ha]
  rw [sum_Ico_eq_sub _ (show a ≤ b+1 by omega),
    sum_Ico_eq_sub _ (show 1 ≤ b+1 by omega), sum_Ico_eq_sub _ ha]
  ring

theorem Saving.log_bound (h : Saving χ c K) (s : ℝ) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log b * ‖∑ n ∈ Icc a b, sequence χ s n‖ ≤ 28*K*(1+|s|)*b := by
  have hK : 0 ≤ K := zero_le_one.trans h.base
  have hb : 1 ≤ b := ha.trans hab
  have hblog := Real.log_nonneg (show 1 ≤ (b:ℝ) by exact_mod_cast hb)
  have he : (Real.log b : ℂ) * ∑ n ∈ Icc a b, sequence χ s n =
      (∑ n ∈ Icc a b, sequence χ s n * (Real.log n : ℂ)) +
        ∑ n ∈ Icc a b, sequence χ s n * ((Real.log b - Real.log n : ℝ):ℂ) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [ofReal_sub]; ring
  have h₁ : ‖∑ n ∈ Icc a b, sequence χ s n * (Real.log n : ℂ)‖ ≤
      20*K*(1+|s|)*b := by
    rw [interval_of_prefix _ ha hab]
    refine (norm_sub_le _ _).trans ((add_le_add (h.twisted s b) (h.twisted s (a-1))).trans ?_)
    have hn := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr
      (show a-1 ≤ b by omega)) (by positivity : 0 ≤ 10*K*(1+|s|))
    linarith only [hn]
  have h₂ : ‖∑ n ∈ Icc a b, sequence χ s n * ((Real.log b - Real.log n : ℝ):ℂ)‖ ≤
      8*(b:ℝ) := by
    have hlog (i : ℕ) (hi : i ∈ Icc 1 b) : 0 ≤ Real.log b - Real.log i :=
      sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hi).1)
        (Nat.cast_le.mpr (mem_Icc.mp hi).2))
    refine le_trans ?_ (log_deficit b)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc ha le_rfl)
      (fun i hi _ => hlog i hi))
    refine norm_sum_le_of_le _ fun i hi => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hlog i (Icc_subset_Icc ha le_rfl hi))]
    exact mul_le_of_le_one_left (hlog i (Icc_subset_Icc ha le_rfl hi))
      (sequence_one χ s (ha.trans (mem_Icc.mp hi).1))
  have h₃ := (congrArg norm he).le.trans ((norm_add_le _ _).trans (add_le_add h₁ h₂))
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hblog] at h₃
  have h₄ := mul_le_mul_of_nonneg_right
    (one_le_mul_of_one_le_of_one_le h.base (le_add_of_nonneg_right (abs_nonneg s)))
    (Nat.cast_nonneg b : (0:ℝ) ≤ b)
  linarith only [h₃,h₄]

end Chowla.LogWeight
end

-- Chowla.LogWeight.Rates
/-! # A common power majorant for the conductor and prime-power errors -/

noncomputable section
open Finset Filter
namespace Chowla.LogWeight

variable {x q C : ℝ}

private theorem small_log (hq : 1 ≤ q) (hx : 1 ≤ x) :
    Real.log (4*q*(x+1+5)) ≤ 448*q*x^(1/16:ℝ) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have h₁ : 4*q*(x+1+5) ≤ 28*q*x := by linarith only [mul_le_mul_of_nonneg_left hx hq₀.le]
  have h₂ : (28*q*x)^(1/16:ℝ) ≤ 28*q*x^(1/16:ℝ) := by
    rw [Real.mul_rpow (by positivity) hx₀.le]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by linarith) (by norm_num)) (by positivity)
  exact (Real.log_le_log (by positivity) h₁).trans
    ((Real.log_le_rpow_div (by positivity) (by norm_num : (0:ℝ) < 1/16)).trans
      (by linarith only [h₂]))

theorem scale_error (hC : 0 < C) (hq : 1 ≤ q) (hx : 1 ≤ x) :
    C / (1 / 8:ℝ)^2 * (x+1)^(1 / 2 + 1 / 8:ℝ) *
      Real.log (4*q*(x+1+5)) * Real.log (x+1+5) ≤
      30000000*C*q^2*x^(3/4:ℝ) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have h₁ := small_log hq hx
  have h₂ : Real.log (x+1+5) ≤ 448*q*x^(1/16:ℝ) :=
    (Real.log_le_log (by positivity)
      (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 4*q))).trans h₁
  have h₃ : (x+1)^(1/2 + 1/8:ℝ) ≤ 2*x^(5/8:ℝ) := by
    rw [show (1/2+1/8:ℝ) = 5/8 by norm_num]
    refine (Real.rpow_le_rpow (by positivity) (show x+1 ≤ 2*x by linarith) (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num) hx₀.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num)
      (by norm_num)) (by positivity)
  have h₄ : 0 ≤ Real.log (x+1+5) := Real.log_nonneg (by linarith)
  have h₅ : 0 ≤ Real.log (4*q*(x+1+5)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  calc
    _ ≤ C / (1 / 8:ℝ)^2 * (2*x^(5/8:ℝ)) *
        (448*q*x^(1/16:ℝ)) * (448*q*x^(1/16:ℝ)) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₃ (by positivity))
        h₁ h₅ (by positivity)) h₂ h₄ (by positivity)
    _ = 25690112*C*q^2*(x^(5/8:ℝ)*x^(1/16:ℝ)*x^(1/16:ℝ)) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add hx₀, ← Real.rpow_add hx₀,
        show (5/8 + 1/16 + 1/16 : ℝ) = 3/4 by norm_num]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) hC.le) (sq_nonneg _)) (by positivity)

theorem prime_power_error (hq : 1 ≤ q) (hx : 1 ≤ x) :
    4 * Real.sqrt x * Real.log x ≤ 16 * q^2 * x^(3/4:ℝ) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  calc
    _ ≤ 4 * Real.sqrt x * (x^(1/4:ℝ) / (1/4)) :=
      mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hx₀.le (by norm_num)) (by positivity)
    _ = 16 * x^(3/4:ℝ) := by
      rw [Real.sqrt_eq_rpow, show (3/4 : ℝ) = 1/2 + 1/4 by norm_num, Real.rpow_add hx₀]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hq)) (by positivity)

end Chowla.LogWeight
end

-- Chowla.LogWeight.Small
/-! # Uniformity in the lower endpoint, modulus and frequency -/

noncomputable section
open Finset Filter Complex
open scoped ArithmeticFunction.vonMangoldt
namespace Chowla.LogWeight

variable {q : ℕ} {χ : DirichletCharacter ℂ q} {c : ℂ} {C X s : ℝ}

/-- A single threshold independent of the interval and the character. -/
structure Large (C X : ℝ) : Prop where
  base : 1 ≤ X
  log : 10 ≤ Real.log X
  saving : 224*C ≤ (Real.log X)^(47/100:ℝ)

theorem eventually_large (C : ℝ) : ∀ᶠ X : ℝ in atTop, Large C X := by
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 47/100)).comp
    Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 10), h.eventually (eventually_ge_atTop (224*C))] with X hx hl hs
  exact ⟨hx,hl,hs⟩

theorem Large.loss (h : Large C X)
    (hq : (q:ℝ) ≤ (Real.log X)^(1/100:ℝ)) (hs : |s| ≤ (Real.log X)^(1/100:ℝ)) :
    4 * (28 * (C*q^2) * (1+|s|)) * (Real.log X)^(1/2:ℝ) ≤ Real.log X := by
  let l := Real.log X
  have hl : 1 ≤ l := (show (1:ℝ) ≤ 10 by norm_num).trans h.log
  have hp := zero_lt_one.trans_le hl
  have h₁ : 1+|s| ≤ 2*l^(1/100:ℝ) :=
    (add_le_add (Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/100)) hs).trans_eq (by ring)
  have h₂ := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg q) hq 2)
    h₁ (by positivity) (by positivity)
  calc
    _ = (224*C) * ((q:ℝ)^2 * (1+|s|)) * l^(1/2:ℝ) / 2 := by unfold l; ring
    _ ≤ l^(47/100:ℝ) * ((l^(1/100:ℝ))^2 * (2*l^(1/100:ℝ))) * l^(1/2:ℝ) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul h.saving h₂ (by positivity) (by positivity)) (by positivity)) (by norm_num)
    _ = l^(47/100:ℝ) * l^(1/100:ℝ) * l^(1/100:ℝ) * l^(1/100:ℝ) * l^(1/2:ℝ) := by ring
    _ = l := by
      rw [← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp,
        show (47/100 + 1/100 + 1/100 + 1/100 + 1/2 : ℝ) = 1 by norm_num, Real.rpow_one]

theorem Large.interval (h : Large C X)
    (hsave : Saving χ c (C*q^2))
    (hq : (q:ℝ) ≤ (Real.log X)^(1/100:ℝ)) (hs : |s| ≤ (Real.log X)^(1/100:ℝ))
    {a b : ℕ} (ha : 1 ≤ a) (hb : Real.log X ≤ 4 * Real.log b) :
    ‖∑ n ∈ Icc a b, sequence χ s n‖ ≤ (b:ℝ)/(Real.log X)^(1/2:ℝ) := by
  have hl : 0 < Real.log X := (by norm_num : (0:ℝ)<10).trans_le h.log
  by_cases hab : a ≤ b
  · rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hl
    have h₁ := hsave.log_bound s ha hab
    have h₂ := mul_le_mul_of_nonneg_right (h.loss hq hs) (Nat.cast_nonneg b : (0:ℝ) ≤ b)
    have h₃ := mul_le_mul_of_nonneg_right hb (norm_nonneg (∑ n ∈ Icc a b, sequence χ s n))
    have h₄ : 0 ≤ (Real.log X)^(1/2:ℝ) := by positivity
    linarith only [h₂, mul_le_mul_of_nonneg_right h₁ h₄, mul_le_mul_of_nonneg_right h₃ h₄]
  rw [Icc_eq_empty_of_lt (lt_of_not_ge hab), sum_empty, norm_zero]
  positivity

end Chowla.LogWeight
end

-- Chowla.LogWeight.Division
/-! # Removing one prescribed divisor from a sharp interval -/

noncomputable section
open Finset Filter Complex
open scoped ArithmeticFunction.vonMangoldt
namespace Chowla.LogWeight

variable {q d a b : ℕ} {χ : DirichletCharacter ℂ q} {c : ℂ} {C X s : ℝ}

theorem Large.cofactor (h : Large C X) (hd : 0 < d) (hdx : (d:ℝ) ≤ X^(1/10:ℝ))
    (hb : X^(1/2:ℝ) ≤ (b:ℝ)) :
    Real.log X ≤ 4 * Real.log (b / d : ℕ) := by
  have hx := zero_lt_one.trans_le h.base
  have hdb : d ≤ b := by
    exact_mod_cast hdx.trans ((Real.rpow_le_rpow_of_exponent_le h.base
      (by norm_num : (1/10:ℝ) ≤ 1/2)).trans hb)
  have ht : 0 < b/d := Nat.div_pos hdb hd
  have hd' : 0 < (d:ℝ) := by positivity
  have ht' : 0 < ((b/d : ℕ):ℝ) := by positivity
  have h₁ : (b:ℝ) ≤ 2 * ((b/d : ℕ):ℝ) * d := by
    have hw : (b:ℝ) < ((b/d : ℕ):ℝ) * d + d := by exact_mod_cast Nat.lt_div_mul_add hd
    have he : 1 ≤ ((b/d : ℕ):ℝ) := by exact_mod_cast ht
    linarith only [hw,mul_le_mul_of_nonneg_right he hd'.le]
  have h₂ := (Real.log_le_log (by positivity) (hb.trans h₁))
  have h₃ := Real.log_le_log hd' hdx
  rw [Real.log_rpow hx, Real.log_mul (by positivity) hd'.ne',
    Real.log_mul (by norm_num) ht'.ne'] at h₂
  rw [Real.log_rpow hx] at h₃
  linarith only [h₂,h₃,h.log,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem sum_multiples (χ : DirichletCharacter ℂ q) (s : ℝ) (hd : 0 < d) (ha : 1 ≤ a) (b : ℕ) :
    (∑ n ∈ Icc a b with d ∣ n, sequence χ s n) =
    sequence χ s d * ∑ m ∈ Icc ((a-1)/d+1) (b/d), sequence χ s m := by
  rw [mul_sum]
  refine sum_nbij' (· / d) (d * ·) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨⟨h₁,h₂⟩,_⟩ := (show (a ≤ n ∧ n ≤ b) ∧ d ∣ n from by simpa using hn)
    exact mem_Icc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr
      (by rw [Nat.div_mul_cancel (mem_filter.mp hn).2]; omega), Nat.div_le_div_right h₂⟩
  · intro m hm
    have h₁ : a-1 < m*d := (Nat.div_lt_iff_lt_mul hd).mp (mem_Icc.mp hm).1
    have h₂ := (Nat.le_div_iff_mul_le hd).mp (mem_Icc.mp hm).2
    exact mem_filter.mpr ⟨mem_Icc.mpr (by rw [Nat.mul_comm]; omega),dvd_mul_right _ _⟩
  · exact fun _ hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
  · exact fun _ _ => Nat.mul_div_cancel_left _ hd
  · intro n hn
    rw [← sequence_mul, Nat.mul_div_cancel' (mem_filter.mp hn).2]

theorem Large.multiples (h : Large C X) (hsave : Saving χ c (C*q^2))
    (hq : (q:ℝ) ≤ (Real.log X)^(1/100:ℝ)) (hs : |s| ≤ (Real.log X)^(1/100:ℝ))
    (hd : 0 < d) (hdx : (d:ℝ) ≤ X^(1/10:ℝ))
    (ha : 1 ≤ a) (hb : X^(1/2:ℝ) ≤ (b:ℝ)) :
    ‖∑ n ∈ Icc a b with d ∣ n, sequence χ s n‖ ≤
      (d:ℝ)⁻¹ * ((b:ℝ) / (Real.log X)^(1/2:ℝ)) := by
  rw [sum_multiples χ s hd ha b, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (sequence_one _ _ hd)).trans ?_
  refine (h.interval hsave hq hs (Nat.succ_pos _) (h.cofactor hd hdx hb)).trans ?_
  have hl := zero_lt_one.trans_le (show 1 ≤ Real.log X by linarith only [h.log])
  exact (div_le_div_of_nonneg_right Nat.cast_div_le
    (by positivity : 0 ≤ (Real.log X)^(1/2:ℝ))).trans_eq (by ring)

end Chowla.LogWeight
end

-- Chowla.LogWeight.Tuples
/-! # Ordered tuple marks and the sharp Dirichlet polynomial

Repeated primes are retained. After removing the full tuple product,
the reciprocal weights sum to the exact normalizing factor.
-/

noncomputable section
open Finset Filter Complex
open scoped ArithmeticFunction.vonMangoldt
namespace Chowla.LogWeight

open Chowla.Levels
variable {q j a b : ℕ} {χ : DirichletCharacter ℂ q} {c : ℂ} {C X s : ℝ}
    {S : Finset ℕ}

def divisor (v : Fin j → ↥S) : ℕ := ∏ i, (v i : ℕ)

theorem reciprocal (S : Finset ℕ) (j : ℕ) :
    (∑ v : Fin j → ↥S, (divisor v : ℝ)⁻¹) = Band.mass S ^ j := by
  have he : Band.mass S = ∑ p : ↥S, ((p:ℕ):ℝ)⁻¹ := by
    rw [Band.mass, ← sum_attach, attach_eq_univ]
    simp only [one_div]
  calc
    _ = ∏ _i : Fin j, ∑ p : ↥S, ((p:ℕ):ℝ)⁻¹ := by
      rw [Fintype.prod_sum]
      simp only [divisor, Nat.cast_prod, prod_inv_distrib]
    _ = _ := by rw [← he, prod_const, card_univ, Fintype.card_fin]

theorem expansion (χ : DirichletCharacter ℂ q) (s : ℝ) (S : Finset ℕ) (j a b : ℕ) :
    (∑ n ∈ Icc a b, (L n:ℂ) * χ n * (Band.ν S j n:ℂ) * (n:ℂ)^((s:ℂ)*I)) =
    (((Band.mass S)⁻¹ ^ j : ℝ):ℂ) *
      ∑ v : Fin j → ↥S, ∑ n ∈ Icc a b with divisor v ∣ n, sequence χ s n := by
  simp_rw [sum_filter]
  rw [sum_comm (s := (univ : Finset (Fin j → ↥S))), mul_sum]
  refine sum_congr rfl fun n _ => ?_
  have he : (Band.count S j n : ℂ) * sequence χ s n =
      ∑ v : Fin j → ↥S, if divisor v ∣ n then sequence χ s n else 0 := by
    rw [Band.count, ofReal_sum, sum_mul]
    refine sum_congr rfl fun v _ => ?_
    unfold divisor
    split <;> simp
  rw [← he, Band.ν, ofReal_mul]
  unfold sequence coeff phase
  ring

theorem Large.marked (h : Large C X) (hsave : Saving χ c (C*q^2))
    (hq : (q:ℝ) ≤ (Real.log X)^(1/100:ℝ)) (hs : |s| ≤ (Real.log X)^(1/100:ℝ))
    (hd : ∀ v : Fin j → ↥S, 0 < divisor v)
    (hdx : ∀ v : Fin j → ↥S, (divisor v : ℝ) ≤ X^(1/10:ℝ))
    (ha : 1 ≤ a) (hb : X^(1/2:ℝ) ≤ (b:ℝ)) :
    ‖∑ n ∈ Icc a b, (L n:ℂ) * χ n * (Band.ν S j n:ℂ) * (n:ℂ)^((s:ℂ)*I)‖ ≤
      (b:ℝ) / (Real.log X)^(1/2:ℝ) := by
  have hm : 0 ≤ Band.mass S := sum_nonneg fun i _ => by positivity
  have hm' : ((Band.mass S)⁻¹)^j * Band.mass S ^ j ≤ 1 := by
    rw [inv_pow]
    by_cases h₀ : Band.mass S ^ j = 0
    · simp [h₀]
    exact (inv_mul_cancel₀ h₀).le
  rw [expansion, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (norm_sum_le_of_le _ (fun v _ => h.multiples hsave hq hs (hd v) (hdx v) ha hb))
    (by positivity)).trans ?_
  rw [← sum_mul, reciprocal, ← mul_assoc]
  have hl : 0 < Real.log X := (show (0:ℝ) < 10 by norm_num).trans_le h.log
  exact mul_le_of_le_one_left (by positivity) hm'

theorem product_bounds {P : ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≤ 2*P)
    (hj : (2*(P:ℝ))^j ≤ X^(1/10:ℝ)) (v : Fin j → ↥S) :
    0 < divisor v ∧ (divisor v : ℝ) ≤ X^(1/10:ℝ) := by
  refine ⟨prod_pos (fun i _ => (hp _ (v i).property).1.pos), ?_⟩
  unfold divisor
  rw [Nat.cast_prod]
  refine le_trans ?_ hj
  have he : (∏ _i : Fin j, (2*(P:ℝ))) = (2*(P:ℝ))^j := by
    rw [prod_const, card_univ, Fintype.card_fin]
  exact (prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ =>
    show ((v i:ℕ):ℝ) ≤ 2*(P:ℝ) by exact_mod_cast (hp _ (v i).property).2)).trans_eq he

end Chowla.LogWeight
end

-- Chowla.LogWeight.Center
/-! # Centering the character-twisted kernel

The term at the pole is canceled by the period mean of the principal
character. All higher prime powers together are absorbed by the
three-quarter-power majorant. The conductor cost is at most quadratic.
-/

noncomputable section
open Finset Filter Complex
open scoped ArithmeticFunction.vonMangoldt
namespace Chowla.LogWeight

open ErdosGRH
open scoped Classical
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

private theorem mean_one_lower : 1 / (q:ℝ) ≤ ‖charMean (1 : DirichletCharacter ℂ q)‖ := by
  let χ : DirichletCharacter ℂ q := 1
  have h0 (a : ZMod q) : 0 ≤ (χ a).re := by
    by_cases hu : IsUnit a
    · rw [show χ = 1 by rfl, MulChar.one_apply hu]
      simp
    rw [χ.map_nonunit hu]
    simp
  have h₁ : 1 ≤ (∑ a, χ a).re := by
    rw [Complex.re_sum]
    have h := single_le_sum (f := fun a => (χ a).re)
      (fun a _ => h0 a) (mem_univ (1 : ZMod q))
    simpa using h
  rw [charMean, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (h₁.trans (Complex.re_le_norm _)) (by positivity)

def center : ℂ := (charMean χ)⁻¹

theorem center_norm : ‖center χ‖ ≤ q := by
  by_cases he : χ = 1
  · subst χ
    rw [center, norm_inv, ← one_div]
    have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    have h := mean_one_lower (q := q)
    rw [div_le_iff₀ ((one_div_pos.mpr hq).trans_le h)]
    rw [div_le_iff₀ hq, mul_comm] at h
    exact h
  simp [center, charMean_eq_zero χ he]

theorem center_mean : center χ * charMean χ = if χ = 1 then 1 else 0 := by
  by_cases he : χ = 1
  · subst χ
    have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    have hm := (one_div_pos.mpr hq).trans_le (mean_one_lower (q := q))
    rw [center, inv_mul_cancel₀ (norm_pos_iff.mp hm), ite_eq_left rfl]
  simp [center, charMean_eq_zero χ he, he]

private theorem center_prefix (x : ℕ) :
    ‖center χ * ∑ n ∈ Icc 1 x, χ n -
      (if χ = 1 then 1 else 0) * (((x:ℝ)-1+1/2:ℝ):ℂ)‖ ≤ 2*(q:ℝ)^2 + 1 := by
  let p : ℂ := if χ = 1 then 1 else 0
  have hp : ‖p‖ ≤ 1 := by unfold p; split <;> simp
  have h := norm_sum_char_sub_le χ (Nat.cast_nonneg x)
  rw [Nat.floor_natCast] at h
  have he : center χ * ∑ n ∈ Icc 1 x, χ n -
      p * (((x:ℝ)-1+1/2:ℝ):ℂ) =
      center χ * ((∑ n ∈ Icc 1 x, χ n) - charMean χ * ((x:ℝ):ℂ)) + p * (1/2) := by
    rw [show p = center χ * charMean χ from (center_mean χ).symm]
    push_cast
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_mul (center_norm χ) h (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hp).trans (by norm_num)

omit [NeZero q] in
private theorem powers_prefix (x : ℕ) (hx : 1 ≤ x) :
    ‖∑ n ∈ Icc 1 x, ((L n:ℂ) + 1) * χ n * (Λ n : ℂ)‖ ≤
      4 * Real.sqrt x * Real.log x := by
  have h := Chebyshev.psi_sub_theta_le (x := (x:ℝ)) (by exact_mod_cast hx)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
  have he : Ioc 0 x = Icc 1 x := by ext i; simp; omega
  rw [he] at h
  have hi (n : ℕ) (_ : n ∈ Icc 1 x) :
      ‖((L n:ℂ)+1) * χ n * (Λ n : ℂ)‖ ≤ if ¬n.Prime then 2*Λ n else 0 := by
    by_cases hp : n.Prime
    · have hl : L n = -1 := by
        simp [L, ArithmeticFunction.liouville_apply hp.ne_zero,
          ArithmeticFunction.cardFactors_apply_prime hp]
      simp [hl, hp]
    rw [ite_eq_left hp, norm_mul, norm_mul, norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    refine mul_le_mul_of_nonneg_right ?_ ArithmeticFunction.vonMangoldt_nonneg
    exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans
      ((norm_add_le _ _).trans (by rw [norm_one]; linarith only [norm_L n]))
  refine (norm_sum_le_of_le _ hi).trans ?_
  rw [← sum_filter, ← mul_sum]
  linarith only [h]

private theorem kernel_eq (x : ℕ) :
    (∑ n ∈ Icc 1 x, kernel χ (center χ) n) =
      (∑ n ∈ Icc 1 x, ((L n:ℂ)+1) * χ n * (Λ n:ℂ)) +
      (center χ * ∑ n ∈ Icc 1 x, χ n -
        (if χ = 1 then 1 else 0) * (((x:ℝ)-1+1/2:ℝ):ℂ)) -
      ((∑ n ∈ Icc 1 x, χ n * (Λ n:ℂ)) -
        (if χ = 1 then 1 else 0) * (((x:ℝ)-1+1/2:ℝ):ℂ)) := by
  rw [add_sub_assoc, sub_sub_sub_cancel_right, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun n _ => by unfold kernel; ring

theorem saving_grh (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      Saving χ (center χ) (C*q^2) := by
  obtain ⟨C,hC,h⟩ := psi1_char_diff_bound hGRH
  refine ⟨30000000*C+20, by positivity, ?_⟩
  intro q hq χ
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hq₂ := one_le_pow₀ hq₁ (n := 2)
  have hq₃ : (q:ℝ) ≤ q^2 := le_self_pow₀ hq₁ (by decide)
  have hK : (q:ℝ)^2 ≤ (30000000*C+20) * q^2 :=
    le_mul_of_one_le_left (by positivity) (by linarith only [hC])
  refine ⟨hq₂.trans hK, (center_norm χ).trans (hq₃.trans hK), ?_⟩
  intro x hx
  have hx₁ : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hz := h q χ hx₁ (show (0:ℝ) < 1 by norm_num)
    (by norm_num : (0:ℝ) < 1/8) (by norm_num)
  rw [PrimeTwist.psi1_diff_one, ofReal_one, div_one, div_one] at hz
  have hzp := hz.trans (scale_error hC hq₁ hx₁)
  rw [kernel_eq]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add ((powers_prefix χ x hx).trans
      (prime_power_error hq₁ hx₁)) (center_prefix χ x))) hzp).trans ?_)
  have h₁ := Real.one_le_rpow hx₁ (by norm_num : (0:ℝ) ≤ 3/4)
  linarith only [hq₂, mul_le_mul_of_nonneg_left h₁ (sq_nonneg (q:ℝ))]

end Chowla.LogWeight
end

-- Chowla.LogWeight.Marked
/-! # The low-frequency estimate for the cofactor polynomial

One threshold works for all characters and all admissible ordered prime
tuples. There is no upper restriction on the right endpoint.
-/

noncomputable section
open Finset Filter Complex
open scoped ArithmeticFunction.vonMangoldt
namespace Chowla.LogWeight

open ErdosGRH
open Chowla.Levels

theorem eventually_unmarked (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ X : ℝ in atTop,
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℝ) (a b : ℕ),
      (q:ℝ) ≤ (Real.log X)^(1/100:ℝ) → |s| ≤ (Real.log X)^(1/100:ℝ) →
      1 ≤ a → a ≤ b → X^(1/4:ℝ) ≤ (b:ℝ) →
      ‖∑ n ∈ Icc a b, (L n:ℂ) * χ n * (n:ℂ)^((s:ℂ)*I)‖ ≤
        (b:ℝ) / (Real.log X)^(1/2:ℝ) := by
  obtain ⟨C,_,hC⟩ := saving_grh hGRH
  filter_upwards [eventually_large C] with X hx q hq χ s a b hq' hs ha _ hb
  refine hx.interval (hC q χ) hq' hs ha ?_
  have hX := zero_lt_one.trans_le hx.base
  have hlog := Real.log_le_log (by positivity) hb
  rw [Real.log_rpow hX] at hlog
  linarith only [hlog]

theorem eventually_marked (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ X : ℝ in atTop,
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℝ)
      (S : Finset ℕ) (P j a b : ℕ),
      (q:ℝ) ≤ (Real.log X)^(1/100:ℝ) → |s| ≤ (Real.log X)^(1/100:ℝ) →
      (∀ p ∈ S, p.Prime ∧ p ≤ 2*P) → (2*(P:ℝ))^j ≤ X^(1/10:ℝ) →
      1 ≤ a → a ≤ b → X^(1/2:ℝ) ≤ (b:ℝ) →
      ‖∑ n ∈ Icc a b, (L n:ℂ) * χ n * (Band.ν S j n:ℂ) * (n:ℂ)^((s:ℂ)*I)‖ ≤
        (b:ℝ) / (Real.log X)^(1/2:ℝ) := by
  obtain ⟨C,_,hC⟩ := saving_grh hGRH
  filter_upwards [eventually_large C] with X hx q hq χ s S P j a b hq' hs hp hj ha _ hb
  exact hx.marked (hC q χ) hq' hs (fun v => (product_bounds hp hj v).1)
    (fun v => (product_bounds hp hj v).2) ha hb

end Chowla.LogWeight
end
