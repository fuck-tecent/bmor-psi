import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Bilinear
import Mathlib
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticMoments

section
namespace KawadaWooley.Bilinear
open Finset Polynomial AnalyticNumberTheory.ExponentialSums
noncomputable section

/-- A pair is exceptional when its quintic difference frequency has a small
reduced denominator at the Dirichlet precision corresponding to its width. -/
def exceptional (d : ℕ) (θ : ℝ) (W : ℕ) : Prop :=
  ∃ r : ℚ, r.den ≤ W ∧ |θ - (r : ℝ)| ≤ 1 / (((W : ℝ)^d+1)*r.den)

theorem correlation_trivial (degree : ℕ) (α : ℝ) (M M' : ℕ) (lo hi : ℕ → ℕ) (n k : ℕ) :
    ‖correlation degree α M M' lo hi n k‖ ≤ (width M M' lo hi n k : ℝ) := by
  unfold correlation
  apply (norm_sum_le _ _).trans_eq
  simp [norm_e]

open scoped Classical in
/-- This unconditional form isolates all close rational difference frequencies;
every other pair contributes at most a constant times `W^(15/16 + ε)`. -/
theorem typeII (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (α : ℝ) (M M' : ℕ) (T : Finset ℕ) (lo hi : ℕ → ℕ) (a b : ℕ → ℂ),
      ‖bilinear (d+1) α M M' T lo hi a b‖^2 ≤ (∑ m ∈ Ioc M M', ‖a m‖^2) *
        ∑ n ∈ T, ∑ k ∈ T, ‖b n‖ * ‖b k‖ *
          (let W := width M M' lo hi n k
           if exceptional d (frequency (d+1) α n k) W then (W : ℝ) else K * (W : ℝ)^(1-(2:ℝ)^(-(d:ℤ))+ε)) := by
  classical
  obtain ⟨C, hC, hweyl⟩ := correlation_weyl (d+1) (by omega) hε
  refine ⟨C * (3 : ℝ)^((2:ℝ)^(-(d:ℤ))), by positivity, ?_⟩
  intro α M M' T lo hi a b
  apply (bilinear_square_le (d+1) α M M' T lo hi a b).trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
  refine sum_le_sum fun n _ => sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  let W := width M M' lo hi n k
  let θ := frequency (d+1) α n k
  change ‖correlation (d+1) α M M' lo hi n k‖ ≤
    if exceptional d θ W then (W : ℝ) else (C*(3 : ℝ)^((2:ℝ)^(-(d:ℤ))))*(W : ℝ)^(1-(2:ℝ)^(-(d:ℤ))+ε)
  by_cases hex : exceptional d θ W
  · rw [ite_eq_left hex]
    exact correlation_trivial (d+1) α M M' lo hi n k
  rw [ite_eq_right hex]
  have hwt := correlation_trivial (d+1) α M M' lo hi n k
  by_cases hzero : W = 0
  · change ‖correlation (d+1) α M M' lo hi n k‖ ≤ (W : ℝ) at hwt
    rw [hzero, Nat.cast_zero] at hwt
    exact hwt.trans (by positivity)
  have hW : 0 < W := by omega
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  obtain ⟨r, herr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le θ (pow_pos hW d)
  have herr' : |θ - (r : ℝ)| ≤ 1 / (((W : ℝ)^d+1)*r.den) := by
    simpa only [Nat.cast_pow] using herr
  have hsmall : W < r.den := lt_of_not_ge (fun hh => hex ⟨r, hh, herr'⟩)
  have hqlo : (W : ℝ) ≤ r.den := by exact_mod_cast hsmall.le
  have hqhi : (r.den : ℝ) ≤ (W : ℝ)^d := by exact_mod_cast hden
  have hq0 : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
  have happrox : |θ - (r.num : ℝ)/r.den| ≤ 1/(r.den : ℝ)^2 := by
    rw [← Rat.cast_def]; apply herr'.trans
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith) hq0.le
  have hw := hweyl α M M' lo hi n k r.num r.den r.pos r.reduced happrox hW
  change ‖correlation (d+1) α M M' lo hi n k‖ ≤ C * weylFactor (d+1) ε W r.den at hw
  apply hw.trans
  have hqterm : (r.den : ℝ) * (W : ℝ)^(-((d+1 : ℕ) : ℝ)) ≤ (W : ℝ)⁻¹ := by
    calc _ ≤ (W : ℝ)^d * (W : ℝ)^(-((d+1 : ℕ) : ℝ)) := by gcongr
         _ = _ := by
           rw [← Real.rpow_natCast (W:ℝ) d,← Real.rpow_add hW', Nat.cast_succ,
             show (d:ℝ) + -((d:ℝ)+1) = -1 by ring,Real.rpow_neg_one]
  have hbase : (r.den : ℝ)⁻¹ + (W : ℝ)⁻¹ + (r.den : ℝ)*(W : ℝ)^(-((d+1 : ℕ) : ℝ)) ≤
      3 * (W : ℝ)⁻¹ := by linarith [inv_anti₀ hW' hqlo]
  calc
    C * weylFactor (d+1) ε W r.den ≤ C*((W : ℝ)^(1+ε) * (3*(W : ℝ)⁻¹)^((2:ℝ)^(-(d:ℤ)))) := by
      unfold weylFactor
      simp only [Nat.cast_succ, show (1 : ℤ)-((d:ℤ)+1) = -(d:ℤ) by ring]
      gcongr
      simpa only [Nat.cast_succ] using hbase
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_neg_one,
        ← Real.rpow_mul hW'.le]
      calc _ = C * (3 : ℝ)^((2:ℝ)^(-(d:ℤ))) * ((W : ℝ)^(1+ε) * (W : ℝ)^(-1*((2:ℝ)^(-(d:ℤ))))) := by ring
           _ = _ := by rw [← Real.rpow_add hW']; ring_nf

end
end KawadaWooley.Bilinear
end

section
namespace KawadaQuinticDistribution

open Finset Polynomial AnalyticNumberTheory.ExponentialSums
noncomputable section

/-- The inner range of the large factor, conditional on the small factor. -/
def phase (α : ℝ) (lo hi : ℕ → ℕ) (m n : ℕ) : ℂ :=
  if m ∈ Ioc (lo n) (hi n) then e (α * ((m : ℝ) * n)^5) else 0

/-- The quintic bilinear sum in one block of the semiprime sum preceding (7.6).
Taking `lo n = P/n` and `hi n = P'/n` enforces the product cutoff. -/
def bilinear (α : ℝ) (M M' : ℕ) (T : Finset ℕ) (lo hi : ℕ → ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Ioc M M', a m * ∑ n ∈ T, b n * phase α lo hi m n

def leftEnd (M : ℕ) (lo : ℕ → ℕ) (n k : ℕ) : ℕ := max M (max (lo n) (lo k))

def width (M M' : ℕ) (lo hi : ℕ → ℕ) (n k : ℕ) : ℕ :=
  min M' (min (hi n) (hi k)) - leftEnd M lo n k

def frequency (α : ℝ) (n k : ℕ) : ℝ := α * ((n : ℝ)^5 - (k : ℝ)^5)

/-- The one-variable Weyl sum over the common interval of two columns. -/
def correlation (α : ℝ) (M M' : ℕ) (lo hi : ℕ → ℕ) (n k : ℕ) : ℂ :=
  let L := leftEnd M lo n k
  let W := width M M' lo hi n k
  ∑ m ∈ Ioc L (L+W), e (frequency α n k * (m : ℝ)^5)

/-- Cauchy's inequality and expansion of the mean square in (3.2)–(3.3).
The remaining frequencies are exactly `α (n⁵-k⁵)`, on the unweighted
intersection of the two product windows. -/
theorem bilinear_square_le (α : ℝ) (M M' : ℕ) (T : Finset ℕ) (lo hi : ℕ → ℕ) (a b : ℕ → ℂ) :
    ‖bilinear α M M' T lo hi a b‖^2 ≤ (∑ m ∈ Ioc M M', ‖a m‖^2) *
      ∑ n ∈ T, ∑ k ∈ T, ‖b n‖ * ‖b k‖ * ‖correlation α M M' lo hi n k‖ :=
  KawadaWooley.Bilinear.bilinear_square_le 5 α M M' T lo hi a b

/-- The Weyl factor for a quintic polynomial on an interval of length `W`
whose coefficient is approximated with denominator `q`. -/
def weylFactor (ε : ℝ) (W q : ℕ) : ℝ :=
  (W : ℝ)^(1+ε) * ((q : ℝ)⁻¹ + (W : ℝ)⁻¹ + (q : ℝ)*(W : ℝ)^(-(5 : ℝ)))^((1 : ℝ)/16)

set_option maxHeartbeats 1000000 in
/-- Weyl's inequality on the actual pairwise intersections. -/
theorem correlation_weyl {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (M M' : ℕ) (lo hi : ℕ → ℕ) (n k : ℕ) (a : ℤ) (q : ℕ),
      1 ≤ q → Nat.Coprime a.natAbs q →
      |frequency α n k - (a : ℝ)/q| ≤ 1/(q : ℝ)^2 →
      1 ≤ width M M' lo hi n k →
      ‖correlation α M M' lo hi n k‖ ≤ C * weylFactor ε (width M M' lo hi n k) q := by
  obtain ⟨C,hC,hW⟩ := KawadaWooley.Bilinear.correlation_weyl 5 (by decide) hε
  refine ⟨C,hC,?_⟩
  intro α M M' lo hi n k a q hq hcop herr hwidth
  have h := hW α M M' lo hi n k a q hq hcop herr hwidth
  have hpow : (2:ℝ)^(1-(5:ℤ)) = 1/16 := by norm_num
  change ‖correlation α M M' lo hi n k‖ ≤ C*KawadaWooley.Bilinear.weylFactor 5 ε (width M M' lo hi n k) q at h
  simpa only [KawadaWooley.Bilinear.weylFactor,weylFactor,Nat.cast_ofNat,hpow] using h

/-- A pair is exceptional when its quintic difference frequency has a small
reduced denominator at the Dirichlet precision corresponding to its width. -/
def exceptional (θ : ℝ) (W : ℕ) : Prop :=
  ∃ r : ℚ, r.den ≤ W ∧ |θ - (r : ℝ)| ≤ 1 / (((W : ℝ)^4+1)*r.den)

open scoped Classical in
/-- This unconditional form isolates all close rational difference frequencies;
every other pair contributes at most a constant times `W^(15/16 + ε)`. -/
theorem quintic_typeII {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (α : ℝ) (M M' : ℕ) (T : Finset ℕ) (lo hi : ℕ → ℕ) (a b : ℕ → ℂ),
      ‖bilinear α M M' T lo hi a b‖^2 ≤ (∑ m ∈ Ioc M M', ‖a m‖^2) *
        ∑ n ∈ T, ∑ k ∈ T, ‖b n‖ * ‖b k‖ *
          (let W := width M M' lo hi n k
           if exceptional (frequency α n k) W then (W : ℝ) else K * (W : ℝ)^(15/16+ε)) := by
  obtain ⟨K,hK,hgeneric⟩ := KawadaWooley.Bilinear.typeII 4 hε
  refine ⟨K,hK,?_⟩
  intro α M M' T lo hi a b
  have h := hgeneric α M M' T lo hi a b
  have he : (1:ℝ) - (2:ℝ)^(-(4:ℤ)) = 15/16 := by norm_num
  simp only [Nat.cast_ofNat,he] at h
  exact h

/-- The ordered semiprime block for `h₁` in §7 has these exact row weights
and column windows. Keeping `n ≤ m` also handles prime squares. -/
theorem semiprime_block_eq_bilinear (α : ℝ) (P P' M M' z cut : ℕ) :
    (∑ m ∈ Ioc M M', if m.Prime then
      ∑ n ∈ (Ico z cut).filter Nat.Prime,
        if n ≤ m ∧ P < m*n ∧ m*n ≤ P' then e (α*((m : ℝ)*n)^5) else 0
      else 0) =
    bilinear α M M' ((Ico z cut).filter Nat.Prime) (fun n => max (P/n) (n-1))
      (fun n => P'/n) (fun m => if m.Prime then 1 else 0) (fun _ => 1) := by
  classical
  unfold bilinear
  refine sum_congr rfl fun m _ => ?_
  by_cases hp : m.Prime
  · simp only [hp, ite_true, one_mul]
    refine sum_congr rfl fun n hn => ?_
    have hpos := (mem_filter.mp hn).2.pos
    have hwindow : m ∈ Ioc (max (P/n) (n-1)) (P'/n) ↔ n ≤ m ∧ P < m*n ∧ m*n ≤ P' := by
      rw [mem_Ioc, max_lt_iff, Nat.div_lt_iff_lt_mul hpos, Nat.le_div_iff_mul_le hpos]
      omega
    simp only [phase, hwindow]
  · simp [hp]

end
end KawadaQuinticDistribution
end

section
open Finset AnalyticNumberTheory.ExponentialSums
open KawadaQuinticDistribution (exceptional frequency)

namespace KawadaQuinticExceptions
noncomputable section
open scoped Classical

def difference (x : ℕ × ℕ) : ℕ := x.1^5 - x.2^5

private theorem strict_quintic_difference {h : ℕ} (hh : 0 < h) :
    StrictMono (fun x : ℕ => (x+h)^5-x^5) := by
  have he (x : ℕ) : (x+h)^5-x^5 =
      h^5 + 5*h^4*x + 10*h^3*x^2 + 10*h^2*x^3 + 5*h*x^4 := by
    have hpow : (x+h)^5 = (h^5 + 5*h^4*x + 10*h^3*x^2 + 10*h^2*x^3 + 5*h*x^4) + x^5 := by ring
    omega
  intro x y hxy
  simp only [he]
  gcongr

private theorem pair_eq_of_gap_diff {x y : ℕ × ℕ} (hx : x.2 < x.1) (hy : y.2 < y.1)
    (hg : x.1-x.2 = y.1-y.2) (hd : difference x = difference y) : x=y := by
  let h := x.1-x.2
  have hp : 0 < h := Nat.sub_pos_of_lt hx
  have hx' : x.1 = x.2+h := by dsimp [h]; omega
  have hy' : y.1 = y.2+h := by dsimp [h]; omega
  have hbase : x.2 = y.2 := (strict_quintic_difference hp).injective (by
    simpa only [difference, hx', hy'] using hd)
  exact Prod.ext (by omega) hbase

/-- For each nonzero fifth-power difference, its two endpoints are determined
by the divisor `n-k`. -/
theorem difference_fiber_le (E : Finset (ℕ × ℕ)) (d : ℕ) (hd : 0 < d)
    (hord : ∀ x ∈ E, x.2 < x.1) :
    (E.filter (fun x => difference x = d)).card ≤ d.divisors.card := by
  apply card_le_card_of_injOn (fun x : ℕ × ℕ => x.1-x.2)
  · intro x hx
    refine Nat.mem_divisors.mpr ⟨?_, hd.ne'⟩
    rw [← (mem_filter.mp hx).2]
    exact Nat.sub_dvd_pow_sub_pow _ _ _
  · intro x hx y hy hxy
    exact pair_eq_of_gap_diff (hord _ (mem_filter.mp hx).1) (hord _ (mem_filter.mp hy).1)
      hxy ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

/-- There is exactly one diagonal pair per element of the support. -/
theorem diagonal_card (T : Finset ℕ) :
    ((T ×ˢ T).filter (fun x => x.1=x.2)).card = T.card := by
  apply card_bij (fun x _ => x.1)
  · intro x hx
    exact (mem_product.mp (mem_filter.mp hx).1).1
  · intro x hx y hy hxy
    exact Prod.ext hxy ((mem_filter.mp hx).2.symm.trans (hxy.trans (mem_filter.mp hy).2))
  · intro n hn
    exact ⟨(n,n), mem_filter.mpr ⟨mem_product.mpr ⟨hn, hn⟩, rfl⟩, rfl⟩

private theorem exceptional_hit {α : ℝ} {x : ℕ × ℕ} {w W : ℕ}
    (hx : x.2 < x.1) (hw : w ≤ W) (hex : exceptional (frequency α x.1 x.2) W) :
    ∃ q : ℕ, 0 < q ∧ q ≤ W ∧
      distToInt (α * ((difference x * q : ℕ) : ℝ)) ≤ 1/((w : ℝ)^4+1) := by
  obtain ⟨r, hrW, herr⟩ := hex
  have hr0 : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
  have hd : ((difference x : ℕ) : ℝ) = (x.1 : ℝ)^5-(x.2 : ℝ)^5 := by
    unfold difference
    rw [Nat.cast_sub (Nat.pow_le_pow_left hx.le _), Nat.cast_pow, Nat.cast_pow]
  refine ⟨r.den, r.pos, hrW, (distToInt_le_abs_sub_int _ r.num).trans ?_⟩
  have he : α * ((difference x*r.den : ℕ) : ℝ) - r.num =
      (frequency α x.1 x.2 - (r : ℝ)) * r.den := by
    rw [Nat.cast_mul, hd, Rat.cast_def]
    unfold frequency
    field_simp
  rw [he, abs_mul, abs_of_pos hr0]
  calc _ ≤ 1 / (((W : ℝ)^4+1)*r.den) * r.den := mul_le_mul_of_nonneg_right herr hr0.le
       _ = 1 / ((W : ℝ)^4+1) := by field_simp
       _ ≤ _ := by gcongr

private def hits (α : ℝ) (X w : ℕ) : Finset ℕ :=
  (Icc 1 X).filter (fun t => distToInt (α*t) ≤ 1/((w : ℝ)^4+1))

/-- Reciprocal-distance spacing for the nonzero products `q*(n^5-k^5)`. -/
private theorem hits_spacing {α : ℝ} {a : ℤ} {s : ℕ} (hs : 1 ≤ s)
    (hcop : Nat.Coprime a.natAbs s) (hα : |α-(a : ℝ)/s| ≤ 1/(s : ℝ)^2) (X w : ℕ) :
    let Y := ((w : ℝ)^4+1)/2
    ((hits α X w).card : ℝ) ≤ 9 * (((X : ℝ)+s)*Real.log (2*(s : ℝ)) + X*Y/s) / Y := by
  let Y := ((w : ℝ)^4+1)/2
  have hY : 0 < Y := by dsimp [Y]; positivity
  apply (le_div_iff₀ hY).mpr
  have he (t : ℕ) (ht : t ∈ hits α X w) : linearExpBound Y (α*t) = Y := by
    unfold linearExpBound
    split_ifs with hz
    · rfl
    · apply min_eq_left
      have hd : 0 < distToInt (α*t) := lt_of_le_of_ne (distToInt_nonneg _) (Ne.symm hz)
      apply (le_div_iff₀ (mul_pos (by norm_num) hd)).mpr
      have hb := (le_div_iff₀ (by positivity : 0 < (w : ℝ)^4+1)).mp (mem_filter.mp ht).2
      dsimp [Y]
      linarith only [hb]
  calc
    _ = ∑ t ∈ hits α X w, Y := by simp [nsmul_eq_mul]
    _ = ∑ t ∈ hits α X w, linearExpBound Y (α*t) := sum_congr rfl fun t ht => (he t ht).symm
    _ ≤ ∑ t ∈ Icc 1 X, linearExpBound Y (α*t) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => linearExpBound_nonneg hY.le _)
    _ ≤ _ := sum_Icc_linearExpBound_le hs hcop hα _ hY.le

/-- Count a whole class of off-diagonal exceptional pairs with widths in
`[w,Q]` and difference at most `D`. The bound retains the denominator of the
ambient approximation to α. -/
theorem exceptional_pairs_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (a : ℤ) (s D Q w : ℕ) (E : Finset (ℕ × ℕ))
      (W : ℕ × ℕ → ℕ), 1 ≤ s → Nat.Coprime a.natAbs s → |α-(a : ℝ)/s| ≤ 1/(s : ℝ)^2 →
      (∀ x ∈ E, x.2 < x.1 ∧ difference x ≤ D ∧ w ≤ W x ∧ W x ≤ Q ∧
        exceptional (frequency α x.1 x.2) (W x)) →
      let X := ((D*Q : ℕ) : ℝ)
      let Y := ((w : ℝ)^4 + 1)/2
      (E.card : ℝ) ≤ C * X^ε * (9 * ((X+s)*Real.log (2*(s : ℝ)) + X*Y/s) / Y) := by
  obtain ⟨C, hC, hdiv⟩ := card_divisors_le_rpow (ε := ε/2) (by positivity)
  refine ⟨C^2, sq_pos_of_pos hC, ?_⟩
  intro α a s D Q w E W hs hcop hα hE
  let X := D*Q
  let T := hits α X w
  have hhit (x : ℕ × ℕ) (hx : x ∈ E) :
      ∃ t ∈ T, difference x ∣ t := by
    obtain ⟨hord, hd, hmin, hmax, hex⟩ := hE x hx
    obtain ⟨q, hq, hqmax, hsmall⟩ := exceptional_hit hord hmin hex
    have hdpos : 0 < difference x := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hord (by decide : 5 ≠ 0))
    refine ⟨difference x*q, mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.mul_pos hdpos hq, Nat.mul_le_mul hd (hqmax.trans hmax)⟩, hsmall⟩, dvd_mul_right _ _⟩
  choose! t ht hdvd using hhit
  have hcard : E.card = ∑ u ∈ T, (E.filter fun x => t x = u).card := card_eq_sum_card_fiberwise ht
  have hmult (u : ℕ) (hu : u ∈ T) : (E.filter fun x => t x = u).card ≤ u.divisors.card^2 := by
    have hpos := (mem_Icc.mp (mem_filter.mp hu).1).1
    rw [pow_two, ← card_product]
    apply card_le_card_of_injOn (fun x : ℕ × ℕ => (difference x, x.1-x.2))
    · intro x hx
      obtain ⟨hxE, hxu⟩ := mem_filter.mp hx
      have hd : difference x ∣ u := hxu ▸ hdvd x hxE
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd, by omega⟩,
        Nat.mem_divisors.mpr ⟨(Nat.sub_dvd_pow_sub_pow _ _ 5).trans hd, by omega⟩⟩
    · intro x hx y hy he
      exact pair_eq_of_gap_diff (hE _ (mem_filter.mp hx).1).1 (hE _ (mem_filter.mp hy).1).1
        (congrArg Prod.snd he) (congrArg Prod.fst he)
  have hbound (u : ℕ) (hu : u ∈ T) :
      ((E.filter fun x => t x = u).card : ℝ) ≤ C^2 * (X : ℝ)^ε := by
    obtain ⟨humin, humax⟩ := mem_Icc.mp (mem_filter.mp hu).1
    calc _ ≤ (u.divisors.card : ℝ)^2 := by exact_mod_cast hmult u hu
         _ ≤ (C*(X : ℝ)^(ε/2))^2 := by
           apply pow_le_pow_left₀ (Nat.cast_nonneg _)
           exact (hdiv u humin).trans (mul_le_mul_of_nonneg_left
             (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast humax) (by positivity)) hC.le)
         _ = _ := by
           rw [mul_pow, ← Real.rpow_natCast ((X : ℝ)^(ε/2)) 2,
             ← Real.rpow_mul (Nat.cast_nonneg _)]
           norm_num
  calc (E.card : ℝ) = ∑ u ∈ T, ((E.filter fun x => t x = u).card : ℝ) := by exact_mod_cast hcard
       _ ≤ ∑ _u ∈ T, C^2*(X : ℝ)^ε := sum_le_sum hbound
       _ = C^2*(X : ℝ)^ε * T.card := by simp [mul_comm]
       _ ≤ _ := mul_le_mul_of_nonneg_left (hits_spacing hs hcop hα X w) (by positivity)

end
end KawadaQuinticExceptions
end

section
namespace KawadaQuinticMoments
noncomputable section
open scoped Classical
open MeasureTheory Finset AnalyticNumberTheory.AdditiveNumberTheory
open AnalyticNumberTheory.ExponentialSums (card_divisors_le_rpow)

/-- Parseval bounds a kernel on any set of shifts by the largest
multiplicity of its frequencies, times the number of shifts. -/
theorem moment_le_max_fiber {ι : Type*} (S : Finset ι) (φ : ι → ℤ) {D : ℝ}
    (hf : ∀ x ∈ S, ((S.filter (fun y => φ y = φ x)).card:ℝ) ≤ D) :
    moment (genExpSum (fun _ => 1) φ S) ≤ S.card*D := by
  classical
  let T := (S ×ˢ S).filter (fun p => φ p.2 = φ p.1)
  have hm : moment (genExpSum (fun _ => 1) φ S) = (T.card:ℝ) := by
    unfold moment
    rw [show 2 = 2*1 by decide, KawadaWooley.evenMoment_eq_collisions]
    unfold KawadaWooley.phaseCollisions
    congr 1
    apply card_bij (fun x _ => x 0)
    · intro x hx
      obtain ⟨hx,hφ⟩ := mem_filter.mp hx
      have h := Fintype.mem_piFinset.mp hx 0
      simp only [Fin.sum_univ_one,sub_eq_zero] at hφ
      exact mem_filter.mpr ⟨h,hφ.symm⟩
    · intro x hx y hy he
      funext i
      simpa only [Fin.eq_zero i] using he
    · intro p hp
      obtain ⟨hS,hφ⟩ := mem_filter.mp hp
      refine ⟨fun _ => p,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun _ => hS),?_⟩,rfl⟩
      simp [hφ]
  have hT : T.card = ∑ x ∈ S, (S.filter (fun y => φ y = φ x)).card := by
    simp only [T,card_eq_sum_ones,sum_filter,sum_product]
  rw [hm,hT,Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ S, D := sum_le_sum hf
    _ = _ := by simp

/-- The divisor estimate bounds the L² mass of the actual ordered
fifth-difference kernel restricted to any collection of positive shifts. -/
theorem positive_shift_energy {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Finset (ℕ × ℕ)) (D : ℕ),
      (∀ x ∈ E, x.2 < x.1 ∧ KawadaQuinticExceptions.difference x ≤ D) →
      moment (genExpSum (fun _ => 1) fifthDifference E) ≤ E.card * (C*(D:ℝ)^ε) := by
  obtain ⟨C,hC,hdvd⟩ := card_divisors_le_rpow hε
  refine ⟨C,hC,?_⟩
  intro E D hE
  apply moment_le_max_fiber
  intro x hx
  have hcast (y : ℕ × ℕ) (hy : y ∈ E) : (KawadaQuinticExceptions.difference y : ℤ) = fifthDifference y := by
    simp only [KawadaQuinticExceptions.difference,fifthDifference,
      Nat.cast_sub (Nat.pow_le_pow_left (hE _ hy).1.le _), Nat.cast_pow]
  let d := KawadaQuinticExceptions.difference x
  have hd : 0 < d := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (hE _ hx).1 (by decide : 5 ≠ 0))
  have hf : (E.filter (fun y => fifthDifference y=fifthDifference x)) =
      E.filter (fun y => KawadaQuinticExceptions.difference y=d) := by
    ext y
    constructor
    · intro h
      obtain ⟨hy,hf⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨hy,?_⟩
      exact_mod_cast ((hcast _ hy).trans (hf.trans (hcast _ hx).symm))
    · intro h
      obtain ⟨hy,hf⟩ := mem_filter.mp h
      apply mem_filter.mpr
      refine ⟨hy,?_⟩
      rw [← hcast _ hy, ← hcast _ hx, hf]
  rw [hf]
  calc
    _ ≤ (d.divisors.card:ℝ) := by exact_mod_cast KawadaQuinticExceptions.difference_fiber_le E d hd (fun y hy => (hE y hy).1)
    _ ≤ C*(d:ℝ)^ε := hdvd d hd
    _ ≤ _ := by gcongr; exact_mod_cast (hE _ hx).2

theorem shift_pairing (E : Finset (ℕ × ℕ)) (B : Finset ℕ) :
    (∑ p ∈ E, pairCoefficient B (fifthDifference p)).re ≤
      (moment (genExpSum (fun _ => 1) fifthDifference E))^(1/2:ℝ) *
      (∫ α in (0:ℝ)..1, ‖fifth B α‖^8)^(1/2:ℝ) := by
  let K := genExpSum (fun _ => 1) fifthDifference E
  let T := fun α => ((‖fifth B α‖^4:ℝ):ℂ)
  have hB : Continuous (fifth B) := continuous_genExpSum _ _ _
  have hK : Continuous K := continuous_genExpSum _ _ _
  have hT : Continuous T := Complex.continuous_ofReal.comp (hB.norm.pow 4)
  have h (α : ℝ) : K α * T α = ∑ p ∈ E, e (α*(fifthDifference p:ℝ)) * T α := by
    simp only [K,genExpSum,one_mul,sum_mul]
  have hi : (∫ α in (0:ℝ)..1, K α*T α) = ∑ p ∈ E, pairCoefficient B (fifthDifference p) := by
    simp_rw [h]
    apply intervalIntegral.integral_finsetSum
    intro p hp
    exact ((continuous_e.comp (continuous_id.mul continuous_const)).mul hT).intervalIntegrable _ _
  rw [← hi]
  have hnat (α : ℝ) : ‖K α*T α‖ = ‖K α‖ * ‖fifth B α‖^4 := by
    simp only [T,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_pow,abs_norm]
  apply (Complex.re_le_norm _).trans
  apply (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0:ℝ) ≤ 1)).trans
  simp_rw [hnat]
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  have hLp (F : ℝ → ℝ) (hF : Continuous F) : MemLp F 2 μ :=
    (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2 ((hF.pow 2).intervalIntegrable 0 1).1
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (p := 2) (q := 2)
    (show Real.HolderConjugate 2 2 by norm_num [Real.holderConjugate_iff])
    (f := fun α => ‖K α‖) (g := fun α => ‖fifth B α‖^4)
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun _ => by positivity)
    (by simpa using hLp _ hK.norm) (by simpa using hLp (fun x => ‖fifth B x‖^4) (hB.norm.pow 4))
  simpa only [moment,K,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),μ,
    Real.rpow_two,← pow_mul,Nat.reduceMul] using hc

/-- A divisor estimate for positive short shifts and Schwarz against the final-range
pair reduce the full off-diagonal term to the eighth moment of f₉. -/
theorem positive_shift_pairing {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Finset (ℕ × ℕ)) (D : ℕ) (B : Finset ℕ),
      (∀ x ∈ E, x.2 < x.1 ∧ KawadaQuinticExceptions.difference x ≤ D) →
      (∑ p ∈ E, pairCoefficient B (fifthDifference p)).re ≤
        (E.card*(C*(D:ℝ)^ε))^(1/2:ℝ) * (∫ α in (0:ℝ)..1, ‖fifth B α‖^8)^(1/2:ℝ) := by
  obtain ⟨C,hC,hK⟩ := positive_shift_energy hε
  refine ⟨C,hC,?_⟩
  intro E D B hE
  apply (shift_pairing E B).trans
  have hn (f : ℝ → ℂ) (n : ℕ) : 0 ≤ ∫ α in (0:ℝ)..1, ‖f α‖^n :=
    intervalIntegral.integral_nonneg (by norm_num) (fun α _ => pow_nonneg (norm_nonneg _) _)
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hn _ _) (hK _ _ hE) (by norm_num))
    (Real.rpow_nonneg (hn _ _) _)

private theorem coefficient_neg (B : Finset ℕ) (d : ℤ) :
    (pairCoefficient B (-d)).re = (pairCoefficient B d).re := by
  have h : pairCoefficient B (-d) = star (pairCoefficient B d) := by
    simp only [pairCoefficient,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    rw [Complex.star_def,← integral_conj]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro α
    change _ = star (_ * _)
    simp only [star_mul, star_e, Complex.star_def, Complex.conj_ofReal,Int.cast_neg,mul_neg]
    exact mul_comm _ _
  rw [h]
  rfl

def posShifts (A : Finset ℕ) (H : ℝ) := (A ×ˢ A).filter
    (fun p => p.2 < p.1 ∧ |(p.1:ℝ)-(p.2:ℝ)| ≤ H)

/-- The two orientations give the same real contribution. -/
theorem signed_shift_sum (A B : Finset ℕ) (H : ℝ) :
    (∑ p ∈ (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ |(p.1:ℝ)-(p.2:ℝ)| ≤ H),
      pairCoefficient B (fifthDifference p)).re =
      2*(∑ p ∈ posShifts A H, pairCoefficient B (fifthDifference p)).re := by
  let S := A ×ˢ A
  let E := posShifts A H
  let T := S.filter (fun p => p.1 < p.2 ∧ |(p.1:ℝ)-(p.2:ℝ)| ≤ H)
  let c := fun p => (pairCoefficient B (fifthDifference p)).re
  have hswap : (∑ p ∈ T, c p) = ∑ p ∈ E, c p := by
    apply sum_nbij' Prod.swap Prod.swap
    · intro p hp
      obtain ⟨hp,ho,hH⟩ := mem_filter.mp hp
      obtain ⟨h₁,h₂⟩ := mem_product.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h₂,h₁⟩,ho,by change |(p.2:ℝ)-(p.1:ℝ)| ≤ H; rw [abs_sub_comm]; exact hH⟩
    · intro p hp
      obtain ⟨hp,ho,hH⟩ := mem_filter.mp hp
      obtain ⟨h₁,h₂⟩ := mem_product.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h₂,h₁⟩,ho,by change |(p.2:ℝ)-(p.1:ℝ)| ≤ H; rw [abs_sub_comm]; exact hH⟩
    · simp
    · simp
    · intro p _
      have h : fifthDifference p.swap = -fifthDifference p := by simp [fifthDifference]
      simp only [c,h,coefficient_neg]
  have hsplit : (S.filter (fun p => p.1 ≠ p.2 ∧ |(p.1:ℝ)-(p.2:ℝ)| ≤ H)) = E ∪ T := by
    ext p
    simp only [S,E,T,posShifts,mem_filter,mem_union]
    constructor
    · rintro ⟨hp,hn,hH⟩
      rcases lt_or_gt_of_ne hn with h | h
      · exact Or.inr ⟨hp,h,hH⟩
      · exact Or.inl ⟨hp,h,hH⟩
    · rintro (⟨hp,h,hH⟩ | ⟨hp,h,hH⟩)
      · exact ⟨hp,Ne.symm h.ne,hH⟩
      · exact ⟨hp,h.ne,hH⟩
  have hdis : Disjoint E T := by
    apply disjoint_left.mpr
    intro p hp ht
    exact (mem_filter.mp hp).2.1.not_gt (mem_filter.mp ht).2.1
  simp only [Complex.re_sum]
  change (∑ p ∈ S.filter _, c p) = 2*∑ p ∈ E, c p
  rw [hsplit,sum_union hdis,hswap,two_mul]

theorem posShifts_card (A : Finset ℕ) (H : ℝ) : (posShifts A H).card ≤ A.card * ⌊H⌋₊ := by
  apply le_trans (card_le_card_of_injOn (s := posShifts A H) (t := A ×ˢ Icc 1 ⌊H⌋₊)
    (fun p => (p.2,p.1-p.2)) ?_ ?_) (by simp)
  · intro p hp
    obtain ⟨hp,h,hH⟩ := mem_filter.mp hp
    have he : ((p.1-p.2:ℕ):ℝ) ≤ H := by
      rw [Nat.cast_sub h.le]
      exact (le_abs_self _).trans hH
    exact mem_product.mpr ⟨(mem_product.mp hp).2,mem_Icc.mpr ⟨Nat.sub_pos_of_lt h,Nat.le_floor he⟩⟩
  · intro p hp q hq he
    have h₁ := (mem_filter.mp hp).2.1
    have h₂ := (mem_filter.mp hq).2.1
    apply Prod.ext <;> simp_all only [Prod.mk.injEq]
    omega

/-- The first mixed mean value in (6.4) bounded with the short-shift length H.
All analytic estimates in this bound are unconditional. -/
theorem F8_energy_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ U V W : ℝ, 0 < U ∧ 0 < V ∧ 0 < W ∧
      ∀ (X : ℝ) (Y D : ℕ) (A B : Finset ℕ),
      0 < X → (∀ x ∈ A, X ≤ (x:ℝ) ∧ x^5 ≤ D) → B ⊆ Icc 1 Y →
      let H := 2*(Y:ℝ)^5/(5*X^4)
      moment (fun α => fifth A α * (fifth B α)^2) ≤
        A.card*(U*(Y:ℝ)^(2+ε)) +
        2*((A.card*H)*(V*(D:ℝ)^ε))^(1/2:ℝ)*(W*(Y:ℝ)^(5+ε))^(1/2:ℝ) := by
  obtain ⟨U,hU,h4⟩ := f9_fourth_moment hε
  obtain ⟨V,hV,hK⟩ := positive_shift_pairing hε
  obtain ⟨W,hW,h8⟩ := f9_eighth_moment hε
  refine ⟨U,V,W,hU,hV,hW,?_⟩
  intro X Y D A B hX hA hB H
  let E := posShifts A H
  have hE (x : ℕ × ℕ) (hx : x ∈ E) :
      x.2 < x.1 ∧ KawadaQuinticExceptions.difference x ≤ D := by
    obtain ⟨ht,ho,_⟩ := mem_filter.mp hx
    refine ⟨ho,?_⟩
    exact (Nat.sub_le _ _).trans (hA _ (mem_product.mp ht).1).2
  have hn : 0 ≤ ∫ α in (0:ℝ)..1, ‖fifth B α‖^8 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun α _ => pow_nonneg (norm_nonneg _) _)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hcard : (E.card:ℝ) ≤ A.card*H := by
    calc
      _ ≤ (A.card:ℝ)*(⌊H⌋₊:ℝ) := by exact_mod_cast posShifts_card A H
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le hH) (by positivity)
  rw [F8_short_shifts hX (fun x hx => (hA _ hx).1) hB, signed_shift_sum]
  change _ + 2*(∑ p ∈ E, pairCoefficient B (fifthDifference p)).re ≤ _
  have hpair := (hK E D B hE).trans (mul_le_mul
    (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ V*(D:ℝ)^ε)) (by norm_num))
    (Real.rpow_le_rpow hn (h8 Y B hB) (by norm_num)) (Real.rpow_nonneg hn _) (by positivity))
  apply add_le_add (mul_le_mul_of_nonneg_left (h4 Y B hB) (Nat.cast_nonneg _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hpair (by norm_num)

private theorem scale_pow {x p a θ c b : ℝ} (hx : 0 ≤ x) (hp : 0 < p) (hc : 0 ≤ c)
    (hb : 0 ≤ b) (h : x ≤ c*p^θ) (hθ : a=θ*b) : x^b ≤ c^b*p^a := by
  rw [hθ, Real.rpow_mul hp.le, ← Real.mul_rpow hc (Real.rpow_nonneg hp.le _)]
  exact Real.rpow_le_rpow hx h hb

private theorem scale_mul {x y p a b z c d : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 0 < p) (hc : 0 ≤ c) (h : x ≤ c*p^a) (h' : y ≤ d*p^b) (hz : z=a+b) :
    x*y ≤ (c*d)*p^z := by
  rw [hz, Real.rpow_add hp, mul_mul_mul_comm]
  exact mul_le_mul h h' hy (mul_nonneg hc (Real.rpow_nonneg hp.le _))

/-- At a dyadic outer scale X, a last range of length O(Xʳ) gives exponent
max(1+2r,5r-3/2). At r=5/6 this is the diagonal exponent. At the paper's
r=8/9 it gives 53/18, within 1/6 of the value required by Lemma 6.1. -/
theorem F8_dyadic_energy {ε r : ℝ} (hε : 0 < ε) (_hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℕ) (A B : Finset ℕ),
      1 ≤ X → A ⊆ Icc X (2*X) → B ⊆ Icc 1 Y → (Y:ℝ) ≤ 2*(X:ℝ)^r →
      moment (fun α => fifth A α*(fifth B α)^2) ≤ C*(X:ℝ)^(max (1+2*r) (5*r-3/2)+ε) := by
  let δ := ε/10
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨U,V,W,hU,hV,hW,hM⟩ := F8_energy_bound hδ
  let C₀ := 2*(U*2^(2+δ))
  let C₁ := ((2*(64/5))*(V*32^δ))^(1/2:ℝ)
  let C₂ := (W*2^(5+δ))^(1/2:ℝ)
  refine ⟨C₀+2*(C₁*C₂), by dsimp [C₀,C₁,C₂]; positivity, ?_⟩
  intro X Y A B hX hA hB hY
  let P : ℝ := X
  have hP : 1 ≤ P := by dsimp [P]; exact_mod_cast hX
  have hp : 0 < P := lt_of_lt_of_le zero_lt_one hP
  let D := (2*X)^5
  have ha (x : ℕ) (hx : x ∈ A) : P ≤ (x:ℝ) ∧ x^5 ≤ D := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hA hx)
    exact ⟨by dsimp [P]; exact_mod_cast hl,Nat.pow_le_pow_left hu _⟩
  have hcA : (A.card:ℝ) ≤ 2*P^(1:ℝ) := by
    have hincl : A ⊆ Icc 1 (2*X) := fun x hx => mem_Icc.mpr
      ⟨hX.trans (mem_Icc.mp (hA hx)).1,(mem_Icc.mp (hA hx)).2⟩
    have hbnd := card_le_card hincl
    simp [Nat.card_Icc] at hbnd
    simpa [P] using (show (A.card:ℝ) ≤ (2:ℝ)*X by exact_mod_cast hbnd)
  have hD : (D:ℝ) ≤ 32*P^(5:ℝ) := by norm_num [D,P,mul_pow]
  have hH : 2*(Y:ℝ)^5/(5*P^4) ≤ (64/5)*P^(5*r-4) := by
    apply (div_le_iff₀ (by positivity : 0 < 5*P^4)).mpr
    calc _ ≤ 2*(2*P^r)^5 := by gcongr
         _ = _ := by
           rw [mul_pow, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast P 4, Real.rpow_sub hp]
           norm_num
           field_simp
           norm_num
  have hpow (b : ℝ) (hb : 0 ≤ b) : (Y:ℝ)^b ≤ 2^b*P^(r*b) :=
    scale_pow (Nat.cast_nonneg _) hp (by norm_num) hb hY rfl
  have hconst (c : ℝ) : c ≤ c*P^(0:ℝ) := by simp
  have hdiag : (A.card:ℝ)*(U*(Y:ℝ)^(2+δ)) ≤ C₀*P^(1+r*(2+δ)) :=
    scale_mul (Nat.cast_nonneg _) (by positivity) hp (by norm_num) hcA
      (scale_mul (z := r*(2+δ)) hU.le (by positivity) hp hU.le (hconst U) (hpow (2+δ) (by positivity)) (by ring)) (by ring)
  let H := 2*(Y:ℝ)^5/(5*P^4)
  have hHH : 0 ≤ H := by dsimp [H]; positivity
  have hDK : V*(D:ℝ)^δ ≤ (V*32^δ)*P^(5*δ) :=
    scale_mul hV.le (by positivity) hp hV.le (hconst V)
      (scale_pow (Nat.cast_nonneg _) hp (by norm_num) hδ.le hD rfl) (by ring)
  have hAH : (A.card:ℝ)*H ≤ (2*(64/5))*P^(5*r-3) :=
    scale_mul (Nat.cast_nonneg _) hHH hp (by norm_num) hcA hH (by ring)
  have hK : (((A.card:ℝ)*H)*(V*(D:ℝ)^δ))^(1/2:ℝ) ≤ C₁*P^((5*r-3+5*δ)/2) :=
    scale_pow (by positivity) hp (by positivity) (by norm_num)
      (scale_mul (by positivity) (by positivity) hp (by positivity) hAH hDK rfl) (by ring)
  have hT : (W*(Y:ℝ)^(5+δ))^(1/2:ℝ) ≤ C₂*P^(r*(5+δ)/2) :=
    scale_pow (by positivity) hp (by positivity) (by norm_num)
      (scale_mul (z := r*(5+δ)) hW.le (by positivity) hp hW.le (hconst W) (hpow (5+δ) (by positivity)) (by ring)) (by ring)
  have hoff := scale_mul (by positivity) (by positivity) hp
    (show 0 ≤ C₁ by dsimp [C₁]; positivity) hK hT (z := 5*r-3/2+(5+r)*δ/2) (by ring)
  let E := max (1+2*r) (5*r-3/2) + ε
  have hrδ : r*δ ≤ δ := by nlinarith only [mul_le_mul_of_nonneg_right hr₁ hδ.le]
  have hdiag' : C₀*P^(1+r*(2+δ)) ≤ C₀*P^E := by
    apply mul_le_mul_of_nonneg_left _ (by dsimp [C₀]; positivity)
    apply Real.rpow_le_rpow_of_exponent_le hP
    dsimp [E,δ] at *
    linarith only [le_max_left (1+2*r) (5*r-3/2),hrδ,hε]
  have hoff' : (C₁*C₂)*P^(5*r-3/2+(5+r)*δ/2) ≤ (C₁*C₂)*P^E := by
    apply mul_le_mul_of_nonneg_left _ (by dsimp [C₁,C₂]; positivity)
    apply Real.rpow_le_rpow_of_exponent_le hP
    dsimp [E,δ] at *
    linarith only [le_max_right (1+2*r) (5*r-3/2),hrδ,hε]
  have m := hM P Y D A B hp ha hB
  change _ ≤ (C₀+2*(C₁*C₂))*P^E
  linarith only [m,hdiag.trans hdiag',hoff.trans hoff']


theorem F8_admissible_through_five_sixths {ε r : ℝ} (hε : 0 < ε)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 5/6) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℕ) (A B : Finset ℕ),
      1 ≤ X → A ⊆ Icc X (2*X) → B ⊆ Icc 1 Y → (Y:ℝ) ≤ 2*(X:ℝ)^r →
      moment (fun α => fifth A α*(fifth B α)^2) ≤ C*(X:ℝ)^(1+2*r+ε) := by
  simpa only [max_eq_left (show 5*r-3/2 ≤ 1+2*r by linarith)] using
    F8_dyadic_energy hε hr₀ (show r ≤ 1 by linarith)

theorem F8_eight_ninths {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℕ) (A B : Finset ℕ),
      1 ≤ X → A ⊆ Icc X (2*X) → B ⊆ Icc 1 Y → (Y:ℝ) ≤ 2*(X:ℝ)^(8/9:ℝ) →
      moment (fun α => fifth A α*(fifth B α)^2) ≤ C*(X:ℝ)^(53/18+ε) := by
  simpa only [show max (1+2*(8/9:ℝ)) (5*(8/9:ℝ)-3/2) = 53/18 by norm_num] using
    F8_dyadic_energy hε (show 0 ≤ (8/9:ℝ) by norm_num) (show (8/9:ℝ) ≤ 1 by norm_num)

/-- The literal integer intervals in (6.3) for the base of (6.4), with
P₈=X and P₉=X^(8/9). The constant is uniform over real scales. -/
theorem F8_paper_intervals {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      moment (fun α => fifth (Ioc ⌊X⌋₊ ⌊2*X⌋₊) α *
        (fifth (Ioc ⌊X^(8/9:ℝ)⌋₊ ⌊2*X^(8/9:ℝ)⌋₊) α)^2) ≤ C*X^(53/18+ε) := by
  obtain ⟨C,hC,hm⟩ := F8_eight_ninths hε
  let b := 53/18+ε
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨C*2^b,by positivity,?_⟩
  intro X hX
  have hx : 0 < X := lt_of_lt_of_le zero_lt_one hX
  let M := ⌈X⌉₊
  let Y := ⌊2*X^(8/9:ℝ)⌋₊
  have hmX : X ≤ (M:ℝ) := Nat.le_ceil X
  have hMX : (M:ℝ) ≤ 2*X := by
    have ht : (⌈X⌉₊:ℝ) ≤ (⌊X⌋₊:ℝ)+1 := by exact_mod_cast Nat.ceil_le_floor_add_one X
    dsimp [M]
    linarith only [ht,Nat.floor_le hx.le,hX]
  have hA : Ioc ⌊X⌋₊ ⌊2*X⌋₊ ⊆ Icc M (2*M) := by
    intro a ha
    obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
    refine mem_Icc.mpr ⟨Nat.ceil_le.mpr (Nat.lt_of_floor_lt hl).le,?_⟩
    have hu' : (a:ℝ) ≤ 2*X := (Nat.le_floor_iff (by positivity)).mp hu
    exact_mod_cast (show (a:ℝ) ≤ 2*(M:ℝ) by linarith)
  have hB : Ioc ⌊X^(8/9:ℝ)⌋₊ Y ⊆ Icc 1 Y := by
    intro a ha
    obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
    exact mem_Icc.mpr ⟨by omega,hu⟩
  have hY : (Y:ℝ) ≤ 2*(M:ℝ)^(8/9:ℝ) := calc
    _ ≤ 2*X^(8/9:ℝ) := Nat.floor_le (by positivity)
    _ ≤ _ := by gcongr
  have h := hm M Y _ _ (Nat.one_le_ceil_iff.mpr hx) hA hB hY
  apply h.trans
  change C*(M:ℝ)^b ≤ C*2^b*X^b
  rw [mul_assoc,← Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hx.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hMX hb.le) hC.le

end
end KawadaQuinticMoments
end
