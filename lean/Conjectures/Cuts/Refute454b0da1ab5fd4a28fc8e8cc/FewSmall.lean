import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.Base
import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

/-!
The count for a sparse set of prime pairs.

Adapted under Apache-2.0 from the Goldbach project's
Conjectures/Goldbach/GrhGoldbachExceptionDensity.lean, especially
GoldbachDensityTransfer (lines 2844–3054) and count_from_arc_estimates
(lines 6479–6549), at f4c008869dc6f1cba10d11c5cf8adc3111cd0e83.
We bound the prime-pair term using the actual number of representations.
The arc and energy estimates are invoked as public results.
-/

noncomputable section
namespace TFI
open Finset Filter MeasureTheory AddCircle ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle GoldbachDensityTransfer
open scoped BigOperators Classical Topology

namespace Thin

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private def thin (c : ℝ) (n : ℕ) : Prop :=
  n % 2 = 0 ∧ M n * Real.log n ^ 2 ≤ c * n

private def thinSet (c : ℝ) (X : ℕ) := (range (X+1)).filter (thin c)

private noncomputable def nonprimePart (k : ℕ) : ℝ :=
  if k.Prime then 0 else vonMangoldt k

private theorem nonprimePart_sum (n : ℕ) :
    ∑ k ∈ range (n+1), nonprimePart k = Chebyshev.psi n - Chebyshev.theta n := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,Finset.sum_filter]
  have hset : range (n+1) = insert 0 (Ioc 0 n) := by
    ext k; simp
  rw [hset,sum_insert (by simp)]
  simp only [nonprimePart,Nat.not_prime_zero,ite_false,ArithmeticFunction.map_zero,zero_add]
  apply sum_congr rfl
  intro k hk
  by_cases h : k.Prime <;> simp [h]


private theorem pair_weight (n : ℕ) (hn' : 1 ≤ n) :
    mangoldtConvolution n ≤ M n * Real.log n ^ 2 +
      2 * (Chebyshev.psi n - Chebyshev.theta n) * Real.log n := by
  have hlog (k : ℕ) (hk : k ≤ n) : vonMangoldt k ≤ Real.log n := by
    rcases eq_or_ne k 0 with rfl | hk₀
    · simpa using Real.log_nonneg (by exact_mod_cast hn')
    exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk₀)
      (by exact_mod_cast hk))

  have hl := Real.log_nonneg (by exact_mod_cast hn' : (1:ℝ) ≤ n)
  have hpoint (k : ℕ) (hk : k ∈ range (n+1)) :
      vonMangoldt k * vonMangoldt (n-k) ≤
        (if k ∈ S n then (Real.log n)^2 else 0) +
          (nonprimePart k * Real.log n + nonprimePart (n-k) * Real.log n) := by
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    have hz (t : ℕ) : 0 ≤ nonprimePart t := by
      unfold nonprimePart
      split
      · exact le_rfl
      · exact vonMangoldt_nonneg
    by_cases hp : k.Prime
    · by_cases hq : (n-k).Prime
      · have hmem : k ∈ S n := mem_filter.mpr
          ⟨mem_Icc.mpr ⟨hp.pos, by have := hq.two_le; omega⟩,hp,hq⟩
        rw [ite_eq_left hmem, sq]
        exact le_add_of_le_of_nonneg
          (mul_le_mul (hlog k hkn) (hlog (n-k) (Nat.sub_le ..)) vonMangoldt_nonneg hl)
          (add_nonneg (mul_nonneg (hz k) hl) (mul_nonneg (hz _) hl))
      · refine le_add_of_nonneg_of_le (by split <;> positivity)
          (le_add_of_nonneg_of_le (mul_nonneg (hz k) hl) ?_)
        rw [nonprimePart, ite_eq_right hq, mul_comm (vonMangoldt k)]
        exact mul_le_mul_of_nonneg_left (hlog k hkn) vonMangoldt_nonneg
    · refine le_add_of_nonneg_of_le (by split <;> positivity)
        (le_add_of_le_of_nonneg ?_ (mul_nonneg (hz _) hl))
      rw [nonprimePart, ite_eq_right hp]
      exact mul_le_mul_of_nonneg_left (hlog (n-k) (Nat.sub_le ..)) vonMangoldt_nonneg
  have href : (∑ k ∈ range (n+1), nonprimePart (n-k)) = ∑ k ∈ range (n+1), nonprimePart k := by
    simpa using sum_range_reflect nonprimePart (n+1)
  have hu : S n ⊆ range (n+1) := by
    intro k hk
    have := (mem_Icc.mp (mem_filter.mp hk).1).2
    exact mem_range.mpr (by omega)
  have hset : (range (n+1)).filter (fun k => k ∈ S n) = S n := by
    ext k
    exact mem_filter.trans ⟨And.right, fun h => ⟨hu h,h⟩⟩
  apply le_trans (sum_le_sum hpoint)
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, hset, sum_const, nsmul_eq_mul,
    ← sum_mul, ← sum_mul, href, nonprimePart_sum]
  unfold M
  exact le_of_eq (by ring)

private theorem thin_mangoldt (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → thin c n → mangoldtConvolution n ≤ (2*c) * n := by
  obtain ⟨K,hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let A := max K 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hL := (isLittleO_log_rpow_atTop (r := (1:ℝ)/2) (by norm_num)).bound
    (div_pos hc (mul_pos (by norm_num : (0:ℝ)<2) hA))
  have hNat := tendsto_natCast_atTop_atTop.eventually hL
  obtain ⟨N,hN⟩ := eventually_atTop.mp hNat
  refine ⟨max 1 N,fun n hn he => ?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_left 1 N) hn)
  have hn₀ := zero_le_one.trans hn'
  have hlog := hN n ((le_max_right _ _).trans hn)
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hn'),
    ← Real.sqrt_eq_rpow,abs_of_nonneg (Real.sqrt_nonneg _)] at hlog
  have hpow := (hK n).trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.sqrt_nonneg _))

  have htail : 2 * (Chebyshev.psi n - Chebyshev.theta n) * Real.log n ≤ c * n := by
    calc
      _ ≤ 2*(A*Real.sqrt n)*(c/(2*A)*Real.sqrt n) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) hlog (Real.log_nonneg hn') (by positivity)
      _ = c*n := by
        rw [show 2*(A*Real.sqrt n)*(c/(2*A)*Real.sqrt n) = c*(Real.sqrt n)^2 by field_simp,
          Real.sq_sqrt hn₀]
  have hn1 : 1 ≤ n := by exact_mod_cast hn'
  exact (pair_weight n hn1).trans ((add_le_add he.2 htail).trans_eq (by ring))

variable {bound : ℝ}

private theorem fresh_exceptions_bound {X : ℕ} {α A c : ℝ} {D : ℕ → ℝ}
    (hX : 0 < X) (hc : 0 < c)
    (hgap : ∀ n ∈ thinSet bound X \ thinSet bound (X/2), c * X ≤ D n)
    (hmean : ∑ n ∈ range (X+1), (D n)^2 ≤ A*(X:ℝ)^(2+α)) :
    ((thinSet bound X \ thinSet bound (X/2)).card : ℝ) ≤ (A/c^2)*(X:ℝ)^α := by
  let S := thinSet bound X \ thinSet bound (X/2)
  have hXs : 0 < (X:ℝ) := by exact_mod_cast hX
  have hsub : S ⊆ range (X+1) := fun n hn => (mem_filter.mp (mem_sdiff.mp hn).1).1
  have ht : (S.card : ℝ)*(c*X)^2 ≤ ∑ n ∈ range (X+1), (D n)^2 := calc
    _ = ∑ _n ∈ S, (c*X)^2 := by simp
    _ ≤ ∑ n ∈ S, (D n)^2 :=
      sum_le_sum fun n hn => pow_le_pow_left₀ (by positivity) (hgap n hn) _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => sq_nonneg _
  have hh := ht.trans hmean
  rw [Real.rpow_add hXs,Real.rpow_two] at hh
  change (S.card:ℝ) ≤ _
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hc)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hXs)
  calc
    _ = (S.card:ℝ)*(c*X)^2 := by ring
    _ ≤ _ := hh
    _ = _ := by ring

/-- A power estimate on fresh exceptions in each half-interval gives the same
power for the cumulative count, including the finitely many small inputs. -/
private theorem count_halves {α K : ℝ} (hα : 0 < α) (N : ℕ)
    (fresh : ∀ X : ℕ, N ≤ X → ((thinSet bound X \ thinSet bound (X/2)).card : ℝ) ≤ K*(X:ℝ)^α) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ((thinSet bound X).card : ℝ) ≤ C*(X:ℝ)^α := by
  let B := max 2 N
  let q : ℝ := (1/2:ℝ)^α
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  let C := max (B+1:ℝ) (K/(1-q))
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < (B+1:ℝ)) (le_max_left ..)
  have hbudget : C*q+K ≤ C := by
    have hb := (div_le_iff₀ (sub_pos.mpr hq)).mp (show K/(1-q) ≤ C from le_max_right ..)
    linarith
  refine ⟨C,hC,fun X => ?_⟩
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    intro hX
    have hXr : (1:ℝ) ≤ X := by exact_mod_cast hX
    have hXp := Real.one_le_rpow hXr hα.le
    by_cases hB : B ≤ X
    · have hB' : max 2 N ≤ X := hB
      have hhalf : 1 ≤ X/2 := by omega
      have hsmall := ih (X/2) (Nat.div_lt_self (by omega) (by norm_num)) hhalf
      have hratio : ((X/2 : ℕ):ℝ)^α ≤ q*(X:ℝ)^α := by
        dsimp [q]; rw [← Real.mul_rpow (by norm_num : (0:ℝ)≤1/2) (Nat.cast_nonneg X)]
        apply Real.rpow_le_rpow (by positivity) _ hα.le
        have hh : X/2*2 ≤ X := Nat.div_mul_le_self ..
        have hh' : ((X/2:ℕ):ℝ)*2 ≤ X := by exact_mod_cast hh
        linarith
      have hfresh := fresh X (by omega)
      have hsub : thinSet bound (X/2) ⊆ thinSet bound X := by
        intro n hn
        obtain ⟨hr,he⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hr; omega),he⟩
      have hcard := card_sdiff_add_card_eq_card hsub
      have hh : ((thinSet bound X).card : ℝ) =
          ((thinSet bound X \ thinSet bound (X/2)).card : ℝ) + ((thinSet bound (X/2)).card : ℝ) := by
        exact_mod_cast hcard.symm
      calc
        _ = _ := hh
        _ ≤ K*(X:ℝ)^α+C*(q*(X:ℝ)^α) := add_le_add hfresh (hsmall.trans (mul_le_mul_of_nonneg_left hratio hC.le))
        _ = (C*q+K)*(X:ℝ)^α := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · have hcard := card_le_card (filter_subset (thin bound) (range (X+1)))
      simp only [card_range] at hcard
      calc
        _ ≤ ((X+1:ℕ):ℝ) := by exact_mod_cast hcard
        _ ≤ (B+1:ℝ) := by push_cast; exact_mod_cast (by omega : X+1 ≤ B+1)
        _ ≤ C := le_max_left ..
        _ ≤ _ := le_mul_of_one_le_right hC.le hXp

private theorem near_info {n X : ℕ} (h : n ∈ thinSet bound X \ thinSet bound (X/2)) :
    X/2 < n ∧ n ≤ X ∧ thin bound n := by
  obtain ⟨hmem,hnout⟩ := mem_sdiff.mp h
  obtain ⟨hr,he⟩ := mem_filter.mp hmem
  refine ⟨?_,Nat.le_of_lt_succ (mem_range.mp hr),he⟩
  by_contra! hlt
  exact hnout (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hlt),he⟩)

private theorem count_smoothed {α c A : ℝ} (hα : 0 < α)
    (hc : 0 < c) (V : ℕ → ℕ → ℂ) (N : ℕ)
    (hmain : ∀ X : ℕ, N ≤ X → ∀ n, X/2 < n → n ≤ X → n % 2 = 0 → c*X ≤ ‖V X n‖)
    (hmean : ∀ X : ℕ, N ≤ X →
      ∑ n ∈ range (X+1), ‖((Real.exp (-(n:ℝ)/X) * mangoldtConvolution n : ℝ) : ℂ) - V X n‖^2
        ≤ A*(X:ℝ)^(2+α)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ((thinSet (c/4) X).card : ℝ) ≤ C*(X:ℝ)^α := by
  obtain ⟨N₁,hprime⟩ := thin_mangoldt (c/4) (by positivity)
  apply count_halves (K := A/(c/2)^2) hα (2*(max N N₁+2))
  intro X hX
  apply fresh_exceptions_bound (by omega) (by positivity) _ (hmean X (by omega))
  intro n hn
  obtain ⟨hh,hnx,he⟩ := near_info hn
  have hp : mangoldtConvolution n ≤ c/2*n := by
    convert hprime n (by omega) he using 1
    ring
  have hpos : 0 ≤ mangoldtConvolution n := sum_nonneg fun _ _ =>
    mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  have hwt : Real.exp (-(n:ℝ)/X) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr n.cast_nonneg) X.cast_nonneg)
  let z := ((Real.exp (-(n:ℝ)/X) * mangoldtConvolution n : ℝ) : ℂ)
  have hz : ‖z‖ ≤ c/2*X := by
    dsimp only [z]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hpos)]
    exact (mul_le_of_le_one_left hpos hwt).trans (hp.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hnx) (by positivity)))
  have hdiff := norm_sub_norm_le (V X n) z
  rw [norm_sub_rev] at hdiff
  have hM := hmain X (by omega) n hh hnx he.1
  change c/2*X ≤ ‖z-V X n‖
  linarith

private theorem count_sparse {ε : ℝ} (he : 0<ε) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ X : ℕ, 1≤X →
      ((thinSet c X).card:ℝ) ≤ C*(X:ℝ)^(1/2+ε) := by
  have hη : 0 < ε / 3 := by positivity
  obtain ⟨L,hL,Hloc⟩ := rational_arc_error LFunction_eq_zero_re hη
  obtain ⟨B,hB,Hminor⟩ := minor_profile_bound hη
  obtain ⟨D,hD,Henergy⟩ := combined_arc_energy hη
  obtain ⟨c,hc,P₀,Hlower⟩ := majorArcCoefficient_lower
  obtain ⟨X₀,_,Hcut⟩ := exists_arc_cutoffs P₀
  let N := ⌈max 256 X₀⌉₊
  have hx {X : ℕ} (h : N≤X) : max 256 X₀ ≤ (X:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr h)
  let F (X : ℕ) := positiveFrequencySeries (mangoldtWeight X)
  let V (X Q : ℕ) := arcModel X (Q:ℝ) Q (majorProfile X)
  let m (X Q n : ℕ) := fourierCoeff (fun t => (V X Q t)^2) (n:ℤ)
  let A := (L+B)^2*D
  have H (X : ℕ) (hN : N≤X) : ∃ Q : ℕ,
      (∀ n : ℕ, X/2<n → n≤X → n % 2 = 0 → c*X≤‖m X Q n‖) ∧
      ∑ n ∈ range (X+1), ‖((Real.exp (-(n:ℝ)/X)*mangoldtConvolution n:ℝ):ℂ)-m X Q n‖^2
        ≤ A*(X:ℝ)^(2+(1/2+ε)) := by
    have h256 : (256:ℝ)≤X := (le_max_left ..).trans (hx hN)
    have h1 : (1:ℝ)≤X := by linarith
    have hp : 0<(X:ℝ) := by linarith
    obtain ⟨M,Q,hPQ,hQ,hQM,hMs,hs,hdir,hwidth,hpow,hsize⟩ :=
      Hcut X ((le_max_right ..).trans (hx hN))
    have hQx : (Q:ℝ)≤X := ((Nat.cast_le.mpr hQM).trans hMs).trans (Real.sqrt_le_self_iff.mpr (Or.inr h1))
    refine ⟨Q,?_,?_⟩
    · intro n hh hn heven
      have hh' : X≤2*n := by omega
      have hreal : (X:ℝ)≤2*n := by exact_mod_cast hh'
      change _ ≤ ‖fourierCoeff (fun t => (arcModel X (Q:ℝ) Q (majorProfile X) t)^2) (n:ℤ)‖
      rw [arcModel_coeff_eq_majorArcCoefficient Q n hp hs (majorProfile_continuous hp)]
      exact Hlower _ _ _ hPQ hp (by linarith) (Nat.cast_le.mpr hn)
        (hn.trans (by exact_mod_cast hpow)) (Nat.even_iff.mpr heven)
    · let S := (X:ℝ)^(3/4+ε/3)
      have hsup := global_error_of_rational_approximations (F X) (majorProfile X)
        hp (Nat.cast_nonneg Q) hs (hQ.trans_le hQM) hQM hdir hwidth
        (show 0 ≤ B*S from mul_nonneg hB.le (Real.rpow_nonneg hp.le _))
        (A:=L*S)
        (fun i hi b hb => by
          obtain ⟨hq,hqM,_,ha⟩ := mem_majorArcIndices.mp hi
          exact Hloc X i b h256 hq ha ((Nat.cast_le.mpr hqM).trans hMs) hb)
        (fun i hi b _ hminor => by
          obtain ⟨hq,hqM,_,_⟩ := mem_majorArcIndices.mp hi
          exact Hminor hp hq hQ (((Nat.cast_le.mpr hqM).trans hMs).trans (Real.sqrt_le_self_iff.mpr (Or.inr h1))) hsize hminor)
      have hF : MemLp (F X) 2 haarAddCircle := (series_continuous
        (mangoldtWeight_summable h1)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hV := arcModel_memLp X (Q:ℝ) Q _ (majorProfile_continuous hp) 2
      have hcoeff := finite_coefficient_error (range (X+1)) (F X) (V X Q) hF hV
        (Filter.Eventually.of_forall hsup)
      have hco (n : ℕ) : fourierCoeff (fun t => (F X t)^2) (n:ℤ) =
          ((Real.exp (-(n:ℝ)/X)*mangoldtConvolution n:ℝ):ℂ) := mangoldt_series_coefficient h1 n
      simp only [hco] at hcoeff
      apply hcoeff.trans
      calc
        _ ≤ (L*S+B*S)^2 * (D*(X:ℝ)^(1+ε/3)) := mul_le_mul_of_nonneg_left
          (Henergy X Q h1 hQ hQx hs) (sq_nonneg _)
        _ = A*((X:ℝ)^(3/4+ε/3)*(X:ℝ)^(3/4+ε/3)*(X:ℝ)^(1+ε/3)) := by dsimp [A,S]; ring
        _ = _ := by rw [← Real.rpow_add hp,← Real.rpow_add hp]; congr 2; ring
  let Q (X : ℕ) := if h : N≤X then (H X h).choose else 0
  have HQ (X : ℕ) (h : N≤X) : Q X = (H X h).choose := dite_eq_left h
  obtain ⟨C,hC,h⟩ := count_smoothed (α := 1/2+ε) (A := A) (by positivity) hc (fun X n => m X (Q X) n) N
    (fun X h => by rw [HQ X h]; exact (H X h).choose_spec.1)
    (fun X h => by rw [HQ X h]; exact (H X h).choose_spec.2)

  exact ⟨c/4,C,by positivity,hC,h⟩

private theorem log_cut (c : ℝ) (hc : 0 < c) :
    ∀ᶠ K : ℕ in atTop, Real.log ((K:ℝ)^80)^2 ≤ c*K := by
  have hlog := (isLittleO_log_rpow_atTop (r := (1:ℝ)/2) (by norm_num)).bound
    (show 0 < Real.sqrt c / 80 by positivity)
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually hlog]
    with K hK hK'
  have hx : (1:ℝ) ≤ K := by exact_mod_cast hK
  have h0 := zero_le_one.trans hx
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx), ← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hK'
  rw [Real.log_pow]
  push_cast
  calc
    _ ≤ (80 * (Real.sqrt c / 80 * Real.sqrt K))^2 := by gcongr
    _ = c*K := by
      rw [show (80 * (Real.sqrt c / 80 * Real.sqrt K))^2 =
          (Real.sqrt c)^2 * (Real.sqrt K)^2 by ring, Real.sq_sqrt hc.le, Real.sq_sqrt h0]
end Thin

open Thin

theorem few_small : ∀ᶠ K : ℕ in atTop,
    (((Icc 1 (K^80)).filter fun N => Even N ∧ M N * (K:ℝ) < (N:ℝ)).card : ℝ) ≤ (K:ℝ)^46 := by
  obtain ⟨c,C,hc,hC,h⟩ := count_sparse (ε := 1/20) (by norm_num)
  filter_upwards [eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop C,
    log_cut c hc] with K hK hkc hl
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hsub : ((Icc 1 (K^80)).filter fun N => Even N ∧ M N * (K:ℝ) < (N:ℝ)) ⊆ thinSet c (K^80) := by
    intro n hn
    obtain ⟨hm,hev,hs⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hm
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h2),Nat.even_iff.mp hev,?_⟩
    have h1r : (1:ℝ) ≤ n := by exact_mod_cast h1
    have h2r : (n:ℝ) ≤ (K:ℝ)^80 := by exact_mod_cast h2
    have hl' : Real.log (n:ℝ)^2 ≤ c*K :=
      (pow_le_pow_left₀ (Real.log_nonneg h1r) (Real.log_le_log (zero_lt_one.trans_le h1r) h2r) 2).trans hl
    calc
      _ ≤ M n * (c*K) := mul_le_mul_of_nonneg_left hl' (by unfold M; positivity)
      _ = c * (M n * K) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs.le hc.le
  refine le_trans (Nat.cast_le.mpr (card_le_card hsub)) ((h (K^80) (one_le_pow₀ hK)).trans ?_)
  rw [Nat.cast_pow, ← Real.rpow_natCast (K:ℝ) 80, ← Real.rpow_mul (by positivity : 0 ≤ (K:ℝ)),
    show ((80:ℕ):ℝ)*(1/2+1/20:ℝ) = ((44:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hc2 := hkc.trans (show (K:ℝ) ≤ (K:ℝ)^2 by nlinarith)
  calc
    _ ≤ (K:ℝ)^2 * (K:ℝ)^44 := mul_le_mul_of_nonneg_right hc2 (by positivity)
    _ = _ := by rw [← pow_add]
end TFI
