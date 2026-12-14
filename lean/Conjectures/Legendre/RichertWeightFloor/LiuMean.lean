import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Harmonic.Bounds
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.VanDerCorputA

section LiuMeanCorePart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear

/-- The mean bound for linearly twisted square-root sums with variable right endpoints. -/
def LiuSqrtMean : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (N K R : ℕ) (t : ℝ) (α : ℕ → ℝ) (J : ℕ → ℕ),
      0 < N → 1 ≤ R → R ≤ K → 0 < t → (∀ q, J q ≤ 2 * K) →
      let Y := t / Real.sqrt K
      (∑ q ∈ Ioc (N^2) (4*N^2),
        ‖∑ k ∈ Ioc K (J q), eC (t * ((N : ℝ) / Real.sqrt q) * Real.sqrt k - α q * k)‖) ≤
        C * (N : ℝ)^2 * (K : ℝ) *
          (1 + Real.log (2 * (K : ℝ) + 2 * (N : ℝ)))^2 *
          Real.sqrt (1 / (R : ℝ) + Real.sqrt
            (Y * (R : ℝ) / ((N : ℝ)^2 * (K : ℝ)) + 1 / (K : ℝ) + 1 / (N : ℝ)^2 + 1 / (Y * (R : ℝ))))

end LegendreFloor.Bilinear

end LiuMeanCorePart

section LiuMeanPhasePart

open Finset

namespace LegendreFloor.Bilinear
noncomputable section

private theorem sqrt_difference_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) = y - x := by
  nlinarith only [Real.sq_sqrt hx, Real.sq_sqrt hy]

private theorem sqrt_le_nat_scale {x k : ℕ} (h : x ≤ 4*k) :
    Real.sqrt x ≤ 2 * Real.sqrt k := by
  have h' : (x : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast h
  refine (Real.sqrt_le_sqrt h').trans_eq ?_
  rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), show (4 : ℝ) = (2 : ℝ)^2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- The sample points associated with products of two integers in a dyadic block. -/
def liuSample (N q : ℕ) : ℝ := (N : ℝ) / Real.sqrt q

theorem liuSample_range (N q : ℕ) (hq : q ∈ Ioc (N^2) (4*N^2)) :
    0 ≤ liuSample N q ∧ liuSample N q ≤ 1 := by
  have h : ((N : ℝ)^2) < (q : ℝ) := by exact_mod_cast (mem_Ioc.mp hq).1
  have hs : (N : ℝ) ≤ Real.sqrt q := by
    simpa only [Real.sqrt_sq (Nat.cast_nonneg N)] using Real.sqrt_le_sqrt h.le
  have hq0 : 0 < (q : ℝ) := lt_of_le_of_lt (sq_nonneg _) h
  exact ⟨by unfold liuSample; positivity, (div_le_one (Real.sqrt_pos.mpr hq0)).mpr hs⟩

theorem liuSample_gap (N : ℕ) (hN : 0 < N) (q p : ℕ)
    (hq : q ∈ Ioc (N^2) (4*N^2)) (hp : p ∈ Ioc (N^2) (4*N^2)) (hqp : q ≠ p) :
    1 / (16 * (N : ℝ)^2) ≤ |liuSample N q - liuSample N p| := by
  suffices h : ∀ (a b : ℕ), a ∈ Ioc (N^2) (4*N^2) → b ∈ Ioc (N^2) (4*N^2) →
      a < b → 1 / (16 * (N : ℝ)^2) ≤ liuSample N a - liuSample N b from by
    rcases lt_or_gt_of_ne hqp with hlt | hlt
    · exact (h q p hq hp hlt).trans (le_abs_self _)
    · rw [abs_sub_comm]
      exact (h p q hp hq hlt).trans (le_abs_self _)
  intro a b ha hb hab
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsa : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (Nat.zero_le _).trans_lt (mem_Ioc.mp ha).1)
  have hsb : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (Nat.zero_le _).trans_lt (mem_Ioc.mp hb).1)
  have hla : Real.sqrt (a : ℝ) ≤ 2 * (N : ℝ) := by
    simpa only [Nat.cast_pow, Real.sqrt_sq hNr.le] using sqrt_le_nat_scale (mem_Ioc.mp ha).2
  have hlb : Real.sqrt (b : ℝ) ≤ 2 * (N : ℝ) := by
    simpa only [Nat.cast_pow, Real.sqrt_sq hNr.le] using sqrt_le_nat_scale (mem_Ioc.mp hb).2
  let D := (Real.sqrt (b : ℝ) + Real.sqrt (a : ℝ)) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hD' : D ≤ 16 * (N : ℝ)^3 := by
    calc
      _ ≤ (2*(N : ℝ) + 2*N) * (2*N) * (2*N) := by dsimp [D]; gcongr
      _ = _ := by ring
  have he : liuSample N a - liuSample N b = (N : ℝ) * ((b : ℝ) - a) / D := by
    unfold liuSample
    have hsum : 0 < Real.sqrt (b : ℝ) + Real.sqrt (a : ℝ) := by positivity
    dsimp [D]
    field_simp [hsa.ne', hsb.ne', hsum.ne']
    nlinarith only [sqrt_difference_mul (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
  have hint : (1 : ℝ) ≤ (b : ℝ) - a := by
    have h' : ((a : ℝ) + 1) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith
  rw [he]
  calc
    _ = (N : ℝ) / (16 * (N : ℝ)^3) := by field_simp [hNr.ne']
    _ ≤ (N : ℝ) / D := div_le_div_of_nonneg_left hNr.le hD hD'
    _ ≤ _ := by
      gcongr
      exact le_mul_of_one_le_right hNr.le hint

/-- The frequency produced by one positive van der Corput shift. -/
def liuShiftFrequency (t : ℝ) (r k : ℕ) : ℝ :=
  t * (Real.sqrt ((k : ℝ) + r) - Real.sqrt k)

private def rootSum (r k : ℕ) : ℝ := Real.sqrt ((k : ℝ) + r) + Real.sqrt k

private theorem rootSum_pos {K r k : ℕ} (hK : 0 < K) (hk : K < k) : 0 < rootSum r k := by
  have h : 0 < (k : ℝ) := by exact_mod_cast hK.trans hk
  unfold rootSum
  positivity

private theorem shift_frequency_eq_div (t : ℝ) {K r k : ℕ} (hK : 0 < K) (hk : K < k) :
    liuShiftFrequency t r k = t * (r : ℝ) / rootSum r k := by
  rw [eq_div_iff (rootSum_pos (r := r) hK hk).ne']
  unfold liuShiftFrequency rootSum
  have h := sqrt_difference_mul (Nat.cast_nonneg k) (by positivity : 0 ≤ (k : ℝ) + r)
  nlinarith only [congrArg (fun a : ℝ => t*a) h]

private theorem rootSum_le {K r k : ℕ} (hr : r ≤ K) (hk : k ≤ 2*K) :
    rootSum r k ≤ 4 * Real.sqrt K := by
  have h₁ := sqrt_le_nat_scale (k := K) (x := k+r) (by omega)
  have h₂ := sqrt_le_nat_scale (k := K) (x := k) (by omega)
  unfold rootSum
  push_cast at h₁
  linarith only [h₁, h₂]

theorem liuShiftFrequency_bound (K r k : ℕ) {t : ℝ} (hK : 0 < K) (ht : 0 < t)
    (hk : k ∈ Ioc K (2*K)) :
    |liuShiftFrequency t r k| ≤ (t / Real.sqrt K) * (r : ℝ) := by
  let U := Real.sqrt (K : ℝ)
  have hU : 0 < U := Real.sqrt_pos.mpr (by exact_mod_cast hK)
  have hD : U ≤ rootSum r k := by
    have hk' : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Ioc.mp hk).1.le
    have hl := Real.sqrt_le_sqrt hk'
    unfold rootSum
    exact hl.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  rw [shift_frequency_eq_div t hK (mem_Ioc.mp hk).1,
    abs_of_nonneg (div_nonneg (by positivity) (rootSum_pos hK (mem_Ioc.mp hk).1).le)]
  calc
    _ ≤ t * (r : ℝ) / U := div_le_div_of_nonneg_left (by positivity) hU hD
    _ = _ := by dsimp [U]; ring

theorem liuShiftFrequency_gap (K r j k : ℕ) {t : ℝ} (hK : 0 < K) (hr : 0 < r) (hrK : r ≤ K)
    (ht : 0 < t) (hj : j ∈ Ioc K (2*K)) (hk : k ∈ Ioc K (2*K)) :
    (t / Real.sqrt K) * (r : ℝ) / (64 * (K : ℝ)) * |(j : ℝ) - k| ≤
      |liuShiftFrequency t r j - liuShiftFrequency t r k| := by
  let U := Real.sqrt (K : ℝ)
  have hU : 0 < U := Real.sqrt_pos.mpr (by exact_mod_cast hK)
  have hU2 : U^2 = (K : ℝ) := Real.sq_sqrt (Nat.cast_nonneg K)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  suffices h : ∀ (a b : ℕ), a ∈ Ioc K (2*K) → b ∈ Ioc K (2*K) → a ≤ b →
      (t / U) * (r : ℝ) / (64 * (K : ℝ)) * ((b : ℝ) - a) ≤
        liuShiftFrequency t r a - liuShiftFrequency t r b from by
    rcases le_total j k with hjk | hkj
    · have h' : (j : ℝ) ≤ k := by exact_mod_cast hjk
      rw [abs_of_nonpos (sub_nonpos.mpr h'), neg_sub]
      exact (h j k hj hk hjk).trans (le_abs_self _)
    · have h' : (k : ℝ) ≤ j := by exact_mod_cast hkj
      rw [abs_of_nonneg (sub_nonneg.mpr h'), abs_sub_comm]
      exact (h k j hk hj hkj).trans (le_abs_self _)
  intro a b ha hb hab
  have habl : (a : ℝ) ≤ b := by exact_mod_cast hab
  have haD := rootSum_pos (r := r) hK (mem_Ioc.mp ha).1
  have hbD := rootSum_pos (r := r) hK (mem_Ioc.mp hb).1
  have hs₁ : Real.sqrt (b : ℝ) - Real.sqrt (a : ℝ) ≤ rootSum r b - rootSum r a := by
    have hs := Real.sqrt_le_sqrt (add_le_add_left habl (r : ℝ))
    unfold rootSum
    linarith only [hs]
  have hs₂ : ((b : ℝ) - a) / (4*U) ≤ Real.sqrt (b : ℝ) - Real.sqrt (a : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 4*U)).mpr
    rw [← sqrt_difference_mul (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (Real.sqrt_le_sqrt habl))
    have haU : Real.sqrt (a : ℝ) ≤ 2*U := sqrt_le_nat_scale (k := K) (by have := (mem_Ioc.mp ha).2; omega)
    have hbU : Real.sqrt (b : ℝ) ≤ 2*U := sqrt_le_nat_scale (k := K) (by have := (mem_Ioc.mp hb).2; omega)
    linarith only [haU, hbU]
  have hprod : rootSum r a * rootSum r b ≤ (4*U)*(4*U) :=
    mul_le_mul (rootSum_le hrK (mem_Ioc.mp ha).2) (rootSum_le hrK (mem_Ioc.mp hb).2) hbD.le (by positivity)
  rw [shift_frequency_eq_div t hK (mem_Ioc.mp ha).1, shift_frequency_eq_div t hK (mem_Ioc.mp hb).1]
  calc
    _ = (t * (r : ℝ) * (((b : ℝ) - a) / (4*U))) / ((4*U)*(4*U)) := by
      rw [← hU2]
      field_simp [hU.ne']
      ring
    _ ≤ (t * (r : ℝ) * (((b : ℝ) - a) / (4*U))) / (rootSum r a * rootSum r b) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos haD hbD) hprod
    _ ≤ (t * (r : ℝ) * (rootSum r b - rootSum r a)) / (rootSum r a * rootSum r b) := by
      gcongr
      exact hs₂.trans hs₁
    _ = _ := by field_simp [haD.ne', hbD.ne']

end
end LegendreFloor.Bilinear

end LiuMeanPhasePart

section LiuMeanPrefixPart

open Finset

namespace LegendreFloor.Bilinear
noncomputable section

private theorem prefix_split_bound (u v : ℂ) {d : ℝ} (hd : 0 ≤ d) :
    d * ‖u + v‖^2 ≤ (d + 1) * (d * ‖u‖^2 + ‖v‖^2) := by
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2) hd
  nlinarith only [h, sq_nonneg (d * ‖u‖ - ‖v‖)]

private theorem prefix_bound_of_pow {ι : Type*} [DecidableEq ι] (Q₀ : Finset ι)
    (f : ι → ℕ → ℂ) {A B : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hfixed : ∀ a b, A ≤ a → b ≤ B →
      (∑ q ∈ Q₀, ‖∑ k ∈ Ioc a b, f q k‖ ^ 2) ≤ C * ((b - a : ℕ) : ℝ)) :
    ∀ (d : ℕ) (Q : Finset ι) (_hQ : Q ⊆ Q₀) (a b : ℕ),
      A ≤ a → b ≤ B → a ≤ b → b - a ≤ 2^d →
      ∀ J : ι → ℕ, (∀ q ∈ Q, a ≤ J q ∧ J q ≤ b) →
      (∑ q ∈ Q, ‖∑ k ∈ Ioc a (J q), f q k‖ ^ 2) ≤ C * ((b - a : ℕ) : ℝ) * ((d : ℝ) + 1)^2 := by
  classical
  intro d
  induction d with
  | zero =>
    intro Q hQ a b ha hb hab hba J hJ
    have hp : b - a ≤ 1 := by simpa using hba
    have hsize (q : ι) (hq : q ∈ Q) :
        ‖∑ k ∈ Ioc a (J q), f q k‖ ^ 2 ≤ ‖∑ k ∈ Ioc a b, f q k‖ ^ 2 := by
      have h := hJ q hq
      have he : J q = a ∨ J q = b := by omega
      rcases he with he | he
      · rw [he, Ioc_self, sum_empty, norm_zero]
        norm_num
      · rw [he]
    calc
      _ ≤ ∑ q ∈ Q, ‖∑ k ∈ Ioc a b, f q k‖ ^ 2 := sum_le_sum hsize
      _ ≤ ∑ q ∈ Q₀, ‖∑ k ∈ Ioc a b, f q k‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hQ fun _ _ _ => sq_nonneg _
      _ ≤ _ := by simpa using hfixed a b ha hb
  | succ d ih =>
    intro Q hQ a b ha hb hab hba J hJ
    let m := min b (a + 2^d)
    have ham : a ≤ m := Nat.le_min.mpr ⟨hab, by omega⟩
    have hmb : m ≤ b := min_le_left _ _
    have hml : m - a ≤ 2^d := by
      have := min_le_right b (a + 2^d)
      omega
    have hmr : b - m ≤ 2^d := by
      rw [pow_succ] at hba
      rcases le_total b (a + 2^d) with h | h
      · simp [m, min_eq_left h]
      · dsimp [m]
        rw [min_eq_right h]
        omega
    let L := Q.filter (fun q => J q ≤ m)
    let H := Q.filter (fun q => ¬ J q ≤ m)
    let u (q : ι) : ℂ := if J q ≤ m then 0 else ∑ k ∈ Ioc a m, f q k
    let v (q : ι) : ℂ := if J q ≤ m then (∑ k ∈ Ioc a (J q), f q k)
      else ∑ k ∈ Ioc m (J q), f q k
    have he (q : ι) (hq : q ∈ Q) : (∑ k ∈ Ioc a (J q), f q k) = u q + v q := by
      by_cases h : J q ≤ m
      · simp [u, v, h]
      · simp only [u, v, ite_eq_right h]
        rw [← sum_union (Ioc_disjoint_Ioc_of_le le_rfl), Ioc_union_Ioc_eq_Ioc ham (le_of_not_ge h)]
    have hu :
        (∑ q ∈ Q, ‖u q‖ ^ 2) ≤ C * ((m - a : ℕ) : ℝ) := by
      calc
        _ ≤ ∑ q ∈ Q, ‖∑ k ∈ Ioc a m, f q k‖ ^ 2 := by
          apply sum_le_sum
          intro q _
          dsimp [u]
          split_ifs <;> first | exact le_rfl | simp
        _ ≤ ∑ q ∈ Q₀, ‖∑ k ∈ Ioc a m, f q k‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hQ fun _ _ _ => sq_nonneg _
        _ ≤ _ := hfixed a m ha (hmb.trans hb)
    have hl := ih L ((filter_subset _ _).trans hQ) a m ha (hmb.trans hb) ham hml J (by
      intro q hq
      exact ⟨(hJ q (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
    have hr := ih H ((filter_subset _ _).trans hQ) m b (ha.trans ham) hb hmb hmr J (by
      intro q hq
      exact ⟨le_of_not_ge (mem_filter.mp hq).2, (hJ q (mem_filter.mp hq).1).2⟩)
    have hsub : ((m - a : ℕ) : ℝ) + ((b - m : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) := by
      exact_mod_cast (show m - a + (b - m) = b - a by omega)
    have hv :
        (∑ q ∈ Q, ‖v q‖ ^ 2) ≤ C * ((b - a : ℕ) : ℝ) * ((d : ℝ) + 1)^2 := by
      rw [← sum_filter_add_sum_filter_not (s := Q) (p := fun q => J q ≤ m)]
      change (∑ q ∈ L, _) + (∑ q ∈ H, _) ≤ _
      have hL : (∑ q ∈ L, ‖v q‖ ^ 2) = ∑ q ∈ L, ‖∑ k ∈ Ioc a (J q), f q k‖ ^ 2 :=
        sum_congr rfl fun q hq => by simp [v, (mem_filter.mp hq).2]
      have hH : (∑ q ∈ H, ‖v q‖ ^ 2) = ∑ q ∈ H, ‖∑ k ∈ Ioc m (J q), f q k‖ ^ 2 :=
        sum_congr rfl fun q hq => by simp [v, (mem_filter.mp hq).2]
      rw [hL, hH]
      calc
        _ ≤ C * ((m - a : ℕ) : ℝ) * ((d : ℝ) + 1)^2 +
            C * ((b - m : ℕ) : ℝ) * ((d : ℝ) + 1)^2 := add_le_add hl hr
        _ = _ := by rw [← hsub]; ring
    let D : ℝ := (d : ℝ) + 1
    have hD : 0 < D := by dsimp [D]; positivity
    have hs := sum_le_sum (s := Q)
      (f := fun q => D * ‖∑ k ∈ Ioc a (J q), f q k‖^2)
      (g := fun q => (D + 1) * (D * ‖u q‖^2 + ‖v q‖^2))
      (fun q hq => by rw [he q hq]; exact prefix_split_bound (u q) (v q) hD.le)
    simp_rw [mul_add, sum_add_distrib, ← Finset.mul_sum] at hs
    have hfinal :
        D * (∑ q ∈ Q, ‖∑ k ∈ Ioc a (J q), f q k‖ ^ 2) ≤
          D * (C * ((b - a : ℕ) : ℝ) * (D + 1)^2) := by
      calc
        _ ≤ ((D + 1) * D) * (∑ q ∈ Q, ‖u q‖ ^ 2) +
            (D + 1) * (∑ q ∈ Q, ‖v q‖ ^ 2) := by
          simpa only [mul_assoc] using hs
        _ ≤ ((D + 1) * D) * (C * ((m - a : ℕ) : ℝ)) +
            (D + 1) * (C * ((b - a : ℕ) : ℝ) * D^2) := by
          gcongr
        _ ≤ ((D + 1) * D) * (C * ((b - a : ℕ) : ℝ)) +
            (D + 1) * (C * ((b - a : ℕ) : ℝ) * D^2) := by
          gcongr
        _ = _ := by ring
    simpa only [D, Nat.cast_succ] using (mul_le_mul_iff_of_pos_left hD).mp hfinal

/-- A fixed-interval mean-square estimate also bounds variable prefixes, with
a squared logarithmic loss. -/
theorem liu_prefix_bound {ι : Type*} [DecidableEq ι] (Q : Finset ι)
    (f : ι → ℕ → ℂ) (K : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hfixed : ∀ a b, K ≤ a → b ≤ 2*K →
      (∑ q ∈ Q, ‖∑ k ∈ Ioc a b, f q k‖ ^ 2) ≤ C * ((b - a : ℕ) : ℝ))
    (J : ι → ℕ) (hJ : ∀ q ∈ Q, J q ≤ 2*K) :
    (∑ q ∈ Q, ‖∑ k ∈ Ioc K (J q), f q k‖ ^ 2) ≤
      C * (K : ℝ) * ((Nat.log 2 K : ℝ) + 2)^2 := by
  have hka : K ≤ 2*K := by omega
  have hK : 2*K - K = K := by omega
  have hd : 2*K - K ≤ 2^(Nat.log 2 K + 1) := by
    rw [hK]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K).le
  let J' := fun q => max K (J q)
  have h := prefix_bound_of_pow Q f hC hfixed (Nat.log 2 K + 1) Q Subset.rfl K (2*K)
    le_rfl le_rfl hka hd J' (fun q hq => ⟨le_max_left _ _, max_le hka (hJ q hq)⟩)
  have he (q : ι) : Ioc K (J' q) = Ioc K (J q) := by
    ext k
    simp only [mem_Ioc, J', le_max_iff]
    omega
  simpa only [he, hK, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h

end
end LegendreFloor.Bilinear

end LiuMeanPrefixPart

section LiuMeanSamplingPart

open Finset IwaniecLaborde MeasureTheory intervalIntegral

namespace LegendreFloor.Bilinear
noncomputable section

private theorem integral_eC_mul_bound {w : ℝ} (hw : w ≠ 0) :
    ‖∫ x in (0 : ℝ)..2, eC (w * x)‖ ≤ 1 / |w| := by
  let c : ℂ := 2 * Real.pi * Complex.I * (w : ℂ)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hw)
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => eC (w * x) / c) (eC (w * x)) x := by
    have h := ((hasDerivAt_eC (w * x)).scomp x ((hasDerivAt_id x).const_mul w)).div_const c
    convert h using 1
    simp only [Function.comp_def]
    field_simp [hc]
    dsimp [c]
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((continuous_eC.comp (by fun_prop : Continuous (fun x : ℝ => w * x))).intervalIntegrable _ _),
    ← sub_div, norm_div]
  have hnorm : ‖c‖ = 2 * Real.pi * |w| := by
    simp [c, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hnum : ‖eC (w * 2) - eC (w * 0)‖ ≤ 2 := by
    simpa only [norm_eC, one_add_one_eq_two] using norm_sub_le (eC (w * 2)) (eC (w * 0))
  rw [hnorm]
  apply (div_le_div_of_nonneg_right hnum (by positivity)).trans
  apply (div_le_div_iff₀ (by positivity) (abs_pos.mpr hw)).2
  have hπ := Real.one_le_pi_div_two
  nlinarith [abs_nonneg w]

theorem liu_harmonic_Ioc (K : ℕ) :
    (∑ d ∈ Ioc 0 K, (1 / (d : ℝ))) ≤ 1 + Real.log K := by
  convert harmonic_le_one_add_log K using 1
  unfold harmonic
  push_cast
  refine sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [mem_Ioc, mem_range] at *
    omega
  · intro a ha b hb hab
    simp only [mem_Ioc] at ha hb
    omega
  · intro i hi
    simp only [mem_range] at hi
    exact ⟨i + 1, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro d hd
    have he : d - 1 + 1 = d := by have := (mem_Ioc.mp hd).1; omega
    have heR : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast he
    simp only [one_div, heR]

private theorem harmonic_row (K : ℕ) (S : Finset ℕ) (hS : S ⊆ Ioc K (2*K))
    (j : ℕ) (hj : j ∈ S) :
    (∑ k ∈ S.erase j, 1 / |(j : ℝ) - k|) ≤ 2 * (1 + Real.log K) := by
  classical
  have hjK := mem_Ioc.mp (hS hj)
  let D : ℕ → ℝ := fun d => 1 / (d : ℝ)
  have hsub {P : ℕ → Prop} [DecidablePred P] (f : ℕ → ℕ)
      (hi : Set.InjOn f ((S.erase j).filter P : Set ℕ))
      (hmem : ((S.erase j).filter P).image f ⊆ Ioc 0 K) :
      (∑ k ∈ (S.erase j).filter P, D (f k)) ≤ ∑ d ∈ Ioc 0 K, D d := by
    rw [← sum_image hi]
    exact sum_le_sum_of_subset_of_nonneg hmem (fun _ _ _ => by dsimp [D]; positivity)
  have hleft := hsub (P := fun k => k < j) (fun k => j - k) (by
      intro k hk l hl hkl
      simp only [mem_coe, mem_filter] at hk hl
      dsimp only at hkl
      omega) (by
      intro d hd
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hd
      have hkK := mem_Ioc.mp (hS (mem_of_mem_erase (mem_filter.mp hk).1))
      have hkj := (mem_filter.mp hk).2
      exact mem_Ioc.mpr ⟨by omega, by omega⟩)
  have hright := hsub (P := fun k => ¬ k < j) (fun k => k - j) (by
      intro k hk l hl hkl
      simp only [mem_coe, mem_filter] at hk hl
      dsimp only at hkl
      omega) (by
      intro d hd
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hd
      have hkK := mem_Ioc.mp (hS (mem_of_mem_erase (mem_filter.mp hk).1))
      have hkj := (mem_filter.mp hk).2
      have hne := ne_of_mem_erase (mem_filter.mp hk).1
      exact mem_Ioc.mpr ⟨by omega, by omega⟩)
  rw [← sum_filter_add_sum_filter_not (s := S.erase j) (p := fun k => k < j)]
  have he₁ : (∑ k ∈ (S.erase j).filter (fun k => k < j), 1 / |(j : ℝ) - k|) =
      ∑ k ∈ (S.erase j).filter (fun k => k < j), D (j - k) := by
    apply sum_congr rfl
    intro k hk
    have hkj := (mem_filter.mp hk).2.le
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hkj))]
    simp [D, Nat.cast_sub hkj]
  have he₂ : (∑ k ∈ (S.erase j).filter (fun k => ¬ k < j), 1 / |(j : ℝ) - k|) =
      ∑ k ∈ (S.erase j).filter (fun k => ¬ k < j), D (k - j) := by
    apply sum_congr rfl
    intro k hk
    have hjk := Nat.le_of_not_gt (mem_filter.mp hk).2
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hjk)), neg_sub]
    simp [D, Nat.cast_sub hjk]
  rw [he₁, he₂]
  have hh := liu_harmonic_Ioc K
  change ∑ d ∈ Ioc 0 K, D d ≤ _ at hh
  linarith only [hleft, hright, hh]

private def exponentialPolynomial (S : Finset ℕ) (l : ℕ → ℝ) (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ S, a j * eC (l j * x)

private theorem exponentialPolynomial_continuous (S : Finset ℕ) (l : ℕ → ℝ) (a : ℕ → ℂ) :
    Continuous (exponentialPolynomial S l a) := by
  unfold exponentialPolynomial
  exact continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_eC.comp (by fun_prop))

private def exponentialPolynomialDeriv (S : Finset ℕ) (l : ℕ → ℝ) (a : ℕ → ℂ) :=
  exponentialPolynomial S l (fun j => a j * (2 * Real.pi * Complex.I * (l j : ℂ)))

private theorem hasDerivAt_exponentialPolynomial (S : Finset ℕ) (l : ℕ → ℝ) (a : ℕ → ℂ) (x : ℝ) :
    HasDerivAt (exponentialPolynomial S l a) (exponentialPolynomialDeriv S l a x) x := by
  unfold exponentialPolynomialDeriv exponentialPolynomial
  apply HasDerivAt.fun_sum
  intro j hj
  have h := ((hasDerivAt_eC (l j * x)).scomp x ((hasDerivAt_id x).const_mul (l j))).const_mul (a j)
  convert h using 1
  · rfl
  · change _ = a j * ((↑(l j * 1) : ℂ) * (2 * Real.pi * Complex.I * eC (l j * x)))
    push_cast
    ring

private theorem exponentialPolynomial_integral (K : ℕ) (S : Finset ℕ) (hS : S ⊆ Ioc K (2*K))
    (l : ℕ → ℝ) (a : ℕ → ℂ) {A gap : ℝ} (hA : 0 ≤ A) (hgap : 0 < gap)
    (ha : ∀ j ∈ S, ‖a j‖ ≤ A)
    (hl : ∀ j ∈ S, ∀ k ∈ S, gap * |(j : ℝ) - k| ≤ |l j - l k|) :
    (∫ x in (0 : ℝ)..2, ‖exponentialPolynomial S l a x‖ ^ 2) ≤
      (S.card : ℝ) * A^2 * (2 + 2 * (1 + Real.log K) / gap) := by
  classical
  let f (j k : ℕ) (x : ℝ) : ℂ := a j * starRingEnd ℂ (a k) * eC ((l j - l k) * x)
  have hf (j k : ℕ) : Continuous (f j k) :=
    continuous_const.mul (continuous_eC.comp (by fun_prop))
  have hnorm (x : ℝ) : ‖exponentialPolynomial S l a x‖ ^ 2 = (∑ j ∈ S, ∑ k ∈ S, f j k x).re := by
    unfold exponentialPolynomial
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj, map_sum, sum_mul]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    simp only [map_mul, conj_eC, f]
    have he := eC_add (l j * x) (-(l k * x))
    rw [show l j * x + -(l k * x) = (l j - l k) * x by ring] at he
    rw [he]
    ring
  rw [show (fun x => ‖exponentialPolynomial S l a x‖ ^ 2) = fun x =>
    (∑ j ∈ S, ∑ k ∈ S, f j k x).re from funext hnorm]
  change (∫ x in (0 : ℝ)..2, RCLike.re (∑ j ∈ S, ∑ k ∈ S, f j k x)) ≤ _
  rw [intervalIntegral.intervalIntegral_re
    ((continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => hf j k).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum
      (fun j _ => (continuous_finsetSum _ fun k _ => hf j k).intervalIntegrable _ _)]
  change (∑ j ∈ S, ∫ x in (0 : ℝ)..2, ∑ k ∈ S, f j k x).re ≤ _
  simp only [Complex.re_sum]
  have hrow (j : ℕ) (hj : j ∈ S) :
      (∫ x in (0 : ℝ)..2, ∑ k ∈ S, f j k x).re ≤ A^2 * (2 + 2 * (1 + Real.log K) / gap) := by
    rw [intervalIntegral.integral_finsetSum (fun k _ => (hf j k).intervalIntegrable _ _), Complex.re_sum,
      ← sum_erase_add _ _ hj]
    have hintegral (k : ℕ) : (∫ x in (0 : ℝ)..2, f j k x) =
        a j * starRingEnd ℂ (a k) * ∫ x in (0 : ℝ)..2, eC ((l j - l k) * x) := by
      exact intervalIntegral.integral_const_mul _ _
    have hdiag : (∫ x in (0 : ℝ)..2, f j j x).re ≤ A^2 * 2 := by
      rw [hintegral]
      simp only [sub_self, zero_mul, eC_zero, intervalIntegral.integral_const, sub_zero]
      have htwo : (2 : ℝ) • (1 : ℂ) = (2 : ℂ) := by
        change (↑(2 : ℝ) : ℂ) * 1 = 2
        simp
      rw [htwo]
      rw [Complex.mul_conj]
      norm_num [Complex.mul_re, Complex.normSq_eq_norm_sq]
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
      exact pow_le_pow_left₀ (norm_nonneg _) (ha j hj) 2
    have hother : (∑ k ∈ S.erase j, (∫ x in (0 : ℝ)..2, f j k x).re) ≤
        (A^2 / gap) * (2 * (1 + Real.log K)) := by
      calc
        _ ≤ ∑ k ∈ S.erase j, (A^2 / gap) * (1 / |(j : ℝ) - k|) := by
          apply sum_le_sum
          intro k hk
          have hkS := mem_of_mem_erase hk
          have hn : (j : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (ne_of_mem_erase hk).symm)
          have hd : 0 < gap * |(j : ℝ) - k| := mul_pos hgap (abs_pos.mpr hn)
          have hlam : l j - l k ≠ 0 := abs_pos.mp (hd.trans_le (hl j hj k hkS))
          have ha' : ‖a j‖ * ‖a k‖ ≤ A^2 := by
            simpa only [pow_two] using mul_le_mul (ha j hj) (ha k hkS) (norm_nonneg _) hA
          rw [hintegral]
          apply (Complex.re_le_norm _).trans
          rw [norm_mul, norm_mul, Complex.norm_conj]
          calc
            _ ≤ A^2 * (1 / |l j - l k|) :=
              mul_le_mul ha' (integral_eC_mul_bound hlam) (norm_nonneg _) (sq_nonneg _)
            _ ≤ A^2 * (1 / (gap * |(j : ℝ) - k|)) := by
              exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hd (hl j hj k hkS)) (sq_nonneg _)
            _ = _ := by ring
        _ = (A^2 / gap) * ∑ k ∈ S.erase j, 1 / |(j : ℝ) - k| := by rw [mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_row K S hS j hj) (by positivity)
    calc
      _ ≤ (A^2 / gap) * (2 * (1 + Real.log K)) + A^2 * 2 := add_le_add hother hdiag
      _ = _ := by ring
  calc
    _ ≤ ∑ _j ∈ S, A^2 * (2 + 2 * (1 + Real.log K) / gap) := sum_le_sum hrow
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

private theorem integral_sq_le_length_mul (g : ℝ → ℝ) (hg : Continuous g) {a b : ℝ} (hab : a < b) :
    (∫ x in a..b, g x)^2 ≤ (b - a) * ∫ x in a..b, g x ^ 2 := by
  let m := (∫ x in a..b, g x) / (b - a)
  have h := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab.le (fun x => sq_nonneg (g x - m))
  simp_rw [sub_sq] at h
  have h₁ : IntervalIntegrable (fun x => g x ^ 2) volume a b := (hg.pow 2).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun x => 2 * g x * m) volume a b :=
    ((continuous_const.mul hg).mul continuous_const).intervalIntegrable _ _
  have he : (fun x => (2 : ℝ) * g x * m) = fun x => (2 * m) * g x := by ext; ring
  rw [intervalIntegral.integral_add (h₁.sub h₂) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_sub h₁ h₂, he,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h
  have hm : m * (b - a) = ∫ x in a..b, g x := by dsimp [m]; field_simp [sub_ne_zero.mpr hab.ne']
  have h' := mul_nonneg h (sub_nonneg.mpr hab.le)
  nlinarith only [h', hm, congrArg (fun x : ℝ => m * x) hm]

private theorem sample_interval (F G : ℝ → ℂ) (hG : Continuous G)
    (hFG : ∀ x, HasDerivAt F (G x) x) (v : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    δ * ‖F v‖^2 ≤
      2 * (∫ x in v..(v + δ), ‖F x‖^2) +
        2 * δ^2 * (∫ x in v..(v + δ), ‖G x‖^2) := by
  have hv : v < v + δ := by linarith
  let T := ∫ x in v..(v + δ), ‖G x‖
  have hT : 0 ≤ T := intervalIntegral.integral_nonneg_of_forall hv.le (fun _ => norm_nonneg _)
  have hT₂ := integral_sq_le_length_mul (fun x => ‖G x‖) hG.norm hv
  rw [show v + δ - v = δ by ring] at hT₂
  change T ^ 2 ≤ _ at hT₂
  have hp (x : ℝ) (hx : x ∈ Set.Icc v (v + δ)) :
      ‖F v‖^2 ≤ 2 * ‖F x‖^2 + 2 * T^2 := by
    have hcalc : (∫ u in v..x, G u) = F x - F v :=
      integral_eq_sub_of_hasDerivAt (fun u _ => hFG u) (hG.intervalIntegrable _ _)
    have hN : ‖F x - F v‖ ≤ T := by
      rw [← hcalc]
      exact (intervalIntegral.norm_integral_le_integral_norm hx.1).trans
        (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
          (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) (hG.norm.intervalIntegrable _ _))
    have hu : ‖F v‖ ≤ ‖F x‖ + T := by
      calc
        _ = ‖F x - (F x - F v)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖F x‖ + ‖F x - F v‖ := norm_sub_le _ _
        _ ≤ _ := by gcongr
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2, sq_nonneg (‖F x‖ - T)]
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun x => (hFG x).continuousAt
  have h₂ : (∫ x in v..(v + δ), ‖F v‖^2) ≤
      ∫ x in v..(v + δ), 2 * ‖F x‖^2 + 2 * T^2 := by
    apply intervalIntegral.integral_mono_on hv.le (continuous_const.intervalIntegrable _ _)
      (((continuous_const.mul (hF.norm.pow 2)).add continuous_const).intervalIntegrable _ _)
    exact hp
  have hI : IntervalIntegrable (fun x => 2 * ‖F x‖^2) volume v (v + δ) :=
    (continuous_const.mul (hF.norm.pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hI (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul, show v + δ - v = δ by ring] at h₂
  nlinarith only [h₂, mul_le_mul_of_nonneg_left hT₂ hδ.le]

private theorem sum_disjoint_integrals {ι : Type*} (Q : Finset ι) (v : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hv : ∀ q ∈ Q, 0 ≤ v q ∧ v q + δ ≤ 2)
    (hsep : ∀ q ∈ Q, ∀ p ∈ Q, q ≠ p → δ ≤ |v q - v p|)
    (f : ℝ → ℝ) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    (∑ q ∈ Q, ∫ x in v q..(v q + δ), f x) ≤ ∫ x in (0 : ℝ)..2, f x := by
  let S (q : ι) := Set.Ioc (v q) (v q + δ)
  have hsub (q : ι) (hq : q ∈ Q) : S q ⊆ Set.Ioc 0 2 :=
    Set.Ioc_subset_Ioc (hv q hq).1 (hv q hq).2
  have hi : IntegrableOn f (Set.Ioc 0 2) := (hf.intervalIntegrable 0 2).1
  have hd : Set.Pairwise (Q : Set ι) (Function.onFun Disjoint S) := by
    intro q hq p hp hne
    apply Set.disjoint_left.mpr
    intro x hx hx'
    have hx₁ := Set.mem_Ioc.mp hx
    have hx₂ := Set.mem_Ioc.mp hx'
    rcases abs_choice (v q - v p) with h | h
    · have h' := hsep q hq p hp hne
      rw [h] at h'
      linarith only [hx₁.1, hx₂.2, h']
    · have h' := hsep q hq p hp hne
      rw [h] at h'
      linarith only [hx₂.1, hx₁.2, h']
  have hEq (q : ι) : (∫ x in v q..(v q + δ), f x) = ∫ x in S q, f x :=
    intervalIntegral.integral_of_le (by linarith)
  simp_rw [hEq, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  change (∑ q ∈ Q, ∫ x in S q, f x) ≤ _
  rw [← integral_biUnion_finset Q (fun _ _ => measurableSet_Ioc) hd
    (fun q hq => hi.mono_set (hsub q hq))]
  exact setIntegral_mono_set hi (Filter.Eventually.of_forall hn)
    ((Set.iUnion₂_subset hsub).eventuallySubset)

private theorem sample_polynomial {ι : Type*} (Q : Finset ι) (v : ι → ℝ)
    {δ B : ℝ} (hδ : 0 < δ) (hB : 0 < B) (hδB : δ * B ≤ 1)
    (hv : ∀ q ∈ Q, 0 ≤ v q ∧ v q + δ ≤ 2)
    (hsep : ∀ q ∈ Q, ∀ p ∈ Q, q ≠ p → δ ≤ |v q - v p|)
    (K : ℕ) (S : Finset ℕ) (hS : S ⊆ Ioc K (2*K)) (l : ℕ → ℝ) (a : ℕ → ℂ)
    {gap : ℝ} (hgap : 0 < gap) (ha : ∀ j ∈ S, ‖a j‖ ≤ 1)
    (hl : ∀ j ∈ S, ∀ k ∈ S, gap * |(j : ℝ) - k| ≤ |l j - l k|)
    (hmag : ∀ j ∈ S, 2 * Real.pi * |l j| ≤ B) :
    (∑ q ∈ Q, ‖exponentialPolynomial S l a (v q)‖ ^ 2) ≤
      (4 / δ) * (S.card : ℝ) * (2 + 2 * (1 + Real.log K) / gap) := by
  let F := exponentialPolynomial S l a
  let G := exponentialPolynomialDeriv S l a
  let P := (S.card : ℝ) * (2 + 2 * (1 + Real.log (K : ℝ)) / gap)
  have hF : Continuous F := exponentialPolynomial_continuous _ _ _
  have hG : Continuous G := exponentialPolynomial_continuous _ _ _
  have hP : 0 ≤ P := by
    have := Real.log_natCast_nonneg K
    dsimp [P]
    positivity
  have hIF : (∫ x in (0 : ℝ)..2, ‖F x‖ ^ 2) ≤ P := by
    simpa [F, P, mul_assoc] using exponentialPolynomial_integral K S hS l a zero_le_one hgap ha hl
  have hIG : (∫ x in (0 : ℝ)..2, ‖G x‖ ^ 2) ≤ B^2 * P := by
    have h := exponentialPolynomial_integral K S hS l
      (fun j => a j * (2 * Real.pi * Complex.I * (l j : ℂ))) hB.le hgap (by
        intro j hj
        rw [norm_mul]
        have hn : ‖(2 * Real.pi * Complex.I * (l j : ℂ))‖ = 2 * Real.pi * |l j| := by
          simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        exact mul_le_of_le_one_left (norm_nonneg _) (ha j hj) |>.trans (hn ▸ hmag j hj)) hl
    change (∫ x in (0 : ℝ)..2, ‖G x‖ ^ 2) ≤ _
    change (∫ x in (0 : ℝ)..2, ‖G x‖ ^ 2) ≤ _ at h
    exact h.trans (le_of_eq (by dsimp [P]; ring))
  have hsum := sum_le_sum (s := Q) (fun q _ =>
    sample_interval F G hG (hasDerivAt_exponentialPolynomial S l a) (v q) hδ)
  simp_rw [sum_add_distrib, ← Finset.mul_sum] at hsum
  have hsumF := sum_disjoint_integrals Q v hδ hv hsep (fun x => ‖F x‖ ^ 2) (hF.norm.pow 2)
    (fun _ => sq_nonneg _)
  have hsumG := sum_disjoint_integrals Q v hδ hv hsep (fun x => ‖G x‖ ^ 2) (hG.norm.pow 2)
    (fun _ => sq_nonneg _)
  rw [show 4 / δ * (S.card : ℝ) * (2 + 2 * (1 + Real.log K) / gap) = 4 * P / δ by
    dsimp [P]; ring]
  apply (le_div_iff₀ hδ).mpr
  have hδB₂ : δ ^ 2 * B ^ 2 ≤ 1 := by
    simpa [mul_pow] using pow_le_pow_left₀ (mul_nonneg hδ.le hB.le) hδB 2
  calc
    _ = δ * ∑ q ∈ Q, ‖F (v q)‖ ^ 2 := by ring
    _ ≤ _ := hsum
    _ ≤ 2 * P + 2 * δ^2 * (B^2 * P) := by
      gcongr
      exacts [hsumF.trans hIF, hsumG.trans hIG]
    _ ≤ 4 * P := by nlinarith only [mul_le_mul_of_nonneg_right hδB₂ hP]

/-- A local mean-square inequality for separated samples and separated frequencies. -/
theorem liu_sample_bound {ι : Type*} (Q : Finset ι) (v : ι → ℝ)
    {D B : ℝ} (hD : 1 ≤ D) (hB : 0 < B) (hv : ∀ q ∈ Q, 0 ≤ v q ∧ v q ≤ 1)
    (hsep : ∀ q ∈ Q, ∀ p ∈ Q, q ≠ p → 1 / D ≤ |v q - v p|)
    (K : ℕ) (S : Finset ℕ) (hS : S ⊆ Ioc K (2*K)) (l : ℕ → ℝ) (a : ℕ → ℂ)
    {gap : ℝ} (hgap : 0 < gap) (ha : ∀ j ∈ S, ‖a j‖ ≤ 1)
    (hl : ∀ j ∈ S, ∀ k ∈ S, gap * |(j : ℝ) - k| ≤ |l j - l k|)
    (hmag : ∀ j ∈ S, 2 * Real.pi * |l j| ≤ B) :
    (∑ q ∈ Q, ‖∑ j ∈ S, a j * eC (l j * v q)‖ ^ 2) ≤
      4 * (D + B) * (S.card : ℝ) * (2 + 2 * (1 + Real.log K) / gap) := by
  have hD0 : 0 < D := by linarith
  let δ := 1 / (D + B)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδD : δ ≤ 1 / D := one_div_le_one_div_of_le hD0 (by linarith)
  have hδB : δ * B ≤ 1 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  have hδ₁ : δ ≤ 1 := hδD.trans (div_le_one hD0 |>.mpr hD)
  have h := sample_polynomial Q v hδ hB hδB (fun q hq => ⟨(hv q hq).1, by linarith [(hv q hq).2]⟩)
    (fun q hq p hp hne => hδD.trans (hsep q hq p hp hne))
    K S hS l a hgap ha hl hmag
  dsimp [exponentialPolynomial, δ] at h
  have hB0 : D + B ≠ 0 := by positivity
  convert h using 1
  field_simp [hB0]

end
end LegendreFloor.Bilinear

end LiuMeanSamplingPart

section LiuMeanPart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear
noncomputable section

private def frequencyError (U K x : ℝ) : ℝ :=
  x / (U*K) + 1/K + 1/U + 1/x

private def meanLog (N K : ℕ) : ℝ := 1 + Real.log (2 * (K : ℝ) + 2 * (N : ℝ))

private def meanConstant : ℝ := 512 * (16 + 2*Real.pi) * (2 + 1 / Real.log 2)^2

private theorem meanConstant_pos : 0 < meanConstant := by
  have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  unfold meanConstant
  positivity

private theorem one_le_meanLog {N K : ℕ} (hK : 0 < K) : 1 ≤ meanLog N K := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hL := Real.log_nonneg (show 1 ≤ 2 * (K : ℝ) + 2 * (N : ℝ) by linarith only [hK', (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))])
  unfold meanLog
  linarith

private theorem one_add_log_le_meanLog (N : ℕ) {K : ℕ} (hK : 0 < K) :
    1 + Real.log (K : ℝ) ≤ meanLog N K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  unfold meanLog
  gcongr
  linarith only [hK', (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))]

private theorem natLog_le_meanLog (N : ℕ) {K : ℕ} (hK : 0 < K) :
    (Nat.log 2 K : ℝ) + 2 ≤ (2 + 1 / Real.log 2) * meanLog N K := by
  have hℓ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL := one_le_meanLog (N := N) hK
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hpow : (2 : ℝ)^Nat.log 2 K ≤ K := by exact_mod_cast Nat.pow_log_le_self 2 hK.ne'
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hreal : (Nat.log 2 K : ℝ) ≤ meanLog N K / Real.log 2 := by
    apply (le_div_iff₀ hℓ).mpr
    linarith only [hlog, one_add_log_le_meanLog N hK]
  calc
    _ ≤ meanLog N K / Real.log 2 + 2 * meanLog N K := by linarith only [hreal, hL]
    _ = _ := by ring

private def shiftSum (N K : ℕ) (t : ℝ) (J : ℕ → ℕ) (r q : ℕ) : ℂ :=
  ∑ k ∈ Ioc K (J q - r), eC (liuShiftFrequency t r k * liuSample N q)

private theorem shift_mean_square (N K r : ℕ) (t : ℝ) (J : ℕ → ℕ)
    (hN : 0 < N) (hr : 0 < r) (hrK : r ≤ K) (ht : 0 < t) (hJ : ∀ q, J q ≤ 2*K) :
    let Y := t / Real.sqrt K
    (∑ q ∈ Ioc (N^2) (4*N^2), ‖shiftSum N K t J r q‖ ^ 2) ≤
      meanConstant * (N : ℝ)^2 * (K : ℝ)^2 * meanLog N K ^ 3 *
        frequencyError ((N : ℝ)^2) K (Y * r) := by
  intro Y
  let U := (N : ℝ)^2
  let Z := Y * (r : ℝ)
  let Q := Ioc (N^2) (4*N^2)
  let D := 16 * U
  let B := 2 * Real.pi * Z
  let g := Z / (64 * (K : ℝ))
  let M := 4 * (D+B) * (2 + 2 * (1 + Real.log K) / g)
  let L := meanLog N K
  have hK : 0 < K := hr.trans_le hrK
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hU : 0 < U := by dsimp [U]; positivity
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hZ : 0 < Z := by dsimp [Z, Y]; positivity
  have hD : 1 ≤ D := by
    dsimp [D, U]
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hN' 2]
  have hB : 0 < B := by dsimp [B]; positivity
  have hg : 0 < g := by dsimp [g]; positivity
  have hL : 1 ≤ L := one_le_meanLog hK
  have hlog₀ : 0 ≤ Real.log (K : ℝ) := Real.log_natCast_nonneg K
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hfixed (a b : ℕ) (ha : K ≤ a) (hb : b ≤ 2*K) :
      (∑ q ∈ Q, ‖∑ k ∈ Ioc a b, eC (liuShiftFrequency t r k * liuSample N q)‖ ^ 2) ≤
        M * ((b - a : ℕ) : ℝ) := by
    have hS : Ioc a b ⊆ Ioc K (2*K) := Ioc_subset_Ioc ha hb
    have h := liu_sample_bound Q (liuSample N) hD hB (liuSample_range N)
      (fun q hq p hp hne => liuSample_gap N hN q p hq hp hne)
      K (Ioc a b) hS (liuShiftFrequency t r) (fun _ => 1) hg (by simp)
      (fun j hj k hk => liuShiftFrequency_gap K r j k hK hr hrK ht (hS hj) (hS hk))
      (fun j hj => by
        dsimp [B, Z, Y]
        gcongr
        exact liuShiftFrequency_bound K r j hK ht (hS hj))
    simpa only [one_mul, Nat.card_Ioc, M, mul_right_comm (4 * (D + B))] using h
  have hpre := liu_prefix_bound Q (fun q k => eC (liuShiftFrequency t r k * liuSample N q))
    K hM hfixed (fun q => J q - r) (fun q _ => (Nat.sub_le _ _).trans (hJ q))
  change (∑ q ∈ Q, ‖shiftSum N K t J r q‖ ^ 2) ≤
    meanConstant * U * (K : ℝ)^2 * L^3 * frequencyError U K Z
  apply hpre.trans
  have hDadd : D + B ≤ (16 + 2*Real.pi) * (U + Z) := by
    dsimp [D, B]
    nlinarith only [mul_nonneg Real.pi_pos.le hU.le, hZ.le]
  have hfactor : 2 + 2 * (1 + Real.log K) / g ≤ 128 * L * (1 + (K : ℝ) / Z) := by
    calc
      _ = 2 + 128 * (1 + Real.log K) * ((K : ℝ) / Z) := by dsimp [g]; field_simp [hK'.ne', hZ.ne']; ring
      _ ≤ 128 * L + 128 * L * ((K : ℝ) / Z) := by
        apply add_le_add
        · linarith only [hL]
        · gcongr
          exact one_add_log_le_meanLog N hK
      _ = _ := by ring
  have hlog := natLog_le_meanLog N hK
  have hlogPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrewrite : (U + Z) * (K : ℝ) * (1 + (K : ℝ) / Z) =
      U * (K : ℝ)^2 * frequencyError U K Z := by
    unfold frequencyError
    field_simp [hU.ne', hK'.ne', hZ.ne']
    ring
  calc
    _ = 4 * (D+B) * (2 + 2 * (1 + Real.log K) / g) * (K : ℝ) * ((Nat.log 2 K : ℝ) + 2)^2 := rfl
    _ ≤ 4 * ((16 + 2*Real.pi) * (U + Z)) * (128 * L * (1 + (K : ℝ) / Z)) *
        (K : ℝ) * ((2 + 1 / Real.log 2) * L)^2 := by
      have hL' : 0 ≤ L := by linarith only [hL]
      gcongr
    _ = meanConstant * L^3 * ((U + Z) * (K : ℝ) * (1 + (K : ℝ) / Z)) := by unfold meanConstant; ring
    _ = _ := by rw [hrewrite]; ring

private theorem error_sum (N K R : ℕ) {U Y : ℝ} (hU : 0 < U) (hY : 0 < Y)
    (hR : 0 < R) (hRK : R ≤ K) :
    (∑ r ∈ Ioc 0 R, frequencyError U K (Y * r)) ≤
      (R : ℝ) * meanLog N K * frequencyError U K (Y * R) := by
  let P := (Y * (R : ℝ)) / (U*(K : ℝ)) + 1/(K : ℝ) + 1/U
  let L := meanLog N K
  have hK : 0 < K := hR.trans_le hRK
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hL : 1 ≤ L := one_le_meanLog hK
  have hlog : 1 + Real.log (R : ℝ) ≤ L := by
    apply le_trans _ (one_add_log_le_meanLog N hK)
    gcongr
  have hpoint (r : ℕ) (hr : r ∈ Ioc 0 R) :
      frequencyError U K (Y * r) ≤ P + (1/Y) * (1 / (r : ℝ)) := by
    unfold frequencyError P
    rw [one_div_mul_one_div]
    gcongr
    exact_mod_cast (mem_Ioc.mp hr).2
  calc
    _ ≤ ∑ r ∈ Ioc 0 R, (P + (1/Y) * (1 / (r : ℝ))) := sum_le_sum hpoint
    _ = (R : ℝ) * P + (1/Y) * ∑ r ∈ Ioc 0 R, 1 / (r : ℝ) := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
    _ ≤ (R : ℝ) * (L * P) + (1/Y) * L := by
      apply add_le_add
      · gcongr
        exact le_mul_of_one_le_left hP hL
      · gcongr
        exact (liu_harmonic_Ioc R).trans hlog
    _ = _ := by dsimp [L, P, frequencyError]; field_simp [hR'.ne', hY.ne']

private theorem weyl_norm_bound (N K R q : ℕ) (t : ℝ) (α : ℕ → ℝ) (J : ℕ → ℕ)
    (hR : 1 ≤ R) (hRK : R ≤ K) (hJ : J q ≤ 2*K) :
    ‖∑ k ∈ Ioc K (J q), eC (t * liuSample N q * Real.sqrt k - α q * k)‖^2 ≤
      2 * (K : ℝ)^2 / (R : ℝ) +
        (4 * (K : ℝ) / (R : ℝ)) * ∑ r ∈ Ioc 0 R, ‖shiftSum N K t J r q‖ := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  by_cases hKJ : K ≤ J q
  · let f (k : ℕ) := t * liuSample N q * Real.sqrt k - α q * k
    have hd (r k : ℕ) : f (k+r) - f k = liuShiftFrequency t r k * liuSample N q - α q * (r : ℝ) := by
      simp only [f, liuShiftFrequency, Nat.cast_add]
      ring
    have he (r : ℕ) : ‖∑ k ∈ Ioc K (J q - r), eC (f (k+r) - f k)‖ =
        ‖shiftSum N K t J r q‖ := by
      simp_rw [hd, sub_eq_add_neg, eC_add, ← sum_mul, norm_mul, norm_eC, mul_one]
      rfl
    have h := weyl_diff f K (J q) R hKJ hR
    simp only [he] at h
    have hlen : ((J q - K : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show J q - K ≤ K by omega)
    have hRK' : (R : ℝ) ≤ K := by exact_mod_cast hRK
    have hrsub : Ioc 0 (R - 1) ⊆ Ioc 0 R := Ioc_subset_Ioc le_rfl (Nat.sub_le _ _)
    have hsum : (∑ r ∈ Ioc 0 (R - 1), ‖shiftSum N K t J r q‖) ≤
        ∑ r ∈ Ioc 0 R, ‖shiftSum N K t J r q‖ :=
      sum_le_sum_of_subset_of_nonneg hrsub (fun _ _ _ => norm_nonneg _)
    calc
      _ ≤ _ := h
      _ ≤ (2 * (K : ℝ) / (R : ℝ)) * ((K : ℝ) + 2 * ∑ r ∈ Ioc 0 R, ‖shiftSum N K t J r q‖) := by
        gcongr
        linarith only [hlen, hRK']
      _ = _ := by ring
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hKJ), sum_empty, norm_zero, zero_pow (by decide)]
    positivity

/-- The averaged square-root sum estimate with arbitrary linear twists and right endpoints. -/
theorem liu_sqrt_mean : LiuSqrtMean := by
  let C := meanConstant
  let D := Real.sqrt (3*C)
  let F := 18 + 12*D
  have hC : 0 < C := meanConstant_pos
  have hD : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hD₂ : D^2 = 3*C := Real.sq_sqrt (by positivity)
  have hF : 0 < F := by dsimp [F]; positivity
  refine ⟨Real.sqrt F, Real.sqrt_pos.mpr hF, ?_⟩
  intro N K R t α J hN hR hRK ht hJ Y
  let U := (N : ℝ)^2
  let Q := Ioc (N^2) (4*N^2)
  let T := Ioc 0 R
  let L := meanLog N K
  let E := frequencyError U K (Y * R)
  have hK : 0 < K := (show 0 < R from hR).trans_le hRK
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hU : 0 < U := by dsimp [U]; positivity
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hL : 1 ≤ L := one_le_meanLog hK
  have hL₀ : 0 ≤ L := by linarith only [hL]
  have hE : 0 ≤ E := by dsimp [E, frequencyError]; positivity
  have hQc : (Q.card : ℝ) = 3*U := by
    dsimp [Q, U]
    rw [Nat.card_Ioc, show 4 * N^2 - N^2 = 3 * N^2 by omega]
    push_cast
    norm_num
  have hTc : (T.card : ℝ) = R := by simp [T]
  let B := ∑ r ∈ T, ∑ q ∈ Q, ‖shiftSum N K t J r q‖
  have hSq : (∑ r ∈ T, ∑ q ∈ Q, ‖shiftSum N K t J r q‖^2) ≤
      C * U * (K : ℝ)^2 * L^4 * (R : ℝ) * E := by
    have hM (r : ℕ) (hr : r ∈ T) :
        (∑ q ∈ Q, ‖shiftSum N K t J r q‖ ^ 2) ≤
          C * U * (K : ℝ)^2 * L^3 * frequencyError U K (Y * r) :=
      shift_mean_square N K r t J hN (mem_Ioc.mp hr).1 ((mem_Ioc.mp hr).2.trans hRK) ht hJ
    calc
      _ ≤ ∑ r ∈ T, C * U * (K : ℝ)^2 * L^3 * frequencyError U K (Y * r) := sum_le_sum hM
      _ = C * U * (K : ℝ)^2 * L^3 * ∑ r ∈ T, frequencyError U K (Y * r) := by rw [mul_sum]
      _ ≤ C * U * (K : ℝ)^2 * L^3 * ((R : ℝ) * L * E) := by
        gcongr
        exact error_sum N K R hU hY hR hRK
      _ = _ := by ring
  have hB₂ : B^2 ≤ (D * U * (K : ℝ) * L^2 * (R : ℝ) * Real.sqrt E)^2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := T ×ˢ Q)
      (f := fun rq : ℕ × ℕ => ‖shiftSum N K t J rq.1 rq.2‖)
    rw [sum_product, sum_product, card_product, Nat.cast_mul, hTc, hQc] at hcs
    calc
      _ ≤ ((R : ℝ) * (3*U)) * ∑ r ∈ T, ∑ q ∈ Q, ‖shiftSum N K t J r q‖^2 := hcs
      _ ≤ ((R : ℝ) * (3*U)) * (C * U * (K : ℝ)^2 * L^4 * (R : ℝ) * E) := by gcongr
      _ = _ := by
        simp only [mul_pow, hD₂, Real.sq_sqrt hE]
        ring
  have hB : B ≤ D * U * (K : ℝ) * L^2 * (R : ℝ) * Real.sqrt E :=
    (sq_le_sq₀ (by dsimp [B]; positivity) (by positivity)).mp hB₂
  let A (q : ℕ) := ‖∑ k ∈ Ioc K (J q), eC (t * liuSample N q * Real.sqrt k - α q * k)‖
  have hA₂ : (∑ q ∈ Q, A q^2) ≤
      3*U * (2 * (K : ℝ)^2 / (R : ℝ)) + (4 * (K : ℝ) / (R : ℝ)) * B := by
    have h := sum_le_sum (s := Q) (fun q _ => weyl_norm_bound N K R q t α J hR hRK (hJ q))
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, hQc, ← mul_sum, sum_comm (s := Q)] at h
    exact h
  have hcs := sq_sum_le_card_mul_sum_sq (s := Q) (f := A)
  rw [hQc] at hcs
  have hL₂ : 1 ≤ L^2 := one_le_pow₀ hL
  have hL₄ : L^2 ≤ L^4 := by
    calc
      _ ≤ L^2 * L^2 := le_mul_of_one_le_right (sq_nonneg _) hL₂
      _ = _ := by ring
  have hE' : 0 ≤ 1 / (R : ℝ) + Real.sqrt E := by positivity
  have hs : (∑ q ∈ Q, A q)^2 ≤
      (Real.sqrt F * U * (K : ℝ) * L^2 * Real.sqrt (1 / (R : ℝ) + Real.sqrt E))^2 := by
    calc
      _ ≤ (3*U) * ∑ q ∈ Q, A q^2 := hcs
      _ ≤ (3*U) * (3*U * (2 * (K : ℝ)^2 / (R : ℝ)) +
          (4 * (K : ℝ) / (R : ℝ)) * (D * U * (K : ℝ) * L^2 * (R : ℝ) * Real.sqrt E)) := by
        gcongr
        exact hA₂.trans (by gcongr)
      _ = U^2 * (K : ℝ)^2 * (18 / (R : ℝ) + 12*D*L^2*Real.sqrt E) := by field_simp [hR'.ne']; ring
      _ ≤ U^2 * (K : ℝ)^2 * (18 * L^4 / (R : ℝ) + 12*D*L^4*Real.sqrt E) := by
        gcongr
        linarith only [hL₂, hL₄]
      _ ≤ U^2 * (K : ℝ)^2 * F * L^4 * (1 / (R : ℝ) + Real.sqrt E) := by
        calc
          _ ≤ U^2 * (K : ℝ)^2 * (18 * L^4 / (R : ℝ) + 12*D*L^4*Real.sqrt E) +
              U^2 * (K : ℝ)^2 * L^4 * (12*D / (R : ℝ) + 18 * Real.sqrt E) :=
            le_add_of_nonneg_right (by positivity)
          _ = _ := by dsimp [F]; ring
      _ = _ := by simp only [mul_pow, Real.sq_sqrt hF.le, Real.sq_sqrt hE']; ring
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hs

end
end LegendreFloor.Bilinear

end LiuMeanPart
