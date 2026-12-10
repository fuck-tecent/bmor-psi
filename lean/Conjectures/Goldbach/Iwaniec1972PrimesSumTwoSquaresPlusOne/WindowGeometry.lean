import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.WindowComparison
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.RealRows

open Finset Real MeasureTheory
namespace IwaniecShift
open ContinuousMass

def rowFloor (b : Bool) : ℝ := if b then 1 else 0

theorem window_geometry {b : Bool} {y : ℝ} {z : ℕ} {S : Finset ℕ} {K : ℝ}
    (_hy : 1 ≤ y) (valid : b = false → (z:ℝ) ≤ y) (hS : S ⊆ nextPrimes b y z)
    (w : LiveWindow S (1+log y) K) :
    let L := 1+log y
    let u := sieveCoordinate L w.n
    let v := sieveCoordinate L w.m
    1+log w.n ≤ L ∧ u ≤ v ∧ v ≤ sqrt K ∧
      rowStart (rowFloor b) (sqrt (L/log z)) ≤ u := by
  let L := 1+log y
  let m := w.m
  let n := w.n
  have hn' := hS w.last_mem
  obtain ⟨hn2,hny,_⟩ := child_valid valid hn'
  obtain ⟨hnp,hncase⟩ := mem_filter.mp hn'
  have hm1 : (1:ℝ)< m := by exact_mod_cast (show 1<w.m by have := w.hm; omega)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<w.n by omega)
  have hlm := log_pos hm1
  have hm0 := zero_lt_one.trans hm1
  have hmn := log_le_log hm0 (show (m:ℝ)≤n by exact_mod_cast w.hmn)
  have hln := hlm.trans_le hmn
  have hnz := log_le_log hn0 (show (n:ℝ)≤z by exact_mod_cast (mem_range.mp (mem_filter.mp hnp).1).le)
  have hly := log_le_log hn0 ((one_le_div hn0).mp hny)
  have hL : 0<L := by dsimp [L]; linarith [log_nonneg _hy]
  have hx : 0 ≤ L/log z := div_nonneg hL.le (hln.le.trans hnz)
  refine ⟨by change 1+log n ≤ 1+log y; linarith, sqrt_le_sqrt (sub_le_sub_right (div_le_div_of_nonneg_left hL.le hlm hmn) _),
    sqrt_le_sqrt (by have H := (div_le_iff₀ hlm).mpr w.scale; change L/log m-1 ≤ K; linarith),?_⟩
  unfold rowStart
  rw [max_eq_right (sqrt_nonneg _),sq_sqrt hx]
  apply max_le _ (sqrt_le_sqrt (sub_le_sub_right (div_le_div_of_nonneg_left hL.le hln hnz) _))
  cases b with
  | false => exact sqrt_nonneg _
  | true =>
    have h := log_le_log (by positivity : 0<(n:ℝ)^2) (hncase.resolve_left (by decide)).le
    rw [Real.log_pow] at h
    norm_num1 at h
    apply le_sqrt_of_sq_le
    have hr : (2:ℝ) ≤ L/log n := (le_div_iff₀ hln).mpr (by dsimp [L]; linarith)
    change (1:ℝ)^2 ≤ L/log n-1
    linarith

theorem residual_window {y Y K : ℝ} {S : Finset ℕ} (hy : 1 ≤ y) (hY : 1 ≤ Y)
    (w : LiveWindow S (1+log y) K) (hsmall : y/(w.m+1:ℕ) ≤ Y) :
    sieveCoordinate (1+log y) w.m ≤ sqrt ((1+log Y+log 2)*K)/sqrt (1+log y) := by
  let m := w.m
  let L := 1+log y
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast w.hm
  have hm1 : 1 < (m:ℝ) := by linarith
  have hm0 := zero_lt_one.trans hm1
  have hl := log_pos hm1
  have hy0 : 0<y := by linarith
  have hL : 0<L := by dsimp [L]; linarith [log_nonneg hy]
  have hL' := w.scale
  change L ≤ K*log m at hL'
  have hK : 0 ≤ K := by by_contra! h; linarith [mul_neg_of_neg_of_pos h hl]
  have hmplus : (0:ℝ) < m+1 := by positivity
  have hr := log_le_log (div_pos hy0 hmplus) (show y/((m:ℝ)+1) ≤ Y by exact_mod_cast hsmall)
  rw [log_div hy0.ne' hmplus.ne'] at hr
  have hm' := log_le_log hmplus (show (m:ℝ)+1 ≤ 2*m by linarith)
  rw [log_mul (by norm_num) hm0.ne'] at hm'
  let A := 1+log Y+log 2
  have hA : 0 ≤ A := by dsimp [A]; linarith [log_nonneg hY,Real.log_two_gt_d9]
  have hh : L-log m ≤ A := by dsimp [A,L]; linarith
  unfold sieveCoordinate
  rw [←sqrt_div (mul_nonneg hA hK)]
  apply sqrt_le_sqrt
  rw [div_sub_one hl.ne']
  apply (div_le_div_iff₀ hl hL).mpr
  calc
    _ ≤ A*L := mul_le_mul_of_nonneg_right hh hL.le
    _ ≤ _ := (mul_le_mul_of_nonneg_left hL' hA).trans_eq (by ring)

theorem scaled_child_windows : ∃ C : ℝ, 0<C ∧ ∀ {b : Bool} {y : ℝ} {z d : ℕ}
    {S : Finset ℕ} {K : ℝ}, 1 ≤ y → (b = false → (z:ℝ) ≤ y) →
    S ⊆ nextPrimes b y z → ∀ (w : LiveWindow S (1+log y) K) (g : ℝ → ℝ),
    Continuous g → Antitone g → (∀ v, 0 ≤ g v) →
    (∀ p ∈ S, terminalRow d (!b) (y/p) p * sqrt (1+log (y/p)) ≤
        g (sqrt ((1+log (y/p))/log p))) →
    let L := 1+log y
    (∑ p ∈ S, terminalRow d (!b) (y/p) p / ((p:ℝ)-1))*sqrt L ≤
      (∫ v in sieveCoordinate L w.n..sieveCoordinate L w.m, g v/sqrt (1+v^2)) +
        C*K*g 0/sqrt L := by
  obtain ⟨C,hC,H⟩ := prime_window_scaled
  refine ⟨C,hC,?_⟩
  intro b y z d S K hy valid hS w g hc hanti h0 hrow
  have geo := window_geometry hy valid hS w
  have hpr (p : ℕ) (hp : p ∈ S) := (mem_filter.mp (mem_filter.mp (hS hp)).1).2
  have hh := H S w.m w.n (1+log y) K g w.hm w.hmn w.sub hpr geo.1 w.scale hc hanti h0
  apply le_trans _ hh
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  apply sum_le_sum
  intro p hp
  obtain ⟨h2,hyp,_⟩ := child_valid valid (hS hp)
  have h1 : 1<(p:ℝ) := by exact_mod_cast (show 1<p by omega)
  have hp0 := zero_lt_one.trans h1
  have hy0 : 0<y := by linarith
  have he : (1+log y)-log p = 1+log (y/p) := by rw [log_div hy0.ne' hp0.ne']; ring
  have hv : sieveCoordinate (1+log y) p = sqrt ((1+log (y/p))/log p) := by
    unfold sieveCoordinate
    rw [div_sub_one (log_pos h1).ne',he]
  apply div_le_div_of_nonneg_right _ (by linarith)
  dsimp only
  rw [hv,he]
  exact (le_div_iff₀ (sqrt_pos.mpr (by linarith [log_nonneg hyp]))).mpr (hrow p hp)

end IwaniecShift
