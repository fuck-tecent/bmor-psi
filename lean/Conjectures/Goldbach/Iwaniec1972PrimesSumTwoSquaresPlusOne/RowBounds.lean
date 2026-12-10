import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.TerminalRows

open Finset Real
namespace IwaniecShift

private theorem small_weight (m : ℕ) (hm : 2 ≤ m) (b : Bool) (y : ℝ) (z p : ℕ)
    (hy : 1 ≤ y) (hz : 2 ≤ z) (valid : b = false → (z:ℝ) ≤ y)
    (hp : p ∈ nextPrimes b y z) (hpm : p ≤ m) :
    treeWeight (!b) (y/p) p / ((p:ℝ)-1) ≤
      (2*log m*(1+log m)^2) * treeWeight b y z := by
  obtain ⟨hp2,hy',_⟩ := child_valid valid hp
  have hp2' : (2:ℝ) ≤ p := by exact_mod_cast hp2
  have hp0 : (0:ℝ)<p := by linarith
  have hy0 : 0<y := by linarith
  let L := 1+log y
  let l := 1+log (y/p)
  let K := 1+log m
  have hL : 1 ≤ L := by dsimp [L]; linarith [log_nonneg hy]
  have hl : 1 ≤ l := by dsimp [l]; linarith [log_nonneg hy']
  have hlog := log_le_log hp0 (show (p:ℝ)≤ m by exact_mod_cast hpm)
  have hm0 := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast (show 1≤ m by omega))
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hsL := sqrt_pos.mpr (by linarith : 0<L)
  have hsl := sqrt_pos.mpr (by linarith : 0<l)
  have hcomp : L ≤ K*l := by
    have he : L = l+log p := by dsimp [L,l]; rw [log_div hy0.ne' hp0.ne']; ring
    dsimp [K]; nlinarith only [he,hlog,mul_le_mul_of_nonneg_left hl hm0]
  have hcomp' : sqrt L ≤ K*sqrt l := by
    have hs := sqrt_le_sqrt (hcomp.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (show 0≤K*l by positivity)] : K*l ≤ K^2*l))
    rwa [sqrt_mul (sq_nonneg _),sqrt_sq (by linarith : 0 ≤ K)] at hs
  have hparent : (1/2/L)/sqrt L ≤ treeWeight b y z := by
    have hzlog : 1/2 ≤ log z := by
      have := log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤z by exact_mod_cast hz)
      linarith [Real.log_two_gt_d9]
    have hlog' := div_le_div_of_nonneg_right hzlog (by linarith : 0≤L)
    apply div_le_div_of_nonneg_right _ hsL.le
    cases b with
    | false => exact hlog'
    | true => exact le_min ((div_le_iff₀ (by linarith : 0<L)).mpr (by linarith)) hlog'
  have hc : treeWeight (!b) (y/p) p ≤ (log m/l)/sqrt l := by
    apply div_le_div_of_nonneg_right _ hsl.le
    have h := div_le_div_of_nonneg_right hlog (by linarith : 0≤l)
    cases b with
    | false => exact (min_le_right ..).trans h
    | true => exact h
  have hratio : (log m/l)/sqrt l ≤ (2*log m*K^2)*((1/2/L)/sqrt L) := by
    rw [div_div,div_div,←mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity : 0<l*sqrt l) (by positivity : 0<L*sqrt L)).mpr
    have h := mul_le_mul hcomp hcomp' hsL.le (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left h hm0]
  have h0 := treeWeight_nonneg (b:=!b) hy' (show 1≤p by omega)
  calc
    _ ≤ treeWeight (!b) (y/p) p := div_le_self h0 (by linarith)
    _ ≤ _ := hc.trans (hratio.trans (mul_le_mul_of_nonneg_left hparent (by positivity)))

private theorem all_prime_weight (m : ℕ) (hm : 2 ≤ m)
    (high : ∀ (b : Bool) (y : ℝ) (z : ℕ), 1 ≤ y → 2 ≤ z → (b = false → (z:ℝ) ≤ y) →
      ∑ p ∈ (nextPrimes b y z).filter (m < ·), treeWeight (!b) (y/p) p / ((p:ℝ)-1) ≤
        (39/40:ℝ)*treeWeight b y z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (b : Bool) (y : ℝ) (z : ℕ), 1 ≤ y → 2 ≤ z →
      (b = false → (z:ℝ) ≤ y) →
      ∑ p ∈ nextPrimes b y z, treeWeight (!b) (y/p) p / ((p:ℝ)-1) ≤ B*treeWeight b y z := by
  let K := 2*log m*(1+log m)^2
  have hm0 := log_nonneg (show (1:ℝ)≤ m by exact_mod_cast (show 1≤ m by omega))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨39/40+(m+1)*K,by positivity,?_⟩
  intro b y z hy hz valid
  let S := nextPrimes b y z
  let f (p : ℕ) := treeWeight (!b) (y/p) p/((p:ℝ)-1)
  have H := high b y z hy hz valid
  have hp := treeWeight_nonneg (b:=b) hy (show 1≤z by omega)
  let T := S.filter fun p => ¬ m < p
  have hcard : T.card ≤ m+1 := (card_le_card (t:=range (m+1)) (fun p h =>
    mem_range.mpr (by have := (mem_filter.mp h).2; omega))).trans_eq (card_range _)
  have hlow : (∑ p ∈ T, f p) ≤ (m+1)*K*treeWeight b y z := by
    calc
      _ ≤ ∑ _p ∈ T, K*treeWeight b y z := sum_le_sum (fun p h => small_weight m hm b y z p
        hy hz valid (mem_filter.mp h).1 (le_of_not_gt (mem_filter.mp h).2))
      _ = (T.card:ℝ)*(K*treeWeight b y z) := by simp
      _ ≤ _ := by
        rw [mul_assoc ((m:ℝ)+1) K]
        exact mul_le_mul_of_nonneg_right (show (T.card:ℝ) ≤ (m:ℝ)+1 by exact_mod_cast hcard) (mul_nonneg hK hp)
  change ∑ p ∈ S, f p ≤ _
  rw [←sum_filter_add_sum_filter_not S (fun p => m<p) f]
  rw [add_mul]
  exact add_le_add H hlow

/-- A geometric bound holds for each terminal row after a fixed initial depth. -/
private theorem row_bounds : (∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Bool) (y : ℝ) (z : ℕ),
    1 ≤ y → 2 ≤ z → (b = false → (z:ℝ) ≤ y) →
    terminalRow d b y z ≤ C*treeWeight b y z) ∧ (∃ m : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ d : ℕ,
    ∀ (b : Bool) (y : ℝ) (z : ℕ), 1 ≤ y → 2 ≤ z → (b = false → (z:ℝ) ≤ y) →
    terminalRow (m+d) b y z ≤ (A*(39/40:ℝ)^d)*treeWeight b y z) := by
  obtain ⟨m,hm,H⟩ := tree_contraction
  obtain ⟨B,hB,hfull⟩ := all_prime_weight m hm H
  obtain ⟨A,hA,hfirst⟩ := firstRow_weight
  let P (d : ℕ) (C : ℝ) := ∀ (b : Bool) (y : ℝ) (z : ℕ), 1 ≤ y → 2 ≤ z →
    (b = false → (z:ℝ) ≤ y) → terminalRow d b y z ≤ C*treeWeight b y z
  have point {d : ℕ} {C : ℝ} (ih : P d C) (b : Bool) (y : ℝ) (z : ℕ)
      (valid : b = false → (z:ℝ) ≤ y) {p : ℕ} (hp : p ∈ nextPrimes b y z) :
      terminalRow d (!b) (y/p) p / ((p:ℝ)-1) ≤ C*(treeWeight (!b) (y/p) p / ((p:ℝ)-1)) := by
    obtain ⟨h2,h1,hv⟩ := child_valid valid hp
    have h : (2:ℝ) ≤ p := by exact_mod_cast h2
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (ih _ _ _ h1 h2 hv) (by linarith)
  have finite (d : ℕ) : P d (A*B^d) := by
    induction d with
    | zero => intro b y z hy hz _; simpa using hfirst b y z hy hz
    | succ d ih =>
      intro b y z hy hz valid
      rw [terminalRow_succ]
      apply (sum_le_sum (fun p hp => point ih b y z valid hp)).trans
      rw [←mul_sum,pow_succ]
      exact (mul_le_mul_of_nonneg_left (hfull b y z hy hz valid) (by positivity)).trans_eq (by ring)
  refine ⟨fun d => ⟨A*B^d,by positivity,finite d⟩,m,A*B^m,by positivity,?_⟩
  intro d
  induction d with
  | zero => simpa only [Nat.add_zero,pow_zero,mul_one] using finite m
  | succ d ih =>
    intro b y z hy hz valid
    rw [Nat.add_succ,terminalRow_succ]
    let S := nextPrimes b y z
    let f (p : ℕ) := terminalRow (m+d) (!b) (y/p) p / ((p:ℝ)-1)
    have hsmall (p : ℕ) (hp : p ∈ S) (hpm : ¬m<p) : f p = 0 := by
      have hcard : (inertPrimes p).card ≤ p := (card_filter_le ..).trans_eq (card_range p)
      have h := terminal_stable p (n:=m+d) (by omega) (y/p) (!b)
      simp [f,terminalRow,h]
    change ∑ p ∈ S, f p ≤ _
    rw [←sum_filter_of_ne (p:=fun p => m<p) (by intro p hp h; exact of_not_not (fun hn => h (hsmall p hp hn)))]
    apply (sum_le_sum (fun p hp => point (d:=m+d) (C:=A*B^m*(39/40)^d) ih b y z valid (mem_filter.mp hp).1)).trans
    rw [←mul_sum,pow_succ]
    exact (mul_le_mul_of_nonneg_left (H b y z hy hz valid) (by positivity)).trans_eq (by ring)

theorem finite_rows_bound : ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Bool) (y : ℝ) (z : ℕ),
    1 ≤ y → 2 ≤ z → (b = false → (z:ℝ) ≤ y) →
    terminalRow d b y z ≤ C*treeWeight b y z := row_bounds.1

theorem geometric_rows : ∃ m : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ d : ℕ,
    ∀ (b : Bool) (y : ℝ) (z : ℕ), 1 ≤ y → 2 ≤ z → (b = false → (z:ℝ) ≤ y) →
    terminalRow (m+d) b y z ≤ (A*(39/40:ℝ)^d)*treeWeight b y z := row_bounds.2

end IwaniecShift
