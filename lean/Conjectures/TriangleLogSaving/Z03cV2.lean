import Mathlib
import Conjectures.TriangleLogSaving.D02aV2
import Conjectures.TriangleLogSaving.D02c

/- The box averages of the triangular convolution telescope exactly.
   The boundary mass obeys a separate contraction from the large-scale
   variance bound. Away from the boundary, each integral uses its exact
   real endpoint N / 2^r. Exchanging the two sums on the finite dyadic
   grid makes the D02c geometric weighting available. -/

section
noncomputable section
namespace ZUpper
open Set MeasureTheory

def levels (x : ℝ) := Finset.range (⌊Real.logb 2 (2*x^2)⌋₊+1)

def A (x : ℝ) := ∑ m ∈ levels x, (F x ((2:ℝ)^m)/(2:ℝ)^m +
  ∫ t in ((2:ℝ)^m)..((2:ℝ)^(m+1)), F x t / t^2)

def Jc (X H : ℝ) :=
  let ψ : ℝ → ℝ := fun x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n
  ∫ x in Set.Icc X (2*X), (ψ (x+H)-ψ x-H)^2

def ticks (x : ℝ) (m : ℕ) := F x ((2:ℝ)^m)/(2:ℝ)^m
def slab (x : ℝ) (m : ℕ) := ∫ t in ((2:ℝ)^m)..((2:ℝ)^(m+1)), F x t / t^2
def score (x : ℝ) (L : ℕ) :=
  (∑ n ∈ Finset.range (L+1), ticks x n) + ∑ n ∈ Finset.range L, slab x n

lemma ticks_nonneg {x : ℝ} (hx : 0 < x) (m : ℕ) : 0 ≤ ticks x m :=
  div_nonneg (f_nonneg hx _) (by positivity)

lemma slab_nonneg {x : ℝ} (hx : 0 < x) (m : ℕ) : 0 ≤ slab x m := by
  apply intervalIntegral.integral_nonneg (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.le_succ m))
  exact fun t _ => div_nonneg (f_nonneg hx t) (sq_nonneg _)

lemma A_nonneg {x : ℝ} (hx : 2 ≤ x) : 0 ≤ A x := by
  have h : 0 < x := by linarith
  exact Finset.sum_nonneg (fun m _ => add_nonneg (ticks_nonneg h m) (slab_nonneg h m))

lemma A_int {x : ℝ} (_hx : 2 ≤ x) (m : ℕ) (_hm : m ∈ levels x) :
    IntervalIntegrable (fun t => F x t/t^2) volume ((2:ℝ)^m) ((2:ℝ)^(m+1)) := by
  have hzero : F x 0 = 0 := by
    rw [F_eq _ _ ∅ (by intro y;simp)]
    simp
  have h := f_int x 0 (a:=(2:ℝ)^m) (b:=(2:ℝ)^(m+1)) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
  simpa only [hzero,add_zero] using h

lemma score_le {x : ℝ} (hx : 0 < x) {L : ℕ} (hl : (2:ℝ)^L ≤ 2*x^2) : score x L ≤ A x := by
  have hle : L ≤ ⌊Real.logb 2 (2*x^2)⌋₊ := by
    apply Nat.le_floor
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity),Real.rpow_natCast]
    exact hl
  have hs : Finset.range (L+1) ⊆ levels x := Finset.range_mono (Nat.succ_le_succ hle)
  have ht : Finset.range L ⊆ levels x := (Finset.range_mono (Nat.le_succ _)).trans hs
  change score x L ≤ ∑ n ∈ levels x, (ticks x n + slab x n)
  rw [Finset.sum_add_distrib]
  exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => ticks_nonneg hx i))
    (Finset.sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => slab_nonneg hx i))

lemma dyadic_total {X : ℝ} {L : ℕ} (hx : 2 ≤ X) (h₁ : X^2 ≤ (2:ℝ)^L)
    (h₂ : (2:ℝ)^L < 2*X^2) :
    (∑ m ∈ Finset.range L,
      (budget X ((2:ℝ)^m) (L-m) + budget (2*X) ((2:ℝ)^m) (L-m))) ≤ 17*(A X+A (2*X)) := by
  have h0 : 0 < X := by linarith
  have h0' : 0 < 2*X := by linarith
  let V : ℝ → ℝ → ℝ := fun y t => if 0 < y then F y t else 0
  have hp (y t : ℝ) : 0 ≤ V y t := by
    unfold V
    split
    · exact f_nonneg (by assumption) _
    · exact le_rfl
  have h := Conjectures.TriangleLogSaving.D02c X L V h0 h₁ h₂ hp
  have hpow (m j : ℕ) : (2:ℝ)^(m+j) = (2:ℝ)^j*(2:ℝ)^m := by rw [pow_add,mul_comm]
  have he (t : ℝ) : V X t = F X t := ite_eq_left h0
  have he' (t : ℝ) : V (2*X) t = F (2*X) t := ite_eq_left h0'
  dsimp only at h
  simp only [he,he'] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add (score_le h0 h₂.le) (score_le (L:=L) h0' (by nlinarith))) (by norm_num : (0:ℝ)≤17))
  refine le_trans ?_ h
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro m _
  simp only [budget,fee,risk,hpow]

end ZUpper
end

noncomputable section
namespace ZUpper
open Set MeasureTheory

lemma dyadic_ceil {X : ℝ} (hx : 2 ≤ X) :
    ∃ L : ℕ, X^2 ≤ (2:ℝ)^L ∧ (2:ℝ)^L < 2*X^2 := by
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near (show 1 ≤ X^2 by nlinarith) (by norm_num : (1:ℝ)<2)
  rcases lt_or_eq_of_le hn with h|h
  · exact ⟨n+1,hn'.le,by rw [pow_succ];linarith⟩
  · exact ⟨n,h.ge,by nlinarith⟩

lemma geom_bound {N : ℕ} (X : ℝ) :
    (∑ i ∈ (Finset.range N).filter (fun i => (2:ℝ)^i ≤ X), ((2:ℝ)^i)⁻¹) ≤ 2 := by
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => by positivity)).trans
  simp_rw [← inv_pow]
  rw [geom_sum_eq (by norm_num : (2:ℝ)⁻¹ ≠ 1)]
  rw [div_le_iff_of_neg (by norm_num : (2:ℝ)⁻¹-1 < 0)]
  have h : 0 ≤ ((2:ℝ)⁻¹)^N := by positivity
  linarith

lemma dyadic_rotate {X : ℝ} {k L : ℕ} (hx : 2 ≤ X)
    (hk : (2:ℝ)^k ≤ X) (hk' : X < (2:ℝ)^(k+1)) (h₁ : X^2 ≤ (2:ℝ)^L)
    (h₂ : (2:ℝ)^L < 2*X^2) (N : ℕ) :
    (∑ i ∈ (Finset.range N).filter (fun i => (2:ℝ)^i ≤ X),
      (budget X ((2:ℝ)^(k-i)) (L-(k-i)) + budget (2*X) ((2:ℝ)^(k-i)) (L-(k-i)))) ≤
      17*(A X+A (2*X)) := by
  let S := (Finset.range N).filter (fun i => (2:ℝ)^i ≤ X)
  let b := fun m : ℕ => budget X ((2:ℝ)^m) (L-m) + budget (2*X) ((2:ℝ)^m) (L-m)
  have hik (i : ℕ) (hi : i ∈ S) : i ≤ k := by
    have h := (Finset.mem_filter.mp hi).2.trans_lt hk'
    exact Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp h)
  have hkl : k < L :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (show (2:ℝ)^k < (2:ℝ)^L by nlinarith)
  have hsub : S.image (fun i => k-i) ⊆ Finset.range L := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le k i) hkl)
  have hinj : Set.InjOn (fun i : ℕ => k-i) (↑S : Set ℕ) := by
    intro i hi j hj h
    have h1 := hik i hi
    have h2 := hik j hj
    dsimp at h
    omega
  have hpos (m : ℕ) : 0 ≤ b m := by
    have h0 : 0 < X := by linarith
    exact add_nonneg (budget_pos h0 (by positivity) _) (budget_pos (by positivity) (by positivity) _)
  change (∑ i ∈ S, b (k-i)) ≤ _
  rw [← Finset.sum_image (f:=b) hinj]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hpos m)).trans
    (dyadic_total hx h₁ h₂)

theorem dtotal (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (N : ℕ), 2 ≤ X →
      (∑ i ∈ (Finset.range N).filter (fun i => (2:ℝ)^i ≤ X), Jc X ((2:ℝ)^i)/(2:ℝ)^i) ≤
        C * (Real.log (2*X)^2 + X * (A X + A (2*X))) := by
  obtain ⟨C,hC,hest⟩ := final_est hRH
  refine ⟨17*C,by positivity,?_⟩
  intro X N hx
  have hx0 : 0 < X := by linarith
  obtain ⟨L,h₁,h₂⟩ := dyadic_ceil hx
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (show 1 ≤ X by linarith) (by norm_num : (1:ℝ)<2)
  let S := (Finset.range N).filter (fun i => (2:ℝ)^i ≤ X)
  let q := fun i : ℕ => budget X ((2:ℝ)^(k-i)) (L-(k-i)) +
    budget (2*X) ((2:ℝ)^(k-i)) (L-(k-i))
  have hq : (∑ i ∈ S, q i) ≤ 17*(A X+A (2*X)) := dyadic_rotate hx hk hk' h₁ h₂ N
  have hs (i : ℕ) (hi : i ∈ S) : Jc X ((2:ℝ)^i)/(2:ℝ)^i ≤
      C*X*q i + C*Real.log (2*X)^2*((2:ℝ)^i)⁻¹ := by
    have hix := (Finset.mem_filter.mp hi).2
    have hik : i ≤ k := Nat.le_of_lt_succ
      ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (hix.trans_lt hk'))
    have hmul : (2:ℝ)^(k-i)*2^i = 2^k := by rw [← pow_add,Nat.sub_add_cancel hik]
    have hlo : X/(2*2^i) < (2:ℝ)^(k-i) := by
      rw [div_lt_iff₀ (by positivity), ← mul_assoc,mul_comm ((2:ℝ)^(k-i)) 2, mul_assoc,hmul]
      simpa only [pow_succ,mul_comm] using hk'
    have hhi : (2:ℝ)^(k-i) ≤ X/2^i := (le_div_iff₀ (by positivity)).mpr (hmul.trans_le hk)
    have hmain : Jc X ((2:ℝ)^i) ≤ C*((2:ℝ)^i*X*q i + Real.log (2*X)^2) :=
      (hest X (2^i) (k-i) L hx (one_le_pow₀ (by norm_num)) hix hlo hhi h₁ h₂).2.2
    apply (div_le_div_of_nonneg_right hmain (show 0 ≤ (2:ℝ)^i by positivity)).trans_eq
    field_simp
  apply (Finset.sum_le_sum hs).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  apply (add_le_add (mul_le_mul_of_nonneg_left hq (show 0 ≤ C*X by positivity))
    (mul_le_mul_of_nonneg_left (geom_bound (N:=N) X) (show 0 ≤ C*Real.log (2*X)^2 by positivity))).trans
  linarith [show 0 ≤ C*Real.log (2*X)^2 by positivity]

end ZUpper
end
end

section
noncomputable section
namespace ZUpper
open Finset
open TriSD3Local

private lemma prefixZeros {S : Finset ℝ} (h : zeros S) (n : ℕ)
    (hs : ∀ y ∈ S, y < (n:ℝ)+1) :
    ∑ y ∈ S, wt y ≤ ((n:ℝ)+1) * (1300 * Real.log ((n:ℝ)+2)) := by
  have hm : ∀ y ∈ S, ⌊y⌋₊ ∈ range (n+1) := by
    intro y hy
    rw [mem_range, Nat.floor_lt (h y hy).1.le]
    simpa using hs y hy
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _i ∈ range (n+1), 1300 * Real.log ((n:ℝ)+2) := by
      apply sum_le_sum
      intro i _
      apply interval_count (h.subset (filter_subset _ _)) n
        (fun y hy => hs _ (mem_filter.mp hy).1) (i : ℝ)
      intro y hy
      obtain ⟨hy, hi⟩ := mem_filter.mp hy
      rw [← hi]
      exact ⟨Nat.floor_le (h y hy).1.le,(Nat.lt_floor_add_one y).le⟩
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; rfl


private def rk (k : ℕ) : ℝ := 1 / ((k:ℝ)+1) - 1 / ((k:ℝ)+2)

private lemma rk_eq (k : ℕ) : rk k = 1 / (((k:ℝ)+1)*((k:ℝ)+2)) := by
  unfold rk
  field_simp
  ring

private lemma rk_nonneg (k : ℕ) : 0 ≤ rk k := by rw [rk_eq]; positivity

private lemma rk_sum (n : ℕ) : (∑ k ∈ range n, rk k) ≤ 1 := by
  have h : (∑ k ∈ range n, rk k) = 1 - 1/((n:ℝ)+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,rk,Nat.cast_succ]
      ring
  rw [h]
  exact sub_le_self _ (by positivity)

private lemma rk_bound {d : ℝ} {k : ℕ} (hk : ⌊|d|⌋₊ = k) :
    4 / (4+d^2) ≤ 8 * rk k := by
  rw [rk_eq, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (k:ℝ) ≤ |d| := hk ▸ Nat.floor_le (abs_nonneg d)
  have h₂ := sq_le_sq₀ (by positivity) (abs_nonneg d) |>.mpr h
  rw [sq_abs] at h₂
  nlinarith [sq_nonneg ((k:ℝ) - 3/2)]

private lemma shell {n : ℕ} {S : Finset ℝ} (hz : zeros S)
    (hn : ∀ z ∈ S, z < (n:ℝ)+1) (y : ℝ) (k : ℕ) :
    (∑ z ∈ S with ⌊|y-z|⌋₊ = k, wt z) ≤ 2 * (1300 * Real.log ((n:ℝ)+2)) := by
  let U := S.filter (fun z => ⌊|y-z|⌋₊ = k)
  have hu : U ⊆ S := filter_subset _ _
  have hd (z : ℝ) (hz : z ∈ U) : (k:ℝ) ≤ |y-z| ∧ |y-z| ≤ (k:ℝ)+1 := by
    rw [← (mem_filter.mp hz).2]
    exact ⟨Nat.floor_le (abs_nonneg _), (Nat.lt_floor_add_one _).le⟩
  rw [← sum_filter_add_sum_filter_not U (fun z => z ≤ y), two_mul]
  refine add_le_add ?_ ?_
  · apply interval_count ((hz.subset hu).subset (filter_subset _ _)) n
      (fun z h => hn _ (hu (mem_filter.mp h).1)) (y-k-1)
    intro z h
    have a := hd z (mem_filter.mp h).1
    rw [abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp h).2)] at a
    constructor <;> linarith
  · apply interval_count ((hz.subset hu).subset (filter_subset _ _)) n
      (fun z h => hn _ (hu (mem_filter.mp h).1)) (y+k)
    intro z h
    have a := hd z (mem_filter.mp h).1
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge (mem_filter.mp h).2))] at a
    constructor <;> linarith

private lemma row_cut {n : ℕ} {S : Finset ℝ} (hz : zeros S)
    (hn : ∀ z ∈ S, z < (n:ℝ)+1) (x y : ℝ) (hy : y ∈ S) :
    (∑ z ∈ S, ZUpper.weight x y z) ≤ wt y * (16 * (1300 * Real.log ((n:ℝ)+2))) := by
  have hlog : 0 ≤ Real.log ((n:ℝ)+2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg (α:=ℝ) n)])
  have hm : ∀ z ∈ S, ⌊|y-z|⌋₊ ∈ range (n+1) := by
    intro z h
    rw [mem_range, Nat.floor_lt (abs_nonneg _), Nat.cast_succ, abs_lt]
    constructor <;> linarith [hn y hy, hn z h,(hz _ hy).1,(hz _ h).1]
  rw [← sum_fiberwise_of_maps_to hm]
  have hwy := wt_nonneg y
  calc
    _ ≤ ∑ k ∈ range (n+1), wt y * (16 * (1300 * Real.log ((n:ℝ)+2))) * rk k := by
      apply sum_le_sum
      intro k _
      calc
        _ ≤ ∑ z ∈ S with ⌊|y-z|⌋₊ = k, wt y * wt z * (8 * rk k) := by
          apply sum_le_sum
          intro z h
          have hwz := wt_nonneg z
          have hq := rk_bound (mem_filter.mp h).2
          unfold ZUpper.weight
          rw [Nat.cast_mul, mul_div_assoc]
          change wt y * wt z * (4 / (4 + (y-z)^2)) * _ ≤ _
          exact (mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)).trans
            (mul_le_mul_of_nonneg_left hq (by positivity))
        _ = wt y * (∑ z ∈ S with ⌊|y-z|⌋₊ = k, wt z) * (8 * rk k) := by
          rw [← sum_mul, ← mul_sum]
        _ ≤ wt y * (2 * (1300 * Real.log ((n:ℝ)+2))) * (8 * rk k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (shell hz hn y k) hwy)
            (mul_nonneg (by norm_num) (rk_nonneg _))
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (by positivity) (rk_sum _)

def crudeC : ℝ := 128*1300^2
lemma crudeC_pos : 0 < crudeC := by norm_num [crudeC]

lemma f_crude (x : ℝ) {T : ℝ} (ht : 1 ≤ T) : F x T ≤ crudeC * T * Real.log (2*T)^2 := by
  obtain ⟨S,hs⟩ := full_exists T
  let n := ⌊T⌋₊
  have hn : ∀ z ∈ S, z < (n:ℝ)+1 :=
    fun z h => lt_of_le_of_lt ((hs z).mp h).1.2 (Nat.lt_floor_add_one T)
  have hz : zeros S := fun z h => ⟨((hs z).mp h).1.1, zero_of_mult ((hs z).mp h).2⟩
  have hlog : 0 ≤ Real.log ((n:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have ht0 : 0 < T := by linarith
  have hle : (n:ℝ) ≤ T := Nat.floor_le ht0.le
  have h1 : (n:ℝ) + 1 ≤ 2*T := by linarith
  have h2 : Real.log ((n:ℝ)+2) ≤ 2 * Real.log (2*T) := by
    have h3 := Real.log_le_log (by positivity : 0 < (n:ℝ)+2)
      (show (n:ℝ)+2 ≤ (2*T)^2 by nlinarith)
    rw [Real.log_pow,Nat.cast_ofNat] at h3
    exact h3
  have htlog : 0 ≤ Real.log (2*T) := Real.log_nonneg (by linarith)
  rw [F_eq x T S hs]
  calc
    _ ≤ ∑ y ∈ S, wt y * (16 * (1300 * Real.log ((n:ℝ)+2))) :=
      sum_le_sum fun y h => row_cut hz hn x y h
    _ ≤ (((n:ℝ)+1) * (1300 * Real.log ((n:ℝ)+2))) * (16 * (1300 * Real.log ((n:ℝ)+2))) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (prefixZeros hz n hn) (by positivity)
    _ ≤ (2*T * (1300 * (2 * Real.log (2*T)))) * (16 * (1300 * (2 * Real.log (2*T)))) := by
      gcongr
    _ = _ := by unfold crudeC; ring

end ZUpper
end
noncomputable section
namespace ZUpper
open Set MeasureTheory

private lemma crude_scale {X T : ℝ} (hx : 2 ≤ X) (ht : 1 ≤ T)
    (htx : T ≤ 2*X^2) (Y : ℝ) :
    F Y T ≤ (4 * crudeC * Real.log (2*X)^2) * T := by
  have hu : 0 < T := by linarith
  have hv : 0 < X := by linarith
  have hl : 0 ≤ Real.log (2*T) := Real.log_nonneg (by linarith)
  have h : Real.log (2*T) ≤ 2 * Real.log (2*X) := by
    have h' := Real.log_le_log (by positivity : 0 < 2*T) (show 2*T ≤ (2*X)^2 by linarith)
    rw [Real.log_pow, Nat.cast_ofNat] at h'
    exact h'
  have hc := crudeC_pos
  apply (f_crude Y ht).trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl h 2)
    (show 0 ≤ crudeC*T by positivity)).trans_eq
  ring

private lemma crude_risk {X B : ℝ} (hx : 2 ≤ X) (hb : 1 ≤ B) (hbx : 2*B ≤ 2*X^2)
    (Y : ℝ) : risk Y B ≤ 5 * (4 * crudeC * Real.log (2*X)^2) := by
  let R := 4 * crudeC * Real.log (2*X)^2
  have hr : 0 ≤ R := by have := crudeC_pos; unfold R; positivity
  have hb0 : 0 < B := by linarith
  have h₂ : B ≤ 2*B := by linarith
  have h1 : F Y B ≤ R*B := crude_scale hx hb (h₂.trans hbx) Y
  have h2 : F Y (2*B) ≤ R*(2*B) := crude_scale hx (hb.trans h₂) hbx Y
  have h3 : (F Y (2*B)+F Y B)/B ≤ 3*R := (div_le_iff₀ hb0).mpr (by linarith)
  unfold risk
  apply (add_le_add h3 (show (∫ u in B..2*B, (F Y u+F Y B)/u^2) ≤ 2*R from ?_)).trans_eq
  · unfold R; ring
  calc
    _ ≤ ∫ _u in B..2*B, (2*R)/B := by
      apply intervalIntegral.integral_mono_on h₂ (f_int Y B hb0 h₂) intervalIntegrable_const
      intro u hu
      have hu0 := hb0.trans_le hu.1
      have h4 : F Y u ≤ R*u := crude_scale hx (hb.trans hu.1) (hu.2.trans hbx) Y
      have h5 : F Y B ≤ R*u := h1.trans (mul_le_mul_of_nonneg_left hu.1 hr)
      calc
        (F Y u + F Y B)/u^2 ≤ (2*R*u)/u^2 :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = (2*R)/u := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hb0 hu.1
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; field_simp; ring

private lemma crude_geometric (J : ℕ) : (∑ j ∈ Finset.range J, (1/Real.sqrt 2)^j) ≤ 4 := by
  let w := 1 / Real.sqrt 2
  have h0 : 0 < w := by unfold w; positivity
  have h : w ≤ 3/4 := by
    unfold w
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg (2:ℝ), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [geom_sum_eq (by linarith : w ≠ 1), div_le_iff_of_neg (by linarith : w-1 < 0)]
  linarith [pow_nonneg h0.le J]

private lemma crude_budget {X : ℝ} {m L : ℕ} (hx : 2 ≤ X) (ht : (2:ℝ)^m ≤ X)
    (hL : (2:ℝ)^L < 2*X^2) (Y : ℝ) :
    budget Y ((2:ℝ)^m) (L-m) ≤ 84*crudeC*Real.log (2*X)^2 := by
  let R := 4 * crudeC * Real.log (2*X)^2
  have hr : 0 ≤ R := by have := crudeC_pos; unfold R; positivity
  have hf : F Y (2^m) / (2:ℝ)^m ≤ R := by
    rw [div_le_iff₀ (by positivity)]
    exact crude_scale hx (one_le_pow₀ (by norm_num)) (by nlinarith) Y
  have hfee : fee Y (2^m) (L-m) ≤ 4*(5*R) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (L-m), (1/Real.sqrt 2)^j * (5*R) := by
        apply Finset.sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply crude_risk hx (one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
        have h1 := Finset.mem_range.mp hj
        rw [← pow_add,mul_comm,← pow_succ]
        exact (pow_le_pow_right₀ (by norm_num) (by omega : j+m+1 ≤ L)).trans hL.le
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (crude_geometric _) (by positivity)
  exact (add_le_add hf hfee).trans_eq (by unfold R; ring)

theorem jlarge (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X H : ℝ), 2 ≤ X → 1 ≤ H → H ≤ X → X ≤ 2*H →
      Jc X H ≤ C*X^2*Real.log (2*X)^2 := by
  obtain ⟨C,hc,he⟩ := final_est hRH
  have hcc := crudeC_pos
  refine ⟨C * (168*crudeC + 1),by positivity,?_⟩
  intro X H hx hh hhx _
  have hx0 : 0 < X := by linarith
  have hh0 : 0 < H := by linarith
  obtain ⟨L,hL,hL'⟩ := dyadic_ceil hx
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near ((one_le_div hh0).mpr hhx)
    (by norm_num : (1:ℝ)<2)
  have hlow : X/(2*H) < (2:ℝ)^m := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hh0, pow_succ] at hm'
    linarith
  have ht := hm.trans (div_le_self hx0.le hh)
  have hmain := (he X H m L hx hh hhx hlow hm hL hL').2.2
  apply hmain.trans
  have hbound := add_le_add (crude_budget hx ht hL' X) (crude_budget hx ht hL' (2*X))
  have hs : H*X ≤ X^2 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left hbound (show 0 ≤ H*X by positivity)
  have h3 := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ 84*crudeC*Real.log (2*X)^2 + 84*crudeC*Real.log (2*X)^2 by positivity)
  have h4 := mul_le_mul_of_nonneg_right (show 1 ≤ X^2 by nlinarith) (sq_nonneg (Real.log (2*X)))
  rw [one_mul] at h4
  exact (mul_le_mul_of_nonneg_left (add_le_add (h2.trans h3) h4)
    hc.le).trans_eq (by ring)

end ZUpper
end
end

section
/- Unit intervals use the same half-open convention as the verified
   Conjectures.TriangleLogSaving.SZ5, JF_eq_sum_Dint_sq. Instead of a
   continuous boundary argument, contract the integer cutoff by 2/3. -/
noncomputable section
namespace ZUpper
open MeasureTheory Set

def prefixE (n : ℕ) := ∑ m ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt m - 1)
def edgeE (h : ℕ) := ∑ m ∈ Finset.Icc 1 h, (prefixE m)^2

lemma prefixE_eq (n : ℕ) :
    prefixE n = (∑ m ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt m) - (n:ℝ) := by
  simp [prefixE,Finset.sum_sub_distrib,Nat.card_Icc]

lemma edgeE_mono {a b : ℕ} (h : a ≤ b) : edgeE a ≤ edgeE b := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl h)
    (fun _ _ _ => sq_nonneg _)

lemma edge_integral (k : ℕ) :
    Jc k k = ∑ n ∈ Finset.Ico k (2*k), (prefixE (n+k) - prefixE n)^2 := by
  let f := fun u : ℝ => (psiStep (u+k) - psiStep u - (k:ℝ))^2
  let c := fun n => (prefixE (n+k) - prefixE n)^2
  have he (n : ℕ) : EqOn f (fun _ => c n) (Ico (n:ℝ) ((n:ℝ)+1)) := by
    intro u hu
    have hu0 := (Nat.cast_nonneg (α:=ℝ) n).trans hu.1
    have hfloor := (Nat.floor_eq_iff hu0).mpr hu
    dsimp only [f,c,psiStep]
    rw [Nat.floor_add_natCast hu0,hfloor,prefixE_eq,prefixE_eq,Nat.cast_add]
    ring
  have hi (n : ℕ) : IntervalIntegrable f volume (n:ℝ) ((n+1:ℕ):ℝ) := by
    rw [Nat.cast_succ]
    apply (intervalIntegrable_iff_integrableOn_Ico_of_le
      (show (n:ℝ) ≤ n+1 by linarith)).mpr
    exact (integrableOn_const (C:=c n) (by rw [Real.volume_Ico];finiteness)).congr_fun (he n).symm measurableSet_Ico
  have hn : k ≤ 2*k := by omega
  change (∫ u in Icc (k:ℝ) (2*k), f u) = ∑ n ∈ Finset.Ico k (2*k), c n
  rw [show 2*(k:ℝ) = ↑(2*k:ℕ) by push_cast;rfl,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by exact_mod_cast hn),
    ← intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=fun i => (i:ℝ)) hn (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro n _
  rw [Nat.cast_succ,intervalIntegral.integral_of_le (by linarith : (n:ℝ) ≤ n+1),
    ← integral_Ico_eq_integral_Ioc,setIntegral_congr_fun measurableSet_Ico (he n),
    setIntegral_const,Real.volume_real_Ico,smul_eq_mul]
  simp

lemma edge_step {h k : ℕ} (hk : 1 ≤ k) (hh : h < 3*k) :
    edgeE h ≤ 17/8 * edgeE (2*k-1) + 9*Jc k k := by
  have hsub : Finset.Icc 1 h ⊆ Finset.Icc 1 (2*k-1) ∪ Finset.Ico (2*k) (3*k) := by
    intro m hm
    simp only [Finset.mem_union,Finset.mem_Icc,Finset.mem_Ico] at *
    omega
  have hdis : Disjoint (Finset.Icc 1 (2*k-1)) (Finset.Ico (2*k) (3*k)) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_Icc,Finset.mem_Ico] at hi hi'
    omega
  have hlow : Finset.Ico k (2*k) ⊆ Finset.Icc 1 (2*k-1) := by
    intro i hi
    simp only [Finset.mem_Ico,Finset.mem_Icc] at *
    omega
  let e := fun i => (prefixE i)^2
  have hshift : (∑ i ∈ Finset.Ico (2*k) (3*k), e i) =
      ∑ i ∈ Finset.Ico k (2*k), e (i+k) := by
    rw [Finset.sum_Ico_add',show k+k=2*k by omega,show 2*k+k=3*k by omega]
  have hdiff : (∑ i ∈ Finset.Ico k (2*k), e (i+k)) ≤
      9/8*(∑ i ∈ Finset.Ico k (2*k), e i) + 9*Jc k k := by
    rw [edge_integral,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    unfold e
    nlinarith [sq_nonneg (8*prefixE (i+k)-9*prefixE i)]
  have hh₀ : (∑ i ∈ Finset.Ico k (2*k), e i) ≤ edgeE (2*k-1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hlow (fun _ _ _ => sq_nonneg _)
  change (∑ i ∈ Finset.Icc 1 h, e i) ≤ _
  apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
  rw [Finset.sum_union hdis,hshift]
  change edgeE (2*k-1) + _ ≤ _
  linarith

def escale (h : ℕ) : ℝ := (h:ℝ)^2 * Real.log (2*h)^2

lemma escale_up {h n : ℕ} (hn : 1 ≤ n) (hle : n ≤ h)
    (a : ℝ) (hh : (n:ℝ) ≤ a*(h:ℝ)) : escale n ≤ a^2*escale h := by
  have hn0 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hle' : (n:ℝ) ≤ h := by exact_mod_cast hle
  have hl := Real.log_nonneg (show (1:ℝ) ≤ 2*n by linarith)
  have hu := Real.log_le_log (show (0:ℝ)<2*n by linarith) (show (2:ℝ)*n ≤ 2*h by linarith)
  unfold escale
  rw [← mul_assoc (a^2),← mul_pow a (h:ℝ)]
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hh _) (pow_le_pow_left₀ hl hu _)
    (sq_nonneg _) (sq_nonneg _)

set_option maxRecDepth 4096 in
theorem edge (hJ : ∃ C : ℝ, 0 < C ∧ ∀ (X H : ℝ), 2 ≤ X → 1 ≤ H → H ≤ X →
    X ≤ 2*H → Jc X H ≤ C*X^2*Real.log (2*X)^2) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 1 ≤ h →
      (∑ m ∈ Finset.Icc 1 h, (prefixE m)^2) ≤ C*(h:ℝ)^2*Real.log (2*h)^2 := by
  obtain ⟨C,hC,hc⟩ := hJ
  have he : 0 ≤ edgeE 100 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  obtain ⟨A,hA,hA'⟩ : ∃ A : ℝ, 0 ≤ A ∧ edgeE 100 ≤ A := ⟨edgeE 100,he,le_rfl⟩
  let D := 1000*C + A / Real.log 2^2
  have hd : 0 < D := by unfold D; positivity
  have hd' : 1000*C ≤ D := le_add_of_nonneg_right (by positivity)
  refine ⟨D,hd,?_⟩
  intro h
  rw [mul_assoc]
  change 1 ≤ h → edgeE h ≤ D*escale h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro hh
    by_cases hsmall : h ≤ 100
    · have he' : A ≤ D*Real.log 2^2 := by
        rw [← div_le_iff₀ (by positivity)]
        exact le_add_of_nonneg_left (by positivity)
      have hl' : Real.log 2^2 ≤ escale h := by
        simpa [escale] using escale_up (n:=1) (h:=h) le_rfl hh 1
          (by simpa using (show (1:ℝ) ≤ h by exact_mod_cast hh))
      exact (edgeE_mono hsmall).trans (hA'.trans (he'.trans (mul_le_mul_of_nonneg_left hl' hd.le)))
    let k := h/3+1
    let n := 2*k-1
    have hk : 2 ≤ k := by unfold k; omega
    have hnh : n < h := by unfold n k;omega
    have hn : 1 ≤ n := by unfold n;omega
    have hstep := edge_step (h:=h) (k:=k) (by omega) (by unfold k;omega)
    have hfactor : (n:ℝ) ≤ 17/25*(h:ℝ) := by
      have : 25*n ≤ 17*h := by unfold n k;omega
      have h' : 25*(n:ℝ) ≤ 17*(h:ℝ) := by exact_mod_cast this
      linarith
    have hmid := (ih n hnh hn).trans
      (mul_le_mul_of_nonneg_left (escale_up hn hnh.le _ hfactor) hd.le)
    have hk0 : (2:ℝ) ≤ k := by exact_mod_cast hk
    have hhJ : Jc k k ≤ C*escale h := by
      have h₁ : Jc k k ≤ C*escale k := by
        rw [escale,← mul_assoc]
        exact hc k k hk0 (by linarith) le_rfl (by linarith)
      have h₂ : escale k ≤ escale h := by
        have hkh : k ≤ h := by unfold k;omega
        simpa using escale_up (by omega : 1 ≤ k) hkh 1
          (by simpa using (show (k:ℝ) ≤ h by exact_mod_cast hkh))
      exact h₁.trans (mul_le_mul_of_nonneg_left h₂ hC.le)
    have h0 : 0 ≤ escale h := by unfold escale; positivity
    change edgeE h ≤ 17/8 * edgeE n + 9*Jc k k at hstep
    linarith [mul_le_mul_of_nonneg_right hd' h0, mul_nonneg hC.le h0]

end ZUpper
end
end

section
noncomputable section
namespace ZLayer
open Finset

/- The discrete primitive E vanishes at the lower end.  Left-shifting its
   argument therefore shifts a convolution without any boundary correction. -/
def diff (E : ℕ → ℝ) (h m : ℕ) := E m - E (m-h)

def box (E : ℕ → ℝ) (N h : ℕ) :=
  (∑ m ∈ range (N+1), diff E h m * E (N-m)) / (h : ℝ)

def mass (E : ℕ → ℝ) (N h : ℕ) := ∑ m ∈ range (N+1), diff E h m ^ 2

variable {E : ℕ → ℝ}

lemma shift_eq (hE : E 0 = 0) (N h : ℕ) :
    (∑ m ∈ range (N+1), diff E h (m-h) * E (N-m)) =
      ∑ m ∈ range (N+1), diff E h m * E (N-m-h) := by
  let f (m : ℕ) := diff E h (m-h) * E (N-m)
  have hr : ∑ m ∈ range h, f (N+1+m) = 0 :=
    Finset.sum_eq_zero fun m _ => by simp [f, show N-(N+1+m) = 0 by omega,hE]
  have hl : ∑ m ∈ range h, f m = 0 := Finset.sum_eq_zero fun m hm => by
    simp [f, Nat.sub_eq_zero_of_le (mem_range.mp hm).le,diff]
  have he := sum_range_add f (N+1) h
  rw [hr,add_zero,add_comm (N+1) h,sum_range_add,hl,zero_add] at he
  refine he.symm.trans (Finset.sum_congr rfl ?_)
  intro m _
  simp only [f, Nat.add_sub_cancel_left, show N-(h+m) = N-m-h by omega]

lemma reflected (f : ℕ → ℝ) (N : ℕ) :
    |∑ m ∈ range (N+1), f m * f (N-m)| ≤ ∑ m ∈ range (N+1), f m ^ 2 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ m ∈ range (N+1), ((f m)^2 + (f (N-m))^2) / 2 := by
      apply sum_le_sum
      intro m _
      rw [abs_mul]
      nlinarith [sq_nonneg (|f m| - |f (N-m)|),sq_abs (f m),sq_abs (f (N-m))]
    _ = _ := by
      rw [← sum_div,sum_add_distrib]
      have ht := sum_range_reflect (fun n => (f n)^2) (N+1)
      simp only [Nat.add_sub_cancel] at ht
      rw [ht]
      ring

lemma one_step (hE : E 0 = 0) (N h : ℕ) (hh : 0 < h) :
    |box E N h - box E N (2*h)| ≤ mass E N h / (2*h) := by
  have hz : (0:ℝ) < h := by exact_mod_cast hh
  have hr : (∑ m ∈ range (N+1), diff E (2*h) m * E (N-m)) =
      (∑ m ∈ range (N+1), diff E h m * E (N-m)) +
      ∑ m ∈ range (N+1), diff E h (m-h) * E (N-m) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro m _
    simp only [diff, show m-h-h = m-2*h by omega]
    ring
  have he : box E N h - box E N (2*h) =
      (∑ m ∈ range (N+1), diff E h m * diff E h (N-m))/(2*h) := by
    unfold box
    rw [hr,shift_eq hE]
    have ht : (∑ m ∈ range (N+1), diff E h m * diff E h (N-m)) =
        (∑ m ∈ range (N+1), diff E h m * E (N-m)) -
        ∑ m ∈ range (N+1), diff E h m * E (N-m-h) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro m _
      rw [← mul_sub]
      rfl
    rw [ht,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (show (0:ℝ)<2*h by positivity)]
  exact div_le_div_of_nonneg_right (reflected (diff E h) N) (by positivity)

lemma decompose (hE : E 0 = 0) {N k : ℕ} (hk : N ≤ 2^k) :
    |box E N 1| ≤ (∑ m ∈ range (N+1), E m ^ 2) / ((2:ℝ)^k) +
        ∑ i ∈ range k, mass E N (2^i)/(2*(2:ℝ)^i) := by
  have hlast : |box E N (2^k)| ≤ (∑ m ∈ range (N+1), E m ^ 2) / ((2:ℝ)^k) := by
    have he : (∑ m ∈ range (N+1), diff E (2^k) m * E (N-m)) =
        ∑ m ∈ range (N+1), E m * E (N-m) := by
      apply sum_congr rfl
      intro m hm
      have h : m ≤ 2^k := le_trans (Nat.le_of_lt_succ (mem_range.mp hm)) hk
      simp only [diff, Nat.sub_eq_zero_of_le h, hE,sub_zero]
    rw [box,he,Nat.cast_pow,Nat.cast_ofNat,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^k)]
    exact div_le_div_of_nonneg_right (reflected E N) (by positivity)
  have he := sum_range_sub' (fun i => box E N (2^i)) k
  simp only [pow_zero] at he
  have hw : |box E N 1 - box E N (2^k)| ≤
      ∑ i ∈ range k, mass E N (2^i)/(2*(2:ℝ)^i) := by
    rw [← he]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i _
    simpa only [pow_succ',Nat.cast_pow,Nat.cast_ofNat] using one_step hE N (2^i) (by positivity)
  have ha := abs_add_le (box E N 1 - box E N (2^k)) (box E N (2^k))
  rw [sub_add_cancel] at ha
  linarith

end ZLayer
end
end

section
noncomputable section
namespace ZLayer
open MeasureTheory Finset ZUpper

def err (k : ℕ) := ∑ m ∈ Icc 1 k, (ArithmeticFunction.vonMangoldt m - 1)
def inc (h k : ℕ) := (err (k+h) - err k)^2

lemma err_zero : err 0 = 0 := by simp [err]
lemma err_repr (k : ℕ) :
    err k = (∑ m ∈ Icc 1 k, ArithmeticFunction.vonMangoldt m) - k := by
  simp [err, sum_sub_distrib, Nat.card_Icc]

def grid (N r : ℕ) : ℝ := (N:ℝ)/2^r
def rows (N : ℕ) := (range N).filter (fun r => 2 ≤ grid N r)
def wid (N h : ℕ) := (rows N).filter (fun r => (h:ℝ) ≤ grid N r)
def stair (h : ℕ) (x : ℝ) := inc h ⌊x⌋₊

lemma stair_int (h : ℕ) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (stair h) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hm : Measurable (stair h) := (measurable_of_countable (inc h)).comp Nat.measurable_floor
  have hi : IntegrableOn (fun _ : ℝ => ∑ j ∈ range (⌊b⌋₊+1), ‖inc h j‖)
      (Set.Icc a b) volume := integrableOn_const (by rw [Real.volume_Icc];exact ENNReal.ofReal_ne_top)
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact single_le_sum (f:=fun j => ‖inc h j‖) (fun _ _ => norm_nonneg _)
    (mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hx.2)))

lemma stair_J (h : ℕ) {X : ℝ} (hx : 0 ≤ X) :
    Jc X (h:ℝ) = ∫ x in X..2*X, stair h x := by
  unfold Jc
  dsimp only
  rw [intervalIntegral.integral_of_le (by linarith : X ≤ 2*X),← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx'
  have h0 : 0 ≤ x := hx.trans hx'.1
  dsimp only [stair, inc]
  rw [Nat.floor_add_natCast h0,err_repr,err_repr,Nat.cast_add]
  ring

lemma stair_unit (h n : ℕ) :
    (∫ x in (n:ℝ)..↑(n+1:ℕ), stair h x) = inc h n := by
  push_cast
  rw [intervalIntegral.integral_of_le (by linarith : (n:ℝ) ≤ n+1),
    ← integral_Ico_eq_integral_Ioc]
  have he : Set.EqOn (stair h) (fun _ => inc h n) (Set.Ico (n:ℝ) (n+1)) := by
    intro x hx
    simp only [stair,Nat.floor_eq_on_Ico n x hx]
  rw [setIntegral_congr_fun measurableSet_Ico he,setIntegral_const,Real.volume_real_Ico]
  simp

lemma stair_sum (h a b : ℕ) (hab : a ≤ b) :
    (∑ m ∈ Ico a b, inc h m) = ∫ x in (a:ℝ)..(b:ℝ), stair h x := by
  have hi (n : ℕ) : (∑ m ∈ range n, inc h m) = ∫ x in (0:ℝ)..(n:ℝ), stair h x := by
    simp_rw [← stair_unit h]
    simpa only [Nat.cast_zero] using
      (intervalIntegral.sum_integral_adjacent_intervals (f:=stair h) (μ:=volume)
        (a:=fun k : ℕ => (k:ℝ)) (n:=n) (fun k _ => stair_int h (by simp)))
  rw [sum_Ico_eq_sub _ hab,hi,hi]
  exact sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
    (stair_int h (Nat.cast_nonneg a)) (stair_int h (by exact_mod_cast hab : (a:ℝ) ≤ b))).symm

lemma Jc_nonneg (X H : ℝ) : 0 ≤ Jc X H := integral_nonneg (fun _ => sq_nonneg _)

lemma grid_mono (N : ℕ) : Antitone (grid N) := by
  intro a b hab
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hab)

lemma grid_le (N r : ℕ) : grid N r ≤ (N:ℝ) := by
  simpa [grid] using grid_mono N (Nat.zero_le r)

lemma grid_sum (N h k : ℕ) :
    (∑ r ∈ range (k+1), Jc (grid N r) (h:ℝ)) =
       ∫ x in grid N k..2*N, stair h x := by
  have hpos (r : ℕ) : 0 ≤ grid N r := by unfold grid; positivity
  induction k with
  | zero => simp [grid,stair_J h (Nat.cast_nonneg N)]
  | succ k ih =>
    have ht : 2*grid N (k+1) = grid N k := by
      unfold grid
      rw [pow_succ]
      field_simp
    rw [sum_range_succ,ih,stair_J h (hpos _),ht,add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (stair_int h (grid_mono N (Nat.le_succ k))) (stair_int h (by linarith [grid_le N k]))

lemma far_bound (N h : ℕ) (hh : 1 ≤ h) :
    (∑ m ∈ Ico (4*h) N, inc h m) ≤ ∑ r ∈ wid N h, Jc (grid N r) (h:ℝ) := by
  by_cases hs : 4*h ≤ N
  · have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
    have hn : 4*(h:ℝ) ≤ N := by exact_mod_cast hs
    obtain ⟨k,hl,hu⟩ := exists_nat_pow_near
      (show (1:ℝ) ≤ (N:ℝ)/(2*h) by rw [le_div_iff₀ (by positivity)];linarith)
      (by norm_num : (1:ℝ)<2)
    rw [le_div_iff₀ (by positivity)] at hl
    rw [div_lt_iff₀ (by positivity),pow_succ] at hu
    have hl' : 2*(h:ℝ) ≤ grid N k := by
      rw [grid,le_div_iff₀ (by positivity),mul_comm]
      exact hl
    have hu' : grid N k ≤ ↑(4*h:ℕ) := by
      rw [grid,div_le_iff₀ (by positivity)]
      push_cast
      linarith
    have hk : k < N := by
      have hx : (2:ℝ)^k ≤ N := by nlinarith [show 0 < (2:ℝ)^k by positivity]
      exact lt_of_lt_of_le (Nat.lt_two_pow_self (n:=k)) (by exact_mod_cast hx)
    have hsub : range (k+1) ⊆ wid N h := by
      intro r hr
      have hr' := Nat.le_of_lt_succ (mem_range.mp hr)
      have ht := hl'.trans (grid_mono N hr')
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt hr' hk),by linarith⟩,
        by linarith⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => Jc_nonneg _ _))
    rw [grid_sum,stair_sum _ _ _ hs]
    exact intervalIntegral.integral_mono_interval hu' (by exact_mod_cast hs)
      (by linarith) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (stair_int h (by linarith [grid_le N k]))
  · rw [Ico_eq_empty_of_le (by omega : N ≤ 4*h),sum_empty]
    exact sum_nonneg fun _ _ => Jc_nonneg _ _

end ZLayer
end
end

section
noncomputable section
namespace ZLayer
open Finset ZUpper

lemma err_range {n : ℕ} :
    (∑ m ∈ range (n+1), err m ^ 2) = ∑ m ∈ Icc 1 n, err m ^ 2 := by
  rw [sum_range_succ',err_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
  apply sum_bij (fun m _ => m+1)
  · intro m hm
    simp only [mem_range] at hm
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro m _ k _ he
    omega
  · intro m hm
    obtain ⟨_,_⟩ := mem_Icc.mp hm
    exact ⟨m-1,mem_range.mpr (by omega),by omega⟩
  · intros
    rfl

lemma err_trunc (n h : ℕ) :
    (∑ m ∈ range n, err (m-h)^2) ≤ ∑ m ∈ range n, err m^2 := by
  apply (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left n h))
    (fun m _ _ => sq_nonneg (err (m-h)))).trans
  rw [sum_range_add]
  have hl : (∑ m ∈ range h, err (m-h)^2) = 0 := by
    apply sum_eq_zero
    intro m hm
    rw [Nat.sub_eq_zero_of_le (mem_range.mp hm).le,err_zero]
    norm_num
  simp only [hl,zero_add,Nat.add_sub_cancel_left,le_refl]

lemma mass_near (n h : ℕ) :
    (∑ m ∈ range n, diff err h m^2) ≤ 4 * ∑ m ∈ Icc 1 n, err m^2 := by
  have hu : (∑ m ∈ range n, err m^2) ≤ ∑ m ∈ Icc 1 n, err m^2 := by
    rw [← err_range]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ _)) fun _ _ _ => sq_nonneg _
  calc
    _ ≤ ∑ m ∈ range n, (2 * err m^2 + 2 * err (m-h)^2) := by
      apply sum_le_sum
      intro m _
      unfold diff
      nlinarith [sq_nonneg (err m + err (m-h))]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      linarith [err_trunc n h]

lemma mass_split (N h : ℕ) (hh : 1 ≤ h) :
    mass err N h ≤ 4 * (∑ m ∈ Icc 1 (5*h), err m^2) +
      ∑ r ∈ wid N h, Jc (grid N r) (h:ℝ) := by
  let f := fun m => diff err h m ^ 2
  have hsub : range (N+1) ⊆ range (5*h) ∪ Ico (4*h+h) (N+h) := by
    intro m hm
    simp only [mem_range,mem_Ico,mem_union] at hm ⊢
    omega
  have hu : (∑ m ∈ range (N+1), f m) ≤ ∑ m ∈ range (5*h) ∪ Ico (4*h+h) (N+h), f m :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have hd : Disjoint (range (5*h)) (Ico (4*h+h) (N+h)) := by
    apply disjoint_left.mpr
    intro m hm hmem
    simp only [mem_range,mem_Ico] at hm hmem
    omega
  rw [sum_union hd, ← sum_Ico_add' f] at hu
  have he : (∑ m ∈ Ico (4*h) N, f (m+h)) = ∑ m ∈ Ico (4*h) N, inc h m := by
    simp only [f,diff,inc,Nat.add_sub_cancel]
  rw [he] at hu
  exact hu.trans (add_le_add (mass_near (5*h) h) (far_bound N h hh))

lemma log_bound {x y : ℝ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hxy : y ≤ 10*x) :
    Real.log y^2 ≤ 25*Real.log x^2 := by
  have ha : y ≤ x^5 := by
    apply hxy.trans
    rw [show (5:ℕ) = 4+1 by rfl,pow_succ]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (10:ℝ) ≤ 2^4).trans
      (pow_le_pow_left₀ (by norm_num) hx 4)) (by linarith)
  have hb := Real.log_le_log (by linarith : 0 < y) ha
  rw [Real.log_pow] at hb
  norm_num at hb
  nlinarith [pow_le_pow_left₀ (Real.log_nonneg hy) hb 2]

def EdgeControl (C : ℝ) :=
  ∀ h : ℕ, 1 ≤ h → (∑ m ∈ Icc 1 h, err m^2) ≤ C*(h:ℝ)^2*Real.log (2*h)^2

lemma mass_bound {C : ℝ} (hC : 0 < C) (he : EdgeControl C) {N h : ℕ}
    (hn : 2 ≤ N) (hh : 1 ≤ h) (hhn : h ≤ N) :
    mass err N h / (2*(h:ℝ)) ≤
      1250*C*(h:ℝ)*Real.log N^2 + ∑ r ∈ wid N h, Jc (grid N r) (h:ℝ)/h := by
  have hn' : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hhn' : (h:ℝ) ≤ N := by exact_mod_cast hhn
  have ht := (mass_split N h hh).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (he (5*h) (by omega)) (by norm_num : (0:ℝ) ≤ 4)) _)
  push_cast at ht
  have hl := log_bound hn' (y:=2*(5*h)) (by linarith) (by linarith)
  rw [← sum_div,div_le_iff₀ (by positivity)]
  apply ht.trans
  have hz : 0 ≤ ∑ r ∈ wid N h, Jc (grid N r) (h:ℝ) := sum_nonneg fun _ _ => Jc_nonneg _ _
  have hpos : (0:ℝ) < h := by linarith
  rw [add_mul,show (∑ r ∈ wid N h, Jc (grid N r) (h:ℝ))/(h:ℝ)*(2*h) =
       2*(∑ r ∈ wid N h, Jc (grid N r) (h:ℝ)) by field_simp]
  linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ C*(h:ℝ)^2)]

lemma terminal {C : ℝ} (hC : 0 < C) (he : EdgeControl C) {N k : ℕ}
    (hn : 2 ≤ N) (hk : N ≤ 2^k) :
    (∑ m ∈ range (N+1), err m^2) / (2:ℝ)^k ≤ 25*C*N*Real.log N^2 := by
  have hn' : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hk' : (N:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hk
  have hl := log_bound hn' (y:=2*N) (by linarith) (by linarith)
  rw [err_range,div_le_iff₀ (by positivity)]
  refine (he N (by omega)).trans ?_
  refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ C*(N:ℝ)^2)).trans ?_
  convert mul_le_mul_of_nonneg_left hk' (by positivity : 0 ≤ 25*C*N*Real.log N^2) using 1
  ring

end ZLayer
end
end

section
noncomputable section
namespace ZLayer
open Finset ZUpper

def bag (N : ℕ) := ∑ r ∈ rows N, grid N r*(A (grid N r) + A (2*grid N r))

lemma bag_nonneg (N : ℕ) : 0 ≤ bag N := by
  apply sum_nonneg
  intro r hr
  have hx : 2 ≤ grid N r := (mem_filter.mp hr).2
  exact mul_nonneg (by linarith) (add_nonneg (A_nonneg hx) (A_nonneg (by linarith)))

lemma cross (N k : ℕ) :
    (∑ i ∈ range k, ∑ r ∈ wid N (2^i), Jc (grid N r) ((2^i:ℕ):ℝ)/((2^i:ℕ):ℝ)) =
    ∑ r ∈ rows N, ∑ i ∈ (range k).filter (fun i => (2:ℝ)^i ≤ grid N r),
        Jc (grid N r) ((2:ℝ)^i)/(2:ℝ)^i := by
  simp only [wid,Nat.cast_pow,Nat.cast_ofNat,sum_filter]
  rw [sum_comm]

lemma row_logs {N : ℕ} (hn : 2 ≤ N) :
    (∑ r ∈ rows N, Real.log (2*grid N r)^2) ≤ 25*(N:ℝ)*Real.log N^2 := by
  have hn' : 2 ≤ (N:ℝ) := by exact_mod_cast hn
  have hc : (↑(rows N).card:ℝ) ≤ N := by
    exact_mod_cast (card_le_card (filter_subset (fun r => 2 ≤ grid N r) (range N))).trans_eq
      (card_range N)
  calc
    _ ≤ ∑ _r ∈ rows N, 25*Real.log N^2 := by
      apply sum_le_sum
      intro r hr
      have hx : 2 ≤ grid N r := (mem_filter.mp hr).2
      exact log_bound hn' (by linarith) (by linarith [grid_le N r])
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (Real.log N))]

def JControl (C : ℝ) :=
  ∀ (X : ℝ) (N : ℕ), 2 ≤ X →
    (∑ i ∈ (range N).filter (fun i => (2:ℝ)^i ≤ X), Jc X ((2:ℝ)^i)/(2:ℝ)^i) ≤
      C * (Real.log (2*X)^2 + X * (A X + A (2*X)))

lemma cross_bound {N : ℕ} (hn : 2 ≤ N) (k : ℕ) {C : ℝ} (hC : 0 < C) (hc : JControl C) :
    (∑ i ∈ range k, ∑ r ∈ wid N (2^i), Jc (grid N r) ((2^i:ℕ):ℝ)/((2^i:ℕ):ℝ)) ≤
       C * (25*(N:ℝ)*Real.log N^2 + bag N) := by
  rw [cross]
  apply (sum_le_sum (fun r hr => hc (grid N r) k (mem_filter.mp hr).2)).trans
  rw [← mul_sum,sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (row_logs hn) le_rfl) hC.le

lemma levels_bound {N k : ℕ} (hn : 2 ≤ N) (hk : 2^k ≤ N)
    {C : ℝ} (hC : 0 < C) (he : EdgeControl C) {D : ℝ} (hD : 0 < D) (hc : JControl D) :
    (∑ i ∈ range (k+1), mass err N (2^i)/(2*(2:ℝ)^i)) ≤
       2500*C*N*Real.log N^2 + D * (25*(N:ℝ)*Real.log N^2 + bag N) := by
  have hm (i : ℕ) (hi : i ∈ range (k+1)) :
      mass err N (2^i)/(2*(2:ℝ)^i) ≤ 1250*C*(2:ℝ)^i*Real.log N^2 +
        ∑ r ∈ wid N (2^i), Jc (grid N r) ((2^i:ℕ):ℝ)/((2^i:ℕ):ℝ) := by
    have hip : 2^i ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_of_lt_succ (mem_range.mp hi))).trans hk
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      mass_bound hC he hn (Nat.one_le_two_pow (n:=i)) hip
  refine (sum_le_sum hm).trans ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  refine add_le_add ?_ (cross_bound hn (k+1) hD hc)
  have hgeom : (∑ i ∈ range (k+1), (2:ℝ)^i) ≤ 2*N := by
    have hk' : (2:ℝ)^k ≤ N := by exact_mod_cast hk
    rw [geom_sum_eq (by norm_num : (2:ℝ) ≠ 1),pow_succ]
    linarith
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hgeom hC.le]

def ZZ (n : ℕ) := ArithmeticFunction.vonMangoldt n - 1
def tri (N : ℕ) := ∑ n ∈ Icc 1 N, ZZ n * ∑ m ∈ Icc 1 (N-n), ZZ m

lemma box_one (N : ℕ) : box err N 1 = tri N := by
  have hd (m : ℕ) : diff err 1 (m+1) = ZZ (m+1) := by
    rw [diff,Nat.add_sub_cancel]
    unfold err
    rw [sum_Icc_succ_top (by omega : 1 ≤ m+1)]
    unfold ZZ
    ring
  unfold box tri
  rw [Nat.cast_one,div_one,sum_range_succ']
  simp only [diff, Nat.zero_sub,sub_self,zero_mul,add_zero]
  change (∑ m ∈ range N, diff err 1 (m+1) * err (N-(m+1))) = _
  apply sum_bij (fun m _ => m+1)
  · intro m hm
    simp only [mem_range] at hm
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro m _ k _ he
    omega
  · intro m hm
    obtain ⟨_,_⟩ := mem_Icc.mp hm
    exact ⟨m-1,mem_range.mpr (by omega),by omega⟩
  · intro m _
    rw [hd]
    rfl

theorem integrated (hRH : RiemannHypothesis) {C : ℝ} (hC : 0 < C) (he : EdgeControl C) :
    ∃ W : ℝ, 0 < W ∧ ∀ N : ℕ, 2 ≤ N → |tri N| ≤ W*((N:ℝ)*Real.log N^2 + bag N) := by
  obtain ⟨D,hD,hj⟩ := dtotal hRH
  refine ⟨2525*C+25*D,by positivity,?_⟩
  intro N hn
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (by omega : 1 ≤ N) (by decide : (1:ℕ) < 2)
  rw [← box_one]
  apply (decompose err_zero hk'.le).trans
  apply (add_le_add (terminal hC he hn hk'.le) (levels_bound hn hk hC he hD hj)).trans
  linarith [mul_nonneg hC.le (bag_nonneg N),mul_nonneg hD.le (bag_nonneg N)]

end ZLayer
end
end

theorem ZUpper.Cut.d02d_reduction :
RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
let F : ℝ → ℝ → ℝ := fun x T =>
 ∑ᶠ y : ℝ, if 0 < y ∧ y ≤ T then
  (∑ᶠ z : ℝ, if 0 < z ∧ z ≤ T then
   ((mult y*mult z:ℕ):ℝ)*4/(4+(y-z)^2)*Real.cos ((y-z)*Real.log x) else 0)
 else 0
(∀ T : ℝ, 0 ≤ T → ∃ Γ : Finset ℝ, full (Set.Ioc 0 T) Γ) ∧
let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
let T : ℕ → ℝ := fun N =>
  ∑ n ∈ Finset.Icc 1 N, z n * ∑ m ∈ Finset.Icc 1 (N-n), z m
let levels : ℝ → Finset ℕ := fun x => Finset.range (⌊Real.logb 2 (2*x^2)⌋₊+1)
let A : ℝ → ℝ := fun x => ∑ m ∈ levels x,
 (F x ((2:ℝ)^m)/(2:ℝ)^m + ∫ t in ((2:ℝ)^m)..((2:ℝ)^(m+1)), F x t/t^2)
(∀ x : ℝ, 2 ≤ x → ∀ m ∈ levels x, IntervalIntegrable (fun t => F x t/t^2)
 MeasureTheory.volume ((2:ℝ)^m) ((2:ℝ)^(m+1))) ∧
∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
 let X : ℕ → ℝ := fun r => (N:ℝ)/(2:ℝ)^r
 |T N| ≤ C*((N:ℝ)*Real.log N^2+
   ∑ r ∈ (Finset.range N).filter (fun r => 2 ≤ X r), X r*(A (X r)+A (2*X r))) := by
  intro hRH
  refine ⟨(Conjectures.TriangleLogSaving.D02aV2 hRH).1, ?_⟩
  refine ⟨fun x hx m hm => ZUpper.A_int hx m hm, ?_⟩
  obtain ⟨C,hC,he⟩ := ZUpper.edge (ZUpper.jlarge hRH)
  exact ZLayer.integrated hRH hC he



/- The low range is bounded by the unit-interval multiplicity estimate
   in D02dV2.  For the main blocks we use the assumed pair correlation
   bound.  There are at most two final dyadic blocks outside its range. -/

noncomputable section
namespace ZUpper.Cut
open Finset MeasureTheory

def θ (x : ℝ) := Real.log x ^ (2/3:ℝ)
def top (x : ℝ) := ⌊Real.logb 2 (2*x^2)⌋₊
def blocks (x : ℝ) := range (top x + 1)
def B (m : ℕ) := (2:ℝ)^m
def entry (x : ℝ) (m : ℕ) := F x (B m)/B m + ∫ t in B m..B (m+1), F x t/t^2
def good (P : ℝ) := ∀ x T : ℝ, 2 ≤ x → Real.exp (θ x) ≤ T → T ≤ x^2 →
  F x T ≤ P*T*Real.log x

lemma lx {x : ℝ} (hx : 2 ≤ x) : 1/2 ≤ Real.log x := by
  linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hx]

lemma lx0 {x : ℝ} (hx : 2 ≤ x) : 0 ≤ Real.log x := by linarith [lx hx]

lemma theta_cube {x : ℝ} (hx : 2 ≤ x) : θ x ^ 3 = Real.log x ^ 2 := by
  unfold θ
  rw [← Real.rpow_mul_natCast (lx0 hx)]
  norm_num

lemma theta_lower {x : ℝ} (hx : 2 ≤ x) : 1/2 ≤ θ x := by
  have h0 : 0 ≤ θ x := Real.rpow_nonneg (lx0 hx) _
  by_contra! hh
  have h3 := pow_lt_pow_left₀ hh h0 (show 3 ≠ (0:ℕ) by decide)
  rw [theta_cube hx] at h3
  nlinarith [lx hx]

lemma uniformize {P x₀ : ℝ} (hp : 0 < P) (h0 : 2 ≤ x₀)
    (h : ∀ x T : ℝ, x₀ ≤ x → Real.exp (θ x) ≤ T → T ≤ x^2 →
      F x T ≤ P*T*Real.log x) : ∃ D : ℝ, 0 < D ∧ good D := by
  have hm := crudeC_pos
  have hl₀ := lx0 h0
  refine ⟨P + 9*crudeC*Real.log x₀,by positivity, ?_⟩
  intro x T hx ht htx
  have h1 : 1 ≤ T := (Real.one_le_exp (by linarith [theta_lower hx])).trans ht
  have ht0 : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  have hl := lx0 hx
  by_cases hxx : x₀ ≤ x
  · apply (h x T hxx ht htx).trans
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have hlu : Real.log x ≤ Real.log x₀ := Real.log_le_log hx0 (not_le.mp hxx).le
  have hlt : Real.log (2*T) ≤ 3 * Real.log x := by
    have h2 := Real.log_le_log (by positivity : 0 < 2*T)
      (show 2*T ≤ x^3 from (show 2*T ≤ 2*x^2 by linarith).trans
        (by rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]))
    rw [Real.log_pow,Nat.cast_ofNat] at h2
    exact h2
  have hlt0 : 0 ≤ Real.log (2*T) := Real.log_nonneg (by linarith)
  calc
    _ ≤ crudeC*T*Real.log (2*T)^2 := f_crude x h1
    _ ≤ crudeC*T*(3*Real.log x)^2 := by gcongr
    _ = (9*crudeC*Real.log x)*T*Real.log x := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hl
      apply mul_le_mul_of_nonneg_right _ ht0.le
      exact le_add_of_nonneg_of_le hp.le (mul_le_mul_of_nonneg_left hlu (by positivity))

lemma block_ge (m : ℕ) : 1 ≤ B m := one_le_pow₀ (by norm_num)

lemma block_pos (m : ℕ) : 0 < B m := lt_of_lt_of_le one_pos (block_ge m)

lemma block_succ (m : ℕ) : B (m+1) = 2 * B m := by unfold B; ring

lemma cap {x : ℝ} (hx : 2 ≤ x) : B (top x) ≤ 2*x^2 := by
  have h0 : 1 ≤ 2*x^2 := by nlinarith
  have hp := Nat.floor_le (Real.logb_nonneg (by norm_num : (1:ℝ)<2) h0)
  have hq := (Real.le_logb_iff_rpow_le (by norm_num) (by linarith : 0 < 2*x^2)).mp hp
  rw [Real.rpow_natCast] at hq
  exact hq

lemma cap_mem {x : ℝ} (hx : 2 ≤ x) {m : ℕ} (hm : m ∈ blocks x) : B m ≤ 2*x^2 :=
  (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.le_of_lt_succ (mem_range.mp hm))).trans (cap hx)

lemma count_all {x : ℝ} (hx : 2 ≤ x) : ((blocks x).card:ℝ) ≤ 8*Real.log x := by
  have hx0 : 0 < x := by linarith
  have h := Real.log_le_log (block_pos _) (cap hx)
  unfold B at h
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Nat.cast_ofNat] at h
  rw [blocks,card_range,Nat.cast_succ]
  nlinarith [lx hx,Real.log_le_log (by norm_num) hx,
    Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) (top x)]

lemma count_small {x : ℝ} (hx : 2 ≤ x) :
    ((#((blocks x).filter (fun m => B m < Real.exp (θ x)))) : ℝ) ≤ 4*θ x := by
  have h : (blocks x).filter (fun m => B m < Real.exp (θ x)) ⊆ range (⌊2*θ x⌋₊+1) := by
    intro m hm
    have h1 := Real.log_lt_log (block_pos m) (mem_filter.mp hm).2
    unfold B at h1
    rw [Real.log_pow, Real.log_exp] at h1
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) m]
  apply (Nat.cast_le.mpr (card_le_card h)).trans
  rw [card_range,Nat.cast_succ]
  linarith [theta_lower hx, Nat.floor_le (by linarith [theta_lower hx] : 0 ≤ 2*θ x)]

lemma count_large {x : ℝ} (hx : 2 ≤ x) :
    ((#((blocks x).filter (fun m => x^2 < 2*B m))) : ℝ) ≤ 2 := by
  have h : (blocks x).filter (fun m => x^2 < 2*B m) ⊆ Icc (top x - 1) (top x) := by
    intro m hm
    obtain ⟨hm,hv⟩ := mem_filter.mp hm
    have ht : B (top x) < B (m+2) := by
      rw [block_succ,block_succ]
      linarith [cap hx]
    have hk := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp ht
    have hl : m < top x + 1 := mem_range.mp hm
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  apply (Nat.cast_le.mpr (card_le_card h)).trans
  rw [Nat.card_Icc]
  exact_mod_cast (show top x + 1 - (top x - 1) ≤ 2 by omega)

lemma entry_upper {x R : ℝ} (hr : 0 ≤ R) {m : ℕ}
    (hi : IntervalIntegrable (fun t => F x t/t^2) volume (B m) (B (m+1)))
    (h : ∀ t ∈ Set.Icc (B m) (2*B m), F x t ≤ R * t) :
    entry x m ≤ 2*R := by
  have hb := block_pos m
  have h2 : B m ≤ 2*B m := by linarith
  have h3 : F x (B m) / B m ≤ R := (div_le_iff₀ hb).mpr (h _ ⟨le_rfl,h2⟩)
  unfold entry
  rw [block_succ] at hi ⊢
  rw [two_mul R]
  refine add_le_add h3 ?_
  calc
    _ ≤ ∫ _t in B m..2*B m, R / B m := by
      apply intervalIntegral.integral_mono_on h2 hi intervalIntegrable_const
      intro t ht
      have ht0 := hb.trans_le ht.1
      calc
        F x t/t^2 ≤ (R*t)/t^2 := by gcongr; exact h _ ht
        _ = R / t := by field_simp
        _ ≤ R / B m := div_le_div_of_nonneg_left hr hb ht.1
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; field_simp; ring

lemma small_entry {x : ℝ} (hx : 2 ≤ x) {m : ℕ}
    (hi : IntervalIntegrable (fun t => F x t/t^2) volume (B m) (B (m+1)))
    (hm : B m < Real.exp (θ x)) :
    entry x m ≤ 50 * crudeC * θ x ^ 2 := by
  have hθ := theta_lower hx
  have hc := crudeC_pos
  apply (entry_upper (show 0 ≤ 25*crudeC*θ x^2 by positivity) hi ?_).trans_eq (by ring)
  intro t ht
  have ht1 := (block_ge m).trans ht.1
  have ht0 : 0 < t := by linarith
  have hl : 0 ≤ Real.log (2*t) := Real.log_nonneg (by linarith)
  have hl' : Real.log (2*t) ≤ 5 * θ x := by
    have hh := Real.log_le_log (by positivity : 0 < 2*t)
      (show 2*t ≤ 4*Real.exp (θ x) by linarith [ht.2])
    rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by positivity), Real.log_exp,
      show (4:ℝ) = 2^2 by norm_num, Real.log_pow, Nat.cast_ofNat] at hh
    linarith [Real.log_two_lt_d9]
  refine (f_crude x ht1).trans ?_
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hl' 2)
    (show 0 ≤ crudeC*t by positivity)).trans_eq
  ring

lemma all_entry {x : ℝ} (hx : 2 ≤ x) {m : ℕ}
    (hi : IntervalIntegrable (fun t => F x t/t^2) volume (B m) (B (m+1)))
    (hm : m ∈ blocks x) :
    entry x m ≤ 50 * crudeC * Real.log x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hc := crudeC_pos
  apply (entry_upper (show 0 ≤ 25*crudeC*Real.log x^2 by positivity) hi ?_).trans_eq (by ring)
  intro t ht
  have ht1 := (block_ge m).trans ht.1
  have ht0 : 0 < t := by linarith
  have hl : 0 ≤ Real.log (2*t) := Real.log_nonneg (by linarith)
  have hl' : Real.log (2*t) ≤ 5 * Real.log x := by
    have hh := Real.log_le_log (by positivity : 0 < 2*t)
      (show 2*t ≤ 2^3*x^2 by linarith [ht.2,cap_mem hx hm])
    rw [Real.log_mul (by norm_num : (2:ℝ)^3 ≠ 0) (by positivity), Real.log_pow,
      Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hh
    linarith [Real.log_le_log (by norm_num) hx]
  refine (f_crude x ht1).trans ?_
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hl' 2)
    (show 0 ≤ crudeC*t by positivity)).trans_eq
  ring

def D (P : ℝ) := 16*P + 300*crudeC

lemma dyadic_cost {P : ℝ} (hp : 0 < P) (hg : good P) {x : ℝ} (hx : 2 ≤ x)
    (hI : ∀ m ∈ blocks x, IntervalIntegrable (fun t => F x t / t^2)
      volume (B m) (B (m+1))) :
    ∑ m ∈ blocks x, entry x m ≤ D P * Real.log x ^ 2 := by
  have hl := lx0 hx
  have hc := crudeC_pos
  have hs : 0 ≤ θ x := by linarith [theta_lower hx]
  let c := 2 * (P*Real.log x)
  let a := 50 * crudeC * θ x^2
  let b := 50 * crudeC * Real.log x^2
  have hc0 : 0 ≤ c := by unfold c; positivity
  have ha0 : 0 ≤ a := by unfold a; positivity
  have hb0 : 0 ≤ b := by unfold b; positivity
  calc
    _ ≤ ∑ m ∈ blocks x, (c + (if B m < Real.exp (θ x) then a else 0) +
          (if x^2 < 2*B m then b else 0)) := by
      apply sum_le_sum
      intro m hm
      by_cases h₁ : B m < Real.exp (θ x)
      · rw [ite_eq_left h₁]
        have h : entry x m ≤ a := small_entry hx (hI m hm) h₁
        split <;> linarith
      rw [ite_eq_right h₁,add_zero]
      by_cases h₂ : x^2 < 2*B m
      · rw [ite_eq_left h₂]
        have h : entry x m ≤ b := all_entry hx (hI m hm) hm
        linarith
      rw [ite_eq_right h₂,add_zero]
      apply entry_upper (by positivity) (hI m hm)
      intro t ht
      apply (hg x t hx ((le_of_not_gt h₁).trans ht.1)
        (ht.2.trans (le_of_not_gt h₂))).trans_eq
      ring
    _ = ((blocks x).card:ℝ)*c +
          (((blocks x).filter (fun m => B m < Real.exp (θ x))).card:ℝ)*a +
          (((blocks x).filter (fun m => x^2 < 2*B m)).card:ℝ)*b := by
      simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ (8*Real.log x)*c + (4*θ x)*a + 2*b :=
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_right (count_all hx) hc0)
        (mul_le_mul_of_nonneg_right (count_small hx) ha0))
        (mul_le_mul_of_nonneg_right (count_large hx) hb0))
    _ = _ := by
      unfold a b c D
      linear_combination 200 * crudeC * theta_cube hx

end ZUpper.Cut
end


noncomputable section
namespace ZUpper.Cut
open Finset MeasureTheory

def cost (x : ℝ) := ∑ m ∈ blocks x, entry x m

lemma addcost {P N x : ℝ} (hp : 0 < P) (hg : good P) (hx : 2 ≤ x) (hxn : x ≤ N)
    (hI : ∀ z : ℝ, 2 ≤ z → ∀ m ∈ blocks z, IntervalIntegrable
      (fun t => F z t / t^2) volume (B m) (B (m+1))) :
    cost x + cost (2*x) ≤ 5 * D P * Real.log N ^ 2 := by
  have hn : 2 ≤ N := hx.trans hxn
  have hx0 : 0 < x := by linarith
  have h2x : 2 ≤ 2*x := by linarith
  have hd : 0 ≤ D P := by have := crudeC_pos; unfold D; positivity
  have hln : Real.log x ≤ Real.log N := Real.log_le_log hx0 hxn
  have hlt : Real.log (2*x) ≤ 2 * Real.log N := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    linarith [Real.log_le_log (by norm_num) hn]
  refine (add_le_add (dyadic_cost hp hg hx (hI x hx))
    (dyadic_cost hp hg h2x (hI (2*x) h2x))).trans ?_
  have h := add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (lx0 hx) hln 2) hd)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (lx0 h2x) hlt 2) hd)
  exact h.trans_eq (by ring)

lemma sum_dyad (N : ℕ) :
    (∑ r ∈ (range N).filter (fun r => 2 ≤ (N:ℝ)/(2:ℝ)^r), (N:ℝ)/(2:ℝ)^r) ≤ 2*N := by
  have h (n : ℕ) : (∑ r ∈ range n, (N:ℝ)/(2:ℝ)^r) = 2*N-2*N/(2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,pow_succ]
      field_simp
      ring
  calc
    _ ≤ ∑ r ∈ range N, (N:ℝ)/(2:ℝ)^r :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ _ := by rw [h]; exact sub_le_self _ (by positivity)

lemma from_d02d (red : (
RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
let F : ℝ → ℝ → ℝ := fun x T =>
 ∑ᶠ y : ℝ, if 0 < y ∧ y ≤ T then
  (∑ᶠ z : ℝ, if 0 < z ∧ z ≤ T then
   ((mult y*mult z:ℕ):ℝ)*4/(4+(y-z)^2)*Real.cos ((y-z)*Real.log x) else 0)
 else 0
(∀ T : ℝ, 0 ≤ T → ∃ Γ : Finset ℝ, full (Set.Ioc 0 T) Γ) ∧
let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
let T : ℕ → ℝ := fun N =>
  ∑ n ∈ Finset.Icc 1 N, z n * ∑ m ∈ Finset.Icc 1 (N-n), z m
let levels : ℝ → Finset ℕ := fun x => Finset.range (⌊Real.logb 2 (2*x^2)⌋₊+1)
let A : ℝ → ℝ := fun x => ∑ m ∈ levels x,
 (F x ((2:ℝ)^m)/(2:ℝ)^m + ∫ t in ((2:ℝ)^m)..((2:ℝ)^(m+1)), F x t/t^2)
(∀ x : ℝ, 2 ≤ x → ∀ m ∈ levels x, IntervalIntegrable (fun t => F x t/t^2)
 MeasureTheory.volume ((2:ℝ)^m) ((2:ℝ)^(m+1))) ∧
∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
 let X : ℕ → ℝ := fun r => (N:ℝ)/(2:ℝ)^r
 |T N| ≤ C*((N:ℝ)*Real.log N^2+
   ∑ r ∈ (Finset.range N).filter (fun r => 2 ≤ X r), X r*(A (X r)+A (2*X r)))
)) : (
RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
let F : ℝ → ℝ → ℝ := fun x T =>
 ∑ᶠ y : ℝ, if 0 < y ∧ y ≤ T then
  (∑ᶠ z : ℝ, if 0 < z ∧ z ≤ T then
   ((mult y*mult z:ℕ):ℝ)*4/(4+(y-z)^2)*Real.cos ((y-z)*Real.log x) else 0)
 else 0
(∀ T : ℝ, 0 ≤ T → ∃ Γ : Finset ℝ, full (Set.Ioc 0 T) Γ) ∧
((∃ A x₀ : ℝ, 0 < A ∧ 2 ≤ x₀ ∧ ∀ x U : ℝ, x₀ ≤ x →
 Real.exp (Real.log x^(2/3:ℝ)) ≤ U → U ≤ x^2 → F x U ≤ A*U*Real.log x) →
let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
let T : ℕ → ℝ := fun N =>
  ∑ n ∈ Finset.Icc 1 N, z n * ∑ m ∈ Finset.Icc 1 (N-n), z m
∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → |T N| ≤ C*(N:ℝ)*Real.log N^2)
) := by
  intro rh
  obtain ⟨hS,hI,C,hc,hT⟩ := red rh
  refine ⟨hS, ?_⟩
  rintro ⟨A,x₀,ha,h0,h⟩
  obtain ⟨P,hp,hg⟩ := uniformize ha h0 h
  have hd : 0 < D P := by have := crudeC_pos; unfold D; positivity
  refine ⟨C*(1+10*D P),by positivity,?_⟩
  intro N hN
  let X := fun r : ℕ => (N:ℝ)/(2:ℝ)^r
  let s := (range N).filter (fun r => 2 ≤ X r)
  have hu : (∑ r ∈ s, X r*(cost (X r)+cost (2*X r))) ≤
      2*N * (5 * D P * Real.log (N:ℝ)^2) := by
    calc
      _ ≤ ∑ r ∈ s, X r * (5 * D P * Real.log (N:ℝ)^2) := by
        apply sum_le_sum
        intro r hr
        have hx := (mem_filter.mp hr).2
        have hxn : X r ≤ N := div_le_self (Nat.cast_nonneg _)
          (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
        exact mul_le_mul_of_nonneg_left (addcost hp hg hx hxn hI)
          (show 0 ≤ X r by linarith)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_dyad N) (by positivity)
  refine (hT N hN).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add_right hu ((N:ℝ)*Real.log N^2)) hc.le).trans_eq
    (by ring)

end ZUpper.Cut
end

theorem Conjectures.TriangleLogSaving.Z03cV2 : (
RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
let F : ℝ → ℝ → ℝ := fun x T =>
 ∑ᶠ y : ℝ, if 0 < y ∧ y ≤ T then
  (∑ᶠ z : ℝ, if 0 < z ∧ z ≤ T then
   ((mult y*mult z:ℕ):ℝ)*4/(4+(y-z)^2)*Real.cos ((y-z)*Real.log x) else 0)
 else 0
(∀ T : ℝ, 0 ≤ T → ∃ Γ : Finset ℝ, full (Set.Ioc 0 T) Γ) ∧
((∃ A x₀ : ℝ, 0 < A ∧ 2 ≤ x₀ ∧ ∀ x U : ℝ, x₀ ≤ x →
 Real.exp (Real.log x^(2/3:ℝ)) ≤ U → U ≤ x^2 → F x U ≤ A*U*Real.log x) →
let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
let T : ℕ → ℝ := fun N =>
  ∑ n ∈ Finset.Icc 1 N, z n * ∑ m ∈ Finset.Icc 1 (N-n), z m
∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → |T N| ≤ C*(N:ℝ)*Real.log N^2)
) := ZUpper.Cut.from_d02d ZUpper.Cut.d02d_reduction

