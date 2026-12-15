import Mathlib
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.Zeta.DirichletSeriesPerron
import Conjectures.EmberEdisonNumberTheory.LixiangPrimeDistribution.AnalyticNumberTheory.PrimeDistribution.FullPerronContour
import Conjectures.EmberEdisonNumberTheory.LixiangPrimeDistribution.AnalyticNumberTheory.PrimeDistribution.SharpExplicitFormula

section
open Finset
namespace WaveSafe
lemma half_nat_dist (n k : ℕ) (sgn : Bool) :
    let x : ℝ := if sgn then (n:ℝ)+1/2 else (n:ℝ)-1/2
    (1/2:ℝ) ≤ |x-k| := by
  if h : k ≤ n then
    have h' : (k:ℝ) ≤ n := by exact_mod_cast h
    rcases eq_or_lt_of_le h with rfl | h
    · split <;> norm_num
    · have h₁ : (k:ℝ)+1 ≤ n := by exact_mod_cast h
      split <;> exact (le_abs.mpr (Or.inl (by linarith)))
  else
    have h₁ : (n:ℝ)+1 ≤ k := by exact_mod_cast (Nat.lt_of_not_ge h)
    split <;> exact (le_abs.mpr (Or.inr (by linarith)))

lemma floor_plus (n : ℕ) : ⌊(n:ℝ)+1/2⌋₊ = n :=
  Nat.floor_eq_iff (by positivity) |>.mpr ⟨by linarith,by push_cast; linarith⟩

lemma floor_minus {n : ℕ} (hn : 1 ≤ n) : ⌊(n:ℝ)-1/2⌋₊ = n-1 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [Nat.floor_eq_iff (by linarith)]
  rw [Nat.cast_sub hn]
  push_cast
  constructor <;> linarith

lemma sum_jump {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℂ) :
    (∑ k ∈ Icc 1 ⌊(n:ℝ)+1/2⌋₊, a k) - (∑ k ∈ Icc 1 ⌊(n:ℝ)-1/2⌋₊, a k) = a n := by
  rw [floor_plus,floor_minus hn]
  have hins : insert n (Icc 1 (n-1)) = Icc 1 n := by ext j; simp only [mem_insert, mem_Icc]; omega
  rw [← hins,sum_insert]
  · abel
  · simp only [mem_Icc]; omega
end WaveSafe
end

section
open Finset
namespace WaveSafe

lemma sum_inv_half (m B : ℕ) (hmB : m ≤ B) :
    ∑ k ∈ Icc 1 B, (|(m:ℝ)+1/2-k|)⁻¹ ≤ 4*(1+Real.log ((B:ℝ)+1)) := by
  let u := (Icc 1 B).filter fun k => k ≤ m
  let v := (Icc 1 B).filter fun k => ¬ k ≤ m
  let y := fun k : ℕ => |(m:ℝ)+1/2-k|⁻¹
  let inv := fun j : ℕ => (j:ℝ)⁻¹
  let H := ∑ j ∈ Icc 1 (B+1), inv j
  have hu : ∑ k ∈ u, y k ≤ 2*H := by
    have hi : Set.InjOn (fun k : ℕ => m+1-k) ↑u := by
      intro a ha b hb h
      dsimp only at h
      have h₁ := (mem_filter.mp (show a ∈ u from ha)).2
      have h₂ := (mem_filter.mp (show b ∈ u from hb)).2
      omega
    have hsub : u.image (fun k : ℕ => m+1-k) ⊆ Icc 1 (B+1) := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      have hh := (mem_filter.mp hk).2
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    calc
      _ ≤ ∑ k ∈ u, 2*inv (m+1-k) := by
        apply sum_le_sum
        intro k hk
        have h := (mem_filter.mp hk).2
        have h' : (k:ℝ) ≤ m := by exact_mod_cast h
        have hh : k ≤ m+1 := by omega
        dsimp [y,inv]
        rw [Nat.cast_sub hh, Nat.cast_add, Nat.cast_one,abs_of_pos (by linarith)]
        rw [show (2:ℝ)*((m:ℝ)+1-k)⁻¹ = (((m:ℝ)+1-k)/2)⁻¹ by
          field_simp]
        apply inv_anti₀ (by linarith)
        linarith
      _ = 2*∑ j ∈ u.image (fun k : ℕ => m+1-k), inv j := by
        rw [sum_image hi, mul_sum]
      _ ≤ 2*H := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))) (by norm_num)
  have hv : ∑ k ∈ v, y k ≤ 2*H := by
    have hi : Set.InjOn (fun k : ℕ => k-m) ↑v := by
      intro a ha b hb h
      dsimp only at h
      have h₁ := (mem_filter.mp (show a ∈ v from ha)).2
      have h₂ := (mem_filter.mp (show b ∈ v from hb)).2
      omega
    have hsub : v.image (fun k : ℕ => k-m) ⊆ Icc 1 (B+1) := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      have hh := (mem_filter.mp hk).2
      have hkB := (mem_Icc.mp (mem_filter.mp hk).1).2
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    calc
      _ ≤ ∑ k ∈ v, 2*inv (k-m) := by
        apply sum_le_sum
        intro k hk
        have h : m+1 ≤ k := by have h' := (mem_filter.mp hk).2; omega
        have h' : (m:ℝ)+1 ≤ k := by exact_mod_cast h
        have hm : m ≤ k := by omega
        dsimp [y,inv]
        rw [Nat.cast_sub hm,abs_of_neg (by linarith)]
        rw [show (2:ℝ)*((k:ℝ)-m)⁻¹ = (((k:ℝ)-m)/2)⁻¹ by
          field_simp]
        apply inv_anti₀ (by linarith)
        linarith
      _ = 2*∑ j ∈ v.image (fun k : ℕ => k-m), inv j := by
        rw [sum_image hi, mul_sum]
      _ ≤ 2*H := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))) (by norm_num)
  have hH : H ≤ 1 + Real.log ((B:ℝ)+1) := by
    simpa only [H,inv,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,
      Nat.cast_one] using harmonic_le_one_add_log (B+1)
  have hpart :
      (∑ k ∈ u, y k) + (∑ k ∈ v, y k) = ∑ k ∈ Icc 1 B, y k :=
    Finset.sum_filter_add_sum_filter_not (s := Icc 1 B) (p := fun k => k ≤ m) y
  change (∑ k ∈ Icc 1 B, y k) ≤ _
  rw [← hpart]
  linarith
end WaveSafe
end

section
noncomputable section
open Finset ArithmeticFunction GLRAnt.DirichletSeries
namespace WaveSafe
def coef (n : ℕ) : ℂ := (vonMangoldt n : ℂ)
def c : ℝ := 5/4
def mass : ℝ := ∑' k : ℕ, ‖LSeries.term coef (c:ℂ) k‖
lemma mass_nonneg : 0 ≤ mass := tsum_nonneg fun _ => norm_nonneg _
lemma perron_half (m : ℕ) {T : ℝ} (hT : 0 < T) :
    let x : ℝ := (m:ℝ)+1/2
    ‖dirichletContourIntegral coef x c T - ∑ k ∈ Icc 1 m, coef k‖ ≤
      (x ^ c / (Real.pi*T*Real.log 2))*mass +
       (2^c*(2*x)/(Real.pi*T)) * Real.log (2*x) * (4*(1+Real.log (2*x+1))) := by
  intro x
  have hx : 0 < x := by unfold x; positivity
  have hc : 0 < c := by norm_num [c]
  have ha : LSeriesSummable coef (c:ℂ) :=
    LSeriesSummable_vonMangoldt (by norm_num [c])
  have hs := perron_truncated_explicit hx hc hT ha
  have hfloor : ⌊x⌋₊ = m := floor_plus m
  rw [hfloor] at hs
  have hne (k : ℕ) : (k:ℝ) ≠ x := by
    intro hk
    have hh := half_nat_dist m k true
    change (1/2:ℝ) ≤ |x-k| at hh
    rw [hk,sub_self,abs_zero] at hh
    norm_num at hh
  refine hs.trans ?_
  simp only [hne,ite_false,sum_const_zero,add_zero]
  apply add_le_add le_rfl
  let B : ℕ := ⌊2*x⌋₊
  let K : ℝ := 2^c*(2*x)/(Real.pi*T)
  have hK : 0 ≤ K := by unfold K; positivity
  have hB : B = 2*m+1 := by
    have he : 2*x = ((2*m+1:ℕ):ℝ) := by unfold x; push_cast; ring
    change ⌊2*x⌋₊ = _
    rw [he,Nat.floor_natCast]
  have hmB : m ≤ B := by omega
  have hB' : (B:ℝ) = 2*x := by rw [hB]; unfold x; push_cast; ring
  have hlog : 0 ≤ Real.log (2*x) := Real.log_nonneg (by unfold x; linarith [Nat.cast_nonneg (α:=ℝ) m])
  calc
    _ ≤ ∑ k ∈ Icc 1 B, K * Real.log (2*x) * |x-k|⁻¹ := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hk1,hkB⟩ := mem_Icc.mp hk
      have hkpos : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hkBd : (k:ℝ) ≤ 2*x := (Nat.cast_le.mpr hkB).trans_eq hB'
      have hcoef : ‖coef k‖ ≤ Real.log (2*x) := by
        rw [coef,Complex.norm_real,Real.norm_of_nonneg vonMangoldt_nonneg]
        exact vonMangoldt_le_log.trans (Real.log_le_log hkpos hkBd)
      split
      · rw [show 2^c*(2*x)/(Real.pi*T*|x-k|) = K*|x-k|⁻¹ by
          dsimp [K]; rw [div_mul_eq_div_div,div_eq_mul_inv]]
        calc
          _ = (K*‖coef k‖)*|x-k|⁻¹ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef hK)
            (inv_nonneg.mpr (abs_nonneg _))
      · exact mul_nonneg (mul_nonneg hK hlog) (inv_nonneg.mpr (abs_nonneg _))
    _ = K*Real.log (2*x)*(∑ k ∈ Icc 1 B, |x-k|⁻¹) := by rw [mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK hlog)
      have hh := sum_inv_half m B hmB
      rw [hB'] at hh
      exact hh
end WaveSafe
end

section
open Real Filter
open scoped Topology
namespace WaveSafe
lemma log_sq_decay : Tendsto (fun N : ℝ => (Real.log N)^2 / N^(3/4:ℝ)) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<3/4)).tendsto_div_nhds_zero

lemma exp_left_decay : Tendsto
    (fun N : ℝ => N^3*Real.exp (-(N*Real.log (3/2)))) atTop (𝓝 0) := by
  have hl : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have he := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
    (tendsto_id.atTop_mul_const hl)
  convert he.div_const ((Real.log (3/2))^3) using 1
  · funext R
    dsimp only [Function.comp_apply,id_eq]
    field_simp
  · simp

lemma log_half_decay_exponent {N : ℝ} (hN : 0 < N) :
    N^(5/4:ℝ)/N^2 = 1/N^(3/4:ℝ) := by
  rw [← Real.rpow_natCast N 2,← Real.rpow_sub hN,one_div,← Real.rpow_neg hN.le]
  norm_num

lemma uniform_logs {x N : ℝ} (hN : 3 ≤ N) (hx : (3/2:ℝ) ≤ x) (hxn : x ≤ 2*N) :
    0 ≤ Real.log (2*x) ∧ Real.log (2*x) ≤ 3*Real.log N ∧
      0 ≤ Real.log (2*x+1) ∧ Real.log (2*x+1) ≤ 3*Real.log N := by
  have hp : 2*x+1 ≤ N^3 := by
    have h1 : 9 ≤ N^2 := by nlinarith [sq_nonneg (N-3)]
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ N by linarith)
    nlinarith
  have hlog : Real.log (2*x+1) ≤ 3*Real.log N := by
    have h := Real.log_le_log (by linarith : 0 < 2*x+1) hp
    rwa [Real.log_pow,show ((3:ℕ):ℝ)=3 by rfl] at h
  exact ⟨Real.log_nonneg (by linarith),
    (Real.log_le_log (by linarith) (by linarith)).trans hlog,
    Real.log_nonneg (by linarith),hlog⟩
end WaveSafe
end

section
open Real Complex Set MeasureTheory
noncomputable section
namespace WaveSafe
lemma norm_horizontal_split {f : ℝ → ℂ} {a c K X : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c)
    (hK : 0 ≤ K) (hX : 1 ≤ X) (hi : IntervalIntegrable f volume a c)
    (hf : ∀ y ∈ Icc a c, ‖f y‖ ≤ K*X^y) :
    ‖∫ y in a..c, f y‖ ≤ K*(-a)+K*X^c*c := by
  have h1 : IntervalIntegrable f volume a 0 :=
    hi.mono_set (by rw [uIcc_of_le ha,uIcc_of_le (ha.trans hc)]; exact Icc_subset_Icc le_rfl hc)
  have h2 : IntervalIntegrable f volume 0 c :=
    hi.mono_set (by rw [uIcc_of_le hc,uIcc_of_le (ha.trans hc)]; exact Icc_subset_Icc ha le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=0)
      (f:=f) (C:=K) (by
        intro y hy
        have hya : y ∈ Icc a 0 := Ioc_subset_Icc_self (by simpa only [uIoc_of_le ha] using hy)
        refine (hf y ⟨hya.1,hya.2.trans hc⟩).trans ?_
        have hy' : X^y ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_exponent_le hX hya.2
        simpa using mul_le_mul_of_nonneg_left hy' hK)
    simpa [abs_of_nonneg (neg_nonneg.mpr ha)] using h
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=c)
      (f:=f) (C:=K*X^c) (by
        intro y hy
        have hyc : y ∈ Icc 0 c := Ioc_subset_Icc_self (by simpa only [uIoc_of_le hc] using hy)
        exact (hf y ⟨ha.trans hyc.1,hyc.2⟩).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hyc.2) hK))
    simpa [abs_of_nonneg hc] using h
end WaveSafe
end

section
open Finset
noncomputable section
namespace WaveSafe
lemma geometric_tail {f : ℕ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hf : ∀ n, ‖f n‖ ≤ ρ^(n+1)) (N : ℕ) :
    ‖(∑' n, f n) - ∑ n ∈ range N, f n‖ ≤ (ρ^(N+1))/(1-ρ) := by
  have hg0 := summable_geometric_of_lt_one hρ hρ1
  have hg1 : Summable (fun n : ℕ => ρ^(n+1)) := (summable_nat_add_iff 1).mpr hg0
  have hs : Summable (‖f ·‖) := hg1.of_nonneg_of_le (fun _ => norm_nonneg _) hf
  have htail := (summable_nat_add_iff N).mpr hs
  rw [← hs.of_norm.sum_add_tsum_nat_add N,add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm htail).trans ?_
  have hgm : Summable (fun n : ℕ => ρ^(N+1)*ρ^n) := hg0.mul_left _
  calc
    _ ≤ ∑' n : ℕ, ρ^(N+1)*ρ^n := Summable.tsum_le_tsum (fun n => by
      rw [← pow_add, show N+1+n=n+N+1 by omega]
      exact hf (n+N)) htail hgm
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1,div_eq_mul_inv]
end WaveSafe
end

section
open Finset Real Filter GLRAnt.DirichletSeries
open scoped Topology
noncomputable section
namespace WaveSafe
def rate (N : ℝ) : ℝ := (Real.log N)^2 / N^(3/4:ℝ)

lemma uniform_perron (m : ℕ) {N T : ℝ} (hN : 3 ≤ N) (hL : 1 ≤ Real.log N)
    (hT : N^2 ≤ T) (hxm : (3/2:ℝ) ≤ (m:ℝ)+1/2)
    (hxN : (m:ℝ)+1/2 ≤ 2*N) :
    ‖dirichletContourIntegral coef ((m:ℝ)+1/2) c T - ∑ k ∈ Icc 1 m, coef k‖ ≤
      (4*mass/(Real.pi*Real.log 2)+192*2^c/Real.pi)*rate N := by
  let x : ℝ := (m:ℝ)+1/2
  have hp : 0 < N := by linarith
  have hT0 : 0 < T := (sq_pos_of_pos hp).trans_le hT
  have hN1 : 1 ≤ N := by linarith
  have hx : 0 < x := by dsimp [x]; positivity
  have hpow : x^c ≤ 4*N^c := by
    refine (Real.rpow_le_rpow hx.le hxN (by norm_num [c])).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hp.le]
    have h2 : (2:ℝ)^c ≤ 4 := by
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
        (by norm_num [c] : c ≤ 2)).trans_eq (by norm_num)
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hND : N^c/N^2 = 1/N^(3/4:ℝ) := log_half_decay_exponent hp
  have hdrop : N/N^2 ≤ 1/N^(3/4:ℝ) := by
    rw [← hND]
    exact div_le_div_of_nonneg_right
      (by simpa using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [c] : (1:ℝ)≤c))
      (sq_nonneg _)
  have hlogs := uniform_logs hN hxm hxN
  have hLsq : 1 ≤ (Real.log N)^2 := by nlinarith
  have h1 : (x ^ c / (Real.pi*T*Real.log 2))*mass ≤
      (4*mass/(Real.pi*Real.log 2))*rate N := by
    rw [show x ^ c / (Real.pi*T*Real.log 2) * mass = mass/(Real.pi*Real.log 2) * (x^c/T) by
      have := Real.pi_ne_zero
      have := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
      field_simp]
    calc
      _ ≤ mass/(Real.pi*Real.log 2)*(4*N^c/N^2) := mul_le_mul_of_nonneg_left
        (div_le_div₀ (by positivity) hpow (sq_pos_of_pos hp) hT) (by positivity [mass_nonneg,Real.pi_pos,Real.log_pos (by norm_num : (1:ℝ)<2)])
      _ = (4*mass/(Real.pi*Real.log 2))*(1/N^(3/4:ℝ)) := by
        rw [mul_div_assoc,hND]; ring
      _ ≤ _ := by
        unfold rate
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLsq (by positivity))
          (by positivity [mass_nonneg,Real.pi_pos,Real.log_pos (by norm_num : (1:ℝ)<2)])
  have h2 : (2^c*(2*x)/(Real.pi*T))*Real.log (2*x)*(4*(1+Real.log (2*x+1))) ≤
      (192*2^c/Real.pi)*rate N := by
    have hxt : x/T ≤ N/N^2*2 := by
      rw [← mul_div_right_comm,mul_comm N 2]
      exact div_le_div₀ (by positivity) hxN (sq_pos_of_pos hp) hT
    have hl4 : 1+Real.log (2*x+1) ≤ 4*Real.log N := by linarith [hlogs.2.2.2]
    have hl0 : 0 ≤ 1+Real.log (2*x+1) := by linarith [hlogs.2.2.1]
    have hxt' : x/T ≤ (1/N^(3/4:ℝ))*2 := hxt.trans
      (mul_le_mul_of_nonneg_right hdrop (by norm_num))
    calc
      _ = (8*2^c/Real.pi)*(x/T)*Real.log (2*x)*(1+Real.log (2*x+1)) := by
        have := Real.pi_ne_zero
        field_simp <;> ring
      _ ≤ (8*2^c/Real.pi)*((1/N^(3/4:ℝ))*2)*(3*Real.log N)*(4*Real.log N) := by
        apply mul_le_mul _ hl4 hl0 (by positivity)
        apply mul_le_mul _ hlogs.2.1 hlogs.1 (by positivity)
        exact mul_le_mul_of_nonneg_left hxt' (by positivity)
      _ = _ := by unfold rate; ring
  exact (perron_half m hT0).trans ((add_le_add h1 h2).trans_eq (by ring))
end WaveSafe
end

section

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream AnalyticNumberTheory.PrimeDistribution.FullPerronContour
at ee0c5f6412e1e6b564f60fda355415ff90173ee3.
The archived residue proof is generalized from right edge 2 to any cR in (1, 2].
-/

noncomputable section
open Complex Set Filter Finset
open scoped Topology Classical
open LixiangAnalyticNumberTheory.AnalyticTools.ComplexAnalysis LixiangAnalyticNumberTheory.RiemannZeta
open LixiangAnalyticNumberTheory.DirichletLFunctions LixiangAnalyticNumberTheory.PrimeDistribution
namespace WaveSafe
private theorem wave_zeta_an {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ riemannZeta s :=
  (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) s hs

private theorem wave_pow_an {x : ℝ} (hx : 0 < x) (s : ℂ) : AnalyticAt ℂ (fun z : ℂ => (x : ℂ)^z) s :=
  (show Differentiable ℂ (fun z : ℂ => (x : ℂ)^z) from fun _ =>
    differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).analyticAt s

theorem rectangleBoundary_wave {x T cR : ℝ} (hx : 0 < x) (hT : 0 < T) (hR : 1 < cR) (hR2 : cR ≤ 2) (N : ℕ)
    (havoid : ∀ z ∈ nontrivialZerosUpTo T, |z.im| ≠ T) :
    rectangleBoundary (zetaPerronIntegrand x) ⟨-(2*(N : ℝ)+1),-T⟩ ⟨cR,T⟩ =
      2*Real.pi*I*((x : ℂ)-Complex.log (2*(Real.pi : ℂ))-
        (∑ z ∈ nontrivialZerosUpTo T, (zeroMultiplicity z : ℂ)*((x : ℂ)^z/z))-
        ∑ n ∈ range N, (x : ℂ)^(trivialZetaZero n)/(trivialZetaZero n)) := by
  let Z := zetaRectangleZeros N T
  let a := -(2*(N : ℝ)+1)
  have ha : a < 0 := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have h₀ (z : ℂ) (hz : z ∈ Z) : z ≠ 0 ∧ z ≠ 1 := by
    have hv := ((mem_zetaRectangleZeros_iff hT.le).mp hz).1
    exact ⟨fun he => by rw [he,riemannZeta_zero] at hv; norm_num at hv,
      fun he => by rw [he] at hv; exact riemannZeta_ne_zero_of_one_le_re (by simp) hv⟩
  have hn₀ : (0 : ℂ) ∉ Z := fun h => (h₀ 0 h).1 rfl
  have hn₁ : (1 : ℂ) ∉ Z := fun h => (h₀ 1 h).2 rfl
  let S := insert 0 (insert 1 Z)
  let w (z : ℂ) := (x : ℂ)^z/z
  let r (z : ℂ) := if z=0 then -Complex.log (2*(Real.pi : ℂ)) else if z=1 then (x : ℂ)
    else -((zeroMultiplicity z : ℂ)*w z)
  have hsum : (∑ z ∈ S, r z) = (x : ℂ)-Complex.log (2*(Real.pi : ℂ)) -
      (∑ z ∈ nontrivialZerosUpTo T, (zeroMultiplicity z : ℂ)*w z) - ∑ n ∈ range N, w (trivialZetaZero n) := by
    have h₀' : (0 : ℂ) ∉ insert 1 Z := by simp [hn₀]
    rw [show S=insert 0 (insert 1 Z) from rfl, sum_insert h₀', sum_insert hn₁]
    have hzr : (∑ z ∈ Z, r z) = -(∑ z ∈ Z, (zeroMultiplicity z : ℂ)*w z) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun z hz => by simp [r, (h₀ z hz).1, (h₀ z hz).2]
    rw [hzr, sum_zetaRectangleZeros]
    simp [r]
    ring
  change rectangleBoundary _ ⟨a,-T⟩ ⟨cR,T⟩ = 2*Real.pi*I*_
  rw [← hsum]
  apply rectangleBoundary_eq_sum_simpleResidues (by linarith : a<cR) (by linarith : -T<T)
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨⟨by simpa using ha, by simpa using (show (0:ℝ) < cR by linarith)⟩, by simpa using neg_lt_zero.mpr hT, by simpa using hT⟩
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨⟨by simp; linarith, by simpa using hR⟩, by simpa using neg_lt_zero.mpr hT, by simpa using hT⟩
    have h := zetaRectangleZeros_mem_interior hT havoid hz
    have hn := ((mem_zetaRectangleZeros_iff hT.le).mp hz).1
    have hlt : z.re < 1 := lt_of_not_ge (fun hz1 => riemannZeta_ne_zero_of_one_le_re hz1 hn)
    exact ⟨⟨h.1.1,hlt.trans hR⟩,h.2⟩
  · intro z hz hnot
    have hn0 : z ≠ 0 := fun he => hnot (mem_insert.mpr (Or.inl he))
    have hn1 : z ≠ 1 := fun he => hnot (mem_insert_of_mem (mem_insert.mpr (Or.inl he)))
    have hn : riemannZeta z ≠ 0 := by
      intro he
      apply hnot
      exact mem_insert_of_mem (mem_insert_of_mem ((mem_zetaRectangleZeros_iff hT.le).mpr
        ⟨he,hz.1.1,hz.1.2.trans hR2,abs_le.mpr hz.2⟩))
    have han := wave_zeta_an hn1
    have hlog : AnalyticAt ℂ (logDeriv riemannZeta) z := han.deriv.div han hn
    exact ((hlog.neg.mul (wave_pow_an hx z)).div analyticAt_id hn0).differentiableAt
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · simpa [r] using zetaPerron_principalPart_zero hx
    rcases mem_insert.mp hp with rfl | hp
    · simpa [r] using zetaPerron_principalPart_one hx
    simpa only [r, ite_eq_right (h₀ p hp).1, ite_eq_right (h₀ p hp).2, w] using
      zetaPerron_principalPart_at_zero hx (h₀ p hp).1 (h₀ p hp).2

end WaveSafe
end

section
open Complex Filter Finset MeasureTheory
open scoped Topology Classical
open LixiangAnalyticNumberTheory.AnalyticTools.ComplexAnalysis LixiangAnalyticNumberTheory.RiemannZeta
open LixiangAnalyticNumberTheory.PrimeDistribution
open GLRAnt.DirichletSeries
noncomputable section
namespace WaveSafe

def Hor (x a τ : ℝ) : ℂ :=
  ∫ s : ℝ in a..c, zetaPerronIntegrand x ((s:ℂ)+(τ:ℂ)*I)

def termTriv (x : ℝ) (k : ℕ) : ℂ := (x:ℂ)^(trivialZetaZero k)/(trivialZetaZero k)
def core (x τ : ℝ) : ℂ :=
  (x : ℂ) - sharpZetaZeroSum x τ - Complex.log (2*(Real.pi:ℂ))
    - (Real.log (1-1/x^2):ℂ)/2

lemma right_c (x τ : ℝ) :
    (∫ t : ℝ in (-τ)..τ, zetaPerronIntegrand x ((c : ℂ)+t*I)) =
      (2*Real.pi : ℂ)*dirichletContourIntegral coef x c τ := by
  rw [dirichletContourIntegral, ←mul_assoc, mul_one_div_cancel (by
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)), one_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  unfold zetaPerronIntegrand coef
  rw [LixiangAnalyticNumberTheory.DirichletSeries.LSeries_vonMangoldt_eq (by norm_num [c] : 1 < ((c:ℂ)+t*I).re), logDeriv_apply, neg_div]

lemma equation {x R τ : ℝ} (hx : 0 < x) (hτ : 0 < τ)
    (ha : ∀ z ∈ nontrivialZerosUpTo τ, |z.im| ≠ τ) :
    dirichletContourIntegral coef x c τ -
      ((x : ℂ) - sharpZetaZeroSum x τ - Complex.log (2*(Real.pi:ℂ)) -
        ∑ k ∈ range ⌈R⌉₊, termTriv x k) =
      (Hor x (perronLeftEdge R) τ - Hor x (perronLeftEdge R) (-τ) +
        I*zetaPerronLeft x R τ)/(2*Real.pi*I) := by
  have h := rectangleBoundary_wave (cR:=c) hx hτ (by norm_num [c]) (by norm_num [c]) ⌈R⌉₊ ha
  change Hor x (perronLeftEdge R) (-τ) - Hor x (perronLeftEdge R) τ +
    I*(∫ t : ℝ in (-τ)..τ, zetaPerronIntegrand x ((c : ℂ)+t*I)) - I*zetaPerronLeft x R τ =
      (2*Real.pi*I)*((x : ℂ)-Complex.log (2*(Real.pi : ℂ))-sharpZetaZeroSum x τ-
        ∑ k ∈ range ⌈R⌉₊, termTriv x k) at h
  rw [right_c] at h
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hπ, Complex.I_ne_zero]
  linear_combination h

lemma trivial_norm {x : ℝ} (hx : (3/2:ℝ) ≤ x) (k : ℕ) :
    ‖termTriv x k‖ ≤ (4/9:ℝ)^(k+1) := by
  have hx0 : 0 < x := by linarith
  have hr : (trivialZetaZero k).re = -2*((k:ℝ)+1) := by
    simp [trivialZetaZero,Complex.mul_re]
  rw [termTriv,norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0,hr]
  have hd : 1 ≤ ‖trivialZetaZero k‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [hr,abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) k])]
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  refine (div_le_self (Real.rpow_nonneg hx0.le _) hd).trans ?_
  rw [show -2*((k:ℝ)+1) = (-2:ℝ)*((k+1:ℕ):ℝ) by push_cast; ring,
    Real.rpow_mul_natCast hx0.le]
  apply pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _)
  rw [show (-2:ℝ)=-(2:ℝ) by rfl,Real.rpow_neg hx0.le]
  norm_num only [Real.rpow_two]
  have hp : (9/4:ℝ) ≤ x^2 := by
    nlinarith [sq_nonneg (x-3/2)]
  have hi := inv_anti₀ (by norm_num : (0:ℝ)<9/4) hp
  norm_num at hi
  exact hi

lemma trivial_remainder {x : ℝ} (hx : (3/2:ℝ) ≤ x) (N : ℕ) :
    ‖((Real.log (1-1/x^2):ℂ)/2) - ∑ k ∈ range N, termTriv x k‖ ≤
      ((4/9:ℝ)^(N+1))/(1-4/9) := by
  have h : (∑' k, termTriv x k) = ((Real.log (1-1/x^2):ℂ)/2) := by
    simpa only [termTriv, one_div] using (hasSum_cpow_trivialZetaZero_div (by linarith : 1<x)).tsum_eq
  rw [← h]
  exact geometric_tail (by norm_num) (by norm_num) (trivial_norm hx) N
end WaveSafe
end

section
open Complex Filter Set MeasureTheory
open scoped Topology Classical
open LixiangAnalyticNumberTheory.RiemannZeta LixiangAnalyticNumberTheory.PrimeDistribution
noncomputable section
namespace WaveSafe
set_option maxHeartbeats 700000 in
lemma horizontal_integrable {x R τ y : ℝ} (hx : 0 < x) (hR : 3 ≤ R) (hτ : 0 < τ)
    (hy : |y|=τ) (ha : ∀ z ∈ nontrivialZerosUpTo τ, |z.im| ≠ τ) :
    IntervalIntegrable (fun s : ℝ => zetaPerronIntegrand x ((s:ℂ)+y*I)) volume
      (perronLeftEdge R) c := by
  have hj : perronLeftEdge R ≤ c := by
    have h := (perronLeftEdge_bounds hR).1
    norm_num [c]; linarith
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hj]
  intro σ hσ
  let z : ℂ := (σ:ℂ)+y*I
  have hzre : z.re = σ := by simp [z,Complex.mul_re]
  have hzim : z.im = y := by simp [z,Complex.mul_im]
  have hy0 : y ≠ 0 := by intro he; rw [he,abs_zero] at hy; linarith
  have hz0 : z ≠ 0 := fun h => hy0 (by simpa [h] using hzim.symm)
  have hz1 : z ≠ 1 := fun h => hy0 (by simpa [h] using hzim.symm)
  have hzζ : riemannZeta z ≠ 0 := by
    intro h
    have hσ2 : z.re ≤ 2 := by rw [hzre]; exact hσ.2.trans (by norm_num [c])
    have hlo : -(2*(⌈R⌉₊:ℝ)+1) ≤ z.re := by simpa only [hzre,perronLeftEdge] using hσ.1
    have hzZ := (mem_zetaRectangleZeros_iff hτ.le).mpr ⟨h,hlo,hσ2,by rw [hzim,hy]⟩
    have hh := (zetaRectangleZeros_mem_interior hτ ha hzZ).2
    have hb := abs_lt.mpr hh
    rw [hzim,hy] at hb
    exact lt_irrefl _ hb
  have han : AnalyticAt ℂ riemannZeta z :=
    (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) z hz1
  have hlog : AnalyticAt ℂ (logDeriv riemannZeta) z := han.deriv.div han hzζ
  have hpow : AnalyticAt ℂ (fun w : ℂ => (x:ℂ)^w) z :=
    (show Differentiable ℂ (fun w : ℂ => (x:ℂ)^w) from fun _ =>
      differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).analyticAt z
  have hfun : AnalyticAt ℂ (zetaPerronIntegrand x) z :=
    (hlog.neg.mul hpow).div analyticAt_id hz0
  let g := fun s : ℝ => (s:ℂ)+y*I
  have hg : ContinuousAt g σ := by dsimp [g]; fun_prop
  have hfc : ContinuousAt (zetaPerronIntegrand x) (g σ) := hfun.continuousAt
  exact (hfc.comp hg).continuousWithinAt

lemma horizontal_uniform {x R τ y C : ℝ} (hx : (3/2:ℝ) ≤ x) (hxR : x ≤ 2*R)
    (hR : 3 ≤ R) (hτ : R^2 < τ) (hy : |y|=τ) (hC : 0 < C)
    (havoid : ∀ z ∈ nontrivialZerosUpTo τ, |z.im| ≠ τ)
    (hz : ∀ σ ∈ Icc (perronLeftEdge R) 2, ‖logDeriv riemannZeta ((σ:ℂ)+y*I)‖ ≤
      C*(Real.log R)^2) :
    ‖Hor x (perronLeftEdge R) y‖ ≤ (12*C)*rate R := by
  have hRp : 0 < R := by linarith
  have hτ0 := (sq_nonneg R).trans_lt hτ
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hcp : 0 ≤ c := by norm_num [c]
  have hce : c ≤ 2 := by norm_num [c]
  have hR1 : 1 ≤ R := by linarith
  let a := perronLeftEdge R
  let K := C*(Real.log R)^2/τ
  have hb := perronLeftEdge_bounds hR
  have ha : a ≤ 0 := hb.1.trans (by linarith)
  have hab : -a ≤ 4*R := by dsimp [a]; linarith [hb.2]
  have hi := horizontal_integrable hx0 hR hτ0 hy havoid
  have hk : 0 ≤ K := by unfold K; positivity
  have hsplit := norm_horizontal_split ha hcp hk hx1 hi (by
    intro σ hσ
    let z : ℂ := (σ:ℂ)+y*I
    have hzre : z.re = σ := by simp [z,Complex.mul_re]
    have hzim : z.im = y := by simp [z,Complex.mul_im]
    have hzden : τ ≤ ‖z‖ := by rw [← hy,← hzim]; exact Complex.abs_im_le_norm z
    change ‖zetaPerronIntegrand x z‖ ≤ K*x^σ
    rw [zetaPerronIntegrand,norm_div,norm_mul,norm_neg,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0,hzre]
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
      (hz σ ⟨hσ.1,hσ.2.trans hce⟩) (by positivity)) hτ0 hzden).trans_eq (by dsimp [K]; ring))
  have hP : R ≤ R^c := by
    simpa using Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num [c] : (1:ℝ) ≤ c)
  have hxP : x^c ≤ 4*R^c := by
    apply (Real.rpow_le_rpow hx0.le hxR hcp).trans
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hRp.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hce).trans_eq (by norm_num)
  have hk' : K ≤ C*(Real.log R)^2/R^2 :=
    div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hRp) hτ.le
  change ‖Hor x a y‖ ≤ _
  change ‖Hor x a y‖ ≤ _ at hsplit
  calc
    _ ≤ K*(-a)+K*x^c*c := hsplit
    _ ≤ (C*(Real.log R)^2/R^2)*(4*R^c)+(C*(Real.log R)^2/R^2)*(4*R^c)*2 := by
      apply add_le_add
      · exact mul_le_mul hk' (hab.trans
          (mul_le_mul_of_nonneg_left hP (by norm_num))) (neg_nonneg.mpr ha) (by positivity)
      · exact mul_le_mul (mul_le_mul hk' hxP (by positivity) (by positivity)) hce hcp (by positivity)
    _ = 12*C*rate R := by
      have hp2 := (sq_pos_of_pos hRp).ne'
      have hr : R^c/R^2 = 1/R^(3/4:ℝ) := log_half_decay_exponent hRp
      calc
        _ = 12*C*(Real.log R)^2*(R^c/R^2) := by ring
        _ = _ := by rw [hr]; unfold rate; ring
end WaveSafe
end

section
open Complex Filter Finset MeasureTheory
open scoped Topology Classical
open LixiangAnalyticNumberTheory.PrimeDistribution
open GLRAnt.DirichletSeries
noncomputable section
namespace WaveSafe

def reDecay (R : ℝ) : ℝ := R^3*Real.exp (-(R*Real.log (3/2)))
def tailDecay (N : ℕ) : ℝ := ((4/9:ℝ)^(N+1))/(1-4/9)
def budget (C D : ℝ) (N : ℕ) : ℝ :=
  (4*mass/(Real.pi*Real.log 2)+192*2^c/Real.pi+24*C+4*D)*rate (N:ℝ)
    + (4*C)*reDecay (N:ℝ) + tailDecay N

lemma zero_window_uniform {x R τ D : ℝ} (hx : (3/2:ℝ) ≤ x) (hxR : x ≤ 2*R)
    (hR : 3 ≤ R) (hL : 1 ≤ Real.log R) (hτ : R^2 < τ) (hτ' : τ < R^2+1)
    (hD : 0 < D)
    (hunit : ∀ {x T U : ℝ}, 1 ≤ x → 2 ≤ T → T ≤ U → U ≤ T+1 →
        ‖sharpZetaZeroSum x U - sharpZetaZeroSum x T‖ ≤ (D*x)*(Real.log T/T)) :
    ‖core x (R^2) - core x τ‖ ≤ (4*D)*rate R := by
  have hRp : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hR2 : 2 ≤ R^2 := by nlinarith
  have hh := hunit (x:=x) (T:=R^2) (U:=τ) (by linarith) hR2 hτ.le hτ'.le
  have he : core x (R^2) - core x τ = sharpZetaZeroSum x τ - sharpZetaZeroSum x (R^2) := by
    unfold core; ring
  rw [he]
  have hP : R ≤ R^c := by
    simpa using Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num [c] : (1:ℝ) ≤ c)
  rw [Real.log_pow] at hh
  refine hh.trans ?_
  calc
    _ ≤ D*(2*R^c)*(2*(Real.log R)^2/R^2) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (hxR.trans (mul_le_mul_of_nonneg_left hP (by norm_num))) hD.le
      · push_cast
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        nlinarith
      · positivity
      · positivity
    _ = (4*D)*rate R := by
      have hr : R^c/R^2 = 1/R^(3/4:ℝ) := log_half_decay_exponent hRp
      calc
        _ = 4*D*(Real.log R)^2*(R^c/R^2) := by ring
        _ = _ := by rw [hr]; unfold rate; ring

lemma left_uniform {x R τ C : ℝ} (hx : (3/2:ℝ) ≤ x) (hR : 3 ≤ R)
    (hτ : 0 < τ) (hτ' : τ < R^2+1) (hC : 0 < C)
    (hz : ∀ t : ℝ, |t|≤τ →
      ‖logDeriv riemannZeta ((perronLeftEdge R : ℂ)+t*I)‖ ≤ C*Real.log R) :
    ‖zetaPerronLeft x R τ‖ ≤ (4*C)*reDecay R := by
  refine (norm_zetaPerronLeft_le (by linarith : 1<x) hR hτ hτ' hC hz).trans ?_
  unfold reDecay
  have hr : 0 ≤ R := by linarith
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hx) hr)

lemma point (m N : ℕ) {τ C D : ℝ}
    (hN : (3:ℝ) ≤ N) (hL : 1 ≤ Real.log N) (hτ : (N:ℝ)^2 < τ)
    (hτ' : τ < (N:ℝ)^2+1) (hC : 0 < C) (hD : 0 < D)
    (ha : ∀ z ∈ nontrivialZerosUpTo τ, |z.im| ≠ τ)
    (hhor : ∀ σ ∈ Set.Icc (perronLeftEdge N) 2, ∀ y : ℝ, |y|=τ →
        ‖logDeriv riemannZeta ((σ : ℂ)+y*I)‖ ≤ C*(Real.log N)^2)
    (hleft : ∀ y : ℝ, |y| ≤ τ →
        ‖logDeriv riemannZeta ((perronLeftEdge N : ℂ)+y*I)‖ ≤ C*Real.log N)
    (hunit : ∀ {x T U : ℝ}, 1 ≤ x → 2 ≤ T → T ≤ U → U ≤ T+1 →
        ‖sharpZetaZeroSum x U - sharpZetaZeroSum x T‖ ≤ (D*x)*(Real.log T/T))
    (hx : (3/2:ℝ) ≤ (m:ℝ)+1/2) (hxN : (m:ℝ)+1/2 ≤ 2*(N:ℝ)) :
    ‖core ((m:ℝ)+1/2) ((N:ℝ)^2) - ∑ k ∈ Icc 1 m, coef k‖ ≤ budget C D N := by
  let x := (m:ℝ)+1/2
  let R := (N:ℝ)
  let P := (x : ℂ) - sharpZetaZeroSum x τ - Complex.log (2*(Real.pi:ℂ)) -
    ∑ k ∈ range N, termTriv x k
  let A := dirichletContourIntegral coef x c τ
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hτ0 := (sq_nonneg R).trans_lt hτ
  have hh1 := horizontal_uniform hx hxN hN hτ (abs_of_pos hτ0) hC ha
    (fun σ hσ => hhor σ hσ τ (abs_of_pos hτ0))
  have habs : |-τ| = τ := by rw [abs_neg,abs_of_pos hτ0]
  have hh2 := horizontal_uniform hx hxN hN hτ habs hC ha
    (fun σ hσ => hhor σ hσ (-τ) habs)
  have hl := left_uniform hx hN hτ0 hτ' hC hleft
  have hAP : ‖P-A‖ ≤ (24*C)*rate R+(4*C)*reDecay R := by
    rw [norm_sub_rev]
    have he := equation (R:=R) hx0 hτ0 ha
    rw [show ⌈R⌉₊ = N by simp [R]] at he
    change A-P = _ at he
    rw [he,norm_div]
    have hI : (1:ℝ) ≤ ‖(2*Real.pi*I:ℂ)‖ := by
      rw [norm_mul,Complex.norm_I,mul_one,norm_mul,Complex.norm_of_nonneg Real.pi_pos.le]
      norm_num
      linarith [Real.pi_gt_three]
    refine (div_le_self (norm_nonneg _) hI).trans ?_
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,one_mul]
    exact (add_le_add ((norm_sub_le _ _).trans (add_le_add hh1 hh2)) hl).trans_eq (by ring)
  have hTP : ‖core x τ - P‖ ≤ tailDecay N := by
    rw [show core x τ-P = -( ((Real.log (1-1/x^2):ℂ)/2) -
      ∑ k ∈ range N, termTriv x k) by unfold core P; ring,norm_neg]
    exact trivial_remainder hx N
  have hp := uniform_perron m hN hL hτ.le hx hxN
  have hu := zero_window_uniform hx hxN hN hL hτ hτ' hD hunit
  refine (norm_sub_le_norm_sub_add_norm_sub _ (core x τ) _).trans ?_
  calc
    _ ≤ (4*D)*rate R + (tailDecay N + ((24*C)*rate R+(4*C)*reDecay R +
          (4*mass/(Real.pi*Real.log 2)+192*2^c/Real.pi)*rate R)) := by
      have hmid := (norm_sub_le_norm_sub_add_norm_sub P A _).trans (add_le_add hAP hp)
      have hout := (norm_sub_le_norm_sub_add_norm_sub (core x τ) P _).trans (add_le_add hTP hmid)
      exact add_le_add hu hout
    _ = budget C D N := by simp only [budget,R]; ring
end WaveSafe
end

section
open Complex Filter Finset
open scoped Topology Classical
open LixiangAnalyticNumberTheory.PrimeDistribution
noncomputable section
namespace WaveSafe

lemma budget_zero (C D : ℝ) : Tendsto (budget C D) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => rate (n:ℝ)) atTop (𝓝 0) := log_sq_decay.comp hn
  have h2 : Tendsto (fun n : ℕ => reDecay (n:ℝ)) atTop (𝓝 0) := exp_left_decay.comp hn
  have h3 : Tendsto tailDecay atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤4/9)
      (by norm_num : (4/9:ℝ)<1)).comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun n : ℕ => (4/9:ℝ)^(n+1)/(1-4/9)) atTop (𝓝 0)
    simpa [Function.comp_def] using h.div_const (1-(4/9:ℝ))
  change Tendsto (fun n : ℕ =>
    (4*mass/(Real.pi*Real.log 2)+192*2^c/Real.pi+24*C+4*D)*rate (n:ℝ)
      +4*C*reDecay (n:ℝ)+tailDecay n) atTop (𝓝 0)
  simpa [Function.comp_def] using
    (((h1.const_mul (4*mass/(Real.pi*Real.log 2)+192*2^c/Real.pi+24*C+4*D)).add
      (h2.const_mul (4*C))).add h3)

lemma core_re (x T : ℝ) :
    (core x T).re =
      x - (∑ r ∈ nontrivialZerosUpTo T, (analyticOrderNatAt riemannZeta r : ℂ)*(x:ℂ)^r/r).re -
      Real.log (2*Real.pi) - Real.log (1-1/x^2)/2 := by
  have hl : Complex.log (2*(Real.pi:ℂ)) = (Real.log (2*Real.pi):ℂ) := by
    exact_mod_cast (Complex.ofReal_log (mul_nonneg (by norm_num) Real.pi_pos.le)).symm
  rw [core,hl,sharpZetaZeroSum]
  simp only [Complex.sub_re,Complex.ofReal_re, Complex.div_ofNat_re,zeroMultiplicity,mul_div_assoc]

lemma paired_jump {n : ℕ} (hn : 2 ≤ n) {T δ : ℝ}
    (hp : ‖core ((n:ℝ)+1/2) T - ∑ k ∈ Icc 1 n, coef k‖ ≤ δ)
    (hm : ‖core ((n:ℝ)-1/2) T - ∑ k ∈ Icc 1 (n-1), coef k‖ ≤ δ) :
    |(core ((n:ℝ)+1/2) T).re - (core ((n:ℝ)-1/2) T).re -
      ArithmeticFunction.vonMangoldt n| ≤ 2*δ := by
  have hj := sum_jump (by omega : 1 ≤ n) coef
  rw [floor_plus,floor_minus (by omega : 1 ≤ n)] at hj
  let A : ℂ := core ((n:ℝ)+1/2) T - ∑ k ∈ Icc 1 n, coef k
  let B : ℂ := core ((n:ℝ)-1/2) T - ∑ k ∈ Icc 1 (n-1), coef k
  change ‖A‖ ≤ δ at hp
  change ‖B‖ ≤ δ at hm
  have he : (A-B).re = (core ((n:ℝ)+1/2) T).re - (core ((n:ℝ)-1/2) T).re -
      ArithmeticFunction.vonMangoldt n := by
    have hjr : (∑ k ∈ Icc 1 n, coef k).re - (∑ k ∈ Icc 1 (n-1), coef k).re =
        ArithmeticFunction.vonMangoldt n := by rw [← Complex.sub_re,hj]; rfl
    dsimp [A,B]
    linarith
  rw [← he]
  exact ((Complex.abs_re_le_norm _).trans (norm_sub_le _ _)).trans ((add_le_add hp hm).trans_eq (by ring))

lemma eventual_model :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ n : ℕ, 2 ≤ n → n ≤ N →
        |(core ((n:ℝ)+1/2) ((N:ℝ)^2)).re - (core ((n:ℝ)-1/2) ((N:ℝ)^2)).re -
          ArithmeticFunction.vonMangoldt n| ≤ 1/8 := by
  obtain ⟨U,C,hC,hU⟩ := exists_expandingPerron_heights
  obtain ⟨D,hD,hDunit⟩ := sharpZetaZeroSum_unit_variation
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hUU := hn.eventually hU
  have hl : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n:ℝ) :=
    (Real.tendsto_log_atTop.comp hn).eventually (eventually_ge_atTop 1)
  have hh : ∀ᶠ N : ℕ in atTop,
      ∀ n : ℕ, 2 ≤ n → n ≤ N →
        |(core ((n:ℝ)+1/2) ((N:ℝ)^2)).re - (core ((n:ℝ)-1/2) ((N:ℝ)^2)).re -
          ArithmeticFunction.vonMangoldt n| ≤ 1/8 := by
    filter_upwards [hUU,hl,eventually_ge_atTop 3,(budget_zero C D).eventually
      (gt_mem_nhds (show (0:ℝ)<1/16 by norm_num))] with N hU hL hN hsmall
    intro n hn hnN
    have hN' : (3:ℝ) ≤ N := by exact_mod_cast hN
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hnN' : (n:ℝ) ≤ N := by exact_mod_cast hnN
    obtain ⟨hτ,hτ',ha,hh,hh'⟩ := hU
    have hp := point n N hN' hL hτ hτ' hC hD ha hh hh' hDunit (by linarith) (by linarith)
    have hm := point (n-1) N hN' hL hτ hτ' hC hD ha hh hh' hDunit
      (by rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; linarith)
      (by rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; linarith)
    have hnx : ((n-1:ℕ):ℝ)+1/2 = (n:ℝ)-1/2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
    rw [hnx] at hm
    exact (paired_jump hn hp hm).trans (by linarith)
  exact Filter.eventually_atTop.mp hh

end WaveSafe

theorem Conjectures.Goldbach.Wave15Safe : (by
  classical
  exact
    let zeros := fun (T : ℝ) (S : Finset ℂ) => ∀ r : ℂ,
     (r ∈ S ↔ 0 < r.re ∧ r.re < 1 ∧ |r.im| ≤ T ∧ riemannZeta r = 0)
    let W := fun (S : Finset ℂ) (x : ℝ) =>
     x - (∑ r ∈ S, (analyticOrderNatAt riemannZeta r : ℂ)*(x : ℂ)^r/r).re -
     Real.log (2*Real.pi) - Real.log (1-1/x^2)/2
    let J := fun (S : Finset ℂ) (n : ℕ) => W S (n+1/2) - W S ((n : ℝ)-1/2)
    let L := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let C := fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, L n
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let T := (N : ℝ)^2
    ∃ S : Finset ℂ, zeros T S ∧ ∀ n : ℕ, 2 ≤ n → n ≤ N → |J S n - L n| ≤ 1/8) := by
  classical
  dsimp only
  obtain ⟨N₀,h⟩ := WaveSafe.eventual_model
  refine ⟨N₀,fun N hN => ?_⟩
  refine ⟨nontrivialZerosUpTo ((N:ℝ)^2),?_,?_⟩
  · intro r
    rw [mem_nontrivialZerosUpTo]
    tauto
  intro n hn hnN
  simpa only [WaveSafe.core_re] using h N hN n hn hnN
end
