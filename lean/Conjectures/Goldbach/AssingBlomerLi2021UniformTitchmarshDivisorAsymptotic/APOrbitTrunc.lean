import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitTail

/-! The two completions with finite ranges and explicit truncation errors. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Filter Fold

def live (J : ℝ) := (modes J).erase 0

theorem k_trivial (R : ℕ) (k a : ℤ) (t : ℕ) : ‖Geo.K R k a t‖ ≤ (t:ℝ) := by
  rw [Geo.K, Int.natAbs_natCast]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_expo, sum_const, nsmul_eq_mul,mul_one]
  exact_mod_cast (card_filter_le (range t) _).trans_eq (card_range _)

def term1 (M : ℝ) (c : ℕ) (m h : ℤ) :=
  majorHat ((h:ℝ)*M/c) * expo ((h:ℝ)*m/c)

theorem truncate_one :
    ∀ᶠ x : ℕ in atTop, ∀ {M H : ℝ} {c : ℕ} [NeZero c],
    0 < M → M ≤ (x:ℝ)^5 → (c:ℝ)/M ≤ (x:ℝ)^2 → W x*((c:ℝ)/M) ≤ H →
    ∀ m : ℤ,
    ‖((∑ q ∈ Icc 1 ⌊4*M⌋₊, big ((q:ℝ)/M) * (if (q:ZMod c) = m then 1 else 0)) -
      ((M / c : ℝ) : ℂ) * majorHat 0) -
       ((M / c : ℝ) : ℂ) * ∑ h ∈ live H, term1 M c m h‖ ≤ 1 / (x:ℝ)^22 := by
  obtain ⟨A,hA⟩ := reg_schwartz majorant (depth+2)
  filter_upwards [tail A] with x hx
  generalize W x = V at hx ⊢
  intro M H c inst hm hM hb hj m
  have hc : (1:ℝ) ≤ c := by exact_mod_cast NeZero.pos c
  let f (h : ℤ) := ((M/c:ℝ):ℂ) * (if h = 0 then 0 else term1 M c m h)
  have he : (∑ h ∈ modes H, f h) = ((M/c:ℝ):ℂ) * ∑ h ∈ live H, term1 M c m h := by
    by_cases h : (0:ℤ) ∈ modes H
    · rw [← add_sum_erase _ _ h,show f 0 = 0 by simp [f],zero_add,mul_sum]
      exact sum_congr rfl fun z hz => by simp [f,(mem_erase.mp hz).1]
    · rw [live,erase_eq_of_notMem h,mul_sum]
      exact sum_congr rfl fun z hz => by simp [f,show z ≠ 0 by rintro rfl; contradiction]
  have ht := hx (f:=big) (P:=1) (R:=M) (q:=(c:ℝ)) (J:=H) (g:=f) hm
    (by positivity) big_support hA (by simpa using hb) (by simpa using hj)
  have ep := poisson_one (c:=c) majorant big_support hm m
  rw [show (majorant : ℝ → ℂ) = big from rfl] at ep
  rw [majorHat,ep,← he]
  simp only [f, tsum_mul_left, term1] at ht ⊢
  apply ht
  intro h _
  split
  · rw [mul_zero,norm_zero]; positivity
  rw [norm_mul,norm_mul,norm_expo,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < M/c)]
  exact mul_le_mul_of_nonneg_right ((div_le_self hm.le hc).trans hM) (norm_nonneg _)

def term2 (S r a b v U : ℝ) {J : ℕ} (t D : ℕ) (l : ℤ) (u : ZMod J) (k : ℤ) :=
  𝓕 (slice S r a b v) ((k:ℝ)*U/((J:ℝ)*t)) *
    (ch ((k:ZMod J)*u*(t:ZMod J)⁻¹) * Geo.K (J*D) k l t)

def piece (S r a b v U : ℝ) {J : ℕ} (t D : ℕ) (l : ℤ) (u : ZMod J) :=
  ∑ z ∈ Icc 1 ⌊4*U⌋₊, slice S r a b v ((z : ℝ) / U) *
    (if (z:ZMod J) = u ∧ z.Coprime t then
      ch ((l:ZMod t) * ((D:ZMod t)*z)⁻¹) else 0)

theorem truncate_two :
    ∀ᶠ x : ℕ in atTop, ∀ {S r a b v P U K : ℝ} {J t D : ℕ} [NeZero J] [NeZero t],
      1 ≤ S → r ≤ 2 → S ≤ P → |a| * 2 ≤ P → |b| * 2 ≤ P →
      v ∈ Set.Icc (1/2:ℝ) 3 → 0 < U → U ≤ (x:ℝ)^5 →
      J.Coprime t → D.Coprime t →
      P*((J:ℝ)*t)/U ≤ (x:ℝ)^2 → W x*(P*((J:ℝ)*t)/U) ≤ K →
      ∀ (l : ℤ) (u : ZMod J),
      ‖piece S r a b v U t D l u -
        ((U / (J*t) : ℝ) : ℂ) * ∑ k ∈ modes K, term2 S r a b v U t D l u k‖ ≤ 1/(x:ℝ)^22 := by
  obtain ⟨C,hC⟩ := slice_reg (depth+2)
  filter_upwards [tail C] with x hx
  generalize W x = V at hx ⊢
  intro S r a b v P U K J t D iJ it hs hr hp ha hb hv hu hU hc hd hsize hj l u
  have hJ : (1:ℝ) ≤ J := by exact_mod_cast NeZero.pos J
  have ht : (0:ℝ) < t := by exact_mod_cast NeZero.pos t
  have hs' := zero_lt_one.trans_le hs
  let f (k : ℤ) := ((U/(J*t):ℝ):ℂ) * term2 S r a b v U t D l u k
  have h := hx (g:=f) hu (by positivity) (slice_sup hs' hr a b v)
    (hC hs hp ha hb hv) hsize hj
  have ep := poisson_two (sliceSch hs' hr a b v) (slice_sup hs' hr a b v) hu hc hd l u
  rw [show (sliceSch hs' hr a b v : ℝ → ℂ) = slice S r a b v from rfl] at ep
  rw [piece,ep]
  simp only [f, tsum_mul_left, ← mul_sum] at h
  apply h
  intro k _
  rw [term2,norm_mul,norm_mul,norm_mul,ch_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < U/((J:ℝ)*t))]
  calc
    _ ≤ U/(J*t) * (‖𝓕 (slice S r a b v) ((k:ℝ)*U/((J:ℝ)*t))‖ * t) := by
      gcongr
      exact k_trivial _ _ _ _
    _ = U/J * ‖𝓕 (slice S r a b v) ((k:ℝ)*U/((J:ℝ)*t))‖ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_self hu.le hJ).trans hU) (norm_nonneg _)

end TDAP.Complete
end
