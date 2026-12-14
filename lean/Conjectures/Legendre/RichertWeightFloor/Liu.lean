import Conjectures.Legendre.RichertWeightFloor.LiuPrefix
import Conjectures.Legendre.RichertWeightFloor.LiuMean
import Conjectures.Legendre.RichertWeightFloor.BilinearScales
import Conjectures.Legendre.RichertWeightFloor.BilinearBlock
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.VanDerCorput
import Conjectures.Legendre.RichertWeightFloor.LiuGroup

section LiuDualPart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear
noncomputable section

variable {x ξ μ ν η : ℝ} {M N q K : ℕ}

/-- Common endpoint for the first Poisson index over all products q. -/
def liuLength (x : ℝ) (M N K : ℕ) : ℕ :=
  ⌊5 * (K:ℝ) * x / ((N:ℝ)^2 * (M:ℝ)^2)⌋₊

def liuShift (x μ ν η : ℝ) : ℕ := ⌊x^(μ+ν-1/2-2*η)⌋₊

def liuPhase (ξ : ℝ) (N ℓ : ℕ) : ℝ :=
  2 * Real.sqrt ((ℓ:ℝ)*ξ) / N

def liuRate (μ ν η : ℝ) : ℝ := 1/2 - μ/2 - 2*ν - 300*η

namespace LiuSetup

lemma dual_bound (s : LiuSetup x ξ μ ν η M N)
    (hKx : (K:ℝ) ≤ x^(liuKExp μ ν η)) :
    (liuLength x M N K : ℝ) ≤ x^(66*η) := by
  have hx := s.xp
  have hn := s.np
  have hm := s.mp
  calc
    _ ≤ 5 * (K:ℝ) * x / ((N:ℝ)^2 * (M:ℝ)^2) := Nat.floor_le (by positivity)
    _ ≤ x^η * x^(liuKExp μ ν η) * x / ((N:ℝ)^2 * (M:ℝ)^2) := by
      gcongr; linarith only [s.hxη]
    _ = _ := by
      rw [s.hn,s.hm,← Real.rpow_natCast (x^ν) 2,← Real.rpow_natCast (x^μ) 2,
        ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← Real.rpow_add hx,
        ← Real.rpow_add hx, ← Real.rpow_add_one hx.ne', ← Real.rpow_sub hx]
      unfold liuKExp
      congr 1
      push_cast
      ring

lemma dual_subset (s : LiuSetup x ξ μ ν η M N)
    (hq : q ∈ Ioc (N^2) (4*N^2)) (K : ℕ) :
    let T := (K:ℝ)*ξ/q
    Ioc ⌊T/(5*(M:ℝ)^2)⌋₊ ⌊5*T/(M:ℝ)^2⌋₊ ⊆ Ioc 0 (liuLength x M N K) := by
  intro T ℓ hℓ
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hℓ
  refine mem_Ioc.mpr ⟨by omega,hb.trans (Nat.floor_mono ?_)⟩
  have hx := s.xp
  have hn := s.np
  have hm := s.mp
  have hqN := (s.q_bounds hq).2.1
  calc
    _ = 5 * (K:ℝ) * ξ / ((q:ℝ) * (M:ℝ)^2) := by unfold T; ring
    _ ≤ _ := by gcongr; exact s.hhi

lemma dual_active (s : LiuSetup x ξ μ ν η M N) {ℓ : ℕ}
    (hℓ : ℓ ∈ Ioc 0 (liuLength x M N K)) :
    x^(2*μ+2*ν-1-η) ≤ (K:ℝ) := by
  have hx := s.xp
  have hn := s.np
  have hm := s.mp
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hℓ
  have hc : (1:ℝ) ≤ 5 * (K:ℝ) * x / ((N:ℝ)^2 * (M:ℝ)^2) :=
    (show (1:ℝ) ≤ (liuLength x M N K:ℝ) by exact_mod_cast (ha.trans_le hb)).trans
      (Nat.floor_le (by positivity))
  rw [le_div_iff₀ (by positivity),one_mul] at hc
  calc
    _ = (N:ℝ)^2 * (M:ℝ)^2 / (x^η * x) := by
      rw [s.hn,s.hm,← Real.rpow_natCast (x^ν) 2,← Real.rpow_natCast (x^μ) 2,
        ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← Real.rpow_add hx,
        ← Real.rpow_add_one hx.ne', ← Real.rpow_sub hx]
      congr 1
      push_cast
      ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      exact hc.trans (by rw [mul_comm 5, mul_assoc]; gcongr; linarith only [s.hxη])

lemma shift_bounds (s : LiuSetup x ξ μ ν η M N) {ℓ : ℕ}
    (hℓ : ℓ ∈ Ioc 0 (liuLength x M N K)) :
    1 ≤ liuShift x μ ν η ∧ liuShift x μ ν η ≤ K ∧
    x^(μ+ν-1/2-3*η) ≤ (liuShift x μ ν η:ℝ) ∧
    (liuShift x μ ν η:ℝ) ≤ x^(μ+ν-1/2-2*η) := by
  have hx := s.xp
  let a := μ + ν - 1/2 - 3*η
  have ha : 1 ≤ x^a := Real.one_le_rpow s.x1 (by
    unfold a; linarith only [s.hl,s.hν,s.hη,s.ηsmall])
  have hu : (liuShift x μ ν η:ℝ) ≤ x^(μ+ν-1/2-2*η) := Nat.floor_le (by positivity)
  have hl : x^a ≤ (liuShift x μ ν η:ℝ) := by
    have hj : x^(μ+ν-1/2-2*η) < (liuShift x μ ν η:ℝ) + 1 := Nat.lt_floor_add_one _
    rw [show μ+ν-1/2-2*η = a+η by unfold a; ring,Real.rpow_add hx] at hj
    nlinarith only [ha,hj,s.hxη]
  have hk : (liuShift x μ ν η:ℝ) ≤ K :=
    hu.trans ((Real.rpow_le_rpow_of_exponent_le s.x1 (by
      linarith only [s.hη,s.hν,s.hl])).trans (s.dual_active hℓ))
  exact ⟨by exact_mod_cast ha.trans hl,by exact_mod_cast hk,hl,hu⟩

lemma phase_bounds (s : LiuSetup x ξ μ ν η M N) {ℓ : ℕ}
    (hKx : (K:ℝ) ≤ x^(liuKExp μ ν η))
    (hℓ : ℓ ∈ Ioc 0 (liuLength x M N K)) :
    let t := liuPhase ξ N ℓ
    0 < t ∧ x^(1-μ-2*ν-33*η) ≤ t / Real.sqrt K ∧
      t / Real.sqrt K ≤ x^(1-μ-2*ν+35*η) := by
  intro t
  have hx := s.xp
  have hξ := s.ξp
  have hn := s.np
  have hℓ1 : (1:ℝ) ≤ ℓ := by exact_mod_cast (mem_Ioc.mp hℓ).1
  have hℓu : (ℓ:ℝ) ≤ x^(66*η) :=
    (Nat.cast_le.mpr (mem_Ioc.mp hℓ).2).trans (s.dual_bound hKx)
  have hk := s.dual_active hℓ
  have hkp := (Real.rpow_pos_of_pos hx _).trans_le hk
  have ht : t = Real.sqrt (4*(ℓ:ℝ)*ξ)/N := by
    unfold t liuPhase
    rw [mul_assoc,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4 = 2 by norm_num]
  rw [ht]
  refine ⟨by have := zero_lt_one.trans_le hℓ1; positivity, ?_, ?_⟩
  · have htlo : x ≤ 4*(ℓ:ℝ)*ξ := by nlinarith only [s.hlo,hξ,hℓ1]
    calc
      _ ≤ Real.sqrt x / N / Real.sqrt (x^(liuKExp μ ν η)) := by
        rw [s.hn,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hx.le,
          ← Real.rpow_sub hx,← Real.rpow_sub hx]
        exact Real.rpow_le_rpow_of_exponent_le s.x1 (by unfold liuKExp; linarith only [s.hη])
      _ ≤ _ := by gcongr
  · have hthi : 4*(ℓ:ℝ)*ξ ≤ x^(1+67*η) := by
      calc
        _ ≤ x^η * x^(66*η) * x := by
          gcongr
          · linarith only [s.hxη]
          · exact s.hhi
        _ = _ := by rw [← Real.rpow_add hx,← Real.rpow_add_one hx.ne']; congr 1; ring
    calc
      _ ≤ Real.sqrt (x^(1+67*η)) / N / Real.sqrt (x^(2*μ+2*ν-1-η)) := by gcongr
      _ ≤ _ := by
        rw [s.hn,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hx.le,
          ← Real.rpow_mul hx.le,← Real.rpow_sub hx,← Real.rpow_sub hx]
        exact Real.rpow_le_rpow_of_exponent_le s.x1 (by linarith only [s.hη])

end LiuSetup

end
end LegendreFloor.Bilinear

end LiuDualPart

section LiuMeanGrowthPart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear
noncomputable section

variable {x ξ μ ν η : ℝ} {M N q K : ℕ}

namespace LiuSetup

lemma log_bound (s : LiuSetup x ξ μ ν η M N)
    (hKx : (K:ℝ) ≤ x^(liuKExp μ ν η)) :
    (1 + Real.log (2 * (K:ℝ) + 2 * (N:ℝ)))^2 ≤
      (1 + 1/(η/2))^2 * x^(2*η) := by
  have hx := s.xp
  have hη := s.hη
  have h1 : 1 ≤ 2 * (K:ℝ) + 2 * (N:ℝ) := by
    linarith only [Nat.cast_nonneg (α := ℝ) K, (show (1:ℝ) ≤ N by exact_mod_cast s.hN)]
  have h2 : 2 * (K:ℝ) + 2 * (N:ℝ) ≤ x ^ 2 := by
    nlinarith only [s.hx,s.kp hKx,s.nle]
  have hl : Real.log (2 * (K:ℝ) + 2 * (N:ℝ)) ≤ x^η / (η/2) := by
    apply (Real.log_le_rpow_div (by linarith only [h1]) (half_pos hη)).trans
    have he : (x^2)^((η:ℝ)/2) = x^η := by
      rw [← Real.rpow_natCast x 2,← Real.rpow_mul hx.le]
      congr 1
      push_cast
      ring
    rw [← he]
    gcongr
  have hu : 1 + Real.log (2 * (K:ℝ) + 2 * (N:ℝ)) ≤ (1 + 1/(η/2)) * x^η := by
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    exact add_le_add (by linarith only [s.hxη]) hl
  have hs := pow_le_pow_left₀ (by linarith only [Real.log_nonneg h1]) hu 2
  rw [mul_pow,← Real.rpow_natCast (x^η) 2,← Real.rpow_mul hx.le] at hs
  simpa only [Nat.cast_ofNat,mul_comm η] using hs

lemma shift_gain (s : LiuSetup x ξ μ ν η M N) {ℓ : ℕ}
    (hKx : (K:ℝ) ≤ x^(liuKExp μ ν η))
    (hℓ : ℓ ∈ Ioc 0 (liuLength x M N K)) :
    let Y := liuPhase ξ N ℓ / Real.sqrt K
    let R := (liuShift x μ ν η:ℝ)
    Real.sqrt (1 / R + Real.sqrt
      (Y*R / ((N:ℝ)^2 * (K:ℝ)) + 1 / (K:ℝ) + 1 / (N:ℝ)^2 + 1 / (Y*R))) ≤
      2 * x^(liuRate μ ν η) := by
  intro Y R
  have hx := s.xp
  obtain ⟨_,_,hr,hr'⟩ := s.shift_bounds hℓ
  obtain ⟨_,hy,hy'⟩ := s.phase_bounds hKx hℓ
  have hk := s.dual_active hℓ
  have hn := s.np
  have hrp : 0 < R := (Real.rpow_pos_of_pos hx _).trans_le hr
  have hyp : 0 < Y := (Real.rpow_pos_of_pos hx _).trans_le hy
  have hkp : 0 < (K:ℝ) := (Real.rpow_pos_of_pos hx _).trans_le hk
  let z := x^(liuRate μ ν η)
  have hrate (a : ℝ) (n : ℕ) (ha : a ≤ liuRate μ ν η * n) : x^a ≤ z^n := by
    rw [← Real.rpow_natCast z n]
    unfold z
    rw [← Real.rpow_mul hx.le]
    exact Real.rpow_le_rpow_of_exponent_le s.x1 ha
  have h1 : Y*R / ((N:ℝ)^2 * (K:ℝ)) ≤ z^4 := by
    calc
      _ ≤ x^(1-μ-2*ν+35*η) * x^(μ+ν-1/2-2*η) /
          ((N:ℝ)^2 * x^(2*μ+2*ν-1-η)) := by unfold Y R; gcongr
      _ ≤ z^4 := by
        rw [s.hn,← Real.rpow_natCast (x^ν) 2,← Real.rpow_mul hx.le,
          ← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_sub hx]
        apply hrate
        unfold liuRate
        push_cast
        linarith only [s.hν,s.hη]
  have h2 : 1 / (K:ℝ) ≤ z^4 := by
    calc
      _ ≤ 1 / x^(2*μ+2*ν-1-η) := by gcongr
      _ ≤ z^4 := by
        rw [one_div,← Real.rpow_neg hx.le]
        apply hrate
        unfold liuRate
        push_cast
        linarith only [s.hν,s.hη]
  have h3 : 1 / (N:ℝ)^2 ≤ z^4 := by
    rw [s.hn,← Real.rpow_natCast (x^ν) 2,← Real.rpow_mul hx.le,one_div,← Real.rpow_neg hx.le]
    apply hrate
    unfold liuRate
    push_cast
    linarith only [s.hν,s.hμ,s.hη]
  have h4 : 1 / (Y*R) ≤ z^4 := by
    calc
      _ ≤ 1 / (x^(1-μ-2*ν-33*η) * x^(μ+ν-1/2-3*η)) := by unfold Y R; gcongr
      _ ≤ z^4 := by
        rw [← Real.rpow_add hx,one_div,← Real.rpow_neg hx.le]
        apply hrate
        unfold liuRate
        push_cast
        linarith only [s.hν,s.hμ,s.hη]
  have h5 : 1 / R ≤ z^2 := by
    calc
      _ ≤ 1 / x^(μ+ν-1/2-3*η) := by unfold R; gcongr
      _ ≤ z^2 := by
        rw [one_div,← Real.rpow_neg hx.le]
        apply hrate
        unfold liuRate
        push_cast
        linarith only [s.hν,s.hη]
  have h6 : Real.sqrt (Y*R / ((N:ℝ)^2 * (K:ℝ)) + 1 / (K:ℝ) + 1 / (N:ℝ)^2 +
      1 / (Y*R)) ≤ 2*z^2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by linarith only [h1,h2,h3,h4]⟩
  change _ ≤ 2*z
  rw [Real.sqrt_le_iff]
  exact ⟨by unfold z; positivity,by linarith only [h5,h6,sq_nonneg z]⟩

end LiuSetup

end
end LegendreFloor.Bilinear

end LiuMeanGrowthPart

section LiuPoissonMaxPart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear
noncomputable section

variable {x ξ μ ν η : ℝ} {M N q K : ℕ}

private lemma liu_nonempty (K : ℕ) : (Icc K (2*K)).Nonempty :=
  ⟨K, mem_Icc.mpr ⟨le_rfl,by omega⟩⟩

/-- The maximum over right endpoints used for Abel summation at one dual index. -/
def liuSqrtSup (K q ℓ : ℕ) (ξ α : ℝ) : ℝ :=
  (Icc K (2*K)).sup' (liu_nonempty K) fun j =>
    ‖∑ k ∈ Ioc K j, eC (2 * Real.sqrt (((ℓ:ℝ) * ξ / (q:ℝ)) * (k:ℝ)) - α*(k:ℝ))‖

lemma le_liuSqrtSup {j ℓ : ℕ} {α : ℝ} (hj : K ≤ j) (hj' : j ≤ 2*K) :
    ‖∑ k ∈ Ioc K j, eC (2 * Real.sqrt (((ℓ:ℝ) * ξ / (q:ℝ)) * (k:ℝ)) - α*(k:ℝ))‖ ≤
      liuSqrtSup K q ℓ ξ α := by
  exact Finset.le_sup' (f := fun j =>
    ‖∑ k ∈ Ioc K j, eC (2 * Real.sqrt (((ℓ:ℝ) * ξ / (q:ℝ)) * (k:ℝ)) - α*(k:ℝ))‖)
    (mem_Icc.mpr ⟨hj,hj'⟩ : j ∈ Icc K (2*K))

lemma liuSqrtSup_nonneg (K q ℓ : ℕ) (ξ α : ℝ) : 0 ≤ liuSqrtSup K q ℓ ξ α :=
  (norm_nonneg _).trans (le_liuSqrtSup le_rfl (by omega))

set_option maxHeartbeats 700000 in
private lemma liuSqrtSup_choice (N K ℓ : ℕ) (ξ : ℝ) (hN : 0 < (N:ℝ))
    (hξ : 0 < ξ) (α : ℕ → ℝ) :
    ∃ J : ℕ → ℕ, (∀ q, J q ≤ 2*K) ∧
      ∀ q, liuSqrtSup K q ℓ ξ (α q) = ‖∑ k ∈ Ioc K (J q),
        eC (liuPhase ξ N ℓ * ((N:ℝ) / Real.sqrt q) * Real.sqrt k - α q * k)‖ := by
  have hp (q : ℕ) : ∃ j ∈ Icc K (2*K), liuSqrtSup K q ℓ ξ (α q) = ‖∑ k ∈ Ioc K j,
      eC (2 * Real.sqrt (((ℓ:ℝ) * ξ / (q:ℝ)) * (k:ℝ)) - α q*(k:ℝ))‖ :=
    Finset.exists_mem_eq_sup' (liu_nonempty K) _
  choose J hJ hJ' using hp
  refine ⟨J,fun q => (mem_Icc.mp (hJ q)).2,?_⟩
  intro q
  rw [hJ']
  refine congrArg (fun z : ℂ => ‖z‖) ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.sqrt_mul (by positivity),Real.sqrt_div (by positivity)]
  unfold liuPhase
  have he : 2 * (Real.sqrt ((ℓ:ℝ)*ξ) / Real.sqrt q * Real.sqrt k) =
      2 * Real.sqrt ((ℓ:ℝ)*ξ) / (N:ℝ) * ((N:ℝ) / Real.sqrt q) * Real.sqrt k := by
    rw [div_mul_div_comm]
    field_simp
  rw [he]

def LiuMaxMean (η C : ℝ) : Prop :=
  ∀ {x ξ μ ν : ℝ} {M N K ℓ : ℕ}, LiuSetup x ξ μ ν η M N →
    (K:ℝ) ≤ x^(liuKExp μ ν η) → ℓ ∈ Ioc 0 (liuLength x M N K) →
    ∀ α : ℕ → ℝ,
      (∑ q ∈ Ioc (N^2) (4*N^2), liuSqrtSup K q ℓ ξ (α q)) ≤
        C * (N:ℝ)^2 * (K:ℝ) * x^(2*η + liuRate μ ν η)

theorem liu_max_mean (hSqrt : LiuSqrtMean) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ LiuMaxMean η C := by
  obtain ⟨C,hC,h⟩ := hSqrt
  refine ⟨2*C*(1+1/(η/2))^2,by positivity,?_⟩
  intro x ξ μ ν M N K ℓ s hKx hℓ α
  obtain ⟨J,hJ,hJ'⟩ := liuSqrtSup_choice N K ℓ ξ s.np s.ξp α
  obtain ⟨hR,hRK,_,_⟩ := s.shift_bounds hℓ
  have ht := (s.phase_bounds hKx hℓ).1
  have hx := s.xp
  simp_rw [hJ']
  apply (h N K _ _ α J s.hN hR hRK ht hJ).trans
  calc
    _ ≤ C * (N:ℝ)^2 * (K:ℝ) * ((1 + 1/(η/2))^2 * x^(2*η)) *
        (2 * x^(liuRate μ ν η)) := by
      have hy := (s.phase_bounds hKx hℓ).2.1
      have hk := (Real.rpow_pos_of_pos hx _).trans_le (s.dual_active hℓ)
      have hr : 0 < (liuShift x μ ν η:ℝ) := by exact_mod_cast hR
      have hn := s.np
      gcongr
      · exact s.log_bound hKx
      · exact s.shift_gain hKx hℓ
    _ = _ := by rw [Real.rpow_add hx]; ring

end
end LegendreFloor.Bilinear

end LiuPoissonMaxPart

section LiuPoissonBlockPart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear
noncomputable section

variable {x ξ μ ν η : ℝ} {M N q K : ℕ}

namespace LiuSetup

lemma amplitude (s : LiuSetup x ξ μ ν η M N) {ℓ : ℕ}
    (hq : q ∈ Ioc (N^2) (4*N^2)) (hℓ : ℓ ∈ Ioc 0 (liuLength x M N K)) :
    Real.sqrt ((M:ℝ)^3 / ((K:ℝ)*ξ/q)) ≤ x^(μ/2+η) := by
  have hx := s.xp
  have hξ := s.ξp
  have hk := s.dual_active hℓ
  have hqN := (s.q_bounds hq).2.2
  have ha : (M:ℝ)^3 / ((K:ℝ)*ξ/q) ≤ x^(μ+2*η) := by
    calc
      _ = (M:ℝ)^3 * (q:ℝ) / ((K:ℝ)*ξ) := by rw [div_div_eq_mul_div]
      _ ≤ (M:ℝ)^3 * (4*(N:ℝ)^2) / (x^(2*μ+2*ν-1-η)*(x/2)) := by
        have := s.hlo
        gcongr
      _ = (M:ℝ)^3 * (N:ℝ)^2 * 8 / (x^(2*μ+2*ν-1-η)*x) := by ring
      _ ≤ (M:ℝ)^3 * (N:ℝ)^2 * x^η / (x^(2*μ+2*ν-1-η)*x) := by
        gcongr; linarith only [s.hxη]
      _ = x^(μ+2*η) := by
        rw [s.hm,s.hn,← Real.rpow_natCast (x^μ) 3,← Real.rpow_natCast (x^ν) 2,
          ← Real.rpow_mul hx.le,← Real.rpow_mul hx.le,
          ← Real.rpow_add hx,← Real.rpow_add hx,
          ← Real.rpow_add_one hx.ne',← Real.rpow_sub hx]
        congr 1
        push_cast
        ring
  apply (Real.sqrt_le_sqrt ha).trans_eq
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hx.le]
  congr 1
  ring

lemma dual_total (s : LiuSetup x ξ μ ν η M N)
    (hq : q ∈ Ioc (N^2) (4*N^2)) (K : ℕ) (α : ℝ) :
    let T := (K:ℝ)*ξ/q
    Real.sqrt ((M:ℝ)^3 / T) *
        (∑ ℓ ∈ Ioc ⌊T/(5*(M:ℝ)^2)⌋₊ ⌊5*T/(M:ℝ)^2⌋₊, liuSqrtSup K q ℓ ξ α) ≤
      x^(μ/2+η)*(∑ ℓ ∈ Ioc 0 (liuLength x M N K), liuSqrtSup K q ℓ ξ α) := by
  intro T
  have hx := s.xp
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (s.dual_subset hq K)
    (f := fun ℓ => Real.sqrt ((M:ℝ)^3 / T) * liuSqrtSup K q ℓ ξ α)
    (fun ℓ _ _ => mul_nonneg (Real.sqrt_nonneg _) (liuSqrtSup_nonneg _ _ _ _ _))).trans ?_
  exact Finset.sum_le_sum fun ℓ hℓ =>
    mul_le_mul_of_nonneg_right (s.amplitude hq hℓ) (liuSqrtSup_nonneg _ _ _ _ _)

lemma short_err (s : LiuSetup x ξ μ ν η M N)
    (hKx : (K:ℝ) ≤ x^(liuKExp μ ν η)) :
    (K:ℝ)/(M:ℝ) ≤ x^(2*μ-1/2-80*η) := by
  have hx := s.xp
  rw [s.hm]
  calc
    _ ≤ x^(liuKExp μ ν η) / x^μ := by gcongr
    _ ≤ _ := by
      rw [← Real.rpow_sub hx]
      exact Real.rpow_le_rpow_of_exponent_le s.x1 (by
        unfold liuKExp
        linarith only [s.hν,s.hl,s.hη])

end LiuSetup

def LiuBlockOne (C : ℝ) : Prop :=
  ∀ {x ξ μ ν η : ℝ} {M N q K K₁ : ℕ}, LiuSetup x ξ μ ν η M N →
    q ∈ Ioc (N^2) (4*N^2) → 1 ≤ K → K₁ ≤ 2*K → (K:ℝ) ≤ x^(liuKExp μ ν η) →
    ∀ α : ℝ,
      ‖∑ k ∈ Ioc K K₁, eC (-α * (k:ℝ)) *
        phiSumBR (phiOrderBR (1/10)) (M:ℝ) ((k:ℝ)*ξ/(q:ℝ))‖ ≤
      C * (x^(μ/2+η)*(∑ ℓ ∈ Ioc 0 (liuLength x M N K), liuSqrtSup K q ℓ ξ α) +
        x^(2*μ-1/2-80*η))

theorem liu_block_one (h : LiuBlockOfSqrt) : ∃ C : ℝ, 0 < C ∧ LiuBlockOne C := by
  obtain ⟨C,hC,hb⟩ := h
  refine ⟨C,hC,?_⟩
  intro x ξ μ ν η M N q K K₁ s hq hK hK₁ hKx α
  have hx := s.xp
  by_cases hlt : K < K₁
  · have hqp := (s.q_bounds hq).1
    obtain ⟨hY,_,hT⟩ := s.freq hq hK
    have hh := hb M q K K₁ ξ α s.hM hqp hK hlt hK₁ hY hT
      (fun ℓ => liuSqrtSup K q ℓ ξ α) (by
        intro ℓ _ j hj
        obtain ⟨hj,hj'⟩ := mem_Ioc.mp hj
        exact le_liuSqrtSup hj.le (hj'.trans hK₁))
    exact hh.trans (mul_le_mul_of_nonneg_left
      (add_le_add (s.dual_total hq K α) (s.short_err hKx)) hC.le)
  · rw [Finset.Ioc_eq_empty (by omega),Finset.sum_empty,norm_zero]
    have hnn : 0 ≤ ∑ ℓ ∈ Ioc 0 (liuLength x M N K), liuSqrtSup K q ℓ ξ α :=
      Finset.sum_nonneg fun _ _ => liuSqrtSup_nonneg _ _ _ _ _
    positivity

end
end LegendreFloor.Bilinear

end LiuPoissonBlockPart

section LiuThirdPart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear

noncomputable section

private def sqrtPhaseDeriv (c α : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t => 2 * Real.sqrt c * t ^ (1 / 2 : ℝ) - α * t
  | 1 => fun t => Real.sqrt c * t ^ (-(1 / 2 : ℝ)) - α
  | 2 => fun t => -(1 / 2 : ℝ) * Real.sqrt c * t ^ (-(3 / 2 : ℝ))
  | _ + 3 => fun t => (3 / 4 : ℝ) * Real.sqrt c * t ^ (-(5 / 2 : ℝ))

private theorem sqrtPhaseDeriv_chain {c α t : ℝ} (ht : 0 < t) (j : ℕ) (hj : j < 3) :
    HasDerivAt (sqrtPhaseDeriv c α j) (sqrtPhaseDeriv c α (j + 1) t) t := by
  interval_cases j
  · have h := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl ht.ne')).const_mul
        (2 * Real.sqrt c)
    have hlin := (hasDerivAt_id' t).const_mul α
    apply (h.fun_sub hlin).congr_deriv
    norm_num [sqrtPhaseDeriv]
    ring
  · have h := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl ht.ne')).const_mul
        (Real.sqrt c)
    apply (h.sub_const α).congr_deriv
    norm_num [sqrtPhaseDeriv]
    ring
  · have h := (Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl ht.ne')).const_mul
        (-(1 / 2 : ℝ) * Real.sqrt c)
    apply h.congr_deriv
    norm_num [sqrtPhaseDeriv]
    ring

private theorem sqrtPhaseDeriv_band {K Y c α t : ℝ} (hK : 0 < K) (hY : 0 < Y) (hc : 0 < c)
    (hlo : Y ^ 2 / 5 ≤ c / K) (hhi : c / K ≤ 5 * Y ^ 2)
    (hKt : K ≤ t) (htK : t ≤ 3 * K) :
    Y / (128 * K ^ 2) ≤ sqrtPhaseDeriv c α 3 t ∧
      sqrtPhaseDeriv c α 3 t ≤ 384 * (Y / (128 * K ^ 2)) := by
  have ht : 0 < t := hK.trans_le hKt
  have hcb₁ := (le_div_iff₀ hK).mp hlo
  have hcb₂ := (div_le_iff₀ hK).mp hhi
  have hsq : (Real.sqrt K) ^ 2 = K := Real.sq_sqrt hK.le
  have hlo' : Y * Real.sqrt K / 3 ≤ Real.sqrt c := by
    apply (sq_le_sq₀ (by positivity : 0 ≤ Y * Real.sqrt K / 3) (Real.sqrt_nonneg _)).mp
    rw [div_pow, mul_pow, hsq, Real.sq_sqrt hc.le]
    nlinarith only [hcb₁, mul_nonneg (sq_nonneg Y) hK.le]
  have hhi' : Real.sqrt c ≤ 3 * Y * Real.sqrt K := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity : 0 ≤ 3 * Y * Real.sqrt K)).mp
    rw [mul_pow, mul_pow, hsq, Real.sq_sqrt hc.le]
    nlinarith only [hcb₂, mul_nonneg (sq_nonneg Y) hK.le]
  have htlo : (1 / 27 : ℝ) * K ^ (-(5 / 2 : ℝ)) ≤ t ^ (-(5 / 2 : ℝ)) := by
    calc
      _ ≤ (3 : ℝ) ^ (-(5 / 2 : ℝ)) * K ^ (-(5 / 2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
          (show (-3 : ℝ) ≤ -(5 / 2 : ℝ) by norm_num)
        norm_num [Real.rpow_neg (show (0 : ℝ) ≤ 3 by norm_num) (3 : ℝ), Real.rpow_natCast] at h ⊢
        exact h
      _ = (3 * K) ^ (-(5 / 2 : ℝ)) := (Real.mul_rpow (by norm_num) hK.le).symm
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos ht htK (by norm_num)
  have hthi : t ^ (-(5 / 2 : ℝ)) ≤ K ^ (-(5 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hK hKt (by norm_num)
  have hprod : Real.sqrt K * K ^ (-(5 / 2 : ℝ)) = 1 / K ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hK]
    rw [show (1 / 2 : ℝ) + -(5 / 2 : ℝ) = -(2 : ℝ) by norm_num,
      Real.rpow_neg hK.le, Real.rpow_two, one_div]
  change _ ≤ (3 / 4 : ℝ) * Real.sqrt c * t ^ (-(5 / 2 : ℝ)) ∧
    (3 / 4 : ℝ) * Real.sqrt c * t ^ (-(5 / 2 : ℝ)) ≤ _
  constructor
  · have hb := mul_le_mul
      (mul_le_mul_of_nonneg_left hlo' (by norm_num : (0 : ℝ) ≤ 3 / 4)) htlo (by positivity)
      (by positivity : 0 ≤ (3 / 4 : ℝ) * Real.sqrt c)
    have he : (3 / 4 : ℝ) * (Y * Real.sqrt K / 3) * ((1 / 27 : ℝ) * K ^ (-(5 / 2 : ℝ))) =
        (1 / 108 : ℝ) * (Y / K ^ 2) := by
      calc
        _ = (1 / 108 : ℝ) * Y * (Real.sqrt K * K ^ (-(5 / 2 : ℝ))) := by ring
        _ = _ := by rw [hprod]; ring
    rw [he] at hb
    have hscale : Y / (128 * K ^ 2) ≤ (1 / 108 : ℝ) * (Y / K ^ 2) := by
      rw [div_mul_eq_div_div_swap]
      linarith only [show 0 ≤ Y / K ^ 2 by positivity]
    exact hscale.trans hb
  · have hb := mul_le_mul (mul_le_mul_of_nonneg_left hhi' (by norm_num : (0 : ℝ) ≤ 3 / 4))
      hthi (by positivity) (by positivity : 0 ≤ (3 / 4 : ℝ) * (3 * Y * Real.sqrt K))
    have he : (3 / 4 : ℝ) * (3 * Y * Real.sqrt K) * K ^ (-(5 / 2 : ℝ)) =
        (9 / 4 : ℝ) * (Y / K ^ 2) := by
      calc
        _ = (9 / 4 : ℝ) * Y * (Real.sqrt K * K ^ (-(5 / 2 : ℝ))) := by ring
        _ = _ := by rw [hprod]; ring
    rw [he] at hb
    have hscale : (9 / 4 : ℝ) * (Y / K ^ 2) ≤ 384 * (Y / (128 * K ^ 2)) := by
      rw [div_mul_eq_div_div_swap]
      linarith only [show 0 ≤ Y / K ^ 2 by positivity]
    exact hb.trans hscale

private theorem sum_Ioc_nat_eq_Icc_int (K J : ℕ) (f : ℤ → ℂ) :
    (∑ k ∈ Ioc K J, f (k : ℤ)) =
      ∑ k ∈ Icc (((K + 1 : ℕ) : ℤ)) (J : ℤ), f k := by
  apply sum_bij (fun (k : ℕ) _ => (k : ℤ))
  · intro k hk
    have h := mem_Ioc.mp hk
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a ha b hb he
    exact_mod_cast he
  · intro k hk
    have h := mem_Icc.mp hk
    exact ⟨k.toNat, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intros
    rfl

private theorem third_monomials {K Y : ℝ} (hK : 0 < K) (hY : 0 < Y) :
    K * (Y / (128 * K ^ 2)) ^ (1 / 6 : ℝ) =
        (128 : ℝ) ^ (-(1 / 6 : ℝ)) * (K ^ (2 / 3 : ℝ) * Y ^ (1 / 6 : ℝ)) ∧
      K ^ (1 / 2 : ℝ) * (Y / (128 * K ^ 2)) ^ (-(1 / 6 : ℝ)) =
        (128 : ℝ) ^ (1 / 6 : ℝ) * (K ^ (5 / 6 : ℝ) * Y ^ (-(1 / 6 : ℝ))) := by
  have hpow (a b : ℝ) : K ^ a * (Y / (128 * K ^ 2)) ^ b =
      (128 : ℝ) ^ (-b) * (K ^ (a - 2 * b) * Y ^ b) := by
    rw [Real.div_rpow hY.le (by positivity), Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 128) (by positivity),
      ← Real.rpow_two K, ← Real.rpow_mul hK.le, div_eq_mul_inv, mul_inv_rev,
      ← Real.rpow_neg hK.le, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 128)]
    calc
      _ = ((128 : ℝ) ^ (-b)) * ((K ^ a * K ^ (-(2 * b))) * Y ^ b) := by ring
      _ = _ := by rw [← Real.rpow_add hK, sub_eq_add_neg]
  constructor
  · simpa only [Real.rpow_one, show (1 : ℝ) - 2 * (1 / 6 : ℝ) = 2 / 3 by norm_num] using hpow 1 (1 / 6)
  · simpa only [neg_neg, show (1 / 2 : ℝ) - 2 * (-(1 / 6 : ℝ)) = 5 / 6 by norm_num] using
      hpow (1 / 2) (-(1 / 6))

set_option maxHeartbeats 1000000 in
theorem liu_sqrt_third (c α Y : ℝ) (K J : ℕ) (hc : 0 < c) (hK : 1 ≤ K)
    (_hKJ : K < J) (hJ : J ≤ 2 * K) (hY : 10 ≤ Y)
    (hlo : Y ^ 2 / 5 ≤ c / (K : ℝ)) (hhi : c / (K : ℝ) ≤ 5 * Y ^ 2) :
    ‖∑ k ∈ Ioc K J, eC (2 * Real.sqrt (c * (k : ℝ)) - α * (k : ℝ))‖ ≤
      (higherDerivativeConstant 1 * 384 * 128) *
        ((K : ℝ) ^ (2 / 3 : ℝ) * Y ^ (1 / 6 : ℝ) +
          (K : ℝ) ^ (5 / 6 : ℝ) * Y ^ (-(1 / 6 : ℝ))) := by
  let p : ℤ := (K + 1 : ℕ)
  let q : ℤ := J
  let lam : ℝ := Y / (128 * (K : ℝ) ^ 2)
  have hK₀ : (0 : ℝ) < K := by exact_mod_cast hK
  have hY₀ : 0 < Y := by linarith only [hY]
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hsize : ((Icc p q).card : ℝ) ≤ (K : ℝ) := by
    apply Nat.cast_le.mpr
    rw [Int.card_Icc]
    dsimp [p, q]
    omega
  have hregion (t : ℝ) (ht : t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1)) :
      (K : ℝ) ≤ t ∧ t ≤ 3 * (K : ℝ) := by
    have h₁ := ht.1
    have h₂ := ht.2
    dsimp [p, q] at h₁ h₂
    push_cast at h₁ h₂
    have hJR : (J : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hJ
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    exact ⟨by linarith only [h₁], by linarith only [h₂, hJR, hK1]⟩
  have h :
      ‖∑ k ∈ Icc p q, LeanLab.BakerHarmanPintz1997.PortedVanDerCorput.eK
          (sqrtPhaseDeriv c α 0 (k : ℝ))‖ ≤
        higherDerivativeConstant 1 * 384 * ((K : ℝ) * lam ^ (1 / 6 : ℝ) +
          (K : ℝ) ^ (1 / 2 : ℝ) * lam ^ (-(1 / 6 : ℝ))) := by
    have hchain (j : ℕ) (hj : j < 3) (t : ℝ) (ht : t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1)) :=
      sqrtPhaseDeriv_chain (hK₀.trans_le (hregion t ht).1) (c := c) (α := α) j hj
    have hband (t : ℝ) (ht : t ∈ Set.Icc (p : ℝ) ((q : ℝ) + 1)) :=
      sqrtPhaseDeriv_band (α := α) hK₀ hY₀ hc hlo hhi (hregion t ht).1 (hregion t ht).2
    have hh := higher_derivative_signed 1 (sqrtPhaseDeriv c α) p q hK₀ hlam
      (A := 384) (by norm_num) hsize hchain hband
    norm_num at hh ⊢
    exact hh
  let F : ℤ → ℂ := fun k =>
    LeanLab.BakerHarmanPintz1997.PortedVanDerCorput.eK (sqrtPhaseDeriv c α 0 (k : ℝ))
  have hsum : (∑ k ∈ Ioc K J, eC (2 * Real.sqrt (c * (k : ℝ)) - α * (k : ℝ))) =
      ∑ k ∈ Icc p q, F k := by
    apply Eq.trans _ (sum_Ioc_nat_eq_Icc_int K J F)
    apply sum_congr rfl
    intro k _
    simp only [F, Int.cast_natCast, inv_eC_eq_eK, sqrtPhaseDeriv, Real.sqrt_mul hc.le]
    rw [Real.sqrt_eq_rpow (k : ℝ), mul_assoc]
  rw [hsum]
  change ‖∑ k ∈ Icc p q, F k‖ ≤ _ at h
  apply h.trans
  obtain ⟨h₁, h₂⟩ := third_monomials hK₀ hY₀
  dsimp only [lam]
  rw [h₁, h₂]
  have hC : 0 ≤ higherDerivativeConstant 1 * 384 := by
    have h := two_le_higherDerivativeConstant 1
    positivity
  have h128 (a : ℝ) (ha : a ≤ 1) : (128 : ℝ) ^ a ≤ 128 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 128) ha
  rw [mul_assoc (higherDerivativeConstant 1 * 384)]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [mul_add (128 : ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_right (h128 _ (by norm_num)) (by positivity))
    (mul_le_mul_of_nonneg_right (h128 _ (by norm_num)) (by positivity))

theorem liu_third_block :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M q K K₁ : ℕ) (ξ α : ℝ), 2 ≤ M → 1 ≤ q → 1 ≤ K → K < K₁ → K₁ ≤ 2 * K →
        let Y := ξ / ((q : ℝ) * (M : ℝ))
        10 ≤ Y → (M : ℝ) ^ (11 / 10 : ℝ) ≤ (K : ℝ) * ξ / (q : ℝ) →
        ‖∑ k ∈ Ioc K K₁,
          eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ))‖ ≤
        C * ((K : ℝ) ^ (7 / 6 : ℝ) * Y ^ (2 / 3 : ℝ) +
          (K : ℝ) ^ (4 / 3 : ℝ) * Y ^ (1 / 3 : ℝ) + (K : ℝ) / (M : ℝ)) := by
  obtain ⟨Cp, hCp, hP⟩ := liu_block_of_sqrt lemma3_poisson_b
  let A : ℝ := higherDerivativeConstant 1 * 384 * 128
  have hA : 0 < A := by
    have h := two_le_higherDerivativeConstant 1
    dsimp [A]
    positivity
  let C : ℝ := Cp * max (5 * A) 1
  refine ⟨C, mul_pos hCp (zero_lt_one.trans_le (le_max_right _ _)), ?_⟩
  intro M q K K₁ ξ α hM hq hK hKK₁ hK₁2 Y hY hTge
  have hM₀ : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq
  have hK₀ : (0 : ℝ) < K := by exact_mod_cast hK
  have hY₀ : 0 < Y := by linarith only [hY]
  have hξ := (div_pos_iff_of_pos_right (mul_pos hq₀ hM₀)).mp hY₀
  let T : ℝ := (K : ℝ) * ξ / (q : ℝ)
  let Lset := Ioc ⌊T / (5 * (M : ℝ) ^ 2)⌋₊ ⌊5 * T / (M : ℝ) ^ 2⌋₊
  let B := (K : ℝ) ^ (2 / 3 : ℝ) * Y ^ (1 / 6 : ℝ) +
    (K : ℝ) ^ (5 / 6 : ℝ) * Y ^ (-(1 / 6 : ℝ))
  let G := (K : ℝ) ^ (7 / 6 : ℝ) * Y ^ (2 / 3 : ℝ) +
    (K : ℝ) ^ (4 / 3 : ℝ) * Y ^ (1 / 3 : ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hmain := hP M q K K₁ ξ α hM hq hK hKK₁ hK₁2 hY hTge (fun _ => A * B)
    (by
      intro ℓ hℓ j hj
      obtain ⟨hc, hl, hu⟩ := poissonIndex_scale hM₀ hq₀ hK₀ hξ hℓ
      exact liu_sqrt_third _ α Y K j hc hK (mem_Ioc.mp hj).1
        ((mem_Ioc.mp hj).2.trans hK₁2) hY hl hu)
  change _ ≤ Cp * (Real.sqrt ((M : ℝ) ^ 3 / T) * (∑ _ℓ ∈ Lset, A * B) + (K : ℝ) / M) at hmain
  rw [sum_const, nsmul_eq_mul, ← mul_assoc] at hmain
  have hG_eq : Real.sqrt ((K : ℝ) * Y) * B = G := by
    dsimp only [B, G]
    rw [Real.sqrt_eq_rpow, Real.mul_rpow hK₀.le hY₀.le, mul_add]
    have hpow (a b : ℝ) : (K : ℝ) ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) * ((K : ℝ) ^ a * Y ^ b) =
        (K : ℝ) ^ (1 / 2 + a) * Y ^ (1 / 2 + b) := by
      rw [Real.rpow_add hK₀, Real.rpow_add hY₀]
      ring
    rw [hpow, hpow]
    norm_num
  have hm : (Real.sqrt ((M : ℝ) ^ 3 / T) * (Lset.card : ℝ)) * (A * B) ≤
      (5 * A) * G := by
    calc
      _ ≤ (5 * Real.sqrt ((K : ℝ) * Y)) * (A * B) :=
        mul_le_mul_of_nonneg_right (poissonIndex_mass hM₀ hq₀ hK₀ hξ) (by positivity)
      _ = _ := by rw [← hG_eq]; ring
  change _ ≤ C * (G + (K : ℝ) / M)
  apply hmain.trans
  dsimp only [C]
  rw [mul_assoc Cp]
  apply mul_le_mul_of_nonneg_left _ hCp.le
  rw [mul_add (max (5 * A) 1)]
  exact add_le_add (hm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hG))
    (le_mul_of_one_le_left (by positivity) (le_max_right _ _))

end

end LegendreFloor.Bilinear

end LiuThirdPart

section LiuThirdCostPart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear

noncomputable section

theorem liu_third_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ {x ξ μ ν η : ℝ} {M N q K K₁ : ℕ},
      LiuSetup x ξ μ ν η M N → q ∈ Ioc (N ^ 2) (4 * N ^ 2) →
      1 ≤ K → K < K₁ → K₁ ≤ 2 * K → (K : ℝ) ≤ x ^ (liuKExp μ ν η) →
      ∀ α : ℝ, ‖∑ k ∈ Ioc K K₁,
        eC (-α * (k : ℝ)) * phiSumBR (phiOrderBR (1 / 10)) (M : ℝ) ((k : ℝ) * ξ / (q : ℝ))‖ ≤
      C * x ^ (μ - 80 * η) := by
  obtain ⟨C, hC, hblock⟩ := liu_third_block
  refine ⟨3 * C, by positivity, ?_⟩
  intro x ξ μ ν η M N q K K₁ s hq hK hKK₁ hK₁2 hKx α
  obtain ⟨hY, hYx, hT⟩ := s.freq hq hK
  let Y := ξ / ((q : ℝ) * (M : ℝ))
  let u := liuKExp μ ν η
  let v := 1 - μ - 2 * ν
  let w := μ - 80 * η
  change 10 ≤ Y at hY
  change Y ≤ x ^ v at hYx
  change (K : ℝ) ≤ x ^ u at hKx
  have hq₁ : 1 ≤ q := by have := (mem_Ioc.mp hq).1; omega
  have hY₀ : 0 ≤ Y := by linarith only [hY]
  have hx₀ : 0 < x := s.xp
  have hx₁ : 1 ≤ x := by have h := s.hx; linarith only [h]
  have hp (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : u * a + v * b ≤ w) :
      (K : ℝ) ^ a * Y ^ b ≤ x ^ w := by
    calc
      _ ≤ (x ^ u) ^ a * (x ^ v) ^ b :=
        mul_le_mul (Real.rpow_le_rpow (by positivity) hKx ha)
          (Real.rpow_le_rpow hY₀ hYx hb) (by positivity) (by positivity)
      _ = x ^ (u * a + v * b) := by
        rw [← Real.rpow_mul hx₀.le, ← Real.rpow_mul hx₀.le, ← Real.rpow_add hx₀]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx₁ h
  have h₁ := hp (7 / 6) (2 / 3) (by norm_num) (by norm_num) (by
    dsimp [u, v, w, liuKExp]
    linarith only [s.hμ, s.hν, s.hη])
  have h₂ := hp (4 / 3) (1 / 3) (by norm_num) (by norm_num) (by
    dsimp [u, v, w, liuKExp]
    linarith only [s.hμ, s.hν, s.hη])
  have h₃ : (K : ℝ) / (M : ℝ) ≤ x ^ w := by
    rw [s.hm]
    calc
      _ ≤ x ^ u / x ^ μ := div_le_div_of_nonneg_right hKx (by positivity)
      _ = x ^ (u - μ) := (Real.rpow_sub hx₀ _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx₁ (by
        dsimp [u, w, liuKExp]
        linarith only [s.hν, s.hη])
  have h := hblock M q K K₁ ξ α s.hM hq₁ hK hKK₁ hK₁2 hY hT
  apply h.trans
  calc
    _ ≤ C * (x ^ w + x ^ w + x ^ w) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) hC.le
    _ = _ := by ring

end

end LegendreFloor.Bilinear

end LiuThirdCostPart

section LiuBlockPart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear
noncomputable section

variable {x ξ μ ν η : ℝ} {M N q K : ℕ}

namespace LiuSetup

lemma dual_cost (s : LiuSetup x ξ μ ν η M N)
    (hKx : (K:ℝ) ≤ x^(liuKExp μ ν η)) :
    x^(μ/2+η) * (liuLength x M N K:ℝ) * (K:ℝ) * x^(2*η + liuRate μ ν η) ≤
      x^(2*μ-1/2-80*η) := by
  have hx := s.xp
  calc
    _ ≤ x^(μ/2+η) * x^(66*η) * x^(liuKExp μ ν η) * x^(2*η + liuRate μ ν η) := by
      have := s.dual_bound hKx
      gcongr
    _ ≤ _ := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx]
      exact Real.rpow_le_rpow_of_exponent_le s.x1 (by
        unfold liuKExp liuRate
        linarith only [s.hη])

lemma max_total (s : LiuSetup x ξ μ ν η M N) {A : ℝ} (hA : 0 < A) (hm : LiuMaxMean η A)
    (hKx : (K:ℝ) ≤ x^(liuKExp μ ν η)) (α : ℕ → ℝ) :
    x^(μ/2+η) * (∑ q ∈ Ioc (N^2) (4*N^2),
        ∑ ℓ ∈ Ioc 0 (liuLength x M N K), liuSqrtSup K q ℓ ξ (α q)) ≤
      A * (N:ℝ)^2 * x^(2*μ-1/2-80*η) := by
  have hx := s.xp
  rw [Finset.sum_comm]
  calc
    _ ≤ x^(μ/2+η) * (∑ _ℓ ∈ Ioc 0 (liuLength x M N K),
        A * (N:ℝ)^2 * (K:ℝ) * x^(2*η + liuRate μ ν η)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ hℓ => hm s hKx hℓ α) (by positivity)
    _ = A * (N:ℝ)^2 * (x^(μ/2+η) * (liuLength x M N K:ℝ) * (K:ℝ) *
        x^(2*η + liuRate μ ν η)) := by
      rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (s.dual_cost hKx) (by positivity)

lemma mean_block (s : LiuSetup x ξ μ ν η M N) {A C : ℝ}
    (hA : 0 < A) (hm : LiuMaxMean η A) (hC : 0 < C) (hb : LiuBlockOne C)
    (hK : 1 ≤ K) (hKx : (K:ℝ) ≤ x^(liuKExp μ ν η))
    (α : ℕ → ℝ) (J : ℕ → ℕ) (hJ : ∀ q, J q ≤ 2*K) :
    (∑ q ∈ Ioc (N^2) (4*N^2), ‖∑ k ∈ Ioc K (J q),
       eC (-α q * (k:ℝ)) * phiSumBR (phiOrderBR (1/10)) (M:ℝ) ((k:ℝ)*ξ/(q:ℝ))‖) ≤
      (C * (A+3)) * (N:ℝ)^2 * x^(2*μ-1/2-80*η) := by
  have hn : (↑((Ioc (N^2) (4*N^2)).card):ℝ) = 3*(N:ℝ)^2 := by
    rw [Nat.card_Ioc,show 4*N^2-N^2=3*N^2 by omega]
    push_cast
    rfl
  calc
    _ ≤ (∑ q ∈ Ioc (N^2) (4*N^2),
        C * (x^(μ/2+η)*(∑ ℓ ∈ Ioc 0 (liuLength x M N K), liuSqrtSup K q ℓ ξ (α q)) +
          x^(2*μ-1/2-80*η))) :=
      Finset.sum_le_sum fun q hq => hb s hq hK (hJ q) hKx (α q)
    _ ≤ C * (A * (N:ℝ)^2 * x^(2*μ-1/2-80*η) + 3*(N:ℝ)^2 * x^(2*μ-1/2-80*η)) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,hn]
      exact mul_le_mul_of_nonneg_left (add_le_add_left (s.max_total hA hm hKx α) _) hC.le
    _ = _ := by ring

end LiuSetup

theorem liu_block (hSqrt : LiuSqrtMean) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ LiuBlockBound η C := by
  obtain ⟨A,hA,hm⟩ := liu_max_mean hSqrt η hη
  obtain ⟨C,hC,hb⟩ := liu_block_one (liu_block_of_sqrt lemma3PoissonBR)
  obtain ⟨D,hD,ht⟩ := liu_third_cost
  refine ⟨max D (C*(A+3)),by positivity,?_⟩
  intro x ξ μ ν M N K s hK hKx α J hJ U
  have hx := s.xp
  constructor
  · intro q hq
    by_cases hj : K < J q
    · exact (ht s hq hK hj (hJ q) hKx (α q)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · unfold U
      rw [Finset.Ioc_eq_empty (by omega),Finset.sum_empty,norm_zero]
      positivity
  · exact (s.mean_block hA hm hC hb hK hKx α J hJ).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))

end
end LegendreFloor.Bilinear

end LiuBlockPart

section LiuMeshPart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear
noncomputable section

variable {x ξ μ ν η : ℝ} {M N q K : ℕ}

/-- Localize each ratio h/n to a moving interval of reciprocal length B. -/
def liuMesh (x μ η : ℝ) : ℝ := x^(1-2*μ-64*η)

namespace LiuSetup

variable {H : ℕ}

lemma height (s : LiuSetup x ξ μ ν η M N) {y ε : ℝ} (he : η = ε/20)
    (hy : x^((1:ℝ)/2-ε) ≤ y)
    (hH : (H:ℝ) ≤ 8*((M:ℝ)*(N:ℝ))/y*x^(2*(ε/20))) :
    (H:ℝ) ≤ (N:ℝ)*x^(μ-1/2+23*η) := by
  have hx := s.xp
  calc
    _ ≤ x^η*((M:ℝ)*(N:ℝ))/x^((1:ℝ)/2-ε)*x^(2*(ε/20)) := hH.trans (by
      gcongr
      linarith only [s.hxη])
    _ = _ := by
      rw [s.hm,mul_comm (x^μ),← mul_assoc,mul_comm (x^η),mul_assoc (N:ℝ),
        mul_div_assoc,mul_assoc,← Real.rpow_add hx,← Real.rpow_sub hx,← Real.rpow_add hx]
      congr 2
      linarith only [he]

lemma mesh_pos (s : LiuSetup x ξ μ ν η M N) : 0 < liuMesh x μ η :=
  Real.rpow_pos_of_pos s.xp _

lemma mesh_cutoff (s : LiuSetup x ξ μ ν η M N) :
    (⌊4*(N:ℝ)^2/liuMesh x μ η⌋₊:ℝ) ≤ x^(liuKExp μ ν η) := by
  have hx := s.xp
  have hb := s.mesh_pos
  apply (Nat.floor_le (by positivity)).trans
  calc
    _ ≤ x^η*(N:ℝ)^2/liuMesh x μ η := by gcongr; linarith only [s.hxη]
    _ = _ := by
      unfold liuMesh liuKExp
      rw [s.hn,← Real.rpow_natCast (x^ν) 2, ← Real.rpow_mul hx.le,← Real.rpow_add hx,
        ← Real.rpow_sub hx]
      congr 1
      push_cast
      ring

lemma mesh_factor (s : LiuSetup x ξ μ ν η M N)
    (hH : (H:ℝ) ≤ (N:ℝ)*x^(μ-1/2+23*η)) :
    2*liuMesh x μ η*(H:ℝ)/(N:ℝ)+1 ≤ 3*x^(1/2-μ-41*η) := by
  have hx := s.xp
  have hb := s.mesh_pos
  have hn := s.np
  have ho := Real.one_le_rpow s.x1 (show 0 ≤ (1:ℝ)/2-μ-41*η by linarith only [s.hμ,s.hη])
  calc
    _ ≤ 2*liuMesh x μ η*((N:ℝ)*x^(μ-1/2+23*η))/(N:ℝ)+1 := by gcongr
    _ = 2*(liuMesh x μ η*x^(μ-1/2+23*η))+1 := by field_simp
    _ ≤ _ := by
      unfold liuMesh
      rw [← Real.rpow_add hx,show 1-2*μ-64*η+(μ-1/2+23*η) = (1:ℝ)/2-μ-41*η by ring]
      linarith only [ho]

lemma product_height (s : LiuSetup x ξ μ ν η M N) (hHN : H ≤ N) :
    2*(H:ℝ)*(N:ℝ) ≤ x := by
  have hx := s.xp
  calc
    _ ≤ x^η*(N:ℝ)*(N:ℝ) := by
      gcongr
      linarith only [s.hxη]
    _ ≤ x := by
      rw [s.hn,← Real.rpow_add hx,← Real.rpow_add hx]
      simpa using Real.rpow_le_rpow_of_exponent_le s.x1
        (show η+ν+ν ≤ 1 by linarith only [s.hν,s.hη])

lemma diag_cost (s : LiuSetup x ξ μ ν η M N)
    (hH : (H:ℝ) ≤ (N:ℝ)*x^(μ-1/2+23*η)) (hHN : H ≤ N) :
    ((M:ℝ)/(N:ℝ)) * (H:ℝ) * (2*(H:ℝ)*(N:ℝ))^η ≤ x^(2*μ-1/2+24*η) := by
  have hx := s.xp
  have hn := s.np
  have hη := s.hη
  have hp := s.product_height hHN
  calc
    _ ≤ ((M:ℝ)/(N:ℝ)) * ((N:ℝ)*x^(μ-1/2+23*η)) * x^η := by gcongr
    _ = (M:ℝ) * x^(μ-1/2+23*η) * x^η := by field_simp
    _ = _ := by rw [s.hm,← Real.rpow_add hx,← Real.rpow_add hx]; congr 1; ring

lemma mixed_cost (s : LiuSetup x ξ μ ν η M N)
    (hH : (H:ℝ) ≤ (N:ℝ)*x^(μ-1/2+23*η)) {C D : ℝ} (hc : 0 < C) (hd : 0 < D) :
    D*(N:ℝ)^η * (C*(N:ℝ)^2*x^(2*μ-1/2-60*η) +
      (N:ℝ)*(H:ℝ)*(C*x^(μ-60*η))) / (N:ℝ)^2 ≤
      2*D*C*x^(2*μ-1/2+24*η) := by
  have hx := s.xp
  have hn := s.np
  have hη := s.hη
  have hN := s.nle
  calc
    _ ≤ D*x^η * (C*(N:ℝ)^2*x^(2*μ-1/2-60*η) +
        (N:ℝ)*((N:ℝ)*x^(μ-1/2+23*η))*(C*x^(μ-60*η))) / (N:ℝ)^2 := by gcongr
    _ = D*C*(x^η*x^(2*μ-1/2-60*η) + x^η*x^(μ-1/2+23*η)*x^(μ-60*η)) := by
      field_simp
    _ ≤ D*C*(x^(2*μ-1/2+24*η) + x^(2*μ-1/2+24*η)) := by
      rw [← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_add hx]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (Real.rpow_le_rpow_of_exponent_le s.x1 (by linarith only [hη]))
        (Real.rpow_le_rpow_of_exponent_le s.x1 (by linarith only [hη]))
    _ = _ := by ring

end LiuSetup

end
end LegendreFloor.Bilinear

end LiuMeshPart

section LiuCombinedPart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear
noncomputable section

variable {x ξ μ ν η : ℝ} {M N q K : ℕ}

/-- The positive and zero differences after localization. -/
theorem liu_pair_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x ξ μ ν : ℝ} {M N H : ℕ},
      LiuSetup x ξ μ ν η M N → 1 ≤ H → H ≤ N →
      (H:ℝ) ≤ (N:ℝ)*x^(μ-1/2+23*η) →
      ∀ b : ℕ → ℝ, (∀ n, |b n| ≤ 1) →
        ‖liuDiag M N H (phiOrderBR (1/10)) b‖ +
          2*‖liuPos M N H (phiOrderBR (1/10)) b ξ (liuMesh x μ η)‖ ≤
          C*x^(2*μ-1/2+24*η) := by
  obtain ⟨A,hA,hd⟩ := diag_term_bound η hη
  obtain ⟨D,hD,hw⟩ := liuW_sum_le η hη
  obtain ⟨C,hC,hc⟩ := liu_prefix η hη (liu_block liu_sqrt_mean η hη)
  refine ⟨A + 4*D*C,by positivity,?_⟩
  intro x ξ μ ν M N H s hH hHN hHx b hb
  let r := phiOrderBR (1/10)
  have hr : 1 ≤ r := by unfold r phiOrderBR; omega
  have hdg : ‖liuDiag M N H r b‖ ≤ A*x^(2*μ-1/2+24*η) := by
    have h := hd M N H r b (by linarith only [s.hM]) s.hN hH hr hb
    exact h.trans (by simpa only [mul_assoc] using
      (mul_le_mul_of_nonneg_left (s.diag_cost hHx hHN) hA.le))
  obtain ⟨U,hU0,hU1,hU2,hU⟩ := hc s s.mesh_cutoff
  have hpos : ‖liuPos M N H r b ξ (liuMesh x μ η)‖ ≤
      (∑ n₁ ∈ Ioc N (2*N), ∑ n₂ ∈ Ioc N (2*N),
        U (n₁*n₂) * liuW H n₁ n₂) / (N:ℝ)^2 := by
    refine liu_pos_circle (U := fun n₁ n₂ => U (n₁*n₂)) s.hN hb s.mesh_pos ?_
    intro n₁ hn₁ n₂ hn₂ j hj α
    have hq : n₁*n₂ ∈ Ioc (N^2) (4*N^2) := by
      obtain ⟨h₁,h₁'⟩ := mem_Ioc.mp hn₁
      obtain ⟨h₂,h₂'⟩ := mem_Ioc.mp hn₂
      refine mem_Ioc.mpr ⟨by rw [pow_two]; exact Nat.mul_lt_mul_of_lt_of_lt h₁ h₂,?_⟩
      exact (Nat.mul_le_mul h₁' h₂').trans_eq (by ring)
    simpa only [Nat.cast_mul] using hU _ hq j hj α
  have hpb : ‖liuPos M N H r b ξ (liuMesh x μ η)‖ ≤ 2*D*C*x^(2*μ-1/2+24*η) := by
    apply hpos.trans
    refine le_trans ?_ (s.mixed_cost hHx hC hD)
    have hn := s.np
    exact div_le_div_of_nonneg_right ((hw U hH hHN hU0 hU1).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left hU2 _) (by positivity))) (by positivity)
  change ‖liuDiag M N H r b‖ + 2*‖liuPos M N H r b ξ (liuMesh x μ η)‖ ≤ _
  linarith only [hdg,hpb]

end
end LegendreFloor.Bilinear

end LiuCombinedPart

section LiuPart

open Finset IwaniecLaborde

namespace LegendreFloor.Bilinear
noncomputable section

variable {x ξ μ ν η : ℝ} {M N q K : ℕ}

lemma LiuSetup.pair_saving (s : LiuSetup x ξ μ ν η M N) {H : ℕ} {T C : ℝ}
    (hHx : (H:ℝ) ≤ (N:ℝ)*x^(μ-1/2+23*η)) (hC : 0 < C)
    (hT : T ≤ C*x^(2*μ-1/2+24*η)) :
    (2*liuMesh x μ η*(H:ℝ)/(N:ℝ)+1)*T ≤
      (M:ℝ)*(Real.sqrt (3*C)*x^(-(η/2)))^2 := by
  have hx := s.xp
  have hb := s.mesh_pos
  calc
    _ ≤ (2*liuMesh x μ η*(H:ℝ)/(N:ℝ)+1)*(C*x^(2*μ-1/2+24*η)) := by gcongr
    _ ≤ (3*x^(1/2-μ-41*η))*(C*x^(2*μ-1/2+24*η)) :=
      mul_le_mul_of_nonneg_right (s.mesh_factor hHx) (by positivity)
    _ = 3*C*(x^(1/2-μ-41*η)*x^(2*μ-1/2+24*η)) := by ring
    _ ≤ 3*C*(x^μ*(x^(-(η/2)))^2) := by
      rw [← Real.rpow_add hx, ← Real.rpow_natCast (x^(-(η/2))) 2,← Real.rpow_mul hx.le,
        ← Real.rpow_add hx]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le s.x1 (by push_cast; linarith only [s.hη])
    _ = _ := by rw [s.hm,mul_pow,Real.sq_sqrt (by positivity)]; ring

/-- The short-factor range of Liu and Wu, Corollary 3, formula (3.4).
An average over translates gives the triangular weight on frequency differences. -/
theorem liu_frequency : LiuFrequency := by
  intro τ ε hτ _ hε
  let η := ε / 20
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨C,hC,hpair⟩ := liu_pair_bound η hη
  refine ⟨Real.sqrt (3*C),by positivity,?_⟩
  intro μ ν x y ξ M N H hx hxη hy hξ hξ' hM hN hH hHN hm hn hμ hν hl hHx a b ha hb
  have s : LiuSetup x ξ μ ν η M N :=
    ⟨hx,hη,hxη,hξ,hξ',hM,hN,hm,hn,by unfold η; linarith,by unfold η; linarith,hl⟩
  have hheight := s.height rfl hy hHx
  have hr : 1 ≤ phiOrderBR (1/10) := by unfold phiOrderBR; omega
  have hcs := liu_group_cs (H := H) (b := b) (ξ := ξ)
    (by omega : 1 ≤ M) hN hr ha s.mesh_pos
  have hsq := hcs.trans (s.pair_saving hheight hC (hpair s hH hHN hheight b hb))
  have h := le_of_mul_le_mul_left hsq s.mp
  rw [show ε/40 = η/2 by unfold η; ring]
  have hxp := s.xp
  exact le_of_sq_le_sq h (by positivity)

end
end LegendreFloor.Bilinear

end LiuPart
