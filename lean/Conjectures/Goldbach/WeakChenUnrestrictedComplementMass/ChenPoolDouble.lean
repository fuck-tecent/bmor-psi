import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenTriples
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenPrimeHarmonicBlock

/-!
Bound the intersection of the two transition bands by splitting off the
first prime. The estimate applies to all first primes, including ones below
the cutoff of the ordinary switched pool.
-/
noncomputable section
namespace ChenMass

open Finset Filter ChenP3
open scoped Classical Topology

def doubleBelt (N : ℕ) : Finset Triple :=
  (pool N).filter fun v =>
    (N:ℝ)^(434/1000:ℝ) ≤ v.2.1 ∧ (v.2.1:ℝ) ≤ (N:ℝ)^(449/1000:ℝ) ∧
    (N:ℝ)^(434/1000:ℝ) ≤ v.2.2 ∧ (v.2.2:ℝ) ≤ (N:ℝ)^(449/1000:ℝ)

private def jointBlock (N : ℕ) := primeBlock N (434/1000) (44901/100000)

private theorem double_card (N : ℕ) (hN : (1:ℝ) < N) :
    (doubleBelt N).card ≤ ∑ q ∈ jointBlock N, ∑ r ∈ jointBlock N,
      Nat.primeCounting ⌊(N:ℝ)/((q:ℝ)*r)⌋₊ := by
  let B := (jointBlock N ×ˢ jointBlock N).sigma fun qr =>
    Nat.primesLE ⌊(N:ℝ)/((qr.1:ℝ)*qr.2)⌋₊
  let f : (Σ _ : ℕ × ℕ, ℕ) → Triple := fun v => (v.2,v.1)
  have h : doubleBelt N ⊆ B.image f := by
    rintro ⟨p,q,r⟩ hv
    obtain ⟨hs,hq₀,hq₁,hr₀,hr₁⟩ := mem_filter.mp hv
    obtain ⟨_,hp,hq,hr,_,_,_,_,hm⟩ := mem_filter.mp hs
    change p*q*r < N at hm
    have hhi := Real.rpow_lt_rpow_of_exponent_lt hN
      (by norm_num : (449:ℝ)/1000 < 44901/100000)
    have hq' : q ∈ jointBlock N := mem_primeBlock.mpr ⟨hq,hq₀,hq₁.trans_lt hhi⟩
    have hr' : r ∈ jointBlock N := mem_primeBlock.mpr ⟨hr,hr₀,hr₁.trans_lt hhi⟩
    have hqr : 0 < (q:ℝ)*r := by exact_mod_cast Nat.mul_pos hq.pos hr.pos
    have hc : (p:ℝ) ≤ (N:ℝ)/((q:ℝ)*r) := by
      apply (le_div_iff₀ hqr).mpr
      rw [← mul_assoc]
      exact_mod_cast hm.le
    exact mem_image.mpr ⟨⟨(q,r),p⟩,mem_sigma.mpr ⟨mem_product.mpr ⟨hq',hr'⟩,
      Nat.mem_primesLE.mpr ⟨Nat.le_floor hc,hp⟩⟩,rfl⟩
  refine ((card_le_card h).trans card_image_le).trans_eq ?_
  unfold B
  rw [card_sigma,sum_product]
  simp only [Nat.primesLE_card_eq_primeCounting]

private theorem double_average :
    ∀ᶠ N : ℕ in atTop, ∀ q ∈ jointBlock N, ∀ r ∈ jointBlock N,
      (Real.log N/N) * (Nat.primeCounting ⌊(N:ℝ)/((q:ℝ)*r)⌋₊ : ℝ) ≤
        (1001/1000)/(10198/100000) * (1/(q:ℝ)) * (1/(r:ℝ)) := by
  have hden : ∀ᶠ y : ℝ in atTop, y / Real.log y ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with y hy
    exact (div_pos (zero_lt_one.trans hy) (Real.log_pos hy)).ne'
  have hlim := (Asymptotics.isEquivalent_iff_tendsto_one hden).mp Nat.isEquivalent_primeCounting
  obtain ⟨z,hz⟩ := eventually_atTop.1
    (hlim.eventually_lt_const (by norm_num : (1:ℝ) < 1001/1000))
  have hw : Tendsto (fun N : ℕ => (N:ℝ)^(10198/100000:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 10198/100000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hw.eventually_ge_atTop z,eventually_ge_atTop (2:ℕ)] with N h hN q hq r hr
  have hN₁ : 1 < (N:ℝ) := by exact_mod_cast hN
  have hN₀ := zero_lt_one.trans hN₁
  have hlog := Real.log_pos hN₁
  obtain ⟨pq,_,hq'⟩ := mem_primeBlock.mp hq
  obtain ⟨pr,_,hr'⟩ := mem_primeBlock.mp hr
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast pq.pos
  have hr₀ : 0 < (r:ℝ) := by exact_mod_cast pr.pos
  let y := (N:ℝ)/((q:ℝ)*r)
  have hy : (N:ℝ)^(10198/100000:ℝ) ≤ y := by
    apply (le_div_iff₀ (mul_pos hq₀ hr₀)).mpr
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul hq'.le hr'.le hr₀.le (by positivity)) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hN₀,← Real.rpow_add hN₀]
    norm_num
  have hl := Real.log_le_log (by positivity) hy
  rw [Real.log_rpow hN₀] at hl
  have hl₀ : 0 < (10198/100000)*Real.log N := by positivity
  have hy₀ : 0 < y := div_pos hN₀ (mul_pos hq₀ hr₀)
  have hu : (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ (1001/1000)*(y / Real.log y) :=
    ((div_lt_iff₀ (div_pos hy₀ (hl₀.trans_le hl))).mp (hz y (h.trans hy))).le
  have hu' := hu.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hy₀.le hl₀ hl) (by norm_num))
  refine (mul_le_mul_of_nonneg_left hu' (div_nonneg hlog.le hN₀.le)).trans_eq ?_
  unfold y
  field_simp

private theorem joint_limit :
    (1001/1000)/(10198/100000) *
        Real.log ((44901/100000)/(434/1000)) * Real.log ((44901/100000)/(434/1000))
      < 114/10000 := by
  have h : Real.log (44901/43400) ≤ 3401/100000 := by
    have hu := Real.log_div_le_sum_range_add (x := 1501/88301) (by norm_num) (by norm_num) 1
    rw [show ((1:ℝ)+1501/88301)/(1-1501/88301) = 44901/43400 by norm_num] at hu
    norm_num [Finset.sum_range_succ] at hu
    linarith
  rw [show ((44901:ℝ)/100000)/(434/1000) = 44901/43400 by norm_num]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num)) h
    (Real.log_nonneg (by norm_num)) (by norm_num)).trans_lt ?_
  norm_num

theorem doubleBelt_bound_sharp :
    ∀ᶠ N : ℕ in atTop, ((doubleBelt N).card:ℝ) ≤ (114/10000)*(N:ℝ)/Real.log N := by
  have hl := (primeBlock_tendsto (a:=434/1000) (b:=44901/100000)
    (by norm_num) (by norm_num)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hm := ((hl.const_mul ((1001/1000)/(10198/100000))).mul hl).eventually_lt_const joint_limit
  filter_upwards [eventually_ge_atTop (2:ℕ),double_average,hm] with N hN h hh
  have hN₁ : 1 < (N:ℝ) := by exact_mod_cast hN
  have hN₀ := zero_lt_one.trans hN₁
  have hlog := Real.log_pos hN₁
  have hc : ((doubleBelt N).card:ℝ) ≤ ∑ q ∈ jointBlock N, ∑ r ∈ jointBlock N,
      (Nat.primeCounting ⌊(N:ℝ)/((q:ℝ)*r)⌋₊ : ℝ) := by exact_mod_cast double_card N hN₁
  have hu : (Real.log N/N) * ((doubleBelt N).card:ℝ) ≤ 114/10000 := by
    refine (mul_le_mul_of_nonneg_left hc (div_nonneg hlog.le hN₀.le)).trans (le_trans ?_ hh.le)
    change _ ≤ (1001/1000)/(10198/100000)*(∑ q ∈ jointBlock N, 1/(q:ℝ))*
      (∑ r ∈ jointBlock N, 1/(r:ℝ))
    rw [mul_sum,mul_sum (jointBlock N) (fun q => 1/(q:ℝ)) ((1001/1000)/(10198/100000)),sum_mul]
    refine sum_le_sum fun q hq => ?_
    rw [mul_sum,mul_sum]
    exact sum_le_sum (h q hq)
  apply (le_div_iff₀ hlog).mpr
  calc
    _ = ((Real.log N/N)*((doubleBelt N).card:ℝ)) * N := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hu hN₀.le

theorem doubleBelt_bound :
    ∀ᶠ N : ℕ in atTop, ((doubleBelt N).card:ℝ) ≤ (12/1000)*(N:ℝ)/Real.log N := by
  filter_upwards [doubleBelt_bound_sharp] with N h
  exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by norm_num : (114:ℝ)/10000 ≤ 12/1000) (Nat.cast_nonneg N)) (Real.log_natCast_nonneg N))

end ChenMass
end
