import Conjectures.Goldbach.ZwsSpectral.PrimeSamplingGroup
import Conjectures.Goldbach.ZwsSpectral.SamplingSectionsGroup

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- PrimeLawFactors.lean
section
noncomputable section
namespace SpectralChen.Sampling
open Finset Real Filter
open scoped Classical Topology

variable {N d : ℕ}

theorem factor_log (hd : 1 ≤ d) (hd' : d ≤ N) :
    (∑ p ∈ (N*d).primeFactors, log p) ≤ 2*log N := by
  have hN : 0 < N := hd.trans hd'
  have hp : 0 < d := hd
  have hf (p : ℕ) (h : p ∈ (N*d).primeFactors) : 0 < (p:ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos
  rw [← log_prod (fun p h => (hf p h).ne')]
  refine (log_le_log (prod_pos hf) ?_).trans_eq
    (by rw [log_pow,Nat.cast_ofNat] : log ((N:ℝ)^2) = _)
  rw [← Nat.cast_prod]
  have hl : N*d ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul_left _ hd'
  exact_mod_cast (Nat.le_of_dvd (Nat.mul_pos hN hp) (Nat.prod_primeFactors_dvd (N*d))).trans hl

theorem factor_card (hd : 1 ≤ d) (hd' : d ≤ N) :
    ((N*d).primeFactors.card:ℝ) ≤ 2*log N/log 2 := by
  rw [le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  refine le_trans ?_ (factor_log hd hd')
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun p hp => log_le_log (by norm_num)
    (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)

theorem bias_nonneg (p : ℕ) : 0 ≤ bias p :=
  div_nonneg (log_natCast_nonneg _) (by positivity)

theorem factor_bias (hN : 1 < N) (hd : 1 ≤ d) (hd' : d ≤ N) :
    (∑ p ∈ (N*d).primeFactors, bias p) ≤ 3*√(log N) := by
  let s := (N*d).primeFactors
  let L := √(log N)
  have hL : 0 < L := sqrt_pos.mpr (log_pos (by exact_mod_cast hN))
  have hs : L^2 = log N := sq_sqrt (log_natCast_nonneg N)
  calc
    _ ≤ ∑ p ∈ s, ((if (p:ℝ) ≤ L then (1:ℝ) else 0) + log p/L) := by
      refine sum_le_sum fun p hp => ?_
      have h : 0 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      unfold bias
      split
      · apply le_add_of_le_of_nonneg _ (div_nonneg (log_natCast_nonneg _) hL.le)
        rw [div_le_iff₀ h,one_mul]
        linarith [log_le_sub_one_of_pos h]
      · rw [zero_add]
        exact div_le_div_of_nonneg_left (log_natCast_nonneg _) hL (by linarith)
    _ ≤ L+2*log N/L := by
      rw [sum_add_distrib,← sum_div,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      refine add_le_add ?_ (div_le_div_of_nonneg_right (factor_log hd hd') hL.le)
      have hu : s.filter (fun p : ℕ => (p:ℝ) ≤ L) ⊆ Icc 1 ⌊L⌋₊ := by
        intro p hp
        obtain ⟨hp,ht⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,Nat.le_floor ht⟩
      exact (Nat.cast_le.mpr (card_le_card hu)).trans (by simpa using Nat.floor_le hL.le)
    _ = 3*L := by rw [← hs]; field_simp; ring

theorem primesTo_eq (N d : ℕ) (X : ℝ) :
    primesTo N d X = (Nat.primesLE ⌊X⌋₊).filter (fun p => p.Coprime (N*d)) := by
  ext p
  simp only [primesTo,mem_filter,mem_Icc,Nat.mem_primesLE]
  exact ⟨fun h => ⟨⟨h.1.2,h.2.1⟩,h.2.2⟩,fun h => ⟨⟨h.1.2.pos,h.1.1⟩,h.1.2,h.2⟩⟩

theorem excluded_subset (hd : 1 ≤ d) (hd' : d ≤ N) (X : ℝ) :
    Nat.primesLE ⌊X⌋₊ \ primesTo N d X ⊆ (N*d).primeFactors := by
  rw [primesTo_eq]
  intro p hp
  obtain ⟨hp,h⟩ := mem_sdiff.mp hp
  have h₁ := (Nat.mem_primesLE.mp hp).2
  have h₂ : ¬p.Coprime (N*d) := fun ht => h (mem_filter.mpr ⟨hp,ht⟩)
  exact Nat.mem_primeFactors.mpr ⟨h₁,not_not.mp (h₁.coprime_iff_not_dvd.not.mp h₂),
    Nat.mul_ne_zero (by omega) (by omega)⟩

theorem excluded_bias (hN : 1 < N) (hd : 1 ≤ d) (hd' : d ≤ N) (X : ℝ) :
    |(∑ p ∈ Nat.primesLE ⌊X⌋₊, bias p) - accum N d X| ≤ 3*√(log N) := by
  have hu : primesTo N d X ⊆ Nat.primesLE ⌊X⌋₊ := by rw [primesTo_eq]; exact filter_subset _ _
  rw [accum,← sum_sdiff_eq_sub hu,abs_of_nonneg (sum_nonneg fun i _ => bias_nonneg i)]
  exact (sum_le_sum_of_subset_of_nonneg (excluded_subset hd hd' X)
    (fun i _ _ => bias_nonneg i)).trans (factor_bias hN hd hd')

end SpectralChen.Sampling
end
end

-- PrimeLawMertens.lean
section
noncomputable section
namespace SpectralChen.Sampling
open Finset Real Filter Chebyshev
open scoped Classical Topology

def offset (n : ℕ) :=
  (∑ p ∈ Nat.primesLE n, bias p) - theta n / n - (harmonic n:ℝ)

theorem offset_step {n : ℕ} (hn : 1 ≤ n) :
    offset (n+1) - offset n = (theta n / n - 1) / ((n:ℝ)+1) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hi : n+1 ∉ Nat.primesLE n := fun h => (Nat.not_succ_le_self n) (Nat.mem_primesLE.mp h).1
  unfold offset
  rw [theta_eq_sum_primesLE_log,theta_eq_sum_primesLE_log,Nat.primesLE_succ,harmonic_succ]
  split
  · rw [sum_insert hi,sum_insert hi,bias]
    push_cast
    field_simp
    ring
  · push_cast
    field_simp
    ring

theorem offset_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      |offset n| ≤ C + ε*harmonic n ∧ |theta n/n| ≤ 2 := by
  have hp := tendsto_theta_div_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨k,hk⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hp ε hε)
  let m := k+1
  have h (n : ℕ) (hn : m ≤ n) : |offset n| ≤ |offset m| + ε*harmonic n := by
    induction n, hn using Nat.le_induction with
    | base =>
      apply le_add_of_nonneg_right
      exact mul_nonneg hε.le ((log_natCast_nonneg (m+1)).trans (log_add_one_le_harmonic m))
    | succ n hn ih =>
      have hv := hk n (by unfold m at hn; omega)
      rw [Real.dist_eq] at hv
      have hs := offset_step (n:=n) (by unfold m at hn; omega)
      calc
        _ ≤ |offset n| + |offset (n+1)-offset n| := by
          simpa only [add_sub_cancel] using abs_add_le (offset n) (offset (n+1)-offset n)
        _ ≤ |offset m| + ε*harmonic n + ε/((n:ℝ)+1) := by
          rw [hs,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
          exact add_le_add ih (div_le_div_of_nonneg_right hv.le (by positivity))
        _ = _ := by rw [harmonic_succ]; push_cast; ring
  refine ⟨|offset m|,?_⟩
  filter_upwards [eventually_ge_atTop m,Metric.tendsto_nhds.mp hp 1 one_pos] with n hn hl
  rw [Real.dist_eq] at hl
  change |theta n/n - 1| < 1 at hl
  exact ⟨h n hn,abs_le.mpr (by obtain ⟨_,_⟩ := abs_lt.mp hl; constructor <;> linarith)⟩

theorem prime_bias_limit :
    Tendsto (fun X : ℝ => (∑ p ∈ Nat.primesLE ⌊X⌋₊, bias p) / log X)
      atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hh : 0 < ε/2 := by positivity
  obtain ⟨C,hC⟩ := offset_bound hh
  obtain ⟨k,hk⟩ := eventually_atTop.mp hC
  filter_upwards [eventually_ge_atTop (k:ℝ),eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_gt_atTop ((C+ε/2+3)/(ε/2)))] with X hx hX ht
  let n := ⌊X⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hX.le)
  have hp := log_pos hX
  have h₁ : log X ≤ (harmonic n:ℝ) := by
    refine (log_le_log (by linarith) ?_).trans (log_add_one_le_harmonic n)
    simpa [n] using (Nat.lt_floor_add_one X).le
  have h₂ : (harmonic n:ℝ) ≤ 1+log X :=
    (harmonic_le_one_add_log n).trans (add_le_add_right
      (log_le_log (by exact_mod_cast hn) (Nat.floor_le (by linarith))) _)
  obtain ⟨h₃,h₄⟩ := hk n (Nat.le_floor hx)
  have h₅ := (div_lt_iff₀ hh).mp ht
  have h₆ := mul_le_mul_of_nonneg_left h₂ hh.le
  unfold offset at h₃
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ hp,div_lt_iff₀ hp]
  obtain ⟨ha,hb⟩ := abs_le.mp h₃
  obtain ⟨hc,hd⟩ := abs_le.mp h₄
  change C+ε/2+3 < log X * (ε/2) at h₅
  constructor <;> linarith only [h₁,h₂,h₅,h₆,ha,hb,hc,hd]

end SpectralChen.Sampling
end
end

-- PrimeLawBias.lean
section
noncomputable section
namespace SpectralChen.Sampling
open Finset Real Filter
open scoped Classical Topology

variable {d : ℕ → ℕ} {z : ℝ}

theorem log_nat_top : Tendsto (fun N : ℕ => log N) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem Scale.height_top (h : Scale d z) :
    Tendsto (fun N => height N (d N)) atTop atTop := by
  have hl := (Tendsto.pos_mul_atTop h.pos h.limit log_nat_top)
  refine (tendsto_exp_atTop.comp hl).congr' ?_
  filter_upwards [h.valid,eventually_gt_atTop 1] with N hn hN
  have hd : 0 < d N := hn.1
  have hv : 0 < height N (d N) := by unfold height; positivity
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  simp only [Function.comp_apply,width,div_mul_cancel₀ _ hx.ne',exp_log hv]

theorem tendsto_near {f g u : ℕ → ℝ} {a : ℝ} (hg : Tendsto g atTop (𝓝 a))
    (hu : Tendsto u atTop (𝓝 0))
    (he : ∀ᶠ N : ℕ in atTop, |g N-f N| ≤ u N) : Tendsto f atTop (𝓝 a) := by
  have h : Tendsto (fun N => g N-f N) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,Real.norm_eq_abs]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) he hu
  simpa only [sub_zero,sub_sub_cancel] using hg.sub h

theorem Scale.cdf (h : Scale d z) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun N => accum N (d N) ((height N (d N))^t) / log N) atTop (𝓝 (z*t)) := by
  let x (N : ℕ) := (height N (d N))^t
  have hx : Tendsto x atTop atTop := (tendsto_rpow_atTop ht).comp h.height_top
  have hr : Tendsto (fun N : ℕ => log (x N) / log N) atTop (𝓝 (z*t)) := by
    refine (h.limit.mul_const t).congr' ?_
    filter_upwards [h.height_top.eventually (eventually_gt_atTop 0)] with N hn
    change 0 < height N (d N) at hn
    rw [width]
    unfold x
    rw [log_rpow hn]
    ring
  have hg : Tendsto (fun N : ℕ => (∑ p ∈ Nat.primesLE ⌊x N⌋₊, bias p) / log N)
      atTop (𝓝 (z*t)) := by
    have hu := (prime_bias_limit.comp hx).mul hr
    rw [one_mul] at hu
    refine hu.congr' ?_
    filter_upwards [hx.eventually (eventually_gt_atTop 1)] with N hn
    have hp := log_pos hn
    simp only [Function.comp_apply]
    field_simp
  have hu : Tendsto (fun N : ℕ => 3/√(log N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp log_nat_top)
  refine tendsto_near hg hu ?_
  filter_upwards [h.valid,eventually_gt_atTop 1] with N hn hN
  have hp := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  rw [← sub_div,abs_div,abs_of_pos hp]
  refine (div_le_div_of_nonneg_right (excluded_bias hN hn.1 hn.2 (x N)) hp.le).trans_eq ?_
  have hsq := sq_sqrt hp.le
  have hs := sqrt_pos.mpr hp
  rw [div_eq_div_iff hp.ne' hs.ne']
  linear_combination 3*hsq

end SpectralChen.Sampling
end
end

-- PrimeLawInterval.lean
section
noncomputable section
namespace SpectralChen.Sampling
open Finset Real Filter
open scoped Classical Topology

variable {N d p : ℕ} {X : ℝ}

theorem mem_primesTo (hX : 0 ≤ X) :
    p ∈ primesTo N d X ↔ (p:ℝ) ≤ X ∧ p.Prime ∧ p.Coprime (N*d) := by
  rw [primesTo_eq,mem_filter,Nat.mem_primesLE,Nat.le_floor_iff hX,and_assoc]

theorem last_as_sdiff (hd : 1 ≤ d) (hd' : d ≤ N) :
    lastPrimes N d =
      primesTo N d (3/4*height N d) \ primesTo N d (1/4*height N d) := by
  have hn : 0 < N := hd.trans hd'
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast hd
  have hx : 0 < height N d := by unfold height; positivity
  ext p
  have h₁ : (p:ℝ) ≤ 1/4*height N d ↔ 4*(d*p) ≤ N := by
    rw [height,← mul_div_assoc,le_div_iff₀ hd₀]
    have ht : 4*((d:ℝ)*p) ≤ N ↔ 4*(d*p) ≤ N := by norm_cast
    rw [← ht]; constructor <;> intro h <;> linarith
  have h₂ : (p:ℝ) ≤ 3/4*height N d ↔ 4*(d*p) ≤ 3*N := by
    rw [height,← mul_div_assoc,le_div_iff₀ hd₀]
    have ht : 4*((d:ℝ)*p) ≤ 3*N ↔ 4*(d*p) ≤ 3*N := by norm_cast
    rw [← ht]; constructor <;> intro h <;> linarith
  rw [lastPrimes,mem_filter,mem_Icc,Finset.mem_sdiff,mem_primesTo (by positivity),
    mem_primesTo (by positivity),h₂,h₁]
  constructor
  · rintro ⟨_,hp,hc,hl,hu⟩
    refine ⟨⟨hu,hp,hc⟩,fun h => hp.coprime_iff_not_dvd.mp hc ?_⟩
    have he := hl.antisymm h.1
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left p d) 4) d
  · rintro ⟨⟨hu,hp,hc⟩,hl⟩
    have hv := Nat.le_mul_of_pos_left p hd
    exact ⟨⟨hp.pos,by omega⟩,hp,hc,le_of_not_gt (fun h => hl ⟨h.le,hp,hc⟩),hu⟩

theorem primesTo_mono (N d : ℕ) {X Y : ℝ} (h : X ≤ Y) :
    primesTo N d X ⊆ primesTo N d Y := by
  intro p hp
  rw [primesTo_eq,mem_filter,Nat.mem_primesLE] at hp ⊢
  exact ⟨⟨hp.1.1.trans (Nat.floor_mono h),hp.1.2⟩,hp.2⟩

theorem last_card (hd : 1 ≤ d) (hd' : d ≤ N) :
    ((lastPrimes N d).card:ℝ) =
      ((primesTo N d (3/4*height N d)).card:ℝ) - (primesTo N d (1/4*height N d)).card := by
  have h₁ : 1/4*height N d ≤ 3/4*height N d :=
    mul_le_mul_of_nonneg_right (by norm_num) (by unfold height; positivity)
  have ht := primesTo_mono N d h₁
  rw [last_as_sdiff hd hd',card_sdiff_of_subset ht,Nat.cast_sub (card_le_card ht)]

theorem last_card_le (hd : 1 ≤ d) (hd' : d ≤ N) :
    (lastPrimes N d).card ≤ Nat.primeCounting ⌊height N d⌋₊ := by
  have hx : 3/4*height N d ≤ height N d :=
    mul_le_of_le_one_left (by unfold height; positivity) (by norm_num)
  rw [last_as_sdiff hd hd',← Nat.primesLE_card_eq_primeCounting]
  refine card_le_card ((sdiff_subset.trans (primesTo_mono N d hx)).trans ?_)
  rw [primesTo_eq]
  exact filter_subset _ _

theorem primesTo_card_error (hd : 1 ≤ d) (hd' : d ≤ N) (X : ℝ) :
    |(Nat.primeCounting ⌊X⌋₊:ℝ) - (primesTo N d X).card| ≤ 2*log N/log 2 := by
  have hs : primesTo N d X ⊆ Nat.primesLE ⌊X⌋₊ := by rw [primesTo_eq]; exact filter_subset _ _
  rw [← Nat.primesLE_card_eq_primeCounting,← Nat.cast_sub (card_le_card hs),
    ← card_sdiff_of_subset hs,abs_of_nonneg (by positivity)]
  exact (Nat.cast_le.mpr (card_le_card (excluded_subset hd hd' X))).trans (factor_card hd hd')

end SpectralChen.Sampling
end
end

-- PrimeLawCount.lean
section
noncomputable section
namespace SpectralChen.Sampling
open Finset Real Filter Asymptotics
open scoped Classical Topology

variable {d : ℕ → ℕ} {z : ℝ}

theorem count_scaled {c : ℝ} (hc : 0 < c) :
    Tendsto (fun X : ℝ => (Nat.primeCounting ⌊c*X⌋₊:ℝ)*log X/X) atTop (𝓝 c) := by
  have hp : Tendsto (fun X : ℝ => (Nat.primeCounting ⌊X⌋₊:ℝ)/(X/log X)) atTop (𝓝 1) := by
    exact (isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop 1] with X hX
      exact div_ne_zero (by linarith : X ≠ 0) (log_pos hX).ne')).mp Nat.isEquivalent_primeCounting
  have ht : Tendsto (fun X : ℝ => c*X) atTop atTop :=
    Tendsto.pos_mul_atTop hc tendsto_const_nhds tendsto_id
  have hl : Tendsto (fun X : ℝ => log (c*X)/log X) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x:=log c)).div_atTop tendsto_log_atTop
    have hu := hh.add_const 1
    rw [zero_add] at hu
    refine hu.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with X hX
    have hv := log_pos hX
    rw [log_mul hc.ne' (by linarith : X ≠ 0),add_div,div_self hv.ne']
  have hu := ((hp.comp ht).mul_const c).div hl one_ne_zero
  rw [one_mul,div_one] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop 1,ht.eventually (eventually_gt_atTop 1)] with X hX hf
  change 1 < c*X at hf
  have h₁ := log_pos hf
  have h₂ := log_pos hX
  simp only [Function.comp_apply,Pi.div_apply]
  field_simp

theorem count_limit :
    Tendsto (fun X : ℝ => (Nat.primeCounting ⌊X⌋₊:ℝ)*log X/X) atTop (𝓝 1) := by
  simpa only [one_mul] using count_scaled one_pos

theorem Scale.count (h : Scale d z) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N => ((primesTo N (d N) (c*height N (d N))).card:ℝ)*log N/height N (d N))
      atTop (𝓝 (c*z⁻¹)) := by
  let X (N : ℕ) := height N (d N)
  have hx : Tendsto X atTop atTop := h.height_top
  have hi := h.limit.inv₀ h.pos.ne'
  have hg : Tendsto (fun N : ℕ => (Nat.primeCounting ⌊c*X N⌋₊:ℝ)*log N/X N)
      atTop (𝓝 (c*z⁻¹)) := by
    refine (((count_scaled hc).comp hx).mul hi).congr' ?_
    filter_upwards [hx.eventually (eventually_gt_atTop 1)] with N hn
    have hp := log_pos hn
    simp only [Function.comp_apply,width,← show X N = height N (d N) from rfl]
    field_simp
  have ht : Tendsto (fun N : ℕ => (log (X N))^2/X N) atTop (𝓝 0) := by
    simpa only [one_mul,add_zero,Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hx
  have hu : Tendsto (fun N : ℕ => 2*log N/log 2*log N/X N) atTop (𝓝 0) := by
    have hh := ((ht.mul (hi.pow 2)).const_mul (2/log 2))
    rw [zero_mul,mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hx.eventually (eventually_gt_atTop 1)] with N hn
    have hp := log_pos hn
    simp only [width,← show X N = height N (d N) from rfl]
    field_simp
  refine tendsto_near hg hu ?_
  filter_upwards [h.valid] with N hn
  have hL := log_natCast_nonneg N
  have h₁ : 0 ≤ X N := by unfold X height; positivity
  change |(Nat.primeCounting ⌊c*X N⌋₊:ℝ)*log N/X N -
    ((primesTo N (d N) (c*X N)).card:ℝ)*log N/X N| ≤ _
  rw [← sub_div,← sub_mul,abs_div,abs_mul,abs_of_nonneg hL,abs_of_nonneg h₁]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (primesTo_card_error hn.1 hn.2 _) hL) h₁

theorem Scale.last (h : Scale d z) :
    Tendsto (fun N => lastWeight N (d N)) atTop (𝓝 z⁻¹) := by
  have hh := ((h.count (c:=3/4) (by norm_num)).sub
    (h.count (c:=1/4) (by norm_num))).const_mul 2
  rw [show 2*(3/4*z⁻¹-1/4*z⁻¹) = z⁻¹ by ring] at hh
  refine hh.congr' ?_
  filter_upwards [h.valid] with N hn
  have hd : 0 < d N := hn.1
  have hN : 0 < N := hd.trans_le hn.2
  rw [lastWeight,last_card hn.1 hn.2,height]
  field_simp

end SpectralChen.Sampling
end
end

-- PrimeLaw.lean
section
noncomputable section
namespace SpectralChen.Sampling
open Finset Real Filter
open scoped Classical Topology

theorem prime_limits : PrimeLimits where
  cdf h := h.cdf
  last h := h.last

theorem last_weight_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → d ≤ N →
      δ ≤ width N d → lastWeight N d ≤ B := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (count_limit.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)))
  have ht : Tendsto (fun N : ℕ => exp (δ*log N)) atTop atTop :=
    tendsto_exp_atTop.comp (Tendsto.pos_mul_atTop hδ tendsto_const_nhds log_nat_top)
  refine ⟨4/δ,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop K),eventually_gt_atTop 1] with N hN hn
  intro d hd hd' hw
  have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  have hd₀ : 0 < d := hd
  have hx : 0 < height N d := by unfold height; positivity
  have hu := (le_div_iff₀ hl).mp hw
  have hv : 0 < log (height N d) := lt_of_lt_of_le (by positivity) hu
  have hh : K ≤ height N d := hN.trans ((exp_le_exp.mpr hu).trans_eq (exp_log hx))
  have hk := hK _ hh
  let P := (Nat.primeCounting ⌊height N d⌋₊:ℝ)
  change P*log (height N d)/height N d < 2 at hk
  calc
    _ ≤ 2*(d:ℝ)*log N/N * P :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (last_card_le hd hd')) (by positivity)
    _ = 2 * (P*log (height N d)/height N d) / width N d := by
      have he : 2 * (P*log (height N d)/height N d) / width N d =
          2*P*log N/height N d := by
        rw [width]
        field_simp
      rw [he,height]
      field_simp
    _ ≤ 4/δ := div_le_div₀ (by positivity) (by linarith only [hk] : 2*
      (P*log (height N d)/height N d) ≤ 4) hδ hw

end SpectralChen.Sampling
end
end

-- SamplingStep.lean
section
noncomputable section
namespace SpectralChen.Sampling
open Finset Real Filter Wave
open scoped Classical Topology

variable {d : ℕ → ℕ} {z u t : ℝ}

theorem Scale.budget_limit (h : Scale d z) :
    Tendsto (fun N => budget N (d N)/log N) atTop (𝓝 z) := by
  simpa only [budget,rpow_one,mul_one] using h.cdf 1 one_pos

theorem Scale.options_nonempty (h : Scale d z) :
    ∀ᶠ N : ℕ in atTop, (options N (d N)).Nonempty := by
  filter_upwards [h.budget_limit.eventually (lt_mem_nhds h.pos)] with N hn
  by_contra he
  have hh := not_nonempty_iff_eq_empty.mp he
  change 0 < (∑ p ∈ options N (d N), bias p) / log N at hn
  simp [hh] at hn

theorem Scale.next_mem (h : Scale d z) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ N : ℕ in atTop, nextPrime N (d N) u ∈ options N (d N) := by
  filter_upwards [h.options_nonempty] with N hn
  exact ((positive_bias N (d N)).chosen hn ⟨hu.1,hu.2.le⟩).1

theorem Scale.final_mem (h : Scale d z) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ N : ℕ in atTop, finalPrime N (d N) u ∈ lastPrimes N (d N) := by
  filter_upwards [h.last.eventually (lt_mem_nhds (inv_pos.mpr h.pos))] with N hn
  have hs : (lastPrimes N (d N)).Nonempty := by
    by_contra he
    have hh := not_nonempty_iff_eq_empty.mp he
    simp [lastWeight,hh] at hn
  exact ((positive_last N (d N)).chosen hs ⟨hu.1,hu.2.le⟩).1

theorem Scale.dist_limit (h : Scale d z) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun N => distFn (options N (d N)) bias ⌊(height N (d N))^t⌋₊)
      atTop (𝓝 t) := by
  have hv := (h.cdf t ht.1).div h.budget_limit h.pos.ne'
  rw [mul_div_cancel_left₀ _ h.pos.ne'] at hv
  refine hv.congr' ?_
  filter_upwards [h.height_top.eventually (eventually_gt_atTop 1),eventually_gt_atTop 1]
    with N hn hN
  let X := height N (d N)
  have hX : 1 < X := hn
  have hp : X^t ≤ X :=
    (rpow_le_rpow_of_exponent_le hX.le ht.2.le).trans_eq (rpow_one _)
  have he : (options N (d N)).filter (· ≤ ⌊X^t⌋₊) = primesTo N (d N) (X^t) := by
    ext p
    simp only [options,mem_filter,primesTo_eq,Nat.mem_primesLE]
    exact ⟨fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩,
      fun h => ⟨⟨⟨h.1.1.trans (Nat.floor_mono hp),h.1.2⟩,h.2⟩,h.1.1⟩⟩
  have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  change (accum N (d N) (X^t)/log N) / (budget N (d N)/log N) =
    distFn (options N (d N)) bias ⌊X^t⌋₊
  rw [distFn,he,div_div_div_cancel_right₀ hl.ne']
  rfl

theorem Scale.next_fraction (h : Scale d z) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun N => log (nextPrime N (d N) u)/log (height N (d N))) atTop (𝓝 u) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨s,hs,hs'⟩ := exists_between (max_lt ha hu.1)
    have hs₀ := (max_lt_iff.mp hs).2
    filter_upwards [h.options_nonempty,h.height_top.eventually (eventually_gt_atTop 1),
      (h.dist_limit ⟨hs₀,hs'.trans hu.2⟩).eventually (gt_mem_nhds hs')] with N hn hx hh
    let X := height N (d N)
    have hv : 1 < X := hx
    have hX : 0 < X := one_pos.trans hv
    have hp : X^s < (nextPrime N (d N) u:ℝ) := by
      rw [← Nat.floor_lt (by positivity)]
      exact lt_of_not_ge (mt ((positive_bias N (d N)).picked_le hn ⟨hu.1,hu.2.le⟩).mp hh.not_ge)
    refine (max_lt_iff.mp hs).1.trans ((lt_div_iff₀ (log_pos hv)).mpr ?_)
    rw [← log_rpow hX]
    exact log_lt_log (by positivity) hp
  · intro a ha
    obtain ⟨s,hs,hs'⟩ := exists_between (lt_min ha hu.2)
    have hs₁ := (lt_min_iff.mp hs').2
    filter_upwards [h.options_nonempty,h.height_top.eventually (eventually_gt_atTop 1),
      (h.dist_limit ⟨hu.1.trans hs,hs₁⟩).eventually (lt_mem_nhds hs),h.next_mem hu]
      with N hn hx hh hm
    let X := height N (d N)
    have hv : 1 < X := hx
    have hX : 0 < X := one_pos.trans hv
    have hp : (nextPrime N (d N) u:ℝ) ≤ X^s :=
      (Nat.le_floor_iff (by positivity)).mp
        (((positive_bias N (d N)).picked_le hn ⟨hu.1,hu.2.le⟩).mpr hh.le)
    have hp₀ : 0 < (nextPrime N (d N) u:ℝ) := by
      exact_mod_cast (positive_bias N (d N)).index _ hm
    refine lt_of_le_of_lt ((div_le_iff₀ (log_pos hv)).mpr ?_) (lt_min_iff.mp hs').1
    rw [← log_rpow hX]
    exact log_le_log hp₀ hp

theorem Scale.next_tends (h : Scale d z) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun N => len N (nextPrime N (d N) u)) atTop (𝓝 (z*u)) := by
  refine (h.limit.mul (h.next_fraction hu)).congr' ?_
  filter_upwards [h.height_top.eventually (eventually_gt_atTop 1)] with N hn
  have hl := log_pos hn
  rw [len,width]
  field_simp

theorem Scale.final_tends (h : Scale d z) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun N => len N (finalPrime N (d N) u)) atTop (𝓝 z) := by
  have ht : Tendsto (fun N : ℕ => log 4/log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_nat_top
  refine tendsto_near h.limit ht ?_
  filter_upwards [h.valid,h.final_mem hu] with N hn hp
  let q := finalPrime N (d N) u
  let X := height N (d N)
  have hN : 0 < N := hn.1.trans hn.2
  have hd : 0 < (d N:ℝ) := by exact_mod_cast hn.1
  have hx : 0 < X := by unfold X height; positivity
  obtain ⟨_,hq,_,ha,hb⟩ := mem_filter.mp hp
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have hs : (q:ℝ) ≤ X := by
    rw [show X = (N:ℝ)/d N from rfl,le_div_iff₀ hd,mul_comm]
    exact_mod_cast (show d N*q ≤ N by unfold q; omega)
  have hl : X ≤ 4*q := by
    rw [show X = (N:ℝ)/d N from rfl,div_le_iff₀ hd,mul_assoc,mul_comm (q:ℝ)]
    exact_mod_cast ha
  have h₁ := log_le_log hx hl
  rw [log_mul (by norm_num) hq₀.ne'] at h₁
  change |log X/log N - log q/log N| ≤ _
  rw [← sub_div,abs_div,abs_of_nonneg (log_natCast_nonneg _),
    abs_of_nonneg (sub_nonneg.mpr (log_le_log hq₀ hs))]
  exact div_le_div_of_nonneg_right (by linarith only [h₁]) (log_natCast_nonneg _)

theorem Scale.next (h : Scale d z) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    Scale (fun N => d N * nextPrime N (d N) u) (z-z*u) where
  pos := sub_pos.mpr (mul_lt_of_lt_one_right h.pos hu.2)
  valid := by
    filter_upwards [h.valid,h.next_mem hu] with N hn hm
    exact ⟨Nat.mul_pos hn.1 ((positive_bias _ _).index _ hm),option_size hn.1 hm⟩
  limit := by
    refine (h.limit.sub (h.next_tends hu)).congr' ?_
    filter_upwards [h.valid,h.next_mem hu] with N hn hm
    have hd : 0 < d N := hn.1
    have hN : 0 < N := hd.trans_le hn.2
    have hp := (positive_bias _ _).index _ hm
    have hv : 0 < height N (d N) := by unfold height; positivity
    rw [width,len,width,← sub_div,← log_div hv.ne' (by positivity)]
    unfold height
    rw [Nat.cast_mul,div_div]

end SpectralChen.Sampling
end
end

-- SamplingLimit.lean
section
noncomputable section
namespace SpectralChen.Sampling
open MeasureTheory Filter Real Shape ShapeBox
open scoped Topology Classical

lemma initial : Scale (fun _ => 1) 1 where
  pos := zero_lt_one
  valid := (eventually_ge_atTop 1).mono (fun _ h => ⟨le_rfl,h⟩)
  limit := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with N hN
    have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
    simp [width,height,hl.ne']

def Interior (n : ℕ) (r : Stream) := ∀ i : ℕ, i ≤ n → r i ∈ Set.Ioo (0:ℝ) 1

variable {d : ℕ → ℕ} {z : ℝ} {n : ℕ} {r : Stream}

lemma Interior.first (hr : Interior n r) : r 0 ∈ Set.Ioo (0:ℝ) 1 := hr 0 (Nat.zero_le _)

lemma Interior.tail (hr : Interior (n+1) r) : Interior n (rest r) :=
  fun i hi => hr (i+1) (Nat.succ_le_succ hi)

lemma Interior.clip (hr : Interior n r) : Shape.clip (r 0) = r 0 :=
  (congrArg (fun t : ℝ => min t 1) (max_eq_left hr.first.1.le)).trans
    (min_eq_left hr.first.2.le)

theorem Scale.good (h : Scale d z) (hr : Interior n r) :
    ∀ᶠ N : ℕ in atTop, Good n N (d N) r := by
  induction n generalizing d z r with
  | zero => exact h.final_mem hr.first
  | succ n ih =>
    filter_upwards [h.next_mem hr.first,ih (h.next hr.first) hr.tail] with N hp ht
    exact ⟨hp,ht⟩

theorem Scale.tracks (h : Scale d z) (hr : Interior n r) :
    Tracks (fun N => marks n N (d N) r) (lengths n r z) := by
  induction n generalizing d z r with
  | zero => exact Tracks.cons (h.final_tends hr.first) .nil
  | succ n ih =>
    rw [lengths,hr.clip]
    exact Tracks.cons (h.next_tends hr.first) (ih (h.next hr.first) hr.tail)

theorem Scale.total (h : Scale d z) (hr : Interior n r) :
    Tendsto (fun N => Wave.len N (draws n N (d N) r).prod) atTop (𝓝 z) := by
  have ht := (h.tracks hr).sum
  rw [lengths_sum] at ht
  exact ht.congr' ((h.good hr).mono (fun _ hv => hv.log_length))

theorem Scale.score_limit (h : Scale d z) (hr : Interior n r) :
    Tendsto (fun N => score n N (d N) r) atTop (𝓝 (residual n r z)⁻¹) := by
  induction n generalizing d z r with
  | zero =>
    refine h.last.congr' ?_
    filter_upwards [h.final_mem hr.first] with N hp
    rw [score,ite_eq_right ((positive_last _ _).index _ hp).ne']
  | succ n ih =>
    have hq := h.budget_limit.div (h.total hr) h.pos.ne'
    have hl := hq.mul (ih (h.next hr.first) hr.tail)
    rw [div_self h.pos.ne',one_mul] at hl
    rw [Shape.residual,hr.clip]
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with N hN
    have hv := (log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)).ne'
    let S := score n N (d N*nextPrime N (d N) (r 0)) (rest r)
    let L := log (draws (n+1) N (d N) r).prod
    change budget N (d N) / log N / (L / log N) * S = budget N (d N) * S / L
    rw [div_div_div_cancel_right₀ hv]
    ring

def observation (F : Form) (j n N : ℕ) (r : Stream) :=
  readout n N 1 (sample j F N) r

theorem path_limit {F : Form} (hf : Stable F) {j : ℕ} (hj : n ≤ j) :
    ∀ᵐ r ∂cube (n+1), Tendsto (fun N => observation F j n N r)
      atTop (𝓝 (layerFunction F j n r)) := by
  filter_upwards [ae_paths n j] with r hr
  obtain ⟨hi,hn,ha⟩ := hr
  have hi' : Interior n r := hi
  have hm := initial.tracks hi'
  have ht := (initial.score_limit hi').mul (hm.test hf (fun N => marks_nonneg n N 1 r))
  simp only [layerFunction, compactSet, Set.mem_ofPred_eq,hn,hj,true_and,liftShape]
  split
  · next yes =>
    refine ht.congr' ?_
    filter_upwards [initial.good hi',hm.good ha] with N hg hcut
    rw [observation,readout,hg.sample_eq hf hj,ite_eq_left (hcut.mpr yes)]
  · next no =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [initial.good hi',hm.good ha] with N hg hcut
    rw [observation,readout,hg.sample_eq hf hj,ite_eq_right (mt hcut.mp no),mul_zero]

end SpectralChen.Sampling
end
end

-- SamplingBound.lean
section
noncomputable section
namespace SpectralChen.Sampling
open MeasureTheory Filter Real Shape ShapeBox
open scoped Topology Classical

lemma budget_nonneg (N d : ℕ) : 0 ≤ budget N d :=
  Finset.sum_nonneg fun p hp => ((positive_bias N d).weight p hp).le

lemma budget_bound : ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → budget N d ≤ 2*log N := by
  filter_upwards [initial.budget_limit.eventually (gt_mem_nhds
    (by norm_num : (1:ℝ) < 2)),eventually_gt_atTop 1] with N ht hn
  have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  intro d hd
  refine le_trans (show budget N d ≤ budget N 1 from ?_) ((div_lt_iff₀ hl).mp ht).le
  have hs : options N d ⊆ options N 1 := by
    intro p hp
    have hv := option_size hd hp
    obtain ⟨hpr,hpc,_⟩ := option_mem.mp hp
    have h₁ := (Nat.coprime_mul_iff_right.mp hpc).1
    refine option_mem.mpr ⟨hpr,by simpa only [mul_one] using h₁,?_⟩
    simpa [height] using (Nat.cast_le (α:=ℝ)).mpr ((Nat.le_mul_of_pos_left p hd).trans hv)
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun p hp _ =>
    ((positive_bias N 1).weight p hp).le)

theorem path_bound {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N →
      ∀ r : Stream, Good n N d r → (∀ x ∈ marks n N d r, δ ≤ x) →
        |score n N d r| ≤ B := by
  induction n with
  | zero =>
    obtain ⟨B,hB⟩ := last_weight_bound δ hδ
    refine ⟨max B 0,le_max_right _ _,?_⟩
    filter_upwards [hB,eventually_gt_atTop 1] with N hh hN
    intro d hd hd' r hg hp
    let q := finalPrime N d (r 0)
    have hq : q ∈ lastPrimes N d := hg
    have hv := (positive_last N d).index _ hq
    have hx : (q:ℝ) ≤ height N d := by
      rw [height,le_div_iff₀ (by positivity : (0:ℝ) < d),mul_comm]
      have h := (Finset.mem_filter.mp hq).2.2.2.2
      exact_mod_cast (show d*q ≤ N by omega)
    have ht : δ ≤ width N d := by
      have hu : δ ≤ Wave.len N q := hp _ (by simp [marks,draws,q])
      exact hu.trans (div_le_div_of_nonneg_right (log_le_log (by positivity) hx)
        (log_natCast_nonneg _))
    have hL := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
    have hf : 0 ≤ lastWeight N d := by unfold lastWeight; positivity
    rw [score,ite_eq_right hv.ne',abs_of_nonneg hf]
    exact (hh d hd hd' ht).trans (le_max_left _ _)
  | succ n ih =>
    obtain ⟨B,hB,hb⟩ := ih
    refine ⟨(2/δ)*B,by positivity,?_⟩
    filter_upwards [hb,budget_bound,eventually_gt_atTop 1] with N hh hv hN
    intro d hd _ r hg hp
    let p := nextPrime N d (r 0)
    obtain ⟨ht,hu⟩ := (show p ∈ options N d ∧ Good n N (d*p) (rest r) from hg)
    obtain ⟨h₁,h₂⟩ := (show δ ≤ Wave.len N p ∧
        ∀ x ∈ marks n N (d*p) (rest r), δ ≤ x from List.forall_mem_cons.mp hp)
    have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
    have h₃ := (positive_bias N d).index p ht
    have h₄ := hh (d*p) (Nat.mul_pos hd h₃) (option_size hd ht) (rest r) hu h₂
    let m := (draws (n+1) N d r).prod
    have hm : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg.factor.1).1).1
    have hpm : p ∣ m := by
      unfold m
      rw [draws,List.prod_cons]
      exact dvd_mul_right p _
    have hlog : δ*log N ≤ log m :=
      ((le_div_iff₀ hl).mp h₁).trans (log_le_log (by exact_mod_cast h₃)
        (Nat.cast_le.mpr (Nat.le_of_dvd hm hpm)))
    have hc : budget N d / log m ≤ 2/δ :=
      (div_le_div₀ (by positivity) (hv d hd) (mul_pos hδ hl) hlog).trans_eq
        (by field_simp)
    rw [score,abs_div,abs_mul,abs_of_nonneg (budget_nonneg N d),
      abs_of_nonneg (log_natCast_nonneg _),mul_div_right_comm]
    exact mul_le_mul hc h₄ (abs_nonneg _) (by positivity)

theorem observations_bounded {F : Form} (hf : Stable F) (j n : ℕ) (hj : n ≤ j) :
    ∃ B : ℝ, ∀ᶠ N : ℕ in atTop, ∀ r, ‖observation F j n N r‖ ≤ B := by
  obtain ⟨C,hC⟩ := hf.bound (n+1)
  have hc : 0 ≤ C := zero_le_one.trans hC.pos
  obtain ⟨D,hD,hb⟩ := path_bound (show (0:ℝ) < 1/(j+2:ℝ) by positivity) n
  refine ⟨D*C,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with N he hN
  intro r
  rw [observation,readout,Real.norm_eq_abs]
  by_cases hs : score n N 1 r = 0
  · rw [hs,zero_mul,abs_zero]
    positivity
  have hg := good_of_score hs
  rw [hg.sample_eq hf hj]
  split
  · next h =>
    rw [abs_mul]
    exact mul_le_mul (he 1 Nat.one_pos hN r hg h)
      (hC.size _ (by
        have hh := (Finset.mem_filter.mp hg.factor.1).2.2.1
        rw [marks,List.length_map,← hg.factor.2.length_eq,hh]) (marks_nonneg _ _ _ _))
      (abs_nonneg _) hD
  · rw [mul_zero,abs_zero]
    positivity

end SpectralChen.Sampling
end
end
