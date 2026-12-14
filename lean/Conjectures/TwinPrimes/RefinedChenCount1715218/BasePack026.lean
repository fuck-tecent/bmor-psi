import Conjectures.TwinPrimes.RefinedChenCount1715218.BasePack024
import Conjectures.TwinPrimes.RefinedChenCount1715218.ProfilePack025

noncomputable section
namespace Chen1715.Base
open Finset Real BuchstabSwitching ChenCore Filter
open Chen1715.Profile (rounding rounding_limit dyad_size)
open scoped Classical

theorem rounding_nonneg {X : ℕ} (hX : 1 < (X:ℝ)) : 0 ≤ rounding X :=
  div_nonneg (log_pos (by norm_num : (1:ℝ)<2)).le (log_pos hX).le

theorem dyad_size_all {X : ℕ} (hX : 1 < (X:ℝ)) (r : ℕ) :
    size X r ≤ dyad X r ∧ dyad X r ≤ size X r + rounding X := by
  rcases r.eq_zero_or_pos with h|h
  · subst r
    simpa [size,dyad,tag,rounding] using rounding_nonneg hX
  · exact dyad_size hX h

theorem large_lower {X p : ℕ} {u : ℝ} (hX : 1 < (X:ℝ)) (hp : p ∈ large X u) :
    u ≤ size X p := by
  have hx := zero_lt_one.trans hX
  have h := log_le_log (rpow_pos_of_pos hx _) (mem_filter.mp hp).2
  rwa [size, le_div_iff₀ (log_pos hX), ← log_rpow hx]

theorem large_prime {X p : ℕ} {u : ℝ} (hp : p ∈ large X u) : p.Prime ∧ 2 < p :=
  ⟨(mem_filter.mp (mem_filter.mp hp).1).2.1, (mem_filter.mp (mem_filter.mp hp).1).2.2.1⟩

theorem large_size {X p : ℕ} {u : ℝ} (hX : 1 < (X:ℝ)) (hp : p ∈ large X u) :
    size X p ≤ z := by
  have hx := zero_lt_one.trans hX
  have h := log_le_log (Nat.cast_pos.mpr (large_prime hp).1.pos)
    (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1)).le
  rwa [size, div_le_iff₀ (log_pos hX), ← log_rpow hx]

theorem round_sums {X : ℕ} {S : Finset ℕ} (hX : 1 < (X:ℝ)) :
    ∑ p ∈ S, dyad X p ≤ (∑ p ∈ S, size X p) + (S.card:ℝ) * rounding X := by
  refine (sum_le_sum fun p _ => (dyad_size_all hX p).2).trans_eq ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]

theorem cube_logs {X r p : ℕ} {S : Finset ℕ} (hX : 1 < (X:ℝ)) (hp : 1 < p)
    (hS : ∀ q ∈ S, 0 < q)
    (h : (∏ a ∈ S, (a : ℝ)) * (p : ℝ)^3 < (markLevel X (Nat.log 2 r) : ℝ)) :
    size X r + (∑ q ∈ S, size X q) + 3 * size X p ≤ dMark ∧
    2 ≤ log (residual X r S p) / log p := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hp₀ := zero_lt_one.trans hp'
  have hprod : 0 < ∏ a ∈ S, (a : ℝ) :=
    prod_pos fun a ha => Nat.cast_pos.mpr (hS a ha)
  have h1 : (p:ℝ)^2 ≤ residual X r S p := by
    rw [residual, le_div_iff₀ (mul_pos hprod hp₀)]
    exact le_trans (le_of_eq (by ring)) h.le
  refine ⟨?_,?_⟩
  · have hpow : (markLevel X (Nat.log 2 r) : ℝ) ≤ (X:ℝ)^(dMark - dyad X r) :=
      Nat.floor_le (rpow_pos_of_pos (zero_lt_one.trans hX) _).le
    have hlog := log_le_log (mul_pos hprod (pow_pos hp₀ _)) (h.le.trans hpow)
    rw [log_mul hprod.ne' (pow_pos hp₀ _).ne', log_pow, log_rpow (zero_lt_one.trans hX),
      log_prod (fun q hq => (Nat.cast_pos.mpr (hS q hq)).ne')] at hlog
    have he : (∑ q ∈ S, size X q) + 3 * size X p ≤ dMark - dyad X r := by
      simp only [size,← sum_div,← mul_div_assoc,← add_div]
      rw [div_le_iff₀ (log_pos hX)]
      push_cast at hlog
      exact hlog
    linarith only [he,(dyad_size_all hX r).1]
  · have hl := log_le_log (pow_pos hp₀ _) h1
    rw [log_pow] at hl
    rw [le_div_iff₀ (log_pos hp')]
    simpa using hl

theorem unround_stop {X r p : ℕ} {S : Finset ℕ} (hX : 1 < (X:ℝ))
    (h : stop X (Nat.log 2 r) S p)
    (hc : size X r + (∑ q ∈ S, size X q) + 3 * size X p ≤ dMark)
    (hsmall : ((S.card : ℝ)+10)*rounding X < 1/1000000) :
    costGate X r S p := by
  let a := (descPrimes S).getD 0 0
  let b' := (descPrimes S).getD 1 0
  let V := (dyad X p - eps)/3 -
    (dMark - dyad X r - (∑ q ∈ S, dyad X q) - 3 * dyad X p)
  let W := (size X p - epsCost)/3 -
    (dMark - size X r - (∑ q ∈ S, size X q) - 3 * size X p)
  change gate S.card V (dyad X a - dyad X b') (dyad X p) at h
  have hr := dyad_size_all hX r
  have hp := dyad_size_all hX p
  have ha := dyad_size_all hX a
  have hb := dyad_size_all hX b'
  have he : V + 3 * rounding X ≤ W := by
    unfold V W eps epsCost
    linarith only [round_sums (S := S) hX, hsmall, hr.2,hp.2,rounding_nonneg hX]
  have h0 := rounding_nonneg hX
  refine ⟨by linarith only [hc],h.1,h.2.1,?_,?_⟩
  · change 0 < W
    linarith only [he,h0,h.2.2.1]
  · intro hk
    change stripe (size X p) W (size X a - size X b')
    rcases h.2.2.2 hk with ht|ht
    · left
      linarith only [ht,ha.1,hb.2,he,h0]
    · right
      obtain ⟨hl,hu⟩ := abs_le.mp ht
      exact abs_le.mpr ⟨by linarith only [hl,ha.2,hb.1,hp.1,he,h0],
        by linarith only [hu,ha.1,hb.2,hp.2,he,h0]⟩

theorem cost_branch (u : ℝ) (hu : 0 < u) :
    ∀ᶠ X : ℕ in atTop, ∀ r ∈ marks X, ∀ p ∈ large X u,
      ∀ S ∈ ((large X u).filter fun q => p < q).powerset,
      branch X (Nat.log 2 r) (markLevel X (Nat.log 2 r)) S p →
      costGate X r S p ∧ 2 ≤ log (residual X r S p) / log p := by
  have hl := rounding_limit.const_mul (1/u+10)
  rw [mul_zero] at hl
  filter_upwards [eventually_ge_atTop 2,
    hl.eventually (eventually_lt_nhds (show (0:ℝ) < 1/1000000 by norm_num))] with X hx hround
  have hX : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  intro r hr p hp S hs hb
  have hm (q) (hq : q ∈ S) := (mem_filter.mp (mem_powerset.mp hs hq)).1
  have hpp := (large_prime hp).1.one_lt
  obtain ⟨hc,hs₂⟩ := cube_logs hX hpp (fun q hq => (large_prime (hm q hq)).1.pos) hb.2.2.2
  have hcard : (S.card : ℝ) ≤ 1/u := by
    rw [le_div_iff₀ hu]
    have hh : (S.card : ℝ)*u ≤ ∑ q ∈ S, size X q := by
      simpa using (sum_le_sum (s := S) (f := fun _ => u) fun q hq =>
        large_lower hX (hm q hq))
    have hr0 : 0 ≤ size X r := Profile.z_pos.le.trans (Profile.marks_size hx hr).1
    unfold dMark at hc
    linarith only [hh,hc,hr0,large_lower hX hp,hu]
  exact ⟨unround_stop hX hb.1 hc
    ((mul_le_mul_of_nonneg_right (add_le_add_left hcard 10) (rounding_nonneg hX)).trans_lt hround),
    hs₂⟩

end Chen1715.Base
end
