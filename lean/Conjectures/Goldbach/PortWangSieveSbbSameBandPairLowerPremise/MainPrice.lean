import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailMertens
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.Marks
import Conjectures.Goldbach.ChenProgressionsNThirtieth.MertensCore
import Mathlib

/- MainMertens -/
section

/-! Half-open prime intervals with the prime divisors of the target removed. -/

namespace BB.Main
noncomputable section
open Finset Filter WangSieve WangS4
open scoped Topology

private theorem prefix_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => ChenMertens.primeRecipSumLt ((N:ℝ)^a) -
      (Real.log (Real.log N) + ChenMertens.mertensM))
      atTop (𝓝 (Real.log a)) := by
  have ht := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hb := (tendsto_const_nhds (x:=ChenMertens.mertensC + 1)).div_atTop
    (Real.tendsto_log_atTop.comp ht)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [ht.eventually_ge_atTop 2,eventually_gt_atTop 1] with N hn hN
  have h : 1 < (N:ℝ) := by exact_mod_cast hN
  have he := ChenMertens.mertens_reciprocal_sum_lt (x:=(N:ℝ)^a) hn
  rw [Real.log_rpow (by linarith : 0 < (N:ℝ)),
    Real.log_mul ha.ne' (Real.log_pos h).ne'] at he
  rw [Real.norm_eq_abs,sub_sub,add_comm _ (Real.log a),← add_assoc]
  simp only [Function.comp_apply,Real.log_rpow (by linarith : 0 < (N:ℝ))]
  exact he

private theorem window_limit {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun N : ℕ => ChenMertens.primeRecipSumLt ((N:ℝ)^b) -
      ChenMertens.primeRecipSumLt ((N:ℝ)^a) - (1/a)/((N:ℝ)^a))
      atTop (𝓝 (Real.log (b/a))) := by
  have hl := prefix_limit ha
  have hr := prefix_limit (ha.trans_le hab)
  have ht := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := (hr.sub hl).sub ((tendsto_const_nhds (x:=1/a)).div_atTop ht)
  rw [Real.log_div (ha.trans_le hab).ne' ha.ne']
  simpa only [sub_sub_sub_cancel_right,sub_zero,Function.comp_def] using he

private def primesBelow (N : ℕ) (x : ℝ) : Finset ℕ :=
  (range ⌈(N:ℝ)^x⌉₊).filter Nat.Prime

private lemma prime_iff {N p : ℕ} {x : ℝ} :
    p ∈ primesBelow N x ↔ p.Prime ∧ (p:ℝ) < (N:ℝ)^x := by
  simp [primesBelow, Nat.lt_ceil, and_comm]

private lemma few_excluded {N : ℕ} {a : ℝ} (hN : 1 < N) (ha : 0 < a)
    {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime ∧ p ∣ N ∧ (N:ℝ)^a ≤ p) :
    (∑ p ∈ S, (1:ℝ)/p) ≤ (1/a)/(N:ℝ)^a := by
  have hN' : 1 < (N:ℝ) := by exact_mod_cast hN
  have h₀ : 0 < (N:ℝ) := by linarith
  have hsub : S ⊆ N.primeFactors :=
    fun p hp => Nat.mem_primeFactors.mpr ⟨(h _ hp).1,(h _ hp).2.1,by omega⟩
  have hp (p : ℕ) (h : p ∈ N.primeFactors) : 0 < (p:ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos
  have hcard : (S.card:ℝ) ≤ 1/a := by
    have ht : ∑ p ∈ N.primeFactors, Real.log p ≤ Real.log N := by
      rw [← Real.log_prod (fun p h => (hp p h).ne')]
      exact Real.log_le_log (prod_pos hp)
        (by rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N))
    have hs : ∑ _p ∈ S, Real.log ((N:ℝ)^a) ≤ Real.log N :=
      (sum_le_sum (fun p h' =>
        Real.log_le_log (by positivity) (h p h').2.2)).trans
        ((sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Real.log_natCast_nonneg p)).trans ht)
    rw [sum_const,nsmul_eq_mul,Real.log_rpow h₀,← mul_assoc] at hs
    rw [le_div_iff₀ ha]
    exact le_of_mul_le_mul_right (hs.trans_eq (one_mul _).symm) (Real.log_pos hN')
  refine (sum_le_sum (s:=S) (fun p hp' =>
    div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < (N:ℝ)^a) (h p hp').2.2)).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right hcard (by positivity)

private lemma window_le {N : ℕ} {a b : ℝ} (hN : 1 < N) (hA : 2 < (N:ℝ)^a)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    ChenMertens.primeRecipSumLt ((N:ℝ)^b) - ChenMertens.primeRecipSumLt ((N:ℝ)^a) -
      (1/a)/(N:ℝ)^a ≤ ∑ p ∈ marks N a b, phiWeight p := by
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  have hsub : primesBelow N a ⊆ primesBelow N b := fun _ hp =>
    prime_iff.mpr ⟨(prime_iff.mp hp).1,(prime_iff.mp hp).2.trans_le
      (Real.rpow_le_rpow_of_exponent_le h₁ hab)⟩
  let S : Finset ℕ := primesBelow N b \ primesBelow N a
  have hs (p : ℕ) : p ∈ S ↔ p.Prime ∧ (N:ℝ)^a ≤ p ∧ (p:ℝ) < (N:ℝ)^b := by
    exact ⟨fun hp => let h := mem_sdiff.mp hp; ⟨(prime_iff.mp h.1).1,le_of_not_gt
      (fun h' => h.2 (prime_iff.mpr ⟨(prime_iff.mp h.1).1,h'⟩)),(prime_iff.mp h.1).2⟩,
      fun h => mem_sdiff.mpr ⟨prime_iff.mpr ⟨h.1,h.2.2⟩,fun h' => h.2.1.not_gt (prime_iff.mp h').2⟩⟩
  have he : S.filter (fun p => ¬p ∣ N) = marks N a b := by
    ext p
    rw [mem_filter,hs,mem_marks]
    refine ⟨fun h => ?_,fun h => ⟨⟨h.2.1,h.2.2.2.2⟩,h.2.2.2.1⟩⟩
    have hle : (p:ℝ) < N := h.1.2.2.trans_le
      ((Real.rpow_le_rpow_of_exponent_le h₁ hb).trans_eq (Real.rpow_one _))
    have h2 : 2 < p := by exact_mod_cast hA.trans_le h.1.2.1
    exact ⟨by exact_mod_cast hle.le,h.1.1,h.1.1.odd_of_ne_two (by omega),h.2,h.1.2⟩
  have ht : (∑ p ∈ S.filter (· ∣ N), (1:ℝ) / p) ≤ (1/a)/(N:ℝ)^a := by
    refine few_excluded hN ha (fun p hp => ?_)
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact ⟨((hs p).mp h).1,h',((hs p).mp h).2.1⟩
  rw [sub_le_iff_le_add']
  change (∑ p ∈ primesBelow N b, (1:ℝ)/p) - (∑ p ∈ primesBelow N a, (1:ℝ)/p) ≤ _
  rw [← sum_sdiff_eq_sub hsub]
  change ∑ p ∈ S, (1:ℝ)/p ≤ _
  rw [← sum_filter_add_sum_filter_not S (· ∣ N) (fun p => (1:ℝ)/p),he]
  refine add_le_add ht (sum_le_sum fun p hp => ?_)
  have h₀ := (mem_marks.mp hp).2.2.2.2.1
  unfold phiWeight
  exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)

theorem tendsto_marks {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun N : ℕ => ∑ p ∈ marks N a b, phiWeight p)
      atTop (𝓝 (Real.log (b/a))) := by
  apply tendsto_order.2
  constructor
  · intro u hu
    have ht := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [ht.eventually_gt_atTop 2, eventually_gt_atTop 1,
      (window_limit ha hab).eventually (lt_mem_nhds hu)] with N hA hN h
    exact lt_of_lt_of_le h (window_le hN hA ha hab hb)
  · intro u hu
    filter_upwards [Wang2.Tail.harmonic (half_pos (sub_pos.mpr hu)) ha,
      eventually_gt_atTop 1] with N h hN
    have hn : 1 < (N:ℝ) := by exact_mod_cast hN
    have hp (p : ℕ) (h : p ∈ marks N a b) : p.Prime ∧ 2 < p := by
      obtain ⟨_,ht,ho,_⟩ := mem_marks.mp h
      refine ⟨ht,lt_of_le_of_ne ht.two_le ?_⟩
      rintro rfl
      exact (by decide : ¬ Odd (2:ℕ)) ho
    have hw (p : ℕ) (h : p ∈ marks N a b) :
        a ≤ Real.log p / Real.log N ∧ Real.log p / Real.log N ≤ b := by
      obtain ⟨_,h₀,_,_,h₁,h₂⟩ := mem_marks.mp h
      rw [le_div_iff₀ (Real.log_pos hn),div_le_iff₀ (Real.log_pos hn),
        ← Real.log_rpow (by linarith : 0 < (N:ℝ)),
        ← Real.log_rpow (by linarith : 0 < (N:ℝ))]
      exact ⟨Real.log_le_log (by positivity) h₁,Real.log_le_log (by exact_mod_cast h₀.pos) h₂.le⟩
    exact lt_of_le_of_lt (h _ hp _ _ le_rfl hab hw) (by linarith)

theorem tendsto_diag {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun N : ℕ => ∑ p ∈ marks N a b, phiWeight p ^ 2)
      atTop (𝓝 0) := by
  have ht := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht' : Tendsto (fun N : ℕ => (N:ℝ)^a - 1) atTop atTop := by
    simpa only [sub_eq_add_neg,Function.comp_def] using tendsto_atTop_add_const_right _ (-1) ht
  have h₀ := (tendsto_marks ha hab hb).div_atTop ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₀
    (Eventually.of_forall fun N => sum_nonneg fun _ _ => sq_nonneg _) ?_
  filter_upwards [ht.eventually_gt_atTop 2] with N hN
  change 2 < (N:ℝ)^a at hN
  change _ ≤ (∑ p ∈ marks N a b, phiWeight p) / ((N:ℝ)^a - 1)
  rw [sum_div]
  apply sum_le_sum
  intro p hp
  have hp' : (N:ℝ)^a ≤ p := (mem_marks.mp hp).2.2.2.2.1
  rw [sq,div_eq_mul_one_div]
  unfold phiWeight
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith))
    (by exact div_nonneg zero_le_one (by linarith))

end
end BB.Main

end

/- MainGrid -/
section

/-!
A finite lower sum for the two-mark main term. The 128 intervals have
endpoints in units of 1/10240000. We use positive terms of the odd-power
series for the logarithm and round each of the ordered cells down.
-/

namespace BB.Main
open Finset

private def widthSum (i : ℕ) := 3177625 + 6450*i
private def height (i j : ℕ) := 2909902 - 3225*(i+j)

private def cost (i j : ℕ) : ℕ :=
  let t := height i j
  let r := t - 1843200
  (16*3225^2*10240000*10^9*r*(15*t^4+5*t^2*r^2+3*r^4)) /
    (15*t^6*widthSum i*widthSum j)

private def accum (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun i v => v + f i

private theorem accum_eq (f : ℕ → ℕ) (n : ℕ) :
    accum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem count :
    accum (fun i => accum (cost i) 128) 128 = 233886540 := by
  decide +kernel

noncomputable section
def rate (θ : ℝ) : ℝ := 2 * Real.log (θ / (9/100) - 1) / θ

theorem rate_nonneg {θ : ℝ} (h : 0.18 ≤ θ) : 0 ≤ rate θ := by
  exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (by linarith)

theorem rate_strict {x y : ℝ} (hx : 0.18 ≤ x) (hy : y ≤ 0.3) (h : x < y) :
    rate x < rate y := by
  let a := x / (9/100) - 1
  let b := y / (9/100) - 1
  have ha : 0 < a := by unfold a; linarith
  have hb : 0 < b := by unfold b; linarith
  have h₁ := Real.log_lt_sub_one_of_pos (div_pos ha hb)
    ((div_lt_one hb).mpr (show a < b by unfold a b; linarith)).ne
  rw [Real.log_div ha.ne' hb.ne'] at h₁
  have h₂ : Real.log a ≤ x / (y - 9/100) := by
    refine (Real.log_le_sub_one_of_pos ha).trans ?_
    have h₀ : a - 1 ≤ x / (0.3 - 9/100) := by
      unfold a
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.3-9/100),div_div_eq_mul_div]
      linarith
    exact h₀.trans (div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith))
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h.le)
  have he : (y-x) * (x / (y - 9/100)) = x * (1 - a/b) := by
    have h₄ : y - 9/100 ≠ 0 := by linarith
    rw [show 1 - a/b = (y-x)/(y-9/100) by
      rw [show 1 - a / b = (b-a)/b by rw [sub_div b a,div_self hb.ne'],
        div_eq_div_iff hb.ne' h₄]
      unfold a b
      ring]
    ring
  rw [he] at h₃
  change 2 * Real.log a / x < 2 * Real.log b / y
  rw [div_lt_div_iff₀ (by linarith : 0 < x) (by linarith : 0 < y)]
  linarith only [h₃,mul_lt_mul_of_pos_left h₁ (by linarith : 0 < x)]

theorem rate_mono {x y : ℝ} (hx : 0.18 ≤ x) (hy : y ≤ 0.3) (h : x ≤ y) :
    rate x ≤ rate y := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  exact (rate_strict hx hy h).le

def edge (i : ℕ) : ℝ := (1587200 + 3225*(i:ℝ)) / 10240000

theorem edge_low : edge 0 = 31/200 := by norm_num [edge]
theorem edge_high : edge 128 = 25/128 := by norm_num [edge]

theorem edge_mono : StrictMono edge := by
  intro i j h
  have hh : (i:ℝ) < j := by exact_mod_cast h
  unfold edge
  linarith

theorem edge_pos (i : ℕ) : 0 < edge i := by unfold edge; positivity

def gap (i j : ℕ) := 0.5948 - edge (i+1) - edge (j+1)
def tick (i : ℕ) := Real.log (edge (i+1) / edge i)

theorem gap_range {i j : ℕ} (hi : i < 128) (hj : j < 128) :
    0.18 ≤ gap i j ∧ gap i j ≤ 0.3 := by
  unfold gap
  constructor
  · linarith [edge_high,edge_mono.monotone (show i+1 ≤ 128 from hi),
      edge_mono.monotone (show j+1 ≤ 128 from hj)]
  · linarith [edge_low,edge_mono.monotone (Nat.zero_le (i+1)),
      edge_mono.monotone (Nat.zero_le (j+1))]

private theorem tick_bound (i : ℕ) : 2 * 3225 / (widthSum i:ℝ) ≤ tick i := by
  have h : 3225 < (widthSum i : ℝ) := by
    unfold widthSum
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hp : 0 < (widthSum i:ℝ) := by linarith
  have hh := Real.sum_range_le_log_div (by positivity : (0:ℝ) ≤ 3225 / (widthSum i:ℝ))
    ((div_lt_one hp).mpr h) 1
  have he : (1 + 3225/(widthSum i:ℝ)) / (1 - 3225/(widthSum i:ℝ)) =
      edge (i+1) / edge i := by
    have ht : 0 < 1 - 3225/(widthSum i:ℝ) := sub_pos.mpr ((div_lt_one hp).mpr h)
    rw [div_eq_div_iff ht.ne' (edge_pos i).ne']
    field_simp
    unfold edge widthSum
    push_cast
    ring
  rw [he] at hh
  norm_num at hh
  unfold tick
  rw [mul_div_assoc]
  linarith


private def lowRate (t r : ℝ) : ℝ :=
  4 * (r/t + (r/t)^3/3 + (r/t)^5/5) / (t/10240000)

private theorem lower_log {t : ℝ} (ht : 1843200 ≤ t) :
    lowRate t (t-1843200) ≤ rate (t/10240000) := by
  have hp : 0 < t := by linarith
  let x := (t-1843200)/t
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr ht) hp.le
  have hlt : x < 1 := (div_lt_one hp).mpr (by linarith)
  have hh := Real.sum_range_le_log_div hx hlt 3
  have he : (1+x)/(1-x) = t/10240000 / (9/100) - 1 := by
    rw [div_eq_iff (show 1-x ≠ 0 by linarith)]
    unfold x
    field_simp
    ring
  rw [he] at hh
  norm_num [sum_range_succ] at hh
  apply div_le_div_of_nonneg_right _ (by positivity)
  change 4*(x+x^3/3+x^5/5) ≤ _
  linarith

private theorem round_real {t r p q : ℝ} (ht : 0 < t) (hp : 0 < p) (hq : 0 < q) :
    16*3225^2*10240000*10^9*r*(15*t^4+5*t^2*r^2+3*r^4) /
    (15*t^6*p*q) / 10^9 =
    (2*3225/p)*(2*3225/q)*lowRate t r := by
  unfold lowRate
  field_simp
  ring

private theorem round_cost (i j : ℕ) (ht : 1843200 ≤ height i j) :
    (cost i j:ℝ)/10^9 ≤ (2*3225/(widthSum i:ℝ)) * (2*3225/(widthSum j:ℝ)) *
      lowRate (height i j) ((height i j:ℝ)-1843200) := by
  have ht' : 0 < (height i j:ℝ) := by exact_mod_cast (by omega : 0 < height i j)
  have hp : 0 < (widthSum i:ℝ) := by unfold widthSum; positivity
  have hq : 0 < (widthSum j:ℝ) := by unfold widthSum; positivity
  rw [← round_real ht' hp hq]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  have h := Nat.div_mul_le_self
    (16*3225^2*10240000*10^9*(height i j - 1843200)*(15*(height i j)^4 +
      5*(height i j)^2*(height i j - 1843200)^2 + 3*(height i j - 1843200)^4))
    (15*(height i j)^6*widthSum i*widthSum j)
  rw [show (height i j:ℝ) - 1843200 = ((height i j-1843200:ℕ):ℝ) by rw [Nat.cast_sub ht]; norm_num]
  exact_mod_cast h

private theorem cell_bound {i j : ℕ} (hi : i < 128) (hj : j < 128) :
    (cost i j:ℝ) / 10^9 ≤ tick i * tick j * rate (gap i j) := by
  have ht : 1843200 ≤ height i j := by unfold height; omega
  have hg : gap i j = (height i j:ℝ)/10240000 := by
    unfold height gap edge
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  refine (round_cost i j ht).trans ?_
  have hp (k : ℕ) : 0 ≤ (2:ℝ)*3225/(widthSum k:ℝ) := by positivity
  have hv := mul_le_mul (tick_bound i) (tick_bound j) (hp j) ((hp i).trans (tick_bound i))
  refine le_trans (mul_le_mul_of_nonneg_left
    (lower_log (by exact_mod_cast ht : (1843200:ℝ) ≤ height i j))
    (mul_nonneg (hp i) (hp j))) ?_
  rw [← hg]
  exact mul_le_mul_of_nonneg_right hv (rate_nonneg (gap_range hi hj).1)

set_option maxRecDepth 4096 in
theorem grid_lower :
    0.23385 < ∑ i ∈ range 128, ∑ j ∈ range 128, tick i * tick j * rate (gap i j) := by
  have hv := sum_le_sum (s:=range 128) (fun _ hi =>
    sum_le_sum (s:=range 128) (fun _ hj => cell_bound (mem_range.mp hi) (mem_range.mp hj)))
  simp only [← sum_div, ← Nat.cast_sum] at hv
  have he := count
  simp only [accum_eq] at he
  rw [he] at hv
  exact lt_of_lt_of_le (show (0.23385:ℝ) < ((233886540:ℕ):ℝ)/10^9 by norm_num) hv

end
end BB.Main

end

/- MainPrice -/
section

/-!
The lower sum applies to arbitrary rounded upper labels. Each rectangle
is charged the entire diagonal of its first interval, which tends to zero.
-/

namespace BB.Main
noncomputable section
open Finset Filter WangSieve WangS4
open scoped Topology

private def cell (N i : ℕ) : Finset ℕ := marks N (edge i) (edge (i+1))
private def mass (N i : ℕ) := ∑ p ∈ cell N i, phiWeight p
private def diag (N i : ℕ) := ∑ p ∈ cell N i, phiWeight p ^ 2

private lemma partition_step {N : ℕ} (hN : 1 < N) (i : ℕ) :
    marks N (edge 0) (edge (i+1)) = marks N (edge 0) (edge i) ∪ cell N i := by
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  have hlo := Real.rpow_le_rpow_of_exponent_le h₁ (edge_mono.monotone (Nat.zero_le i))
  have hhi := Real.rpow_le_rpow_of_exponent_le h₁ (edge_mono.monotone (Nat.le_succ i))
  ext p
  simp only [cell, mem_union, mem_marks]
  grind

private lemma partition {N : ℕ} (hN : 1 < N) (f : ℕ → ℝ) :
    ∑ p ∈ marks N (31/200) (25/128), f p =
      ∑ i ∈ range 128, ∑ p ∈ cell N i, f p := by
  suffices ∀ n : ℕ, ∑ p ∈ marks N (edge 0) (edge n), f p =
      ∑ i ∈ range n, ∑ p ∈ cell N i, f p by
    simpa only [edge_low,edge_high] using this 128
  intro n
  induction n with
  | zero =>
    have he : marks N (edge 0) (edge 0) = ∅ := by
      ext p
      exact iff_of_false (fun h =>
        (mem_marks.mp h).2.2.2.2.2.not_ge (mem_marks.mp h).2.2.2.2.1) (notMem_empty p)
    rw [he,range_zero,sum_empty,sum_empty]
  | succ i ih =>
    have hd : Disjoint (marks N (edge 0) (edge i)) (cell N i) := by
      refine disjoint_left.mpr fun p hp hq => ?_
      exact (mem_marks.mp hp).2.2.2.2.2.not_ge (mem_marks.mp hq).2.2.2.2.1
    rw [partition_step hN,sum_union hd,ih,sum_range_succ]

private lemma nonneg {N : ℕ} {a b : ℝ} {p : ℕ} (h : p ∈ marks N a b) :
    0 ≤ phiWeight p := by
  have hp := (mem_marks.mp h).2.1.two_le
  have ht : 2 ≤ (p:ℝ) := by exact_mod_cast hp
  exact div_nonneg zero_le_one (by linarith)

private lemma in_band {N i p : ℕ} (hN : 1 < N) (hi : i < 128) (hp : p ∈ cell N i) :
    p ∈ marks N (31/200) (25/128) ∧ Real.log p / Real.log N ≤ edge (i+1) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := mem_marks.mp hp
  have h : (1:ℝ) < N := by exact_mod_cast hN
  have hlo := edge_mono.monotone (Nat.zero_le i)
  have hhi := edge_mono.monotone (show i + 1 ≤ 128 from hi)
  rw [edge_low] at hlo
  rw [edge_high] at hhi
  refine ⟨mem_marks.mpr ⟨h₁,h₂,h₃,h₄,
    (Real.rpow_le_rpow_of_exponent_le h.le hlo).trans h₅,
    h₆.trans_le (Real.rpow_le_rpow_of_exponent_le h.le hhi)⟩,?_⟩
  rw [div_le_iff₀ (Real.log_pos h),← Real.log_rpow (by linarith : 0 < (N:ℝ))]
  exact Real.log_le_log (by exact_mod_cast h₂.pos) h₆.le

private def rect (N i j : ℕ) := (mass N i * mass N j - diag N i) * rate (gap i j)

private lemma rect_lower (N i j : ℕ) (hr : 0 ≤ rate (gap i j)) :
    rect N i j ≤ ∑ p ∈ cell N i, ∑ q ∈ cell N j,
      if p = q then 0 else phiWeight p * phiWeight q * rate (gap i j) := by
  unfold rect mass diag
  rw [sum_mul,← sum_sub_distrib,sum_mul]
  apply sum_le_sum
  intro p _
  have he : (∑ q ∈ cell N j, if p = q then phiWeight p * phiWeight q else 0)
      ≤ phiWeight p ^ 2 := by
    rw [sum_ite_eq]
    split
    · exact le_of_eq (sq _).symm
    exact sq_nonneg _
  refine le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left he _) hr) ?_
  rw [mul_sum,← sum_sub_distrib,sum_mul]
  apply sum_le_sum
  intro q _
  by_cases h : p = q <;> simp [h]

private lemma rect_le {N i j : ℕ} (hN : 1 < N) (hi : i < 128) (hj : j < 128)
    (t : ℕ → ℝ) (ht : ∀ p ∈ marks N (31/200) (25/128),
      0.15 ≤ t p ∧ t p ≤ Real.log p / Real.log N + 1/1000000) :
    rect N i j ≤ ∑ p ∈ cell N i, ∑ q ∈ cell N j,
      if p = q then 0 else phiWeight p * phiWeight q * rate (0.59490 - t p - t q) := by
  have hg := (gap_range hi hj).1
  refine (rect_lower N i j (rate_nonneg hg)).trans (sum_le_sum fun p hp =>
    sum_le_sum fun q hq => ?_)
  by_cases h : p = q
  · simp [h]
  rw [ite_eq_right h,ite_eq_right h]
  obtain ⟨hp',hp''⟩ := in_band hN hi hp
  obtain ⟨hq',hq''⟩ := in_band hN hj hq
  obtain ⟨h₁,h₂⟩ := ht p hp'
  obtain ⟨h₃,h₄⟩ := ht q hq'
  exact mul_le_mul_of_nonneg_left
    (rate_mono hg (by linarith) (by unfold gap; linarith)) (mul_nonneg (nonneg hp) (nonneg hq))

private lemma rect_limit {i j : ℕ} (hi : i < 128) (hj : j < 128) :
    Tendsto (fun N : ℕ => rect N i j) atTop (𝓝 (tick i * tick j * rate (gap i j))) := by
  have hu {k : ℕ} (hk : k < 128) : edge (k+1) ≤ 1 :=
    (edge_mono.monotone (show k + 1 ≤ 128 from hk)).trans
      (by rw [edge_high]; norm_num)
  have hm {k : ℕ} (hk : k < 128) : Tendsto (fun N => mass N k) atTop (𝓝 (tick k)) :=
    tendsto_marks (edge_pos k) (edge_mono.monotone (Nat.le_succ k)) (hu hk)
  have hd : Tendsto (fun N => diag N i) atTop (𝓝 0) :=
    tendsto_diag (edge_pos i) (edge_mono.monotone (Nat.le_succ i)) (hu hi)
  simpa only [sub_zero,rect] using (((hm hi).mul (hm hj)).sub hd).mul_const (rate (gap i j))

private theorem lower_atTop {c u:ℝ} {f:ℕ→ℝ} (hl:Tendsto f atTop (𝓝 u)) (hc:c<u) :
    ∀ᶠ N in atTop, c ≤ f N :=
  (hl.eventually (eventually_gt_nhds hc)).mono (fun _ h => le_of_lt h)

private theorem sum_limit (S : Finset ℕ) (hs : ∀ i ∈ S, i < 128) :
    Tendsto (fun N => ∑ i ∈ S, ∑ j ∈ S, rect N i j)
      atTop (𝓝 (∑ i ∈ S, ∑ j ∈ S, tick i * tick j * rate (gap i j))) :=
  tendsto_finsetSum _ (fun i hi =>
    tendsto_finsetSum _ (fun j hj => rect_limit (hs i hi) (hs j hj)))

private theorem sum_lower (S : Finset ℕ) (hs : ∀ i ∈ S, i < 128)
    (hlt : 0.23385 < ∑ i ∈ S, ∑ j ∈ S, tick i * tick j * rate (gap i j)) :
    ∀ᶠ N : ℕ in atTop, 0.23385 ≤ ∑ i ∈ S, ∑ j ∈ S, rect N i j :=
  lower_atTop (sum_limit S hs) hlt

theorem main_price :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℕ → ℝ,
      (∀ p ∈ marks N (31/200) (25/128),
        0.15 ≤ t p ∧ t p ≤ Real.log p / Real.log N + 1/1000000) →
      0.23385 ≤ ∑ p ∈ marks N (31/200) (25/128),
        ∑ q ∈ marks N (31/200) (25/128),
          if p = q then 0 else phiWeight p * phiWeight q * rate (0.59490 - t p - t q) := by
  have hlim := sum_lower (range 128) (fun _ h => mem_range.mp h) (by with_reducible exact grid_lower)
  filter_upwards [eventually_gt_atTop 1,hlim]
    with N hN hv t ht
  refine le_trans hv ?_
  rw [partition hN]
  apply sum_le_sum
  intro i hi
  have hr := sum_le_sum (s := range 128)
    (fun j hj => rect_le hN (mem_range.mp hi) (mem_range.mp hj) t ht)
  refine le_trans hr ?_
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl (fun p _ => (partition hN _).symm))

private lemma upper_triangle (S:Finset ℕ) (g:ℕ→ℕ→ℝ) (gsymm:∀ i j,g i j=g j i) :
    (∑ p ∈ S, ∑ q ∈ S, if p = q then (0:ℝ) else g p q) =
      ∑ p ∈ S, ∑ q ∈ S.filter (p < ·), 2 * g p q := by
  let f (p q:ℕ) := if p < q then g p q else 0
  have he p q : (if p = q then (0:ℝ) else g p q) = f p q + f q p := by
    rcases lt_trichotomy p q with h|h|h
    · simp [f,h,not_lt.mpr h.le,h.ne]
    · simp [f,h]
    · simp [f,h,not_lt.mpr h.le,Ne.symm h.ne,gsymm p q]
  simp_rw [he,sum_add_distrib]
  rw [show (∑ p ∈ S, ∑ q ∈ S, f q p) = ∑ p ∈ S, ∑ q ∈ S, f p q by rw [sum_comm],
    ← two_mul,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [mul_sum,sum_filter]
  apply sum_congr rfl
  intro q _
  unfold f
  split <;> simp

theorem main_price_lt :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℕ → ℝ,
      (∀ p ∈ marks N (31/200) (25/128),
        0.15 ≤ t p ∧ t p ≤ Real.log p / Real.log N + 1/1000000) →
      0.23385 ≤ ∑ p ∈ marks N (31/200) (25/128),
        ∑ q ∈ (marks N (31/200) (25/128)).filter (p < ·),
          phiWeight p * phiWeight q * (2 * rate (0.59490 - t p - t q)) := by
  filter_upwards [main_price] with N hN t ht
  let f (p q:ℕ) := phiWeight p * phiWeight q * rate (0.59490 - t p - t q)
  have hs p q : f p q = f q p := by
    unfold f
    rw [show (0.59490:ℝ) - t p - t q = 0.59490 - t q - t p by ring, mul_comm (phiWeight p)]
  refine (hN t ht).trans_eq ((upper_triangle _ f hs).trans ?_)
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  unfold f
  ring

end
end BB.Main

end
