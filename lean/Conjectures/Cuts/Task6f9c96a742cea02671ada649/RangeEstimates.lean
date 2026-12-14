import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.LongSum
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Bins
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Packing

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on @wanyank Task0ad539d6 and @albertlong007 Task2ad0eab4 with the Astra grid lemmas.
Codex, 2026-12-12. Modified to handle nonintegral mesh densities and a uniform log allowance of 155. -/

section
/- Exact, common error allowance for the long-factor Abel sum.
   Including t=1, the remaining factors <=1000 are the 41-rough integers.
   We may use the whole set even when q removes one of its elements. -/
namespace GridGuard
open Finset

def survivors : Finset ℕ :=
  (range 1001).filter (fun t => 1 ≤ t ∧ Nat.Coprime t 304250263527210)

theorem survivor_bounds (t : ℕ) (ht : t ∈ survivors) : 1 ≤ t ∧ t ≤ 1000 := by
  simp only [survivors, mem_filter, mem_range] at ht
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem product_cert :
    1000^survivors.card * 500^155 ≤ (∏ t ∈ survivors, t) * 1359^155 := by
  decide +kernel

theorem e_low : (1359:ℝ)/500 ≤ Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem log_sum :
    (∑ t ∈ survivors, Real.log ((1000:ℝ)/t)) ≤ 155 := by
  have hpos (t : ℕ) (ht : t ∈ survivors) : 0 < (t:ℝ) := by
    exact_mod_cast (survivor_bounds t ht).1
  have hp : 0 < ∏ t ∈ survivors, (t:ℝ) := Finset.prod_pos hpos
  rw [← Real.log_prod (fun t ht => (div_pos (by norm_num) (hpos t ht)).ne')]
  apply Real.log_le_iff_le_exp (Finset.prod_pos (fun t ht => div_pos (by norm_num) (hpos t ht))) |>.mpr
  rw [Finset.prod_div_distrib, Finset.prod_const]
  refine le_trans (b := ((1359:ℝ)/500)^155) ?_ ?_
  · rw [div_pow, div_le_div_iff₀ hp (by positivity), mul_comm ((1359:ℝ)^155)]
    rw [← Nat.cast_prod]
    exact_mod_cast product_cert
  · have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1359/500) e_low 155
    rw [← Real.exp_nat_mul] at h
    simpa only [Nat.cast_ofNat, mul_one] using h

theorem endpoint_log {x : ℝ} (h : 0 < x) (hx : x ≤ 10^12) :
    Real.log x ≤ 691 / 25 := by
  have cert : (10:ℕ)^300 * 500^691 ≤ 1359^691 := by decide +kernel
  have hc : (10:ℝ)^300 ≤ (1359/500 : ℝ)^691 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast cert
  have h₀ := hc.trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1359/500) e_low 691)
  rw [← Real.exp_nat_mul, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow] at h₀
  have ht := Real.log_le_log h hx
  rw [Real.log_pow] at ht
  norm_num at h₀ ht
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem abel_allowance (S : Finset ℕ) (sub : S ⊆ survivors)
    {x : ℝ} (h : 0 < x) (hx : x ≤ 10^12) :
    (∑ t ∈ S, (Real.log x + Real.log (x / (t * (10:ℝ)^9)))) ≤
      155 + (691:ℝ)/25 * S.card := by
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_comm, mul_comm (S.card : ℝ)]
  apply add_le_add _ (mul_le_mul_of_nonneg_right (endpoint_log h hx) (by positivity))
  refine le_trans (b := ∑ t ∈ S, Real.log ((1000:ℝ)/t)) ?_ ?_
  · refine sum_le_sum fun t ht => ?_
    have ht' : 0 < (t:ℝ) := by exact_mod_cast (survivor_bounds t (sub ht)).1
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) ht']
    nlinarith [mul_le_mul_of_nonneg_right hx ht'.le]
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg sub ?_) log_sum
    intro t ht _
    have ht' : 0 < (t:ℝ) := by exact_mod_cast (survivor_bounds t ht).1
    exact Real.log_nonneg ((one_le_div ht').mpr (by exact_mod_cast (survivor_bounds t ht).2))

end GridGuard
end
section
/- Adapted from @wanyank's logarithmic boxes and the project's Astra.Burst
   floorCollapse. This version permits a nonintegral target resolution R/d.
   The endpoint inequalities use a single physical variable in both terms. -/
namespace GridGuard

theorem stride (R d : ℕ) (t : ℝ) (hd : 0 < d) (ht : 0 ≤ t) :
    ⌊(R:ℝ)*t⌋₊ / d = ⌊((R:ℝ)/d)*t⌋₊ := by
  have pd : 0 < (d:ℝ) := by exact_mod_cast hd
  have h₁ : 0 ≤ (R:ℝ)*t := by positivity
  have h₂ : 0 ≤ (R:ℝ)/d*t := by positivity
  have aux (k : ℕ) : k ≤ ⌊(R:ℝ)*t⌋₊ / d ↔ k ≤ ⌊((R:ℝ)/d)*t⌋₊ := by
    rw [Nat.le_div_iff_mul_le hd, Nat.le_floor_iff h₁, Nat.le_floor_iff h₂,
        div_mul_eq_mul_div, le_div_iff₀ pd, Nat.cast_mul]
  exact le_antisymm ((aux _).mp le_rfl) ((aux _).mpr le_rfl)

theorem log_stride (d n : ℕ) (hd : 0 < d) (hn : 1 ≤ n) :
    ⌊(4194304:ℝ)*Real.log n⌋₊ / d = ⌊((4194304:ℝ)/d)*Real.log n⌋₊ := by
  simpa using stride 4194304 d (Real.log n) hd (Real.log_nonneg (by exact_mod_cast hn))

theorem joint_lower (a b x y t : ℝ) (l : x ≤ t) (u : t ≤ y) :
    a*x - b*y + (y-x)*min b a ≤ a*t - b*t := by
  rcases le_total b a with h | h
  · rw [min_eq_left h]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr l)]
  · rw [min_eq_right h]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr u)]

theorem joint_upper (a b x y t : ℝ) (l : x ≤ t) (u : t ≤ y) :
    b*x - a*y + (y-x)*min b a ≤ b*t - a*t := by
  rw [min_comm]
  exact joint_lower b a x y t l u

theorem envelope (x t y lo hi s₁ s₂ c₁ c₂ r b : ℝ)
    (l : x ≤ t) (u : t ≤ y)
    (left : lo + s₁*x - b*y + (y-x)*min b s₁ + c₁ + r ≥ 0)
    (right : b*x - s₂*y + (y-x)*min b s₂ - c₂ - hi + r ≥ 0)
    (v : ℝ) (vl : lo + s₁*t + c₁ ≤ v) (vu : v ≤ hi + s₂*t + c₂) :
    |v - b*t| ≤ r := by
  rw [abs_le]
  constructor
  · linarith only [vl, left, joint_lower s₁ b x y t l u]
  · linarith only [vu, right, joint_upper s₂ b x y t l u]

end GridGuard
end
/-
Apache License 2.0. Original endpoint Abel and budget proofs by @albertlong007,
Task2ad0eab4, commit 0ef14717, using the wheel construction by @wanyank.
Modified 2026-12-11 by Codex. The slope for nonunit divisors is zero;
the same theorem now treats primes dividing or coprime to the wheel.
The zero contribution of a nonunit follows the Core4347 observation of window two.
-/

section
namespace Goldbach.PrimePilot.Abel
open Finset PrimePowerAP PrimePowerAP.LogShort PrimePowerAP.Long PrimePowerAP.WheelCertificate
open scoped ArithmeticFunction.Moebius
noncomputable section
/-- Partial summation with the actual counting function at both endpoints. -/
theorem abel_with_counts (c : ℕ → ℝ) {b u ρ E L : ℝ} (hb : 0 < b) (hu : b ≤ u)
    (h : ∀ t ∈ Set.Icc b u, |LogAbel.count c t - ρ*t| ≤ E) :
    |(∑ k ∈ Ioc ⌊b⌋₊ ⌊u⌋₊, (L+Real.log k)*c k) -
      ((L+Real.log u)*LogAbel.count c u - (L+Real.log b)*LogAbel.count c b - ρ*(u-b))| ≤
      E*Real.log (u/b) := by
  have v := LogAbel.weighted c (L := -Real.log u) hb hu (by linarith) h
  have hbu : ⌊b⌋₊ ≤ ⌊u⌋₊ := Nat.floor_mono hu
  have add : LogAbel.count c b + ∑ k ∈ Ioc ⌊b⌋₊ ⌊u⌋₊, c k = LogAbel.count c u := by
    unfold LogAbel.count
    rw [← sum_union]
    · congr 1
      ext k
      simp only [mem_union, mem_Icc, mem_Ioc]
      omega
    · apply disjoint_left.mpr
      intro k hk hk'
      exact (not_lt_of_ge (mem_Icc.mp hk).2) (mem_Ioc.mp hk').1
  have split : (∑ k ∈ Ioc ⌊b⌋₊ ⌊u⌋₊, (L+Real.log k)*c k) =
      (L+Real.log u)*(∑ k ∈ Ioc ⌊b⌋₊ ⌊u⌋₊, c k) +
        ∑ k ∈ Ioc ⌊b⌋₊ ⌊u⌋₊, (-Real.log u+Real.log k)*c k := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [split, show (∑ k ∈ Ioc ⌊b⌋₊ ⌊u⌋₊, c k) = LogAbel.count c u-LogAbel.count c b by linarith only [add]]
  simpa only [neg_add_cancel, zero_mul, zero_add] using
    (show _ from (by convert v using 2 <;> ring))

def roughHit (q a d m : ℕ) : ℝ :=
  if m.Coprime wheel ∧ Nat.mod (d*m) q = a then 1 else 0

def countedTerm (q a B x d : ℕ) (ρ : ℝ) : ℝ :=
  Real.log x * LogAbel.count (roughHit q a d) ((x:ℝ)/d) -
    Real.log ((d:ℝ)*B) * LogAbel.count (roughHit q a d) B - ρ*((x:ℝ)/d-B)

theorem count_hit {q d a r : ℕ} (hr : r < q) (hd : d.Coprime q)
    (hmod : Nat.mod (d*r) q = a) (t : ℝ) :
    LogAbel.count (roughHit q a d) t = (Density.count q wheel r t : ℝ) := by
  have modiff (m : ℕ) : Nat.mod (d*m) q = a ↔ Nat.mod m q = r := by
    rw [← hmod]
    change (d*m) % q = (d*r) % q ↔ m % q = r
    have h : (d*m ≡ d*r [MOD q]) ↔ (m ≡ r [MOD q]) :=
      ⟨Nat.ModEq.cancel_left_of_coprime hd.symm, fun h => h.mul_left d⟩
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hr] using h
  unfold LogAbel.count roughHit Density.count Density.points
  rw [Finset.sum_boole]
  congr 2
  ext m
  simp only [mem_filter, mem_Icc, modiff]
  rcases m with _ | m
  · simp [wheel]
  · omega

namespace SourceAbelEndpointsDetails
end SourceAbelEndpointsDetails
open SourceAbelEndpointsDetails

private theorem SourceAbelEndpointsDetails.count_residue {q d a : ℕ} (hq : 0 < q) (ha : a < q) (hc : a.Coprime q)
    (hd : d.Coprime q) : ∃ r < q, r.Coprime q ∧
      ∀ t, LogAbel.count (roughHit q a d) t = (Density.count q wheel r t : ℝ) := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let u := (ZMod.unitOfCoprime d hd)⁻¹ * ZMod.unitOfCoprime a hc
  let r := (u : ZMod q).val
  have hr : r < q := ZMod.val_lt _
  have hmod : Nat.mod (d*r) q = a := by
    change (d*r) % q = a
    rw [← ZMod.val_natCast, Nat.cast_mul]
    change ((d : ZMod q) * ((u : ZMod q).val : ZMod q)).val = a
    rw [ZMod.natCast_zmod_val]
    have he : (d:ZMod q)*(u:ZMod q) = (a:ZMod q) := by
      rw [← ZMod.coe_unitOfCoprime d hd, ← ZMod.coe_unitOfCoprime a hc, ← Units.val_mul]
      simp [u]
    rw [he, ZMod.val_natCast_of_lt ha]
  exact ⟨r,hr,ZMod.val_coe_unit_coprime u,count_hit hr hd hmod⟩
/-- Bound a logarithm sum after evaluating its two endpoint counts exactly. -/
theorem unit_row {q a B x d : ℕ} {ρ E : ℝ} (hq : 0 < q) (unit : d.Coprime q)
    (ha : a < q) (hc : a.Coprime q) (den : Density.ErrorBound q wheel ρ E)
    (bp : 0 < B) (hd : d ∈ divs B x) :
    |(∑ m ∈ mults q B x d a, Real.log (d*m:ℕ)) - countedTerm q a B x d ρ| ≤
      E*Real.log (((x:ℝ)/d)/B) := by
  obtain ⟨hI,hcw⟩ := mem_filter.mp hd
  obtain ⟨dp,dt⟩ := mem_Icc.mp hI
  have dr : (0:ℝ) < d := by exact_mod_cast dp
  have br : (0:ℝ) < B := by exact_mod_cast bp
  have bound : (B:ℝ) ≤ (x:ℝ)/d := by
    apply (le_div_iff₀ dr).mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le bp).mp dt : B*d ≤ x)
  obtain ⟨r,hr,hrc,he⟩ := count_residue hq ha hc unit
  have h := abel_with_counts (roughHit q a d) (ρ := ρ) (E := E) (L := Real.log d) br bound
    (fun t ht => by rw [he]; exact den r hr hrc t (br.le.trans ht.1))
  have hx : (0:ℝ) < x := (div_pos_iff_of_pos_right dr).mp (br.trans_le bound)
  rw [show Real.log d+Real.log ((x:ℝ)/d) = Real.log x by rw [Real.log_div hx.ne' dr.ne']; ring,
    ← Real.log_mul dr.ne' br.ne', Nat.floor_natCast, Nat.floor_div_natCast, Nat.floor_natCast] at h
  convert h using 2
  apply congrArg (fun z : ℝ => z - countedTerm q a B x d ρ)
  rw [mults, sum_filter]
  apply sum_congr rfl
  intro m hm
  have hmp : 0 < m := bp.trans (mem_Ioc.mp hm).1
  have mp : (0:ℝ) < m := by exact_mod_cast hmp
  rw [Nat.cast_mul, Real.log_mul dr.ne' mp.ne']
  by_cases hit : m.Coprime wheel ∧ Nat.mod (d*m) q = a
  · rw [ite_eq_left hit, roughHit, ite_eq_left hit, mul_one]
  · rw [ite_eq_right hit, roughHit, ite_eq_right hit, mul_zero]

def correctedTerm (q a B x d : ℕ) (ρ : ℝ) : ℝ :=
  if d.Coprime q then countedTerm q a B x d ρ else 0

theorem nonunit_empty {q B x d a : ℕ} (hc : a.Coprime q) (bad : ¬d.Coprime q) :
    mults q B x d a = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro m hm
  obtain ⟨_, _, hmod⟩ := mem_filter.mp hm
  have unit : (d*m).Coprime q := by
    change Nat.gcd (d*m) q = 1
    calc
      Nat.gcd (d*m) q = Nat.gcd (Nat.mod (d*m) q) q := (Nat.gcd_comm _ _).trans (Nat.gcd_rec q _)
      _ = 1 := by rw [hmod]; exact hc
  exact bad (Nat.coprime_mul_iff_left.mp unit).1

theorem counted_row {q a B x d : ℕ} {ρ E : ℝ} (hq : 0 < q) (he : 0 ≤ E)
    (ha : a < q) (hc : a.Coprime q) (den : Density.ErrorBound q wheel ρ E)
    (bp : 0 < B) (hd : d ∈ divs B x) :
    |(∑ m ∈ mults q B x d a, Real.log (d*m:ℕ)) - correctedTerm q a B x d ρ| ≤
      E*Real.log (((x:ℝ)/d)/B) := by
  by_cases unit : d.Coprime q
  · simpa only [correctedTerm, if_pos unit] using unit_row hq unit ha hc den bp hd
  · rw [correctedTerm, if_neg unit, nonunit_empty hc unit, Finset.sum_empty, sub_zero, abs_zero]
    obtain ⟨hdI, _⟩ := mem_filter.mp hd
    obtain ⟨hdp, hdx⟩ := mem_Icc.mp hdI
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hdp
    have hbpos : (0 : ℝ) < B := by exact_mod_cast bp
    have bd : (B:ℝ) ≤ (x:ℝ)/d := by
      apply (le_div_iff₀ hdpos).mpr
      exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le bp).mp hdx : B*d ≤ x)
    exact mul_nonneg he (Real.log_nonneg ((le_div_iff₀ hbpos).2 (by simpa using bd)))

def longCenter (q a B x : ℕ) (ρ : ℝ) : ℝ :=
  ∑ d ∈ divs B x, (μ d : ℝ)*correctedTerm q a B x d ρ

def logBudget (B x : ℕ) : ℝ :=
  ∑ d ∈ nonzeroDivs B x, Real.log (((x:ℝ)/d)/B)

theorem long_error {q a B x : ℕ} {ρ E : ℝ} (hq : 0 < q) (he : 0 ≤ E)
    (ha : a < q) (hc : a.Coprime q) (den : Density.ErrorBound q wheel ρ E) (bp : 0 < B) :
    |(∑ n ∈ (range (x+1)).filter (fun n => Nat.mod n q = a), long B n) -
      longCenter q a B x ρ| ≤ E*logBudget B x := by
  rw [sum_eq q B a x bp, longCenter, ← sum_sub_distrib, logBudget, mul_sum]
  calc
    _ ≤ ∑ d ∈ divs B x, |(μ d : ℝ)*(∑ m ∈ mults q B x d a, Real.log (d*m:ℕ)) -
        (μ d : ℝ)*correctedTerm q a B x d ρ| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ divs B x, if μ d ≠ 0 then E*Real.log (((x:ℝ)/d)/B) else 0 := by
      apply sum_le_sum
      intro d hd
      by_cases hz : μ d = 0
      · simp [hz]
      · rw [ite_eq_left hz, ← mul_sub, abs_mul]
        have one : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
        exact (mul_le_of_le_one_left (abs_nonneg _) one).trans (counted_row hq he ha hc den bp hd)
    _ = _ := by rw [← sum_filter]; rfl


theorem logBudget155 {x : ℕ} (hx : 0 < x) (hu : x ≤ 10^12) :
    logBudget (10^9) x ≤ 155 := by
  have sub : nonzeroDivs (10^9) x ⊆ GridGuard.survivors := by
    intro d hd
    obtain ⟨hI,hc⟩ := mem_filter.mp (mem_filter.mp hd).1
    obtain ⟨hl,ht⟩ := mem_Icc.mp hI
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hl,Nat.Coprime.of_dvd_right (by decide : 304250263527210 ∣ wheel) hc⟩
  have cost (d : ℕ) (hd : d ∈ GridGuard.survivors) :
      Real.log (((x:ℝ)/d)/(10^9:ℕ)) ≤ Real.log ((1000:ℝ) / d) := by
    have dr : (0:ℝ) < d := by exact_mod_cast (GridGuard.survivor_bounds d hd).1
    have xr : (x:ℝ) ≤ 10^12 := by exact_mod_cast hu
    apply Real.log_le_log (by positivity)
    push_cast
    field_simp
    norm_num at xr ⊢
    linarith
  calc
    logBudget (10^9) x ≤ ∑ d ∈ nonzeroDivs (10^9) x, Real.log ((1000:ℝ) / d) :=
      sum_le_sum fun d hd => cost d (sub hd)
    _ ≤ ∑ d ∈ GridGuard.survivors, Real.log ((1000:ℝ)/d) := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro d hd _
      have dr : (0:ℝ) < d := by exact_mod_cast (GridGuard.survivor_bounds d hd).1
      exact Real.log_nonneg ((one_le_div dr).mpr (by exact_mod_cast (GridGuard.survivor_bounds d hd).2))
    _ ≤ 155 := GridGuard.log_sum

end
end Goldbach.PrimePilot.Abel
end

noncomputable section
namespace Goldbach.PrimePilot.Stride
open PrimePowerAP Finset PrimePowerAP.AtomTuples
open PrimePowerAP.BinTransfer (count weighted_counts)
namespace Bins
noncomputable section
def binGood (R : {r : ℝ // 0 < r}) (B : ℕ) (bin : ℕ → ℕ) : Prop :=
  ∀ a : Atom B, ((bin (value a):ℝ))/R.val ≤ Real.log (value a) ∧
    Real.log (value a) ≤ ((bin (value a):ℝ)+1)/R.val

def lowWeight (R : {r : ℝ // 0 < r}) (_k i : ℕ) : ℝ := (i:ℝ)/R.val
def highWeight (R : {r : ℝ // 0 < r}) (k i : ℕ) : ℝ := ((i:ℝ)+k)/R.val

theorem log_bounds {R : {r : ℝ // 0 < r}} {B : ℕ} {bin : ℕ → ℕ} (good : binGood R B bin) {k : ℕ} (t : Tuple B k) :
    lowWeight R k (index bin t) ≤ Real.log (product t) ∧
      Real.log (product t) ≤ highWeight R k (index bin t) := by
  have hlog : Real.log (product t) = ∑ i, Real.log (value (t i)) := by
    simp only [product, Nat.cast_prod]
    rw [Real.log_prod (fun j _ ↦ Nat.cast_ne_zero.mpr (value_pos (t j)).ne')]
  have lo := Finset.sum_le_sum (s:=univ) (fun i _ ↦ (good (t i)).1)
  have hi := Finset.sum_le_sum (s:=univ) (fun i _ ↦ (good (t i)).2)
  simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at lo hi
  rw [hlog]
  simp only [lowWeight,highWeight,index,Nat.cast_sum]
  constructor <;> first | simpa using lo | simpa using hi

private theorem product_pos {B k : ℕ} (t : Tuple B k) : 0 < product t :=
  Finset.prod_pos fun i _ ↦ value_pos (t i)

theorem weighted_power_bounds {R : {r : ℝ // 0 < r}} {q B k c x j : ℕ} (hB : 1 ≤ B) (hx : 0 < x)
    {bin : ℕ → ℕ} (good : binGood R B bin)
    (lo : (j:ℝ)/R.val ≤ Real.log x) (hi : Real.log x < ((j:ℝ)+1)/R.val) :
    let mass := ∑ n ∈ (range (x+1)).filter (fun n ↦ (Nat.mod n q)=(Nat.mod c q)),
      Real.log n * (LogShort.atoms B^k) n
    (∑ i ∈ (range (j+1)).filter (fun i ↦ i+k≤ j), lowWeight R k i * (count q B bin k c i : ℝ)) ≤ mass ∧
    mass ≤ ∑ i ∈ range (j+1), highWeight R k i * (count q B bin k c i : ℝ) := by
  classical
  dsimp only
  rw [weighted_power_as_tuples q B k x c hB, weighted_counts, weighted_counts]
  have hs : 0 < R.val := R.2
  have transfer (t : Tuple B k) : (index bin t+k≤ j → product t≤ x) ∧
      (product t≤ x → index bin t≤ j) := by
    have hh := log_bounds good t
    have hp : (0:ℝ) < product t := by exact_mod_cast product_pos t
    have hx' : (0:ℝ)< x := by exact_mod_cast hx
    constructor
    · intro H
      have hr : (index bin t:ℝ)+k ≤ j := by exact_mod_cast H
      have HL : Real.log (product t) ≤ Real.log x := by
        exact hh.2.trans ((div_le_div_of_nonneg_right hr hs.le).trans lo)
      exact_mod_cast (Real.log_le_log_iff hp hx').1 HL
    · intro H
      have HL := Real.log_le_log hp (show (product t:ℝ) ≤ x by exact_mod_cast H)
      by_contra! HH
      have hr : (j:ℝ)+1 ≤ index bin t := by exact_mod_cast (show j+1 ≤ index bin t by omega)
      exact (not_lt_of_ge ((div_le_div_of_nonneg_right hr hs.le).trans (hh.1.trans HL))) hi
  constructor <;> apply Finset.sum_le_sum <;> intro t _
  · simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    by_cases H : index bin t+k≤ j ∧ (Nat.mod (product t) q)=(Nat.mod c q)
    · simp [H.1,H.2, show index bin t ≤ j by omega, (transfer t).1 H.1, (log_bounds good t).1]
    · split_ifs <;> first | omega | exact Real.log_nonneg (by exact_mod_cast product_pos t) | simp_all
  · simp only [Finset.mem_range,Nat.lt_succ_iff]
    split_ifs with h h' h'
    · exact (log_bounds good t).2
    · exact (h' ⟨(transfer t).2 h.1,h.2⟩).elim
    · unfold highWeight; positivity
    · rfl

end

end Bins

namespace ShortMass
open Bins Finset
noncomputable section

def lo (R : {r : ℝ // 0 < r}) (q B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℝ :=
  ∑ i ∈ (range (j+1)).filter (fun i ↦ i+k ≤ j),
    lowWeight R k i * (count q B bin k c i : ℝ)

def hi (R : {r : ℝ // 0 < r}) (q B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℝ :=
  ∑ i ∈ range (j+1), highWeight R k i * (count q B bin k c i : ℝ)

def shortWeight (m : ℕ) : ℝ := (-1:ℝ)^m / (m+1:ℝ)

def bound (R : {r : ℝ // 0 < r}) (upper : Bool) (q B : ℕ) (bin : ℕ → ℕ) (c j : ℕ) : ℝ :=
  ∑ m ∈ range LogShort.terms, shortWeight m *
    (if upper = decide (0 ≤ shortWeight m) then hi R q B bin (m+1) c j else lo R q B bin (m+1) c j)

theorem short_mass_bounds {R : {r : ℝ // 0 < r}} {q B c x j : ℕ} (hB : 1 ≤ B) (hx : 0 < x) {bin : ℕ → ℕ}
    (good : binGood R B bin)
    (jl : (j:ℝ)/R.val ≤ Real.log x) (jh : Real.log x < ((j:ℝ)+1)/R.val) :
    let mass := ∑ n ∈ (range (x+1)).filter (fun n ↦ (Nat.mod n q)=(Nat.mod c q)), ∑ m ∈ range LogShort.terms,
      (-1:ℝ)^m/((m:ℝ)+1) * Real.log n * (LogShort.atoms B^(m+1)) n
    bound R false q B bin c j ≤ mass ∧ mass ≤ bound R true q B bin c j := by
  dsimp only
  let f := (range (x+1)).filter (fun n ↦ (Nat.mod n q)=(Nat.mod c q))
  let v := fun m ↦ ∑ n ∈ f, Real.log n * (LogShort.atoms B^(m+1)) n
  let sm := fun n : ℕ ↦ ∑ m ∈ range LogShort.terms,
    (-1:ℝ)^m/((m:ℝ)+1) * Real.log n * (LogShort.atoms B^(m+1)) n
  have eq : (∑ n ∈ f, sm n) = ∑ m ∈ range LogShort.terms, shortWeight m * v m := by
    simp only [sm, shortWeight, v, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  change bound R false q B bin c j ≤ (∑ n ∈ f, sm n) ∧
    (∑ n ∈ f, sm n) ≤ bound R true q B bin c j
  rw [eq]
  have H (m : ℕ) (_hm : m ∈ range LogShort.terms) :
      lo R q B bin (m+1) c j ≤ v m ∧ v m ≤ hi R q B bin (m+1) c j :=
    weighted_power_bounds (q:=q) (c:=c) hB hx good jl jh
  constructor <;> apply Finset.sum_le_sum <;> intro m hm
  · by_cases h : 0 ≤ shortWeight m
    · simpa [h] using mul_le_mul_of_nonneg_left (H m hm).1 h
    · simpa [h] using mul_le_mul_of_nonpos_left (H m hm).2 (le_of_not_ge h)
  · by_cases h : 0 ≤ shortWeight m
    · simpa [h] using mul_le_mul_of_nonneg_left (H m hm).2 h
    · simpa [h] using mul_le_mul_of_nonpos_left (H m hm).1 (le_of_not_ge h)

end

end ShortMass

namespace Bins

def logBin (R : {r : ℝ // 0 < r}) (n : ℕ) : ℕ := ⌊R.val * Real.log (n : ℝ)⌋₊

theorem logBin_bounds (R : {r : ℝ // 0 < r}) {n : ℕ} (hn : 0 < n) :
    (logBin R n : ℝ) / R.val ≤ Real.log n ∧
      Real.log n < ((logBin R n : ℝ) + 1) / R.val := by
  have hr : 0 < R.val := R.2
  have hz := mul_nonneg hr.le (Real.log_nonneg (by exact_mod_cast hn : 1 ≤ (n : ℝ)))
  unfold logBin
  rw [div_le_iff₀ hr, lt_div_iff₀ hr, mul_comm (Real.log _)]
  exact ⟨Nat.floor_le hz, Nat.lt_floor_add_one _⟩

theorem logBin_good (R : {r : ℝ // 0 < r}) (B : ℕ) : binGood R B (logBin R) := by
  intro a
  obtain ⟨h₁, h₂⟩ := logBin_bounds R (AtomTuples.value_pos a)
  exact ⟨h₁, h₂.le⟩

end Bins
end Goldbach.PrimePilot.Stride
end
/-
Apache License 2.0. Original mass comparison by @albertlong007, using the wheel algebra by @wanyank.
Modified 2026-12-11 by Codex to use the corrected prime-modulus long center and arbitrary positive rates.
-/

namespace Goldbach.PrimePilot.Abel
open Finset PrimePowerAP PrimePowerAP.LogShort PrimePowerAP.Long PrimePowerAP.WheelCertificate

noncomputable def psi (q a x : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (x+1) with Nat.mod k q = Nat.mod a q, ArithmeticFunction.vonMangoldt k

theorem psi_from_budget {R : {r : ℝ // 0 < r}} {q a x j : ℕ} {ρ E t : ℝ}
    (hq : 0 < q) (ha : a < q) (hc : a.Coprime q)
    (den : Density.ErrorBound q wheel ρ E) (he : 0 ≤ E) (hx : 0 < x) (hu : x ≤ 10^12)
    (ht : logBudget (10^9) x ≤ t) {bin : ℕ → ℕ} (good : Stride.Bins.binGood R (10^9) bin)
    (jl : (j:ℝ)/R.val ≤ Real.log x) (jh : Real.log x < ((j:ℝ)+1)/R.val) :
    Stride.ShortMass.bound R false q (10^9) bin a j + longCenter q a (10^9) x ρ - E*t
      ≤ psi q a x ∧
      psi q a x ≤ Stride.ShortMass.bound R true q (10^9) bin a j +
        longCenter q a (10^9) x ρ + E*t + 13*Real.log x := by
  let f := (range (x+1)).filter (fun n => Nat.mod n q = a)
  have hb := Stride.ShortMass.short_mass_bounds (q:=q) (c:=a) (by decide : 1 ≤ 10^9) hx good jl jh
  have hm := full_mass_bounds (10^9) q a x (by decide) hx
    (hu.trans_lt (by decide)) (hu.trans_lt (by decide))
  have sum_id : mass (10^9) q a x =
      (∑ n ∈ f, short (10^9) n)+(∑ n ∈ f, long (10^9) n) := by
    unfold mass f
    rw [mod_of_lt ha, sum_add_distrib]
  change mass (10^9) q a x ≤ psi q a x ∧ psi q a x ≤ mass (10^9) q a x + _ at hm
  rw [sum_id] at hm
  rw [mod_of_lt ha] at hb
  change Stride.ShortMass.bound R false q (10^9) bin a j ≤ ∑ n ∈ f, short (10^9) n ∧
    (∑ n ∈ f, short (10^9) n) ≤ Stride.ShortMass.bound R true q (10^9) bin a j at hb
  have lu := (long_error hq he ha hc den (by decide : 0 < 10^9) (x:=x)).trans
    (mul_le_mul_of_nonneg_left ht he)
  change |(∑ n ∈ f, long (10^9) n) - longCenter q a (10^9) x ρ| ≤ E*t at lu
  obtain ⟨hlo,hhi⟩ := abs_le.mp lu
  exact ⟨by linarith only [hm.1,hb.1,hlo],by linarith only [hm.2,hb.2,hhi]⟩


end Goldbach.PrimePilot.Abel
end

section
/- Apache License 2.0. Based on @wanyank and the Astra prime work.
Codex, 2026-12-12. Modified to track separate upper and lower errors along residue permutations. -/

/-
Apache License 2.0. Original periodic-count proofs by @wanyank, Task0ad539d6, be18a54a.
Modified 2026-12-11 by Codex for the prime-modulus pilot.
The unit-class wheel transfer also follows the idea in window two Core4347.
-/

namespace Goldbach.PrimePilot
open Finset PrimePowerAP PrimePowerAP.Density PrimePowerAP.WordOps PrimePowerAP.Period PrimePowerAP.Rank
theorem count_translate {q V a s : ℕ} (hq : 1 < q) (ha : a < q) (hc : a.Coprime q)
    (hqv : q.Coprime V) (hs : q*(s+1) ≡ a [MOD V]) (n : ℕ) :
    count q (q*V) a n + prefixCount V s = prefixCount V (s+Rank.rank0 q a n) := by
  have hq0 : 0 < q := by omega
  have ap : 0 < a := by
    by_contra! h
    have e : a=0 := by omega
    subst a
    have : q=1 := by simpa using hc
    omega
  have rem (i : ℕ) : Nat.mod (q*i+a) q = a := (Nat.mul_add_mod _ _ _).trans (mod_of_lt ha)
  have cop (i : ℕ) : (q*i+a).Coprime (q*V) ↔ (s+i+1).Coprime V := by
    have he : q*i+a ≡ q*(s+i+1) [MOD V] := by
      rw [show q*(s+i+1) = q*i + q*(s+1) by ring]
      exact hs.symm.add_left _
    have hq' : (q*i+a).Coprime q := by
      change Nat.gcd (q*i+a) q = 1
      have red : Nat.gcd (q*i+a) q = Nat.gcd (Nat.mod (q*i+a) q) q :=
        (Nat.gcd_comm _ _).trans (Nat.gcd_rec q _)
      rw [red,rem]
      exact hc
    have hV : (q*i+a).Coprime V ↔ (q*(s+i+1)).Coprime V := by simp only [Nat.Coprime,he.gcd_eq]
    rw [Nat.coprime_mul_iff_right,and_iff_right hq',hV,Nat.coprime_mul_iff_left,and_iff_right hqv]
  let N := Rank.rank0 q a n
  let T := (range N).filter fun i => (s+i+1).Coprime V
  have card : T.card = count q (q*V) a n := by
    change T.card = ((Icc 1 ⌊(n:ℝ)⌋₊).filter _).card
    rw [Nat.floor_natCast]
    apply card_bij (fun i _ => q*i+a)
    · intro i hi
      obtain ⟨ri,ci⟩ := mem_filter.mp hi
      have h := mem_range.mp ri
      have le := (Nat.le_div_iff_mul_le hq0).mp (show i+1 ≤ (n+q-a)/q from h)
      rw [Nat.succ_mul,Nat.mul_comm i q] at le
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(cop i).2 ci,rem i⟩
    · intro i _ j _ he
      exact Nat.eq_of_mul_eq_mul_left hq0 (Nat.add_right_cancel he)
    · intro m hm
      obtain ⟨⟨_,le⟩,cm,rm⟩ := (by simpa only [mem_filter,mem_Icc] using hm :
        (1 ≤ m ∧ m ≤ n) ∧ m.Coprime (q*V) ∧ Nat.mod m q = a)
      have em : q*(m/q)+a=m := by
        have eqn : q*(m/q)+Nat.mod m q=m := Nat.div_add_mod m q
        rwa [rm] at eqn
      have hc' : (q*(m/q)+a).Coprime (q*V) := by rw [em]; exact cm
      refine ⟨m/q,mem_filter.mpr ⟨mem_range.mpr ?_,(cop _).1 hc'⟩,em⟩
      change m/q+1 ≤ (n+q-a)/q
      apply (Nat.le_div_iff_mul_le hq0).2
      rw [Nat.succ_mul,Nat.mul_comm (m/q) q]
      omega
  rw [← card,Nat.add_comm]
  simp only [prefixCount,total,sum_range_add,T,card_filter,flag,N]

private theorem scaled_bound {Q V p e s N a C cs cu t A B : ℝ}
    (hQ : 0 < Q) (hV : 0 < V) (hp : 0 ≤ p) (hc : C+cs=cu)
    (hl : p*(s+N) ≤ V*cu+A) (hu : V*cu ≤ p*(s+N)+B)
    (ltime : Q*N-t ≤ Q-a) (utime : t-Q*N ≤ a)
    (lshift : Q*(V*cs+A)+p*a ≤ e+Q*p*s)
    (ushift : Q*(B+p*s)+p*(Q-a) ≤ e+Q*V*cs) :
    |C-(p/(Q*V))*t| ≤ e/(Q*V) := by
  have eqn : C-(p/(Q*V))*t = ((Q*V)*C-p*t)/(Q*V) := by field_simp <;> ring
  rw [eqn,abs_div,abs_of_pos (mul_pos hQ hV)]
  apply div_le_div_of_nonneg_right _ (mul_pos hQ hV).le
  have he := congrArg (fun x : ℝ => Q*V*x) hc
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hQ.le,mul_le_mul_of_nonneg_left utime hp,lshift,he]
  · linarith only [mul_le_mul_of_nonneg_left hu hQ.le,mul_le_mul_of_nonneg_left ltime hp,ushift,he]

def OriginOK (q V ph A B e a s : ℕ) : Prop :=
  q*(V*prefixCount V s+A)+ph*a ≤ e+q*ph*s ∧
  q*(B+ph*s)+ph*(q-a) ≤ e+q*V*prefixCount V s

theorem base_of_bounds {q V ph A B e : ℕ} (hq : 1<q) (hv : 0<V) (hqv : q.Coprime V)
    (bounds : Bounds V ph A B) (origins : ∀ a<q, a.Coprime q →
      ∃ s, (q*(s+1) ≡ a [MOD V]) ∧ OriginOK q V ph A B e a s) :
    ErrorBound q (q*V) ((ph : ℝ)/((q : ℝ)*V)) ((e : ℝ)/((q : ℝ)*V)) := by
  intro a ha hc t ht
  obtain ⟨s,comp,low,high⟩ := origins a ha hc
  let n := ⌊t⌋₊
  let N := Rank.rank0 q a n
  have qpos : 0<q := by omega
  have nlow : (n : ℝ) ≤ t := Nat.floor_le ht
  have nhigh : t ≤ (n : ℝ)+1 := (Nat.lt_floor_add_one t).le
  have rm : Nat.mod (n+q-a) q < q := Nat.mod_lt _ qpos
  have eqn : q*N + Nat.mod (n+q-a) q = n+q-a := Nat.div_add_mod _ _
  have lN : q*N+a ≤ n+q := by omega
  have uN : n+1 ≤ q*N+a := by omega
  have same : count q (q*V) a t = count q (q*V) a n := by
    unfold count points
    rw [Nat.floor_natCast]
  have card := count_translate hq ha hc hqv comp n
  rw [← same] at card
  have cardR : (count q (q*V) a t : ℝ) + prefixCount V s = prefixCount V (s+N) := by exact_mod_cast card
  have lNr : (q : ℝ)*N+a ≤ (n : ℝ)+q := by exact_mod_cast lN
  have uNr : (n : ℝ)+1 ≤ (q : ℝ)*N+a := by exact_mod_cast uN
  have vR : (0 : ℝ)<V := by exact_mod_cast hv
  apply scaled_bound (s:=(s:ℝ)) (N:=(N:ℝ)) (a:=(a:ℝ)) (A:=(A:ℝ)) (B:=(B:ℝ))
    (by exact_mod_cast qpos) vR (Nat.cast_nonneg _) cardR
  · exact_mod_cast bounds.lower (s+N)
  · exact_mod_cast bounds.upper (s+N)
  · linarith only [lNr,nlow]
  · linarith only [uNr,nhigh]
  · exact_mod_cast low
  · have qr : (q : ℝ)-a = ((q-a : ℕ) : ℝ) := (Nat.cast_sub ha.le).symm
    rw [qr]
    exact_mod_cast high
theorem prefix_rank {V : ℕ} (ev : 2 ∣ V) {f : ℕ → ℕ → ℕ}
    (hf : RankCorrect 2 V f) (n : ℕ) : prefixCount V n = f 1 n := by
  have hcnt := hf 1 (by decide) (by decide) n
  rw [← hcnt]
  let T := (range n).filter (fun i => (i+1).Coprime V)
  have ct : T.card = prefixCount V n := by simp only [T,card_filter,prefixCount,total,flag]
  rw [← ct]
  change T.card = ((Icc 1 ⌊(n:ℝ)⌋₊).filter _).card
  rw [Nat.floor_natCast]
  apply card_bij (fun i _ => i+1)
  · intro i hi
    obtain ⟨hi,cp⟩ := mem_filter.mp hi
    have il := mem_range.mp hi
    have odd : Odd (i+1) := Nat.coprime_two_right.mp (cp.coprime_dvd_right ev)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,cp,Nat.odd_iff.mp odd⟩
  · intro i _ j _ eqn
    omega
  · intro a ha
    obtain ⟨⟨lo,up⟩,cp,_⟩ := (by simpa only [mem_filter,mem_Icc] using ha :
      (1 ≤ a ∧ a ≤ n) ∧ a.Coprime V ∧ Nat.mod a 2 = 1)
    have eqn : a-1+1=a := by omega
    exact ⟨a-1,mem_filter.mpr ⟨mem_range.mpr (by omega),eqn ▸ cp⟩,eqn⟩

def phase (V z a : ℕ) := Nat.mod (a*z+V-1) V

def originCheck (q V ph A B e z : ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  (List.range q).all fun a => !decide (a.Coprime q) ||
    let s := phase V z a
    let c := f 1 s
    decide (Nat.mod (q*(s+1)) V = Nat.mod a V ∧
      q*(V*c+A)+ph*a ≤ e+q*ph*s ∧ q*(B+ph*s)+ph*(q-a) ≤ e+q*V*c)

theorem origins {q V ph A B e z : ℕ} {f : ℕ → ℕ → ℕ}
    (ev : 2 ∣ V) (hf : RankCorrect 2 V f) (ok : originCheck q V ph A B e z f = true) :
    ∀ a<q, a.Coprime q → ∃ s, (q*(s+1) ≡ a [MOD V]) ∧ OriginOK q V ph A B e a s := by
  intro a ha hc
  have check := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || decide _) = true at check
  obtain ⟨hz,low,up⟩ := of_decide_eq_true ((Bool.or_eq_true_iff.mp check).resolve_left (by simp [hc]))
  refine ⟨phase V z a,hz,?_⟩
  unfold OriginOK
  rw [prefix_rank ev hf]
  exact ⟨low,up⟩

theorem sameCount {q w a : ℕ} (hc : a.Coprime q)
    (small : w ∣ LogShort.wheel * q) (large : LogShort.wheel ∣ w^3) (t : ℝ) :
    count q LogShort.wheel a t = count q w a t := by
  apply congrArg Finset.card
  ext n
  simp only [points, mem_filter]
  have transport (hn : Nat.mod n q = a) : n.Coprime LogShort.wheel ↔ n.Coprime w := by
    have unit : n.Coprime q := by
      change Nat.gcd n q = 1
      calc
        Nat.gcd n q = Nat.gcd (Nat.mod n q) q := (Nat.gcd_comm _ _).trans (Nat.gcd_rec q _)
        _ = 1 := by rw [hn]; exact hc
    exact ⟨fun h => (h.mul_right unit).coprime_dvd_right small,
      fun h => (h.pow_right 3).coprime_dvd_right large⟩
  constructor
  · rintro ⟨hi, hp, hr⟩
    exact ⟨hi, (transport hr).mp hp, hr⟩
  · rintro ⟨hi, hp, hr⟩
    exact ⟨hi, (transport hr).mpr hp, hr⟩

theorem transportBound {q w : ℕ} {ρ E : ℝ} (h : ErrorBound q w ρ E)
    (small : w ∣ LogShort.wheel*q) (large : LogShort.wheel ∣ w^3) :
    ErrorBound q LogShort.wheel ρ E := by
  intro a ha hc t ht
  rw [sameCount hc small large]
  exact h a ha hc t ht

end Goldbach.PrimePilot
/-
Apache License 2.0. The periodic translation is adapted from @wanyank, Task0ad539d6.
Modified 2026-12-11 by Codex. Signed bounds follow each residue through the sieve,
so cancelling phase offsets do not consume the uniform error budget at every lift.
-/

namespace Goldbach.PrimePilot
open Finset PrimePowerAP PrimePowerAP.Density PrimePowerAP.Period PrimePowerAP.Rank

def Directed (q w : ℕ) (ρ : ℝ) (D : ℕ) (lower upper : ℕ → ℤ) : Prop :=
  ∀ a < q, a.Coprime q → ∀ t : ℝ, 0 ≤ t →
    (lower a : ℝ) ≤ D * ((count q w a t : ℝ)-ρ*t) ∧
    D * ((count q w a t : ℝ)-ρ*t) ≤ (upper a : ℝ)

def initialLower (q V ph A z : ℕ) (f : ℕ→ℕ→ℕ) (a : ℕ) : ℤ :=
  let s := phase V z a
  (q:ℤ)*((ph:ℤ)*s-(V:ℤ)*(f 1 s)-A)-(ph:ℤ)*a

def initialUpper (q V ph B z : ℕ) (f : ℕ→ℕ→ℕ) (a : ℕ) : ℤ :=
  let s := phase V z a
  (q:ℤ)*((ph:ℤ)*s-(V:ℤ)*(f 1 s)+B)+(ph:ℤ)*((q:ℤ)-a)

private theorem scale_bounds {Q V P e n a C cs cu t A B : ℝ}
    (hq : 0<Q) (hv : 0<V) (hp : 0≤P)
    (sum : C+cs=cu) (low : P*(e+n) ≤ V*cu+A) (high : V*cu ≤ P*(e+n)+B)
    (left : Q*n-t ≤ Q-a) (right : t-Q*n ≤ a) :
    Q*(P*e-V*cs-A)-P*a ≤ Q*V*(C-P/(Q*V)*t) ∧
      Q*V*(C-P/(Q*V)*t) ≤ Q*(P*e-V*cs+B)+P*(Q-a) := by
  have id : Q*V*(C-P/(Q*V)*t) = Q*V*C-P*t := by
    field_simp <;> ring
  rw [id]
  have same := congrArg (fun x : ℝ => Q*V*x) sum
  constructor
  · linarith only [mul_le_mul_of_nonneg_left low hq.le,mul_le_mul_of_nonneg_left right hp,same]
  · linarith only [mul_le_mul_of_nonneg_left high hq.le,mul_le_mul_of_nonneg_left left hp,same]

theorem directedBase {q V ph A B z : ℕ} {f : ℕ→ℕ→ℕ}
    (hq : 1 < q) (hV : 0<V) (cop : q.Coprime V) (even : 2 ∣ V)
    (rank : RankCorrect 2 V f) (bounds : Bounds V ph A B)
    (phases : ∀ a : Fin q, q*(phase V z a.val+1) ≡ a.val [MOD V]) :
    Directed q (q*V) ((ph:ℝ)/((q:ℝ)*V)) (q*V)
      (initialLower q V ph A z f) (initialUpper q V ph B z f) := by
  intro a ha hc t ht
  let s := phase V z a
  let n := ⌊t⌋₊
  let N := rank0 q a n
  have qpos : 0<q := by omega
  have nlow : (n:ℝ) ≤ t := Nat.floor_le ht
  have nhigh : t ≤ (n:ℝ)+1 := (Nat.lt_floor_add_one t).le
  have rm : Nat.mod (n+q-a) q < q := Nat.mod_lt _ qpos
  have eqn : q*N+Nat.mod (n+q-a) q=n+q-a := Nat.div_add_mod _ _
  have lN : q*N+a ≤ n+q := by omega
  have uN : n+1 ≤ q*N+a := by omega
  have ct : count q (q*V) a t = count q (q*V) a n := by
    unfold count points
    rw [Nat.floor_natCast]
  have card := count_translate hq ha hc cop (phases ⟨a,ha⟩) n
  rw [← ct] at card
  have cR : (count q (q*V) a t:ℝ) + prefixCount V s = prefixCount V (s+N) := by exact_mod_cast card
  have lNr : (q:ℝ)*N+a ≤ (n:ℝ)+q := by exact_mod_cast lN
  have uNr : (n:ℝ)+1 ≤ (q:ℝ)*N+a := by exact_mod_cast uN
  have h := scale_bounds (Q:=(q:ℝ)) (V:=(V:ℝ)) (P:=(ph:ℝ)) (e:=(s:ℝ)) (n:=(N:ℝ))
    (a:=(a:ℝ)) (t:=t) (A:=(A:ℝ)) (B:=(B:ℝ))
    (by exact_mod_cast qpos) (by exact_mod_cast hV) (Nat.cast_nonneg _) cR
    (by exact_mod_cast bounds.lower (s+N)) (by exact_mod_cast bounds.upper (s+N))
    (by linarith only [lNr,nlow]) (by linarith only [uNr,nhigh])
  rw [prefix_rank even rank s] at h
  unfold initialLower initialUpper
  push_cast
  exact h

def nextLower (q z : ℕ) (l u : ℕ→ℤ) (a : ℕ) := l a-u (Nat.mod (a*z) q)
def nextUpper (q z : ℕ) (l u : ℕ→ℤ) (a : ℕ) := u a-l (Nat.mod (a*z) q)

theorem directedLift {q w p z D : ℕ} {ρ : ℝ} {l u : ℕ→ℤ}
    (hp : p.Prime) (cw : p.Coprime w) (cq : p.Coprime q) (hq : 0<q) (inv : UnitInv q p z)
    (prior : Directed q w ρ D l u) :
    Directed q (w*p) (ρ*(1-1/(p:ℝ))) D (nextLower q z l u) (nextUpper q z l u) := by
  intro a ha hc t ht
  let b := Nat.mod (a*z) q
  have hb : b < q := Nat.mod_lt _ hq
  obtain ⟨cb,modok⟩ := inv ⟨a,ha⟩ hc
  obtain ⟨ll,uu⟩ := prior a ha hc t ht
  obtain ⟨llb,uub⟩ := prior b hb cb (t/p) (div_nonneg ht (Nat.cast_nonneg _))
  have splitR : (count q w a t:ℝ) = count q (w*p) a t + (count q w b (t/p):ℝ) := by
    exact_mod_cast Density.split hp cw cq hb modok ht
  have diff : (D:ℝ)*((count q (w*p) a t:ℝ)-ρ*(1-1/(p:ℝ))*t) =
      D*((count q w a t:ℝ)-ρ*t)-D*((count q w b (t/p):ℝ)-ρ*(t/p)) := by rw [splitR];ring
  rw [diff]
  change ((l a-u b:ℤ):ℝ) ≤ _ ∧ _ ≤ ((u a-l b:ℤ):ℝ)
  push_cast
  exact ⟨by linarith only [ll,uub],by linarith only [uu,llb]⟩

theorem directedUniform {q w D K : ℕ} {ρ : ℝ} {l u : ℕ→ℤ}
    (pos : 0<D) (prior : Directed q w ρ D l u)
    (fin : ∀ a : Fin q, a.val.Coprime q → -(K:ℤ) ≤ l a.val ∧ u a.val ≤ K) :
    ErrorBound q w ρ ((K:ℝ)/D) := by
  intro a ha hc t ht
  have h := prior a ha hc t ht
  have e := fin ⟨a,ha⟩ hc
  have lo : -(K:ℝ) ≤ (l a:ℝ) := by exact_mod_cast e.1
  have hi : (u a:ℝ) ≤ (K:ℝ) := by exact_mod_cast e.2
  have d : (0:ℝ)<D := by exact_mod_cast pos
  apply (le_div_iff₀ d).mpr
  rw [mul_comm, ← abs_of_pos d, ← abs_mul]
  exact abs_le.mpr ⟨lo.trans h.1, h.2.trans hi⟩

end Goldbach.PrimePilot
end

section
/- Apache License 2.0. Based on @wanyank and the Astra variable width project.
Codex, 2026-12-12. Modified to identify the single cyclic coordinate for prime moduli and check integer mass. -/

/-
Apache License 2.0. Residue-table and polynomial proofs by @albertlong007, public Task2ad0eab4, 0ef14717.
Modified 2026-12-11 by Codex. Tables certify unit outputs; nonunit left factors vanish even for primes beyond the wheel.
-/

namespace Goldbach.PrimePilot.Group
open Finset Polynomial PrimePowerAP PrimePowerAP.AtomTuples PrimePowerAP.BinTransfer PrimePowerAP.Packing
structure ResidueTable (q : ℕ) where
  count : ℕ
  residues : ℕ
  indices : ℕ
  quotients : ℕ
  positive : 0 < count
  modulus : 0 < q
  unit : ∀ c : Fin count, ((lane 8 (c.val % count) residues) % q).Coprime q

namespace ResidueTable

def residue {q : ℕ} (g : ResidueTable q) (c : ℕ) := lane 8 (c % g.count) g.residues % q
def lookup {q : ℕ} (g : ResidueTable q) (x : ℕ) := lane 8 x g.indices
def difference {q : ℕ} (g : ResidueTable q) (c d : ℕ) :=
  lane 8 ((c % g.count)*g.count+d % g.count) g.quotients % g.count

def Valid {q : ℕ} (g : ResidueTable q) : Prop :=
  ∀ x : Fin q, x.val.Coprime q → g.lookup x.val < g.count ∧
    (∀ c : Fin g.count, x.val=g.residue c.val ↔ g.lookup x.val=c.val) ∧
    (∀ (c : Fin g.count) (y : Fin q),
      Nat.mod (x.val*y.val) q=g.residue c.val ↔ y.val=g.residue (g.difference c.val (g.lookup x.val)))

noncomputable def polynomial {q : ℕ} (g : ResidueTable q) (B : ℕ) (f : ℕ → ℕ) (k c : ℕ) : ℕ[X] :=
  ∑ t : Tuple B k, if Nat.mod (product t) q=g.residue c then X^(index f t) else 0

theorem coefficient {q : ℕ} (g : ResidueTable q) (B : ℕ) (f : ℕ → ℕ) (k c i : ℕ) :
    (g.polynomial B f k c).coeff i=BinTransfer.count q B f k (g.residue c) i := by
  rw [polynomial,finsetSum_coeff,count_tuples]
  apply sum_congr rfl
  intro t _
  have h : Nat.mod (g.residue c) q=g.residue c := Nat.mod_eq_of_lt (Nat.mod_lt _ g.modulus)
  rw [h]
  by_cases r : Nat.mod (product t) q=g.residue c
  · rw [ite_eq_left r,coeff_X_pow]
    by_cases e : i=index f t
    · simp [e,r]
    · simp [e,Ne.symm e,r]
  · simp [r]

theorem convolution {q B a b : ℕ} (g : ResidueTable q) (good : g.Valid) (f : ℕ → ℕ) {c : ℕ}
    (hc : c < g.count) :
    g.polynomial B f (a+b) c=∑ d ∈ range g.count, g.polynomial B f a d*g.polynomial B f b (g.difference c d) := by
  unfold polynomial
  rw [← Equiv.sum_comp (Fin.appendEquiv (α:=Atom B) a b)
    (fun t : Tuple B (a+b) => (if Nat.mod (product t) q=g.residue c then X^(index f t) else 0 : ℕ[X])),
    Fintype.sum_prod_type]
  simp only [Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  change (if Nat.mod (product (Fin.append u v)) q=g.residue c then X^(index f (Fin.append u v)) else 0)=_
  by_cases unit : (product u).Coprime q
  ·
    have modUnit : (Nat.mod (product u) q).Coprime q := by
      change Nat.gcd (Nat.mod (product u) q) q=1
      exact (Nat.gcd_rec q (product u)).symm.trans ((Nat.gcd_comm q (product u)).trans unit)
    let x : Fin q := ⟨Nat.mod (product u) q,Nat.mod_lt _ g.modulus⟩
    let y : Fin q := ⟨Nat.mod (product v) q,Nat.mod_lt _ g.modulus⟩
    obtain ⟨fits,unique,quotient⟩ := good x modUnit
    have productEq : product (Fin.append u v)=product u*product v := by
      simp only [product,Fin.prod_univ_add,Fin.append_left,Fin.append_right]
    have indexEq : index f (Fin.append u v)=index f u+index f v := by
      simp only [index,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
    have reduced : Nat.mod (product u*product v) q=Nat.mod (Nat.mod (product u) q*Nat.mod (product v) q) q :=
      Nat.mul_mod _ _ _
    rw [productEq,indexEq,reduced,pow_add,Finset.sum_eq_single (g.lookup x.val)]
    · rw [ite_eq_left ((unique ⟨_,fits⟩).mpr rfl)]
      have h := quotient ⟨c,hc⟩ y
      change (Nat.mod (Nat.mod (product u) q*(Nat.mod (product v) q)) q=g.residue c ↔
        Nat.mod (product v) q=g.residue (g.difference c (g.lookup x.val))) at h
      by_cases e : Nat.mod (Nat.mod (product u) q*(Nat.mod (product v) q)) q=g.residue c
      · rw [ite_eq_left e,ite_eq_left (h.mp e)]
      · rw [ite_eq_right e,ite_eq_right (fun r => e (h.mpr r)),mul_zero]
    · intro d hd ne
      have different : Nat.mod (product u) q ≠ g.residue d := fun k => ne ((unique ⟨d,mem_range.mp hd⟩).mp k).symm
      rw [ite_eq_right different,zero_mul]
    · intro absent
      exact (absent (mem_range.mpr fits)).elim
  · have fromRow {n c : ℕ} (hc : c < g.count) (same : Nat.mod n q = g.residue c) :
        n.Coprime q := by
      have h : (Nat.mod n q).Coprime q := same ▸ g.unit ⟨c,hc⟩
      change Nat.gcd n q = 1
      exact ((Nat.gcd_comm _ _).trans (Nat.gcd_rec q _)).trans h
    have impossible : Nat.mod (product (Fin.append u v)) q ≠ g.residue c := by
      intro h
      have hprod := fromRow hc h
      have factor : product (Fin.append u v) = product u * product v := by
        simp only [product, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
      rw [factor] at hprod
      exact unit (Nat.coprime_mul_iff_left.mp hprod).1
    rw [ite_eq_right impossible]
    symm
    apply sum_eq_zero
    intro d hd
    have miss : Nat.mod (product u) q ≠ g.residue d := fun h => unit (fromRow (mem_range.mp hd) h)
    rw [ite_eq_right miss, zero_mul]

end ResidueTable

end Goldbach.PrimePilot.Group
section
/- An exact guard for variable-width nonnegative Kronecker substitution.
   The original slots need not be known to fit. Only the TOTAL digit mass
   has to be computed independently. This lemma concerns ordinary naturals
   before cyclic wraparound. -/
namespace GridGuard

def pack (b : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => a + b * pack b as

def digitMass (b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => x % b + digitMass b n (x / b)

theorem mass_le (b : Nat) (hb : 1 < b) (xs : List Nat) (carry : Nat) :
    digitMass b xs.length (carry + pack b xs) ≤ carry + xs.sum ∧
    (digitMass b xs.length (carry + pack b xs) = carry + xs.sum →
      ∀ i ∈ xs, i < b) := by
  induction xs generalizing carry with
  | nil => simp [digitMass]
  | cons a as ih =>
    have pos : 0 < b := by omega
    have eq : carry + pack b (a :: as) = carry + a + b * pack b as := by
      simp [pack, Nat.add_assoc]
    let q := (carry+a)/b
    have rem : (carry+a) % b + b*q = carry+a := Nat.mod_add_div _ _
    have lb : 2*q ≤ b*q := Nat.mul_le_mul_right _ hb
    have step := ih q
    rw [List.length_cons, digitMass, eq, Nat.add_mul_mod_self_left,
        Nat.add_mul_div_left _ _ pos, List.sum_cons]
    change (carry + a) % b + digitMass b as.length (q + pack b as) ≤ _ ∧
      ((carry + a) % b + digitMass b as.length (q + pack b as) = _ → _)
    constructor
    · omega
    intro h i hi
    have zero : q = 0 := by omega
    have exactTail : digitMass b as.length (q + pack b as) = q + as.sum := by omega
    rcases List.mem_cons.mp hi with h | h
    · have hmod := Nat.mod_lt (carry+a) pos
      omega
    · exact step.2 exactTail i h

theorem fits_of_mass (b : Nat) (hb : 1 < b) (xs : List Nat)
    (h : digitMass b xs.length (pack b xs) = xs.sum) : ∀ i ∈ xs, i < b := by
  exact (mass_le b hb xs 0).2 (by simpa using h)

theorem fits_of_mass_iff (b : Nat) (hb : 1 < b) (xs : List Nat) :
    digitMass b xs.length (pack b xs) = xs.sum ↔ ∀ i ∈ xs, i < b := by
  refine ⟨fits_of_mass b hb xs, ?_⟩
  intro fit
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have ha := fit a (by simp)
    have tail := ih (fun i hi => fit i (by simp [hi]))
    rw [List.length_cons, digitMass, pack, Nat.add_mul_mod_self_left,
        Nat.add_mul_div_left _ _ (by omega : 0 < b), Nat.mod_eq_of_lt ha,
        Nat.div_eq_of_lt ha, Nat.zero_add, tail, List.sum_cons]

end GridGuard
end
end

section
/- Apache License 2.0. Based on @albertlong007 Task2ad0eab4 Sources1 and the Astra prime work.
Codex, 2026-12-12. Modified to extract only the short rational logarithm and sign bounds and use signed budgets for unit divisors. -/

section
namespace Goldbach.PrimePilot.UnitLogs

namespace SourceLogBoundsDetails
end SourceLogBoundsDetails
open SourceLogBoundsDetails

private def SourceLogBoundsDetails.exponent (n : ℕ) := Nat.log 2 n + 1
private def SourceLogBoundsDetails.argument (n : ℕ) : ℚ := 1 - (n : ℚ) / 2 ^ exponent n
private def SourceLogBoundsDetails.poly (v : ℚ) : ℚ :=
  ∑ i ∈ Finset.range 24, v ^ (i + 1) / (i + 1 : ℕ)
private def SourceLogBoundsDetails.remainder (v : ℚ) : ℚ := v ^ 25 / (1 - v)

def logLower (n : ℕ) : ℚ :=
  exponent n * (6931471803 / 10000000000 : ℚ) - poly (argument n) - remainder (argument n)

def logUpper (n : ℕ) : ℚ :=
  exponent n * (6931471808 / 10000000000 : ℚ) - poly (argument n) + remainder (argument n)

/-- Rational bounds on the natural logarithm obtained after division by a power of two. -/
theorem log_bounds {n : ℕ} (hn : 0 < n) :
    (logLower n : ℝ) ≤ Real.log n ∧ Real.log n ≤ (logUpper n : ℝ) := by
  let k := exponent n
  have hpow : (n : ℝ) ≤ 2 ^ k := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (b := 2) (by decide) n).le
  let v : ℝ := 1 - (n : ℝ) / 2 ^ k
  have htwo : (0 : ℝ) < 2 ^ k := by positivity
  have hv0 : 0 ≤ v := sub_nonneg.mpr ((div_le_one htwo).mpr hpow)
  have hv1 : v < 1 := by
    dsimp [v]
    have : 0 < (n : ℝ) / 2 ^ k := div_pos (by exact_mod_cast hn) htwo
    linarith
  have hv : |v| < 1 := by rwa [abs_of_nonneg hv0]
  have ht := Real.abs_log_sub_add_sum_range_le hv 24
  rw [abs_of_nonneg hv0, abs_le] at ht
  have hvlog : Real.log (1 - v) = Real.log n - (k : ℝ) * Real.log 2 := by
    rw [show 1 - v = (n : ℝ) / 2 ^ k by dsimp [v]; ring,
      Real.log_div (by exact_mod_cast hn.ne') htwo.ne', Real.log_pow]
  rw [hvlog] at ht
  have hlo := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) k)
  have hhi := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) k)
  have hcast : (argument n : ℝ) = v := by simp [argument, v, k]
  have hp : (poly (argument n) : ℝ) = ∑ i ∈ Finset.range 24, v ^ (i + 1) / (i + 1 : ℕ) := by
    push_cast [poly]
    rw [hcast]
  have hr : (remainder (argument n) : ℝ) = v ^ 25 / (1 - v) := by
    push_cast [remainder]
    rw [hcast]
  unfold logLower logUpper
  push_cast
  rw [hp, hr]
  push_cast at ht ⊢
  dsimp only [k] at hlo hhi ht
  constructor <;> linarith only [hlo, hhi, ht.1, ht.2]

end Goldbach.PrimePilot.UnitLogs
end
section
namespace Goldbach.PrimePilot.UnitLogs

open Finset PrimePowerAP PrimePowerAP.LogShort PrimePowerAP.Long
open scoped ArithmeticFunction.Moebius

def multiplierResidue (q d a : ℕ) [NeZero q] : ℕ := (((d:ZMod q)⁻¹)*(a:ZMod q)).val

theorem multiplierResidue_spec {q d a : ℕ} [NeZero q] (hd : d.Coprime q)
    (ha : a < q) (hc : a.Coprime q) :
    multiplierResidue q d a < q ∧ (multiplierResidue q d a).Coprime q ∧
      Nat.mod (d*multiplierResidue q d a) q = a := by
  let u := (ZMod.unitOfCoprime d hd)⁻¹ * ZMod.unitOfCoprime a hc
  have he : multiplierResidue q d a = (u : ZMod q).val := by
    simp only [multiplierResidue, u, Units.val_mul, ← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime]
  rw [he]
  refine ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime u, ?_⟩
  change (d*(u:ZMod q).val) % q = a
  rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
  have h : (d:ZMod q)*(u:ZMod q) = (a:ZMod q) := by
    rw [← ZMod.coe_unitOfCoprime d hd, ← ZMod.coe_unitOfCoprime a hc, ← Units.val_mul]
    simp [u]
  rw [h, ZMod.val_natCast_of_lt ha]

namespace SourceSignedRanksDetails
end SourceSignedRanksDetails
open SourceSignedRanksDetails

set_option maxRecDepth 20000 in
private noncomputable def SourceSignedRanksDetails.rough_primeCertificate : PLift (∀ d : Fin 1001, 2 ≤ d.val → d.val.Coprime wheel →
    @decide d.val.Prime (Nat.decidablePrime' d.val) = true) :=
  ⟨by decide +kernel⟩

private theorem SourceSignedRanksDetails.rough_prime : ∀ d : Fin 1001, 2 ≤ d.val → d.val.Coprime wheel →
    @decide d.val.Prime (Nat.decidablePrime' d.val) = true := SourceSignedRanksDetails.rough_primeCertificate.down

def shortSign (d : ℕ) : ℤ := if d=1 then 1 else -1

theorem moebius_short_divisor {d x : ℕ} (hd : d ∈ divs (10^9) x) (hu : x ≤ 10^12) :
    μ d = shortSign d := by
  obtain ⟨hm,hc⟩ := mem_filter.mp hd
  obtain ⟨dp,dt⟩ := mem_Icc.mp hm
  by_cases h : d=1
  · subst d; simp [shortSign]
  · have h2 : 2 ≤ d := by omega
    have check := rough_prime ⟨d,by omega⟩ h2 hc
    have hp : d.Prime := @of_decide_eq_true _ (Nat.decidablePrime' d) check
    simp [shortSign,h,ArithmeticFunction.moebius_apply_prime hp]

end Goldbach.PrimePilot.UnitLogs
end
/-
Apache License 2.0. The endpoint decomposition and modular inverse come from
@albertlong007, Task2ad0eab4; the wheel rank comes from @wanyank. Modified
2026-12-11 by Codex. Keep only units and isolate one slope per physical bucket.
-/

namespace Goldbach.PrimePilot.Affine
open Finset PrimePowerAP PrimePowerAP.Long PrimePowerAP.LogShort
open scoped ArithmeticFunction.Moebius
open Goldbach.PrimePilot.UnitLogs (multiplierResidue multiplierResidue_spec)

def divisors (q B x : ℕ) := (divs B x).filter fun d => d.Coprime q

noncomputable def approximation (q a B x d : ℕ) [NeZero q] (f : ℕ→ℕ→ℕ) (ρ : ℝ) : ℝ :=
  ρ*((x:ℝ)/d)*(Real.log x-1) + ρ*B -
    Real.log ((d:ℝ)*B)*f (multiplierResidue q d a) B

noncomputable def model (q a B x : ℕ) [NeZero q] (f : ℕ→ℕ→ℕ) (ρ : ℝ) : ℝ :=
  ∑ d ∈ divisors q B x, (μ d : ℝ)*approximation q a B x d f ρ

theorem approx_row {q a B x d : ℕ} [NeZero q] {f : ℕ→ℕ→ℕ} {ρ E : ℝ}
    (unit : d.Coprime q) (ha : a<q) (hc : a.Coprime q) (hx : 0<x)
    (rank : Rank.RankCorrect q wheel f) (den : Density.ErrorBound q wheel ρ E) :
    |Abel.correctedTerm q a B x d ρ - approximation q a B x d f ρ| ≤ E*Real.log x := by
  obtain ⟨hr,hrc,hm⟩ := multiplierResidue_spec unit ha hc
  have lpos : 0 ≤ Real.log (x:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤x by omega))
  have h := den _ hr hrc ((x:ℝ)/d) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [Abel.correctedTerm,ite_eq_left unit,Abel.countedTerm,approximation,
      Abel.count_hit hr unit hm,Abel.count_hit hr unit hm,rank _ hr hrc B]
  calc
    _ = |Real.log x * ((Density.count q wheel (multiplierResidue q d a) ((x:ℝ)/d):ℝ)-ρ*((x:ℝ)/d))| := by
      congr 1 <;> ring
    _ = Real.log x * |(Density.count q wheel (multiplierResidue q d a) ((x:ℝ)/d):ℝ)-ρ*((x:ℝ)/d)| := by
      rw [abs_mul,abs_of_nonneg lpos]
    _ ≤ E*Real.log x := (mul_le_mul_of_nonneg_left h lpos).trans_eq (mul_comm _ _)

theorem center_bound {q a B x : ℕ} [NeZero q] {f : ℕ→ℕ→ℕ} {ρ E : ℝ}
    (ha : a<q) (hc : a.Coprime q) (hx : 0<x)
    (rank : Rank.RankCorrect q wheel f) (den : Density.ErrorBound q wheel ρ E) :
    |Abel.longCenter q a B x ρ-model q a B x f ρ| ≤ (divisors q B x).card*(E*Real.log x) := by
  unfold Abel.longCenter model divisors
  rw [sum_filter,← sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ divs B x, |(μ d : ℝ)*Abel.correctedTerm q a B x d ρ -
        (if d.Coprime q then (μ d : ℝ)*approximation q a B x d f ρ else 0)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ divs B x, if d.Coprime q then E*Real.log x else 0 := by
      apply sum_le_sum
      intro d _
      by_cases unit : d.Coprime q
      · rw [ite_eq_left unit,ite_eq_left unit,← mul_sub,abs_mul]
        have one : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
        exact (mul_le_of_le_one_left (abs_nonneg _) one).trans (approx_row unit ha hc hx rank den)
      · simp only [unit,ite_false,Abel.correctedTerm,mul_zero,sub_zero,abs_zero,le_refl]
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul]

noncomputable def slope (q B x : ℕ) : ℝ := ∑ d ∈ divisors q B x, (μ d : ℝ)/d
noncomputable def intercept (q a B x : ℕ) [NeZero q] (f : ℕ→ℕ→ℕ) (ρ : ℝ) : ℝ :=
  ∑ d ∈ divisors q B x, (μ d : ℝ)*(ρ*B-Real.log ((d:ℝ)*B)*f (multiplierResidue q d a) B)

theorem model_eq (q a B x : ℕ) [NeZero q] (f : ℕ→ℕ→ℕ) (ρ : ℝ) :
    model q a B x f ρ = ρ*x*(Real.log x-1)*slope q B x+intercept q a B x f ρ := by
  unfold model slope intercept
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  unfold approximation
  ring

end Goldbach.PrimePilot.Affine
/-
Apache License 2.0. The explicit rational logarithms and short Möbius sign
are by @albertlong007. Modified 2026-12-11 by Codex for prime bucket coefficients,
including deletion of the nonunit divisor in the modulus-47 column.
-/

namespace Goldbach.PrimePilot.Bucket
open Finset PrimePowerAP PrimePowerAP.Long PrimePowerAP.LogShort
open Goldbach.PrimePilot.UnitLogs (logLower logUpper log_bounds shortSign moebius_short_divisor multiplierResidue)
open Goldbach.PrimePilot.Affine
open scoped ArithmeticFunction.Moebius

def members (q t : ℕ) := (Icc 1 t).filter fun d => d.Coprime wheel ∧ d.Coprime q

theorem members_eq (q B x : ℕ) : members q (x/B) = divisors q B x := by
  ext d
  simp only [members,divisors,divs,mem_filter,and_assoc]

def slopeQ (q t : ℕ) (rho : ℚ) : ℚ := rho * ∑ d ∈ members q t, (shortSign d : ℚ)/d

theorem slope_ok (q x : ℕ) (rho : ℚ) (cap : x ≤ 10^12) :
    (slopeQ q (x/(1000000000)) rho : ℝ) = (rho:ℝ)*slope q (1000000000) x := by
  unfold slopeQ Affine.slope
  rw [members_eq]
  push_cast
  apply congrArg (fun z : ℝ => (rho:ℝ)*z)
  apply sum_congr rfl
  intro d hd
  rw [moebius_short_divisor (mem_filter.mp hd).1 cap]

def term (upper : Bool) (q a d : ℕ) [NeZero q] (f : ℕ→ℕ→ℕ) (rho : ℚ) : ℚ :=
  let r := f (multiplierResidue q d a) (1000000000)
  if d=1 then
    if upper then rho*1000000000-logLower (d*1000000000)*r else rho*1000000000-logUpper (d*1000000000)*r
  else
    if upper then logUpper (d*1000000000)*r-rho*1000000000 else logLower (d*1000000000)*r-rho*1000000000

def constantQ (upper : Bool) (q a t : ℕ) [NeZero q] (f : ℕ→ℕ→ℕ) (rho : ℚ) : ℚ :=
  ∑ d ∈ members q t, term upper q a d f rho

theorem term_ok (q a d : ℕ) [NeZero q] (f : ℕ→ℕ→ℕ) (rho : ℚ) (dp : 0 < d) :
    let realTerm := (shortSign d:ℝ)*((rho:ℝ)*1000000000-
      Real.log ((d:ℝ)*1000000000)*f (multiplierResidue q d a) (1000000000))
    (term false q a d f rho:ℝ) ≤ realTerm ∧ realTerm ≤ (term true q a d f rho:ℝ) := by
  have lohi := log_bounds (n:=d*1000000000) (Nat.mul_pos dp (by decide))
  push_cast at lohi
  let r := f (multiplierResidue q d a) (1000000000)
  have ar : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have lo := mul_le_mul_of_nonneg_right lohi.1 ar
  have hi := mul_le_mul_of_nonneg_right lohi.2 ar
  dsimp only [r] at lo hi
  by_cases one : d=1
  · simp only [term,shortSign,ite_eq_left one,ite_true,Bool.false_eq_true,ite_false,Int.cast_one,one_mul]
    push_cast
    exact ⟨by linarith only [hi],by linarith only [lo]⟩
  · simp only [term,shortSign,ite_eq_right one,ite_true,Bool.false_eq_true,ite_false,
      Int.cast_neg,Int.cast_one,neg_one_mul]
    push_cast
    exact ⟨by linarith only [lo],by linarith only [hi]⟩

theorem constant_ok (q a x : ℕ) [NeZero q] (f : ℕ→ℕ→ℕ) (rho : ℚ) (cap : x ≤ 10^12) :
    (constantQ false q a (x/(1000000000)) f rho : ℝ) ≤ intercept q a (1000000000) x f rho ∧
    intercept q a (1000000000) x f rho ≤ (constantQ true q a (x/(1000000000)) f rho : ℝ) := by
  unfold constantQ intercept
  rw [members_eq]
  push_cast
  constructor
  · apply sum_le_sum
    intro d hd
    have p := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
    rw [moebius_short_divisor (mem_filter.mp hd).1 cap]
    exact (term_ok q a d f rho p).1
  · apply sum_le_sum
    intro d hd
    have p := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
    rw [moebius_short_divisor (mem_filter.mp hd).1 cap]
    exact (term_ok q a d f rho p).2

end Goldbach.PrimePilot.Bucket
/-
Apache License 2.0. Uses the rational log enclosures of @albertlong007 and
wheel counts of @wanyank. Written 2026-12-11 by Codex for directed integral
per-divisor rounding, with initial segment certificates indexed by the small cutoff bucket.
-/

namespace Goldbach.PrimePilot.Bucket
open Finset PrimePowerAP PrimePowerAP.LogShort
open Goldbach.PrimePilot.UnitLogs (shortSign)

structure Amount where
  sl : ℤ
  su : ℤ
  cl : ℤ
  cu : ℤ
  card : ℕ
  deriving DecidableEq

def zero : Amount := ⟨0,0,0,0,0⟩
def add (x y : Amount) : Amount := ⟨x.sl+y.sl,x.su+y.su,x.cl+y.cl,x.cu+y.cu,x.card+y.card⟩

def sameFields (x y : Amount) : Bool :=
  (x.sl == y.sl) && (x.su == y.su) && (x.cl == y.cl) && (x.cu == y.cu) && (x.card == y.card)

theorem equal_fields {x y : Amount} (h : sameFields x y = true) : x=y := by
  cases x
  cases y
  simpa [sameFields,and_assoc] using h

def included (q d : ℕ) : Bool := decide (0 < d ∧ d.Coprime wheel ∧ d.Coprime q)

def entry (q a T d : ℕ) [NeZero q] (f : ℕ→ℕ→ℕ) (rho : ℚ) : Amount :=
  let s := (T:ℚ)*rho*(shortSign d:ℚ)/d
  ⟨⌊s⌋,⌈s⌉,⌊term false q a d f rho⌋,⌈term true q a d f rho⌉,1⟩

def next (q a T d : ℕ) [NeZero q] (f : ℕ→ℕ→ℕ) (rho : ℚ) (old : Amount) : Amount :=
  if included q d then add old (entry q a T d f rho) else old

def integerEntry (q a T d : ℕ) [NeZero q] (f : ℕ→ℕ→ℕ) (rho : ℚ) : Amount :=
  let s := (T:ℚ)*rho*(shortSign d:ℚ)/d
  let l := term false q a d f rho
  let u := term true q a d f rho
  ⟨s.num / s.den,-(-s.num / s.den),l.num / l.den,-(-u.num / u.den),1⟩

theorem entry_eq_integer (q a T d : ℕ) [NeZero q] (f : ℕ→ℕ→ℕ) (rho : ℚ) :
    entry q a T d f rho = integerEntry q a T d f rho := by
  simp only [entry,integerEntry,Rat.floor_def',Rat.ceil_def']

def tabulate (q a T : ℕ) [NeZero q] (f : ℕ→ℕ→ℕ) (rho : ℚ) : ℕ → Amount
  | 0 => zero
  | t+1 => next q a T (t+1) f rho (tabulate q a T f rho t)

theorem certify_table {q a T lim : ℕ} [NeZero q] (f : ℕ→ℕ→ℕ) (rho : ℚ) (lookup : ℕ→Amount)
    (start : lookup 0 = zero)
    (step : ∀ t : Fin lim, lookup (t.val+1) = next q a T (t.val+1) f rho (lookup t.val)) :
    ∀ t ≤ lim, lookup t = tabulate q a T f rho t := by
  intro t
  induction t with
  | zero => exact fun _ => start
  | succ t ih =>
    intro h
    rw [step ⟨t,by omega⟩,tabulate,ih (by omega)]

def sums (q a T t : ℕ) [NeZero q] (f : ℕ→ℕ→ℕ) (rho : ℚ) : Amount :=
  ⟨∑ d ∈ members q t, (entry q a T d f rho).sl,
   ∑ d ∈ members q t, (entry q a T d f rho).su,
   ∑ d ∈ members q t, (entry q a T d f rho).cl,
   ∑ d ∈ members q t, (entry q a T d f rho).cu,(members q t).card⟩

theorem successor (q t : ℕ) :
    members q (t+1) = if included q (t+1) then insert (t+1) (members q t) else members q t := by
  by_cases yes : included q (t+1)=true
  · rw [ite_eq_left yes]
    have h : 0 < t+1 ∧ (t+1).Coprime wheel ∧ (t+1).Coprime q := of_decide_eq_true yes
    ext d
    simp only [members,mem_filter,mem_Icc,mem_insert]
    by_cases e : d=t+1
    · constructor
      · intro _; exact Or.inl e
      · intro _; subst d; exact ⟨⟨by omega,le_rfl⟩,h.2⟩
    · constructor
      · rintro ⟨⟨lo,hi⟩,units⟩
        exact Or.inr ⟨⟨lo,by omega⟩,units⟩
      · rintro (eq | ⟨⟨lo,hi⟩,units⟩)
        · exact (e eq).elim
        · exact ⟨⟨lo,by omega⟩,units⟩
  · rw [ite_eq_right yes]
    have no : ¬(0 < t+1 ∧ (t+1).Coprime wheel ∧ (t+1).Coprime q) :=
      fun h => yes (decide_eq_true h)
    ext d
    simp only [members,mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨lo,hi⟩,units⟩
      have ne : d≠t+1 := by
        intro e; subst d; exact no ⟨by omega,units⟩
      exact ⟨⟨lo,by omega⟩,units⟩
    · rintro ⟨⟨lo,hi⟩,units⟩
      exact ⟨⟨lo,by omega⟩,units⟩

theorem tabulate_eq (q a T t : ℕ) [NeZero q] (f : ℕ→ℕ→ℕ) (rho : ℚ) :
    tabulate q a T f rho t=sums q a T t f rho := by
  induction t with
  | zero => simp [tabulate,sums,members,zero]
  | succ t ih =>
    rw [tabulate,ih]
    have absent : t+1 ∉ members q t := by simp [members]
    unfold sums next
    rw [successor]
    cases h : included q (t+1) <;>
      simp [h,add,Finset.sum_insert,absent,Nat.add_comm,Int.add_comm] <;> rfl

theorem ledger_bounds (q a T x : ℕ) [NeZero q] (f : ℕ→ℕ→ℕ) (rho : ℚ) (limit : x ≤ 10^12) :
    let v := tabulate q a T f rho (x/1000000000)
    (v.sl:ℝ) ≤ (T:ℝ)*rho*Affine.slope q 1000000000 x ∧
    (T:ℝ)*rho*Affine.slope q 1000000000 x ≤ (v.su:ℝ) ∧
    (v.cl:ℝ) ≤ Affine.intercept q a 1000000000 x f rho ∧
    Affine.intercept q a 1000000000 x f rho ≤ (v.cu:ℝ) ∧
    v.card=(Affine.divisors q 1000000000 x).card := by
  dsimp only
  rw [tabulate_eq]
  obtain ⟨il,iu⟩ := constant_ok q a x f rho limit
  have sc := slope_ok q x rho limit
  have floorS : ((sums q a T (x/1000000000) f rho).sl:ℚ) ≤ T*slopeQ q (x/1000000000) rho := by
    simp only [sums,entry,Int.cast_sum,slopeQ,← mul_assoc,Finset.mul_sum]
    exact sum_le_sum fun d _ => by simpa only [mul_div_assoc] using
      (Int.floor_le ((T:ℚ)*rho*(shortSign d:ℚ)/d))
  have ceilS : (T:ℚ)*slopeQ q (x/1000000000) rho ≤ ((sums q a T (x/1000000000) f rho).su:ℚ) := by
    simp only [sums,entry,Int.cast_sum,slopeQ,← mul_assoc,Finset.mul_sum]
    exact sum_le_sum fun d _ => by simpa only [mul_div_assoc] using
      (Int.le_ceil ((T:ℚ)*rho*(shortSign d:ℚ)/d))
  have flo : ((sums q a T (x/1000000000) f rho).cl:ℚ) ≤ constantQ false q a (x/1000000000) f rho := by
    simp only [sums,entry,Int.cast_sum,constantQ]
    exact sum_le_sum fun d _ => Int.floor_le _
  have cei : constantQ true q a (x/1000000000) f rho ≤ ((sums q a T (x/1000000000) f rho).cu:ℚ) := by
    simp only [sums,entry,Int.cast_sum,constantQ]
    exact sum_le_sum fun d _ => Int.le_ceil _
  have floorR := Rat.cast_le (K:=ℝ) |>.mpr floorS
  have ceilR := Rat.cast_le (K:=ℝ) |>.mpr ceilS
  have loR := Rat.cast_le (K:=ℝ) |>.mpr flo
  have hiR := Rat.cast_le (K:=ℝ) |>.mpr cei
  push_cast at floorR ceilR loR hiR
  rw [sc] at floorR ceilR
  refine ⟨by linarith only [floorR],by linarith only [ceilR],loR.trans il,iu.trans hiR,?_⟩
  exact congrArg Finset.card (members_eq q 1000000000 x)

end Goldbach.PrimePilot.Bucket
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to compare both slopes at the same physical point by exact positive scaling. -/

namespace Astra.Distance

abbrev R : ℕ := 4194304
abbrev P : ℕ := 1099511627776
abbrev D : ℕ := 420*R*P

def tax (E m : ℕ) := E * (155 + (691*m+24)/25)

theorem tax_real (E m : ℕ) :
    (E:ℝ) * (155 + 691/25 * (m:ℝ)) ≤ (tax E m:ℝ) := by
  have b : 691*m ≤ 25*((691*m+24)/25) := by omega
  rw [tax,Nat.cast_mul,Nat.cast_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h : (691:ℝ)*m ≤ 25*((((691*m+24)/25):ℕ):ℝ) := by exact_mod_cast b
  norm_num
  linarith only [h]

theorem compare_scaled {h d x j ψ e l u lo hi f c cl cu a b t : ℝ}
    (hp : 0 < h) (xp : 0 ≤ x) (pa : 0 ≤ a) (pb : 0 ≤ b)
    (ll : R ≤ j*d) (lb : j*d ≤ (R:ℝ)*t) (ub : (R:ℝ)*t ≤ (j+1)*d)
    (sl : a ≤ (P:ℝ)*f) (su : (P:ℝ)*f ≤ b)
    (ml : cl≤c) (mu : c≤cu)
    (left : lo+f*x*(t-1)+c-e ≤ ψ)
    (right : ψ ≤ hi+f*x*(t-1)+c+e+364)
    (vl : l*d=420*R*lo) (vu : u*d=420*R*hi) :
    h*P*d*l + (h*420*a*(j*d-R)-D)*x + D*h*(cl-e) ≤
      D*h*ψ-D*x ∧
    D*h*ψ-D*x ≤ h*P*d*u + (h*420*b*((j+1)*d-R)-D)*x + D*h*(cu+e+364) := by
  have rp : (0:ℝ)<R := by norm_num [R]
  have pp : (0:ℝ)<P := by norm_num [P]
  have H : (D:ℝ) = 420*R*P := by simp [D]
  have rp' := le_trans ll lb
  have pr : 0≤(R:ℝ)*t-R := sub_nonneg.mpr rp'
  have dp : 0<(D:ℝ)*h := by rw [H]; positivity
  have ls : a*(j*d-R) ≤ (P:ℝ)*f*(R*t-R) :=
    mul_le_mul sl (by linarith only [lb]) (sub_nonneg.mpr ll) (pa.trans sl)
  have us : (P:ℝ)*f*(R*t-R) ≤ b*((j+1)*d-R) :=
    mul_le_mul su (by linarith only [ub]) pr pb
  have fold (i y : ℝ) (e : i*d=420*R*y) : h*P*d*i=D*h*y := by
    rw [H]
    linear_combination h * (P:ℝ) * e
  constructor
  · have main : h*420*a*(j*d-R)*x ≤ (D:ℝ)*h*(f*x*(t-1)) := by
      rw [H]
      linear_combination h*420*x*ls
    rw [fold l lo vl]
    linarith only [main,mul_le_mul_of_nonneg_left ml dp.le,mul_le_mul_of_nonneg_left left dp.le]
  · have main : (D:ℝ)*h*(f*x*(t-1)) ≤ h*420*b*((j+1)*d-R)*x := by
      rw [H]
      linear_combination h*420*x*us
    rw [fold u hi vu]
    linarith only [main,mul_le_mul_of_nonneg_left mu dp.le,mul_le_mul_of_nonneg_left right dp.le]

theorem center_scaled {h ψ x root : ℝ} (hp : 0<h)
    (left : 0≤D*h*ψ-D*x+(D:ℝ)*h*(4*root))
    (right : D*h*ψ-D*x≤(D:ℝ)*h*(4*root)) :
    |ψ-x/h|≤4*root := by
  have pos : (0:ℝ)<D*h := mul_pos (by norm_num [D,P,R]) hp
  have eq : D*h*(ψ-x/h)=D*h*ψ-D*x := by field_simp
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ pos
    rw [eq]
    linarith only [left]
  · apply le_of_mul_le_mul_left _ pos
    rwa [eq]

end Astra.Distance
end
