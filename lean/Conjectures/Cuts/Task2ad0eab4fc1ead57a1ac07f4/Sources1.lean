import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FiniteBridge
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.LongSum
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Mesh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.LogShort PrimePowerAP.Long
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
theorem counted_row {q a B x d : ℕ} {ρ E : ℝ} (hq : 0 < q) (hdiv : q ∣ wheel)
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
  obtain ⟨r,hr,hrc,he⟩ := count_residue hq ha hc (Nat.Coprime.of_dvd_right hdiv hcw)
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

end
end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.TileEdges

abbrev seed1048576 : ℕ := 1461503031128142440576798787045083955581731809442

theorem unit1048576 : Covers 1048576 1 (unit seed1048576) := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 1048576 by norm_num) 12
  have hi := Real.exp_bound' (n:=12) (show (0 : ℝ) ≤ 1 / 1048576 by norm_num)
    (show (1 : ℝ) / 1048576 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  change (seed1048576 : ℝ) ≤ Edges.scale * Real.exp (1 / 1048576) ∧
    Edges.scale * Real.exp (1 / 1048576) ≤ ((seed1048576+1 : ℕ) : ℝ)
  norm_num only [seed1048576, Edges.scale, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [lo, hi]

abbrev seed2097152 : ℕ := 1461502334229356525811540510844591417150708459476

theorem unit2097152 : Covers 2097152 1 (unit seed2097152) := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2097152 by norm_num) 12
  have hi := Real.exp_bound' (n:=12) (show (0 : ℝ) ≤ 1 / 2097152 by norm_num)
    (show (1 : ℝ) / 2097152 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  change (seed2097152 : ℝ) ≤ Edges.scale * Real.exp (1 / 2097152) ∧
    Edges.scale * Real.exp (1 / 2097152) ≤ ((seed2097152+1 : ℕ) : ℝ)
  norm_num only [seed2097152, Edges.scale, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [lo, hi]

def edgeValue (s j : ℕ) := up (quick s j).1

theorem edgeValue_eq {R : ℕ+} {s j : ℕ} (hs : Covers R 1 (unit s))
    (ok : exactEdge (quick s j) = true) : edgeValue s j = ideal R j := by
  apply terminalAt _ ok
  rw [quick_eq]
  exact atIndex_covers hs j

theorem edgeValue_bin {R : ℕ+} {s j n : ℕ} (hs : Covers R 1 (unit s)) (hn : 0 < n)
    (l : exactEdge (quick s j) = true) (u : exactEdge (quick s (j+1)) = true)
    (lb : edgeValue s j ≤ n) (ub : n < edgeValue s (j+1)) : logBin R n = j := by
  rw [edgeValue_eq hs l, ideal_log hn] at lb
  have top : ¬ j+1 ≤ logBin R n := fun e => (Nat.not_le_of_lt ub) ((edgeValue_eq hs u).symm ▸ (ideal_log hn).2 e)
  omega

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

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

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

def CheckRange (P : ℕ → Prop) (start count : ℕ) : Prop := ∀ i : Fin count, P (start+i.val)

theorem CheckRange.join {P : ℕ → Prop} {start left right : ℕ} (low : CheckRange P start left)
    (high : CheckRange P (start+left) right) : CheckRange P start (left+right) := by
  intro i
  by_cases h : i.val < left
  · exact low ⟨i.val,h⟩
  · have fit := i.isLt
    have offset : start+left+(i.val-left)=start+i.val := by omega
    exact offset ▸ high ⟨i.val-left,by omega⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.Period PrimePowerAP.WordOps PrimePowerAP.Packing

def prefixTable (w V : ℕ) (ps : List ℕ) : ℕ := prefixW w V (sieve w V ps)

theorem prefixTable_spec {w V : ℕ} {ps : List ℕ} (hv : V < 2^w-1) (hw : 0 < w)
    (he : ps.prod = V) (hp : ∀ p ∈ ps, p.Prime) (hd : ∀ p ∈ ps, p ∣ V) {i : ℕ} (hi : i < V) :
    lane w i (prefixTable w V ps) = prefixCount V (i+1) := by
  have small : total (flag V) V < 2^w-1 := (prefix_le V V).trans_lt hv
  rw [prefixTable, sieve_eq hw ps hp hd, he, prefix_eq hw _ _ small]
  apply lane_word _ _ _ _ hi
  intro j hj
  have hc : cumulative (flag V) j ≤ j+1 := prefix_le V (j+1)
  omega

def partialRank (w T n : ℕ) : ℕ := if n=0 then 0 else lane w (n-1) T

def wholeRank (w V T n : ℕ) : ℕ :=
  (n/V)*partialRank w T V + partialRank w T (n % V)

theorem wholeRank_spec {w V T : ℕ} (hp : 0 < V)
    (ht : ∀ i < V, lane w i T = prefixCount V (i+1)) (n : ℕ) :
    wholeRank w V T n = prefixCount V n := by
  have part (v : ℕ) (hv : v ≤ V) : partialRank w T v = prefixCount V v := by
    cases v with
    | zero => simp [partialRank,prefixCount,total]
    | succ i => simpa [partialRank] using ht i (by omega)
  rw [wholeRank, part V le_rfl, part _ (Nat.mod_lt _ hp).le, ← prefix_cycles, Nat.mul_comm (n/V) V, Nat.div_add_mod]

theorem rank_progression {q V a off n : ℕ} (hq : 1 < q) (ha : a < q) (hc : a.Coprime q)
    (cop : q.Coprime V) (shift : q*(off+1) ≡ a [MOD V]) :
    Density.count q (q*V) a n =
      prefixCount V (off+Rank.rank0 q a n) - prefixCount V off := by
  have ap : 0 < a := by
    by_contra! h
    have eq : a = 0 := by omega
    subst a
    have : q = 1 := by simpa using hc
    omega
  have modq (j : ℕ) : Nat.mod (q*j+a) q = a :=
    (Nat.mul_add_mod _ _ _).trans (mod_of_lt ha)
  have good (j : ℕ) : (q*j+a).Coprime (q*V) ↔ (off+j+1).Coprime V := by
    have cq : (q*j+a).Coprime q := by
      change (q*j+a).gcd q = 1
      rw [Nat.gcd_comm, Nat.gcd_rec]
      change (Nat.mod (q*j+a) q).gcd q = 1
      rw [modq]; exact hc
    have e : q*(off+j+1) ≡ q*j+a [MOD V] := by
      rw [show q*(off+j+1) = q*j+q*(off+1) by ring]
      exact shift.add_left _
    have g : V.gcd (q*(off+j+1)) = V.gcd (q*j+a) := by
      rw [Nat.gcd_rec V (q*(off+j+1)), Nat.gcd_rec V (q*j+a), e]
    rw [Nat.coprime_mul_iff_right, and_iff_right cq]
    change (q*j+a).gcd V = 1 ↔ _
    rw [Nat.gcd_comm (q*j+a) V, ← g, Nat.gcd_comm V]
    exact (Nat.coprime_mul_iff_left.trans (and_iff_right cop))
  let K := Rank.rank0 q a n
  have bound (j : ℕ) : j < K ↔ q*j+a ≤ n := by
    change j < (n+q-a)/q ↔ _
    rw [show (j < (n+q-a)/q) ↔ j+1 ≤ (n+q-a)/q by omega,
      Nat.le_div_iff_mul_le (by omega : 0 < q), Nat.add_mul, Nat.one_mul, Nat.mul_comm j q]
    omega
  have cards : Density.count q (q*V) a n =
      ((range K).filter fun j => (off+j+1).Coprime V).card := by
    change ((Icc 1 ⌊(n:ℝ)⌋₊).filter _).card = _
    rw [Nat.floor_natCast]
    symm
    apply card_bij (fun j _ => q*j+a)
    · intro j hj
      obtain ⟨hj,hg⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,(bound j).mp (mem_range.mp hj)⟩,
        (good j).mpr hg,modq j⟩
    · intro i _ j _ he
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (by omega : q*i=q*j)
    · intro m hm
      obtain ⟨hI,hg,hr⟩ := mem_filter.mp hm
      change m % q = a at hr
      have he : q*(m/q)+a=m := by simpa only [hr] using Nat.div_add_mod m q
      refine ⟨m/q,mem_filter.mpr ⟨mem_range.mpr ((bound _).mpr ?_), (good _).mp ?_⟩,he⟩
      · rw [he]
        exact (mem_Icc.mp hI).2
      · rwa [he]
  have add : prefixCount V (off+K) = prefixCount V off +
      ((range K).filter fun j => (off+j+1).Coprime V).card := by
    unfold prefixCount total flag
    rw [sum_range_add]
    congr 1
    simp [sum_boole]
  rw [cards]
  change _ = prefixCount V (off+K) - prefixCount V off
  omega

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

def savedNatural (n : ℕ) (value : {v : ℕ // v=n} := by
    refine ⟨?number,?agreement⟩
    case agreement => conv => rhs; whnf) : {v : ℕ // v=n} := value

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.LogShort

theorem end_rank {q a d r w : ℕ} {f : ℕ → ℕ → ℕ} (correct : Rank.RankCorrect q w f)
    (hw : w ∣ wheel) (hW : wheel ∣ w^3) (hr : r < q) (hc : r.Coprime q)
    (hd : d.Coprime q) (hmod : Nat.mod (d*r) q = a) (t : ℝ) :
    LogAbel.count (roughHit q a d) t = (f r ⌊t⌋₊ : ℝ) := by
  have copy (n : ℕ) : n.Coprime wheel ↔ n.Coprime w :=
    ⟨fun h => h.coprime_dvd_right hw, fun h => (h.pow_right 3).coprime_dvd_right hW⟩
  have sets : Density.points q wheel r t = Density.points q w r (⌊t⌋₊ : ℕ) := by
    ext n
    simp only [Density.points, Finset.mem_filter, Nat.floor_natCast, copy]
  rw [count_hit hr hd hmod]
  exact_mod_cast (congrArg Finset.card sets).trans (correct r hr hc ⌊t⌋₊)

theorem countedTerm_from_rank {q a d r w : ℕ} {f : ℕ → ℕ → ℕ} (correct : Rank.RankCorrect q w f)
    (hw : w ∣ wheel) (hW : wheel ∣ w^3) (hr : r < q) (hc : r.Coprime q)
    (hd : d.Coprime q) (hmod : Nat.mod (d*r) q = a) (B x : ℕ) (ρ : ℝ) :
    countedTerm q a B x d ρ =
      Real.log x * f r (x/d) - Real.log ((d:ℝ)*B)*f r B - ρ*((x:ℝ)/d-B) := by
  rw [countedTerm, end_rank correct hw hW hr hc hd hmod, end_rank correct hw hW hr hc hd hmod,
    Nat.floor_div_natCast, Nat.floor_natCast, Nat.floor_natCast]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.LogShort PrimePowerAP.Long
open PrimePowerAP.WheelCertificate
open scoped ArithmeticFunction.Moebius
noncomputable section

def longCenter (q a B x : ℕ) (ρ : ℝ) : ℝ :=
  ∑ d ∈ divs B x, (μ d : ℝ)*countedTerm q a B x d ρ

def logBudget (B x : ℕ) : ℝ :=
  ∑ d ∈ nonzeroDivs B x, Real.log (((x:ℝ)/d)/B)

theorem long_error {q a B x : ℕ} {ρ E : ℝ} (hq : 0 < q) (hdiv : q ∣ wheel)
    (ha : a < q) (hc : a.Coprime q) (den : Density.ErrorBound q wheel ρ E) (bp : 0 < B) :
    |(∑ n ∈ (range (x+1)).filter (fun n => Nat.mod n q = a), long B n) -
      longCenter q a B x ρ| ≤ E*logBudget B x := by
  rw [sum_eq q B a x bp, longCenter, ← sum_sub_distrib, logBudget, mul_sum]
  calc
    _ ≤ ∑ d ∈ divs B x, |(μ d : ℝ)*(∑ m ∈ mults q B x d a, Real.log (d*m:ℕ)) -
        (μ d : ℝ)*countedTerm q a B x d ρ| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ divs B x, if μ d ≠ 0 then E*Real.log (((x:ℝ)/d)/B) else 0 := by
      apply sum_le_sum
      intro d hd
      by_cases hz : μ d = 0
      · simp [hz]
      · rw [ite_eq_left hz, ← mul_sub, abs_mul]
        have one : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
        exact (mul_le_of_le_one_left (abs_nonneg _) one).trans (counted_row hq hdiv ha hc den bp hd)
    _ = _ := by rw [← sum_filter]; rfl

namespace SourceLongBoundsDetails
end SourceLongBoundsDetails
open SourceLongBoundsDetails

private def SourceLongBoundsDetails.dyadicCost (d : ℕ) : ℕ := if 1000 ≤ d then 0 else (999/d).log2+1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceLongBoundsDetails.dyadic_coverCertificate : PLift (∀ d : Fin 1001, 0 < d.val → 1000 ≤ d.val*2^dyadicCost d.val) :=
  ⟨by
  decide +kernel⟩

private theorem SourceLongBoundsDetails.dyadic_cover : ∀ d : Fin 1001, 0 < d.val → 1000 ≤ d.val*2^dyadicCost d.val := SourceLongBoundsDetails.dyadic_coverCertificate.down

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem SourceLongBoundsDetails.dyadic_total :
    ∑ d ∈ (range 1001).filter (fun d => 0 < d ∧ d.Coprime wheel), dyadicCost d = 309 := by
  decide +kernel

/-- A uniform bound on the integral error throughout the frozen interval. -/
theorem logBudget_upper {x : ℕ} (hx : 0 < x) (hu : x ≤ 10^12) :
    logBudget (10^9) x ≤ 309*Real.log 2 := by
  let s := (range 1001).filter (fun d => 0 < d ∧ d.Coprime wheel)
  have sub : nonzeroDivs (10^9) x ⊆ s := by
    intro d hd
    obtain ⟨hI,hc⟩ := mem_filter.mp (mem_filter.mp hd).1
    obtain ⟨hl,ht⟩ := mem_Icc.mp hI
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hl,hc⟩
  have cost (d : ℕ) (hd : d ∈ s) :
      Real.log (((x:ℝ)/d)/(10^9:ℕ)) ≤ (dyadicCost d : ℝ)*Real.log 2 := by
    obtain ⟨hr,dp,_⟩ := mem_filter.mp hd
    have cover := dyadic_cover ⟨d,mem_range.mp hr⟩ dp
    have cr : (1000:ℝ) ≤ (d:ℝ)*2^dyadicCost d := by exact_mod_cast cover
    have dr : (0:ℝ) < d := by exact_mod_cast dp
    have xr : (x:ℝ) ≤ 10^12 := by exact_mod_cast hu
    have val : ((x:ℝ)/d)/(10^9:ℕ) ≤ (2:ℝ)^dyadicCost d := by
      push_cast
      apply (div_le_iff₀ (by norm_num : (0:ℝ) < 1000000000)).2
      apply (div_le_iff₀ dr).2
      nlinarith only [cr,xr]
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) val
  have sumCost : ∑ d ∈ s, (dyadicCost d : ℝ) = 309 := by exact_mod_cast dyadic_total
  calc
    logBudget (10^9) x ≤ ∑ d ∈ nonzeroDivs (10^9) x, (dyadicCost d : ℝ)*Real.log 2 :=
      sum_le_sum fun d hd => cost d (sub hd)
    _ ≤ ∑ d ∈ s, (dyadicCost d : ℝ)*Real.log 2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
    _ = _ := by rw [← sum_mul, sumCost]

/-- Combine the short convolution with the corrected long-factor count. -/
theorem psi_from_budget {R : ℕ+} {q a x j : ℕ} {ρ E t : ℝ}
    (hq : 0 < q) (hdiv : q ∣ wheel) (ha : a < q) (hc : a.Coprime q)
    (den : Density.ErrorBound q wheel ρ E) (he : 0 ≤ E) (hx : 0 < x) (hu : x ≤ 10^12)
    (ht : logBudget (10^9) x ≤ t) {bin : ℕ → ℕ} (good : BinTransfer.binGood R (10^9) bin)
    (jl : (j:ℝ)/((R:ℕ):ℝ) ≤ Real.log x) (jh : Real.log x < ((j:ℝ)+1)/((R:ℕ):ℝ)) :
    ShortMass.bound R false q (10^9) bin a j + longCenter q a (10^9) x ρ - E*t
      ≤ FiniteBand.psi q a x ∧
      FiniteBand.psi q a x ≤ ShortMass.bound R true q (10^9) bin a j +
        longCenter q a (10^9) x ρ + E*t + 13*Real.log x := by
  let f := (range (x+1)).filter (fun n => Nat.mod n q = a)
  have hb := ShortMass.short_mass_bounds (q:=q) (c:=a) (by decide : 1 ≤ 10^9) hx good jl jh
  have hm := full_mass_bounds (10^9) q a x (by decide) hx
    (hu.trans_lt (by decide)) (hu.trans_lt (by decide))
  have sum_id : mass (10^9) q a x =
      (∑ n ∈ f, short (10^9) n)+(∑ n ∈ f, long (10^9) n) := by
    unfold mass f
    rw [mod_of_lt ha, sum_add_distrib]
  change mass (10^9) q a x ≤ FiniteBand.psi q a x ∧ FiniteBand.psi q a x ≤ mass (10^9) q a x + _ at hm
  rw [sum_id] at hm
  rw [mod_of_lt ha] at hb
  change ShortMass.bound R false q (10^9) bin a j ≤ ∑ n ∈ f, short (10^9) n ∧
    (∑ n ∈ f, short (10^9) n) ≤ ShortMass.bound R true q (10^9) bin a j at hb
  have lu := (long_error hq hdiv ha hc den (by decide : 0 < 10^9) (x:=x)).trans
    (mul_le_mul_of_nonneg_left ht he)
  change |(∑ n ∈ f, long (10^9) n) - longCenter q a (10^9) x ρ| ≤ E*t at lu
  obtain ⟨hlo,hhi⟩ := abs_le.mp lu
  exact ⟨by linarith only [hm.1,hb.1,hlo],by linarith only [hm.2,hb.2,hhi]⟩

theorem psi_from_counts {R : ℕ+} {q a x j : ℕ} {ρ E : ℝ}
    (hq : 0 < q) (hdiv : q ∣ wheel) (ha : a < q) (hc : a.Coprime q)
    (den : Density.ErrorBound q wheel ρ E) (he : 0 ≤ E) (hx : 0 < x) (hu : x ≤ 10^12)
    {bin : ℕ → ℕ} (good : BinTransfer.binGood R (10^9) bin)
    (jl : (j:ℝ)/((R:ℕ):ℝ) ≤ Real.log x) (jh : Real.log x < ((j:ℝ)+1)/((R:ℕ):ℝ)) :
    ShortMass.bound R false q (10^9) bin a j + longCenter q a (10^9) x ρ - E*(309*Real.log 2)
      ≤ FiniteBand.psi q a x ∧
      FiniteBand.psi q a x ≤ ShortMass.bound R true q (10^9) bin a j +
        longCenter q a (10^9) x ρ + E*(309*Real.log 2) + 13*Real.log x :=
  psi_from_budget hq hdiv ha hc den he hx hu (logBudget_upper hx hu) good jl jh

end
end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.Edges PrimePowerAP.TileEdges

theorem edge_even (s m : ℕ) (hm : 0< m) : atIndex s (2*m)=mul (atIndex s m) (atIndex s m) := by
  conv => lhs; rw [atIndex]
  simp only [show 2*m ≠ 0 by omega,ite_false,show 2*m/2=m by omega,
    show Nat.mod (2*m) 2=0 by change (2*m) % 2=0; omega,ite_true]

theorem edge_odd (s m : ℕ) : atIndex s (2*m+1)=mul (mul (atIndex s m) (atIndex s m)) (unit s) := by
  conv => lhs; rw [atIndex]
  simp only [show 2*m+1 ≠ 0 by omega,ite_false,show (2*m+1)/2=m by omega,
    show Nat.mod (2*m+1) 2 ≠ 0 by change (2*m+1) % 2 ≠ 0; omega]

abbrev EdgeInterval := ℕ × ℕ

def adjacentScan (s : ℕ) (test : ℕ → EdgeInterval → EdgeInterval → Bool) :
    ℕ → ℕ → EdgeInterval → EdgeInterval → Bool
  | 0,j,left,right => test j left right
  | depth+1,j,left,right =>
    let l := mul left left
    let m := mul l (unit s)
    adjacentScan s test depth (2*j) l m && adjacentScan s test depth (2*j+1) m (mul right right)

theorem adjacentScan_sound (s : ℕ) (test : ℕ → EdgeInterval → EdgeInterval → Bool) (d j : ℕ) (hj : 0< j)
    (ok : adjacentScan s test d j (atIndex s j) (atIndex s (j+1))=true) {k : ℕ}
    (lo : j*2^d≤ k) (hi : k < (j+1)*2^d) : test k (atIndex s k) (atIndex s (k+1))=true := by
  induction d generalizing j with
  | zero =>
    simp only [pow_zero,mul_one] at lo hi
    simpa only [adjacentScan,show k=j by omega] using ok
  | succ d ih =>
    simp only [adjacentScan,Bool.and_eq_true] at ok
    have a := edge_even s j hj
    have b := edge_odd s j
    have c : atIndex s (2*j+1+1)=mul (atIndex s (j+1)) (atIndex s (j+1)) := by
      rw [show 2*j+1+1=2*(j+1) by omega,edge_even _ _ (by omega)]
    have ll : 2*j*2^d=j*2^(d+1) := by rw [pow_succ]; ring
    have rr : (2*j+1+1)*2^d=(j+1)*2^(d+1) := by rw [pow_succ]; ring
    by_cases h : k < (2*j+1)*2^d
    · exact ih (2*j) (by omega) (by simpa only [a,b] using ok.1) (ll.le.trans lo) h
    · exact ih (2*j+1) (by omega) (by simpa only [b,c] using ok.2) (Nat.le_of_not_gt h) (hi.trans_le rr.ge)

def regularEdges (first last j : ℕ) (l r : EdgeInterval) : Bool :=
  if first < j ∧ j ≤ last then
    exactEdge l && exactEdge r && decide (0< up l.1 ∧ up l.1 ≤ 10^12 ∧ up l.1< up r.1)
  else true

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.TileEdges PrimePowerAP.BinTransfer

theorem rounded_edge_bounds {R : ℕ+} {p : ℕ × ℕ} {j : ℕ} (h : Covers R j p) :
    up p.1≤ ideal R j ∧ ideal R j≤ up p.2 := by
  have hs : (0:ℝ)< scale := by norm_num
  constructor
  · apply (up_le _ _).mpr
    have e : Real.exp ((j:ℝ)/(R:ℕ)) ≤ (ideal R j:ℝ) := Nat.le_ceil _
    have l := h.1.trans (mul_le_mul_of_nonneg_left e hs.le)
    have m : (p.1:ℝ) ≤ (ideal R j:ℝ)*(scale:ℝ) := by
      simpa only [mul_comm (scale:ℝ) (ideal R j:ℝ)] using l
    exact_mod_cast m
  · apply Nat.ceil_le.mpr
    have t := (up_le p.2 (up p.2)).mp le_rfl
    have r : (p.2:ℝ) ≤ (up p.2:ℝ)*scale := by exact_mod_cast t
    apply (le_of_mul_le_mul_left · hs)
    simpa only [mul_comm (scale:ℝ) (up p.2:ℝ)] using h.2.trans r

def enclosedLow (s j : ℕ) := max (10^11) (up (quick s j).1)
def enclosedEnd (s j : ℕ) := min (10^12+1) (up (quick s (j+1)).2)

theorem bin_enclosure {R : ℕ+} {s n j : ℕ} (unitOk : Covers R 1 (unit s))
    (hl : 10^11≤ n) (hu : n ≤ 10^12) (hj : logBin R n=j) :
    enclosedLow s j≤ n ∧ n< enclosedEnd s j := by
  have hn : 0< n := by omega
  have l : ideal R j≤ n := (ideal_log hn).2 hj.ge
  have u : n< ideal R (j+1) := by
    by_contra! bad
    have h := (ideal_log hn).1 bad
    omega
  simp only [enclosedLow,enclosedEnd,quick_eq]
  exact ⟨max_le hl ((rounded_edge_bounds (atIndex_covers unitOk j)).1.trans l),
    lt_min (by omega) (u.trans_le (rounded_edge_bounds (atIndex_covers unitOk (j+1))).2)⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Rank

structure CountStage (q w : ℕ) where
  count : ℕ → ℕ → ℕ
  correct : RankCorrect q w count

def CountStage.sift {q w : ℕ} (s : CountStage q w) (p z : ℕ) (hq : 0 < q)
    (hp : p.Prime) (cw : p.Coprime w) (cq : p.Coprime q) (hz : UnitInv q p z) :
    CountStage q (w*p) := ⟨step q p z s.count,extend hq hp cw cq hz s.correct⟩

def progressionOffset (V inv a : ℕ) := (inv*a+V-1) % V

def periodicStage (q V inv table : ℕ) (ps : List ℕ) (ht : table = prefixTable 14 V ps)
    (hq : 1 < q) (hv : 0 < V) (small : V < 2^14-1) (cop : q.Coprime V)
    (prod : ps.prod = V) (prime : ∀ p ∈ ps, p.Prime) (dvd : ∀ p ∈ ps, p ∣ V)
    (shift : ∀ a : Fin q, q*(progressionOffset V inv a.val+1) ≡ a.val [MOD V]) :
    CountStage q (q*V) where
  count a n :=
    let off := progressionOffset V inv a
    wholeRank 14 V table (off+rank0 q a n)-wholeRank 14 V table off
  correct := by
    intro a ha hc n
    rw [rank_progression hq ha hc cop (shift ⟨a,ha⟩)]
    have lanes (i : ℕ) (hi : i < V) : Packing.lane 14 i table = Period.prefixCount V (i+1) := by
      rw [ht]
      exact prefixTable_spec small (by decide) prod prime dvd hi
    simp only [wholeRank_spec hv lanes]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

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

def signedRank (q a x : ℕ) [NeZero q] (f : ℕ → ℕ → ℕ) : ℤ :=
  ∑ d ∈ (Icc 1 (x/10^9)).filter (fun d => d.Coprime wheel),
    shortSign d * f (multiplierResidue q d a) (x/d)

noncomputable def fixedTerm (q a x : ℕ) [NeZero q] (f : ℕ → ℕ → ℕ) (ρ : ℝ) : ℝ :=
  ∑ d ∈ divs (10^9) x, (shortSign d : ℝ) *
    (Real.log ((d:ℝ)*10^9)*f (multiplierResidue q d a) (10^9) + ρ*((x:ℝ)/d-10^9))

theorem longCenter_from_signedRank {q a w x : ℕ} [NeZero q] {f : ℕ → ℕ → ℕ}
    (correct : Rank.RankCorrect q w f) (hw : w ∣ wheel) (hW : wheel ∣ w^3)
    (hq : q ∣ wheel) (ha : a < q) (hc : a.Coprime q) (hu : x ≤ 10^12) (ρ : ℝ) :
    longCenter q a (10^9) x ρ = Real.log x*signedRank q a x f - fixedTerm q a x f ρ := by
  unfold longCenter signedRank fixedTerm divs
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have cop := Nat.Coprime.of_dvd_right hq (Finset.mem_filter.mp hd).2
  obtain ⟨hr,hc',hm⟩ := multiplierResidue_spec cop ha hc
  rw [moebius_short_divisor hd hu, countedTerm_from_rank correct hw hW hr hc' cop hm]
  push_cast
  ring

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.LogShort PrimePowerAP.Long

namespace SourceTightBudgetDetails
end SourceTightBudgetDetails
open SourceTightBudgetDetails

private def SourceTightBudgetDetails.ticks (d : ℕ) : ℕ :=
  if 1000 ≤ d then 0 else (((1000^256-1)/d^256).log2+1)

private def SourceTightBudgetDetails.ticksCheckAt (d : ℕ) : Prop := 0 < d → 1000^256 ≤ d^256*2^ticks d

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceTightBudgetDetails.ticksCheckAtPart0 : CheckRange ticksCheckAt 0 48 := by
  unfold CheckRange ticksCheckAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceTightBudgetDetails.ticksCheckAtPart48 : CheckRange ticksCheckAt 48 48 := by
  unfold CheckRange ticksCheckAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceTightBudgetDetails.ticksCheckAtPart96 : CheckRange ticksCheckAt 96 48 := by
  unfold CheckRange ticksCheckAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceTightBudgetDetails.ticksCheckAtPart144 : CheckRange ticksCheckAt 144 48 := by
  unfold CheckRange ticksCheckAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceTightBudgetDetails.ticksCheckAtPart192 : CheckRange ticksCheckAt 192 48 := by
  unfold CheckRange ticksCheckAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceTightBudgetDetails.ticksCheckAtPart240 : CheckRange ticksCheckAt 240 48 := by
  unfold CheckRange ticksCheckAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceTightBudgetDetails.ticksCheckAtPart288 : CheckRange ticksCheckAt 288 48 := by
  unfold CheckRange ticksCheckAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceTightBudgetDetails.ticksCheckAtPart336 : CheckRange ticksCheckAt 336 48 := by
  unfold CheckRange ticksCheckAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceTightBudgetDetails.ticksCheckAtPart384 : CheckRange ticksCheckAt 384 48 := by
  unfold CheckRange ticksCheckAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceTightBudgetDetails.ticksCheckAtPart432 : CheckRange ticksCheckAt 432 48 := by
  unfold CheckRange ticksCheckAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceTightBudgetDetails.ticksCheckAtPart480 : CheckRange ticksCheckAt 480 48 := by
  unfold CheckRange ticksCheckAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceTightBudgetDetails.ticksCheckAtPart528 : CheckRange ticksCheckAt 528 48 := by
  unfold CheckRange ticksCheckAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceTightBudgetDetails.ticksCheckAtPart576 : CheckRange ticksCheckAt 576 48 := by
  unfold CheckRange ticksCheckAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceTightBudgetDetails.ticksCheckAtPart624 : CheckRange ticksCheckAt 624 48 := by
  unfold CheckRange ticksCheckAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceTightBudgetDetails.ticksCheckAtPart672 : CheckRange ticksCheckAt 672 48 := by
  unfold CheckRange ticksCheckAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceTightBudgetDetails.ticksCheckAtPart720 : CheckRange ticksCheckAt 720 48 := by
  unfold CheckRange ticksCheckAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceTightBudgetDetails.ticksCheckAtPart768 : CheckRange ticksCheckAt 768 48 := by
  unfold CheckRange ticksCheckAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceTightBudgetDetails.ticksCheckAtPart816 : CheckRange ticksCheckAt 816 48 := by
  unfold CheckRange ticksCheckAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceTightBudgetDetails.ticksCheckAtPart864 : CheckRange ticksCheckAt 864 48 := by
  unfold CheckRange ticksCheckAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceTightBudgetDetails.ticksCheckAtPart912 : CheckRange ticksCheckAt 912 48 := by
  unfold CheckRange ticksCheckAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceTightBudgetDetails.ticksCheckAtPart960 : CheckRange ticksCheckAt 960 41 := by
  unfold CheckRange ticksCheckAt
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem SourceTightBudgetDetails.tick_cover :
    ∀ d : Fin 1001, 0 < d.val → 1000^256 ≤ d.val^256*2^ticks d.val := by
  intro d
  have total : CheckRange ticksCheckAt 0 1001 :=
    (CheckRange.join (CheckRange.join (CheckRange.join (CheckRange.join ticksCheckAtPart0 ticksCheckAtPart48) (CheckRange.join ticksCheckAtPart96 (CheckRange.join ticksCheckAtPart144 ticksCheckAtPart192))) (CheckRange.join (CheckRange.join ticksCheckAtPart240 ticksCheckAtPart288) (CheckRange.join ticksCheckAtPart336 (CheckRange.join ticksCheckAtPart384 ticksCheckAtPart432)))) (CheckRange.join (CheckRange.join (CheckRange.join ticksCheckAtPart480 ticksCheckAtPart528) (CheckRange.join ticksCheckAtPart576 (CheckRange.join ticksCheckAtPart624 ticksCheckAtPart672))) (CheckRange.join (CheckRange.join ticksCheckAtPart720 (CheckRange.join ticksCheckAtPart768 ticksCheckAtPart816)) (CheckRange.join ticksCheckAtPart864 (CheckRange.join ticksCheckAtPart912 ticksCheckAtPart960)))))
  simpa only [ticksCheckAt,Nat.zero_add] using total d

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem SourceTightBudgetDetails.tick_sum :
    ∑ d ∈ (range 1001).filter (fun d => 0 < d ∧ d.Coprime wheel), ticks d = 57221 := by
  decide +kernel

theorem logBudget_155 {x : ℕ} (hx : 0 < x) (hu : x ≤ 10^12) :
    logBudget (10^9) x ≤ 155 := by
  let s := (range 1001).filter (fun d => 0 < d ∧ d.Coprime wheel)
  have sub : nonzeroDivs (10^9) x ⊆ s := by
    intro d hd
    obtain ⟨hI,hc⟩ := mem_filter.mp (mem_filter.mp hd).1
    obtain ⟨hl,ht⟩ := mem_Icc.mp hI
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hl,hc⟩
  have cost (d : ℕ) (hd : d ∈ s) :
      256*Real.log (((x:ℝ)/d)/(10^9:ℕ)) ≤ (ticks d : ℝ)*Real.log 2 := by
    obtain ⟨hr,dp,_⟩ := mem_filter.mp hd
    have cover := tick_cover ⟨d,mem_range.mp hr⟩ dp
    have cr : (1000:ℝ)^256 ≤ (d:ℝ)^256*2^ticks d := by exact_mod_cast cover
    have dr : 0 < (d:ℝ) := by exact_mod_cast dp
    have xr : (x:ℝ) ≤ 10^12 := by exact_mod_cast hu
    have val : ((x:ℝ)/d)/(10^9:ℕ) ≤ 1000/d := by
      push_cast
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ (by norm_num)).2 (by linarith only [xr])) dr.le
    have power : (((x:ℝ)/d)/(10^9:ℕ))^256 ≤ (2:ℝ)^ticks d := by
      refine (pow_le_pow_left₀ (by positivity) val 256).trans ?_
      rw [div_pow, div_le_iff₀ (pow_pos dr _), mul_comm]
      exact cr
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) power
  have total : ∑ d ∈ s, (ticks d : ℝ) = 57221 := by exact_mod_cast tick_sum
  have h : 256*logBudget (10^9) x ≤ 57221*Real.log 2 := by
    rw [logBudget, mul_sum]
    calc
      _ ≤ ∑ d ∈ nonzeroDivs (10^9) x, (ticks d : ℝ)*Real.log 2 := sum_le_sum fun d hd => cost d (sub hd)
      _ ≤ ∑ d ∈ s, (ticks d : ℝ)*Real.log 2 :=
        sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
      _ = _ := by rw [← sum_mul,total]
  linarith only [h, Real.log_two_lt_d9]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer

structure BandLayout (R : ℕ+) where
  seed : ℕ
  first : ℕ
  last : ℕ
  before : ℕ
  after : ℕ
  unitOk : Covers R 1 (unit seed)
  first_eq : logBin R (10^11)=first
  last_eq : logBin R (10^12)=last

namespace BandLayout

def start {R : ℕ+} (g : BandLayout R) (s : Fin 3) := if s=0 then 0 else if s=1 then g.before else g.after
def part {R : ℕ+} (g : BandLayout R) (t : ℕ) : Fin 3 := if t< g.before then 0 else if t< g.after then 1 else 2
def length {R : ℕ+} (g : BandLayout R) (p : Fin 4) (s : Fin 3) :=
  if s=0 then g.before-1 else if s=1 then g.after-g.before-1 else (g.last-g.first-p.val)/4-g.after
def firstBin {R : ℕ+} (g : BandLayout R) (p : Fin 4) (s : Fin 3) := g.first+p.val+4*g.start s

theorem locate {R : ℕ+} (g : BandLayout R) {n : ℕ} (lo : 10^11≤ n) (hi : n ≤ 10^12) :
    ∃ (p : Fin 4) (s : Fin 3) (i : ℕ), i≤ g.length p s ∧ g.firstBin p s+4*i=logBin R n := by
  let j := logBin R n
  have low : g.first≤ j := g.first_eq ▸ PackedPower.logBin_mono R (by decide) lo
  have high : j≤ g.last := g.last_eq ▸ PackedPower.logBin_mono R (by omega) hi
  let d := j-g.first
  let p : Fin 4 := ⟨d % 4,Nat.mod_lt _ (by decide)⟩
  let s := g.part (d/4)
  have b : g.start s≤ d/4 := by dsimp only [s,part]; split_ifs <;> simp [start] <;> omega
  refine ⟨p,s,d/4-g.start s,?_,?_⟩
  · dsimp only [s,part]
    split_ifs <;> simp [length,start] <;> dsimp only [p,d] at * <;> omega
  · have div := Nat.mod_add_div d 4
    change g.first+d % 4+4*g.start s+4*(d/4-g.start s)=j
    dsimp only [d] at *
    omega

end BandLayout

set_option maxRecDepth 50000 in
def bandLayout131072 : BandLayout 131072 where
  seed := seed131072
  first := 3319848
  last := 3621653
  before := 32762
  after := 32774
  unitOk := unit131072
  first_eq := by apply edgeValue_bin unit131072 (by decide) <;> decide +kernel
  last_eq := by apply edgeValue_bin unit131072 (by decide) <;> decide +kernel

set_option maxRecDepth 50000 in
def bandLayout262144 : BandLayout 262144 where
  seed := seed262144
  first := 6639697
  last := 7243306
  before := 65528
  after := 65540
  unitOk := unit262144
  first_eq := by apply edgeValue_bin unit262144 (by decide) <;> decide +kernel
  last_eq := by apply edgeValue_bin unit262144 (by decide) <;> decide +kernel

set_option maxRecDepth 50000 in
def bandLayout524288 : BandLayout 524288 where
  seed := seed524288
  first := 13279395
  last := 14486612
  before := 131062
  after := 131074
  unitOk := unit524288
  first_eq := by apply edgeValue_bin unit524288 (by decide) <;> decide +kernel
  last_eq := by apply edgeValue_bin unit524288 (by decide) <;> decide +kernel

set_option maxRecDepth 50000 in
def bandLayout1048576 : BandLayout 1048576 where
  seed := seed1048576
  first := 26558790
  last := 28973225
  before := 262132
  after := 262144
  unitOk := unit1048576
  first_eq := by apply edgeValue_bin unit1048576 (by decide) <;> decide +kernel
  last_eq := by apply edgeValue_bin unit1048576 (by decide) <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.Long

namespace SourceCenterIntervalDetails
end SourceCenterIntervalDetails
open SourceCenterIntervalDetails

private abbrev SourceCenterIntervalDetails.B : ℕ := 10^9
private abbrev SourceCenterIntervalDetails.precision : ℕ := 2^40

def logDown (n : ℕ) : ℚ := (⌊(precision : ℚ)*logLower n⌋ : ℤ) / (precision : ℚ)
def logUp (n : ℕ) : ℚ := (⌈(precision : ℚ)*logUpper n⌉ : ℤ) / (precision : ℚ)

theorem rounded_log {n : ℕ} (hn : 0 < n) :
    (logDown n : ℝ) ≤ Real.log n ∧ Real.log n ≤ (logUp n : ℝ) := by
  have l : logDown n ≤ logLower n := (div_le_iff₀ (by norm_num)).2
    (by simpa only [mul_comm (logLower n)] using Int.floor_le ((precision : ℚ)*logLower n))
  have u : logUpper n ≤ logUp n := (le_div_iff₀ (by norm_num)).2
    (by simpa only [mul_comm (logUpper n)] using Int.le_ceil ((precision : ℚ)*logUpper n))
  exact ⟨(show (logDown n : ℝ) ≤ (logLower n : ℝ) by exact_mod_cast l).trans (log_bounds hn).1,
    (log_bounds hn).2.trans (show (logUpper n : ℝ) ≤ (logUp n : ℝ) by exact_mod_cast u)⟩

def logTerm (upper : Bool) (z : ℤ) (n : ℕ) : ℚ :=
  z * (if upper = decide (0 ≤ z) then logUp n else logDown n)

theorem logTerm_spec (z : ℤ) {n : ℕ} (hn : 0 < n) :
    (logTerm false z n : ℝ) ≤ z*Real.log n ∧ z*Real.log n ≤ (logTerm true z n : ℝ) := by
  obtain ⟨hl,hu⟩ := rounded_log hn
  by_cases h : 0 ≤ z
  · have hz : 0 ≤ (z:ℝ) := by exact_mod_cast h
    simp only [logTerm, decide_eq_true h, Bool.false_eq_true, ite_false, ite_true]
    push_cast
    exact ⟨mul_le_mul_of_nonneg_left hl hz,mul_le_mul_of_nonneg_left hu hz⟩
  · have hz : (z:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h)
    simp only [logTerm, decide_eq_false h, Bool.true_eq_false, ite_false, ite_true]
    push_cast
    exact ⟨mul_le_mul_of_nonpos_left hu hz,mul_le_mul_of_nonpos_left hl hz⟩

def fixedEnd (upper : Bool) (q a x d : ℕ) [NeZero q] (f : ℕ → ℕ → ℕ) (ρ : ℚ) : ℚ :=
  logTerm upper (-(shortSign d * f (multiplierResidue q d a) B)) (d*B) -
    shortSign d * ρ * ((x:ℚ)/d-B)

def centerEnd (upper : Bool) (q a x : ℕ) [NeZero q] (f : ℕ → ℕ → ℕ) (ρ : ℚ) : ℚ :=
  logTerm upper (signedRank q a x f) x + ∑ d ∈ divs B x, fixedEnd upper q a x d f ρ

theorem center_bounds_of_rank_log {q a w x : ℕ} [NeZero q] {f : ℕ → ℕ → ℕ} (correct : Rank.RankCorrect q w f)
    (hw : w ∣ LogShort.wheel) (hW : LogShort.wheel ∣ w^3) (hq : q ∣ LogShort.wheel)
    (ha : a < q) (hc : a.Coprime q) (hu : x ≤ 10^12) (ρ : ℚ) {lo hi : ℚ}
    (lr : (lo : ℝ) ≤ (signedRank q a x f : ℝ) * Real.log x)
    (ur : (signedRank q a x f : ℝ) * Real.log x ≤ hi) :
    ((lo+∑ d ∈ divs B x, fixedEnd false q a x d f ρ:ℚ):ℝ) ≤ longCenter q a B x ρ ∧
      longCenter q a B x ρ ≤ ((hi+∑ d ∈ divs B x, fixedEnd true q a x d f ρ:ℚ):ℝ) := by
  rw [longCenter_from_signedRank correct hw hW hq ha hc hu]
  let t (d : ℕ) : ℝ := -(shortSign d : ℝ) *
    (Real.log ((d:ℝ)*B)*f (multiplierResidue q d a) B + ρ*((x:ℝ)/d-B))
  have hfixed : -fixedTerm q a x f (ρ:ℝ) = ∑ d ∈ divs B x, t d := by
    unfold fixedTerm t
    rw [← sum_neg_distrib]
    simp only [neg_mul, B, Nat.cast_pow, Nat.cast_ofNat]
  have term (d : ℕ) (hd : d ∈ divs B x) :
      (fixedEnd false q a x d f ρ : ℝ) ≤ t d ∧ t d ≤ (fixedEnd true q a x d f ρ : ℝ) := by
    have dp : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
    obtain ⟨hl,hh⟩ := logTerm_spec (-(shortSign d * f (multiplierResidue q d a) B)) (mul_pos dp (by decide : 0 < B))
    unfold fixedEnd t
    push_cast at hl hh ⊢
    have eqn (s m y z : ℝ) : -s*(y*m+z) = -(s*m)*y-s*z := by ring
    rw [eqn, ← mul_assoc]
    exact ⟨sub_le_sub_right hl _,sub_le_sub_right hh _⟩
  rw [sub_eq_add_neg,hfixed,mul_comm (Real.log x)]
  push_cast
  constructor
  · exact add_le_add lr (sum_le_sum fun d hd => (term d hd).1)
  · exact add_le_add ur (sum_le_sum fun d hd => (term d hd).2)

theorem centerEnd_spec {q a w x : ℕ} [NeZero q] {f : ℕ → ℕ → ℕ} (correct : Rank.RankCorrect q w f)
    (hw : w ∣ LogShort.wheel) (hW : LogShort.wheel ∣ w^3) (hq : q ∣ LogShort.wheel)
    (ha : a < q) (hc : a.Coprime q) (hx : 0 < x) (hu : x ≤ 10^12) (ρ : ℚ) :
    (centerEnd false q a x f ρ : ℝ) ≤ longCenter q a B x ρ ∧
      longCenter q a B x ρ ≤ (centerEnd true q a x f ρ : ℝ) := by
  obtain ⟨lr,ur⟩ := logTerm_spec (signedRank q a x f) hx
  exact center_bounds_of_rank_log correct hw hW hq ha hc hu ρ lr ur

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.BinTransfer PrimePowerAP.Boxes

def pointLow (R : ℕ+) (q a x : ℕ) [NeZero q] (f : ℕ → ℕ → ℕ) (ρ E : ℚ) (b : Box) : ℚ :=
  (b.lo : ℚ)/(840*(R:ℕ)) + centerEnd false q a x f ρ - E*155

def pointHigh (R : ℕ+) (q a x : ℕ) [NeZero q] (f : ℕ → ℕ → ℕ) (ρ E : ℚ) (b : Box) : ℚ :=
  (b.hi : ℚ)/(840*(R:ℕ)) + centerEnd true q a x f ρ + E*155 + 13*logUp x

theorem point_bounds {R : ℕ+} {q a w x j : ℕ} [NeZero q] {f : ℕ → ℕ → ℕ} {ρ E : ℚ}
    (hf : Rank.RankCorrect q w f) (hw : w ∣ LogShort.wheel) (hW : LogShort.wheel ∣ w^3)
    (hq : q ∣ LogShort.wheel) (ha : a < q) (hc : a.Coprime q)
    (den : Density.ErrorBound q LogShort.wheel (ρ:ℝ) (E:ℝ)) (he : 0 ≤ E)
    (hx : 0 < x) (hu : x ≤ 10^12) (hj : logBin R x = j) {b : Box}
    (hb : b = ShortInt.shortBox R q (10^9) a j) :
    (pointLow R q a x f ρ E b : ℝ) ≤ FiniteBand.psi q a x ∧
      FiniteBand.psi q a x ≤ (pointHigh R q a x f ρ E b : ℝ) := by
  obtain ⟨hl,hh⟩ := logBin_bounds R hx
  rw [hj] at hl hh
  have h := psi_from_budget (NeZero.pos q) hq ha hc den (by exact_mod_cast he) hx hu
    (logBudget_155 hx hu) (logBin_good R _) hl hh
  obtain ⟨lb,ub⟩ := ShortInt.endpoints R q (10^9) a j
  rw [← hb] at lb ub
  have hr : 0 < (R:ℕ) := R.2
  have pos : 0 < 840*((R:ℕ):ℝ) := by positivity
  have L : (b.lo:ℝ)/(840*((R:ℕ):ℝ)) = ShortMass.bound R false q (10^9) (logBin R) a j := by
    rw [lb]; field_simp
  have H : (b.hi:ℝ)/(840*((R:ℕ):ℝ)) = ShortMass.bound R true q (10^9) (logBin R) a j := by
    rw [ub]; field_simp
  obtain ⟨cl,ch⟩ := centerEnd_spec hf hw hW hq ha hc hx hu ρ
  unfold pointLow pointHigh
  push_cast
  rw [L,H]
  obtain ⟨_,lu⟩ := rounded_log hx
  constructor <;> linarith only [cl,ch,h.1,h.2,lu]

theorem point_cell {q a l n u : ℕ} {lower upper : ℚ} (hl : l ≤ n) (hu : n ≤ u)
    (lo : (lower : ℝ) ≤ FiniteBand.psi q a l) (hi : FiniteBand.psi q a u ≤ (upper : ℝ))
    (a₀ : (u:ℚ)/q.totient-lower ≤ 4*l.sqrt) (a₁ : upper-(l:ℚ)/q.totient ≤ 4*l.sqrt) :
    |FiniteBand.psi q a n - (n:ℝ)/q.totient| ≤ 4*Real.sqrt n := by
  have low := lo.trans (FiniteBand.psi_mono q a hl)
  have high := (FiniteBand.psi_mono q a hu).trans hi
  have s : (l.sqrt : ℝ) ≤ Real.sqrt n :=
    Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt (by exact_mod_cast hl))
  have left : (l:ℝ)/q.totient ≤ (n:ℝ)/q.totient :=
    div_le_div_of_nonneg_right (by exact_mod_cast hl) (Nat.cast_nonneg _)
  have right : (n:ℝ)/q.totient ≤ (u:ℝ)/q.totient :=
    div_le_div_of_nonneg_right (by exact_mod_cast hu) (Nat.cast_nonneg _)
  have al : (((u:ℚ)/q.totient-lower:ℚ):ℝ) ≤ ((4*l.sqrt:ℚ):ℝ) := Rat.cast_le.mpr a₀
  have ah : ((upper-(l:ℚ)/q.totient:ℚ):ℝ) ≤ ((4*l.sqrt:ℚ):ℝ) := Rat.cast_le.mpr a₁
  push_cast at al ah
  exact abs_le.mpr ⟨by linarith only [low,right,al,s],by linarith only [high,left,ah,s]⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.LogShort PrimePowerAP.Long

def RankBand (q limit : ℕ) (f : ℕ → ℕ → ℕ) (ρ D : ℚ) : Prop :=
  ∀ a < q, a.Coprime q → ∀ n ≤ limit, |(f a n:ℚ)-ρ*n| ≤ D

theorem rankBand_from_grid {q limit stride cells : ℕ} {f : ℕ → ℕ → ℕ} {ρ e D : ℚ}
    (hs : 0 < stride) (hc : limit ≤ stride*cells) (hr : 0 ≤ ρ) (budget : e+ρ*stride ≤ D)
    (mono : ∀ a < q, a.Coprime q → Monotone (f a))
    (data : ∀ a < q, a.Coprime q → ∀ i ≤ cells, |(f a (stride*i):ℚ)-ρ*(stride*i:ℕ)| ≤ e) :
    RankBand q limit f ρ D := by
  intro a ha cop n hn
  let i := n/stride
  have il : i ≤ cells := (Nat.div_le_div_right (hn.trans hc)).trans (by
    rw [Nat.mul_div_cancel_left _ hs])
  have lo : stride*i ≤ n := Nat.mul_div_le _ _
  by_cases ends : n = stride*i
  · rw [ends]
    exact (data a ha cop i il).trans (by nlinarith only [budget,mul_nonneg hr (Nat.cast_nonneg stride)])
  · have eqn := Nat.mod_add_div n stride
    have rem := Nat.mod_lt n hs
    have hi : n ≤ stride*(i+1) := by dsimp only [i]; rw [Nat.mul_succ]; omega
    have nxt : i+1 ≤ cells := by
      by_contra! h
      have eqi : i=cells := by omega
      exact ends (le_antisymm (eqi ▸ hn.trans hc) lo)
    have left := (abs_le.mp (data a ha cop i il)).1
    have right := (abs_le.mp (data a ha cop (i+1) nxt)).2
    have ml : (f a (stride*i):ℚ) ≤ f a n := by exact_mod_cast mono a ha cop lo
    have mu : (f a n:ℚ) ≤ f a (stride*(i+1)) := by exact_mod_cast mono a ha cop hi
    have h₀ : ρ*(stride*i:ℕ) ≤ ρ*n := mul_le_mul_of_nonneg_left (by exact_mod_cast lo) hr
    have h₁ : ρ*(n:ℚ) ≤ ρ*(stride*(i+1):ℕ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hr
    have gap : ρ*(stride*(i+1):ℕ) = ρ*(stride*i:ℕ)+ρ*stride := by push_cast; ring
    exact abs_le.mpr ⟨by linarith only [left,ml,h₁,gap,budget],by linarith only [right,mu,h₀,gap,budget]⟩

def rankModel (q a x : ℕ) [NeZero q] (f : ℕ → ℕ → ℕ) (ρ : ℚ) : ℚ :=
  ∑ d ∈ divs (10^9) x, if d=1 then (f (multiplierResidue q d a) (x/d):ℚ) else -ρ*(x/d:ℕ)

def tailDivs (x : ℕ) := (divs (10^9) x).filter (fun d => d ≠ 1)

namespace SourceRankBandDetails
end SourceRankBandDetails
open SourceRankBandDetails

private noncomputable def SourceRankBandDetails.first_roughCertificate : PLift (∀ d : Fin 43, d.val ≠ 1 → ¬ d.val.Coprime wheel) :=
  ⟨by decide +kernel⟩

private theorem SourceRankBandDetails.first_rough : ∀ d : Fin 43, d.val ≠ 1 → ¬ d.val.Coprime wheel := SourceRankBandDetails.first_roughCertificate.down

theorem signedRank_band {q a x : ℕ} [NeZero q] {f : ℕ → ℕ → ℕ} {ρ D : ℚ}
    (hq : q ∣ wheel) (ha : a < q) (cop : a.Coprime q) (hu : x ≤ 10^12)
    (band : RankBand q (10^12/43) f ρ D) :
    |(signedRank q a x f:ℚ)-rankModel q a x f ρ| ≤ (tailDivs x).card*D := by
  have ht : ((tailDivs x).card:ℚ)*D = ∑ d ∈ divs (10^9) x, if d=1 then 0 else D := by
    simp [tailDivs,sum_ite]
  have asSum : signedRank q a x f = ∑ d ∈ divs (10^9) x,
      shortSign d * (f (multiplierResidue q d a) (x/d):ℤ) := rfl
  rw [ht,asSum,rankModel]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d hd
  by_cases h : d=1
  · simp [h,shortSign]
  · have good := (mem_filter.mp hd).2
    have big : 43 ≤ d := by
      by_contra! small
      exact first_rough ⟨d,small⟩ h good
    have lim : x/d ≤ 10^12/43 := (Nat.div_le_div_right hu).trans (Nat.div_le_div_left big (by decide))
    obtain ⟨hr,hrc,_⟩ := multiplierResidue_spec (Nat.Coprime.of_dvd_right hq good) ha cop
    have b := band _ hr hrc _ lim
    simp only [shortSign,h,ite_false,Int.cast_neg,Int.cast_one,neg_mul,one_mul,neg_sub_neg]
    simpa only [abs_sub_comm] using b

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.LogShort PrimePowerAP.Long PrimePowerAP.BinTransfer

namespace SourceSmoothTailDetails
end SourceSmoothTailDetails
open SourceSmoothTailDetails

private abbrev SourceSmoothTailDetails.B : ℕ := 10^9

theorem rankBand_of_uniform {q w lim : ℕ} {f : ℕ → ℕ → ℕ} {ρ E : ℚ}
    (hf : Rank.RankCorrect q w f) (hw : w ∣ wheel) (hW : wheel ∣ w^3)
    (den : Density.ErrorBound q wheel (ρ:ℝ) (E:ℝ)) : RankBand q lim f ρ E := by
  intro a ha hc n _
  have same (m : ℕ) : m.Coprime wheel ↔ m.Coprime w :=
    ⟨fun h => h.coprime_dvd_right hw,fun h => (h.pow_right 3).coprime_dvd_right hW⟩
  have points : Density.points q wheel a (n:ℝ) = Density.points q w a (n:ℝ) := by
    ext m
    simp only [Density.points,mem_filter,same]
  have eqn : Density.count q wheel a (n:ℝ) = f a n := (congrArg card points).trans (hf a ha hc n)
  have bound := den a ha hc n (Nat.cast_nonneg _)
  rw [eqn] at bound
  exact_mod_cast bound

def fixedSlope (b : ℕ) : ℚ := ∑ d ∈ divs B (b*B), (shortSign d:ℚ)/d

def fixedOffset (upper : Bool) (q a b : ℕ) [NeZero q] (f : ℕ → ℕ → ℕ) (ρ : ℚ) : ℚ :=
  ∑ d ∈ divs B (b*B),
    (logTerm upper (-(shortSign d*f (multiplierResidue q d a) B)) (d*B) + shortSign d*ρ*B)

theorem fixed_affine (upper : Bool) (q a x : ℕ) [NeZero q] (f : ℕ → ℕ → ℕ) (ρ : ℚ) :
    ∑ d ∈ divs B x, fixedEnd upper q a x d f ρ =
      fixedOffset upper q a (x/B) f ρ-ρ*x*fixedSlope (x/B) := by
  have divset : divs B (x/B*B) = divs B x := by simp [divs,Nat.mul_div_cancel _ (by decide : 0 < B)]
  rw [fixedOffset,fixedSlope,divset,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  unfold fixedEnd
  simp only [div_eq_mul_inv]
  ring

def binProduct (upper : Bool) (R : ℕ+) (j : ℕ) (z : ℚ) : ℚ :=
  z * ((if upper = decide (0 ≤ z) then j+1 else j):ℕ) / (R:ℕ)

theorem binProduct_spec {R : ℕ+} {j x : ℕ} (hx : 0 < x) (hj : logBin R x=j) (z : ℚ) :
    (binProduct false R j z:ℝ) ≤ (z:ℝ)*Real.log x ∧
      (z:ℝ)*Real.log x ≤ (binProduct true R j z:ℝ) := by
  obtain ⟨l,u⟩ := logBin_bounds R hx
  rw [hj] at l u
  by_cases h : 0 ≤ z
  · have p : (0:ℝ) ≤ z := by exact_mod_cast h
    simp only [binProduct,decide_eq_true h,Bool.false_eq_true,ite_false,ite_true]
    push_cast
    simp only [mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_left l p,mul_le_mul_of_nonneg_left u.le p⟩
  · have p : (z:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h)
    simp only [binProduct,decide_eq_false h,Bool.true_eq_false,ite_false,ite_true]
    push_cast
    simp only [mul_div_assoc]
    exact ⟨mul_le_mul_of_nonpos_left u.le p,mul_le_mul_of_nonpos_left l p⟩

def modelEnd (upper : Bool) (R : ℕ+) (j q a x : ℕ) [NeZero q] (f : ℕ → ℕ → ℕ) (ρ D : ℚ) :=
  let center := rankModel q a x f ρ
  let e := (tailDivs x).card*D
  binProduct upper R j (if upper then center+e else center-e) +
    fixedOffset upper q a (x/B) f ρ-ρ*x*fixedSlope (x/B)

theorem modelEnd_of_rank_error {q a w x j : ℕ} [NeZero q] {R : ℕ+} {ρ D : ℚ} {f : ℕ → ℕ → ℕ}
    (hf : Rank.RankCorrect q w f) (hw : w ∣ wheel) (hW : wheel ∣ w^3)
    (hq : q ∣ wheel) (ha : a < q) (hc : a.Coprime q) (hx : 0 < x) (hu : x ≤ 10^12)
    (hj : logBin R x=j) (error : |(signedRank q a x f:ℚ)-rankModel q a x f ρ| ≤ (tailDivs x).card*D) :
    (modelEnd false R j q a x f ρ D:ℝ) ≤ longCenter q a B x ρ ∧
    longCenter q a B x ρ ≤ (modelEnd true R j q a x f ρ D:ℝ) := by
  let z := rankModel q a x f ρ
  let e : ℚ := (tailDivs x).card*D
  have h := abs_le.mp error
  have L : z-e ≤ (signedRank q a x f:ℚ) := by dsimp [z,e]; linarith only [h.1]
  have U : (signedRank q a x f:ℚ) ≤ z+e := by dsimp [z,e]; linarith only [h.2]
  have pos := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ x)
  have lb := (binProduct_spec hx hj (z-e)).1.trans
    (mul_le_mul_of_nonneg_right (Rat.cast_le (K:=ℝ) |>.mpr L) pos)
  have ub := (mul_le_mul_of_nonneg_right (Rat.cast_le (K:=ℝ) |>.mpr U) pos).trans
    (binProduct_spec hx hj (z+e)).2
  have term (d : ℕ) (hd : d ∈ divs B x) :
      (fixedEnd false q a x d f ρ:ℝ) ≤ -(shortSign d:ℝ) *
        (Real.log ((d:ℝ)*B)*f (multiplierResidue q d a) B + ρ*((x:ℝ)/d-B)) ∧
      -(shortSign d:ℝ) * (Real.log ((d:ℝ)*B)*f (multiplierResidue q d a) B + ρ*((x:ℝ)/d-B)) ≤
        (fixedEnd true q a x d f ρ:ℝ) := by
    have dp := (mem_Icc.mp (mem_filter.mp hd).1).1
    obtain ⟨bl,bu⟩ := logTerm_spec (-(shortSign d*f (multiplierResidue q d a) B))
      (mul_pos dp (by decide : 0 < B))
    unfold fixedEnd
    push_cast at bl bu ⊢
    have algebra (s m y v : ℝ) : -s*(y*m+v) = -(s*m)*y-s*v := by ring
    rw [algebra,← mul_assoc]
    exact ⟨sub_le_sub_right bl _,sub_le_sub_right bu _⟩
  have boundsL := sum_le_sum (fun d hd => (term d hd).1)
  have boundsU := sum_le_sum (fun d hd => (term d hd).2)
  rw [longCenter_from_signedRank hf hw hW hq ha hc hu,fixedTerm,sub_eq_add_neg,← sum_neg_distrib]
  simp only [neg_mul] at boundsL boundsU
  push_cast at lb ub
  have expand (b : Bool) : modelEnd b R j q a x f ρ D =
      binProduct b R j (if b then z+e else z-e) + ∑ d ∈ divs B x, fixedEnd b q a x d f ρ := by
    rw [fixed_affine]
    unfold modelEnd
    ring
  rw [expand,expand]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  push_cast
  constructor <;> linarith only [lb,ub,boundsL,boundsU]

theorem modelEnd_spec {q a w x j : ℕ} [NeZero q] {R : ℕ+} {ρ D : ℚ} {f : ℕ → ℕ → ℕ}
    (hf : Rank.RankCorrect q w f) (hw : w ∣ wheel) (hW : wheel ∣ w^3)
    (hq : q ∣ wheel) (ha : a < q) (hc : a.Coprime q) (hx : 0 < x) (hu : x ≤ 10^12)
    (hj : logBin R x=j) (band : RankBand q (10^12/43) f ρ D) :
    (modelEnd false R j q a x f ρ D:ℝ) ≤ longCenter q a B x ρ ∧
    longCenter q a B x ρ ≤ (modelEnd true R j q a x f ρ D:ℝ) :=
  modelEnd_of_rank_error hf hw hW hq ha hc hx hu hj (signedRank_band hq ha hc hu band)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing

namespace SourceFixedLogTableDetails
end SourceFixedLogTableDetails
open SourceFixedLogTableDetails

private def SourceFixedLogTableDetails.logWords : Bool → ℕ
  | false => 0x1ba0c5b2175b0000000000000000000000000000000000000000000000000000000000001b9f3a1adcba0000000000000000000000000000000000000000000000000000000000000000000000000000000000001b9d26e893e40000000000000000000000000000000000000000000000000000000000001b9b95aa9b9c0000000000000000000000000000000000000000000000000000000000001b9a01f3dfdc0000000000000000000000000000000000001b98f36bfb860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b9537abe9b00000000000000000000000000000000000000000000000000000000000001b9399c232480000000000000000000000000000000000000000000000000000000000001b91f936fd6e0000000000000000000000000000000000001b90e20a71700000000000000000000000000000000000000000000000000000000000000000000000000000000000001b8eb01979da0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b8bead41a1b0000000000000000000000000000000000000000000000000000000000000000000000000000000000001b89add520420000000000000000000000000000000000001b888d71dfaf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b82d82870ad0000000000000000000000000000000000001b81aff316110000000000001b811b577f070000000000000000000000000000000000001b7ff11c88b10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b7bd27c84f10000000000000000000000000000000000001b7aa20572980000000000001b7a0941b3480000000000000000000000000000000000001b78d6a7a8620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b749a1c2d650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b71884c1b910000000000001b70e9ff69610000000000000000000000000000000000001b6fac3f2cba0000000000001b6f0ccaad7d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b6be9a4f79b0000000000001b6b47d3b8b20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b67747102120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b6438f4a88e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b5fa0a30e4c0000000000000000000000000000000000001b5e4ca1884f0000000000000000000000000000000000000000000000000000000000000000000000000000000000001b5b9f47ec4e0000000000000000000000000000000000001b5a45e63e280000000000000000000000000000000000000000000000000000000000001b583c63d7370000000000000000000000000000000000000000000000000000000000000000000000000000000000001b557e8673320000000000000000000000000000000000001b541cc0f6250000000000000000000000000000000000000000000000000000000000001b52067d6be20000000000000000000000000000000000000000000000000000000000001b4febd5b8150000000000000000000000000000000000000000000000000000000000000000000000000000000000001b4d16abd05b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b4980c8f56d0000000000000000000000000000000000000000000000000000000000000000000000000000000000001b46991b28df0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b42eb7b0efb0000000000000000000000000000000000000000000000000000000000000000000000000000000000001b3ff050fa840000000000000000000000000000000000000000000000000000000000001b3dae0dc24c0000000000000000000000000000000000001b3c29b0edb10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b378e99d10f0000000000001b36c801ba990000000000000000000000000000000000000000000000000000000000001b34709682f10000000000000000000000000000000000000000000000000000000000001b3213a2ccff0000000000000000000000000000000000001b307d35b7200000000000001b2fb10c33a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b2baa960e540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b26c04199370000000000001b25ec2a59b20000000000000000000000000000000000001b2441e9da950000000000000000000000000000000000000000000000000000000000001b21bd4ab6270000000000000000000000000000000000000000000000000000000000001b1f32443c050000000000001b1e57d01efd0000000000000000000000000000000000000000000000000000000000001b1bc40c84370000000000000000000000000000000000000000000000000000000000001b1929933fca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b14c37fbd500000000000000000000000000000000000000000000000000000000000001b12167275550000000000001b11307ef0140000000000000000000000000000000000000000000000000000000000001b0e79c2cbff0000000000000000000000000000000000000000000000000000000000001b0bbb95054c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b07184e522a0000000000000000000000000000000000000000000000000000000000001b0445799f1e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001afb9be14b430000000000001afaa0c8b1bd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001af4a9a9958f0000000000000000000000000000000000000000000000000000000000001af1a08beeda0000000000000000000000000000000000001aef954d64a30000000000000000000000000000000000000000000000000000000000000000000000000000000000001aeb721c90d30000000000000000000000000000000000001ae95a06dc1b0000000000000000000000000000000000000000000000000000000000000000000000000000000000001ae51c85030a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ade9dc890970000000000000000000000000000000000001adc6a0789880000000000001adb4e52c87a0000000000000000000000000000000000001ad913332eb30000000000000000000000000000000000000000000000000000000000000000000000000000000000001ad48dcd1b3b0000000000000000000000000000000000000000000000000000000000001ad11c233eb10000000000000000000000000000000000001acec9b3e8250000000000000000000000000000000000000000000000000000000000001acb43d124d20000000000001aca1468b5740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ac411ef42db0000000000001ac2d9db9afd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001abcaac9231e0000000000000000000000000000000000000000000000000000000000000000000000000000000000001ab79c3490390000000000000000000000000000000000001ab50b32835b0000000000000000000000000000000000000000000000000000000000000000000000000000000000001aafd515c8660000000000000000000000000000000000000000000000000000000000001aabda5eca730000000000000000000000000000000000001aa92a526c190000000000000000000000000000000000000000000000000000000000001aa5148335860000000000000000000000000000000000000000000000000000000000001aa0edbe48e40000000000000000000000000000000000000000000000000000000000000000000000000000000000001a9b495d82d10000000000000000000000000000000000000000000000000000000000001a96f8ccbff80000000000000000000000000000000000001a940df155f80000000000001a92954c49ea0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a8b18e775ff0000000000000000000000000000000000000000000000000000000000001a867f943d8b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a7b6f55f8cd0000000000000000000000000000000000001a782f1f16d30000000000001a768b0475a80000000000000000000000000000000000001a733aa49fa80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a6747bd9ddb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a5e63f494340000000000001a5c9328a3660000000000000000000000000000000000001a58e78eb4720000000000000000000000000000000000000000000000000000000000001a534c68858e0000000000001a5166f447850000000000000000000000000000000000000000000000000000000000001a4ba0a2ca0d0000000000000000000000000000000000000000000000000000000000001a45b83315360000000000000000000000000000000000000000000000000000000000001a3fac0876bb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a354399e01d0000000000001a332176eeda0000000000000000000000000000000000000000000000000000000000001a2c9f3490e00000000000000000000000000000000000001a28305abe650000000000001a25f1793d170000000000000000000000000000000000001a21645bc3d90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a133b52e9af0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a043df967860000000000001a01a7fd229b00000000000000000000000000000000000019fc679d0be600000000000019f9bcf0ccae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019ebf8a6933300000000000019e92077255e00000000000000000000000000000000000000000000000000000000000019e06611329500000000000000000000000000000000000000000000000000000000000019d75ccaae8f00000000000000000000000000000000000019d127f65ed200000000000000000000000000000000000000000000000000000000000019c78e13037100000000000000000000000000000000000000000000000000000000000019bd94667ee300000000000019ba2a92ef5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019a861a1506e00000000000019a4abd1b810000000000000000000000000000000000000000000000000000000000000199934e18b62000000000000000000000000000000000000199144981abc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019735e098f91000000000000000000000000000000000000196a241fc30500000000000019656675b282000000000000000000000000000000000000195ba58c58f50000000000001956a07cc99f000000000000000000000000000000000000194c48353c0300000000000000000000000000000000000000000000000000000000000000000000000000000000000019363f38ee4b000000000000000000000000000000000000000000000000000000000000192461165acf0000000000000000000000000000000000001917bc156ae30000000000000000000000000000000000000000000000000000000000001903837f9cd500000000000018fc66efa57200000000000000000000000000000000000018ed8eaf4dd200000000000000000000000000000000000000000000000000000000000018d58a2dc86900000000000018cd0171759800000000000000000000000000000000000000000000000000000000000018b18d0008160000000000000000000000000000000000000000000000000000000000001892cb38f5ec000000000000000000000000000000000000187c05f5c64700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014b927f30a81000000000000
  | true => 0x1ba0c5b26d420000000000000000000000000000000000000000000000000000000000001b9f3a1b32a10000000000000000000000000000000000000000000000000000000000000000000000000000000000001b9d26e8e9cb0000000000000000000000000000000000000000000000000000000000001b9b95aaf1840000000000000000000000000000000000000000000000000000000000001b9a01f435c40000000000000000000000000000000000001b98f36c516d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b9537ac3f970000000000000000000000000000000000000000000000000000000000001b9399c2882f0000000000000000000000000000000000000000000000000000000000001b91f93753550000000000000000000000000000000000001b90e20ac7580000000000000000000000000000000000000000000000000000000000000000000000000000000000001b8eb019cfc10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b8bead470030000000000000000000000000000000000000000000000000000000000000000000000000000000000001b89add5762a0000000000000000000000000000000000001b888d7235960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b82d828c6940000000000000000000000000000000000001b81aff36bf80000000000001b811b57d4ee0000000000000000000000000000000000001b7ff11cde990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b7bd27cdad80000000000000000000000000000000000001b7aa205c87f0000000000001b7a094209300000000000000000000000000000000000001b78d6a7fe490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b749a1c834d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b71884c71780000000000001b70e9ffbf490000000000000000000000000000000000001b6fac3f82a10000000000001b6f0ccb03640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b6be9a54d820000000000001b6b47d40e9a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b67747157f90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b6438f4fe750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b5fa0a364330000000000000000000000000000000000001b5e4ca1de370000000000000000000000000000000000000000000000000000000000000000000000000000000000001b5b9f4842360000000000000000000000000000000000001b5a45e694100000000000000000000000000000000000000000000000000000000000001b583c642d1f0000000000000000000000000000000000000000000000000000000000000000000000000000000000001b557e86c91b0000000000000000000000000000000000001b541cc14c0e0000000000000000000000000000000000000000000000000000000000001b52067dc1cd0000000000000000000000000000000000000000000000000000000000001b4febd60e020000000000000000000000000000000000000000000000000000000000000000000000000000000000001b4d16ac264c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b4980c94b680000000000000000000000000000000000000000000000000000000000000000000000000000000000001b46991b7ee80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b42eb7b65200000000000000000000000000000000000000000000000000000000000000000000000000000000000001b3ff05150d10000000000000000000000000000000000000000000000000000000000001b3dae0e18c70000000000000000000000000000000000001b3c29b144540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b378e9a28750000000000001b36c802122e0000000000000000000000000000000000000000000000000000000000001b347096db390000000000000000000000000000000000000000000000000000000000001b3213a326400000000000000000000000000000000000001b307d36113a0000000000001b2fb10c8e3e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b2baa966c6b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b26c041fed40000000000001b25ec2ac1140000000000000000000000000000000000001b2441ea461e0000000000000000000000000000000000000000000000000000000000001b21bd4b29bb0000000000000000000000000000000000000000000000000000000000001b1f3244ba7e0000000000001b1e57d0a1e10000000000000000000000000000000000000000000000000000000000001b1bc40d17560000000000000000000000000000000000000000000000000000000000001b192993e8b50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b14c3809c1f0000000000000000000000000000000000000000000000000000000000001b12167383470000000000001b11308010f60000000000000000000000000000000000000000000000000000000000001b0e79c431a60000000000000000000000000000000000000000000000000000000000001b0bbb96c5ea0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b07184ea5eb0000000000000000000000000000000000000000000000000000000000001b044579f2df0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001afb9be19f040000000000001afaa0c9057e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001af4a9a9e9510000000000000000000000000000000000000000000000000000000000001af1a08c429c0000000000000000000000000000000000001aef954db8650000000000000000000000000000000000000000000000000000000000000000000000000000000000001aeb721ce4940000000000000000000000000000000000001ae95a072fdc0000000000000000000000000000000000000000000000000000000000000000000000000000000000001ae51c8556cb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ade9dc8e4590000000000000000000000000000000000001adc6a07dd490000000000001adb4e531c3b0000000000000000000000000000000000001ad9133382750000000000000000000000000000000000000000000000000000000000000000000000000000000000001ad48dcd6efd0000000000000000000000000000000000000000000000000000000000001ad11c2392730000000000000000000000000000000000001acec9b43be60000000000000000000000000000000000000000000000000000000000001acb43d178930000000000001aca146909350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ac411ef969d0000000000001ac2d9dbeebf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001abcaac976e00000000000000000000000000000000000000000000000000000000000000000000000000000000000001ab79c34e3fa0000000000000000000000000000000000001ab50b32d71c0000000000000000000000000000000000000000000000000000000000000000000000000000000000001aafd5161c270000000000000000000000000000000000000000000000000000000000001aabda5f1e350000000000000000000000000000000000001aa92a52bfdb0000000000000000000000000000000000000000000000000000000000001aa5148389490000000000000000000000000000000000000000000000000000000000001aa0edbe9ca90000000000000000000000000000000000000000000000000000000000000000000000000000000000001a9b495dd69d0000000000000000000000000000000000000000000000000000000000001a96f8cd13d10000000000000000000000000000000000001a940df1a9e10000000000001a92954c9ddf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a8b18e7ca710000000000000000000000000000000000000000000000000000000000001a867f9492b50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a7b6f56537f0000000000000000000000000000000000001a782f1f75580000000000001a768b04d6c70000000000000000000000000000000000001a733aa507ed0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a6747be48eb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a5e63f5d2e80000000000001a5c932a145c0000000000000000000000000000000000001a58e790aac90000000000000000000000000000000000000000000000000000000000001a534c68d72a0000000000001a5166f499210000000000000000000000000000000000000000000000000000000000001a4ba0a31ba80000000000000000000000000000000000000000000000000000000000001a45b83366d20000000000000000000000000000000000000000000000000000000000001a3fac08c8570000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a35439a31b90000000000001a33217740760000000000000000000000000000000000000000000000000000000000001a2c9f34e27c0000000000000000000000000000000000001a28305b10000000000000001a25f1798eb20000000000000000000000000000000000001a21645c15750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a133b533b4b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a043df9b9210000000000001a01a7fd743700000000000000000000000000000000000019fc679d5d8200000000000019f9bcf11e4a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019ebf8a6e4d600000000000019e92077770700000000000000000000000000000000000000000000000000000000000019e06611846b00000000000000000000000000000000000000000000000000000000000019d75ccb012700000000000000000000000000000000000019d127f6b2f200000000000000000000000000000000000000000000000000000000000019c78e135eb300000000000000000000000000000000000000000000000000000000000019bd9466f33600000000000019ba2a93756d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019a861a31e8700000000000019a4abd20786000000000000000000000000000000000000000000000000000000000000199934e1dad8000000000000000000000000000000000000199144986a3200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019735e09df07000000000000000000000000000000000000196a2420127b0000000000001965667601f8000000000000000000000000000000000000195ba58ca86b0000000000001956a07d1915000000000000000000000000000000000000194c48358b7900000000000000000000000000000000000000000000000000000000000000000000000000000000000019363f393dd100000000000000000000000000000000000000000000000000000000000019246116ab860000000000000000000000000000000000001917bc15c219000000000000000000000000000000000000000000000000000000000000190383804cd700000000000018fc66f0ca0c00000000000000000000000000000000000018ed8eaf9b2200000000000000000000000000000000000000000000000000000000000018d58a2e15b900000000000018cd0171c2e900000000000000000000000000000000000000000000000000000000000018b18d0055660000000000000000000000000000000000000000000000000000000000001892cb39433d000000000000000000000000000000000000187c05f613e300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014b927f34aef000000000000

def storedLog (upper : Bool) (d : ℕ) : ℚ := (lane 48 d (logWords upper):ℚ)/2^40

private def SourceFixedLogTableDetails.storedLogAt (d : ℕ) : Prop := 0 < d → d.Coprime LogShort.wheel → storedLog false d=logDown (d*10^9) ∧ storedLog true d=logUp (d*10^9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart0 : CheckRange storedLogAt 0 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart16 : CheckRange storedLogAt 16 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart32 : CheckRange storedLogAt 32 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart48 : CheckRange storedLogAt 48 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart64 : CheckRange storedLogAt 64 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart80 : CheckRange storedLogAt 80 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart96 : CheckRange storedLogAt 96 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart112 : CheckRange storedLogAt 112 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart128 : CheckRange storedLogAt 128 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart144 : CheckRange storedLogAt 144 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart160 : CheckRange storedLogAt 160 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart176 : CheckRange storedLogAt 176 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart192 : CheckRange storedLogAt 192 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart208 : CheckRange storedLogAt 208 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart224 : CheckRange storedLogAt 224 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart240 : CheckRange storedLogAt 240 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart256 : CheckRange storedLogAt 256 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart272 : CheckRange storedLogAt 272 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart288 : CheckRange storedLogAt 288 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart304 : CheckRange storedLogAt 304 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart320 : CheckRange storedLogAt 320 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart336 : CheckRange storedLogAt 336 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart352 : CheckRange storedLogAt 352 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart368 : CheckRange storedLogAt 368 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart384 : CheckRange storedLogAt 384 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart400 : CheckRange storedLogAt 400 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart416 : CheckRange storedLogAt 416 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart432 : CheckRange storedLogAt 432 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart448 : CheckRange storedLogAt 448 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart464 : CheckRange storedLogAt 464 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart480 : CheckRange storedLogAt 480 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart496 : CheckRange storedLogAt 496 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart512 : CheckRange storedLogAt 512 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart528 : CheckRange storedLogAt 528 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart544 : CheckRange storedLogAt 544 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart560 : CheckRange storedLogAt 560 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart576 : CheckRange storedLogAt 576 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart592 : CheckRange storedLogAt 592 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart608 : CheckRange storedLogAt 608 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart624 : CheckRange storedLogAt 624 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart640 : CheckRange storedLogAt 640 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart656 : CheckRange storedLogAt 656 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart672 : CheckRange storedLogAt 672 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart688 : CheckRange storedLogAt 688 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart704 : CheckRange storedLogAt 704 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart720 : CheckRange storedLogAt 720 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart736 : CheckRange storedLogAt 736 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart752 : CheckRange storedLogAt 752 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart768 : CheckRange storedLogAt 768 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart784 : CheckRange storedLogAt 784 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart800 : CheckRange storedLogAt 800 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart816 : CheckRange storedLogAt 816 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart832 : CheckRange storedLogAt 832 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart848 : CheckRange storedLogAt 848 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart864 : CheckRange storedLogAt 864 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart880 : CheckRange storedLogAt 880 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart896 : CheckRange storedLogAt 896 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart912 : CheckRange storedLogAt 912 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart928 : CheckRange storedLogAt 928 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart944 : CheckRange storedLogAt 944 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart960 : CheckRange storedLogAt 960 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart976 : CheckRange storedLogAt 976 16 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.storedLogAtPart992 : CheckRange storedLogAt 992 9 := by
  unfold CheckRange storedLogAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedLogTableDetails.log_table : ∀ d : Fin 1001, 0 < d.val → d.val.Coprime LogShort.wheel →
    storedLog false d.val=logDown (d.val*10^9) ∧ storedLog true d.val=logUp (d.val*10^9) := by
  intro d
  have total : CheckRange storedLogAt 0 1001 :=
    (CheckRange.join (CheckRange.join (CheckRange.join (CheckRange.join (CheckRange.join storedLogAtPart0 (CheckRange.join storedLogAtPart16 storedLogAtPart32)) (CheckRange.join (CheckRange.join storedLogAtPart48 storedLogAtPart64) (CheckRange.join storedLogAtPart80 storedLogAtPart96))) (CheckRange.join (CheckRange.join (CheckRange.join storedLogAtPart112 storedLogAtPart128) (CheckRange.join storedLogAtPart144 storedLogAtPart160)) (CheckRange.join (CheckRange.join storedLogAtPart176 storedLogAtPart192) (CheckRange.join storedLogAtPart208 storedLogAtPart224)))) (CheckRange.join (CheckRange.join (CheckRange.join (CheckRange.join storedLogAtPart240 storedLogAtPart256) (CheckRange.join storedLogAtPart272 storedLogAtPart288)) (CheckRange.join (CheckRange.join storedLogAtPart304 storedLogAtPart320) (CheckRange.join storedLogAtPart336 storedLogAtPart352))) (CheckRange.join (CheckRange.join (CheckRange.join storedLogAtPart368 storedLogAtPart384) (CheckRange.join storedLogAtPart400 storedLogAtPart416)) (CheckRange.join (CheckRange.join storedLogAtPart432 storedLogAtPart448) (CheckRange.join storedLogAtPart464 storedLogAtPart480))))) (CheckRange.join (CheckRange.join (CheckRange.join (CheckRange.join (CheckRange.join storedLogAtPart496 storedLogAtPart512) (CheckRange.join storedLogAtPart528 storedLogAtPart544)) (CheckRange.join (CheckRange.join storedLogAtPart560 storedLogAtPart576) (CheckRange.join storedLogAtPart592 storedLogAtPart608))) (CheckRange.join (CheckRange.join (CheckRange.join storedLogAtPart624 storedLogAtPart640) (CheckRange.join storedLogAtPart656 storedLogAtPart672)) (CheckRange.join (CheckRange.join storedLogAtPart688 storedLogAtPart704) (CheckRange.join storedLogAtPart720 storedLogAtPart736)))) (CheckRange.join (CheckRange.join (CheckRange.join (CheckRange.join storedLogAtPart752 storedLogAtPart768) (CheckRange.join storedLogAtPart784 storedLogAtPart800)) (CheckRange.join (CheckRange.join storedLogAtPart816 storedLogAtPart832) (CheckRange.join storedLogAtPart848 storedLogAtPart864))) (CheckRange.join (CheckRange.join (CheckRange.join storedLogAtPart880 storedLogAtPart896) (CheckRange.join storedLogAtPart912 storedLogAtPart928)) (CheckRange.join (CheckRange.join storedLogAtPart944 storedLogAtPart960) (CheckRange.join storedLogAtPart976 storedLogAtPart992))))))
  simpa only [storedLogAt,Nat.zero_add] using total d

def storedLogTerm (upper : Bool) (z : ℤ) (d : ℕ) : ℚ :=
  z*storedLog (decide (upper = decide (0 ≤ z))) d

theorem storedLogTerm_eq (upper : Bool) (z : ℤ) {d : ℕ} (hd : 0 < d) (lim : d ≤ 1000)
    (cop : d.Coprime LogShort.wheel) : storedLogTerm upper z d=logTerm upper z (d*10^9) := by
  obtain ⟨l,u⟩ := log_table ⟨d,by omega⟩ hd cop
  change storedLog false d = _ at l
  change storedLog true d = _ at u
  unfold storedLogTerm logTerm
  by_cases h : upper = decide (0 ≤ z) <;> simp [h,l,u]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.BinTransfer PrimePowerAP.Boxes

def modelLow (R : ℕ+) (b : Box) (center E : ℚ) : ℚ :=
  (b.lo:ℚ)/(840*(R:ℕ))+center-E*155

def modelHigh (R : ℕ+) (j : ℕ) (b : Box) (center E : ℚ) : ℚ :=
  (b.hi:ℚ)/(840*(R:ℕ))+center+E*155+13*((j:ℚ)+1)/(R:ℕ)

theorem model_points_from_center {R : ℕ+} {q a x j : ℕ} [NeZero q] {ρ E lo up : ℚ}
    (hq : q ∣ LogShort.wheel) (ha : a < q) (hc : a.Coprime q)
    (den : Density.ErrorBound q LogShort.wheel (ρ:ℝ) (E:ℝ)) (he : 0 ≤ E)
    (hx : 0 < x) (hu : x ≤ 10^12) (hj : logBin R x = j) {b : Box} (hb : b = ShortInt.shortBox R q (10^9) a j)
    (cl : (lo:ℝ) ≤ longCenter q a (10^9) x ρ) (ch : longCenter q a (10^9) x ρ ≤ (up:ℝ)) :
    (modelLow R b lo E:ℝ) ≤ FiniteBand.psi q a x ∧ FiniteBand.psi q a x ≤ (modelHigh R j b up E:ℝ) := by
  obtain ⟨hl,hh⟩ := logBin_bounds R hx
  rw [hj] at hl hh
  have h := psi_from_budget (NeZero.pos q) hq ha hc den (by exact_mod_cast he) hx hu
    (logBudget_155 hx hu) (logBin_good R _) hl hh
  obtain ⟨lb,ub⟩ := ShortInt.endpoints R q (10^9) a j
  rw [← hb] at lb ub
  have hr : 0 < (R:ℕ) := R.2
  have pos : 0 < 840*((R:ℕ):ℝ) := by positivity
  have L : (b.lo:ℝ)/(840*((R:ℕ):ℝ)) = ShortMass.bound R false q (10^9) (logBin R) a j := by
    rw [lb]; field_simp
  have H : (b.hi:ℝ)/(840*((R:ℕ):ℝ)) = ShortMass.bound R true q (10^9) (logBin R) a j := by
    rw [ub]; field_simp
  unfold modelLow modelHigh
  push_cast
  rw [L,H]
  rw [mul_div_assoc 13]
  constructor
  · linarith only [cl,h.1]
  · apply h.2.trans
    apply add_le_add
    · linarith only [ch]
    · exact mul_le_mul_of_nonneg_left hh.le (by norm_num)

theorem model_points_of_rank_error {R : ℕ+} {q a w x j : ℕ} [NeZero q] {f : ℕ → ℕ → ℕ} {ρ E D : ℚ}
    (hf : Rank.RankCorrect q w f) (hw : w ∣ LogShort.wheel) (hW : LogShort.wheel ∣ w^3)
    (hq : q ∣ LogShort.wheel) (ha : a < q) (hc : a.Coprime q)
    (den : Density.ErrorBound q LogShort.wheel (ρ:ℝ) (E:ℝ)) (he : 0 ≤ E)
    (error : |(signedRank q a x f:ℚ)-rankModel q a x f ρ| ≤ (tailDivs x).card*D) (hx : 0 < x) (hu : x ≤ 10^12)
    (hj : logBin R x = j) {b : Box} (hb : b = ShortInt.shortBox R q (10^9) a j) :
    (modelLow R b (modelEnd false R j q a x f ρ D) E:ℝ) ≤ FiniteBand.psi q a x ∧
      FiniteBand.psi q a x ≤ (modelHigh R j b (modelEnd true R j q a x f ρ D) E:ℝ) := by
  obtain ⟨cl,ch⟩ := modelEnd_of_rank_error hf hw hW hq ha hc hx hu hj error
  exact model_points_from_center hq ha hc den he hx hu hj hb cl ch

theorem model_points {R : ℕ+} {q a w x j : ℕ} [NeZero q] {f : ℕ → ℕ → ℕ} {ρ E D : ℚ}
    (hf : Rank.RankCorrect q w f) (hw : w ∣ LogShort.wheel) (hW : LogShort.wheel ∣ w^3)
    (hq : q ∣ LogShort.wheel) (ha : a < q) (hc : a.Coprime q)
    (den : Density.ErrorBound q LogShort.wheel (ρ:ℝ) (E:ℝ)) (he : 0 ≤ E)
    (band : RankBand q (10^12/43) f ρ D) (hx : 0 < x) (hu : x ≤ 10^12)
    (hj : logBin R x = j) {b : Box} (hb : b = ShortInt.shortBox R q (10^9) a j) :
    (modelLow R b (modelEnd false R j q a x f ρ D) E:ℝ) ≤ FiniteBand.psi q a x ∧
      FiniteBand.psi q a x ≤ (modelHigh R j b (modelEnd true R j q a x f ρ D) E:ℝ) :=
  model_points_of_rank_error hf hw hW hq ha hc den he (signedRank_band hq ha hc hu band) hx hu hj hb

theorem adjacent_nodes {node : ℕ → ℕ} {last n : ℕ} (pos : 0 < last)
    (lower : node 0 ≤ n) (upper : n ≤ node last) :
    ∃ i < last, node i ≤ n ∧ n ≤ node (i+1) := by
  induction last with
  | zero => omega
  | succ k ih =>
    by_cases h : node k ≤ n
    · exact ⟨k,Nat.lt_succ_self _,h,upper⟩
    · have kp : 0 < k := by
        apply Nat.pos_of_ne_zero
        intro z
        exact h (z ▸ lower)
      obtain ⟨i,hi,l,u⟩ := ih kp (le_of_not_ge h)
      exact ⟨i,hi.trans (Nat.lt_succ_self _),l,u⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.Long PrimePowerAP.LogShort

def fixedDivisors : List ℕ := [
  1, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103,
  107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
  191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
  271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
  367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449,
  457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
  563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643,
  647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743,
  751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853,
  857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953,
  967, 971, 977, 983, 991, 997]

namespace SourceFixedDivisorsDetails
end SourceFixedDivisorsDetails
open SourceFixedDivisorsDetails

private theorem SourceFixedDivisorsDetails.fixed_divisors : fixedDivisors.toFinset = (Icc 1 1000).filter (fun d => d.Coprime wheel) := by
  decide +kernel

def divisorsThrough (b : ℕ) := fixedDivisors.toFinset.filter (fun d => d ≤ b)

theorem divisorsThrough_eq {b : ℕ} (hb : b ≤ 1000) :
    divisorsThrough b = divs (10^9) (b*10^9) := by
  ext d
  simp only [divisorsThrough,fixed_divisors,divs,Nat.mul_div_cancel _ (by decide : 0 < 10^9),
    mem_filter,mem_Icc]
  omega

def divisorIndex (b : ℕ) := (divisorsThrough b).card

def divisorRep (i : ℕ) := if i=0 then 0 else fixedDivisors[i-1]?.getD 0

private def SourceFixedDivisorsDetails.divisorsAt (d : ℕ) : Prop := divisorsThrough (divisorRep (divisorIndex d))=divisorsThrough d ∧ divisorRep (divisorIndex d) ≤ 1000 ∧ divisorIndex d ≤ 156

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart0 : CheckRange divisorsAt 0 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart32 : CheckRange divisorsAt 32 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart64 : CheckRange divisorsAt 64 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart96 : CheckRange divisorsAt 96 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart128 : CheckRange divisorsAt 128 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart160 : CheckRange divisorsAt 160 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart192 : CheckRange divisorsAt 192 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart224 : CheckRange divisorsAt 224 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart256 : CheckRange divisorsAt 256 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart288 : CheckRange divisorsAt 288 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart320 : CheckRange divisorsAt 320 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart352 : CheckRange divisorsAt 352 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart384 : CheckRange divisorsAt 384 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart416 : CheckRange divisorsAt 416 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart448 : CheckRange divisorsAt 448 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart480 : CheckRange divisorsAt 480 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart512 : CheckRange divisorsAt 512 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart544 : CheckRange divisorsAt 544 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart576 : CheckRange divisorsAt 576 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart608 : CheckRange divisorsAt 608 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart640 : CheckRange divisorsAt 640 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart672 : CheckRange divisorsAt 672 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart704 : CheckRange divisorsAt 704 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart736 : CheckRange divisorsAt 736 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart768 : CheckRange divisorsAt 768 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart800 : CheckRange divisorsAt 800 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart832 : CheckRange divisorsAt 832 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart864 : CheckRange divisorsAt 864 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart896 : CheckRange divisorsAt 896 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart928 : CheckRange divisorsAt 928 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart960 : CheckRange divisorsAt 960 32 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem SourceFixedDivisorsDetails.divisorsAtPart992 : CheckRange divisorsAt 992 9 := by
  unfold CheckRange divisorsAt
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem divisor_rep : ∀ b : Fin 1001, divisorsThrough (divisorRep (divisorIndex b.val)) = divisorsThrough b.val ∧
    divisorRep (divisorIndex b.val) ≤ 1000 ∧ divisorIndex b.val ≤ 156 := by
  intro d
  have total : CheckRange divisorsAt 0 1001 :=
    (CheckRange.join (CheckRange.join (CheckRange.join (CheckRange.join (CheckRange.join divisorsAtPart0 divisorsAtPart32) (CheckRange.join divisorsAtPart64 divisorsAtPart96)) (CheckRange.join (CheckRange.join divisorsAtPart128 divisorsAtPart160) (CheckRange.join divisorsAtPart192 divisorsAtPart224))) (CheckRange.join (CheckRange.join (CheckRange.join divisorsAtPart256 divisorsAtPart288) (CheckRange.join divisorsAtPart320 divisorsAtPart352)) (CheckRange.join (CheckRange.join divisorsAtPart384 divisorsAtPart416) (CheckRange.join divisorsAtPart448 divisorsAtPart480)))) (CheckRange.join (CheckRange.join (CheckRange.join (CheckRange.join divisorsAtPart512 divisorsAtPart544) (CheckRange.join divisorsAtPart576 divisorsAtPart608)) (CheckRange.join (CheckRange.join divisorsAtPart640 divisorsAtPart672) (CheckRange.join divisorsAtPart704 divisorsAtPart736))) (CheckRange.join (CheckRange.join (CheckRange.join divisorsAtPart768 divisorsAtPart800) (CheckRange.join divisorsAtPart832 divisorsAtPart864)) (CheckRange.join (CheckRange.join divisorsAtPart896 divisorsAtPart928) (CheckRange.join divisorsAtPart960 divisorsAtPart992)))))
  simpa only [divisorsAt,Nat.zero_add] using total d

def storedOffset (upper : Bool) (q a b : ℕ) [NeZero q] (counts : ℕ → ℕ) (ρ : ℚ) :=
  ∑ d ∈ divisorsThrough b,
    (storedLogTerm upper (-(shortSign d*counts (multiplierResidue q d a))) d + shortSign d*ρ*(10^9))

theorem storedOffset_eq {q a b : ℕ} [NeZero q] {f : ℕ → ℕ → ℕ} {counts : ℕ → ℕ}
    (upper : Bool) (ρ : ℚ) (hq : q ∣ wheel) (ha : a < q) (hc : a.Coprime q) (hb : b ≤ 1000)
    (saved : ∀ r < q, r.Coprime q → counts r=f r (10^9)) :
    storedOffset upper q a b counts ρ = fixedOffset upper q a b f ρ := by
  unfold storedOffset fixedOffset
  rw [divisorsThrough_eq hb]
  apply sum_congr rfl
  intro d hd
  have cop := (mem_filter.mp hd).2
  obtain ⟨ar,ac,_⟩ := multiplierResidue_spec (Nat.Coprime.of_dvd_right hq cop) ha hc
  have h := mem_Icc.mp (mem_filter.mp hd).1
  rw [Nat.mul_div_cancel _ (by decide : 0 < 10^9)] at h
  rw [saved _ ar ac,storedLogTerm_eq upper _ h.1 (h.2.trans hb) cop]
  push_cast
  rfl

theorem fixedSlope_rep {b : ℕ} (hb : b ≤ 1000) : fixedSlope (divisorRep (divisorIndex b)) = fixedSlope b := by
  obtain ⟨ds,lim,_⟩ := divisor_rep ⟨b,by omega⟩
  unfold fixedSlope
  rw [← divisorsThrough_eq hb,← divisorsThrough_eq lim,ds]

theorem storedOffset_rep (upper : Bool) (q a b : ℕ) [NeZero q] (counts : ℕ → ℕ) (ρ : ℚ) (hb : b ≤ 1000) :
    storedOffset upper q a b counts ρ=storedOffset upper q a (divisorRep (divisorIndex b)) counts ρ := by
  unfold storedOffset
  rw [(divisor_rep ⟨b,by omega⟩).1]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP

namespace SourceDivisorScanDetails
end SourceDivisorScanDetails
open SourceDivisorScanDetails

private def SourceDivisorScanDetails.divisorSet (i : ℕ) := divisorsThrough (divisorRep i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceDivisorScanDetails.divisorStepsCertificate : PLift (∀ i : Fin 156,
    divisorSet (i.val+1)=insert (divisorRep (i.val+1)) (divisorSet i.val) ∧
    divisorRep (i.val+1) ∉ divisorSet i.val) :=
  ⟨by decide +kernel⟩

private theorem SourceDivisorScanDetails.divisorSteps : ∀ i : Fin 156,
    divisorSet (i.val+1)=insert (divisorRep (i.val+1)) (divisorSet i.val) ∧
    divisorRep (i.val+1) ∉ divisorSet i.val := SourceDivisorScanDetails.divisorStepsCertificate.down

private noncomputable def SourceDivisorScanDetails.divisorCapCertificate : PLift (∀ i : Fin 157, divisorRep i.val ≤ 1000) :=
  ⟨by decide +kernel⟩

private theorem SourceDivisorScanDetails.divisorCap : ∀ i : Fin 157, divisorRep i.val ≤ 1000 := SourceDivisorScanDetails.divisorCapCertificate.down

private def SourceDivisorScanDetails.divisorSum (f : ℕ → ℚ) (i : ℕ) := ∑ d ∈ divisorSet i, f d

private theorem SourceDivisorScanDetails.sumStep (f : ℕ → ℚ) {i : ℕ} (hi : i < 156) :
    divisorSum f i+f (divisorRep (i+1))=divisorSum f (i+1) := by
  obtain ⟨next,new⟩ := divisorSteps ⟨i,hi⟩
  rw [divisorSum,divisorSum,next,sum_insert new,add_comm]

def scanDivisors (test : ℕ → ℚ → ℚ → Bool) (f h : ℕ → ℚ) : ℕ → ℕ → ℚ → ℚ → Bool
  | 0,i,l,u => test i l u
  | n+1,i,l,u => test i l u && scanDivisors test f h n (i+1)
    (l+f (divisorRep (i+1))) (u+h (divisorRep (i+1)))

private theorem SourceDivisorScanDetails.scanFrom (test : ℕ → ℚ → ℚ → Bool) (f h : ℕ → ℚ) (n i : ℕ)
    (cap : i+n ≤ 156) (checked : scanDivisors test f h n i (divisorSum f i) (divisorSum h i)=true)
    {k : ℕ} (first : i ≤ k) (last : k ≤ i+n) :
    test k (divisorSum f k) (divisorSum h k)=true := by
  induction n generalizing i with
  | zero => simpa only [scanDivisors,show k=i by omega] using checked
  | succ n ih =>
    rw [scanDivisors,Bool.and_eq_true,sumStep f (by omega),sumStep h (by omega)] at checked
    by_cases eqn : k=i
    · exact eqn ▸ checked.1
    · exact ih (i+1) (by omega) checked.2 (by omega) (by omega)

private theorem SourceDivisorScanDetails.scanAll (test : ℕ → ℚ → ℚ → Bool) (f h : ℕ → ℚ)
    (checked : scanDivisors test f h 156 0 0 0=true) (k : Fin 157) :
    test k.val (divisorSum f k.val) (divisorSum h k.val)=true := by
  have empty : divisorSet 0=∅ := by decide +kernel
  apply scanFrom test f h 156 0 (by decide) _ (Nat.zero_le _) (by omega)
  simpa only [divisorSum,empty,sum_empty] using checked

def offsetSummand (u : Bool) (q a : ℕ) [NeZero q] (counts : ℕ → ℕ) (density : ℚ) (d : ℕ) :=
  storedLogTerm u (-(shortSign d*counts (multiplierResidue q d a))) d + shortSign d*density*(10^9)

set_option maxRecDepth 10000 in
theorem checkOffset (q a : ℕ) [NeZero q] (counts : ℕ → ℕ) (density : ℚ) (lo hi : ℕ → ℚ)
    (checked : scanDivisors (fun i v w => decide (lo i ≤ v ∧ w ≤ hi i))
      (offsetSummand false q a counts density) (offsetSummand true q a counts density) 156 0 0 0=true) :
    ∀ i : Fin 157, lo i.val ≤ storedOffset false q a (divisorRep i.val) counts density ∧
      storedOffset true q a (divisorRep i.val) counts density ≤ hi i.val := by
  intro i
  exact of_decide_eq_true (scanAll _ _ _ checked i)

def slopeSummand (d : ℕ) : ℚ := (shortSign d:ℚ)/d

theorem checkSlope (density : ℚ) (c : ℕ → ℚ)
    (checked : scanDivisors (fun i v _ => decide (c i ≤ density*v ∧ density*v ≤ c i+1/(2^40:ℚ)))
      slopeSummand (fun _ => 0) 156 0 0 0=true) :
    ∀ i : Fin 157, c i.val ≤ density*fixedSlope (divisorRep i.val) ∧
      density*fixedSlope (divisorRep i.val) ≤ c i.val+1/(2^40:ℚ) := by
  intro i
  have e : fixedSlope (divisorRep i.val)=divisorSum slopeSummand i.val := by
    unfold fixedSlope divisorSum divisorSet
    rw [divisorsThrough_eq (divisorCap i)]
    rfl
  rw [e]
  exact of_decide_eq_true (scanAll _ _ _ checked i)

end Goldbach.SmallCompositeAP
end
