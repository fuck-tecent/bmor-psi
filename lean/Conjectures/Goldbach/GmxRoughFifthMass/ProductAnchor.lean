import Conjectures.Goldbach.GmxRoughFifthMass.PrimePrefix
import Conjectures.Goldbach.GmxRoughFifthMass.LogEnclosure
import Conjectures.Goldbach.GmxRoughFifthMass.ExpEnclosure

/-!
The odd-prime product, the finite anchor at 100000 and the jump bounds
used in passing to continuous prime cells. A single pass over the bitset
sieve checks the shifted logarithm below 22027 and both sides of every
subsequent jump. The product interval always has denominator 10^24.
-/
namespace Conjectures.Goldbach.GmxRoughFifthMass.Products
open Finset hiding val
open Real
open Conjectures.Goldbach.GmxRoughFifthMass.Directed

/-- This is definitionally the same finset as the earlier primes in a row. -/
def before (q : ℕ) := (Ico 3 q).filter Nat.Prime

noncomputable def g (p : ℕ) : ℝ := 1/((p : ℝ)-1)
noncomputable def factor (p : ℕ) : ℝ := 1 - g p
noncomputable def V (q : ℕ) : ℝ := ∏ p ∈ before q, factor p

variable {p q a b : ℕ}

theorem mem_before : p ∈ before q ↔ 3 ≤ p ∧ p < q ∧ p.Prime := by
  rw [before, mem_filter, mem_Ico, and_assoc]

theorem before_mono : Monotone before := by
  intro i j h p hp
  obtain ⟨h3,hp,hpr⟩ := mem_before.mp hp
  exact mem_before.mpr ⟨h3,hp.trans_le h,hpr⟩

theorem g_pos (hp : 3 ≤ p) : 0 < g p := by
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  exact div_pos one_pos (by linarith)

theorem g_le_half (hp : 3 ≤ p) : g p ≤ 1/2 := by
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem g_lt_one (hp : 3 ≤ p) : g p < 1 := (g_le_half hp).trans_lt (by norm_num)

theorem factor_pos (hp : 3 ≤ p) : 0 < factor p := sub_pos.mpr (g_lt_one hp)
theorem factor_le_one (hp : 3 ≤ p) : factor p ≤ 1 := sub_le_self _ (g_pos hp).le

theorem factor_ratio (hp : 3 ≤ p) : factor p = ((p:ℝ)-2)/((p:ℝ)-1) := by
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  have h : 0 < (p:ℝ)-1 := by linarith
  unfold factor g
  field_simp
  ring

theorem V_pos (q : ℕ) : 0 < V q :=
  prod_pos (fun _ hp => factor_pos (mem_before.mp hp).1)

theorem V_le_one (q : ℕ) : V q ≤ 1 :=
  prod_le_one₀ (fun _ hp => (factor_pos (mem_before.mp hp).1).le)
    (fun _ hp => factor_le_one (mem_before.mp hp).1)

theorem V_antitone : Antitone V := by
  intro i j h
  exact prod_le_prod_of_subset_of_le_one₀ (before_mono h)
    (fun _ hp => (factor_pos (mem_before.mp hp).1).le)
    (fun _ hp _ => factor_le_one (mem_before.mp hp).1)

theorem V_initial (hq : q ≤ 3) : V q = 1 := by
  have h : before q = ∅ := by
    ext p
    simp only [mem_before, notMem_empty, iff_false]
    omega
  rw [V, h, prod_empty]

theorem V_gap (hab : a ≤ b)
    (h : ∀ p : ℕ, 3 ≤ p → p.Prime → a ≤ p → p < b → False) : V a = V b := by
  have he : before a = before b := by
    refine Subset.antisymm (before_mono hab) ?_
    intro p hp
    obtain ⟨h3,hp,hpr⟩ := mem_before.mp hp
    exact mem_before.mpr ⟨h3, lt_of_not_ge (fun h' => h p h3 hpr h' hp), hpr⟩
  rw [V, V, he]

theorem before_succ (hq : 3 ≤ q) (hpr : q.Prime) :
    before (q+1) = insert q (before q) := by
  ext p
  rw [mem_insert, mem_before, mem_before]
  constructor
  · rintro ⟨h3,hp,h⟩
    rcases (Nat.le_of_lt_succ hp).eq_or_lt with he|hl
    · exact Or.inl he
    · exact Or.inr ⟨h3,hl,h⟩
  · rintro (rfl|⟨h3,hp,h⟩)
    · exact ⟨hq,lt_add_one _,hpr⟩
    · exact ⟨h3,by omega,h⟩

theorem V_succ (hq : 3 ≤ q) (hpr : q.Prime) : V (q+1) = V q * factor q := by
  have hq' : q ∉ before q := fun h => (mem_before.mp h).2.1.false
  rw [V, V, before_succ hq hpr, prod_insert hq', mul_comm]

/-- Update both endpoints using the exact factor (q-2)/(q-1). -/
def step (z : Bounds) (q : ℕ) := z.scale (q-2) (q-1)

theorem step_spec {z : Bounds} {x : ℝ} (hz : z.Encloses x) (hq : 3 ≤ q) :
    (step z q).Encloses (x * factor q) := by
  have h := hz.scale (q-2) (show 0 < q-1 by omega)
  rw [Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_sub (by omega : 1 ≤ q),
      Nat.cast_ofNat, Nat.cast_one, ← factor_ratio hq] at h
  exact h

/-- A reusable product enclosure for a computable list of small primes. -/
def foldProduct : List ℕ → Bounds → Bounds
  | [], z => z
  | q :: qs, z =>
    let u := step z q
    forceNat u.lo fun l => forceNat u.hi fun h => foldProduct qs ⟨l,h⟩

theorem foldProduct_spec {l : List ℕ} (hn : l.Nodup) (h3 : ∀ p ∈ l, 3 ≤ p)
    {z : Bounds} {x : ℝ} (hz : z.Encloses x) :
    (foldProduct l z).Encloses (x * ∏ p ∈ l.toFinset, factor p) := by
  induction l generalizing z x with
  | nil => simpa only [foldProduct, List.toFinset_nil, prod_empty, mul_one]
  | cons q qs ih =>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hn
    have h := ih hnd (fun p hp => h3 p (List.mem_cons_of_mem _ hp))
      (step_spec hz (h3 q (by simp)))
    rw [List.toFinset_cons, prod_insert (by simpa only [List.mem_toFinset] using hnot),
      ← mul_assoc, foldProduct, forceNat_eq, forceNat_eq]
    exact h

def prefixBounds (q : ℕ) := foldProduct (PrimePrefix.through (q-1)) (.point Q)

theorem through_before (q : ℕ) : (PrimePrefix.through (q-1)).toFinset = before q := by
  ext p
  rw [List.mem_toFinset, PrimePrefix.mem_through, mem_before]
  exact ⟨fun ⟨h3,h,hp⟩ => ⟨h3,by omega,hp⟩,fun ⟨h3,h,hp⟩ => ⟨h3,by omega,hp⟩⟩

theorem prefix_enclosed (q : ℕ) : (prefixBounds q).Encloses (V q) := by
  have h := foldProduct_spec (PrimePrefix.through_nodup (q-1))
    (fun _ hp => (PrimePrefix.mem_through.mp hp).1) Bounds.encloses_one
  rw [through_before, one_mul] at h
  exact h

/-- Upper at the left limit and lower at the right limit. The shift
is needed even at the very first odd primes. -/
def Jump (q : ℕ) : Prop :=
  V q * log ((q:ℝ)-2) ≤ 742/1000 ∧
  (22027 ≤ q → 740/1000 ≤ V (q+1)*log q ∧ V q*log q ≤ 742/1000)

namespace Anchor

def interval : Bounds := ⟨64369681193746718717454,64369681193746718726090⟩

def rowOK (q l h : ℕ) : Bool :=
  let t := lnTerms (if q < 22027 then q-2 else q) 2
  decide (t.hi*h*1000 ≤ 742*Q*Q) &&
    (decide (q < 22027) || decide (740*Q*Q ≤ 1000*t.lo*(l*(q-2)/(q-1))))

def check : List ℕ → ℕ → ℕ → Bool
  | [], l,h => l == interval.lo && h == interval.hi
  | q :: qs, l,h =>
    forceNat q fun p =>
    rowOK p l h &&
      forceNat (l*(p-2)/(p-1)) fun i =>
      forceNat (up (h*(p-2)) (p-1)) fun j =>
      check qs i j

private theorem upper {u h : ℕ} {x y : ℝ} (hx : x ≤ val h) (hy : y ≤ val u)
    (hy0 : 0 ≤ y) (hc : u*h*1000 ≤ 742*Q*Q) : x*y ≤ 742/1000 := by
  refine (mul_le_mul hx hy hy0 (val_nonneg _)).trans ?_
  have hc' : (u:ℝ)*h*1000 ≤ 742*(Q:ℝ)*Q := by exact_mod_cast hc
  have hq := Q_pos_real
  unfold val
  field_simp
  linarith only [hc']

private theorem lower {u l : ℕ} {x y : ℝ} (hx : val l ≤ x) (hy : val u ≤ y)
    (hc : 740*Q*Q ≤ 1000*u*l) : 740/1000 ≤ x*y := by
  refine le_trans ?_ (mul_le_mul hx hy (val_nonneg _) ((val_nonneg _).trans hx))
  have hc' : 740*(Q:ℝ)*Q ≤ 1000*(u:ℝ)*l := by exact_mod_cast hc
  have hq := Q_pos_real
  unfold val
  field_simp
  linarith only [hc']

theorem row_sound {z : Bounds} (hq : 3 ≤ q) (hpr : q.Prime)
    (hz : z.Encloses (V q)) (hc : rowOK q z.lo z.hi = true) : Jump q := by
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  simp only [rowOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff] at hc
  by_cases h : q < 22027
  · rw [ite_eq_left h] at hc
    have hl := lnTerms_enclosed (show 0 < q-2 by omega) 2
    rw [Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_two] at hl
    exact ⟨upper hz.2 hl.2 hl.nonneg hc.1, fun hn => (h.not_ge hn).elim⟩
  · rw [ite_eq_right h] at hc
    have hl := lnTerms_enclosed (show 0 < q by omega) 2
    have hu := upper hz.2 hl.2 hl.nonneg hc.1
    have hr := step_spec hz hq
    rw [← V_succ hq hpr] at hr
    refine ⟨?_, fun _ => ⟨lower hr.1 hl.1 (hc.2.resolve_left h), hu⟩⟩
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith))
      (V_pos q).le).trans hu

/-- The state on entry is the product up to a. The unconsumed list is
exactly the increasing list of remaining primes in [a,b). -/
theorem check_sound {qs : List ℕ} {l h : ℕ} (hab : a ≤ b) (hs : qs.Pairwise (· < ·))
    (hm : ∀ p, p ∈ qs ↔ p ∈ before b ∧ a ≤ p)
    (hz : Bounds.Encloses ⟨l,h⟩ (V a)) (hc : check qs l h = true) :
    interval.Encloses (V b) ∧ ∀ p ∈ qs, Jump p := by
  induction qs generalizing a l h with
  | nil =>
    have he := V_gap hab (by
      intro p h3 hpr hp hu
      exact List.not_mem_nil ((hm p).mpr ⟨mem_before.mpr ⟨h3,hu,hpr⟩,hp⟩))
    simp only [check, Bool.and_eq_true, beq_iff_eq] at hc
    rw [hc.1, hc.2, he] at hz
    exact ⟨hz, by simp⟩
  | cons q qs ih =>
    obtain ⟨hfirst,hqs⟩ := List.pairwise_cons.mp hs
    obtain ⟨hqb,haq⟩ := (hm q).mp (by simp)
    obtain ⟨h3,hq,hpr⟩ := mem_before.mp hqb
    have he : V a = V q := V_gap haq (by
      intro p hp3 hppr hap hpq
      have hh := (hm p).mpr ⟨mem_before.mpr ⟨hp3,hpq.trans hq,hppr⟩,hap⟩
      rcases List.mem_cons.mp hh with h|h
      · omega
      · exact hpq.not_ge (hfirst p h).le)
    have ht : ∀ p, p ∈ qs ↔ p ∈ before b ∧ q+1 ≤ p := by
      intro p
      constructor
      · intro h
        exact ⟨((hm p).mp (List.mem_cons_of_mem q h)).1, hfirst p h⟩
      · rintro ⟨hp,hl⟩
        exact (List.mem_cons.mp ((hm p).mpr ⟨hp,by omega⟩)).resolve_left (by omega)
    rw [he] at hz
    have hn := step_spec hz h3
    rw [← V_succ h3 hpr] at hn
    rw [check, forceNat_eq, Bool.and_eq_true, forceNat_eq, forceNat_eq] at hc
    obtain ⟨hend,htail⟩ := ih hq hqs ht hn hc.2
    refine ⟨hend, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hm'
    · exact row_sound h3 hpr hz hc.1
    · exact htail _ hm'

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 40000 in
theorem verified : check PrimePrefix.primes Q Q = true := by decide +kernel

theorem mem_list (p : ℕ) :
    p ∈ PrimePrefix.primes ↔ p ∈ before 100000 ∧ 3 ≤ p := by
  rw [PrimePrefix.mem_primes, mem_before]
  constructor
  · rintro ⟨h3,hp,hpr⟩
    have hne : p ≠ 100000 := by
      rintro rfl
      exact Nat.not_prime_of_mul_eq (show 2*50000 = 100000 by decide)
        (by decide) (by decide) hpr
    exact ⟨⟨h3, hp.lt_of_ne hne, hpr⟩, h3⟩
  · rintro ⟨⟨h3,hl,hpr⟩,_⟩
    exact ⟨h3,hl.le,hpr⟩

end Anchor

theorem anchor_checked :
    Anchor.interval.Encloses (V 100000) ∧
    ∀ q : ℕ, 3 ≤ q → q < 100000 → q.Prime → Jump q := by
  have h0 : Bounds.Encloses ⟨Q,Q⟩ (V 3) := by
    rw [V_initial le_rfl]
    exact Bounds.encloses_one
  obtain ⟨h,hj⟩ := Anchor.check_sound (by decide : 3 ≤ 100000)
    PrimePrefix.prime_prefix_ok.1 Anchor.mem_list h0 Anchor.verified
  exact ⟨h, fun q h3 hl hp => hj q ((Anchor.mem_list q).mpr
    ⟨mem_before.mpr ⟨h3,hl,hp⟩,h3⟩)⟩

namespace Anchor

/-- The two errors are rounded separately. The second is one-sided. -/
def gapNum := up (2*Q) (316*11) + up (2964*Q) (11*10^9)
def remainderNum := up (2*Q) (100000-2)
def atAnchor := interval.mul (ln 100000)

theorem base_enclosed : atAnchor.Encloses (V 100000 * log 100000) := by
  have h := anchor_checked.1.mul (log_enclosed (n := 100000) (by decide))
  rw [Nat.cast_ofNat] at h
  exact h

private theorem budget_check :
    740642051493342 * 10^9 ≤ (atAnchor.mul (expNeg (gapNum+remainderNum))).lo ∧
    (atAnchor.mul (expPos gapNum)).hi ≤ 741510064365603 * 10^9 := by decide +kernel

/-- Numerical margin after allowing the full Mertens error in either
direction and the log-product correction in the lower bound. -/
theorem budget :
    740642051493342/10^15 ≤ V 100000 * log 100000 * exp (-val (gapNum+remainderNum)) ∧
    V 100000 * log 100000 * exp (val gapNum) ≤ 741510064365603/10^15 := by
  have hl := (val_le_val.mpr budget_check.1).trans
    (base_enclosed.mul (expNeg_enclosed (gapNum+remainderNum))).1
  have hu := (base_enclosed.mul (expPos_enclosed gapNum)).2.trans
    (val_le_val.mpr budget_check.2)
  rw [show (740642051493342:ℝ)/10^15 = val (740642051493342 * 10^9) by norm_num [val,Q],
      show (741510064365603:ℝ)/10^15 = val (741510064365603 * 10^9) by norm_num [val,Q]]
  exact ⟨hl,hu⟩

end Anchor
/-- Deleting factors can only increase the rounded lower endpoint.
This controls the denominator of all shorter reciprocal products. -/
theorem foldProduct_filter (l : List ℕ) (f : ℕ → Bool) {z w : Bounds} (h : z.lo ≤ w.lo) :
    (foldProduct l z).lo ≤ (foldProduct (l.filter f) w).lo := by
  induction l generalizing z w with
  | nil => exact h
  | cons q qs ih =>
    by_cases hf : f q = true
    · rw [List.filter_cons_of_pos hf, foldProduct, forceNat_eq, forceNat_eq, foldProduct,
        forceNat_eq, forceNat_eq]
      exact ih (z := step z q) (w := step w q)
        (Nat.div_le_div_right (Nat.mul_le_mul_right (q-2) h))
    · rw [List.filter_cons_of_neg hf, foldProduct, forceNat_eq, forceNat_eq]
      apply ih (z := step z q)
      refine Nat.div_le_of_le_mul ?_
      rw [Nat.mul_comm (q-1)]
      exact Nat.mul_le_mul h (by omega)

private theorem fold_of_check {qs : List ℕ} {l h : ℕ} (hc : Anchor.check qs l h = true) :
    foldProduct qs ⟨l,h⟩ = Anchor.interval := by
  induction qs generalizing l h with
  | nil =>
    simp only [Anchor.check, Bool.and_eq_true, beq_iff_eq] at hc
    rw [foldProduct, hc.1, hc.2]
  | cons q qs ih =>
    rw [Anchor.check, forceNat_eq, Bool.and_eq_true, forceNat_eq, forceNat_eq] at hc
    rw [foldProduct, forceNat_eq, forceNat_eq]
    exact ih hc.2

theorem prefix_lo_anchor (hq : q ≤ 100001) :
    Anchor.interval.lo ≤ (prefixBounds q).lo := by
  have h := foldProduct_filter (PrimePrefix.through 100000) (· ≤ q-1)
    (z := Bounds.point Q) (w := Bounds.point Q) le_rfl
  rw [PrimePrefix.through_filter (by omega : q-1 ≤ 100000)] at h
  have he : foldProduct (PrimePrefix.through 100000) (Bounds.point Q) = Anchor.interval :=
    fold_of_check Anchor.verified
  rw [he] at h
  exact h

theorem prefix_lo_pos (hq : q ≤ 100001) : 0 < (prefixBounds q).lo :=
  lt_of_lt_of_le (by decide) (prefix_lo_anchor hq)

/-! Shared initial computation for increasing cutoffs -/

theorem foldProduct_append (u v : List ℕ) (z : Bounds) :
    foldProduct (u ++ v) z = foldProduct v (foldProduct u z) := by
  induction u generalizing z with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.cons_append, foldProduct, forceNat_eq]
    exact ih _

private theorem take_lt_filter (q : ℕ) {ps : List ℕ} (hs : ps.Pairwise (· < ·)) :
    ps.takeWhile (· < q) = ps.filter (· < q) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨h,hs⟩ := List.pairwise_cons.mp hs
    rw [List.takeWhile_cons, List.filter_cons]
    split
    · rw [ih hs]
    · next hp =>
      symm
      refine List.filter_eq_nil_iff.mpr ?_
      exact fun i hi h' => hp (decide_eq_true ((h i hi).trans (of_decide_eq_true h')))

/-- Consume only the new primes between successive cutoffs. -/
private def scan : List ℕ → List ℕ → Bounds → List Bounds
  | [], _, _ => []
  | q :: qs, ps, z =>
    forceNat q fun r =>
    let y := foldProduct (ps.takeWhile (· < r)) z
    forceNat y.lo fun l => forceNat y.hi fun h =>
    ⟨l,h⟩ :: scan qs (ps.dropWhile (· < r)) ⟨l,h⟩

private theorem scan_spec {qs : List ℕ} (hs : qs.Pairwise (· ≤ ·))
    (ps : List ℕ) (z : Bounds) :
    scan qs ps z = qs.map (fun q => foldProduct (ps.takeWhile (· < q)) z) := by
  induction qs generalizing ps z with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨h,hs⟩ := List.pairwise_cons.mp hs
    rw [scan, forceNat_eq, forceNat_eq, forceNat_eq, List.map_cons, ih hs]
    congr 1
    refine List.map_congr_left ?_
    intro r hr
    have hpart := congrArg (List.takeWhile (fun p => decide (p < r)))
      (List.takeWhile_append_dropWhile (l := ps) (p := (· < q)))
    rw [List.takeWhile_append_of_pos (by
      intro p hp
      have hlt : p < q := of_decide_eq_true (List.mem_takeWhile_imp
        (p := fun i => decide (i < q)) hp)
      exact decide_eq_true (hlt.trans_le (h r hr)))] at hpart
    rw [← hpart, foldProduct_append]

/-- Reuse a single sieve when the cutoffs are nondecreasing and within
range. The result agrees with mapping prefixBounds for all inputs. -/
def batchPrefixes (limit : ℕ) (qs : List ℕ) : List Bounds :=
  if qs.IsChain (· ≤ ·) ∧ qs.all (· ≤ limit+1) then
    scan qs (PrimePrefix.through limit) (Bounds.point Q)
  else qs.map prefixBounds

theorem batchPrefixes_eq (limit : ℕ) (qs : List ℕ) :
    batchPrefixes limit qs = qs.map prefixBounds := by
  unfold batchPrefixes
  split
  · next hs =>
    rw [scan_spec (List.isChain_iff_pairwise.mp hs.1)]
    apply List.map_congr_left
    intro q hq
    have hle : q ≤ limit+1 := of_decide_eq_true (List.all_eq_true.mp hs.2 _ hq)
    have he : (PrimePrefix.through limit).filter (· < q) =
        (PrimePrefix.through limit).filter (· ≤ q-1) := by
      apply List.filter_congr
      intro p hp
      have h3 := (PrimePrefix.mem_through.mp hp).1
      simp only [decide_eq_decide]
      omega
    rw [take_lt_filter q (PrimePrefix.through_sorted limit), he,
      PrimePrefix.through_filter (by omega : q-1 ≤ limit)]
    rfl
  · rfl

end Conjectures.Goldbach.GmxRoughFifthMass.Products
