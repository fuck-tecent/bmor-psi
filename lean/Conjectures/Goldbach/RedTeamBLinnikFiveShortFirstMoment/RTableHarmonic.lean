import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.TableMertens0
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.TableMertens1
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.TableMertens2
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.TableMertens3
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.TableMertens4
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ROrbitDivisors
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ROrderDirect0
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ROrderDirect1
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ROrderDirect2
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ROrderDirect3
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ROrderTable

/-! Short-shift estimates adapted from BlueLinnikSubpowerTripleVariance.TableHarmonic
(Goldbach-Proofs, d602db3e9). -/

/- AliasMertensPack -/
section

/-! A segmented sieve only used in the direction that every prime is
retained. The geometric quotient pattern is also used in
Dusart1999ExplicitNthPrimeBounds.SieveCert. Here each bit indexes an integer. -/
noncomputable section
namespace GBLin.Alias.Sieve
open Finset

theorem pattern_dvd {W d i : ℕ} (hd : 0 < d) (h : (pattern W d).testBit i = true) :
    d ∣ i := by
  have hpow : (1 : ℕ) < 2^d := one_lt_pow₀ (by decide) hd.ne'
  rw [pattern, Nat.one_shiftLeft, Nat.one_shiftLeft, pow_mul,
    ← geom_sum_mul_of_one_le hpow.le, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hpow)] at h
  generalize W / d + 2 = n at h
  induction n generalizing i with
  | zero => simp at h
  | succ n ih =>
    rw [geom_sum_succ, Nat.testBit_two_pow_mul_add _ hpow] at h
    split at h
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero.mp h]
      exact dvd_zero _
    · have hit := ih h
      rw [← Nat.sub_add_cancel (show d ≤ i by omega)]
      exact dvd_add hit dvd_rfl

theorem sieve_bounds : ∀ d ∈ sieveDivisors, 2 ≤ d ∧ d ≤ 5477 := by
  have h : sieveDivisors.all (fun d => decide (2 ≤ d ∧ d ≤ 5477)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

private theorem mask_unmarked (b W i : ℕ) (hp : (b + i).Prime) (hb : 5477 < b + i)
    (ds : List ℕ) (hd : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ 5477)
    (z : ℕ) (hz : z.testBit i = false) :
    (ds.foldl (fun a d => a ||| (pattern W d >>> (b % d))) z).testBit i = false := by
  induction ds generalizing z with
  | nil => exact hz
  | cons d ds ih =>
    rw [List.foldl_cons]
    apply ih (fun k hk => hd k (List.mem_cons_of_mem d hk))
    rw [Nat.testBit_or, hz, Bool.false_or, Nat.testBit_shiftRight]
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨h1,h2⟩ := hd d List.mem_cons_self
    have ha := pattern_dvd (by omega : 0 < d) h
    have hdv : d ∣ b+i := by
      rw [← Nat.div_add_mod b d, add_assoc]
      exact dvd_add (dvd_mul_right _ _) ha
    have he := (hp.dvd_iff_eq (by omega)).mp hdv
    omega

theorem mask_hit {b W i : ℕ} (hp : (b + i).Prime) (hb : 5477 < b + i) (hi : i < W) :
    (mask b W).testBit i = true := by
  unfold mask
  dsimp only
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, mask_unmarked b W i hp hb sieveDivisors sieve_bounds 0 (Nat.zero_testBit i)]
  rfl

private def good : ℕ → Bool
  | 0 => true
  | n+1 => (lookup (1 <<< n) == n) && good n

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem good_all : good 1024 = true := by decide +kernel

private theorem lookup_pow {i : ℕ} (hi : i < 1024) : lookup (2^i) = i := by
  suffices aux : ∀ n : ℕ, good n = true → i < n → lookup (1 <<< i) = i by
    simpa only [Nat.one_shiftLeft] using aux _ good_all hi
  intro n h hn
  induction n with
  | zero => omega
  | succ n ih =>
    rw [good, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | lt
    · exact h.1
    exact ih h.2 lt

private theorem low_partition {m : ℕ} (hm : m ≠ 0) :
    ∃ i : ℕ, m - erase m = 2^i ∧
      (∀ j : ℕ, m.testBit j = true ↔ j = i ∨ (erase m).testBit j = true) ∧
      (∀ j : ℕ, (erase m).testBit j = true → i < j) := by
  obtain ⟨i, _, ⟨a, ha⟩, hm'⟩ := Nat.exists_eq_two_pow_mul_odd hm
  rw [ha] at hm'
  let t := 2^(i+1) * a
  have hv : m = t + 2^i := by rw [hm']; unfold t; ring
  have hsmall : (2:ℕ)^i < 2^(i+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hsmall' : (2:ℕ)^i - 1 < 2^(i+1) := by omega
  have hbit : ∀ j : ℕ, t.testBit j = if j < i+1 then false else a.testBit (j-(i+1)) := by
    intro j
    simpa [t] using Nat.testBit_two_pow_mul_add a (Nat.two_pow_pos (i+1)) j
  have he : erase m = t := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [erase, hv, Nat.add_sub_assoc (show 1 ≤ 2^i from one_le_pow₀ (by decide)),
      Nat.testBit_and, Nat.testBit_two_pow_mul_add a hsmall, Nat.testBit_two_pow_mul_add a hsmall',
      hbit j, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
    split
    · by_cases e : i = j
      · subst j
        simp
      · simp [e]
    · simp
  refine ⟨i, ?_, ?_, ?_⟩
  · rw [he, hv, Nat.add_sub_cancel_left]
  · intro j
    rw [he, hv, Nat.testBit_two_pow_mul_add a hsmall, hbit j, Nat.testBit_two_pow]
    split
    · simp [eq_comm]
    · simp [show j ≠ i by omega]
  · intro j
    rw [he, hbit j]
    split
    · simp
    · omega


def charge (p : ℕ) : ℕ := 1000000000000 / (p - 1) + 1

def Covers (S : Finset ℕ) (z : ℕ × ℕ) : Prop :=
  (∀ p ∈ S, p ∣ z.1) ∧ (∑ p ∈ S, charge p) ≤ z.2

theorem Covers.empty (z : ℕ × ℕ) : Covers ∅ z := by simp [Covers]

theorem Covers.join {S : Finset ℕ} (f : ℕ → Prop) [DecidablePred f] {z w : ℕ × ℕ}
    (hz : Covers (S.filter f) z) (hw : Covers (S.filter (fun p => ¬ f p)) w) :
    Covers S (z.1*w.1, z.2+w.2) := by
  constructor
  · intro p hp
    by_cases h : f p
    · exact dvd_mul_of_dvd_left (hz.1 p (mem_filter.mpr ⟨hp,h⟩)) _
    exact dvd_mul_of_dvd_right (hw.1 p (mem_filter.mpr ⟨hp,h⟩)) _
  · rw [← sum_filter_add_sum_filter_not S f]
    exact Nat.add_le_add hz.2 hw.2

private theorem covers_single (S : Finset ℕ) (q : ℕ) :
    Covers (S.filter fun p => p = q) (q, charge q) := by
  constructor
  · intro p hp
    exact dvd_of_eq (mem_filter.mp hp).2
  · have h : (S.filter fun p => p = q) ⊆ {q} :=
      fun _ hp => mem_singleton.mpr (mem_filter.mp hp).2
    simpa only [sum_singleton] using (sum_le_sum_of_subset h (f := charge))

theorem traverse_zero (b m : ℕ) : traverse b 0 m = (1,0) := rfl

theorem traverse_succ (b n m : ℕ) :
    traverse b (n+1) m = if m == 0 then (1,0) else
      let z := traverse b n (erase m)
      let p := b + low m
      (p * z.1, charge p + z.2) := rfl

private theorem traverse_ok (b n m : ℕ) (S : Finset ℕ)
    (hfree : ∀ i : ℕ, m.testBit i = true → 1024 ≤ i + n)
    (hS : ∀ p ∈ S, ∃ i < 1024, b+i = p ∧ m.testBit i = true) :
    Covers S (traverse b n m) := by
  induction n generalizing m S with
  | zero =>
    have he : S = ∅ := by
      by_contra hs
      obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hs
      obtain ⟨i,hi,_,hit⟩ := hS p hp
      have := hfree i hit
      omega
    rw [he]
    exact Covers.empty _
  | succ n ih =>
    by_cases hs : S = ∅
    · rw [hs]; exact Covers.empty _
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hs
    obtain ⟨i,hi,_,hit⟩ := hS p hp
    have hm : m ≠ 0 := by intro e; simp [e] at hit
    obtain ⟨j,hj,hb,ht⟩ := low_partition hm
    have hj' : j < 1024 := by
      rcases (hb i).mp hit with e | he
      · omega
      · have := ht i he
        omega
    have hlow : low m = j := by rw [low, hj, lookup_pow hj']
    have hf := hfree j ((hb j).mpr (Or.inl rfl))
    have hr : ∀ k : ℕ, (erase m).testBit k = true → 1024 ≤ k+n := by
      intro k hk
      have := ht k hk
      omega
    rw [traverse_succ, ite_eq_right (by simpa using hm : ¬(m == 0) = true)]
    apply Covers.join _ (covers_single S (b + low m))
    apply ih _ _ hr
    intro q hq
    obtain ⟨hqs,hqne⟩ := mem_filter.mp hq
    obtain ⟨k,hk,e,htk⟩ := hS q hqs
    refine ⟨k,hk,e,?_⟩
    exact ((hb k).mp htk).resolve_left (by intro E; exact hqne (by rw [← e,E,hlow]))

theorem sweep_zero (b m : ℕ) : sweep 0 b m = traverse b 1024 m := rfl

theorem sweep_succ (b n m : ℕ) :
    sweep (n+1) b m =
      let k := 1024 <<< n
      let z := sweep n b (m % (1 <<< k))
      let w := sweep n (b+k) (m >>> k)
      (z.1 * w.1, z.2 + w.2) := rfl

theorem sweep_ok (n b m : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, ∃ i < 1024 * 2 ^ n, b+i=p ∧ m.testBit i = true) :
    Covers S (sweep n b m) := by
  induction n generalizing b m S with
  | zero =>
    rw [sweep_zero]
    exact traverse_ok _ _ _ _ (fun i _ => by omega) (by simpa only [pow_zero,mul_one] using hS)
  | succ n ih =>
    let k := 1024 * 2^n
    rw [sweep_succ, Nat.shiftLeft_eq 1024]
    apply Covers.join (fun p => p < b+k)
    · apply ih
      intro p hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      obtain ⟨i,_,e,hi⟩ := hS p hp
      have hik : i < 1024*2^n := by dsimp [k] at hp'; omega
      refine ⟨i,hik,e,?_⟩
      rw [Nat.one_shiftLeft, Nat.testBit_mod_two_pow, decide_eq_true hik, hi]
      rfl
    · apply ih
      intro p hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      obtain ⟨i,hi,e,hbit⟩ := hS p hp
      rw [pow_succ, ← mul_assoc] at hi
      change i < k*2 at hi
      have hik : k ≤ i := by omega
      refine ⟨i-k, show i-k < k by omega, ?_, ?_⟩
      · change b+k+(i-k)=p
        omega
      rw [Nat.testBit_shiftRight, Nat.add_sub_of_le hik]
      exact hbit

private theorem traverse_bound (b n m : ℕ) :
    (traverse b n m).2 ≤ n * 1000000000001 := by
  induction n generalizing m with
  | zero => simp [traverse_zero]
  | succ n ih =>
    rw [traverse_succ]
    split
    · exact Nat.zero_le _
    · have h := ih (erase m)
      have hc : charge (b + low m) ≤ 1000000000001 :=
        Nat.succ_le_succ (Nat.div_le_self _ _)
      dsimp only
      omega

private theorem sweep_bound (n b m : ℕ) :
    (sweep n b m).2 ≤ (1024 * 2^n) * 1000000000001 := by
  induction n generalizing b m with
  | zero =>
    rw [sweep_zero, pow_zero, mul_one]
    exact traverse_bound _ _ _
  | succ n ih =>
    rw [sweep_succ]
    dsimp only
    apply le_trans (Nat.add_le_add (ih _ _) (ih _ _))
    rw [pow_succ]
    exact le_of_eq (by ring)

def start (j : ℕ) : ℕ := 5478 + 131072 * j

private theorem block_lt (j : ℕ) : (block j).2 < 2 ^ 64 := by
  apply lt_of_le_of_lt (sweep_bound 7 _ _)
  decide

private theorem block_ok (j : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ 30000000 ∧ start j ≤ p ∧ p < start j + 131072) :
    Covers S (block j) := by
  apply sweep_ok
  intro p hp
  obtain ⟨hpr, hlim, lhs, rhs⟩ := hS p hp
  have h1 : p - start j < 1024 * 2^7 := by omega
  have h2 : start j + (p - start j) = p := Nat.add_sub_of_le lhs
  refine ⟨p - start j,h1,h2,?_⟩
  change (mask (start j) (min 131072 (30000001 - start j))).testBit (p - start j) = true
  apply mask_hit
  · simpa only [h2] using hpr
  · unfold start at *
    omega
  · omega

def page (j : ℕ) : {z : ℕ // z = packet j} :=
  if j < 30 then page0 j else
  if j < 78 then page1 j else
  if j < 128 then page2 j else
  if j < 178 then page3 j else page4 j

def chunk (j : ℕ) : ℕ × ℕ :=
  if j < 229 then ((page j).val >>> 64, (page j).val % (1 <<< 64)) else (1,0)

private theorem chunk_eq (j : ℕ) (hj : j < 229) : chunk j = block j := by
  rw [chunk, ite_eq_left hj, (page j).property, packet, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, Nat.one_shiftLeft]
  have h := block_lt j
  rw [Nat.mul_comm (block j).1, Nat.mul_add_div (by decide : 0 < 2^64), Nat.div_eq_of_lt h,
    Nat.mul_add_mod, Nat.mod_eq_of_lt h, Nat.add_zero]

private theorem chunk_ok (j : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ 30000000 ∧ start j ≤ p ∧ p < start j + 131072) :
    Covers S (chunk j) := by
  by_cases hj : j < 229
  · rw [chunk_eq _ hj]
    exact block_ok j S hS
  · have he : S = ∅ := by
      by_contra h
      obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr h
      have := hS p hp
      unfold start at this
      omega
    rw [he]
    exact Covers.empty _

def tree (n : ℕ) : ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) chunk
    (fun i rec j =>
      let z := rec j
      let w := rec (j + (1 <<< i))
      (z.1 * w.1, z.2 + w.2)) n

private theorem tree_succ (n j : ℕ) :
    tree (n+1) j =
      let z := tree n j
      let w := tree n (j + (1 <<< n))
      (z.1 * w.1, z.2 + w.2) := rfl

private theorem tree_ok (n j : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ 30000000 ∧ start j ≤ p ∧ p < start (j + 2^n)) :
    Covers S (tree n j) := by
  induction n generalizing j S with
  | zero =>
    apply chunk_ok
    intro p hp
    obtain ⟨h, hp', h1, h2⟩ := hS p hp
    refine ⟨h, hp', h1, ?_⟩
    rw [show start (j + 2 ^ 0) = start j + 131072 by unfold start; ring] at h2
    exact h2
  | succ n ih =>
    rw [tree_succ, Nat.one_shiftLeft]
    apply Covers.join (fun p => p < start (j+2^n))
    · apply ih
      intro p hp
      obtain ⟨hs, hlt⟩ := mem_filter.mp hp
      obtain ⟨h, hp', h1, _⟩ := hS p hs
      exact ⟨h,hp',h1,hlt⟩
    · apply ih
      intro p hp
      obtain ⟨hs, hle⟩ := mem_filter.mp hp
      obtain ⟨h, hp', _, h2⟩ := hS p hs
      rw [pow_succ] at h2
      rw [show j+2^n+2^n = j+2^n*2 by omega]
      exact ⟨h,hp',le_of_not_gt hle,h2⟩

theorem all_ok (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 5477 < p ∧ p ≤ 30000000) :
    Covers S (tree 8 0) := by
  apply tree_ok
  intro p hp
  obtain ⟨h,h1,h2⟩ := hS p hp
  refine ⟨h,h2,?_,?_⟩ <;> unfold start <;> omega

def bigProd := (tree 8 0).1

theorem bigProd_dvd {p : ℕ} (hp : p.Prime) (hl : 5477 < p) (hu : p ≤ 30000000) :
    p ∣ (tree 8 0).1 := by
  have h : ∀ d ∈ ({p} : Finset ℕ), d.Prime ∧ 5477 < d ∧ d ≤ 30000000 := by
    intro d hd
    rw [mem_singleton.mp hd]
    exact ⟨hp,hl,hu⟩
  exact (all_ok _ h).1 p (mem_singleton_self p)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem total_bound : (tree 8 0).2 ≤ 692100000000 := by decide +kernel

end GBLin.Alias.Sieve

end

end

/- AliasMertensKnown -/
section

/-! Explicit bounds for the two finite products over the odd primes
through thirty million. The small factors are handled as rational numbers.
For the other factors we use the reciprocal sum from the segmented sieve. -/

namespace GBLin.Alias
open Finset
namespace Sieve

private def smallMarks (ds : List ℕ) : ℕ := ds.foldl
  (fun z d => (z ||| (1 <<< d)) ||| (pattern 5478 d <<< (2*d))) 3

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem small_full :
    smallMarks sieveDivisors &&& ((1 <<< 5478) - 1) = (1 <<< 5478) - 1 := by
  decide +kernel

private theorem small_traces {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (hl : ∀ d ∈ l, 2 ≤ d) (z : ℕ) (hz : z.testBit p = false) (hn : p ∉ l) :
    (l.foldl (fun a d => (a ||| (1 <<< d)) ||| (pattern 5478 d <<< (2*d))) z).testBit p =
      false := by
  induction l generalizing z with
  | nil => exact hz
  | cons d ds ih =>
    rw [List.foldl_cons]
    simp only [List.mem_cons, not_or] at hn
    refine ih (fun k hk => hl k (List.mem_cons_of_mem d hk)) _ ?_ hn.2
    rw [Nat.testBit_or, Nat.testBit_or, hz, Nat.one_shiftLeft, Nat.testBit_two_pow,
      decide_eq_false (Ne.symm hn.1), Bool.false_or, Bool.false_or,
      Nat.testBit_shiftLeft, Bool.eq_false_iff]
    intro h
    rw [Bool.and_eq_true] at h
    obtain ⟨hdp,hit⟩ := h
    have hd := hl d List.mem_cons_self
    have hv := pattern_dvd (by omega : 0 < d) hit
    have hdp' : 2*d ≤ p := of_decide_eq_true hdp
    have hpr : d ∣ p := by
      simpa only [Nat.sub_add_cancel hdp'] using
        (dvd_add hv (dvd_mul_left d 2) : d ∣ p-2*d+2*d)
    exact hn.1 ((hp.dvd_iff_eq (by omega)).mp hpr)

private theorem small_mem {p : ℕ} (hp : p.Prime) (hu : p ≤ 5477) : p ∈ sieveDivisors := by
  have h := congrArg (fun m : ℕ => m.testBit p) small_full
  have hlow : (3 : ℕ).testBit p = false :=
    Nat.testBit_lt_two_pow ((show 3 < (2 : ℕ)^2 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) hp.two_le))
  by_contra hn
  have hz := small_traces hp sieveDivisors (fun d hd => (sieve_bounds d hd).1) 3 hlow hn
  have hall (W : ℕ) (hw : p < W) : (((1:ℕ) <<< W) - 1).testBit p = true := by
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true hw]
  rw [Nat.testBit_and, hall 5478 (Nat.lt_succ_of_le hu), Bool.and_true] at h
  exact Bool.false_ne_true (hz.symm.trans h)

private def smalls := sieveDivisors.filter (fun p => p != 2)

private def num (l : List ℕ) (f : ℕ → ℕ) := l.foldr (fun p v => f p * v) 1

private theorem num_pos (l : List ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ l, 0 < f p) : 0 < num l f := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons a l ih =>
    exact Nat.mul_pos (hf a List.mem_cons_self) (ih (fun p hp => hf p (List.mem_cons_of_mem a hp)))

private theorem rate_product (S : Finset ℕ) (l : List ℕ) (f g : ℕ → ℕ)
    (hl : ∀ p ∈ l, 0 < g p ∧ g p ≤ f p) (hs : ∀ p ∈ S, p ∈ l) :
    (∏ p ∈ S, (f p : ℝ) / g p) ≤ (num l f : ℝ) / (num l g : ℝ) := by
  induction l generalizing S with
  | nil =>
    have he : S = ∅ := by
      ext p
      simp only [notMem_empty, iff_false]
      exact fun hp => List.not_mem_nil (hs p hp)
    rw [he, prod_empty]
    simp [num]
  | cons a l ih =>
    have hl' := fun p (hp : p ∈ l) => hl p (List.mem_cons_of_mem a hp)
    change _ ≤ ((f a * num l f : ℕ) : ℝ) / ((g a * num l g : ℕ) : ℝ)
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]
    by_cases ha : a ∈ S
    · rw [← mul_prod_erase S _ ha]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply ih _ hl'
      intro p hp
      obtain ⟨hne,hp'⟩ := mem_erase.mp hp
      exact (List.mem_cons.mp (hs p hp')).resolve_left hne
    · have ha' : 1 ≤ (f a : ℝ) / g a := by
        obtain ⟨hg,hgf⟩ := hl a List.mem_cons_self
        rw [le_div_iff₀ (by positivity : 0 < (g a : ℝ)), one_mul]
        exact_mod_cast hgf
      apply le_trans _ (le_mul_of_one_le_left (by positivity) ha')
      apply ih _ hl'
      intro p hp
      exact (List.mem_cons.mp (hs p hp)).resolve_left (fun e => ha (e ▸ hp))

private def den1 (p : ℕ) := p - 1
private def den2 (p : ℕ) := (p - 1)^2
private def top2 (p : ℕ) := (p - 1)^2 + p

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private theorem harmonic_check : 1000 * num smalls id ≤ 7677 * num smalls den1 := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private theorem weight_check : num smalls top2 ≤ 10 * num smalls den2 := by
  decide +kernel

private theorem smalls_lb {p : ℕ} (hp : p ∈ smalls) : 2 ≤ p :=
  (sieve_bounds p (List.mem_filter.mp hp).1).1

private theorem small_products (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ Odd p ∧ p ≤ 5477) :
    (∏ p ∈ S, (1 + tailWeight p)) ≤ 10 ∧
    (∏ p ∈ S, (1 + 1 / (p.totient : ℝ))) ≤ 7.677 := by
  have hm : ∀ p ∈ S, p ∈ smalls := by
    intro p hp
    obtain ⟨hpr, ho, hu⟩ := hS p hp
    refine List.mem_filter.mpr ⟨small_mem hpr hu, ?_⟩
    exact bne_iff_ne.mpr (by intro e; rw [e] at ho; exact (by decide : ¬ Odd 2) ho)
  have h1 : ∀ p ∈ smalls, 0 < den1 p ∧ den1 p ≤ id p := by
    intro p hp
    have := smalls_lb hp
    unfold den1 id
    omega
  have h2 : ∀ p ∈ smalls, 0 < den2 p ∧ den2 p ≤ top2 p := by
    intro p hp
    exact ⟨pow_pos (h1 p hp).1 2, Nat.le_add_right _ _⟩
  constructor
  · apply le_trans _ ((rate_product S smalls top2 den2 h2 hm).trans ?_)
    · apply le_of_eq
      apply prod_congr rfl
      intro p hp
      have hden : 0 < ((p-1 : ℕ) : ℝ)^2 := by
        have h := (h1 p (hm p hp)).1
        unfold den1 at h
        positivity
      rw [tailWeight, Nat.totient_prime (hS p hp).1, top2, den2, Nat.cast_add, Nat.cast_pow, add_div, div_self hden.ne']
    · rw [div_le_iff₀ (Nat.cast_pos.mpr (num_pos _ _ (fun p hp => (h2 p hp).1)))]
      exact_mod_cast weight_check
  · apply le_trans _ ((rate_product S smalls id den1 h1 hm).trans ?_)
    · apply le_of_eq
      apply prod_congr rfl
      intro p hp
      have hden : 0 < ((p-1 : ℕ) : ℝ) := Nat.cast_pos.mpr (h1 p (hm p hp)).1
      have he : (p : ℝ) = ((p-1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel (hS p hp).1.one_le).symm
      rw [den1, id, Nat.totient_prime (hS p hp).1, he, add_div, div_self hden.ne']
    · rw [div_le_iff₀ (Nat.cast_pos.mpr (num_pos _ _ (fun p hp => (h1 p hp).1)))]
      have h : 1000 * (num smalls id : ℝ) ≤ 7677 * num smalls den1 := by
        exact_mod_cast harmonic_check
      linarith

private theorem reciprocal_of_charge {p : ℕ} (hp : p.Prime) :
    1 / (p.totient : ℝ) ≤ (charge p : ℝ) / 1000000000000 := by
  have hp' : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  rw [Nat.totient_prime hp, div_le_div_iff₀ (Nat.cast_pos.mpr hp') (by norm_num), one_mul]
  have h : 1000000000000 ≤ charge p * (p-1) := by
    rw [charge, add_mul, one_mul]
    exact (Nat.lt_div_mul_add hp').le
  exact_mod_cast h

private theorem sum_harmonic (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 5477 < p ∧ p ≤ 30000000) :
    (∑ p ∈ S, 1 / (p.totient : ℝ)) ≤ 0.6921 := by
  have h : (∑ p ∈ S, charge p) ≤ 692100000000 := (all_ok S hS).2.trans total_bound
  calc
    _ ≤ ∑ p ∈ S, (charge p : ℝ) / 1000000000000 :=
      sum_le_sum (fun p hp => reciprocal_of_charge (hS p hp).1)
    _ = ((∑ p ∈ S, charge p : ℕ) : ℝ) / 1000000000000 := by rw [← sum_div, Nat.cast_sum]
    _ ≤ _ := by
      have h' : ((∑ p ∈ S, charge p : ℕ) : ℝ) ≤ 692100000000 := by exact_mod_cast h
      linarith

private theorem weight_harmonic {p : ℕ} (hp : p.Prime) (hl : 5477 < p) :
    tailWeight p ≤ 1.001 * (1 / (p.totient : ℝ)) := by
  have h : (5477 : ℝ) < p := by exact_mod_cast hl
  have h1 : 0 < (p : ℝ) - 1 := by linarith
  rw [tailWeight, Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  field_simp
  linarith

private theorem prod_log {S : Finset ℕ} {w : ℕ → ℝ} (h : ∀ p ∈ S, 0 ≤ w p) :
    Real.log (∏ p ∈ S, (1 + w p)) ≤ ∑ p ∈ S, w p := by
  have hp : ∀ p ∈ S, 0 < 1 + w p :=
    fun p hin => add_pos_of_pos_of_nonneg zero_lt_one (h p hin)
  rw [Real.log_prod (fun p hin => (hp p hin).ne')]
  apply sum_le_sum
  intro p hin
  linarith [Real.log_le_sub_one_of_pos (hp p hin)]

private theorem large_products (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 5477 < p ∧ p ≤ 30000000) :
    (∏ p ∈ S, (1 + tailWeight p)) ≤ 2 ∧
    (∏ p ∈ S, (1 + 1 / (p.totient : ℝ))) ≤ 2 / 1.001 := by
  have hh := sum_harmonic S hS
  constructor
  · rw [← Real.log_le_log_iff
      (prod_pos (fun p _ => add_pos_of_pos_of_nonneg zero_lt_one (tailWeight_nonneg p)))
      (by norm_num : (0 : ℝ) < 2)]
    refine (prod_log (fun p _ => tailWeight_nonneg p)).trans ?_
    calc
      _ ≤ ∑ p ∈ S, 1.001 * (1 / (p.totient : ℝ)) :=
        sum_le_sum fun p hp => weight_harmonic (hS p hp).1 (hS p hp).2.1
      _ ≤ _ := by
        rw [← mul_sum]
        linarith [Real.log_two_gt_d9]
  · have hp : ∀ p ∈ S, 0 ≤ 1 / (p.totient : ℝ) := fun _ _ => by positivity
    rw [← Real.log_le_log_iff
      (prod_pos (fun p hin => add_pos_of_pos_of_nonneg zero_lt_one (hp p hin)))
      (by norm_num : (0 : ℝ) < 2 / 1.001), Real.log_div (by norm_num) (by norm_num)]
    refine (prod_log hp).trans ?_
    linarith [Real.log_two_gt_d9, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.001)]

end Sieve

open Sieve in
theorem tail_prod_known :
    (∏ p ∈ knownPrimes, (1 + tailWeight p)) ≤ 20 ∧
    (∏ p ∈ knownPrimes, (1 + 1 / (p.totient : ℝ))) ≤ 15.34 := by
  let f := fun p : ℕ => p ≤ 5477
  have hs := small_products (knownPrimes.filter f) (by
    intro p hp
    obtain ⟨h,hle⟩ := mem_filter.mp hp
    exact ⟨(mem_knownPrimes.mp h).2.1, (mem_knownPrimes.mp h).2.2, hle⟩)
  have hb := large_products (knownPrimes.filter (fun p => ¬ f p)) (by
    intro p hp
    obtain ⟨h,hgt⟩ := mem_filter.mp hp
    exact ⟨(mem_knownPrimes.mp h).2.1, lt_of_not_ge hgt, (mem_knownPrimes.mp h).1⟩)
  constructor
  · rw [← prod_filter_mul_prod_filter_not knownPrimes f]
    exact (mul_le_mul hs.1 hb.1
      (prod_nonneg (fun p _ => add_nonneg zero_le_one (tailWeight_nonneg p))) (by norm_num)).trans
      (by norm_num)
  · rw [← prod_filter_mul_prod_filter_not knownPrimes f]
    exact (mul_le_mul hs.2 hb.2 (prod_nonneg (fun _ _ => by positivity)) (by norm_num)).trans
      (by norm_num)

end GBLin.Alias

end

/- AliasOrderFull -/
section

/-! Cached list products and the complete verification of the listed rows. -/

namespace GBLin.Alias.OrderData

theorem checked (i : ℕ) (hi : i < 30) : checkBatch i = true := by
  by_cases h₁ : i < 7
  · exact checked_range0 (Nat.zero_le _) h₁
  by_cases h₂ : i < 14
  · exact checked_range1 (by omega) h₂
  by_cases h₃ : i < 22
  · exact checked_range2 (by omega) h₃
  exact checked_range3 (by omega) hi

def cache (i : ℕ) : {v : ℕ // v = packedBatch i} :=
  match i with
  | 0 => prod0
  | 1 => prod1
  | 2 => prod2
  | 3 => prod3
  | 4 => prod4
  | 5 => prod5
  | 6 => prod6
  | 7 => prod7
  | 8 => prod8
  | 9 => prod9
  | 10 => prod10
  | 11 => prod11
  | 12 => prod12
  | 13 => prod13
  | 14 => prod14
  | 15 => prod15
  | 16 => prod16
  | 17 => prod17
  | 18 => prod18
  | 19 => prod19
  | 20 => prod20
  | 21 => prod21
  | 22 => prod22
  | 23 => prod23
  | 24 => prod24
  | 25 => prod25
  | 26 => prod26
  | 27 => prod27
  | 28 => prod28
  | 29 => prod29
  | j => ⟨packedBatch j, rfl⟩

def listed : ℕ := ((List.range 30).map (fun i => (cache i).val)).prod

end GBLin.Alias.OrderData

end

/- AliasOrderResidual -/
section

/-! Removing the primes already certified in the list leaves a single modulus. -/

noncomputable section
namespace GBLin.Alias.OrderData

def residual : ℕ := smallProduct * (Sieve.tree 8 0).1 / listed

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem exact_split : listed * residual = smallProduct * (Sieve.tree 8 0).1 := by
  decide +kernel

theorem listed_or_residual (p : ℕ) (hp : p ∈ knownPrimes) : p ∣ listed * residual := by
  rw [exact_split]
  obtain ⟨hu, hpr, _⟩ := mem_knownPrimes.mp hp
  by_cases hl : 5477 < p
  · exact dvd_mul_of_dvd_right (Sieve.bigProd_dvd hpr hl hu) _
  · exact dvd_mul_of_dvd_left (smallProduct_dvd hpr (le_of_not_gt hl)) _

end GBLin.Alias.OrderData

end

end

/- AliasOrderSection0 -/
section

/-! A block of the coprimality test for omitted orders. -/

namespace GBLin.Alias.OrderData

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem test0 : sectionTest residual 0 := by
  apply section_of_fast
  decide +kernel

end GBLin.Alias.OrderData

end
