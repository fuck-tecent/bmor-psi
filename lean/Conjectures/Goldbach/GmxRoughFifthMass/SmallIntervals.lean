import Conjectures.Goldbach.GmxRoughFifthMass.VectorData
import Conjectures.Goldbach.GmxRoughFifthMass.SieveGrid

/-!
Match the small certificates to the initial rows of the full grid.
The next omitted prime has 5 log p at least the right endpoint. Thus
the open right endpoint permits an early change of the sieve, even
when n is exactly a fifth power.
-/
namespace Conjectures.Goldbach.GmxRoughFifthMass.Small
open Finset hiding val
open Real Sieve Rows PrimePrefix
open Conjectures.Goldbach.GmxRoughFifthMass.Directed

def cuts : List Sample → List Grid.Row → Bool
  | [], zs => zs.all fun z => decide (29*Q ≤ z.a)
  | _ :: _, [] => false
  | t :: ts, z :: zs =>
    decide (t.a = z.a ∧ t.r = z.r ∧ 0 < t.next ∧ z.b ≤ 5 * (ln t.next).lo) &&
    cuts ts zs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cuts_checked : samples.length = 76 ∧ cuts samples Grid.table = true := by
  decide +kernel

lemma matched {ts : List Sample} {zs : List Grid.Row} (hc : cuts ts zs = true)
    {z : Grid.Row} (hz : z ∈ zs) (hl : val z.a < 29) :
    ∃ t ∈ ts, t.a = z.a ∧ t.r = z.r ∧ 0 < t.next ∧ z.b ≤ 5 * (ln t.next).lo := by
  induction ts generalizing zs with
  | nil =>
    rw [cuts] at hc
    have h : 29*Q ≤ z.a := of_decide_eq_true (List.all_eq_true.mp hc z hz)
    have h' := val_le_val.mpr h
    rw [val_mul_Q, Nat.cast_ofNat] at h'
    exact (hl.not_ge h').elim
  | cons t ts ih =>
    cases zs with
    | nil => contradiction
    | cons y zs =>
      rw [cuts, Bool.and_eq_true, decide_eq_true_iff] at hc
      rcases List.mem_cons.mp hz with rfl|hz'
      · exact ⟨t, by simp, hc.1⟩
      · obtain ⟨u,hu,h⟩ := ih hc.2 hz'
        exact ⟨u,List.mem_cons_of_mem _ hu,h⟩

/-- All active sieve primes are in the checked initial range. Only the excluded
endpoint needs a lower bound for its logarithm. -/
lemma covers {n b p : ℕ} (hb : log (n : ℝ) < val b)
    (hp : 0 < p) (hcut : b ≤ 5 * (ln p).lo) :
    moduli n ⊆ (through (p-1)).toFinset := by
  intro q hq
  obtain ⟨h3,hpr,hpow⟩ := mem_moduli_iff.mp hq
  rw [List.mem_toFinset, mem_through]
  refine ⟨h3, ?_, hpr⟩
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hpr.pos
  have hlog := Real.log_le_log (pow_pos hq0 5)
    (show (q : ℝ)^5 ≤ n by exact_mod_cast hpow)
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  have hnext := val_le_val.mpr hcut
  rw [val_mul_left, Nat.cast_ofNat] at hnext
  by_contra! h
  have hpq : p ≤ q := by omega
  have hl := Real.log_le_log (Nat.cast_pos.mpr hp) (by exact_mod_cast hpq : (p : ℝ) ≤ q)
  exact hb.not_ge (hnext.trans ((mul_le_mul_of_nonneg_left
    ((log_enclosed hp).1.trans hl) (by norm_num)).trans hlog))

/-- The full table can be used directly, without splitting its block at
row 76. The resulting nonnegative cost includes any extra primes that
entered the sieve early. -/
theorem early_cuts {n : ℕ} (hu : log (n : ℝ) < 29) {z : Grid.Row}
    (hz : z ∈ Grid.table) (ha : Grid.val z.a ≤ log n) (hb : log n < Grid.val z.b) :
    ∃ (P : Finset ℕ) (cost : ℕ → ℝ), moduli n ⊆ P ∧
      (∀ q ∈ P, 0 ≤ cost q) ∧ (∀ q ∈ P, HasVector (Grid.val z.a) q (cost q)) ∧
      Grid.val z.r ≤ 1 - Tail.principal (Grid.val z.a) - ∑ q ∈ P, cost q := by
  obtain ⟨t,ht,h1,h2,h3,h4⟩ := matched cuts_checked.2 hz (ha.trans_lt hu)
  obtain ⟨cost,hc,hv,hr⟩ := small_witnesses ht
  rw [h1] at hv hr
  rw [h2] at hr
  exact ⟨_,cost,covers hb h3 h4,fun q _ => hc q,hv,hr⟩

end Conjectures.Goldbach.GmxRoughFifthMass.Small
