import Conjectures.Goldbach.FctCube25.SieveSound

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Edwards
namespace CubeTwentyFive.Sieve

def runBlock (v : Form ℤ) : Bool :=
  Search.loop 19 fun i => Search.loop 179 fun j =>
    let n := i.mul 179 |>.add j
    Pair.allBits (reject v n) 14 0 (mask v n)


lemma strip_on_mask {v : Form ℤ} {c : ℤ} {t n : ℕ}
    (ht : t < width) (hc : (v.eval ((t:ℤ)-bias) n).1 = c^5) :
    (mask v n).testBit t := by
  unfold mask
  refine Pair.sift_bit (fun q hq => strip_ok ?_ ht hc) (Pair.testBit_low ht)
  have h : ∀ i ∈ mods, 0 < i := by decide
  exact h q hq

lemma reject_impossible {v : Form ℤ} {c y : ℤ} {t n : ℕ}
    (he : v.eval ((t:ℤ)-bias) n = (c^5,y))
    (hc : 1 < c.natAbs) (hcy : c.natAbs.Coprime y.natAbs)
    (hcop : ((t:ℤ)-bias).natAbs.gcd n = 1) (h : reject v n t) : False := by
  have hbase : Search.decode (v.map Int.cast) = v := by
    apply Form.ext
    intro i
    rw [Search.decode, Form.get_map, Form.get_map, Diff.val_intCast]
  have ev := Search.val_eval (v.map Int.cast) ⟨t,bias⟩ n
  rw [hbase, Diff.val_mk t bias, he, Prod.mk.injEq] at ev
  have hbig := Nat.one_lt_pow (by decide : (5 : ℕ) ≠ 0) hc
  have hprim := (hcy.pow_left 5).gcd_eq_one
  simp only [reject, Diff.mag_eq, ev.1, ev.2, Diff.val_mk t bias, Int.natAbs_pow,
    Bool.or_eq_true, bne_iff_ne, Nat.ble_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | (h | h) | h
  · exact h hcop
  · exact (not_le.mpr hbig) h
  · exact h hprim
  · exact Search.no_gap h.1 h.2

theorem exclude {v : Form ℤ} (run_ok : runBlock v = true) {m : ℤ} {n : ℕ}
    {c y : ℤ} (hc : 1 < c.natAbs) (hcy : c.natAbs.Coprime y.natAbs)
    (hcop : m.natAbs.gcd n = 1) (hm : m.natAbs ≤ 5500) (hn : n ≤ 3400)
    (he : v.eval m n = (c^5,y)) : False := by
  let t := (m+bias).toNat
  have ht : t < width := by dsimp [t, width, bias]; omega
  have et : (t:ℤ)-bias = m := by dsimp [t, bias]; omega
  have h1 := Search.loop_ok run_ok (show n / 179 < 19 by omega)
  have h2 := Search.loop_ok h1 (Nat.mod_lt n (by decide : 0 < 179))
  change Pair.allBits (reject v (n / 179 * 179 + n % 179)) 14 0
    (mask v (n / 179 * 179 + n % 179)) = true at h2
  rw [show n / 179 * 179 + n % 179 = n by omega] at h2
  rw [← et] at he hcop
  have bit := strip_on_mask (v := v) (c := c) (n := n) ht (by rw [he])
  have val := Pair.allBits_ok h2 bit
  rw [zero_add] at val
  exact reject_impossible he hc hcy hcop val

end CubeTwentyFive.Sieve
