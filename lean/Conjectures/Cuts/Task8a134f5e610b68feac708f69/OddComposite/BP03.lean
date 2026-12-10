import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Bitwise
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.BP02

/- Adapted from Conjectures.Cuts.Taska524b481c147274b52d61807.BP03 at b186280b594b8ecd8cf3f6fef9c0bc8f083f3490, Apache-2.0. Relocated module and names. -/

open scoped BigOperators
noncomputable section

namespace EvenEightA524
namespace ZModEngine
open Finset PackedWord
noncomputable section
theorem polyMulKron_spec {m N S : ℕ} (hm1 : 1 ≤ m) (hSm : m * 2 ^ (2 * N) ≤ 2 ^ S) (hNS : N ≤ S)
    {a b : List ℕ} (ha : a.length = m) (hb : b.length = m)
    (hva : ∀ i < m, a.getD i 0 < 2 ^ N) (hvb : ∀ i < m, b.getD i 0 < 2 ^ N) :
    let out := polyMulKron m S (2 ^ N - 1) a b
    out.length = 2 * m - 1 ∧
    ∀ k < 2 * m - 1,
      out.getD k 0 < 2 ^ N ∧
      ((out.getD k 0 : ℕ) : ZMod (2 ^ N)) =
        ∑ i ∈ range m, ∑ j ∈ range m,
          if i + j = k then (a.getD i 0 : ZMod (2 ^ N)) * (b.getD j 0 : ZMod (2 ^ N)) else 0 := by
  have hcap : 2 ^ N - 1 + 1 = 2 ^ N := Nat.sub_add_cancel (Nat.two_pow_pos N)
  by_cases h3 : m = 3
  · subst h3
    rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at ha
    rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩ <;> simp at hb
    have ha0 : a0 < 2 ^ N := hva 0 (by decide); have ha1 : a1 < 2 ^ N := hva 1 (by decide)
    have ha2 : a2 < 2 ^ N := hva 2 (by decide)
    have hb0 : b0 < 2 ^ N := hvb 0 (by decide); have hb1 : b1 < 2 ^ N := hvb 1 (by decide)
    have hb2 : b2 < 2 ^ N := hvb 2 (by decide)
    have ⟨⟨hr0, hr1, hr2, hr3, hr4⟩, cr0, cr1, cr2, cr3, cr4⟩ := mul3K_spec ha0 ha1 ha2 hb0 hb1 hb2
    refine ⟨by simp [polyMulKron, hcap, mul3List], fun k hk => ?_⟩
    simp only [polyMulKron, hcap, mul3List]
    interval_cases k <;> simp only [List.getD_cons_zero, List.getD_cons_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, add_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd]
    · exact ⟨hr0, by rw [cr0]⟩
    · exact ⟨hr1, by rw [cr1]⟩
    · exact ⟨hr2, by rw [cr2]⟩
    · exact ⟨hr3, by rw [cr3]⟩
    · exact ⟨hr4, by rw [cr4]⟩
  by_cases h4 : m = 4
  · subst h4
    rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at ha
    rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at hb
    have ha0 : a0 < 2 ^ N := hva 0 (by decide); have ha1 : a1 < 2 ^ N := hva 1 (by decide)
    have ha2 : a2 < 2 ^ N := hva 2 (by decide); have ha3 : a3 < 2 ^ N := hva 3 (by decide)
    have hb0 : b0 < 2 ^ N := hvb 0 (by decide); have hb1 : b1 < 2 ^ N := hvb 1 (by decide)
    have hb2 : b2 < 2 ^ N := hvb 2 (by decide); have hb3 : b3 < 2 ^ N := hvb 3 (by decide)
    have ⟨⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6⟩, cr0, cr1, cr2, cr3, cr4, cr5, cr6⟩ :=
      mul4K_spec ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
    refine ⟨by simp [polyMulKron, hcap, mul4List], fun k hk => ?_⟩
    simp only [polyMulKron, hcap, mul4List]
    interval_cases k <;> simp only [List.getD_cons_zero, List.getD_cons_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, add_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd]
    · exact ⟨hr0, by rw [cr0]⟩
    · exact ⟨hr1, by rw [cr1]⟩
    · exact ⟨hr2, by rw [cr2]⟩
    · exact ⟨hr3, by rw [cr3]⟩
    · exact ⟨hr4, by rw [cr4]⟩
    · exact ⟨hr5, by rw [cr5]⟩
    · exact ⟨hr6, by rw [cr6]⟩
  by_cases h6 : m = 6
  · subst h6
    rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at ha
    rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hb
    have ha0 : a0 < 2 ^ N := hva 0 (by decide); have ha1 : a1 < 2 ^ N := hva 1 (by decide)
    have ha2 : a2 < 2 ^ N := hva 2 (by decide); have ha3 : a3 < 2 ^ N := hva 3 (by decide)
    have ha4 : a4 < 2 ^ N := hva 4 (by decide); have ha5 : a5 < 2 ^ N := hva 5 (by decide)
    have hb0 : b0 < 2 ^ N := hvb 0 (by decide); have hb1 : b1 < 2 ^ N := hvb 1 (by decide)
    have hb2 : b2 < 2 ^ N := hvb 2 (by decide); have hb3 : b3 < 2 ^ N := hvb 3 (by decide)
    have hb4 : b4 < 2 ^ N := hvb 4 (by decide); have hb5 : b5 < 2 ^ N := hvb 5 (by decide)
    have ⟨⟨hl0, hl1, hl2, hl3, hl4⟩, cl0, cl1, cl2, cl3, cl4⟩ := mul3K_spec ha0 ha1 ha2 hb0 hb1 hb2
    have ⟨⟨hh0, hh1, hh2, hh3, hh4⟩, ch0, ch1, ch2, ch3, ch4⟩ := mul3K_spec ha3 ha4 ha5 hb3 hb4 hb5
    have ⟨⟨hm0, hm1, hm2, hm3, hm4⟩, cm0, cm1, cm2, cm3, cm4⟩ := mul3K_spec
      (addN_lt ha0 ha3) (addN_lt ha1 ha4) (addN_lt ha2 ha5)
      (addN_lt hb0 hb3) (addN_lt hb1 hb4) (addN_lt hb2 hb5)
    refine ⟨by simp [polyMulKron, hcap, mul6KList], fun k hk => ?_⟩
    simp only [polyMulKron, hcap, mul6KList]
    interval_cases k <;> simp only [List.getD_cons_zero, List.getD_cons_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, add_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd]
    · exact ⟨hl0, by rw [cl0]⟩
    · exact ⟨hl1, by rw [cl1]⟩
    · exact ⟨hl2, by rw [cl2]⟩
    · exact ⟨addN_lt hl3 (subN_lt (subN_lt hm0 hl0) hh0), by
        rw [addN_cast hl3 (subN_lt (subN_lt hm0 hl0) hh0), subN_cast (subN_lt hm0 hl0) hh0,
            subN_cast hm0 hl0, cl3, cm0, cl0, ch0, addN_cast ha0 ha3, addN_cast hb0 hb3]; ring⟩
    · exact ⟨addN_lt hl4 (subN_lt (subN_lt hm1 hl1) hh1), by
        rw [addN_cast hl4 (subN_lt (subN_lt hm1 hl1) hh1), subN_cast (subN_lt hm1 hl1) hh1,
            subN_cast hm1 hl1, cl4, cm1, cl1, ch1,
            addN_cast ha0 ha3, addN_cast ha1 ha4, addN_cast hb0 hb3, addN_cast hb1 hb4]; ring⟩
    · exact ⟨subN_lt (subN_lt hm2 hl2) hh2, by
        rw [subN_cast (subN_lt hm2 hl2) hh2, subN_cast hm2 hl2, cm2, cl2, ch2,
            addN_cast ha0 ha3, addN_cast ha1 ha4, addN_cast ha2 ha5,
            addN_cast hb0 hb3, addN_cast hb1 hb4, addN_cast hb2 hb5]; ring⟩
    · exact ⟨addN_lt (subN_lt (subN_lt hm3 hl3) hh3) hh0, by
        rw [addN_cast (subN_lt (subN_lt hm3 hl3) hh3) hh0, subN_cast (subN_lt hm3 hl3) hh3,
            subN_cast hm3 hl3, cm3, cl3, ch3, ch0,
            addN_cast ha1 ha4, addN_cast ha2 ha5, addN_cast hb1 hb4, addN_cast hb2 hb5]; ring⟩
    · exact ⟨addN_lt (subN_lt (subN_lt hm4 hl4) hh4) hh1, by
        rw [addN_cast (subN_lt (subN_lt hm4 hl4) hh4) hh1, subN_cast (subN_lt hm4 hl4) hh4,
            subN_cast hm4 hl4, cm4, cl4, ch4, ch1,
            addN_cast ha2 ha5, addN_cast hb2 hb5]; ring⟩
    · exact ⟨hh2, by rw [ch2]⟩
    · exact ⟨hh3, by rw [ch3]⟩
    · exact ⟨hh4, by rw [ch4]⟩
  · have hfb : polyMulKron m S (2 ^ N - 1) a b =
        unpackKron S (2 ^ N - 1) (2 * m - 1) 0 (packKron S 0 a * packKron S 0 b) := by
      unfold polyMulKron; split <;> first | contradiction | rfl
    rw [show (polyMulKron m S (2 ^ N - 1) a b) = _ from hfb]
    exact polyMulKron_fallback hm1 hSm hNS ha hb hva hvb

theorem nat_eq_of_zmod_pow {N x y : ℕ} (hx : x < 2 ^ N) (hy : y < 2 ^ N)
    (he : (x : ZMod (2 ^ N)) = (y : ZMod (2 ^ N))) : x = y := by
  have hm := (ZMod.natCast_eq_natCast_iff' x y (2 ^ N)).mp he
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hm

theorem sq2K_eq {N a0 a1 : ℕ} (ha0 : a0 < 2 ^ N) (ha1 : a1 < 2 ^ N) :
    sq2K (2 ^ N) (2 ^ N - 1) a0 a1 = mul2K (2 ^ N) (2 ^ N - 1) a0 a1 a0 a1 := by
  have ⟨⟨hl0, hl1, hl2⟩, _, cl1, _⟩ := mul2K_spec ha0 ha1 ha0 ha1
  have hab : mulN (2 ^ N - 1) a0 a1 < 2 ^ N := mulN_lt
  refine Prod.ext rfl (Prod.ext (nat_eq_of_zmod_pow (addN_lt hab hab) hl1 ?_) rfl)
  dsimp only [sq2K]; rw [addN_cast hab hab, mulN_cast, cl1]; ring

theorem sq3K_eq {N a0 a1 a2 : ℕ} (ha0 : a0 < 2 ^ N) (ha1 : a1 < 2 ^ N) (ha2 : a2 < 2 ^ N) :
    sq3K (2 ^ N) (2 ^ N - 1) a0 a1 a2 = mul3K (2 ^ N) (2 ^ N - 1) a0 a1 a2 a0 a1 a2 := by
  have ⟨⟨_, hr1, hr2, hr3, _⟩, _, cr1, cr2, cr3, _⟩ := mul3K_spec ha0 ha1 ha2 ha0 ha1 ha2
  have hp1 : mulN (2 ^ N - 1) a1 a1 < 2 ^ N := mulN_lt
  have h01 : mulN (2 ^ N - 1) a0 a1 < 2 ^ N := mulN_lt
  have h02 : mulN (2 ^ N - 1) a0 a2 < 2 ^ N := mulN_lt
  have h12 : mulN (2 ^ N - 1) a1 a2 < 2 ^ N := mulN_lt
  refine Prod.ext rfl (Prod.ext (nat_eq_of_zmod_pow (addN_lt h01 h01) hr1 ?_)
    (Prod.ext (nat_eq_of_zmod_pow (addN_lt (addN_lt h02 h02) hp1) hr2 ?_)
      (Prod.ext (nat_eq_of_zmod_pow (addN_lt h12 h12) hr3 ?_) rfl)))
  · dsimp only [sq3K]; rw [addN_cast h01 h01, mulN_cast, cr1]; ring
  · dsimp only [sq3K]; rw [addN_cast (addN_lt h02 h02) hp1, addN_cast h02 h02, mulN_cast, mulN_cast, cr2]; ring
  · dsimp only [sq3K]; rw [addN_cast h12 h12, mulN_cast, cr3]; ring

theorem sq4K_eq {N a0 a1 a2 a3 : ℕ}
    (ha0 : a0 < 2 ^ N) (ha1 : a1 < 2 ^ N) (ha2 : a2 < 2 ^ N) (ha3 : a3 < 2 ^ N) :
    sq4K (2 ^ N) (2 ^ N - 1) a0 a1 a2 a3 = mul4K (2 ^ N) (2 ^ N - 1) a0 a1 a2 a3 a0 a1 a2 a3 := by
  unfold sq4K mul4K
  rw [sq2K_eq ha0 ha1, sq2K_eq ha2 ha3, sq2K_eq (addN_lt ha0 ha2) (addN_lt ha1 ha3)]

theorem polySqKron_eq_mul {m N S : ℕ} {a : List ℕ} (ha : a.length = m)
    (hva : ∀ i < m, a.getD i 0 < 2 ^ N) :
    polySqKron m S (2 ^ N - 1) a = polyMulKron m S (2 ^ N - 1) a a := by
  have hcap : 2 ^ N - 1 + 1 = 2 ^ N := Nat.sub_add_cancel (Nat.two_pow_pos N)
  match m with
  | 3 =>
    rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at ha
    have h0 : a0 < 2 ^ N := hva 0 (by decide); have h1 : a1 < 2 ^ N := hva 1 (by decide)
    have h2 : a2 < 2 ^ N := hva 2 (by decide)
    simp only [polySqKron, polyMulKron, hcap, sq3List, mul3List]
    rw [sq3K_eq h0 h1 h2]
  | 4 =>
    rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at ha
    have h0 : a0 < 2 ^ N := hva 0 (by decide); have h1 : a1 < 2 ^ N := hva 1 (by decide)
    have h2 : a2 < 2 ^ N := hva 2 (by decide); have h3 : a3 < 2 ^ N := hva 3 (by decide)
    simp only [polySqKron, polyMulKron, hcap, sq4List, mul4List]
    rw [sq4K_eq h0 h1 h2 h3]
  | 6 =>
    rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at ha
    have h0 : a0 < 2 ^ N := hva 0 (by decide); have h1 : a1 < 2 ^ N := hva 1 (by decide)
    have h2 : a2 < 2 ^ N := hva 2 (by decide); have h3 : a3 < 2 ^ N := hva 3 (by decide)
    have h4 : a4 < 2 ^ N := hva 4 (by decide); have h5 : a5 < 2 ^ N := hva 5 (by decide)
    simp only [polySqKron, polyMulKron, hcap, sq6KList, mul6KList]
    rw [sq3K_eq h0 h1 h2, sq3K_eq h3 h4 h5,
        sq3K_eq (addN_lt h0 h3) (addN_lt h1 h4) (addN_lt h2 h5)]
  | 0 | 1 | 2 | 5 | _ + 7 => rfl

theorem c9_mul_part {N : ℕ} {x y : C9St} {F G : ℕ → ZMod (2 ^ N)}
    (hvx : x.1.1 < 2 ^ N ∧ x.1.2.1 < 2 ^ N ∧ x.1.2.2 < 2 ^ N ∧
           x.2.1.length = 3 ∧ x.2.2.length = 3 ∧
           (∀ j < 3, x.2.1.getD j 0 < 2 ^ N ∧ x.2.2.getD j 0 < 2 ^ N))
    (hvy : y.1.1 < 2 ^ N ∧ y.1.2.1 < 2 ^ N ∧ y.1.2.2 < 2 ^ N ∧
           y.2.1.length = 3 ∧ y.2.2.length = 3 ∧
           (∀ j < 3, y.2.1.getD j 0 < 2 ^ N ∧ y.2.2.getD j 0 < 2 ^ N))
    (hrx : (x.1.1 : ZMod (2 ^ N)) = (F 0 + F 3 + F 6) + (F 1 + F 4 + F 7) + (F 2 + F 5 + F 8) ∧
           (x.1.2.1 : ZMod (2 ^ N)) = (F 0 + F 3 + F 6) - (F 2 + F 5 + F 8) ∧
           (x.1.2.2 : ZMod (2 ^ N)) = (F 1 + F 4 + F 7) - (F 2 + F 5 + F 8) ∧
           ∀ j < 3, (x.2.1.getD j 0 : ZMod (2 ^ N)) = F j - F (j + 6) ∧
                    (x.2.2.getD j 0 : ZMod (2 ^ N)) = F (j + 3) - F (j + 6))
    (hry : (y.1.1 : ZMod (2 ^ N)) = (G 0 + G 3 + G 6) + (G 1 + G 4 + G 7) + (G 2 + G 5 + G 8) ∧
           (y.1.2.1 : ZMod (2 ^ N)) = (G 0 + G 3 + G 6) - (G 2 + G 5 + G 8) ∧
           (y.1.2.2 : ZMod (2 ^ N)) = (G 1 + G 4 + G 7) - (G 2 + G 5 + G 8) ∧
           ∀ j < 3, (y.2.1.getD j 0 : ZMod (2 ^ N)) = G j - G (j + 6) ∧
                    (y.2.2.getD j 0 : ZMod (2 ^ N)) = G (j + 3) - G (j + 6)) :
    let z := (grC9 N (2 ^ N) (2 ^ N - 1)).ops.mul x y
    let H := cyc1 9 F G
    (z.1.1 < 2 ^ N ∧ z.1.2.1 < 2 ^ N ∧ z.1.2.2 < 2 ^ N ∧
     z.2.1.length = 3 ∧ z.2.2.length = 3 ∧
     ∀ j < 3, z.2.1.getD j 0 < 2 ^ N ∧ z.2.2.getD j 0 < 2 ^ N) ∧
    ((z.1.1 : ZMod (2 ^ N)) = (H 0 + H 3 + H 6) + (H 1 + H 4 + H 7) + (H 2 + H 5 + H 8) ∧
     (z.1.2.1 : ZMod (2 ^ N)) = (H 0 + H 3 + H 6) - (H 2 + H 5 + H 8) ∧
     (z.1.2.2 : ZMod (2 ^ N)) = (H 1 + H 4 + H 7) - (H 2 + H 5 + H 8) ∧
     ∀ j < 3, (z.2.1.getD j 0 : ZMod (2 ^ N)) = H j - H (j + 6) ∧
              (z.2.2.getD j 0 : ZMod (2 ^ N)) = H (j + 3) - H (j + 6)) := by
  have hS3 : 3 * 2 ^ (2 * N) ≤ 2 ^ (2 * N + 2) := by
    rw [pow_add]; norm_num; nlinarith [Nat.two_pow_pos (2 * N)]
  have hsx := listAddN_spec hvx.2.2.2.1 hvx.2.2.2.2.1 (fun j hj => (hvx.2.2.2.2.2 j hj).1) (fun j hj => (hvx.2.2.2.2.2 j hj).2)
  have hsy := listAddN_spec hvy.2.2.2.1 hvy.2.2.2.2.1 (fun j hj => (hvy.2.2.2.2.2 j hj).1) (fun j hj => (hvy.2.2.2.2.2 j hj).2)
  have hu := polyMulKron_spec (by decide : 1 ≤ 3) hS3 (by omega) hvx.2.2.2.1 hvy.2.2.2.1
    (fun j hj => (hvx.2.2.2.2.2 j hj).1) (fun j hj => (hvy.2.2.2.2.2 j hj).1)
  have hv := polyMulKron_spec (by decide : 1 ≤ 3) hS3 (by omega) hvx.2.2.2.2.1 hvy.2.2.2.2.1
    (fun j hj => (hvx.2.2.2.2.2 j hj).2) (fun j hj => (hvy.2.2.2.2.2 j hj).2)
  have hw := polyMulKron_spec (by decide : 1 ≤ 3) hS3 (by omega) hsx.1 hsy.1
    (fun j hj => (hsx.2 j hj).1) (fun j hj => (hsy.2 j hj).1)
  dsimp only at hu hv hw
  have hrr := listSubN_spec hu.1 hv.1 (fun k hk => (hu.2 k hk).1) (fun k hk => (hv.2 k hk).1)
  have hwu := listSubN_spec hw.1 hu.1 (fun k hk => (hw.2 k hk).1) (fun k hk => (hu.2 k hk).1)
  have h2v := listAddN_spec hv.1 hv.1 (fun k hk => (hv.2 k hk).1) (fun k hk => (hv.2 k hk).1)
  have hri := listSubN_spec hwu.1 h2v.1 (fun k hk => (hwu.2 k hk).1) (fun k hk => (h2v.2 k hk).1)
  have hrrc : ∀ k < 5, ((listSubN (2 ^ N) (polyMulKron 3 (2 * N + 2) (2 ^ N - 1) x.2.1 y.2.1)
      (polyMulKron 3 (2 * N + 2) (2 ^ N - 1) x.2.2 y.2.2)).getD k 0 : ZMod (2 ^ N)) =
      ∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then
        (F i - F (i + 6)) * (G j - G (j + 6)) - (F (i + 3) - F (i + 6)) * (G (j + 3) - G (j + 6)) else 0 := by
    intro k hk; rw [(hrr.2 k hk).2, (hu.2 k hk).2, (hv.2 k hk).2, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i hi; rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j hj
    have hi' := mem_range.mp hi; have hj' := mem_range.mp hj
    split_ifs <;> simp only [(hrx.2.2.2 i hi').1, (hrx.2.2.2 i hi').2, (hry.2.2.2 j hj').1, (hry.2.2.2 j hj').2, sub_self]
  have hric : ∀ k < 5, ((listSubN (2 ^ N) (listSubN (2 ^ N)
      (polyMulKron 3 (2 * N + 2) (2 ^ N - 1) (listAddN (2 ^ N) x.2.1 x.2.2) (listAddN (2 ^ N) y.2.1 y.2.2))
      (polyMulKron 3 (2 * N + 2) (2 ^ N - 1) x.2.1 y.2.1))
      (listAddN (2 ^ N) (polyMulKron 3 (2 * N + 2) (2 ^ N - 1) x.2.2 y.2.2)
        (polyMulKron 3 (2 * N + 2) (2 ^ N - 1) x.2.2 y.2.2))).getD k 0 : ZMod (2 ^ N)) =
      ∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then
        ((F i - F (i + 6)) + (F (i + 3) - F (i + 6))) * ((G j - G (j + 6)) + (G (j + 3) - G (j + 6))) -
        (F i - F (i + 6)) * (G j - G (j + 6)) - 2 * ((F (i + 3) - F (i + 6)) * (G (j + 3) - G (j + 6))) else 0 := by
    intro k hk
    rw [(hri.2 k hk).2, (hwu.2 k hk).2, (h2v.2 k hk).2, (hw.2 k hk).2, (hu.2 k hk).2, (hv.2 k hk).2]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i hi
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j hj
    have hi' := mem_range.mp hi; have hj' := mem_range.mp hj
    split_ifs
    · rw [(hsx.2 i hi').2, (hsy.2 j hj').2, (hrx.2.2.2 i hi').1, (hrx.2.2.2 i hi').2,
          (hry.2.2.2 j hj').1, (hry.2.2.2 j hj').2]; ring
    · ring
  refine ⟨⟨mulN_lt, subN_lt mulN_lt mulN_lt, subN_lt (subN_lt mulN_lt mulN_lt) (addN_lt mulN_lt mulN_lt),
    rfl, rfl, fun j hj => by
      interval_cases j <;> simp only [grC9, reduceX3Omega, List.getD_cons_zero, List.getD_cons_succ]
      · exact ⟨subN_lt (hrr.2 0 (by decide)).1 (hri.2 3 (by decide)).1,
               subN_lt (addN_lt (hri.2 0 (by decide)).1 (hrr.2 3 (by decide)).1) (hri.2 3 (by decide)).1⟩
      · exact ⟨subN_lt (hrr.2 1 (by decide)).1 (hri.2 4 (by decide)).1,
               subN_lt (addN_lt (hri.2 1 (by decide)).1 (hrr.2 4 (by decide)).1) (hri.2 4 (by decide)).1⟩
      · exact ⟨(hrr.2 2 (by decide)).1, (hri.2 2 (by decide)).1⟩⟩, ?_, ?_, ?_, ?_⟩
  · dsimp only [grC9]; rw [mulN_cast, hrx.1, hry.1]
    simp only [cyc1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
  · dsimp only [grC9]; rw [subN_cast mulN_lt mulN_lt, mulN_cast, mulN_cast, hrx.2.1, hry.2.1, hrx.2.2.1, hry.2.2.1]
    simp only [cyc1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
  · dsimp only [grC9]
    rw [subN_cast (subN_lt mulN_lt mulN_lt) (addN_lt mulN_lt mulN_lt),
        subN_cast mulN_lt mulN_lt, addN_cast mulN_lt mulN_lt, mulN_cast, mulN_cast, mulN_cast,
        addN_cast hvx.2.1 hvx.2.2.1, addN_cast hvy.2.1 hvy.2.2.1,
        hrx.2.1, hrx.2.2.1, hry.2.1, hry.2.2.1]
    simp only [cyc1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
  · intro j hj
    interval_cases j <;> simp only [grC9, reduceX3Omega, List.getD_cons_zero, List.getD_cons_succ]
    · constructor
      · rw [subN_cast (hrr.2 0 (by decide)).1 (hri.2 3 (by decide)).1, hrrc 0 (by decide), hric 3 (by decide)]
        simp only [cyc1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
      · rw [subN_cast (addN_lt (hri.2 0 (by decide)).1 (hrr.2 3 (by decide)).1) (hri.2 3 (by decide)).1,
            addN_cast (hri.2 0 (by decide)).1 (hrr.2 3 (by decide)).1,
            hric 0 (by decide), hrrc 3 (by decide), hric 3 (by decide)]
        simp only [cyc1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
    · constructor
      · rw [subN_cast (hrr.2 1 (by decide)).1 (hri.2 4 (by decide)).1, hrrc 1 (by decide), hric 4 (by decide)]
        simp only [cyc1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
      · rw [subN_cast (addN_lt (hri.2 1 (by decide)).1 (hrr.2 4 (by decide)).1) (hri.2 4 (by decide)).1,
            addN_cast (hri.2 1 (by decide)).1 (hrr.2 4 (by decide)).1,
            hric 1 (by decide), hrrc 4 (by decide), hric 4 (by decide)]
        simp only [cyc1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
    · constructor
      · rw [hrrc 2 (by decide)]
        simp only [cyc1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
      · rw [hric 2 (by decide)]
        simp only [cyc1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring

noncomputable def grC9Spec (N : ℕ) : GRSpec N (fun i => i < 9) (cyc1 9) (grC9 N (2 ^ N) (2 ^ N - 1)) where
  valid x := x.1.1 < 2 ^ N ∧ x.1.2.1 < 2 ^ N ∧ x.1.2.2 < 2 ^ N ∧
             x.2.1.length = 3 ∧ x.2.2.length = 3 ∧
             ∀ j < 3, x.2.1.getD j 0 < 2 ^ N ∧ x.2.2.getD j 0 < 2 ^ N
  rep x F :=
    (x.1.1 : ZMod (2 ^ N)) = (F 0 + F 3 + F 6) + (F 1 + F 4 + F 7) + (F 2 + F 5 + F 8) ∧
    (x.1.2.1 : ZMod (2 ^ N)) = (F 0 + F 3 + F 6) - (F 2 + F 5 + F 8) ∧
    (x.1.2.2 : ZMod (2 ^ N)) = (F 1 + F 4 + F 7) - (F 2 + F 5 + F 8) ∧
    ∀ j < 3, (x.2.1.getD j 0 : ZMod (2 ^ N)) = F j - F (j + 6) ∧
             (x.2.2.getD j 0 : ZMod (2 ^ N)) = F (j + 3) - F (j + 6)
  rep_congr h hx :=
    ⟨by rw [hx.1]; simp only [h], by rw [hx.2.1]; simp only [h], by rw [hx.2.2.1]; simp only [h],
     fun j hj => ⟨by rw [(hx.2.2.2 j hj).1, h, h], by rw [(hx.2.2.2 j hj).2, h, h]⟩⟩
  okAdd hx hy hrx hry := by
    have ha1 := listAddN_spec hx.2.2.2.1 hy.2.2.2.1 (fun j hj => (hx.2.2.2.2.2 j hj).1) (fun j hj => (hy.2.2.2.2.2 j hj).1)
    have ha2 := listAddN_spec hx.2.2.2.2.1 hy.2.2.2.2.1 (fun j hj => (hx.2.2.2.2.2 j hj).2) (fun j hj => (hy.2.2.2.2.2 j hj).2)
    refine ⟨⟨addN_lt hx.1 hy.1, addN_lt hx.2.1 hy.2.1, addN_lt hx.2.2.1 hy.2.2.1, ha1.1, ha2.1,
      fun j hj => ⟨(ha1.2 j hj).1, (ha2.2 j hj).1⟩⟩,
      by dsimp [grC9]; rw [addN_cast hx.1 hy.1, hrx.1, hry.1]; ring,
      by dsimp [grC9]; rw [addN_cast hx.2.1 hy.2.1, hrx.2.1, hry.2.1]; ring,
      by dsimp [grC9]; rw [addN_cast hx.2.2.1 hy.2.2.1, hrx.2.2.1, hry.2.2.1]; ring,
      fun j hj => ⟨by dsimp [grC9]; rw [(ha1.2 j hj).2, (hrx.2.2.2 j hj).1, (hry.2.2.2 j hj).1]; ring,
                   by dsimp [grC9]; rw [(ha2.2 j hj).2, (hrx.2.2.2 j hj).2, (hry.2.2.2 j hj).2]; ring⟩⟩
  okSub hx hy hrx hry := by
    have hs1 := listSubN_spec hx.2.2.2.1 hy.2.2.2.1 (fun j hj => (hx.2.2.2.2.2 j hj).1) (fun j hj => (hy.2.2.2.2.2 j hj).1)
    have hs2 := listSubN_spec hx.2.2.2.2.1 hy.2.2.2.2.1 (fun j hj => (hx.2.2.2.2.2 j hj).2) (fun j hj => (hy.2.2.2.2.2 j hj).2)
    refine ⟨⟨subN_lt hx.1 hy.1, subN_lt hx.2.1 hy.2.1, subN_lt hx.2.2.1 hy.2.2.1, hs1.1, hs2.1,
      fun j hj => ⟨(hs1.2 j hj).1, (hs2.2 j hj).1⟩⟩,
      by dsimp [grC9]; rw [subN_cast hx.1 hy.1, hrx.1, hry.1]; ring,
      by dsimp [grC9]; rw [subN_cast hx.2.1 hy.2.1, hrx.2.1, hry.2.1]; ring,
      by dsimp [grC9]; rw [subN_cast hx.2.2.1 hy.2.2.1, hrx.2.2.1, hry.2.2.1]; ring,
      fun j hj => ⟨by dsimp [grC9]; rw [(hs1.2 j hj).2, (hrx.2.2.2 j hj).1, (hry.2.2.2 j hj).1]; ring,
                   by dsimp [grC9]; rw [(hs2.2 j hj).2, (hrx.2.2.2 j hj).2, (hry.2.2.2 j hj).2]; ring⟩⟩
  okMul hx hy hrx hry := c9_mul_part hx hy hrx hry
  okSq {x F} hx hrx := by
    have hS3 : 3 * 2 ^ (2 * N) ≤ 2 ^ (2 * N + 2) := by
      rw [pow_add]; norm_num; nlinarith [Nat.two_pow_pos (2 * N)]
    have hp := hx.2.2.2.1; have hq := hx.2.2.2.2.1
    have hvp : ∀ j < 3, x.2.1.getD j 0 < 2 ^ N := fun j hj => (hx.2.2.2.2.2 j hj).1
    have hvq : ∀ j < 3, x.2.2.getD j 0 < 2 ^ N := fun j hj => (hx.2.2.2.2.2 j hj).2
    have hadd := listAddN_spec hp hq hvp hvq
    have hsub := listSubN_spec hp hq hvp hvq
    have h2p := listAddN_spec hp hp hvp hvp
    have h2pq := listSubN_spec h2p.1 hq (fun j hj => (h2p.2 j hj).1) hvq
    have hu := polyMulKron_spec (by decide : 1 ≤ 3) hS3 (by omega) hp hp hvp hvp
    have hv := polyMulKron_spec (by decide : 1 ≤ 3) hS3 (by omega) hq hq hvq hvq
    have hw := polyMulKron_spec (by decide : 1 ≤ 3) hS3 (by omega) hadd.1 hadd.1
      (fun j hj => (hadd.2 j hj).1) (fun j hj => (hadd.2 j hj).1)
    have hrr := polyMulKron_spec (by decide : 1 ≤ 3) hS3 (by omega) hadd.1 hsub.1
      (fun j hj => (hadd.2 j hj).1) (fun j hj => (hsub.2 j hj).1)
    have hri := polyMulKron_spec (by decide : 1 ≤ 3) hS3 (by omega) hq h2pq.1
      hvq (fun j hj => (h2pq.2 j hj).1)
    have hrr0 := listSubN_spec hu.1 hv.1 (fun k hk => (hu.2 k hk).1) (fun k hk => (hv.2 k hk).1)
    have hwu := listSubN_spec hw.1 hu.1 (fun k hk => (hw.2 k hk).1) (fun k hk => (hu.2 k hk).1)
    have h2v := listAddN_spec hv.1 hv.1 (fun k hk => (hv.2 k hk).1) (fun k hk => (hv.2 k hk).1)
    have hri0 := listSubN_spec hwu.1 h2v.1 (fun k hk => (hwu.2 k hk).1) (fun k hk => (h2v.2 k hk).1)
    have hrr_eq : polyMulKron 3 (2 * N + 2) (2 ^ N - 1) (listAddN (2 ^ N) x.2.1 x.2.2) (listSubN (2 ^ N) x.2.1 x.2.2) =
        listSubN (2 ^ N) (polyMulKron 3 (2 * N + 2) (2 ^ N - 1) x.2.1 x.2.1)
                         (polyMulKron 3 (2 * N + 2) (2 ^ N - 1) x.2.2 x.2.2) := by
      apply List.ext_getElem (hrr.1.trans hrr0.1.symm); intro k hk1 hk2
      rw [hrr.1] at hk1
      rw [← List.getD_eq_getElem _ 0 (hrr.1.symm ▸ hk1), ← List.getD_eq_getElem _ 0 (hrr0.1.symm ▸ hk1)]
      apply nat_eq_of_zmod_pow (hrr.2 k hk1).1 (hrr0.2 k hk1).1
      rw [(hrr.2 k hk1).2, (hrr0.2 k hk1).2, (hu.2 k hk1).2, (hv.2 k hk1).2]
      have hcomm : ∑ i ∈ range 3, ∑ j ∈ range 3, (if i + j = k then (x.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.1.getD j 0 : ZMod (2 ^ N)) else 0) =
          ∑ i ∈ range 3, ∑ j ∈ range 3, (if i + j = k then (x.2.1.getD i 0 : ZMod (2 ^ N)) * (x.2.2.getD j 0 : ZMod (2 ^ N)) else 0) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [add_comm j i]; split_ifs <;> ring
      have hexp : ∑ i ∈ range 3, ∑ j ∈ range 3, (if i + j = k then ((listAddN (2 ^ N) x.2.1 x.2.2).getD i 0 : ZMod (2 ^ N)) *
            ((listSubN (2 ^ N) x.2.1 x.2.2).getD j 0 : ZMod (2 ^ N)) else 0) =
          (∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then (x.2.1.getD i 0 : ZMod (2 ^ N)) * (x.2.1.getD j 0 : ZMod (2 ^ N)) else 0) -
          (∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then (x.2.1.getD i 0 : ZMod (2 ^ N)) * (x.2.2.getD j 0 : ZMod (2 ^ N)) else 0) +
          (∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then (x.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.1.getD j 0 : ZMod (2 ^ N)) else 0) -
          (∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then (x.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.2.getD j 0 : ZMod (2 ^ N)) else 0) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        split_ifs
        · rw [(hadd.2 i (mem_range.mp hi)).2, (hsub.2 j (mem_range.mp hj)).2]; ring
        · ring
      rw [hexp, hcomm]; ring
    have hri_eq : polyMulKron 3 (2 * N + 2) (2 ^ N - 1) x.2.2 (listSubN (2 ^ N) (listAddN (2 ^ N) x.2.1 x.2.1) x.2.2) =
        listSubN (2 ^ N) (listSubN (2 ^ N)
            (polyMulKron 3 (2 * N + 2) (2 ^ N - 1) (listAddN (2 ^ N) x.2.1 x.2.2) (listAddN (2 ^ N) x.2.1 x.2.2))
            (polyMulKron 3 (2 * N + 2) (2 ^ N - 1) x.2.1 x.2.1))
          (listAddN (2 ^ N) (polyMulKron 3 (2 * N + 2) (2 ^ N - 1) x.2.2 x.2.2)
                            (polyMulKron 3 (2 * N + 2) (2 ^ N - 1) x.2.2 x.2.2)) := by
      apply List.ext_getElem (hri.1.trans hri0.1.symm); intro k hk1 hk2
      rw [hri.1] at hk1
      rw [← List.getD_eq_getElem _ 0 (hri.1.symm ▸ hk1), ← List.getD_eq_getElem _ 0 (hri0.1.symm ▸ hk1)]
      apply nat_eq_of_zmod_pow (hri.2 k hk1).1 (hri0.2 k hk1).1
      rw [(hri.2 k hk1).2, (hri0.2 k hk1).2, (hwu.2 k hk1).2, (h2v.2 k hk1).2,
          (hw.2 k hk1).2, (hu.2 k hk1).2, (hv.2 k hk1).2]
      have hcomm : ∑ i ∈ range 3, ∑ j ∈ range 3, (if i + j = k then (x.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.1.getD j 0 : ZMod (2 ^ N)) else 0) =
          ∑ i ∈ range 3, ∑ j ∈ range 3, (if i + j = k then (x.2.1.getD i 0 : ZMod (2 ^ N)) * (x.2.2.getD j 0 : ZMod (2 ^ N)) else 0) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [add_comm j i]; split_ifs <;> ring
      have hl : ∑ i ∈ range 3, ∑ j ∈ range 3, (if i + j = k then (x.2.2.getD i 0 : ZMod (2 ^ N)) *
            ((listSubN (2 ^ N) (listAddN (2 ^ N) x.2.1 x.2.1) x.2.2).getD j 0 : ZMod (2 ^ N)) else 0) =
          2 * (∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then (x.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.1.getD j 0 : ZMod (2 ^ N)) else 0) -
          (∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then (x.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.2.getD j 0 : ZMod (2 ^ N)) else 0) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
        split_ifs
        · rw [(h2pq.2 j (mem_range.mp hj)).2, (h2p.2 j (mem_range.mp hj)).2]; ring
        · ring
      have hr : (∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then ((listAddN (2 ^ N) x.2.1 x.2.2).getD i 0 : ZMod (2 ^ N)) *
            ((listAddN (2 ^ N) x.2.1 x.2.2).getD j 0 : ZMod (2 ^ N)) else 0) -
          (∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then (x.2.1.getD i 0 : ZMod (2 ^ N)) * (x.2.1.getD j 0 : ZMod (2 ^ N)) else 0) -
          ((∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then (x.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.2.getD j 0 : ZMod (2 ^ N)) else 0) +
           (∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then (x.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.2.getD j 0 : ZMod (2 ^ N)) else 0)) =
          (∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then (x.2.1.getD i 0 : ZMod (2 ^ N)) * (x.2.2.getD j 0 : ZMod (2 ^ N)) else 0) +
          (∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then (x.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.1.getD j 0 : ZMod (2 ^ N)) else 0) -
          (∑ i ∈ range 3, ∑ j ∈ range 3, if i + j = k then (x.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.2.getD j 0 : ZMod (2 ^ N)) else 0) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        split_ifs
        · rw [(hadd.2 i (mem_range.mp hi)).2, (hadd.2 j (mem_range.mp hj)).2]; ring
        · ring
      rw [hl, hr, hcomm]; ring
    have hc3_re : mulN (2 ^ N - 1) (addN (2 ^ N) x.1.2.1 x.1.2.2) (subN (2 ^ N) x.1.2.1 x.1.2.2) =
        subN (2 ^ N) (mulN (2 ^ N - 1) x.1.2.1 x.1.2.1) (mulN (2 ^ N - 1) x.1.2.2 x.1.2.2) := by
      apply nat_eq_of_zmod_pow mulN_lt (subN_lt mulN_lt mulN_lt)
      rw [mulN_cast, addN_cast hx.2.1 hx.2.2.1, subN_cast hx.2.1 hx.2.2.1,
          subN_cast mulN_lt mulN_lt, mulN_cast, mulN_cast]; ring
    have hc3_im : mulN (2 ^ N - 1) x.1.2.2 (subN (2 ^ N) (addN (2 ^ N) x.1.2.1 x.1.2.1) x.1.2.2) =
        subN (2 ^ N) (subN (2 ^ N) (mulN (2 ^ N - 1) (addN (2 ^ N) x.1.2.1 x.1.2.2) (addN (2 ^ N) x.1.2.1 x.1.2.2))
            (mulN (2 ^ N - 1) x.1.2.1 x.1.2.1))
          (addN (2 ^ N) (mulN (2 ^ N - 1) x.1.2.2 x.1.2.2) (mulN (2 ^ N - 1) x.1.2.2 x.1.2.2)) := by
      apply nat_eq_of_zmod_pow mulN_lt (subN_lt (subN_lt mulN_lt mulN_lt) (addN_lt mulN_lt mulN_lt))
      rw [mulN_cast, subN_cast (addN_lt hx.2.1 hx.2.1) hx.2.2.1, addN_cast hx.2.1 hx.2.1,
          subN_cast (subN_lt mulN_lt mulN_lt) (addN_lt mulN_lt mulN_lt), subN_cast mulN_lt mulN_lt,
          addN_cast mulN_lt mulN_lt, mulN_cast, mulN_cast, mulN_cast, addN_cast hx.2.1 hx.2.2.1]; ring
    have hsq : (grC9 N (2 ^ N) (2 ^ N - 1)).ops.sq x = (grC9 N (2 ^ N) (2 ^ N - 1)).ops.mul x x := by
      dsimp only [grC9]; rw [hc3_re, hc3_im, hrr_eq, hri_eq]
    rw [hsq]; exact c9_mul_part hx hx hrx hrx
  scaleO_pos := by show 0 < 9; decide
  scaleO_odd := by show Nat.Coprime 9 2; decide
  fwd_ok {f F} hf := by
    have hv : ∀ i < 9, f i < 2 ^ N := fun i hi => (hf i hi).1
    have hc : ∀ i < 9, (f i : ZMod (2 ^ N)) = F i := fun i hi => (hf i hi).2
    have h0 := addN_lt (addN_lt (hv 0 (by decide)) (hv 3 (by decide))) (hv 6 (by decide))
    have h1 := addN_lt (addN_lt (hv 1 (by decide)) (hv 4 (by decide))) (hv 7 (by decide))
    have h2 := addN_lt (addN_lt (hv 2 (by decide)) (hv 5 (by decide))) (hv 8 (by decide))
    refine ⟨⟨addN_lt (addN_lt h0 h1) h2, subN_lt h0 h2, subN_lt h1 h2, rfl, rfl, fun j hj => by
      interval_cases j <;> simp only [grC9, List.getD_cons_zero, List.getD_cons_succ] <;>
        exact ⟨subN_lt (hv _ (by decide)) (hv _ (by decide)), subN_lt (hv _ (by decide)) (hv _ (by decide))⟩⟩,
      by dsimp [grC9]; rw [addN_cast (addN_lt h0 h1) h2, addN_cast h0 h1,
           addN_cast (addN_lt (hv 0 (by decide)) (hv 3 (by decide))) (hv 6 (by decide)),
           addN_cast (hv 0 (by decide)) (hv 3 (by decide)),
           addN_cast (addN_lt (hv 1 (by decide)) (hv 4 (by decide))) (hv 7 (by decide)),
           addN_cast (hv 1 (by decide)) (hv 4 (by decide)),
           addN_cast (addN_lt (hv 2 (by decide)) (hv 5 (by decide))) (hv 8 (by decide)),
           addN_cast (hv 2 (by decide)) (hv 5 (by decide)),
           hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide),
           hc 4 (by decide), hc 5 (by decide), hc 6 (by decide), hc 7 (by decide), hc 8 (by decide)],
      by dsimp [grC9]; rw [subN_cast h0 h2,
           addN_cast (addN_lt (hv 0 (by decide)) (hv 3 (by decide))) (hv 6 (by decide)),
           addN_cast (hv 0 (by decide)) (hv 3 (by decide)),
           addN_cast (addN_lt (hv 2 (by decide)) (hv 5 (by decide))) (hv 8 (by decide)),
           addN_cast (hv 2 (by decide)) (hv 5 (by decide)),
           hc 0 (by decide), hc 3 (by decide), hc 6 (by decide), hc 2 (by decide), hc 5 (by decide), hc 8 (by decide)],
      by dsimp [grC9]; rw [subN_cast h1 h2,
           addN_cast (addN_lt (hv 1 (by decide)) (hv 4 (by decide))) (hv 7 (by decide)),
           addN_cast (hv 1 (by decide)) (hv 4 (by decide)),
           addN_cast (addN_lt (hv 2 (by decide)) (hv 5 (by decide))) (hv 8 (by decide)),
           addN_cast (hv 2 (by decide)) (hv 5 (by decide)),
           hc 1 (by decide), hc 4 (by decide), hc 7 (by decide), hc 2 (by decide), hc 5 (by decide), hc 8 (by decide)],
      fun j hj => by
        interval_cases j <;> simp only [grC9, List.getD_cons_zero, List.getD_cons_succ] <;>
          exact ⟨by rw [subN_cast (hv _ (by decide)) (hv _ (by decide)), hc _ (by decide), hc _ (by decide)],
                 by rw [subN_cast (hv _ (by decide)) (hv _ (by decide)), hc _ (by decide), hc _ (by decide)]⟩⟩
  inv_ok {x F c} hx hrx hc := by
    have htri_lt : ∀ t, t < 2 ^ N → addN (2 ^ N) (addN (2 ^ N) t t) t < 2 ^ N := fun t ht =>
      addN_lt (addN_lt ht ht) ht
    have htri_c : ∀ t (ht : t < 2 ^ N),
        ((addN (2 ^ N) (addN (2 ^ N) t t) t : ℕ) : ZMod (2 ^ N)) = 3 * (t : ZMod (2 ^ N)) := fun t ht => by
      rw [addN_cast (addN_lt ht ht) ht, addN_cast ht ht]; ring
    dsimp only [grC9]
    set j := c % 3; set q := c / 3
    have hj3 : j < 3 := Nat.mod_lt c (by decide)
    have hq3 : q < 3 := by omega
    let c3j :=
      if j = 0 then subN (2 ^ N) (addN (2 ^ N) x.1.1 (addN (2 ^ N) x.1.2.1 x.1.2.1)) x.1.2.2
      else if j = 1 then subN (2 ^ N) (addN (2 ^ N) x.1.1 (addN (2 ^ N) x.1.2.2 x.1.2.2)) x.1.2.1
      else subN (2 ^ N) (subN (2 ^ N) x.1.1 x.1.2.1) x.1.2.2
    have hc3_lt : c3j < 2 ^ N := by
      dsimp only [c3j]
      interval_cases j
      · rw [if_pos rfl]; exact subN_lt (addN_lt hx.1 (addN_lt hx.2.1 hx.2.1)) hx.2.2.1
      · rw [if_neg (by decide), if_pos rfl]; exact subN_lt (addN_lt hx.1 (addN_lt hx.2.2.1 hx.2.2.1)) hx.2.1
      · rw [if_neg (by decide), if_neg (by decide)]; exact subN_lt (subN_lt hx.1 hx.2.1) hx.2.2.1
    have hc3_c : (c3j : ZMod (2 ^ N)) = 3 * (F j + F (j + 3) + F (j + 6)) := by
      dsimp only [c3j]
      interval_cases j
      · rw [if_pos rfl, subN_cast (addN_lt hx.1 (addN_lt hx.2.1 hx.2.1)) hx.2.2.1,
            addN_cast hx.1 (addN_lt hx.2.1 hx.2.1), addN_cast hx.2.1 hx.2.1,
            hrx.1, hrx.2.1, hrx.2.2.1]; ring
      · rw [if_neg (by decide), if_pos rfl, subN_cast (addN_lt hx.1 (addN_lt hx.2.2.1 hx.2.2.1)) hx.2.1,
            addN_cast hx.1 (addN_lt hx.2.2.1 hx.2.2.1), addN_cast hx.2.2.1 hx.2.2.1,
            hrx.1, hrx.2.1, hrx.2.2.1]; ring
      · rw [if_neg (by decide), if_neg (by decide), subN_cast (subN_lt hx.1 hx.2.1) hx.2.2.1,
            subN_cast hx.1 hx.2.1, hrx.1, hrx.2.1, hrx.2.2.1]; ring
    have haj := (hx.2.2.2.2.2 j hj3).1
    have hbj := (hx.2.2.2.2.2 j hj3).2
    have hcj := hrx.2.2.2 j hj3
    rw [show ((2 ^ 0 * 9 : ℕ) : ZMod (2 ^ N)) = 9 by norm_num]
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with hq0 | hq1 | hq2
    · rw [if_pos hq0]
      have hd : subN (2 ^ N) (addN (2 ^ N) (x.2.1.getD j 0) (x.2.1.getD j 0)) (x.2.2.getD j 0) < 2 ^ N :=
        subN_lt (addN_lt haj haj) hbj
      refine ⟨addN_lt hc3_lt (htri_lt _ hd), ?_⟩
      rw [addN_cast hc3_lt (htri_lt _ hd), hc3_c, htri_c _ hd, subN_cast (addN_lt haj haj) hbj,
          addN_cast haj haj, hcj.1, hcj.2, show c = j by omega]; ring
    · rw [if_neg (by omega : q ≠ 0), if_pos hq1]
      have hd : subN (2 ^ N) (addN (2 ^ N) (x.2.2.getD j 0) (x.2.2.getD j 0)) (x.2.1.getD j 0) < 2 ^ N :=
        subN_lt (addN_lt hbj hbj) haj
      refine ⟨addN_lt hc3_lt (htri_lt _ hd), ?_⟩
      rw [addN_cast hc3_lt (htri_lt _ hd), hc3_c, htri_c _ hd, subN_cast (addN_lt hbj hbj) haj,
          addN_cast hbj hbj, hcj.1, hcj.2, show c = j + 3 by omega]; ring
    · rw [if_neg (by omega : q ≠ 0), if_neg (by omega : q ≠ 1)]
      have hd : addN (2 ^ N) (x.2.1.getD j 0) (x.2.2.getD j 0) < 2 ^ N := addN_lt haj hbj
      refine ⟨subN_lt hc3_lt (htri_lt _ hd), ?_⟩
      rw [subN_cast hc3_lt (htri_lt _ hd), hc3_c, htri_c _ hd, addN_cast haj hbj,
          hcj.1, hcj.2, show c = j + 6 by omega]; ring


end
end ZModEngine
end EvenEightA524

namespace EvenEightA524
namespace ZModEngine
open Finset PackedWord
noncomputable section
theorem c16_valid_rep_mul {N : ℕ} {x y : C16St} {F G : ℕ → ZMod (2 ^ N)}
    (hvx : x.1.1 < 2 ^ N ∧ x.1.2.1 < 2 ^ N ∧ x.1.2.2.1 < 2 ^ N ∧ x.1.2.2.2 < 2 ^ N ∧
           x.2.1.length = 4 ∧ x.2.2.1.length = 4 ∧ x.2.2.2.length = 4 ∧
           ∀ j < 4, x.2.1.getD j 0 < 2 ^ N ∧ x.2.2.1.getD j 0 < 2 ^ N ∧ x.2.2.2.getD j 0 < 2 ^ N)
    (hvy : y.1.1 < 2 ^ N ∧ y.1.2.1 < 2 ^ N ∧ y.1.2.2.1 < 2 ^ N ∧ y.1.2.2.2 < 2 ^ N ∧
           y.2.1.length = 4 ∧ y.2.2.1.length = 4 ∧ y.2.2.2.length = 4 ∧
           ∀ j < 4, y.2.1.getD j 0 < 2 ^ N ∧ y.2.2.1.getD j 0 < 2 ^ N ∧ y.2.2.2.getD j 0 < 2 ^ N)
    (hrx :
      (x.1.1 : ZMod (2 ^ N)) = (∑ i ∈ range 16, F i) ∧
      (x.1.2.1 : ZMod (2 ^ N)) = (∑ i ∈ range 16, (if i % 2 = 0 then F i else -F i)) ∧
      (x.1.2.2.1 : ZMod (2 ^ N)) = (F 0 + F 4 + F 8 + F 12) - (F 2 + F 6 + F 10 + F 14) ∧
      (x.1.2.2.2 : ZMod (2 ^ N)) = (F 1 + F 5 + F 9 + F 13) - (F 3 + F 7 + F 11 + F 15) ∧
      ∀ j < 4,
        (x.2.1.getD j 0 : ZMod (2 ^ N)) = (F j + F (j + 8)) - (F (j + 4) + F (j + 12)) ∧
        (x.2.2.1.getD j 0 : ZMod (2 ^ N)) = F j - F (j + 8) ∧
        (x.2.2.2.getD j 0 : ZMod (2 ^ N)) = F (j + 4) - F (j + 12))
    (hry :
      (y.1.1 : ZMod (2 ^ N)) = (∑ i ∈ range 16, G i) ∧
      (y.1.2.1 : ZMod (2 ^ N)) = (∑ i ∈ range 16, (if i % 2 = 0 then G i else -G i)) ∧
      (y.1.2.2.1 : ZMod (2 ^ N)) = (G 0 + G 4 + G 8 + G 12) - (G 2 + G 6 + G 10 + G 14) ∧
      (y.1.2.2.2 : ZMod (2 ^ N)) = (G 1 + G 5 + G 9 + G 13) - (G 3 + G 7 + G 11 + G 15) ∧
      ∀ j < 4,
        (y.2.1.getD j 0 : ZMod (2 ^ N)) = (G j + G (j + 8)) - (G (j + 4) + G (j + 12)) ∧
        (y.2.2.1.getD j 0 : ZMod (2 ^ N)) = G j - G (j + 8) ∧
        (y.2.2.2.getD j 0 : ZMod (2 ^ N)) = G (j + 4) - G (j + 12)) :
    let cap := 2 ^ N; let mask := 2 ^ N - 1; let S := 2 * N + 2
    let n4 := reduceNeg4 cap (polyMulKron 4 S mask x.2.1 y.2.1)
    let u := polyMulKron 4 S mask x.2.2.1 y.2.2.1
    let v := polyMulKron 4 S mask x.2.2.2 y.2.2.2
    let w := polyMulKron 4 S mask (listAddN cap x.2.2.1 x.2.2.2) (listAddN cap y.2.2.1 y.2.2.2)
    let n8 := reduceNeg8 cap u v w
    let H := cyc1 16 F G
    (n4.length = 4 ∧ n8.1.length = 4 ∧ n8.2.length = 4 ∧
     ∀ j < 4, n4.getD j 0 < cap ∧ n8.1.getD j 0 < cap ∧ n8.2.getD j 0 < cap) ∧
    ∀ j < 4,
      (n4.getD j 0 : ZMod cap) = (H j + H (j + 8)) - (H (j + 4) + H (j + 12)) ∧
      (n8.1.getD j 0 : ZMod cap) = H j - H (j + 8) ∧
      (n8.2.getD j 0 : ZMod cap) = H (j + 4) - H (j + 12) := by
  have hS4 : 4 * 2 ^ (2 * N) ≤ 2 ^ (2 * N + 2) := by rw [pow_add]; norm_num; ring_nf; exact le_rfl
  have hp4 := polyMulKron_spec (by decide : 1 ≤ 4) hS4 (by omega) hvx.2.2.2.2.1 hvy.2.2.2.2.1
    (fun j hj => (hvx.2.2.2.2.2.2.2 j hj).1) (fun j hj => (hvy.2.2.2.2.2.2.2 j hj).1)
  have hsx := listAddN_spec hvx.2.2.2.2.2.1 hvx.2.2.2.2.2.2.1
    (fun j hj => (hvx.2.2.2.2.2.2.2 j hj).2.1) (fun j hj => (hvx.2.2.2.2.2.2.2 j hj).2.2)
  have hsy := listAddN_spec hvy.2.2.2.2.2.1 hvy.2.2.2.2.2.2.1
    (fun j hj => (hvy.2.2.2.2.2.2.2 j hj).2.1) (fun j hj => (hvy.2.2.2.2.2.2.2 j hj).2.2)
  have hu := polyMulKron_spec (by decide : 1 ≤ 4) hS4 (by omega) hvx.2.2.2.2.2.1 hvy.2.2.2.2.2.1
    (fun j hj => (hvx.2.2.2.2.2.2.2 j hj).2.1) (fun j hj => (hvy.2.2.2.2.2.2.2 j hj).2.1)
  have hv := polyMulKron_spec (by decide : 1 ≤ 4) hS4 (by omega) hvx.2.2.2.2.2.2.1 hvy.2.2.2.2.2.2.1
    (fun j hj => (hvx.2.2.2.2.2.2.2 j hj).2.2) (fun j hj => (hvy.2.2.2.2.2.2.2 j hj).2.2)
  have hw := polyMulKron_spec (by decide : 1 ≤ 4) hS4 (by omega) hsx.1 hsy.1
    (fun j hj => (hsx.2 j hj).1) (fun j hj => (hsy.2 j hj).1)
  dsimp only at hp4 hu hv hw
  have huv := listSubN_spec hu.1 hv.1 (fun k hk => (hu.2 k hk).1) (fun k hk => (hv.2 k hk).1)
  have hwu := listSubN_spec hw.1 hu.1 (fun k hk => (hw.2 k hk).1) (fun k hk => (hu.2 k hk).1)
  have hm := listSubN_spec hwu.1 hv.1 (fun k hk => (hwu.2 k hk).1) (fun k hk => (hv.2 k hk).1)
  -- Negacyclic identity on size n: (a0 - a1) * (b0 - b1) mod (X^n + 1)
  have hneg_id : ∀ (n : ℕ) (hn : 0 < n) (A B : ℕ → ZMod (2 ^ N)) (k : ℕ) (hk : k < n),
      let a := fun i => A i - A (i + n)
      let b := fun i => B i - B (i + n)
      (∑ i ∈ range n, ∑ j ∈ range n, if i + j = k then a i * b j else 0) -
      (∑ i ∈ range n, ∑ j ∈ range n, if i + j = k + n then a i * b j else 0) =
      cyc1 (2 * n) A B k - cyc1 (2 * n) A B (k + n) := by
    intro n hn A B k hk a b
    rw [← Finset.sum_sub_distrib]
    unfold cyc1
    rw [show 2 * n = n + n by omega, Finset.sum_range_add, Finset.sum_range_add]
    rw [show (∑ i ∈ range n, A i * B ((k + (n + n) - i) % (n + n))) +
             (∑ i ∈ range n, A (n + i) * B ((k + (n + n) - (n + i)) % (n + n))) -
             ((∑ i ∈ range n, A i * B ((k + n + (n + n) - i) % (n + n))) +
              (∑ i ∈ range n, A (n + i) * B ((k + n + (n + n) - (n + i)) % (n + n)))) =
             ∑ i ∈ range n,
               (A i - A (i + n)) *
                 (B ((k + (n + n) - i) % (n + n)) - B ((k + n + (n + n) - i) % (n + n))) by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i hi
      have hi' := mem_range.mp hi
      have e1 : (k + (n + n) - (n + i)) % (n + n) = (k + n + (n + n) - i) % (n + n) := by
        have : k + n + (n + n) - i = (n + n) + (k + (n + n) - (n + i)) := by omega
        rw [this, Nat.add_mod_left]
      have e2 : (k + n + (n + n) - (n + i)) % (n + n) = (k + (n + n) - i) % (n + n) := by
        congr 1; omega
      rw [e1, e2, Nat.add_comm n i]; ring]
    apply Finset.sum_congr rfl; intro i hi
    have hi' := mem_range.mp hi
    rw [← Finset.sum_sub_distrib]
    by_cases hik : i ≤ k
    · rw [Finset.sum_eq_single (k - i)]
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), sub_zero]
        dsimp only [a, b]
        have m1 : (k + (n + n) - i) % (n + n) = k - i := by
          rw [show k + (n + n) - i = (n + n) + (k - i) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have m2 : (k + n + (n + n) - i) % (n + n) = k - i + n := by
          rw [show k + n + (n + n) - i = (n + n) + (k - i + n) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [m1, m2]
      · intro j hj' hj; have := mem_range.mp hj'; rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
      · intro h'; exact absurd (mem_range.mpr (by omega)) h'
    · rw [Finset.sum_eq_single (k + n - i)]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_sub]
        dsimp only [a, b]
        have m1 : (k + (n + n) - i) % (n + n) = k + n - i + n := by
          rw [show k + (n + n) - i = k + n - i + n by omega, Nat.mod_eq_of_lt (by omega)]
        have m2 : (k + n + (n + n) - i) % (n + n) = k + n - i := by
          rw [show k + n + (n + n) - i = (n + n) + (k + n - i) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [m1, m2]; ring
      · intro j hj' hj; have := mem_range.mp hj'; rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
      · intro h'; exact absurd (mem_range.mpr (by omega)) h'
  -- Fold 16 -> 8 even sum helper
  have hcyc_fold8 : ∀ c < 8,
      cyc1 16 F G c + cyc1 16 F G (c + 8) =
      cyc1 8 (fun i => F i + F (i + 8)) (fun i => G i + G (i + 8)) c := by
    intro c hc; unfold cyc1
    rw [show (16 : ℕ) = 8 + 8 by decide, Finset.sum_range_add, Finset.sum_range_add]
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hi
    have hi' := mem_range.mp hi
    by_cases hic : i ≤ c
    · have a1 : (c + (8 + 8) - i) % (8 + 8) = c - i := by omega
      have a2 : (c + (8 + 8) - (8 + i)) % (8 + 8) = c - i + 8 := by omega
      have a3 : (c + 8 + (8 + 8) - i) % (8 + 8) = c - i + 8 := by omega
      have a4 : (c + 8 + (8 + 8) - (8 + i)) % (8 + 8) = c - i := by omega
      have a5 : (c + 8 - i) % 8 = c - i := by omega
      rw [a1, a2, a3, a4, a5, Nat.add_comm 8 i]; ring
    · have a1 : (c + (8 + 8) - i) % (8 + 8) = c + 8 - i + 8 := by omega
      have a2 : (c + (8 + 8) - (8 + i)) % (8 + 8) = c + 8 - i := by omega
      have a3 : (c + 8 + (8 + 8) - i) % (8 + 8) = c + 8 - i := by omega
      have a4 : (c + 8 + (8 + 8) - (8 + i)) % (8 + 8) = c + 8 - i + 8 := by omega
      have a5 : (c + 8 - i) % 8 = c + 8 - i := by omega
      rw [a1, a2, a3, a4, a5, Nat.add_comm 8 i]; ring
  let fo := fun i => F i - F (i + 8)
  let go := fun i => G i - G (i + 8)
  have huc : ∀ k < 7, ((polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.2.1 y.2.2.1).getD k 0 : ZMod (2 ^ N)) =
      ∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then fo i * go j else 0 := fun k hk => by
    rw [(hu.2 k hk).2]; apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj
    split_ifs <;> simp only [fo, go, (hrx.2.2.2.2 i (mem_range.mp hi)).2.1, (hry.2.2.2.2 j (mem_range.mp hj)).2.1]
  have hvc : ∀ k < 7, ((polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.2.2 y.2.2.2).getD k 0 : ZMod (2 ^ N)) =
      ∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then fo (i + 4) * go (j + 4) else 0 := fun k hk => by
    rw [(hv.2 k hk).2]; apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj
    split_ifs <;> simp only [fo, go, (hrx.2.2.2.2 i (mem_range.mp hi)).2.2, (hry.2.2.2.2 j (mem_range.mp hj)).2.2,
      show i + 4 + 8 = i + 12 by omega, show j + 4 + 8 = j + 12 by omega]
  have hmc : ∀ k < 7, ((listSubN (2 ^ N) (listSubN (2 ^ N)
      (polyMulKron 4 (2 * N + 2) (2 ^ N - 1) (listAddN (2 ^ N) x.2.2.1 x.2.2.2) (listAddN (2 ^ N) y.2.2.1 y.2.2.2))
      (polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.2.1 y.2.2.1))
      (polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.2.2 y.2.2.2)).getD k 0 : ZMod (2 ^ N)) =
      ∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then fo i * go (j + 4) + fo (i + 4) * go j else 0 := fun k hk => by
    rw [(hm.2 k hk).2, (hwu.2 k hk).2, (hw.2 k hk).2, (hu.2 k hk).2, (hv.2 k hk).2]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i hi
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j hj
    have hi' := mem_range.mp hi; have hj' := mem_range.mp hj
    split_ifs
    · rw [(hsx.2 i hi').2, (hsy.2 j hj').2,
          (hrx.2.2.2.2 i hi').2.1, (hrx.2.2.2.2 i hi').2.2,
          (hry.2.2.2.2 j hj').2.1, (hry.2.2.2.2 j hj').2.2]; dsimp [fo, go]; ring
    · ring
  have h8sum : ∀ (k : ℕ),
      (∑ i ∈ range 8, ∑ j ∈ range 8, if i + j = k then fo i * go j else 0) =
      (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then fo i * go j else 0) +
      (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 4 = k then fo i * go (j + 4) + fo (i + 4) * go j else 0) +
      (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 8 = k then fo (i + 4) * go (j + 4) else 0) := by
    intro k
    rw [show (8 : ℕ) = 4 + 4 by decide, Finset.sum_range_add]
    simp_rw [Finset.sum_range_add]
    have e1 : ∀ i j, (4 + i) + j = i + j + 4 := fun i j => by omega
    have e2 : ∀ i j, i + (4 + j) = i + j + 4 := fun i j => by omega
    have e3 : ∀ i j, (4 + i) + (4 + j) = i + j + 8 := fun i j => by omega
    have e4 : ∀ t, 4 + t = t + 4 := fun t => Nat.add_comm 4 t
    simp only [e3, e1, e2, e4]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hmid : (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 4 = k then fo i * go (j + 4) else 0) +
        (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 4 = k then fo (i + 4) * go j else 0) =
        ∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 4 = k then fo i * go (j + 4) + fo (i + 4) * go j else 0 := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
    rw [← hmid]; ring
  have hzero_ge : ∀ (K : ℕ) (g : ℕ → ℕ → ZMod (2 ^ N)), 7 ≤ K →
      (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = K then g i j else 0) = 0 := fun K g hK =>
    Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by
      rw [ite_eq_right]; intro h; have := mem_range.mp hi; have := mem_range.mp hj; omega
  refine ⟨⟨rfl, rfl, rfl, fun j hj => by
    interval_cases j <;> simp only [reduceNeg4, reduceNeg8, List.getD_cons_zero, List.getD_cons_succ]
    · exact ⟨subN_lt (hp4.2 0 (by decide)).1 (hp4.2 4 (by decide)).1,
             subN_lt (huv.2 0 (by decide)).1 (hm.2 4 (by decide)).1,
             addN_lt (huv.2 4 (by decide)).1 (hm.2 0 (by decide)).1⟩
    · exact ⟨subN_lt (hp4.2 1 (by decide)).1 (hp4.2 5 (by decide)).1,
             subN_lt (huv.2 1 (by decide)).1 (hm.2 5 (by decide)).1,
             addN_lt (huv.2 5 (by decide)).1 (hm.2 1 (by decide)).1⟩
    · exact ⟨subN_lt (hp4.2 2 (by decide)).1 (hp4.2 6 (by decide)).1,
             subN_lt (huv.2 2 (by decide)).1 (hm.2 6 (by decide)).1,
             addN_lt (huv.2 6 (by decide)).1 (hm.2 2 (by decide)).1⟩
    · exact ⟨(hp4.2 3 (by decide)).1, (huv.2 3 (by decide)).1, (hm.2 3 (by decide)).1⟩⟩, ?_⟩
  have hp4c : ∀ k < 7, ((polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.1 y.2.1).getD k 0 : ZMod (2 ^ N)) =
      ∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then
        ((F i + F (i + 8)) - (F (i + 4) + F (i + 12))) * ((G j + G (j + 8)) - (G (j + 4) + G (j + 12))) else 0 :=
    fun k hk => by
      rw [(hp4.2 k hk).2]; apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj
      split_ifs <;> simp only [(hrx.2.2.2.2 i (mem_range.mp hi)).1, (hry.2.2.2.2 j (mem_range.mp hj)).1]
  intro j hj
  have hn4_eq : ∀ (k : ℕ) (hk : k < 4),
      ((if k < 3 then subN (2 ^ N) ((polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.1 y.2.1).getD k 0)
         ((polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.1 y.2.1).getD (k + 4) 0)
        else (polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.1 y.2.1).getD 3 0) : ZMod (2 ^ N)) =
      (cyc1 16 F G k + cyc1 16 F G (k + 8)) - (cyc1 16 F G (k + 4) + cyc1 16 F G (k + 12)) := by
    intro k hk
    rw [hcyc_fold8 k (by omega), hcyc_fold8 (k + 4) (by omega),
        ← hneg_id 4 (by decide) (fun i => F i + F (i + 8)) (fun i => G i + G (i + 8)) k hk]
    dsimp only
    split_ifs with h3
    · rw [subN_cast (hp4.2 k (by omega)).1 (hp4.2 (k + 4) (by omega)).1, hp4c k (by omega), hp4c (k + 4) (by omega)]
    · have hk3 : k = 3 := by omega
      subst hk3; rw [hp4c 3 (by decide), hzero_ge 7 _ le_rfl, sub_zero]
  have hn8_lo : ∀ (k : ℕ) (hk : k < 4),
      (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then fo i * go j else 0) -
      (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then fo (i + 4) * go (j + 4) else 0) -
      (if k < 3 then ∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k + 4 then fo i * go (j + 4) + fo (i + 4) * go j else 0 else 0) =
      cyc1 16 F G k - cyc1 16 F G (k + 8) := by
    intro k hk
    rw [← hneg_id 8 (by decide) F G k (by omega)]
    change _ = (∑ i ∈ range 8, ∑ j ∈ range 8, if i + j = k then fo i * go j else 0) -
               (∑ i ∈ range 8, ∑ j ∈ range 8, if i + j = k + 8 then fo i * go j else 0)
    rw [h8sum k, h8sum (k + 8)]
    have z1 : (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 4 = k then fo i * go (j + 4) + fo (i + 4) * go j else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [ite_eq_right]; omega
    have z2 : (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 8 = k then fo (i + 4) * go (j + 4) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [ite_eq_right]; omega
    have z3 : (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k + 8 then fo i * go j else 0) = 0 :=
      hzero_ge (k + 8) _ (by omega)
    have he4 : (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 4 = k + 8 then fo i * go (j + 4) + fo (i + 4) * go j else 0) =
        ∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k + 4 then fo i * go (j + 4) + fo (i + 4) * go j else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases h : i + j = k + 4
        · rw [if_pos (by omega), if_pos h]
        · rw [if_neg (by omega), if_neg h]
    have he8 : (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 8 = k + 8 then fo (i + 4) * go (j + 4) else 0) =
        ∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then fo (i + 4) * go (j + 4) else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases h : i + j = k
        · rw [if_pos (by omega), if_pos h]
        · rw [if_neg (by omega), if_neg h]
    rw [z1, z2, z3, he4, he8]
    by_cases h3 : k < 3
    · rw [if_pos h3]; ring
    · rw [if_neg h3]; have hk3 : k = 3 := by omega
      subst hk3; rw [hzero_ge 7 _ le_rfl]; ring
  have hn8_hi : ∀ (k : ℕ) (hk : k < 4),
      (if k < 3 then (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k + 4 then fo i * go j else 0) -
                     (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k + 4 then fo (i + 4) * go (j + 4) else 0) else 0) +
      (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then fo i * go (j + 4) + fo (i + 4) * go j else 0) =
      cyc1 16 F G (k + 4) - cyc1 16 F G (k + 12) := by
    intro k hk
    rw [show k + 12 = (k + 4) + 8 by omega, ← hneg_id 8 (by decide) F G (k + 4) (by omega)]
    change _ = (∑ i ∈ range 8, ∑ j ∈ range 8, if i + j = k + 4 then fo i * go j else 0) -
               (∑ i ∈ range 8, ∑ j ∈ range 8, if i + j = k + 4 + 8 then fo i * go j else 0)
    rw [h8sum (k + 4), h8sum (k + 4 + 8)]
    have z1 : (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 8 = k + 4 then fo (i + 4) * go (j + 4) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [ite_eq_right]; omega
    have z2 : (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k + 4 + 8 then fo i * go j else 0) = 0 :=
      hzero_ge _ _ (by omega)
    have z3 : (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 4 = k + 4 + 8 then fo i * go (j + 4) + fo (i + 4) * go j else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by
        rw [ite_eq_right]; have := mem_range.mp hi; have := mem_range.mp hj; omega
    have he4 : (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 4 = k + 4 then fo i * go (j + 4) + fo (i + 4) * go j else 0) =
        ∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then fo i * go (j + 4) + fo (i + 4) * go j else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases h : i + j = k
        · rw [if_pos (by omega), if_pos h]
        · rw [if_neg (by omega), if_neg h]
    have he8 : (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j + 8 = k + 4 + 8 then fo (i + 4) * go (j + 4) else 0) =
        ∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k + 4 then fo (i + 4) * go (j + 4) else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases h : i + j = k + 4
        · rw [if_pos (by omega), if_pos h]
        · rw [if_neg (by omega), if_neg h]
    rw [z1, z2, z3, he4, he8]
    by_cases h3 : k < 3
    · rw [if_pos h3]; ring
    · rw [if_neg h3]; have hk3 : k = 3 := by omega
      subst hk3; rw [hzero_ge 7 _ le_rfl, hzero_ge 7 _ le_rfl]; ring
  interval_cases j <;> simp only [reduceNeg4, reduceNeg8, List.getD_cons_zero, List.getD_cons_succ]
  · refine ⟨by simpa using hn4_eq 0 (by decide), ?_, ?_⟩
    · rw [subN_cast (huv.2 0 (by decide)).1 (hm.2 4 (by decide)).1, (huv.2 0 (by decide)).2,
          huc 0 (by decide), hvc 0 (by decide), hmc 4 (by decide)]
      simpa using hn8_lo 0 (by decide)
    · rw [addN_cast (huv.2 4 (by decide)).1 (hm.2 0 (by decide)).1, (huv.2 4 (by decide)).2,
          huc 4 (by decide), hvc 4 (by decide), hmc 0 (by decide)]
      simpa using hn8_hi 0 (by decide)
  · refine ⟨by simpa using hn4_eq 1 (by decide), ?_, ?_⟩
    · rw [subN_cast (huv.2 1 (by decide)).1 (hm.2 5 (by decide)).1, (huv.2 1 (by decide)).2,
          huc 1 (by decide), hvc 1 (by decide), hmc 5 (by decide)]
      simpa using hn8_lo 1 (by decide)
    · rw [addN_cast (huv.2 5 (by decide)).1 (hm.2 1 (by decide)).1, (huv.2 5 (by decide)).2,
          huc 5 (by decide), hvc 5 (by decide), hmc 1 (by decide)]
      simpa using hn8_hi 1 (by decide)
  · refine ⟨by simpa using hn4_eq 2 (by decide), ?_, ?_⟩
    · rw [subN_cast (huv.2 2 (by decide)).1 (hm.2 6 (by decide)).1, (huv.2 2 (by decide)).2,
          huc 2 (by decide), hvc 2 (by decide), hmc 6 (by decide)]
      simpa using hn8_lo 2 (by decide)
    · rw [addN_cast (huv.2 6 (by decide)).1 (hm.2 2 (by decide)).1, (huv.2 6 (by decide)).2,
          huc 6 (by decide), hvc 6 (by decide), hmc 2 (by decide)]
      simpa using hn8_hi 2 (by decide)
  · refine ⟨by simpa using hn4_eq 3 (by decide), ?_, ?_⟩
    · rw [(huv.2 3 (by decide)).2, huc 3 (by decide), hvc 3 (by decide)]
      simpa using hn8_lo 3 (by decide)
    · rw [hmc 3 (by decide)]
      simpa using hn8_hi 3 (by decide)

theorem c16_c4_identities {R : Type} [CommRing R] (F G : ℕ → R) :
    let H := cyc1 16 F G
    (∑ i ∈ range 16, F i) * (∑ i ∈ range 16, G i) = ∑ i ∈ range 16, H i ∧
    (∑ i ∈ range 16, if i % 2 = 0 then F i else -F i) *
      (∑ i ∈ range 16, if i % 2 = 0 then G i else -G i) =
      ∑ i ∈ range 16, (if i % 2 = 0 then H i else -H i) ∧
    ((F 0 + F 4 + F 8 + F 12) - (F 2 + F 6 + F 10 + F 14)) *
      ((G 0 + G 4 + G 8 + G 12) - (G 2 + G 6 + G 10 + G 14)) -
    ((F 1 + F 5 + F 9 + F 13) - (F 3 + F 7 + F 11 + F 15)) *
      ((G 1 + G 5 + G 9 + G 13) - (G 3 + G 7 + G 11 + G 15)) =
      (H 0 + H 4 + H 8 + H 12) - (H 2 + H 6 + H 10 + H 14) ∧
    ((F 0 + F 4 + F 8 + F 12) - (F 2 + F 6 + F 10 + F 14)) *
      ((G 1 + G 5 + G 9 + G 13) - (G 3 + G 7 + G 11 + G 15)) +
    ((F 1 + F 5 + F 9 + F 13) - (F 3 + F 7 + F 11 + F 15)) *
      ((G 0 + G 4 + G 8 + G 12) - (G 2 + G 6 + G 10 + G 14)) =
      (H 1 + H 5 + H 9 + H 13) - (H 3 + H 7 + H 11 + H 15) := by
  -- Prove via generic character homomorphism chi : ℕ → R with chi (i + j) = chi i * chi j and period 16!
  have hchar : ∀ (chi : ℕ → R), (∀ a b, chi ((a + b) % 16) = chi a * chi b) →
      (∑ i ∈ range 16, chi i * F i) * (∑ j ∈ range 16, chi j * G j) =
      ∑ c ∈ range 16, chi c * cyc1 16 F G c := by
    intro chi hchi
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, cyc1, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i hi
    have hi' := mem_range.mp hi
    refine Finset.sum_bij (fun j _ => (i + j) % 16) ?_ ?_ ?_ ?_
    · intro j _; exact mem_range.mpr (Nat.mod_lt _ (by decide))
    · intro j1 h1 j2 h2 heq; have := mem_range.mp h1; have := mem_range.mp h2; omega
    · intro c hc; have := mem_range.mp hc
      exact ⟨(c + 16 - i) % 16, mem_range.mpr (Nat.mod_lt _ (by decide)), by omega⟩
    · intro j hj; have := mem_range.mp hj
      rw [hchi i j, show ((i + j) % 16 + 16 - i) % 16 = j by omega]; ring
  have h1 := hchar (fun _ => 1) (fun _ _ => by ring)
  have h2 := hchar (fun i => if i % 2 = 0 then 1 else -1) (fun a b => by
    have : (a + b) % 16 % 2 = (a + b) % 2 := by omega
    rw [this]; rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := Nat.add_mod a b 2 <;>
      rw [hab, ha, hb] <;> simp)
  have hfold : ∀ r < 4,
      cyc1 16 F G r + cyc1 16 F G (r + 4) + cyc1 16 F G (r + 8) + cyc1 16 F G (r + 12) =
      cyc1 4 (fun a => F a + F (a + 4) + F (a + 8) + F (a + 12))
             (fun a => G a + G (a + 4) + G (a + 8) + G (a + 12)) r := by
    intro r hr
    have hev : ∀ (s : ℕ), s < 16 →
        ∑ c ∈ range 4, cyc1 16 F G (s + 4 * c) = ∑ d ∈ range 16, F d * ∑ c ∈ range 4, G ((s + 4 * c + 16 - d) % 16) := by
      intro s _; unfold cyc1; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d _; rw [Finset.mul_sum]
    have h4 := hev r (by omega)
    rw [show cyc1 16 F G r + cyc1 16 F G (r + 4) + cyc1 16 F G (r + 8) + cyc1 16 F G (r + 12) =
      ∑ d ∈ range 16, F d * (G ((r + 16 - d) % 16) + G ((r + 4 + 16 - d) % 16) +
        G ((r + 8 + 16 - d) % 16) + G ((r + 12 + 16 - d) % 16)) by
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, add_zero, mul_one,
        show 4 * 2 = 8 by decide, show 4 * 3 = 12 by decide] using h4]
    rw [show (16 : ℕ) = 4 + 4 + 4 + 4 by decide, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
    unfold cyc1; simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a ha; have ha' := mem_range.mp ha
    interval_cases r <;> interval_cases a <;> norm_num <;> ring
  refine ⟨by simpa using h1, ?_, ?_, ?_⟩
  · simpa only [ite_mul, one_mul, neg_mul] using h2
  · rw [hfold 0 (by decide), hfold 2 (by decide)]
    simp only [cyc1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
  · rw [hfold 1 (by decide), hfold 3 (by decide)]
    simp only [cyc1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring


end
end ZModEngine
end EvenEightA524

namespace EvenEightA524
namespace ZModEngine
open Finset PackedWord
noncomputable section
noncomputable def grC16Spec (N : ℕ) : GRSpec N (fun i => i < 16) (cyc1 16) (grC16 N (2 ^ N) (2 ^ N - 1)) where
  valid x := x.1.1 < 2 ^ N ∧ x.1.2.1 < 2 ^ N ∧ x.1.2.2.1 < 2 ^ N ∧ x.1.2.2.2 < 2 ^ N ∧
             x.2.1.length = 4 ∧ x.2.2.1.length = 4 ∧ x.2.2.2.length = 4 ∧
             ∀ j < 4, x.2.1.getD j 0 < 2 ^ N ∧ x.2.2.1.getD j 0 < 2 ^ N ∧ x.2.2.2.getD j 0 < 2 ^ N
  rep x F :=
    (x.1.1 : ZMod (2 ^ N)) = (∑ i ∈ range 16, F i) ∧
    (x.1.2.1 : ZMod (2 ^ N)) = (∑ i ∈ range 16, (if i % 2 = 0 then F i else -F i)) ∧
    (x.1.2.2.1 : ZMod (2 ^ N)) = (F 0 + F 4 + F 8 + F 12) - (F 2 + F 6 + F 10 + F 14) ∧
    (x.1.2.2.2 : ZMod (2 ^ N)) = (F 1 + F 5 + F 9 + F 13) - (F 3 + F 7 + F 11 + F 15) ∧
    ∀ j < 4,
      (x.2.1.getD j 0 : ZMod (2 ^ N)) = (F j + F (j + 8)) - (F (j + 4) + F (j + 12)) ∧
      (x.2.2.1.getD j 0 : ZMod (2 ^ N)) = F j - F (j + 8) ∧
      (x.2.2.2.getD j 0 : ZMod (2 ^ N)) = F (j + 4) - F (j + 12)
  rep_congr h hx :=
    ⟨by rw [hx.1]; exact Finset.sum_congr rfl fun i _ => h i,
     by rw [hx.2.1]; exact Finset.sum_congr rfl fun i _ => by rw [h i],
     by rw [hx.2.2.1]; simp only [h],
     by rw [hx.2.2.2.1]; simp only [h],
     fun j hj => ⟨by rw [(hx.2.2.2.2 j hj).1]; simp only [h],
                  by rw [(hx.2.2.2.2 j hj).2.1, h, h],
                  by rw [(hx.2.2.2.2 j hj).2.2, h, h]⟩⟩
  okAdd hx hy hrx hry := by
    have ha1 := listAddN_spec hx.2.2.2.2.1 hy.2.2.2.2.1
      (fun j hj => (hx.2.2.2.2.2.2.2 j hj).1) (fun j hj => (hy.2.2.2.2.2.2.2 j hj).1)
    have ha2 := listAddN_spec hx.2.2.2.2.2.1 hy.2.2.2.2.2.1
      (fun j hj => (hx.2.2.2.2.2.2.2 j hj).2.1) (fun j hj => (hy.2.2.2.2.2.2.2 j hj).2.1)
    have ha3 := listAddN_spec hx.2.2.2.2.2.2.1 hy.2.2.2.2.2.2.1
      (fun j hj => (hx.2.2.2.2.2.2.2 j hj).2.2) (fun j hj => (hy.2.2.2.2.2.2.2 j hj).2.2)
    refine ⟨⟨addN_lt hx.1 hy.1, addN_lt hx.2.1 hy.2.1, addN_lt hx.2.2.1 hy.2.2.1,
      addN_lt hx.2.2.2.1 hy.2.2.2.1, ha1.1, ha2.1, ha3.1,
      fun j hj => ⟨(ha1.2 j hj).1, (ha2.2 j hj).1, (ha3.2 j hj).1⟩⟩,
      by dsimp [grC16]; rw [addN_cast hx.1 hy.1, hrx.1, hry.1, Finset.sum_add_distrib],
      by dsimp [grC16]; rw [addN_cast hx.2.1 hy.2.1, hrx.2.1, hry.2.1, ← Finset.sum_add_distrib]
         exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring,
      by dsimp [grC16]; rw [addN_cast hx.2.2.1 hy.2.2.1, hrx.2.2.1, hry.2.2.1]; ring,
      by dsimp [grC16]; rw [addN_cast hx.2.2.2.1 hy.2.2.2.1, hrx.2.2.2.1, hry.2.2.2.1]; ring,
      fun j hj => ⟨by dsimp [grC16]; rw [(ha1.2 j hj).2, (hrx.2.2.2.2 j hj).1, (hry.2.2.2.2 j hj).1]; ring,
                   by dsimp [grC16]; rw [(ha2.2 j hj).2, (hrx.2.2.2.2 j hj).2.1, (hry.2.2.2.2 j hj).2.1]; ring,
                   by dsimp [grC16]; rw [(ha3.2 j hj).2, (hrx.2.2.2.2 j hj).2.2, (hry.2.2.2.2 j hj).2.2]; ring⟩⟩
  okSub hx hy hrx hry := by
    have hs1 := listSubN_spec hx.2.2.2.2.1 hy.2.2.2.2.1
      (fun j hj => (hx.2.2.2.2.2.2.2 j hj).1) (fun j hj => (hy.2.2.2.2.2.2.2 j hj).1)
    have hs2 := listSubN_spec hx.2.2.2.2.2.1 hy.2.2.2.2.2.1
      (fun j hj => (hx.2.2.2.2.2.2.2 j hj).2.1) (fun j hj => (hy.2.2.2.2.2.2.2 j hj).2.1)
    have hs3 := listSubN_spec hx.2.2.2.2.2.2.1 hy.2.2.2.2.2.2.1
      (fun j hj => (hx.2.2.2.2.2.2.2 j hj).2.2) (fun j hj => (hy.2.2.2.2.2.2.2 j hj).2.2)
    refine ⟨⟨subN_lt hx.1 hy.1, subN_lt hx.2.1 hy.2.1, subN_lt hx.2.2.1 hy.2.2.1,
      subN_lt hx.2.2.2.1 hy.2.2.2.1, hs1.1, hs2.1, hs3.1,
      fun j hj => ⟨(hs1.2 j hj).1, (hs2.2 j hj).1, (hs3.2 j hj).1⟩⟩,
      by dsimp [grC16]; rw [subN_cast hx.1 hy.1, hrx.1, hry.1, Finset.sum_sub_distrib],
      by dsimp [grC16]; rw [subN_cast hx.2.1 hy.2.1, hrx.2.1, hry.2.1, ← Finset.sum_sub_distrib]
         exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring,
      by dsimp [grC16]; rw [subN_cast hx.2.2.1 hy.2.2.1, hrx.2.2.1, hry.2.2.1]; ring,
      by dsimp [grC16]; rw [subN_cast hx.2.2.2.1 hy.2.2.2.1, hrx.2.2.2.1, hry.2.2.2.1]; ring,
      fun j hj => ⟨by dsimp [grC16]; rw [(hs1.2 j hj).2, (hrx.2.2.2.2 j hj).1, (hry.2.2.2.2 j hj).1]; ring,
                   by dsimp [grC16]; rw [(hs2.2 j hj).2, (hrx.2.2.2.2 j hj).2.1, (hry.2.2.2.2 j hj).2.1]; ring,
                   by dsimp [grC16]; rw [(hs3.2 j hj).2, (hrx.2.2.2.2 j hj).2.2, (hry.2.2.2.2 j hj).2.2]; ring⟩⟩
  okMul {x y F G} hx hy hrx hry := by
    obtain ⟨hnv, hnr⟩ := c16_valid_rep_mul hx hy hrx hry
    obtain ⟨i1, i2, i3, i4⟩ := c16_c4_identities F G
    refine ⟨⟨mulN_lt, mulN_lt, subN_lt mulN_lt mulN_lt, subN_lt (subN_lt mulN_lt mulN_lt) mulN_lt, hnv⟩,
      by dsimp [grC16]; rw [mulN_cast, hrx.1, hry.1]; exact i1,
      by dsimp [grC16]; rw [mulN_cast, hrx.2.1, hry.2.1]; exact i2,
      by dsimp [grC16]; rw [subN_cast mulN_lt mulN_lt, mulN_cast, mulN_cast,
           hrx.2.2.1, hry.2.2.1, hrx.2.2.2.1, hry.2.2.2.1]; exact i3,
      by dsimp [grC16]; rw [subN_cast (subN_lt mulN_lt mulN_lt) mulN_lt, subN_cast mulN_lt mulN_lt,
           mulN_cast, mulN_cast, mulN_cast, addN_cast hx.2.2.1 hx.2.2.2.1, addN_cast hy.2.2.1 hy.2.2.2.1,
           hrx.2.2.1, hrx.2.2.2.1, hry.2.2.1, hry.2.2.2.1]; rw [← i4]; ring,
      hnr⟩
  okSq {x F} hx hrx := by
    have hS4 : 4 * 2 ^ (2 * N) ≤ 2 ^ (2 * N + 2) := by
      rw [pow_add]; norm_num; nlinarith [Nat.two_pow_pos (2 * N)]
    have hp := hx.2.2.2.2.2.1; have hq := hx.2.2.2.2.2.2.1
    have hvp : ∀ j < 4, x.2.2.1.getD j 0 < 2 ^ N := fun j hj => (hx.2.2.2.2.2.2.2 j hj).2.1
    have hvq : ∀ j < 4, x.2.2.2.getD j 0 < 2 ^ N := fun j hj => (hx.2.2.2.2.2.2.2 j hj).2.2
    have hadd := listAddN_spec hp hq hvp hvq
    have hsub := listSubN_spec hp hq hvp hvq
    have hu := polyMulKron_spec (by decide : 1 ≤ 4) hS4 (by omega) hp hp hvp hvp
    have hv := polyMulKron_spec (by decide : 1 ≤ 4) hS4 (by omega) hq hq hvq hvq
    have hw := polyMulKron_spec (by decide : 1 ≤ 4) hS4 (by omega) hadd.1 hadd.1
      (fun j hj => (hadd.2 j hj).1) (fun j hj => (hadd.2 j hj).1)
    have huv := polyMulKron_spec (by decide : 1 ≤ 4) hS4 (by omega) hadd.1 hsub.1
      (fun j hj => (hadd.2 j hj).1) (fun j hj => (hsub.2 j hj).1)
    have hpq := polyMulKron_spec (by decide : 1 ≤ 4) hS4 (by omega) hp hq hvp hvq
    have h2pq := listAddN_spec hpq.1 hpq.1 (fun k hk => (hpq.2 k hk).1) (fun k hk => (hpq.2 k hk).1)
    have huv0 := listSubN_spec hu.1 hv.1 (fun k hk => (hu.2 k hk).1) (fun k hk => (hv.2 k hk).1)
    have hwu := listSubN_spec hw.1 hu.1 (fun k hk => (hw.2 k hk).1) (fun k hk => (hu.2 k hk).1)
    have hm0 := listSubN_spec hwu.1 hv.1 (fun k hk => (hwu.2 k hk).1) (fun k hk => (hv.2 k hk).1)
    have hcomm : ∀ k, ∑ i ∈ range 4, ∑ j ∈ range 4, (if i + j = k then (x.2.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.2.1.getD j 0 : ZMod (2 ^ N)) else 0) =
        ∑ i ∈ range 4, ∑ j ∈ range 4, (if i + j = k then (x.2.2.1.getD i 0 : ZMod (2 ^ N)) * (x.2.2.2.getD j 0 : ZMod (2 ^ N)) else 0) := fun k => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [add_comm j i]; split_ifs <;> ring
    have huv_eq : polyMulKron 4 (2 * N + 2) (2 ^ N - 1) (listAddN (2 ^ N) x.2.2.1 x.2.2.2) (listSubN (2 ^ N) x.2.2.1 x.2.2.2) =
        listSubN (2 ^ N) (polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.2.1 x.2.2.1)
                         (polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.2.2 x.2.2.2) := by
      apply List.ext_getElem (huv.1.trans huv0.1.symm); intro k hk1 _
      rw [huv.1] at hk1
      rw [← List.getD_eq_getElem _ 0 (huv.1.symm ▸ hk1), ← List.getD_eq_getElem _ 0 (huv0.1.symm ▸ hk1)]
      apply nat_eq_of_zmod_pow (huv.2 k hk1).1 (huv0.2 k hk1).1
      rw [(huv.2 k hk1).2, (huv0.2 k hk1).2, (hu.2 k hk1).2, (hv.2 k hk1).2]
      have hexp : ∑ i ∈ range 4, ∑ j ∈ range 4, (if i + j = k then ((listAddN (2 ^ N) x.2.2.1 x.2.2.2).getD i 0 : ZMod (2 ^ N)) *
            ((listSubN (2 ^ N) x.2.2.1 x.2.2.2).getD j 0 : ZMod (2 ^ N)) else 0) =
          (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then (x.2.2.1.getD i 0 : ZMod (2 ^ N)) * (x.2.2.1.getD j 0 : ZMod (2 ^ N)) else 0) -
          (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then (x.2.2.1.getD i 0 : ZMod (2 ^ N)) * (x.2.2.2.getD j 0 : ZMod (2 ^ N)) else 0) +
          (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then (x.2.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.2.1.getD j 0 : ZMod (2 ^ N)) else 0) -
          (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then (x.2.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.2.2.getD j 0 : ZMod (2 ^ N)) else 0) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        split_ifs
        · rw [(hadd.2 i (mem_range.mp hi)).2, (hsub.2 j (mem_range.mp hj)).2]; ring
        · ring
      rw [hexp, hcomm k]; ring
    have hm_eq : listAddN (2 ^ N) (polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.2.1 x.2.2.2)
                                  (polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.2.1 x.2.2.2) =
        listSubN (2 ^ N) (listSubN (2 ^ N)
            (polyMulKron 4 (2 * N + 2) (2 ^ N - 1) (listAddN (2 ^ N) x.2.2.1 x.2.2.2) (listAddN (2 ^ N) x.2.2.1 x.2.2.2))
            (polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.2.1 x.2.2.1))
          (polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.2.2 x.2.2.2) := by
      apply List.ext_getElem (h2pq.1.trans hm0.1.symm); intro k hk1 _
      rw [h2pq.1] at hk1
      rw [← List.getD_eq_getElem _ 0 (h2pq.1.symm ▸ hk1), ← List.getD_eq_getElem _ 0 (hm0.1.symm ▸ hk1)]
      apply nat_eq_of_zmod_pow (h2pq.2 k hk1).1 (hm0.2 k hk1).1
      rw [(h2pq.2 k hk1).2, (hpq.2 k hk1).2, (hm0.2 k hk1).2, (hwu.2 k hk1).2,
          (hw.2 k hk1).2, (hu.2 k hk1).2, (hv.2 k hk1).2]
      have hr : (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then ((listAddN (2 ^ N) x.2.2.1 x.2.2.2).getD i 0 : ZMod (2 ^ N)) *
            ((listAddN (2 ^ N) x.2.2.1 x.2.2.2).getD j 0 : ZMod (2 ^ N)) else 0) -
          (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then (x.2.2.1.getD i 0 : ZMod (2 ^ N)) * (x.2.2.1.getD j 0 : ZMod (2 ^ N)) else 0) -
          (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then (x.2.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.2.2.getD j 0 : ZMod (2 ^ N)) else 0) =
          (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then (x.2.2.1.getD i 0 : ZMod (2 ^ N)) * (x.2.2.2.getD j 0 : ZMod (2 ^ N)) else 0) +
          (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then (x.2.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.2.1.getD j 0 : ZMod (2 ^ N)) else 0) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        split_ifs
        · rw [(hadd.2 i (mem_range.mp hi)).2, (hadd.2 j (mem_range.mp hj)).2]; ring
        · ring
      rw [hr, hcomm k]
    obtain ⟨hnv, hnr⟩ := c16_valid_rep_mul hx hx hrx hrx
    obtain ⟨i1, i2, i3, i4⟩ := c16_c4_identities F F
    refine ⟨⟨mulN_lt, mulN_lt, mulN_lt, addN_lt mulN_lt mulN_lt,
        by dsimp only [grC16]; rw [huv_eq, hm_eq]; exact hnv⟩,
      by dsimp [grC16]; rw [mulN_cast, hrx.1]; exact i1,
      by dsimp [grC16]; rw [mulN_cast, hrx.2.1]; exact i2,
      by dsimp [grC16]; rw [mulN_cast, addN_cast hx.2.2.1 hx.2.2.2.1, subN_cast hx.2.2.1 hx.2.2.2.1,
           hrx.2.2.1, hrx.2.2.2.1]; rw [← i3]; ring,
      by dsimp [grC16]; rw [addN_cast mulN_lt mulN_lt, mulN_cast, hrx.2.2.1, hrx.2.2.2.1]; rw [← i4]; ring,
      by dsimp only [grC16]; rw [huv_eq, hm_eq]; exact hnr⟩
  scaleO_pos := Nat.one_pos
  scaleO_odd := Nat.coprime_one_left 2
  fwd_ok {f F} hf := by
    have hv : ∀ i < 16, f i < 2 ^ N := fun i hi => (hf i hi).1
    have hc : ∀ i < 16, (f i : ZMod (2 ^ N)) = F i := fun i hi => (hf i hi).2
    have he : ∀ i < 8, addN (2 ^ N) (f i) (f (i + 8)) < 2 ^ N := fun i hi =>
      addN_lt (hv i (by omega)) (hv (i + 8) (by omega))
    have hee : ∀ i < 4, addN (2 ^ N) (addN (2 ^ N) (f i) (f (i + 8)))
        (addN (2 ^ N) (f (i + 4)) (f (i + 4 + 8))) < 2 ^ N := fun i hi =>
      addN_lt (he i (by omega)) (he (i + 4) (by omega))
    have hs0 := addN_lt (hee 0 (by decide)) (hee 2 (by decide))
    have hs1 := addN_lt (hee 1 (by decide)) (hee 3 (by decide))
    have hmap : ∀ (g : ℕ → ℕ) (j : ℕ), j < 4 → ((List.range 4).map g).getD j 0 = g j := fun g j hj => by
      rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
    refine ⟨⟨addN_lt hs0 hs1, subN_lt hs0 hs1, subN_lt (hee 0 (by decide)) (hee 2 (by decide)),
      subN_lt (hee 1 (by decide)) (hee 3 (by decide)), by simp [grC16], by simp [grC16], by simp [grC16],
      fun j hj => by
        dsimp only [grC16]; rw [hmap _ j hj, hmap _ j hj, hmap _ j hj]
        exact ⟨subN_lt (he j (by omega)) (he (j + 4) (by omega)),
               subN_lt (hv j (by omega)) (hv (j + 8) (by omega)),
               subN_lt (hv (j + 4) (by omega)) (hv (j + 12) (by omega))⟩⟩,
      ?_, ?_, ?_, ?_, fun j hj => by
        dsimp only [grC16]; rw [hmap _ j hj, hmap _ j hj, hmap _ j hj]
        refine ⟨?_, ?_, ?_⟩
        · rw [subN_cast (he j (by omega)) (he (j + 4) (by omega)),
              addN_cast (hv j (by omega)) (hv (j + 8) (by omega)),
              addN_cast (hv (j + 4) (by omega)) (hv (j + 4 + 8) (by omega)),
              hc j (by omega), hc (j + 8) (by omega), hc (j + 4) (by omega), hc (j + 4 + 8) (by omega),
              show j + 4 + 8 = j + 12 by omega]
        · rw [subN_cast (hv j (by omega)) (hv (j + 8) (by omega)), hc j (by omega), hc (j + 8) (by omega)]
        · rw [subN_cast (hv (j + 4) (by omega)) (hv (j + 12) (by omega)), hc (j + 4) (by omega), hc (j + 12) (by omega)]⟩
    · have hec : ∀ i < 8, ((addN (2 ^ N) (f i) (f (i + 8)) : ℕ) : ZMod (2 ^ N)) = F i + F (i + 8) := fun i hi => by
        rw [addN_cast (hv i (by omega)) (hv (i + 8) (by omega)), hc i (by omega), hc (i + 8) (by omega)]
      have heec : ∀ i < 4, ((addN (2 ^ N) (addN (2 ^ N) (f i) (f (i + 8)))
          (addN (2 ^ N) (f (i + 4)) (f (i + 4 + 8))) : ℕ) : ZMod (2 ^ N)) =
          (F i + F (i + 8)) + (F (i + 4) + F (i + 4 + 8)) := fun i hi => by
        rw [addN_cast (he i (by omega)) (he (i + 4) (by omega)), hec i (by omega), hec (i + 4) (by omega)]
      dsimp only [grC16]
      rw [addN_cast hs0 hs1, addN_cast (hee 0 (by decide)) (hee 2 (by decide)),
          addN_cast (hee 1 (by decide)) (hee 3 (by decide)),
          heec 0 (by decide), heec 1 (by decide), heec 2 (by decide), heec 3 (by decide)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring
    · have hec : ∀ i < 8, ((addN (2 ^ N) (f i) (f (i + 8)) : ℕ) : ZMod (2 ^ N)) = F i + F (i + 8) := fun i hi => by
        rw [addN_cast (hv i (by omega)) (hv (i + 8) (by omega)), hc i (by omega), hc (i + 8) (by omega)]
      have heec : ∀ i < 4, ((addN (2 ^ N) (addN (2 ^ N) (f i) (f (i + 8)))
          (addN (2 ^ N) (f (i + 4)) (f (i + 4 + 8))) : ℕ) : ZMod (2 ^ N)) =
          (F i + F (i + 8)) + (F (i + 4) + F (i + 4 + 8)) := fun i hi => by
        rw [addN_cast (he i (by omega)) (he (i + 4) (by omega)), hec i (by omega), hec (i + 4) (by omega)]
      dsimp only [grC16]
      rw [subN_cast hs0 hs1, addN_cast (hee 0 (by decide)) (hee 2 (by decide)),
          addN_cast (hee 1 (by decide)) (hee 3 (by decide)),
          heec 0 (by decide), heec 1 (by decide), heec 2 (by decide), heec 3 (by decide)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
    · have hec : ∀ i < 8, ((addN (2 ^ N) (f i) (f (i + 8)) : ℕ) : ZMod (2 ^ N)) = F i + F (i + 8) := fun i hi => by
        rw [addN_cast (hv i (by omega)) (hv (i + 8) (by omega)), hc i (by omega), hc (i + 8) (by omega)]
      have heec : ∀ i < 4, ((addN (2 ^ N) (addN (2 ^ N) (f i) (f (i + 8)))
          (addN (2 ^ N) (f (i + 4)) (f (i + 4 + 8))) : ℕ) : ZMod (2 ^ N)) =
          (F i + F (i + 8)) + (F (i + 4) + F (i + 4 + 8)) := fun i hi => by
        rw [addN_cast (he i (by omega)) (he (i + 4) (by omega)), hec i (by omega), hec (i + 4) (by omega)]
      dsimp only [grC16]
      rw [subN_cast (hee 0 (by decide)) (hee 2 (by decide)), heec 0 (by decide), heec 2 (by decide)]; ring
    · have hec : ∀ i < 8, ((addN (2 ^ N) (f i) (f (i + 8)) : ℕ) : ZMod (2 ^ N)) = F i + F (i + 8) := fun i hi => by
        rw [addN_cast (hv i (by omega)) (hv (i + 8) (by omega)), hc i (by omega), hc (i + 8) (by omega)]
      have heec : ∀ i < 4, ((addN (2 ^ N) (addN (2 ^ N) (f i) (f (i + 8)))
          (addN (2 ^ N) (f (i + 4)) (f (i + 4 + 8))) : ℕ) : ZMod (2 ^ N)) =
          (F i + F (i + 8)) + (F (i + 4) + F (i + 4 + 8)) := fun i hi => by
        rw [addN_cast (he i (by omega)) (he (i + 4) (by omega)), hec i (by omega), hec (i + 4) (by omega)]
      dsimp only [grC16]
      rw [subN_cast (hee 1 (by decide)) (hee 3 (by decide)), heec 1 (by decide), heec 3 (by decide)]; ring
  inv_ok {x F c} hx hrx hc := by
    have hs1 := hrx.1; have hs2 := hrx.2.1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs1 hs2
    norm_num at hs2
    have hvj := hx.2.2.2.2.2.2.2
    have hrj := hrx.2.2.2.2
    have hc4_lt : ∀ j < 4,
        (if j = 0 then addN (2 ^ N) (addN (2 ^ N) x.1.1 x.1.2.1) (addN (2 ^ N) x.1.2.2.1 x.1.2.2.1)
         else if j = 1 then addN (2 ^ N) (subN (2 ^ N) x.1.1 x.1.2.1) (addN (2 ^ N) x.1.2.2.2 x.1.2.2.2)
         else if j = 2 then subN (2 ^ N) (addN (2 ^ N) x.1.1 x.1.2.1) (addN (2 ^ N) x.1.2.2.1 x.1.2.2.1)
         else subN (2 ^ N) (subN (2 ^ N) x.1.1 x.1.2.1) (addN (2 ^ N) x.1.2.2.2 x.1.2.2.2)) < 2 ^ N := by
      intro j hj; interval_cases j <;> simp only [↓reduceIte, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff]
      · exact addN_lt (addN_lt hx.1 hx.2.1) (addN_lt hx.2.2.1 hx.2.2.1)
      · exact addN_lt (subN_lt hx.1 hx.2.1) (addN_lt hx.2.2.2.1 hx.2.2.2.1)
      · exact subN_lt (addN_lt hx.1 hx.2.1) (addN_lt hx.2.2.1 hx.2.2.1)
      · exact subN_lt (subN_lt hx.1 hx.2.1) (addN_lt hx.2.2.2.1 hx.2.2.2.1)
    have hm4_lt : ∀ t, t < 2 ^ N → addN (2 ^ N) (addN (2 ^ N) t t) (addN (2 ^ N) t t) < 2 ^ N := fun t ht =>
      addN_lt (addN_lt ht ht) (addN_lt ht ht)
    have hm8_lt : ∀ t, t < 2 ^ N →
        addN (2 ^ N) (addN (2 ^ N) (addN (2 ^ N) t t) (addN (2 ^ N) t t))
          (addN (2 ^ N) (addN (2 ^ N) t t) (addN (2 ^ N) t t)) < 2 ^ N := fun t ht =>
      addN_lt (hm4_lt t ht) (hm4_lt t ht)
    have hm4_c : ∀ t (ht : t < 2 ^ N),
        ((addN (2 ^ N) (addN (2 ^ N) t t) (addN (2 ^ N) t t) : ℕ) : ZMod (2 ^ N)) = 4 * (t : ZMod (2 ^ N)) := fun t ht => by
      rw [addN_cast (addN_lt ht ht) (addN_lt ht ht), addN_cast ht ht]; ring
    have hm8_c : ∀ t (ht : t < 2 ^ N),
        ((addN (2 ^ N) (addN (2 ^ N) (addN (2 ^ N) t t) (addN (2 ^ N) t t))
          (addN (2 ^ N) (addN (2 ^ N) t t) (addN (2 ^ N) t t)) : ℕ) : ZMod (2 ^ N)) = 8 * (t : ZMod (2 ^ N)) := fun t ht => by
      rw [addN_cast (hm4_lt t ht) (hm4_lt t ht), hm4_c t ht]; ring
    dsimp only [grC16]
    set j := c % 4; set q4 := (c / 4) % 2; set q8 := c / 8
    have hj4 : j < 4 := Nat.mod_lt c (by decide)
    let c4j := if j = 0 then addN (2 ^ N) (addN (2 ^ N) x.1.1 x.1.2.1) (addN (2 ^ N) x.1.2.2.1 x.1.2.2.1)
      else if j = 1 then addN (2 ^ N) (subN (2 ^ N) x.1.1 x.1.2.1) (addN (2 ^ N) x.1.2.2.2 x.1.2.2.2)
      else if j = 2 then subN (2 ^ N) (addN (2 ^ N) x.1.1 x.1.2.1) (addN (2 ^ N) x.1.2.2.1 x.1.2.2.1)
      else subN (2 ^ N) (subN (2 ^ N) x.1.1 x.1.2.1) (addN (2 ^ N) x.1.2.2.2 x.1.2.2.2)
    have he8_lt : (if q4 = 0 then addN (2 ^ N) c4j (addN (2 ^ N) (addN (2 ^ N) (x.2.1.getD j 0) (x.2.1.getD j 0)) (addN (2 ^ N) (x.2.1.getD j 0) (x.2.1.getD j 0)))
        else subN (2 ^ N) c4j (addN (2 ^ N) (addN (2 ^ N) (x.2.1.getD j 0) (x.2.1.getD j 0)) (addN (2 ^ N) (x.2.1.getD j 0) (x.2.1.getD j 0)))) < 2 ^ N := by
      by_cases hq4 : q4 = 0
      · rw [if_pos hq4]; exact addN_lt (hc4_lt j hj4) (hm4_lt _ (hvj j hj4).1)
      · rw [if_neg hq4]; exact subN_lt (hc4_lt j hj4) (hm4_lt _ (hvj j hj4).1)
    have hto_lt : (if q4 = 0 then x.2.2.1.getD j 0 else x.2.2.2.getD j 0) < 2 ^ N := by
      by_cases hq4 : q4 = 0
      · rw [if_pos hq4]; exact (hvj j hj4).2.1
      · rw [if_neg hq4]; exact (hvj j hj4).2.2
    refine ⟨?_, ?_⟩
    · by_cases hq8 : q8 = 0
      · rw [ite_eq_left hq8]; exact addN_lt he8_lt (hm8_lt _ hto_lt)
      · rw [ite_eq_right hq8]; exact subN_lt he8_lt (hm8_lt _ hto_lt)
    have hc4_c : ∀ k < 4,
        ((if k = 0 then addN (2 ^ N) (addN (2 ^ N) x.1.1 x.1.2.1) (addN (2 ^ N) x.1.2.2.1 x.1.2.2.1)
          else if k = 1 then addN (2 ^ N) (subN (2 ^ N) x.1.1 x.1.2.1) (addN (2 ^ N) x.1.2.2.2 x.1.2.2.2)
          else if k = 2 then subN (2 ^ N) (addN (2 ^ N) x.1.1 x.1.2.1) (addN (2 ^ N) x.1.2.2.1 x.1.2.2.1)
          else subN (2 ^ N) (subN (2 ^ N) x.1.1 x.1.2.1) (addN (2 ^ N) x.1.2.2.2 x.1.2.2.2) : ℕ) : ZMod (2 ^ N)) =
        4 * (F k + F (k + 4) + F (k + 8) + F (k + 12)) := by
      intro k hk; interval_cases k <;>
        simp only [↓reduceIte, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff]
      · rw [addN_cast (addN_lt hx.1 hx.2.1) (addN_lt hx.2.2.1 hx.2.2.1), addN_cast hx.1 hx.2.1,
            addN_cast hx.2.2.1 hx.2.2.1, hs1, hs2, hrx.2.2.1]; ring
      · rw [addN_cast (subN_lt hx.1 hx.2.1) (addN_lt hx.2.2.2.1 hx.2.2.2.1), subN_cast hx.1 hx.2.1,
            addN_cast hx.2.2.2.1 hx.2.2.2.1, hs1, hs2, hrx.2.2.2.1]; ring
      · rw [subN_cast (addN_lt hx.1 hx.2.1) (addN_lt hx.2.2.1 hx.2.2.1), addN_cast hx.1 hx.2.1,
            addN_cast hx.2.2.1 hx.2.2.1, hs1, hs2, hrx.2.2.1]; ring
      · rw [subN_cast (subN_lt hx.1 hx.2.1) (addN_lt hx.2.2.2.1 hx.2.2.2.1), subN_cast hx.1 hx.2.1,
            addN_cast hx.2.2.2.1 hx.2.2.2.1, hs1, hs2, hrx.2.2.2.1]; ring
    have he8_c : ((if q4 = 0 then addN (2 ^ N) c4j (addN (2 ^ N) (addN (2 ^ N) (x.2.1.getD j 0) (x.2.1.getD j 0)) (addN (2 ^ N) (x.2.1.getD j 0) (x.2.1.getD j 0)))
        else subN (2 ^ N) c4j (addN (2 ^ N) (addN (2 ^ N) (x.2.1.getD j 0) (x.2.1.getD j 0)) (addN (2 ^ N) (x.2.1.getD j 0) (x.2.1.getD j 0))) : ℕ) : ZMod (2 ^ N)) =
        if q4 = 0 then 8 * (F j + F (j + 8)) else 8 * (F (j + 4) + F (j + 12)) := by
      by_cases hq4 : q4 = 0
      · rw [if_pos hq4, if_pos hq4, addN_cast (hc4_lt j hj4) (hm4_lt _ (hvj j hj4).1), hc4_c j hj4, hm4_c _ (hvj j hj4).1, (hrj j hj4).1]; ring
      · rw [if_neg hq4, if_neg hq4, subN_cast (hc4_lt j hj4) (hm4_lt _ (hvj j hj4).1), hc4_c j hj4, hm4_c _ (hvj j hj4).1, (hrj j hj4).1]; ring
    have hto_c : ((if q4 = 0 then x.2.2.1.getD j 0 else x.2.2.2.getD j 0 : ℕ) : ZMod (2 ^ N)) =
        if q4 = 0 then F j - F (j + 8) else F (j + 4) - F (j + 12) := by
      by_cases hq4 : q4 = 0
      · rw [if_pos hq4, if_pos hq4]; exact (hrj j hj4).2.1
      · rw [if_neg hq4, if_neg hq4]; exact (hrj j hj4).2.2
    rw [show ((2 ^ 4 * 1 : ℕ) : ZMod (2 ^ N)) = 16 by norm_num]
    rcases (by omega : q8 = 0 ∨ q8 = 1) with hq8 | hq8 <;> rcases (by omega : q4 = 0 ∨ q4 = 1) with hq4 | hq4
    · have hce : c = j := by omega
      rw [if_pos hq8, addN_cast he8_lt (hm8_lt _ hto_lt), he8_c, hm8_c _ hto_lt, hto_c, if_pos hq4, if_pos hq4, hce]; ring
    · have hce : c = j + 4 := by omega
      rw [if_pos hq8, addN_cast he8_lt (hm8_lt _ hto_lt), he8_c, hm8_c _ hto_lt, hto_c, if_neg (by omega : q4 ≠ 0), if_neg (by omega : q4 ≠ 0), hce]; ring
    · have hce : c = j + 8 := by omega
      rw [if_neg (by omega : q8 ≠ 0), subN_cast he8_lt (hm8_lt _ hto_lt), he8_c, hm8_c _ hto_lt, hto_c, if_pos hq4, if_pos hq4, hce]; ring
    · have hce : c = j + 12 := by omega
      rw [if_neg (by omega : q8 ≠ 0), subN_cast he8_lt (hm8_lt _ hto_lt), he8_c, hm8_c _ hto_lt, hto_c, if_neg (by omega : q4 ≠ 0), if_neg (by omega : q4 ≠ 0), hce]; ring

theorem sumListN_spec {N : ℕ} (xs : List ℕ) (hx : ∀ i < xs.length, xs.getD i 0 < 2 ^ N) :
    sumListN (2 ^ N) xs < 2 ^ N ∧
    ((sumListN (2 ^ N) xs : ℕ) : ZMod (2 ^ N)) = ∑ i ∈ range xs.length, (xs.getD i 0 : ZMod (2 ^ N)) := by
  induction xs with
  | nil => exact ⟨Nat.two_pow_pos N, by simp [sumListN]⟩
  | cons a rest ih =>
    have ha : a < 2 ^ N := hx 0 (by simp)
    have hr := ih fun i hi => hx (i + 1) (by simpa using hi)
    refine ⟨addN_lt ha hr.1, ?_⟩
    simp only [sumListN, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]
    rw [addN_cast ha hr.1, hr.2, add_comm]

theorem foldl_addN_spec {N : ℕ} (f : ℕ → ℕ) (n : ℕ) (hf : ∀ i < n, f i < 2 ^ N) :
    (List.range n).foldl (fun acc j => addN (2 ^ N) acc (f j)) 0 < 2 ^ N ∧
    (((List.range n).foldl (fun acc j => addN (2 ^ N) acc (f j)) 0 : ℕ) : ZMod (2 ^ N)) =
      ∑ i ∈ range n, (f i : ZMod (2 ^ N)) := by
  induction n with
  | zero => exact ⟨Nat.two_pow_pos N, by simp⟩
  | succ n ih =>
    have h1 := ih fun i hi => hf i (by omega)
    have hfn : f n < 2 ^ N := hf n (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    exact ⟨addN_lt h1.1 hfn, by rw [addN_cast h1.1 hfn, h1.2]⟩

theorem mod_sub_lt_eq {p c a : ℕ} (hc : c < p) (ha : a < p) :
    (c + p - a) % p = if a ≤ c then c - a else c + p - a := by
  split_ifs with h
  · rw [show c + p - a = p + (c - a) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem mod_add_lt_eq {p i j : ℕ} (hi : i < p) (hj : j < p) :
    (i + j) % p = if i + j < p then i + j else i + j - p := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · conv_lhs => rw [show i + j = p + (i + j - p) by omega]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem reducePhi_cyc {R : Type} [CommRing R] {p : ℕ} (hp : 3 ≤ p)
    (F G : ℕ → R) (j : ℕ) (hj : j < p - 1) :
    let dF := fun i => F i - F (p - 1)
    let dG := fun i => G i - G (p - 1)
    let P := fun k => ∑ a ∈ range (p - 1), ∑ b ∈ range (p - 1), if a + b = k then dF a * dG b else 0
    (if j + p < 2 * p - 3 then P j + P (j + p) else P j) - P (p - 1) =
      cyc1 p F G j - cyc1 p F G (p - 1) := by
  intro dF dG P
  have hfold : ∀ c < p,
      cyc1 p dF dG c = cyc1 p F G c - F (p - 1) * (∑ b ∈ range p, G b) -
        G (p - 1) * (∑ a ∈ range p, F a) + (p : R) * F (p - 1) * G (p - 1) := fun c hc => by
    unfold cyc1
    have hbij : ∑ a ∈ range p, G ((c + p - a) % p) = ∑ b ∈ range p, G b := by
      refine Finset.sum_bij (fun a _ => (c + p - a) % p)
        (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by omega)))
        (fun a1 h1 a2 h2 he => by
          have ha1 := mem_range.mp h1; have ha2 := mem_range.mp h2
          rw [mod_sub_lt_eq hc ha1, mod_sub_lt_eq hc ha2] at he
          split_ifs at he <;> omega)
        (fun b hb => ⟨(c + p - b) % p, mem_range.mpr (Nat.mod_lt _ (by omega)), by
          have hb' := mem_range.mp hb
          rw [mod_sub_lt_eq hc (Nat.mod_lt _ (by omega)), mod_sub_lt_eq hc hb']
          split_ifs <;> omega⟩)
        (fun _ _ => rfl)
    have hexp : ∑ a ∈ range p, (F a - F (p - 1)) * (G ((c + p - a) % p) - G (p - 1)) =
        (∑ a ∈ range p, F a * G ((c + p - a) % p)) -
        F (p - 1) * (∑ a ∈ range p, G ((c + p - a) % p)) -
        G (p - 1) * (∑ a ∈ range p, F a) +
        (∑ _a ∈ range p, F (p - 1) * G (p - 1)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    change ∑ a ∈ range p, (F a - F (p - 1)) * (G ((c + p - a) % p) - G (p - 1)) = _
    rw [hexp, hbij, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hP_eq : ∀ c < p, cyc1 p dF dG c = P c + P (c + p) := fun c hc => by
    have hlastF : dF (p - 1) = 0 := sub_self _
    have hlastG : dG (p - 1) = 0 := sub_self _
    have hpe : (p - 1) + 1 = p := by omega
    unfold cyc1
    conv_lhs => rw [show p = (p - 1) + 1 by omega, Finset.sum_range_succ, hpe]
    rw [hlastF, zero_mul, add_zero]
    dsimp only [P]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := mem_range.mp ha
    rw [← Finset.sum_add_distrib]
    by_cases hac : a ≤ c
    · have hm : (c + p - a) % p = c - a := by rw [mod_sub_lt_eq hc (by omega), if_pos hac]
      rw [hm]
      by_cases hca : c - a < p - 1
      · symm; rw [Finset.sum_eq_single (c - a)]
        · rw [ite_eq_left (by omega), ite_eq_right (by omega), add_zero]
        · intro b hb' hb; have := mem_range.mp hb'; rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
        · intro hn; exact absurd (mem_range.mpr hca) hn
      · have hceq : c - a = p - 1 := by omega
        rw [hceq, hlastG, mul_zero]; symm; apply Finset.sum_eq_zero; intro b hb
        have := mem_range.mp hb; rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
    · have hm : (c + p - a) % p = c + p - a := by rw [mod_sub_lt_eq hc (by omega), if_neg hac]
      rw [hm]
      by_cases hlt : c + p - a < p - 1
      · symm; rw [Finset.sum_eq_single (c + p - a)]
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_add]
        · intro b hb' hb; have := mem_range.mp hb'; rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
        · intro hn; exact absurd (mem_range.mpr hlt) hn
      · have hceq : c + p - a = p - 1 := by omega
        rw [hceq, hlastG, mul_zero]; symm; apply Finset.sum_eq_zero; intro b hb
        have := mem_range.mp hb; rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  have hP_zero : ∀ k, 2 * p - 3 ≤ k → P k = 0 := fun k hk => by
    dsimp only [P]; apply Finset.sum_eq_zero; intro a ha; apply Finset.sum_eq_zero; intro b hb
    have := mem_range.mp ha; have := mem_range.mp hb; rw [ite_eq_right (by omega)]
  have hdiff : cyc1 p dF dG j - cyc1 p dF dG (p - 1) = cyc1 p F G j - cyc1 p F G (p - 1) := by
    rw [hfold j (by omega), hfold (p - 1) (by omega)]; ring
  rw [← hdiff, hP_eq j (by omega), hP_eq (p - 1) (by omega), hP_zero (p - 1 + p) (by omega), add_zero]
  split_ifs with hjp
  · rfl
  · rw [hP_zero (j + p) (by omega), add_zero]

theorem sum_cyc1_eq {R : Type} [CommRing R] {p : ℕ} (hp : 1 ≤ p) (F G : ℕ → R) :
    (∑ i ∈ range p, F i) * (∑ j ∈ range p, G j) = ∑ c ∈ range p, cyc1 p F G c := by
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, cyc1]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  refine Finset.sum_bij (fun j _ => (i + j) % p)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by omega)))
    (fun j1 h1 j2 h2 he => by
      have hj1 := mem_range.mp h1; have hj2 := mem_range.mp h2
      rw [mod_add_lt_eq hi' hj1, mod_add_lt_eq hi' hj2] at he
      split_ifs at he <;> omega)
    (fun c hc => ⟨(c + p - i) % p, mem_range.mpr (Nat.mod_lt _ (by omega)), by
      have hc' := mem_range.mp hc
      rw [mod_add_lt_eq hi' (Nat.mod_lt _ (by omega)), mod_sub_lt_eq hc' hi']
      split_ifs <;> omega⟩)
    (fun j hj => by
      have hj' := mem_range.mp hj
      congr 1; congr 1
      rw [mod_sub_lt_eq (Nat.mod_lt _ (by omega)) hi', mod_add_lt_eq hi' hj']
      split_ifs <;> omega)

noncomputable def grPrimeCycSpec {p : ℕ} (hp3 : 3 ≤ p) (hp9 : p ≤ 9) (hodd : p.Coprime 2) (N : ℕ) :
    GRSpec N (fun i => i < p) (cyc1 p) (grPrimeCyc p N (2 ^ N) (2 ^ N - 1)) where
  valid x := x.1 < 2 ^ N ∧ x.2.length = p - 1 ∧ ∀ i < p - 1, x.2.getD i 0 < 2 ^ N
  rep x F := (x.1 : ZMod (2 ^ N)) = (∑ i ∈ range p, F i) ∧
    ∀ i < p - 1, (x.2.getD i 0 : ZMod (2 ^ N)) = F i - F (p - 1)
  rep_congr h hx := ⟨hx.1.trans (Finset.sum_congr rfl fun i _ => h i), fun i hi => by rw [hx.2 i hi, h, h]⟩
  okAdd hx hy hrx hry := by
    have ha := listAddN_spec hx.2.1 hy.2.1 hx.2.2 hy.2.2
    exact ⟨⟨addN_lt hx.1 hy.1, ha.1, fun i hi => (ha.2 i hi).1⟩,
      by dsimp [grPrimeCyc]; rw [addN_cast hx.1 hy.1, hrx.1, hry.1, Finset.sum_add_distrib],
      fun i hi => by dsimp [grPrimeCyc]; rw [(ha.2 i hi).2, hrx.2 i hi, hry.2 i hi]; ring⟩
  okSub hx hy hrx hry := by
    have hs := listSubN_spec hx.2.1 hy.2.1 hx.2.2 hy.2.2
    exact ⟨⟨subN_lt hx.1 hy.1, hs.1, fun i hi => (hs.2 i hi).1⟩,
      by dsimp [grPrimeCyc]; rw [subN_cast hx.1 hy.1, hrx.1, hry.1, Finset.sum_sub_distrib],
      fun i hi => by dsimp [grPrimeCyc]; rw [(hs.2 i hi).2, hrx.2 i hi, hry.2 i hi]; ring⟩
  okMul {x y F G} hx hy hrx hry := by
    have hSm : (p - 1) * 2 ^ (2 * N) ≤ 2 ^ (2 * N + 3) := by
      rw [pow_add, show (2 : ℕ) ^ 3 = 8 by decide, mul_comm (2 ^ (2 * N))]
      exact Nat.mul_le_mul_right _ (by omega)
    have hm := polyMulKron_spec (by omega : 1 ≤ p - 1) hSm (by omega) hx.2.1 hy.2.1 hx.2.2 hy.2.2
    dsimp only at hm
    have h2len : 2 * (p - 1) - 1 = 2 * p - 3 := by omega
    rw [h2len] at hm
    have hP : ∀ k < 2 * p - 3,
        ((polyMulKron (p - 1) (2 * N + 3) (2 ^ N - 1) x.2 y.2).getD k 0 : ZMod (2 ^ N)) =
        ∑ a ∈ range (p - 1), ∑ b ∈ range (p - 1),
          if a + b = k then (F a - F (p - 1)) * (G b - G (p - 1)) else 0 := fun k hk => by
      rw [(hm.2 k hk).2]
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
      split_ifs
      · rw [hrx.2 a (mem_range.mp ha), hry.2 b (mem_range.mp hb)]
      · rfl
    have hzp := (hm.2 (p - 1) (by omega)).1
    have hget : ∀ j < p - 1,
        (reducePhi p (2 ^ N) (polyMulKron (p - 1) (2 * N + 3) (2 ^ N - 1) x.2 y.2)).getD j 0 =
        subN (2 ^ N)
          (if j + p < 2 * p - 3 then addN (2 ^ N)
            ((polyMulKron (p - 1) (2 * N + 3) (2 ^ N - 1) x.2 y.2).getD j 0)
            ((polyMulKron (p - 1) (2 * N + 3) (2 ^ N - 1) x.2 y.2).getD (j + p) 0)
           else (polyMulKron (p - 1) (2 * N + 3) (2 ^ N - 1) x.2 y.2).getD j 0)
          ((polyMulKron (p - 1) (2 * N + 3) (2 ^ N - 1) x.2 y.2).getD (p - 1) 0) := fun j hj => by
      unfold reducePhi
      rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
    have htj_lt : ∀ j < p - 1,
        (if j + p < 2 * p - 3 then addN (2 ^ N)
          ((polyMulKron (p - 1) (2 * N + 3) (2 ^ N - 1) x.2 y.2).getD j 0)
          ((polyMulKron (p - 1) (2 * N + 3) (2 ^ N - 1) x.2 y.2).getD (j + p) 0)
         else (polyMulKron (p - 1) (2 * N + 3) (2 ^ N - 1) x.2 y.2).getD j 0) < 2 ^ N := fun j hj => by
      split_ifs with hjp
      · exact addN_lt (hm.2 j (by omega)).1 (hm.2 (j + p) hjp).1
      · exact (hm.2 j (by omega)).1
    refine ⟨⟨mulN_lt, by simp [grPrimeCyc, reducePhi], fun j hj => by
        dsimp only [grPrimeCyc]; rw [hget j hj]; exact subN_lt (htj_lt j hj) hzp⟩,
      by dsimp only [grPrimeCyc]; rw [mulN_cast, hrx.1, hry.1]; exact sum_cyc1_eq (by omega) F G,
      fun j hj => by
        dsimp only [grPrimeCyc]; rw [hget j hj, subN_cast (htj_lt j hj) hzp, hP (p - 1) (by omega)]
        rw [← reducePhi_cyc hp3 F G j hj]
        congr 1; split_ifs with hjp
        · rw [addN_cast (hm.2 j (by omega)).1 (hm.2 (j + p) hjp).1, hP j (by omega), hP (j + p) hjp]
        · exact hP j (by omega)⟩
  okSq {x F} hx hrx := by
    have hSm : (p - 1) * 2 ^ (2 * N) ≤ 2 ^ (2 * N + 3) := by
      rw [pow_add, show (2 : ℕ) ^ 3 = 8 by decide, mul_comm (2 ^ (2 * N))]
      exact Nat.mul_le_mul_right _ (by omega)
    have hm := polyMulKron_spec (by omega : 1 ≤ p - 1) hSm (by omega) hx.2.1 hx.2.1 hx.2.2 hx.2.2
    dsimp only at hm
    have h2len : 2 * (p - 1) - 1 = 2 * p - 3 := by omega
    rw [h2len] at hm
    have hP : ∀ k < 2 * p - 3,
        ((polyMulKron (p - 1) (2 * N + 3) (2 ^ N - 1) x.2 x.2).getD k 0 : ZMod (2 ^ N)) =
        ∑ a ∈ range (p - 1), ∑ b ∈ range (p - 1),
          if a + b = k then (F a - F (p - 1)) * (F b - F (p - 1)) else 0 := fun k hk => by
      rw [(hm.2 k hk).2]
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
      split_ifs
      · rw [hrx.2 a (mem_range.mp ha), hrx.2 b (mem_range.mp hb)]
      · rfl
    have hzp := (hm.2 (p - 1) (by omega)).1
    have hget : ∀ j < p - 1,
        (reducePhi p (2 ^ N) (polyMulKron (p - 1) (2 * N + 3) (2 ^ N - 1) x.2 x.2)).getD j 0 =
        subN (2 ^ N)
          (if j + p < 2 * p - 3 then addN (2 ^ N)
            ((polyMulKron (p - 1) (2 * N + 3) (2 ^ N - 1) x.2 x.2).getD j 0)
            ((polyMulKron (p - 1) (2 * N + 3) (2 ^ N - 1) x.2 x.2).getD (j + p) 0)
           else (polyMulKron (p - 1) (2 * N + 3) (2 ^ N - 1) x.2 x.2).getD j 0)
          ((polyMulKron (p - 1) (2 * N + 3) (2 ^ N - 1) x.2 x.2).getD (p - 1) 0) := fun j hj => by
      unfold reducePhi
      rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
    have htj_lt : ∀ j < p - 1,
        (if j + p < 2 * p - 3 then addN (2 ^ N)
          ((polyMulKron (p - 1) (2 * N + 3) (2 ^ N - 1) x.2 x.2).getD j 0)
          ((polyMulKron (p - 1) (2 * N + 3) (2 ^ N - 1) x.2 x.2).getD (j + p) 0)
         else (polyMulKron (p - 1) (2 * N + 3) (2 ^ N - 1) x.2 x.2).getD j 0) < 2 ^ N := fun j hj => by
      split_ifs with hjp
      · exact addN_lt (hm.2 j (by omega)).1 (hm.2 (j + p) hjp).1
      · exact (hm.2 j (by omega)).1
    refine ⟨⟨mulN_lt, by simp [grPrimeCyc, reducePhi], fun j hj => by
        dsimp only [grPrimeCyc]; rw [polySqKron_eq_mul hx.2.1 hx.2.2, hget j hj]; exact subN_lt (htj_lt j hj) hzp⟩,
      by dsimp only [grPrimeCyc]; rw [mulN_cast, hrx.1]; exact sum_cyc1_eq (by omega) F F,
      fun j hj => by
        dsimp only [grPrimeCyc]; rw [polySqKron_eq_mul hx.2.1 hx.2.2, hget j hj, subN_cast (htj_lt j hj) hzp, hP (p - 1) (by omega)]
        rw [← reducePhi_cyc hp3 F F j hj]
        congr 1; split_ifs with hjp
        · rw [addN_cast (hm.2 j (by omega)).1 (hm.2 (j + p) hjp).1, hP j (by omega), hP (j + p) hjp]
        · exact hP j (by omega)⟩
  scaleO_pos := by dsimp [grPrimeCyc]; omega
  scaleO_odd := hodd
  fwd_ok {f F} hf := by
    have hs := foldl_addN_spec f p (fun i hi => (hf i hi).1)
    have hget : ∀ i < p - 1,
        ((List.range (p - 1)).map fun j => subN (2 ^ N) (f j) (f (p - 1))).getD i 0 =
        subN (2 ^ N) (f i) (f (p - 1)) := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
    refine ⟨⟨hs.1, by simp [grPrimeCyc], fun i hi => by
        dsimp only [grPrimeCyc]; rw [hget i hi]; exact subN_lt (hf i (by omega)).1 (hf (p - 1) (by omega)).1⟩,
      by dsimp only [grPrimeCyc]; rw [hs.2]; exact Finset.sum_congr rfl fun i hi => (hf i (mem_range.mp hi)).2,
      fun i hi => by
        dsimp only [grPrimeCyc]; rw [hget i hi, subN_cast (hf i (by omega)).1 (hf (p - 1) (by omega)).1,
            (hf i (by omega)).2, (hf (p - 1) (by omega)).2]⟩
  inv_ok {x F c} hx hrx hc := by
    have hsl := sumListN_spec x.2 (hx.2.1.symm ▸ hx.2.2)
    have hbase_lt : subN (2 ^ N) x.1 (sumListN (2 ^ N) x.2) < 2 ^ N := subN_lt hx.1 hsl.1
    have hsum_r : ∑ i ∈ range (p - 1), (x.2.getD i 0 : ZMod (2 ^ N)) =
        (∑ i ∈ range p, F i) - (p : ZMod (2 ^ N)) * F (p - 1) := by
      have h1 : ∑ i ∈ range (p - 1), (x.2.getD i 0 : ZMod (2 ^ N)) =
          (∑ i ∈ range (p - 1), F i) - ((p - 1 : ℕ) : ZMod (2 ^ N)) * F (p - 1) := by
        rw [show ∑ i ∈ range (p - 1), (x.2.getD i 0 : ZMod (2 ^ N)) =
            ∑ i ∈ range (p - 1), (F i - F (p - 1)) from Finset.sum_congr rfl fun i hi => hrx.2 i (mem_range.mp hi),
            Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h2 : ∑ i ∈ range p, F i = (∑ i ∈ range (p - 1), F i) + F (p - 1) := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, Finset.sum_range_succ]
      have hp_cast : ((p - 1 : ℕ) : ZMod (2 ^ N)) + 1 = (p : ZMod (2 ^ N)) := by
        have h := congrArg (Nat.cast (R := ZMod (2 ^ N))) (Nat.sub_add_cancel (by omega : 1 ≤ p)); simpa only [Nat.cast_add, Nat.cast_one] using h
      rw [h1, h2, ← hp_cast]; ring
    have hbase_c : ((subN (2 ^ N) x.1 (sumListN (2 ^ N) x.2) : ℕ) : ZMod (2 ^ N)) =
        (p : ZMod (2 ^ N)) * F (p - 1) := by
      rw [subN_cast hx.1 hsl.1, hrx.1, hsl.2, hx.2.1, hsum_r]; ring
    dsimp only [grPrimeCyc]
    rw [pow_zero, one_mul]
    split_ifs with hcp
    · have hpm := andMask_spec N (p * x.2.getD c 0)
      refine ⟨addN_lt hbase_lt hpm.1, ?_⟩
      rw [addN_cast hbase_lt hpm.1, hbase_c, hpm.2, Nat.cast_mul, hrx.2 c (by omega)]; ring
    · have hce : c = p - 1 := by omega
      rw [hce]; exact ⟨hbase_lt, hbase_c⟩

end
end ZModEngine
end EvenEightA524
