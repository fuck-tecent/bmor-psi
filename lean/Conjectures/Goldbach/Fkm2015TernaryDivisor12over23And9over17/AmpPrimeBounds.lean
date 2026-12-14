import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpDefs

/-!
Nonvanishing of the three residues in the prime amplifier. In particular,
the congruences of its zero Fourier mode have invertible denominators.
-/
noncomputable section
namespace Dwork.FKM
open Finset

variable {p : ℕ} {Cs : Finset AmpPrime} {Ls : Finset ℕ}
  {C L M T : ℝ} {D : ℕ} {a : ZMod p} {s : ℤ} {c : AmpPrime} {l : ℕ} {k : ℤ}

lemma amp_sign_ne (q : ℕ) [Fact q.Prime] (hs : |s| = 1) : (s:ZMod q) ≠ 0 := by
  rcases abs_eq (by norm_num : (0:ℤ) ≤ 1) |>.mp hs with rfl|rfl <;> simp

namespace AmpRange
variable (h : AmpRange p Cs Ls C L M T D)
include h

lemma p_lt_c (hc : c ∈ Cs) : p < c.val := by
  exact_mod_cast h.hpC.trans_le (h.hc c hc).1

lemma l_lt_p (hl : l ∈ Ls) : l < p := by
  have hL := h.hL
  have hT := h.hT
  exact_mod_cast (show (l:ℝ) < p by
    nlinarith [(h.hl l hl).2.2, h.hLT])

lemma l_ne_c (hl : l ∈ Ls) (hc : c ∈ Cs) : (l : ZMod c.val) ≠ 0 :=
  fun he => ((h.l_lt_p hl).trans (h.p_lt_c hc)).not_ge
    (Nat.le_of_dvd (h.hl l hl).1.pos ((ZMod.natCast_eq_zero_iff ..).mp he))

variable [Fact p.Prime]

lemma p_ne_c (hc : c ∈ Cs) : (p : ZMod c.val) ≠ 0 :=
  fun he => (h.p_lt_c hc).not_ge
    (Nat.le_of_dvd (Fact.out : p.Prime).pos ((ZMod.natCast_eq_zero_iff ..).mp he))

lemma c_ne_p (hc : c ∈ Cs) : (c.val : ZMod p) ≠ 0 :=
  fun he => (h.p_lt_c hc).ne ((Nat.prime_dvd_prime_iff_eq Fact.out c.property).mp
    ((ZMod.natCast_eq_zero_iff ..).mp he))

lemma l_ne_p (hl : l ∈ Ls) : (l : ZMod p) ≠ 0 :=
  fun he => (h.l_lt_p hl).not_ge
    (Nat.le_of_dvd (h.hl l hl).1.pos ((ZMod.natCast_eq_zero_iff ..).mp he))

lemma k_ne_p (hk : k ∈ bandNZ T) : (k : ZMod p) ≠ 0 := by
  have hT := h.hT
  have hL := h.hL
  have hk' := abs_le.mp ((mem_band (show 0 < T by linarith)).mp (mem_erase.mp hk).2)
  have hspec : (k : ZMod p).valMinAbs = k := by
    refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl,?_,?_⟩
    · exact_mod_cast (show -(p:ℝ) < (k:ℝ)*2 by nlinarith [h.hLT])
    · exact_mod_cast (show (k:ℝ)*2 ≤ p by nlinarith [h.hLT])
  intro he
  rw [he, ZMod.valMinAbs_zero] at hspec
  exact (mem_erase.mp hk).1 hspec.symm

lemma ampU_ne (ha : a ≠ 0) (hs : |s| = 1) {i : AmpIndex} (hi : i ∈ ampSet Cs Ls T D) :
    ampU a s i ≠ 0 := by
  obtain ⟨hc,hi⟩ := mem_sigma.mp hi
  have hk := (mem_product.mp (mem_product.mp hi).2).1
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (amp_sign_ne p hs)
    (pow_ne_zero _ (h.c_ne_p hc))) ha) (h.k_ne_p hk)

lemma ampX_ne (hs : |s| = 1) {i : AmpIndex} (hi : i ∈ ampSet Cs Ls T D) :
    ampX p s i ≠ 0 := by
  let : Fact i.1.val.Prime := ⟨i.1.property⟩
  obtain ⟨hc,hi⟩ := mem_sigma.mp hi
  obtain ⟨hl,hj⟩ := mem_product.mp hi
  have hj' := (mem_filter.mp (mem_product.mp hj).2).2
  exact mul_ne_zero (amp_sign_ne i.1.val hs) (div_ne_zero (h.l_ne_c hl hc)
    (mul_ne_zero (h.p_ne_c hc) hj'))

end AmpRange
end Dwork.FKM
