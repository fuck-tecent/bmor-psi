import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
namespace QuadraticFejer
open Finset

def roots (p : ℕ) := (range p).filter fun r => p ∣ r^2+1

lemma good_root (p r : ℕ) :
    p ∣ r^2+1 ↔ (r:ZMod p)^2 = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact eq_neg_iff_add_eq_zero.symm

lemma root_count (p : ℕ) (hp : p.Prime) (h2 : 2 < p) :
    (roots p).card = if Nat.ModEq 4 p 1 then 2 else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have ho : p % 4 = 1 ∨ p % 4 = 3 := by
    have := hp.eq_two_or_odd
    omega
  split_ifs with h
  · have hm : p % 4 ≠ 3 := by unfold Nat.ModEq at h; omega
    obtain ⟨a,ha⟩ := (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mpr hm
    have hs : a^2 = -1 := by rw [sq]; exact ha.symm
    have hn : a ≠ 0 := by intro e; simp [e] at hs
    have ht : (2 : ZMod p) ≠ 0 := by
      have htl := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) h2
      simpa only [← ZMod.natCast_eq_zero_iff,Nat.cast_ofNat] using htl
    have hv : a.val ≠ (-a).val := by
      intro he
      have hh := congrArg (fun n : ℕ => (n:ZMod p)) he
      simp only [ZMod.natCast_zmod_val] at hh
      have h0 : 2*a = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hh
      exact (mul_ne_zero ht hn) h0
    have hr : roots p = {a.val,(-a).val} := by
      ext r
      simp only [roots,mem_filter,mem_range,mem_insert,mem_singleton,good_root]
      constructor
      · rintro ⟨hl,hh⟩
        have he := sq_eq_sq_iff_eq_or_eq_neg.mp (hh.trans hs.symm)
        rw [← ZMod.val_natCast_of_lt hl]
        exact he.imp (congrArg ZMod.val) (congrArg ZMod.val)
      · rintro (rfl|rfl) <;> exact ⟨ZMod.val_lt _,by simp [hs]⟩
    rw [hr,card_insert_of_notMem (by simpa using hv),card_singleton]
  · by_contra hn
    obtain ⟨r,hr⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    have hs := (good_root _ _).mp (mem_filter.mp hr).2
    have hh := (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mp
      ⟨r,by rw [← hs,sq]⟩
    unfold Nat.ModEq at h
    omega

end QuadraticFejer
