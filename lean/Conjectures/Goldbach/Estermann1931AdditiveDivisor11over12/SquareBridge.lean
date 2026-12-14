import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.PhysicalStrip
import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.Hyperbola
import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.Bounds

open Finset
namespace Estermann
noncomputable section

private theorem smallPairs_factors (n M : ℕ) (hn : 0 < n) (hnM : n ≤ M) :
    (smallPairs n).card =
      ((Icc 1 M.sqrt).filter fun q => q^2 ≤ n ∧ q ∣ n).card := by
  apply card_nbij' Prod.fst (fun q => (q, n / q))
  · rintro ⟨a,b⟩ hp
    obtain ⟨hab,hle⟩ := mem_filter.mp hp
    have ha := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hab
    have he := (Nat.mem_divisorsAntidiagonal.mp hab).1
    change a*b=n at he
    change a≤b at hle
    have haa : a*a ≤ n := he ▸ Nat.mul_le_mul_left a hle
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, Nat.le_sqrt.mpr (haa.trans hnM)⟩,
      by simpa [pow_two] using haa, ⟨b,he.symm⟩⟩
  · intro q hq
    obtain ⟨hI,hs,hd⟩ := mem_filter.mp hq
    have hp : 0 < q := (mem_Icc.mp hI).1
    apply mem_filter.mpr
    exact ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hd,hn.ne'⟩,
      (Nat.le_div_iff_mul_le hp).mpr (by simpa [pow_two] using hs)⟩
  · rintro ⟨a,b⟩ hp
    have h := (mem_filter.mp hp).1
    have ha := Nat.left_ne_zero_of_mem_divisorsAntidiagonal h
    have he := (Nat.mem_divisorsAntidiagonal.mp h).1
    change a*b=n at he
    change (a,n/a)=(a,b)
    rw [← he, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha)]
  · exact fun _ _ => rfl

theorem points_by_product (q f M : ℕ) (hq : 0 < q) :
    points q f M = ∑ n ∈ Icc 1 M,
      if q^2 ≤ n ∧ q ∣ n then (smallPairs (n+f)).card else 0 := by
  let S := ((Ioc 0 (M+f).sqrt).product (Icc 1 (M+f))).filter fun p : ℕ × ℕ =>
    p.1 ≤ p.2 ∧ q^2+f ≤ p.1*p.2 ∧ p.1*p.2 ≤ M+f ∧ p.1*p.2 ≡ f [MOD q]
  let productIndex (p : ℕ × ℕ) := p.1*p.2-f
  have hq2 : 0 < q^2 := by positivity
  have hmap : (S : Set (ℕ × ℕ)).MapsTo productIndex (Icc 1 M) := by
    intro p hp
    obtain ⟨_,_,hl,hu,_⟩ := mem_filter.mp hp
    change p.1*p.2-f ∈ Icc 1 M
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  change S.card = _
  rw [card_eq_sum_card_fiberwise hmap]
  apply sum_congr rfl
  intro n hn
  obtain ⟨hn1,hnM⟩ := mem_Icc.mp hn
  have fiber (p : ℕ × ℕ) : p ∈ S.filter (fun p => productIndex p = n) ↔
      p ∈ smallPairs (n+f) ∧ q^2 ≤ n ∧ q ∣ n := by
    rcases p with ⟨a,b⟩
    simp only [S, productIndex, smallPairs, mem_filter, product_eq_sprod, mem_product,
      mem_Ioc, mem_Icc, Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨⟨_,hle,hl,_,hc⟩,he⟩
      have hd := (Nat.modEq_iff_dvd' (show f ≤ a*b by omega)).mp hc.symm
      exact ⟨⟨⟨by omega, by omega⟩,hle⟩,by omega,he ▸ hd⟩
    · rintro ⟨⟨⟨he,_⟩,hle⟩,hl,hd⟩
      have ha : 0 < a := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at he; omega
      have hb := ha.trans_le hle
      have hab : a*b ≤ M+f := he ▸ Nat.add_le_add_right hnM f
      have hs := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left a hle).trans hab)
      have hy := (Nat.le_mul_of_pos_left b ha).trans hab
      have hc : a*b ≡ f [MOD q] := by
        symm
        apply (Nat.modEq_iff_dvd' (show f ≤ a*b by omega)).mpr
        simpa [he] using hd
      exact ⟨⟨⟨⟨ha,hs⟩,hb,hy⟩,hle,by omega,hab,hc⟩,by omega⟩
  split_ifs with h
  · apply congrArg Finset.card
    ext p
    simp only [fiber, h, and_true]
  · rw [card_eq_zero]
    exact eq_empty_iff_forall_notMem.mpr fun p hp => h ((fiber p).mp hp).2

theorem points_sum (f M : ℕ) :
    ∑ q ∈ Icc 1 M.sqrt, points q f M =
      ∑ n ∈ Icc 1 M, (smallPairs n).card * (smallPairs (n+f)).card := by
  calc
    _ = ∑ q ∈ Icc 1 M.sqrt, ∑ n ∈ Icc 1 M,
        if q^2 ≤ n ∧ q ∣ n then (smallPairs (n+f)).card else 0 :=
      sum_congr rfl fun q hq => points_by_product _ _ _ (mem_Icc.mp hq).1
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro n hn
      rw [smallPairs_factors n M (mem_Icc.mp hn).1 (mem_Icc.mp hn).2, ← sum_filter]
      simp

end
end Estermann
