import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickBodySplit
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxMultiplicity

/- BrickAuxBrickBody -/
section

/-! Central bricks as bilinear forms on the coefficients of a Dirichlet convolution. -/

open Finset Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight)
open BB.Blocks (Site Body Tame action)
open scoped Classical

noncomputable section
namespace EXBrick.Brick

variable {r k H L : ℕ} {b : Brick r}

lemma other_tame (b : Brick r) (L : ℕ) (i : Fin r) (hl : 1000 ≤ Real.log H)
    (hr : r ≤ 11) : Tame H 7 7 (b.other L i) := by
  intro n hn
  have hi : Fintype.card {j : Fin r // j ≠ i} ≤ 11 :=
    (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin]; exact hr)
  have hd : 1 ≤ n.divisors.card :=
    card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (mem_Ioc.mp hn).1.ne'⟩
  have hm := card_ordered_le ((b.otherPoints L i).filter fun q => (∏ j, q j) = n) n
    (fun _ hq => ⟨other_prime (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩)
  rw [other_apply, abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ (Nat.factorial 11 : ℝ) := by exact_mod_cast hm.trans (Nat.factorial_le hi)
    _ ≤ (1000 : ℝ)^7 := by norm_num [Nat.factorial]
    _ ≤ (Real.log H)^7 := pow_le_pow_left₀ (by norm_num) hl 7
    _ ≤ _ := le_mul_of_one_le_right (pow_nonneg ((by norm_num : (0:ℝ) ≤ 1000).trans hl) _)
      (one_le_pow₀ (by exact_mod_cast hd))

private lemma central_product (s : Site k L) (hc : b.Central (2^k) L)
    {q : Fin r → ℕ} (hq : q ∈ b.points L) :
    2^k ≤ 400000*val q ∧ val q < L ∧ 1000*val q ≤ 999*L := by
  have hi (j : Fin r) := mem_Ioc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hq j)).1
  have hlo : val b.lo ≤ val q := prod_le_prod fun j _ => (hi j).1.le
  have hhi : val q ≤ val b.hi := prod_le_prod fun j _ => (hi j).2
  have ht := (Nat.mul_le_mul_left 1000 hhi).trans hc.top
  have := s.big
  exact ⟨hc.bot.trans (Nat.mul_le_mul_left _ hlo), by omega, ht⟩

lemma other_body (s : Site k L) (hl : 1000 ≤ Real.log ((2^k:ℕ):ℝ)) (hr : r ≤ 11)
    (hc : b.Central (2^k) L) (i : Fin r) : Body (2^k) L (b.other L i) (b.A L i) := by
  refine ⟨?_, other_tame b L i hl hr⟩
  intro n m hn hm
  rw [other_apply] at hm
  obtain ⟨q,hq⟩ := card_pos.mp (Nat.pos_of_ne_zero (by exact_mod_cast hm))
  obtain ⟨hq, hprod⟩ := mem_filter.mp hq
  let e := Equiv.funSplitAt i ℕ
  let x := e.symm (n,q)
  have hex : e x = (n,q) := e.apply_symm_apply _
  have hx : x ∈ b.points L := by
    rw [split_mem b L i, show Equiv.funSplitAt i ℕ x = (n,q) from hex]
    exact mem_product.mpr ⟨(b.A_ne L i n).mp hn,hq⟩
  have hv : val x = m * n := by
    rw [split_prod i x, mul_comm m n, ← hprod]
    exact congrArg (fun v : ℕ × ({j : Fin r // j ≠ i} → ℕ) => v.1 * ∏ j, v.2 j) hex
  simpa only [hv, mul_assoc 400000] using central_product s hc hx

private lemma point_support (s : Site k L) (hc : b.Central (2^k) L)
    {q : Fin r → ℕ} (hq : q ∈ b.points L) :
    val q ∈ (Ico 1 L).filter Odd := by
  have h (j : Fin r) := (mem_filter.mp (Fintype.mem_piFinset.mp hq j)).2
  have hpos : 0 < val q := prod_pos fun j _ => (h j).1.pos
  have hcop : L.Coprime (val q) := Nat.Coprime.prod_right fun j _ => (h j).2
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hpos, (central_product s hc hq).2.1⟩, ?_⟩
  exact Nat.coprime_two_right.mp
    (Nat.Coprime.of_dvd_right (even_iff_two_dvd.mp s.even) hcop.symm)

lemma err_eq_centered (s : Site k L) (hc : b.Central (2^k) L) (i : Fin r) (d : ℕ) :
    b.err L d = hbCentered L d (b.A L i * b.other L i) := by
  unfold err hbCentered
  simp_rw [A_mul_other, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  simp [ite_mul, sum_ite_eq, point_support s hc hq]

theorem body_bill (s : Site k L) (hl : 1000 ≤ Real.log ((2^k:ℕ):ℝ)) (hr : r ≤ 11)
    (hc : b.Central (2^k) L) (i : Fin r) :
    ∃ B : Weight, Body (2^k) L B (b.A L i) ∧
      ∀ w : Weight, b.bill (2^k) L w = action (2^k) L w (b.A L i * B) := by
  refine ⟨b.other L i, other_body s hl hr hc i, fun w => ?_⟩
  unfold bill action
  exact congrArg (Wang2.Pack.assess (2^k) w) (funext (err_eq_centered s hc i))

end EXBrick.Brick
end

end
