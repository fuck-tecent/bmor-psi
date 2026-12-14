import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.ExpectedDefs
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RigChi

/-!
# From squared coordinates to rows

At a valid residue pair, the two points of the square fibre are exchanged
by x ↦ N - x. The weight on each point is exactly half the weight of the
fibre. This argument does not need the contributions at the exceptional
residues.
-/

namespace TFI
open Finset
noncomputable section

variable {K N q : ℕ} [Fact q.Prime]

private def residue (N : ℕ) (a : ZMod q) :=
  (S N).filter fun x : ℕ => (x : ZMod q) = a

private lemma complementary {a b : ZMod q} (hab : (N:ZMod q) = a+b)
    {x : ℕ} (hx : x ∈ residue N a) : N-x ∈ residue N b := by
  obtain ⟨hs,hxa⟩ := mem_filter.mp hx
  obtain ⟨hi,hpr,hpr'⟩ := mem_filter.mp hs
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hi
  have hxN : x ≤ N := by omega
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr (by omega), hpr', ?_⟩, ?_⟩
  · rw [Nat.sub_sub_self hxN]
    exact hpr
  · rw [Nat.cast_sub hxN, hab, hxa, add_sub_cancel_left]

private lemma residue_card_eq {a b : ZMod q} (hab : (N:ZMod q) = a+b) :
    (residue N a).card = (residue N b).card := by
  refine card_bij' (fun x _ => N-x) (fun x _ => N-x)
    (fun _ hx => complementary hab hx)
    (fun _ hx => complementary (hab.trans (add_comm a b)) hx) ?_ ?_
  · intro x hx
    have := mem_Icc.mp (mem_filter.mp (mem_filter.mp hx).1).1
    exact Nat.sub_sub_self (by omega)
  · intro x hx
    have := mem_Icc.mp (mem_filter.mp (mem_filter.mp hx).1).1
    exact Nat.sub_sub_self (by omega)

private lemma residue_to_P (hN : 4 < N) (hk : N ≤ K^80) (he : Even N)
    {a : ZMod q} (ha : a ≠ 0) {x : ℕ} (hx : x ∈ residue N a) : x ∈ P K q := by
  obtain ⟨hs,hxa⟩ := mem_filter.mp hx
  obtain ⟨hi,hpr,hpr'⟩ := mem_filter.mp hs
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hi
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo,by omega⟩, hpr, ?_, ?_⟩
  · apply hpr.odd_of_ne_two
    have hp := hpr'.eq_two_or_odd
    rw [Nat.even_iff] at he
    omega
  · rintro rfl
    exact ha (hxa.symm.trans (ZMod.natCast_self _))

private lemma counts_eq_residue (hN : 4 < N) (hk : N ≤ K^80) (he : Even N)
    {a b : ZMod q} (ha : a ≠ 0) (hb : b ≠ 0) (hab : (N : ZMod q) = a+b) :
    counts K N a b = (residue N a).card := by
  unfold counts
  congr 1
  refine card_bij' (fun p _ => p.1) (fun x _ => (x,N-x)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hp, hsum, hx, _⟩ := mem_filter.mp hxy
    obtain ⟨hpx,hpy⟩ := mem_product.mp hp
    obtain ⟨hi,hx',_⟩ := mem_filter.mp hpx
    obtain ⟨hj,hy',_⟩ := mem_filter.mp hpy
    have hx1 := (mem_Icc.mp hi).1
    have hy1 := (mem_Icc.mp hj).1
    change x+y=N at hsum
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hx1,?_⟩, hx', ?_⟩, hx⟩
    · change x ≤ N-1
      omega
    · change Nat.Prime (N-x)
      rw [show N-x=y by omega]
      exact hy'
  · intro x hx
    have hy := complementary hab hx
    have hi := mem_Icc.mp (mem_filter.mp (mem_filter.mp hx).1).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨residue_to_P hN hk he ha hx,
      residue_to_P hN hk he hb hy⟩, Nat.add_sub_of_le (by omega),
      (mem_filter.mp hx).2, (mem_filter.mp hy).2⟩
  · rintro ⟨x,y⟩ hp
    have hsum : x+y=N := (mem_filter.mp hp).2.1
    exact Prod.ext rfl (show N-x=y by omega)

private lemma C_eq_counts (hq : q ≠ 2) (hN : 4 < N) (hk : N ≤ K^80) (he : Even N)
    {a b : ZMod q} (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b) (hab : (N:ZMod q) = a+b) :
    C N (coord N a) = 2 * counts K N a b := by
  have hf : ((S N).filter fun x : ℕ => coord N (x : ZMod q) = coord N a) =
      residue N a ∪ residue N b := by
    ext x
    have hxb : (N:ZMod q) = (x:ZMod q) + a ↔ (x:ZMod q) = b := by
      rw [hab, add_comm _ a, add_right_inj, eq_comm]
    simp only [residue, mem_filter, mem_union, coord_eq_iff hq, hxb, and_or_left]
  have hd : Disjoint (residue N a) (residue N b) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  rw [C, hf, card_union_of_disjoint hd, counts_eq_residue hN hk he ha hb hab,
    residue_card_eq hab, Nat.cast_add, two_mul]

private lemma g_eq_counts (hq : q ≠ 2) (hN : 4 < N) (hk : N ≤ K^80) (he : Even N)
    (m : ℝ) {a b : ZMod q} (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b)
    (hab : (N:ZMod q) = a+b) :
    Rig.G (c N) m (C N) (coord N a) = 2 * (counts K N a b - m) := by
  have h2 : (2:ZMod q) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hq)
  have hdiff : a - (N:ZMod q)/2 ≠ 0 := by
    intro hh
    have heq := (eq_div_iff h2).mp (sub_eq_zero.mp hh)
    rw [hab, mul_two] at heq
    exact hne (add_left_cancel heq)
  have hnz : coord N a ≠ 0 := pow_ne_zero 2 hdiff
  have hnc : coord N a ≠ c N := by
    intro hh
    rcases (coord_eq_c hq N a).mp hh with h|h
    · exact ha h
    · exact hb (add_left_cancel ((hab.symm.trans h).trans (add_zero a).symm))
  have hχ : Rig.χ (coord N a) = 1 := by
    rw [coord, pow_two, Rig.χ_mul, ← pow_two, Rig.χ_sq_nonzero hdiff]
  rw [Rig.G, ite_eq_right hnz, C_eq_counts hq hN hk he ha hb hne hab,
    Rig.D, hχ, Rig.δ, ite_eq_right hnc]
  ring

private lemma coord_card_le_two (hq : q ≠ 2) (N : ℕ) (z : ZMod q) :
    (univ.filter fun x : ZMod q => coord N x = z).card ≤ 2 := by
  let A := univ.filter fun x : ZMod q => coord N x = z
  change A.card ≤ 2
  rcases A.eq_empty_or_nonempty with h|⟨a,ha⟩
  · simp [h]
  have hs : A ⊆ {a, (N:ZMod q) - a} := by
    intro b hb
    have hh := (mem_filter.mp hb).2.trans (mem_filter.mp ha).2.symm
    rw [mem_insert, mem_singleton, eq_sub_iff_add_eq, (show b + a = (N:ZMod q) ↔ (N:ZMod q) = b+a from eq_comm)]
    exact (coord_eq_iff hq N b a).mp hh
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))

private lemma coord_sq_sum_le (hq : q ≠ 2) (N : ℕ) (f : ZMod q → ℝ) :
    (∑ a : ZMod q, f (coord N a) ^ 2) ≤ 2 * ∑ z : ZMod q, f z ^ 2 := by
  rw [← Finset.sum_fiberwise univ (coord (q:=q) N), mul_sum]
  apply sum_le_sum
  intro z _
  calc
    _ = ∑ _a ∈ univ.filter (fun x : ZMod q => coord N x = z), f z ^ 2 := by
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]
    _ ≤ 2 * f z ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast coord_card_le_two hq N z) (sq_nonneg _)

theorem row_bound_sharp (hq : 10^12 ≤ q) (h8 : q % 8 = 3)
    (hN : q^2 ≤ N) (hk : N ≤ K^80) (he : Even N) (m : ℝ) :
    2 * row (q:=q) K N m ≤ ∑ z : ZMod q, Rig.G (c N) m (C N) z ^ 2 := by
  have hq' : q ≠ 2 := by omega
  have hN' : 4 < N := lt_of_lt_of_le (by
    change 2^2 < q^2
    exact Nat.pow_lt_pow_left (by omega) (by decide)) hN
  let f := Rig.G (c (q:=q) N) m (C N)
  have hrow : 4 * row (q:=q) K N m ≤ ∑ a : ZMod q, f (coord N a) ^ 2 := by
    rw [row, mul_sum]
    apply sum_le_sum
    intro a _
    rw [sum_eq_single ((N:ZMod q)-a)]
    · split
      · rename_i hh
        obtain ⟨ha,hb,hne,hab⟩ := hh
        unfold f
        rw [g_eq_counts hq' hN' hk he m ha hb hne hab]
        exact le_of_eq (by ring)
      · rw [mul_zero]
        exact sq_nonneg _
    · intro b _ hne
      apply ite_eq_right
      intro hh
      exact hne (eq_sub_iff_add_eq.mpr ((add_comm b a).trans hh.2.2.2.symm))
    · simp
  have htotal := hrow.trans (coord_sq_sum_le hq' N f)
  change 2 * row (q:=q) K N m ≤ ∑ z : ZMod q, f z ^ 2
  linarith

theorem row_bound (hq : 10^12 ≤ q) (h8 : q % 8 = 3)
    (hN : q^2 ≤ N) (hk : N ≤ K^80) (he : Even N) :
    row (q:=q) K N (mu N q) ≤ 4 * (∑ z : ZMod q, Rig.G (c N) (mu N q) (C N) z ^ 2) + 32 := by
  have ht := row_bound_sharp hq h8 hN hk he (mu N q)
  have hp : 0 ≤ ∑ z : ZMod q, Rig.G (c N) (mu N q) (C N) z ^ 2 := by positivity
  linarith

end
end TFI
