import Mathlib

open Finset

namespace Conjectures.Goldbach.Hindman1974FiniteSumsTheoremAux

theorem pos_of_products {a : Stream' (Multiplicative ℕ)} {m : Multiplicative ℕ} (hm : Hindman.FP a m) :
    (∀ i : ℕ, 0 < (a.get i).toAdd) → 0 < m.toAdd := by
  induction hm with
  | head a => exact fun h => h 0
  | of_tail a m _ ih => exact fun h => ih (fun i => h (i+1))
  | cons a m _ _ =>
    intro h
    exact Nat.add_pos_left (h 0) _

theorem positive_sequence {r : ℕ} (c : ℕ → Fin r) :
    ∃ (b : Stream' (Multiplicative ℕ)) (j : Fin r), (∀ i, 0 < (b.get i).toAdd) ∧
      ∀ m, Hindman.FP b m → c m.toAdd = j := by
  let cell : Fin r → Set (Multiplicative ℕ) := fun i => {m | 0 < m.toAdd ∧ c m.toAdd = i}
  let ones : Stream' (Multiplicative ℕ) := fun _ => Multiplicative.ofAdd 1
  have cov : ∀ m, Hindman.FP ones m → m ∈ ⋃₀ (Set.range cell) := by
    intro m hm
    exact ⟨cell (c m.toAdd), ⟨c m.toAdd,rfl⟩, pos_of_products hm (fun _ => Nat.zero_lt_one), rfl⟩
  obtain ⟨s,⟨j,rfl⟩,b,hb⟩ :=
    Hindman.FP_partition_regular ones (Set.range cell) (Set.finite_range _) cov
  exact ⟨b,j,fun i => (hb _ (Hindman.FP.singleton b i)).1,fun m hm => (hb m hm).2⟩

/-- Each block has one more term than the sum of all terms preceding it. -/
def cut (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => cut b n + ((∑ j ∈ range (cut b n), b j) + 1)

def block (b : ℕ → ℕ) (n : ℕ) : Finset ℕ := Ico (cut b n) (cut b (n+1))

theorem cut_mono (b : ℕ → ℕ) : StrictMono (cut b) :=
  strictMono_nat_of_lt_succ fun n => by
    change cut b n < cut b n + ((∑ j ∈ range (cut b n), b j)+1)
    omega

theorem block_lower (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) (n : ℕ) :
    (∑ j ∈ range (cut b n), b j) < ∑ j ∈ block b n, b j := by
  have card : (block b n).card = (∑ j ∈ range (cut b n), b j)+1 := by
    rw [block, Nat.card_Ico]
    change cut b n + ((∑ j ∈ range (cut b n), b j)+1) - _ = _
    omega
  have h := Finset.sum_le_sum (s := block b n) (f := fun _ => (1:ℕ)) (g := b) (fun i _ => hb i)
  simpa [card] using h

theorem block_mono (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) :
    StrictMono (fun n => ∑ j ∈ block b n, b j) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hs : block b n ⊆ range (cut b (n+1)) := by
    intro x hx
    exact mem_range.mpr (mem_Ico.mp hx).2
  exact (Finset.sum_le_sum_of_subset hs).trans_lt (block_lower b hb (n+1))

end Conjectures.Goldbach.Hindman1974FiniteSumsTheoremAux

open Conjectures.Goldbach.Hindman1974FiniteSumsTheoremAux in
theorem Conjectures.Goldbach.Hindman1974FiniteSumsTheorem : (letI := Classical.propDecidable;
∀ r : ℕ, r ≥ 1 → ∀ c : ℕ → Fin r,
  ∃ (a : ℕ → ℕ) (col : Fin r),
    (∀ i : ℕ, a i ≥ 1) ∧ (∀ i j : ℕ, i < j → a i < a j) ∧
    ∀ F : Finset ℕ, F.Nonempty → c (∑ i ∈ F, a i) = col) := by
  classical
  intro r _ c
  obtain ⟨v,col,hpos,hcol⟩ := positive_sequence c
  let b : ℕ → ℕ := fun n => (v.get n).toAdd
  refine ⟨fun n => ∑ j ∈ block b n, b j, col, ?_, block_mono b hpos, ?_⟩
  · intro n
    exact Nat.zero_le _ |>.trans_lt (block_lower b hpos n)
  · intro F hF
    have dis : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (block b i) (block b j) := by
      intro i _ j _ hne
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨hxi,hix⟩ := Finset.mem_Ico.mp hx
      obtain ⟨hxj,hjx⟩ := Finset.mem_Ico.mp hy
      rcases lt_or_gt_of_ne hne with h | h
      · exact (not_lt_of_ge (le_trans ((cut_mono b).monotone (show i+1 ≤ j by omega)) hxj)) hix
      · exact (not_lt_of_ge (le_trans ((cut_mono b).monotone (show j+1 ≤ i by omega)) hxi)) hjx
    have ne : (F.biUnion (block b)).Nonempty := by
      obtain ⟨i,hi⟩ := hF
      exact ⟨cut b i, mem_biUnion.mpr ⟨i,hi,mem_Ico.mpr ⟨le_rfl,(cut_mono b) (Nat.lt_succ_self i)⟩⟩⟩
    rw [← Finset.sum_biUnion dis]
    simpa [b] using hcol _ (Hindman.FP.finsetProd v _ ne)
