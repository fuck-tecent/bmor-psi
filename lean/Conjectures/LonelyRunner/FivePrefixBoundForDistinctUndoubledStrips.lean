import Conjectures.LonelyRunner.FivePrefixBoundForDistinctUndoubledStrips.Coverage

namespace Grid443
open Finset

def speed (i : I) := [11,13,17,7,16,15,9,5,4,12,3,1].getD i.val 0

theorem reciprocal : ∀ i : I, (speed i : F) * step i = 1 := by decide +kernel

def stripSet (i : I) (t : Fin 443) :=
  univ.filter fun x : Fin 443 => (speed i * x.val + 443 - t.val) % 443 < 43

def move (d : F) (x : Fin 443) := (x.val : F) - d

theorem move_inj (d : F) : Function.Injective (move d) := by
  intro x y h
  have eq : (x.val : F) = (y.val : F) := sub_left_inj.mp h
  have e := congrArg ZMod.val eq
  rw [ZMod.val_cast_of_lt x.isLt, ZMod.val_cast_of_lt y.isLt] at e
  exact Fin.ext e

theorem mem_band (i : I) (z s : F) :
    z ∈ band (step i) (s * step i) 43 ↔ ((speed i : F) * z - s).val < 43 := by
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    have eq : (speed i : F) * (s * step i + (j : F) * step i) - s = j := by
      rw [← add_mul, mul_left_comm, reciprocal, mul_one, add_sub_cancel_left]
    rw [eq, ZMod.val_cast_of_lt ((mem_range.mp hj).trans (by decide : 43 < 443))]
    exact mem_range.mp hj
  · intro h
    refine mem_image.mpr ⟨_, mem_range.mpr h, ?_⟩
    rw [ZMod.natCast_zmod_val, ← add_mul, add_sub_cancel, mul_right_comm, reciprocal, one_mul]

theorem move_strip (i : I) (t x : Fin 443) (d : F) :
    x ∈ stripSet i t ↔
    move d x ∈ band (step i) (((t.val : F) - speed i * d) * step i) 43 := by
  rw [mem_band]
  simp only [stripSet, mem_filter, mem_univ, true_and, move]
  have e : (speed i : F) * ((x.val : F)-d) - ((t.val : F) - speed i * d) =
      ↑(speed i * x.val + 443 - t.val) := by
    rw [Nat.cast_sub (by omega : t.val ≤ speed i * x.val + 443), Nat.cast_add,
        Nat.cast_mul, ZMod.natCast_self]
    ring
  rw [e, ZMod.val_natCast]

def rows (k : ℕ) := univ.filter (fun i : I => i.val < k)
def original (b : I → Fin 443) (k : ℕ) := (rows k).biUnion fun i => stripSet i (b i)
def shifted (c : I → F) (k : ℕ) := (rows k).biUnion (rowSet c)
def adjusted (d : F) (b : I → Fin 443) (i : I) := ((b i).val : F) - speed i * d

theorem move_union (b : I → Fin 443) (d : F) (k : ℕ) (x : Fin 443) :
    x ∈ original b k ↔ move d x ∈ shifted (adjusted d b) k := by
  simp only [original, shifted, mem_biUnion, move_strip _ _ _ d, rowSet, adjusted]

theorem chooseRows (c : I → F) (hc : c 0 = 0) : ∃ k ≤ 5, Wins (shifted c k) k := by
  rcases result c hc with h|h
  · refine ⟨4, by decide, ?_⟩
    rw [shifted, show rows 4 = {0,1,2,3} by decide +kernel]
    simpa only [four, biUnion_insert, singleton_biUnion, union_assoc] using h
  · refine ⟨5, by decide, ?_⟩
    rw [shifted, show rows 5 = {0,1,2,3,4} by decide +kernel]
    simpa only [five, four, biUnion_insert, singleton_biUnion, union_assoc] using h

theorem solve (b : I → Fin 443) :
    ∃ k : ℕ, k ≤ 5 ∧ ∃ cap : I → ℕ,
      (∀ i ∈ tailRows k, ∀ t : Fin 443, (stripSet i t \ original b k).card ≤ cap i) ∧
        (original b k).card + ∑ i ∈ tailRows k, cap i < 443 := by
  let d : F := (b 0).val * (step 0 : F)
  have h0 : adjusted d b 0 = 0 := by
    rw [adjusted, show d = _ from rfl, mul_left_comm, reciprocal, mul_one, sub_self]
  obtain ⟨k, hk, cap, bound, total⟩ := chooseRows (adjusted d b) h0
  refine ⟨k, hk, cap, ?_, ?_⟩
  · intro i hi t
    refine le_trans ?_ (bound i hi (((t.val : F) - speed i * d) * step i))
    apply card_le_card_of_injOn (move d) _ (move_inj d).injOn
    intro x hx
    rw [mem_coe, mem_sdiff] at hx ⊢
    exact ⟨(move_strip i t x d).mp hx.1, mt (move_union b d k x).mpr hx.2⟩
  · have le : (original b k).card ≤ (shifted (adjusted d b) k).card :=
      card_le_card_of_injOn (move d) (fun x hx => (move_union b d k x).mp hx) (move_inj d).injOn
    exact (Nat.add_le_add_right le _).trans_lt total

end Grid443

theorem Conjectures.LonelyRunner.FivePrefixBoundForDistinctUndoubledStrips : (by
  classical
  exact
    let r := fun i : Fin 12 => [11,13,17,7,16,15,9,5,4,12,3,1].getD i.val 0
    let strip := fun (i : Fin 12) (s : Fin 443) =>
      Finset.univ.filter (fun x : Fin 443 => (r i * x.val + 443 - s.val) % 443 < 43)
    ∀ b : Fin 12 → Fin 443, ∃ k : ℕ, k ≤ 5 ∧
      let U := (Finset.univ.filter (fun i : Fin 12 => i.val < k)).biUnion (fun i => strip i (b i))
      let T := Finset.univ.filter (fun i : Fin 12 => k ≤ i.val)
      ∃ cap : Fin 12 → ℕ, (∀ i ∈ T, ∀ t : Fin 443, (strip i t \ U).card ≤ cap i) ∧
        U.card + ∑ i ∈ T, cap i < 443) := by
  exact Grid443.solve
