import Conjectures.TriangleLogSaving.Lc3.BaseLC
import Conjectures.TriangleLogSaving.Lc3.Tag

open scoped BigOperators
open Filter

namespace LC3
noncomputable section
local instance : Fact (Nat.Prime 73) := ⟨by decide⟩

abbrev shifts (M : ℕ) := (Fin (M/B M) → Bool) → Fin 73

def S (M : ℕ) (τ : shifts M) : Finset ℕ :=
  (Finset.range (H M)).filter fun x =>
    (n M x + 73 - (τ (tag M (B M) x)).val) % 73 ∈ ({1,3,5} : Finset ℕ)

lemma residue_bridge (y : ℕ) (t : Fin 73) :
    ((y + 73 - t.val) % 73 ∈ ({1,3,5} : Finset ℕ)) ↔
    ((y : ZMod 73) - (t.val : ZMod 73) ∈ ({1,3,5} : Finset (ZMod 73))) := by
  have ht : t.val ≤ y + 73 := by omega
  have he : ((y + 73 - t.val : ℕ) : ZMod 73) = (y : ZMod 73) - (t.val : ZMod 73) := by
    rw [Nat.cast_sub ht, Nat.cast_add]
    norm_num
    exact ZMod.natCast_self 73
  rw [← he]
  have hval (i : ℕ) (hi : i < 73) :
      ((y + 73 - t.val) % 73 = i) ↔ ((y + 73 - t.val : ℕ) : ZMod 73) = (i : ZMod 73) := by
    constructor
    · intro h
      simpa [ZMod.natCast_mod] using congrArg (fun a : ℕ => (a : ZMod 73)) h
    · intro h
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi] using congrArg ZMod.val h
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [hval 1 (by decide), hval 3 (by decide), hval 5 (by decide)]
  norm_num

lemma S_card (M : ℕ) (τ : shifts M) :
    (S M τ ∩ C M).card =
      ((C M).filter fun x => ((n M x : ℕ) : ZMod 73) -
            ((τ (tag M (B M) x)).val : ZMod 73) ∈ ({1,3,5} : Finset (ZMod 73))).card := by
  classical
  congr 1
  ext x
  have hsub : C M ⊆ Finset.range (H M) := by
    intro z hz
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).1
  simp only [S, Finset.mem_inter, Finset.mem_filter, ← residue_bridge]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hsub h.1,h.2⟩,h.1⟩⟩

lemma frozen_step (M : ℕ) (a k : ℝ) (ha : 0 < a) (hk : 0 < k)
    (hcount : k * (N M : ℝ)/Real.log (N M) ≤ (C M).card)
    (hN : 1 < N M)
    (hu : ∀ x ∈ C M, IsUnit ((n M x : ℕ) : ZMod 73))
    (hf : ∀ χ : DirichletCharacter ℂ 73, χ ≠ 1 → ∀ b : (Fin (M/B M) → Bool) → Bool,
      ‖∑ x ∈ C M, if b (tag M (B M) x) then χ ((n M x : ℕ) : ZMod 73) else 0‖
        ≤ (a*k/144)*(N M : ℝ)/Real.log (N M)) :
    0 < (C M).card ∧
      |(((Finset.univ : Finset (shifts M)).sup fun τ => (S M τ ∩ C M).card : ℕ) : ℝ) /
        (C M).card - 3/72| < a := by
  classical
  let d := (C M).card
  let e := (a*k/144)*(N M : ℝ)/Real.log (N M)
  have hlog : 0 < Real.log (N M) := Real.log_pos (by exact_mod_cast hN)
  have hp : 0 < k*(N M : ℝ)/Real.log (N M) := by positivity
  have hd : 0 < (d : ℝ) := hp.trans_le hcount
  have he : 0 ≤ e := by dsimp [e]; positivity
  let f : shifts M → ℕ := fun τ => (S M τ ∩ C M).card
  let z : shifts M := fun _ => 0
  have hb (τ : shifts M) := shifted_bounds (C M) (fun x => (n M x : ZMod 73))
      (tag M (B M)) e he hu hf (fun t => ((τ t).val : ZMod 73))
  have hup (τ : shifts M) : (f τ : ℝ) ≤ 3*(d : ℝ)/72 + 72*e := by
    rw [show f τ = _ from S_card M τ]
    exact (hb τ).1
  have hlo : 3*(d : ℝ)/72 - 72*e ≤ (f z : ℝ) := by
    rw [show f z = _ from S_card M z]
    have h := (hb z).2
    simpa [z] using h
  let u := (Finset.univ : Finset (shifts M)).sup f
  have hlow : 3*(d : ℝ)/72 - 72*e ≤ (u : ℝ) := by
    exact hlo.trans (by exact_mod_cast (Finset.le_sup (f := f) (Finset.mem_univ z)))
  have hupp : (u : ℝ) ≤ 3*(d : ℝ)/72 + 72*e := by
    obtain ⟨τ, _, ht⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (shifts M)))
      (f := f) ⟨z, Finset.mem_univ _⟩
    rw [show u = f τ from ht]
    exact hup τ
  have he' : 72*e ≤ (a/2)*(d : ℝ) := by
    calc
      72*e = (a/2)*(k*(N M : ℝ)/Real.log (N M)) := by dsimp [e]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcount (by positivity)
  refine ⟨by exact_mod_cast hd, abs_lt.mpr ⟨?_, ?_⟩⟩
  · change -a < (u : ℝ)/(d : ℝ) - 3/72
    have h : (3/72 - a/2)*(d : ℝ) ≤ (u : ℝ) := by linarith
    have hh := (le_div_iff₀ hd).mpr h
    linarith
  · change (u : ℝ)/(d : ℝ) - 3/72 < a
    have h : (u : ℝ) ≤ (3/72 + a/2)*(d : ℝ) := by linarith
    have hh := (div_le_iff₀ hd).mpr h
    linarith
end
end LC3

