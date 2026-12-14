import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Pack
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Base

-- Adapted from Conjectures.LonelyRunner.ThreeAnchorShiftCertificate.
open TF
noncomputable section
namespace LR

def fee (f : ℕ → ℕ) (a : ℕ) := taMinWin (fun k => f (Nat.mod (k*a) 401))

variable {f : ℕ → ℕ} {U : Finset (ZMod 401)}
private lemma countImage (hf : ∀ x : ℕ, f x = if (x:ZMod 401) ∈ U then 1 else 0)
    (n : ℕ) (e : ℕ → ℕ) (g : ZMod 401 → ℕ)
    (V : Finset (ZMod 401)) (hv : ∀ x, x ∈ V ↔ g x < n)
    (hg : ∀ r, r < n → g (e r) = r) (he : ∀ x, (e (g x) : ZMod 401) = x) :
    (∑ r ∈ Finset.range n, f (e r)) = (U ∩ V).card := by
  simp only [hf, Finset.sum_boole, Nat.cast_id]
  refine Finset.card_bij' (fun r _ => (e r : ZMod 401)) (fun x _ => g x) ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨hr, hu⟩ := Finset.mem_filter.mp hr
    have ht := Finset.mem_range.mp hr
    exact Finset.mem_inter.mpr ⟨hu, (hv _).mpr ((hg r ht).trans_lt ht)⟩
  · intro x hx
    obtain ⟨hu, hx⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((hv x).mp hx), ?_⟩
    rw [he]
    exact hu
  · intro r hr
    exact hg r (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
  · intro x _
    exact he x

lemma mem_card (hf : ∀ x : ℕ, f x = if (x:ZMod 401) ∈ U then 1 else 0) :
    (∑ x ∈ Finset.range 401, f x) = U.card := by
  simpa only [Finset.inter_univ] using countImage hf 401 (fun x => x) ZMod.val Finset.univ
    (fun x => iff_of_true (Finset.mem_univ x) x.val_lt)
    (fun _ hx => ZMod.val_natCast_of_lt hx) (fun x => ZMod.natCast_zmod_val x)

lemma min_card (hf : ∀ x : ℕ, f x = if (x:ZMod 401) ∈ U then 1 else 0)
    (a : ZMod 401) (inv : ℕ) (hi : a*(inv:ZMod 401)=1) :
    fee f inv = lo (fun h => (U ∩ arc a h).card) := by
  let g := fun k => f (Nat.mod (k*inv) 401)
  let F := fun h => (U ∩ arc a h).card
  have hm (x : ℕ) : Nat.mod x 401 = (x : ZMod 401).val := (ZMod.val_natCast 401 x).symm
  have hw (k : ℕ) : taWin g k = F k := by
    refine countImage hf 41 (fun r => Nat.mod ((k+r)*inv) 401)
      (fun x => (a * x - k).val) _ ?_ ?_ ?_
    · intro x
      simp only [arc, Finset.mem_filter, Finset.mem_univ, true_and]
    · intro r hr
      rw [hm, ZMod.natCast_zmod_val, Nat.cast_mul, Nat.cast_add,
        mul_left_comm, hi, mul_one, add_sub_cancel_left]
      exact ZMod.val_natCast_of_lt (hr.trans (by decide))
    · intro x
      rw [hm, ZMod.natCast_zmod_val, Nat.cast_mul, Nat.cast_add,
        ZMod.natCast_zmod_val, add_sub_cancel, mul_right_comm, hi, one_mul]
  change taMinWin g = lo F
  apply le_antisymm
  · apply Finset.le_inf'
    intro x _
    exact (Finset.inf'_le (taWin g) (Finset.mem_range.mpr x.val_lt)).trans_eq
      ((hw x.val).trans (congrArg F (ZMod.natCast_zmod_val x)))
  · apply Finset.le_inf'
    intro k _
    exact (Finset.inf'_le F (Finset.mem_univ (k:ZMod 401))).trans_eq (hw k).symm

end LR
