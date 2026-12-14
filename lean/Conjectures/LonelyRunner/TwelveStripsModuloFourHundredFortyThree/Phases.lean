import Conjectures.LonelyRunner.TwelveStripsModuloFourHundredFortyThree.Verifier
import Conjectures.LonelyRunner.TwelveStripsModuloFourHundredFortyThree.Bits

namespace Strip443

theorem mask_covers (a : ℕ) (m : Vec) (hm : maskOK a m = true) (s : ZMod 443) :
    Nat.testBit (m (block s.val)) (16 * ((a : ZMod 443) * s).val + 15) = true := by
  have hv : ((a : ZMod 443) * s).val = (a * s.val) % 443 := by
    rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hv]
  exact List.all_eq_true.mp hm s.val (List.mem_range.mpr s.val_lt)

theorem phase_bit (a m n : Vec) (e : Fin 12) (hm : maskOK (a e) m = true)
    (hn : maskOK (a 11) n = true) (s : Fin 12 → ZMod 443) (hs : s 0 = 0)
    (i : Fin 12) :
    Nat.testBit (maskAt m n e (block (s e).val) (block (s 11).val) i)
      (16 * ((a i : ZMod 443) * s i).val + 15) = true := by
  unfold maskAt
  split
  · subst i
    rw [hs, mul_zero, ZMod.val_zero]
    decide
  split
  · subst i
    exact mask_covers _ _ hm _
  split
  · subst i
    exact mask_covers _ _ hn _
  exact full_bit _ (ZMod.val_lt _)

theorem extract_witness {k m n : Vec} {e r t : Fin 12} {z : Witness}
    (h : witnessOK k m n e r t z = true) :
    good z.1 = true ∧ (∑ i, z.2 i) < z.1 % 65535 ∧
      ∀ i, check z.1 (k i) (maskAt m n e r t i) (z.2 i) = true := by
  simp only [witnessOK, Bool.and_eq_true, decide_eq_true_eq,
    ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange] at h
  exact ⟨h.1.1, h.1.2, fun i => List.all_eq_true.mp h.2 i (by simp)⟩

theorem translate (v : Fin 12 → ZMod 443) (hv : v 0 = 1)
    (h : ∀ s : Fin 12 → ZMod 443, s 0 = 0 →
      ∃ x : ZMod 443, ∀ i, 43 ≤ (v i * x - s i).val) :
    ∀ s : Fin 12 → ZMod 443, ∃ x : ZMod 443, ∀ i, 43 ≤ (v i * x - s i).val := by
  intro s
  obtain ⟨x, hx⟩ := h (fun i => s i - v i * s 0) (by simp [hv])
  refine ⟨x + s 0, fun i => ?_⟩
  rw [show v i * (x + s 0) - s i = v i * x - (s i - v i * s 0) by ring]
  exact hx i

end Strip443
