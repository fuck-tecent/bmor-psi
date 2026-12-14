import Conjectures.LonelyRunner.TwelveStripsModuloFourHundredFortyThree.Phases
import Conjectures.LonelyRunner.TwelveStripsModuloFourHundredFortyThree.Conv
import Conjectures.LonelyRunner.TwelveStripsModuloFourHundredFortyThree.Cover

namespace Strip443

theorem checked_sum {w a mask c i : ℕ} (hg : good w = true)
    (hc : check w (kernel a) mask c = true)
    (hi : i < 443) (hm : Nat.testBit mask (16*i+15) = true) :
    (∑ j ∈ Finset.range 43, dig w ((i + a*j) % 443)) ≤ c := by
  obtain ⟨hw, hd⟩ := good_digits hg
  rw [← conv_eq w a i hw hd hi]
  apply check_bound hc hi hm
  rw [conv_eq w a i hw hd hi]
  calc
    _ ≤ ∑ _j ∈ Finset.range 43, (512 : ℕ) :=
      Finset.sum_le_sum fun _ _ => (hd _ (Nat.mod_lt _ (by decide))).le
    _ < 32768 := by norm_num

/-
Translate so that the strip of slope one starts at zero. The other
two chosen phases determine a cell of a twelve by twelve grid.
For each cell a single set of weights works simultaneously for every
phase in the cell and every choice of the nine unrestricted phases.
-/
theorem certified (v : Fin 12 → ZMod 443) (a k m n : Vec) (e : Fin 12)
    (hv : v 0 = 1) (ha : ∀ i, (a i : ZMod 443) * v i = 1)
    (hk : ∀ i, k i = kernel (a i))
    (hm : maskOK (a e) m = true ∧ maskOK (a 11) n = true)
    (hr : ∀ r, validRow k m n e r) :
    ∀ s : Fin 12 → ZMod 443, ∃ x : ZMod 443, ∀ i, 43 ≤ (v i * x - s i).val := by
  apply translate v hv
  intro s hs
  obtain ⟨z, hz⟩ := hr (block (s e).val) (block (s 11).val)
  obtain ⟨hg, htotal, hc⟩ := extract_witness hz
  apply avoid_of_bounds v s z.1 (good_digits hg).1 a z.2 ha htotal
  intro i
  have h := hc i
  rw [hk i] at h
  exact checked_sum hg h (ZMod.val_lt _) (phase_bit a m n e hm.1 hm.2 s hs i)

end Strip443
