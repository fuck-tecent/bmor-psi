import Conjectures.Cuts.Refute51eec2649f327c4f80382f95.LucchiniResearchG0CrownWarp

-- 来源 https://github.com/porarrirr/lucchini-20-49 ，Apache-2.0，许可随交付附带。
namespace Lucchini.G0CrownWarp

open G0RowWarp G0CertificateLanes

set_option maxHeartbeats 0 in
private theorem program_spec (m : Fin 26) :
    ∀ i : Fin 256, valid (program m) i.val = true ∧
      input (program m) i.val = (G0Moves.move m (i.val,0)).1 := by
  fin_cases m <;> decide +kernel

def shift (m : Fin 26) (w : Nat) : Nat := warp (program m) w

theorem field_shift (m : Fin 26) (w : Nat) (p : Nat × Nat) (hp : p.1 < 256) :
    field 35 (shift m w) p.1 = field 35 w (G0Moves.move m p).1 := by
  obtain ⟨hv,he⟩ := program_spec m ⟨p.1,hp⟩
  rw [shift, field_warp _ _ _ hv, he]
  rfl

end Lucchini.G0CrownWarp
