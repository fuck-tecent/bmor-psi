import Conjectures.Goldbach.Anon16Fermat5p53.SieveBase

namespace F553Twist

set_option maxRecDepth 20000 in
set_option maxHeartbeats 150000000 in
theorem axis6679 : ∀ a : Fin 53, (a=0 ∨ a=21 ∨ a=32) → ∀ x : ZMod 6679, x ≠ 0 →
    test 126 (axis x 1100 a) → test 126 (axis x 5580 a) →
    a=0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 150000000 in
theorem coord6679 : ∀ a : Fin 53, (a=0 ∨ a=21 ∨ a=32) → ∀ x : ZMod 6679,
    test 126 (coord x 1100 a) → test 126 (coord x 5580 a) →
    a=0 := by decide +kernel

theorem sieve6679 (a : Fin 53) :
    (a=0 ∨ a=21 ∨ a=32) → Admissible a 126 (1100 : ZMod 6679) 5580 →
    a=0 := by
  intro ha
  rintro (⟨v,hv,h1,h2⟩|⟨x,h1,h2⟩)
  · exact axis6679 a ha v hv h1 h2
  · exact coord6679 a ha x h1 h2

end F553Twist
