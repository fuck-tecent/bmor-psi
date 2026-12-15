import Conjectures.Goldbach.Anon16Fermat5p53.SieveBase

namespace F553Twist

set_option maxRecDepth 20000 in
set_option maxHeartbeats 150000000 in
theorem axis3181 : ∀ a : Fin 53, (a=0 ∨ a=20 ∨ a=21 ∨ a=24 ∨ a=29 ∨ a=32) → ∀ x : ZMod 3181, x ≠ 0 →
    test 60 (axis x 1042 a) → test 60 (axis x 2140 a) →
    a=0 ∨ a=21 ∨ a=32 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 150000000 in
theorem coord3181 : ∀ a : Fin 53, (a=0 ∨ a=20 ∨ a=21 ∨ a=24 ∨ a=29 ∨ a=32) → ∀ x : ZMod 3181,
    test 60 (coord x 1042 a) → test 60 (coord x 2140 a) →
    a=0 ∨ a=21 ∨ a=32 := by decide +kernel

theorem sieve3181 (a : Fin 53) :
    (a=0 ∨ a=20 ∨ a=21 ∨ a=24 ∨ a=29 ∨ a=32) → Admissible a 60 (1042 : ZMod 3181) 2140 →
    a=0 ∨ a=21 ∨ a=32 := by
  intro ha
  rintro (⟨v,hv,h1,h2⟩|⟨x,h1,h2⟩)
  · exact axis3181 a ha v hv h1 h2
  · exact coord3181 a ha x h1 h2

end F553Twist
