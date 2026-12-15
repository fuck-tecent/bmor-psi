import Conjectures.Goldbach.Anon16Fermat5p53.SieveBase

namespace F553Twist

set_option maxRecDepth 20000 in
set_option maxHeartbeats 150000000 in
theorem axis1061 : ∀ a : Fin 53, ∀ x : ZMod 1061, x ≠ 0 →
    test 20 (axis x 460 a) → test 20 (axis x 602 a) →
    a=0 ∨ a=5 ∨ a=12 ∨ a=19 ∨ a=20 ∨ a=21 ∨ a=24 ∨ a=28 ∨ a=29 ∨ a=32 ∨ a=34 ∨ a=41 ∨ a=48 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 150000000 in
theorem coord1061 : ∀ a : Fin 53, ∀ x : ZMod 1061,
    test 20 (coord x 460 a) → test 20 (coord x 602 a) →
    a=0 ∨ a=5 ∨ a=12 ∨ a=19 ∨ a=20 ∨ a=21 ∨ a=24 ∨ a=28 ∨ a=29 ∨ a=32 ∨ a=34 ∨ a=41 ∨ a=48 := by decide +kernel

theorem sieve1061 (a : Fin 53) :
    Admissible a 20 (460 : ZMod 1061) 602 →
    a=0 ∨ a=5 ∨ a=12 ∨ a=19 ∨ a=20 ∨ a=21 ∨ a=24 ∨ a=28 ∨ a=29 ∨ a=32 ∨ a=34 ∨ a=41 ∨ a=48 := by
  rintro (⟨v,hv,h1,h2⟩|⟨x,h1,h2⟩)
  · exact axis1061 a v hv h1 h2
  · exact coord1061 a x h1 h2

end F553Twist
