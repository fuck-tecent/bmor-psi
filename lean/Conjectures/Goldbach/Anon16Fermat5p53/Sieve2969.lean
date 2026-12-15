import Conjectures.Goldbach.Anon16Fermat5p53.SieveBase

namespace F553Twist

set_option maxRecDepth 20000 in
set_option maxHeartbeats 150000000 in
theorem axis2969 : ∀ a : Fin 53, (a=0 ∨ a=5 ∨ a=12 ∨ a=19 ∨ a=20 ∨ a=21 ∨ a=24 ∨ a=28 ∨ a=29 ∨ a=32 ∨ a=34 ∨ a=41 ∨ a=48) → ∀ x : ZMod 2969, x ≠ 0 →
    test 56 (axis x 55 a) → test 56 (axis x 2915 a) →
    a=0 ∨ a=20 ∨ a=21 ∨ a=24 ∨ a=29 ∨ a=32 := by
  intro a ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 150000000 in
theorem coord2969 : ∀ a : Fin 53, (a=0 ∨ a=5 ∨ a=12 ∨ a=19 ∨ a=20 ∨ a=21 ∨ a=24 ∨ a=28 ∨ a=29 ∨ a=32 ∨ a=34 ∨ a=41 ∨ a=48) → ∀ x : ZMod 2969,
    test 56 (coord x 55 a) → test 56 (coord x 2915 a) →
    a=0 ∨ a=20 ∨ a=21 ∨ a=24 ∨ a=29 ∨ a=32 := by decide +kernel

theorem sieve2969 (a : Fin 53) :
    (a=0 ∨ a=5 ∨ a=12 ∨ a=19 ∨ a=20 ∨ a=21 ∨ a=24 ∨ a=28 ∨ a=29 ∨ a=32 ∨ a=34 ∨ a=41 ∨ a=48) → Admissible a 56 (55 : ZMod 2969) 2915 →
    a=0 ∨ a=20 ∨ a=21 ∨ a=24 ∨ a=29 ∨ a=32 := by
  intro ha
  rintro (⟨v,hv,h1,h2⟩|⟨x,h1,h2⟩)
  · exact axis2969 a ha v hv h1 h2
  · exact coord2969 a ha x h1 h2

end F553Twist
