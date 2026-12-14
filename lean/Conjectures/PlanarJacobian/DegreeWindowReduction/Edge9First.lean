import Conjectures.PlanarJacobian.DegreeWindowReduction.Edge9Face
import Conjectures.PlanarJacobian.DegreeWindowReduction.Shift9

noncomputable section
namespace DegreeWindow
open LaurentAudit Polynomial
variable {k : Type*} [Field k] {F G : L k} {α β : k} {P Q : Plane k}

theorem Shift.stable_at {N i : ℤ} {j : ℕ} (s : Shift N β F G)
    (h : ∀ m : ℕ, (i+N*((m:ℤ)-j),m) ∈ F.coeff.support → m ≤ j) :
    G.coeff (i,j) = F.coeff (i,j) := by
  by_cases hz : F.coeff (i,j) = 0
  · rw [hz]
    by_contra nz
    obtain ⟨m,hm,he⟩ := s.source (Finsupp.mem_support_iff.mpr nz)
    obtain rfl := le_antisymm hm (h _ he)
    simp [Finsupp.mem_support_iff,hz] at he
  let w := N*(j:ℤ)-i
  have eq : N*(j:ℤ)-w = i := by unfold w; ring
  rw [← eq] at hz ⊢
  apply s.high hz
  intro m he
  apply h
  rw [show i+N*((m:ℤ)-j) = N*(m:ℤ)-w by unfold w; ring]
  exact he

theorem BeforeThree.of_square_or_cube {d : ℕ} {a : k}
    (s : Shift 2 β F G) (ha : a ≠ 0)
    (face : RowAt (-1) 3 F (3*d) (C a * edgeFactor9 α ^ d))
    (low : capped 1 (-3) 0 G) : BeforeThree G d α := by
  constructor
  · rintro ⟨i,j⟩ he
    obtain ⟨m,hm,h⟩ := s.source he
    have l := low _ he
    have u := face.cap _ h
    dsimp only [wt] at l u ⊢
    omega
  · refine ⟨a,ha,?_⟩
    have line := line_iff_topRow.mpr face.row
    rw [edgeFactor9, mul_pow, ← pow_mul, ← mul_assoc] at line
    intro j
    rw [← line, Nat.cast_mul, Nat.cast_ofNat]
    apply s.stable_at
    intro m he
    have := face.cap _ he
    dsimp only [wt] at this
    omega

/-- The hypotheses concern only P. The lower inequality is measured after
    the order-two shift and the upper row before either shift. -/
structure Edge9First (P : Plane k) : Prop where
  upper : ∀ e ∈ P.support, 3 * e 0 ≤ e 1 + 6
  large : ∃ α : k, α ≠ 0 ∧ 16 ≤ (topRow (-1) 3 6 (rotated P)).rootMultiplicity α
  lower : ∃ β : k, capped 1 (-3) 0 (shiftMap 2 β (rotated P))

theorem Standard.edge9 [CharZero k] (s : Standard P Q 9 27)
    (p : Edge9First P) : Edge9 P Q := by
  obtain ⟨α,ha,big⟩ := p.large
  obtain ⟨hit,a,na,hp⟩ := s.square9 p.upper ha big
  obtain ⟨b,nb,hq⟩ := s.cube9 p.upper hit na hp
  obtain ⟨β,low⟩ := p.lower
  have sp := shiftMap_spec (N := 2) β (rotated P)
  have sq := shiftMap_spec (N := 2) β (rotated Q)
  have top : (shiftMap 2 β (rotated P)).coeff (54,18) ≠ 0 := by
    rw [sp.stable_at]
    · rw [← Finsupp.mem_support_iff, rotated_support]
      obtain ⟨e,he,x,y⟩ := s.leftTop
      exact Finset.mem_image.mpr ⟨e,he,by simp [x,y]⟩
    · intro m h
      exact rotated_height9 (P := P) (n := 18) (fun e he => (s.left e he).1) _ h
  obtain ⟨c,_,jac⟩ := rotated_bracket (P := P) (Q := Q) s.jacobian
  have h : LaurentAudit.jac (shiftMap 2 β (rotated P)) (shiftMap 2 β (rotated Q)) =
      AddMonoidAlgebra.single (0,0) c := by rw [shiftMap_jac,jac,shiftMap_constant]
  have low' := right_zero (i := 54) (j := 18) (by decide) (by decide) low
    (by decide) top (by decide) h
  exact ⟨β,α,ha,BeforeThree.of_square_or_cube (d := 2) sp na hp low,
    BeforeThree.of_square_or_cube (d := 3) sq nb hq low'⟩

end DegreeWindow
