import Conjectures.PlanarJacobian.DegreeWindowReduction.RightCornerRow
import Conjectures.PlanarJacobian.DegreeWindowReduction.TotalFaceShift

noncomputable section
namespace DegreeWindow
open LaurentAudit MvPolynomial
variable {k : Type*} [Field k] {P : Plane k} {u v : ℕ}

def translateY (a : k) : Fin 2 → Plane k := ![X 0, X 1 + C a]

theorem translateY_mutual (a : k) : Mutual (translateY a) (translateY (-a)) := by
  constructor <;> funext i <;> fin_cases i <;> simp [translateY]

/-- The substitution in the polynomial plane agrees with the zero-slope
    specialization of the Laurent shift, coefficient by coefficient. -/
theorem translateY_shift (a : k) (P : Plane k) :
    Shift 0 a (embed P) (embed (bind₁ (translateY a) P)) := by
  rw [embed_shift_y a 0 (translateY a) rfl (by simp [translateY]), Nat.cast_zero, neg_zero]
  exact shiftMap_spec a (embed P)

theorem Box.translate (p : Box P u v) (a : k) : Box (bind₁ (translateY a) P) u v := by
  obtain ⟨bound,corner⟩ := box_iff_embed.mp p
  have s := translateY_shift a P
  apply box_iff_embed.mpr
  constructor
  · intro i j he
    obtain ⟨n,hj,hn⟩ := s.source he
    simp only [zero_mul, add_zero] at hn
    have h := bound _ _ hn
    exact ⟨h.1, hj.trans h.2⟩
  · have h := s.high (w := -(u:ℤ)) (j := v) (by simpa using corner) (by
      intro n hn
      simp only [zero_mul, zero_sub, neg_neg] at hn
      exact (bound _ _ hn).2)
    simp only [zero_mul, zero_sub, neg_neg] at h
    exact h.symm ▸ corner

theorem translateY_vertical {a : k}
    (large : u < (topRow 1 0 u (embed P)).rootMultiplicity a) :
    ∀ e ∈ (bind₁ (translateY a) P).support, e 0 = u → e 0 < e 1 := by
  intro e he hu
  have mem : ((e 0:ℤ), e 1) ∈ (embed (bind₁ (translateY a) P)).coeff.support := by
    rw [support_embed_eq]
    exact Finset.mem_image_of_mem includeExp he
  obtain ⟨p,hp,_,low⟩ := (translateY_shift a P).order mem
  have eq : p = topRow 1 0 u (embed P) := by
    ext j
    rw [column_coeff]
    simpa [hu] using (hp j).symm
  rw [eq] at low
  omega

end DegreeWindow
