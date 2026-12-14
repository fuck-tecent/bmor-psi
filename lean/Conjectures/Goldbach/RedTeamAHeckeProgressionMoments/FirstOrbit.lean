import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.Eichler

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.Modular.ES.PZ.IdentB1Core
section
section
namespace RamanujanPetersson
set_option maxHeartbeats 1000000 in
theorem pzFun_B1_core (a b c d : ℤ) :
    pzFunH ⟨Int.sign ((1) * c), Int.sign ((1) * d), (-Int.sign ((1) * a + (-1) * c)),
        (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a),
        Int.sign ((1) * b + (1) * c + (-1) * d), Int.sign ((1) * b + (1) * c),
        (-Int.sign ((1) * a + (-1) * c + (-1) * d)), (-Int.sign ((1) * b)),
        Int.sign ((1) * a + (1) * b + (-1) * d)⟩ +
        pzFunH ⟨(-Int.sign ((1) * d)), Int.sign ((1) * c), Int.sign ((1) * b + (-1) * d),
        (-Int.sign ((1) * a + (-1) * c)), (-Int.sign ((1) * b)),
        Int.sign ((1) * a + (-1) * c + (-1) * d), Int.sign ((1) * a + (-1) * d),
        Int.sign ((1) * b + (1) * c + (-1) * d), (-Int.sign ((1) * a)),
        Int.sign ((1) * a + (-1) * b + (-1) * c)⟩
      = pzFunH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
          Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
          Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
          (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ +
          pzFunH ⟨(-Int.sign ((1) * b)), Int.sign ((1) * a), (-Int.sign ((1) * d)),
          Int.sign ((1) * c), (-Int.sign ((1) * b + (-1) * d)), (-Int.sign ((1) * b + (1) * c)),
          Int.sign ((1) * a + (-1) * b + (-1) * c), Int.sign ((1) * a + (-1) * d),
          (-Int.sign ((1) * a + (-1) * c)), (-Int.sign ((1) * b + (1) * c + (-1) * d))⟩ := by
  rcases lt_trichotomy (((1) * c : ℤ)) 0 with h0 | h0 | h0
  <;> rcases lt_trichotomy (((1) * d : ℤ)) 0 with h1 | h1 | h1
  <;> rcases lt_trichotomy (((1) * a + (-1) * c : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy (((1) * b + (-1) * d : ℤ)) 0 with h3 | h3 | h3
  <;> rcases lt_trichotomy (((1) * a : ℤ)) 0 with h4 | h4 | h4
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * c + (-1) * d : ℤ)) 0 with h5 | h5 | h5
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * c : ℤ)) 0 with h6 | h6 | h6
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * c + (-1) * d : ℤ)) 0 with h7 | h7 | h7
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b : ℤ)) 0 with h8 | h8 | h8
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * d : ℤ)) 0 with h9 | h9 | h9
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * d : ℤ)) 0 with h10 | h10 | h10
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * b + (-1) * c : ℤ)) 0 with h11 | h11 | h11
  <;> (try (exfalso; omega))
  <;> (simp (disch := assumption) only [sgn_pos, sgn_neg, sgn_zero, neg_neg]; decide +kernel)
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.PZ.IdentB1
section
section
namespace RamanujanPetersson
theorem pzFun_B1_main (N : Mat2) :
    pzHat pzFun (matUinv * N) + pzHat pzFun (matUinv * N * matSinv)
      = pzHat pzFun (N) + pzHat pzFun (N * matSinv) := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℤ, N = !![a, b; c, d] := ⟨_, _, _, _, mat_mk N⟩
  have e0 : (matUinv * !![a, b; c, d] * matSinv : Mat2) =
      !![(-1) * d, (1) * c; (1) * b + (-1) * d, (-1) * a + (1) * c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matUinv, matSinv, matU, matS, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have e1 : (matUinv * !![a, b; c, d] : Mat2) =
      !![(1) * c, (1) * d; (-1) * a + (1) * c, (-1) * b + (1) * d] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matUinv, matU, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
  have e2 : (!![a, b; c, d] * matSinv : Mat2) = !![(-1) * b, (1) * a; (-1) * d, (1) * c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matSinv, matS, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
  have e3 : (!![a, b; c, d] : Mat2) = !![(1) * a, (1) * b; (1) * c, (1) * d] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp []
  rw [e0, e1, e2, e3]
  simp only [pzHat_pzFun_mk]
  have s0 : sgOf ((-1) * d) ((1) * c) ((1) * b + (-1) * d) ((-1) * a + (1) * c) =
      ⟨(-Int.sign ((1) * d)), Int.sign ((1) * c), Int.sign ((1) * b + (-1) * d),
      (-Int.sign ((1) * a + (-1) * c)), (-Int.sign ((1) * b)),
      Int.sign ((1) * a + (-1) * c + (-1) * d), Int.sign ((1) * a + (-1) * d),
      Int.sign ((1) * b + (1) * c + (-1) * d), (-Int.sign ((1) * a)),
      Int.sign ((1) * a + (-1) * b + (-1) * c)⟩ := by
    unfold sgOf
    congr 1 <;> first | (rw [← Int.sign_neg]; congr 1; ring) | (congr 1; ring)
  have s1 : sgOf ((1) * c) ((1) * d) ((-1) * a + (1) * c) ((-1) * b + (1) * d) =
      ⟨Int.sign ((1) * c), Int.sign ((1) * d), (-Int.sign ((1) * a + (-1) * c)),
      (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a),
      Int.sign ((1) * b + (1) * c + (-1) * d), Int.sign ((1) * b + (1) * c),
      (-Int.sign ((1) * a + (-1) * c + (-1) * d)), (-Int.sign ((1) * b)),
      Int.sign ((1) * a + (1) * b + (-1) * d)⟩ := by
    unfold sgOf
    congr 1 <;> first | (rw [← Int.sign_neg]; congr 1; ring) | (congr 1; ring)
  have s2 : sgOf ((-1) * b) ((1) * a) ((-1) * d) ((1) * c) =
      ⟨(-Int.sign ((1) * b)), Int.sign ((1) * a), (-Int.sign ((1) * d)), Int.sign ((1) * c),
      (-Int.sign ((1) * b + (-1) * d)), (-Int.sign ((1) * b + (1) * c)),
      Int.sign ((1) * a + (-1) * b + (-1) * c), Int.sign ((1) * a + (-1) * d),
      (-Int.sign ((1) * a + (-1) * c)), (-Int.sign ((1) * b + (1) * c + (-1) * d))⟩ := by
    unfold sgOf
    congr 1 <;> first | (rw [← Int.sign_neg]; congr 1; ring) | (congr 1; ring)
  have s3 : sgOf ((1) * a) ((1) * b) ((1) * c) ((1) * d) =
      ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
      Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
      Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
      (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ := by
    unfold sgOf
    congr 1 <;> first | (rw [← Int.sign_neg]; congr 1; ring) | (congr 1; ring)
  rw [s0, s1, s2, s3]
  exact pzFun_B1_core a b c d
end RamanujanPetersson
end
end
