import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.Eichler

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.Modular.ES.PZ.IdentB2Core
section
section
namespace RamanujanPetersson
private theorem SecondpzFunHneg (u v w x y z r s p q : ℤ) :
    pzFunH ⟨-u, -v, -w, -x, -y, -z, -r, -s, -p, -q⟩ = pzFunH ⟨u, v, w, x, y, z, r, s, p, q⟩ := by
  simp only [pzFunH, Sg.neg, neg_neg]
  exact add_comm _ _
private def SecondFormula (a b c d : ℤ) : Prop :=
    pzFunH ⟨Int.sign ((1) * c), Int.sign ((1) * d), (-Int.sign ((1) * a)), (-Int.sign ((1) * b)),
        Int.sign ((1) * a + (1) * c), Int.sign ((1) * b + (1) * c),
        Int.sign ((1) * b + (1) * c + (1) * d), (-Int.sign ((1) * a + (-1) * d)),
        (-Int.sign ((1) * b + (1) * d)), Int.sign ((1) * a + (1) * b + (1) * c)⟩ +
        pzFunH ⟨(-Int.sign ((1) * d)), Int.sign ((1) * c + (1) * d), Int.sign ((1) * b),
        (-Int.sign ((1) * a + (1) * b)), (-Int.sign ((1) * b + (1) * d)),
        Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * a + (1) * b + (1) * c),
        Int.sign ((1) * b + (1) * c + (1) * d),
        (-Int.sign ((1) * a + (1) * b + (1) * c + (1) * d)), Int.sign ((1) * a + (-1) * d)⟩
        + pzFunH ⟨(-Int.sign ((1) * c + (1) * d)), Int.sign ((1) * c),
            Int.sign ((1) * a + (1) * b), (-Int.sign ((1) * a)),
            (-Int.sign ((1) * a + (1) * b + (1) * c + (1) * d)),
            Int.sign ((1) * a + (-1) * c + (-1) * d), Int.sign ((1) * a + (-1) * d),
            Int.sign ((1) * a + (1) * b + (1) * c), (-Int.sign ((1) * a + (1) * c)),
            (-Int.sign ((1) * b + (1) * c + (1) * d))⟩
      = pzFunH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
          Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
          Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
          (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ +
          pzFunH ⟨(-Int.sign ((1) * b)), Int.sign ((1) * a + (1) * b), (-Int.sign ((1) * d)),
          Int.sign ((1) * c + (1) * d), (-Int.sign ((1) * b + (-1) * d)),
          (-Int.sign ((1) * b + (1) * c + (1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d),
          Int.sign ((1) * a + (1) * b + (-1) * d),
          (-Int.sign ((1) * a + (1) * b + (-1) * c + (-1) * d)), (-Int.sign ((1) * b + (1) * c))⟩ +
          pzFunH ⟨(-Int.sign ((1) * a + (1) * b)), Int.sign ((1) * a),
          (-Int.sign ((1) * c + (1) * d)), Int.sign ((1) * c),
          (-Int.sign ((1) * a + (1) * b + (-1) * c + (-1) * d)),
          (-Int.sign ((1) * a + (1) * b + (1) * c)), (-Int.sign ((1) * b + (1) * c)),
          Int.sign ((1) * a + (-1) * c + (-1) * d), (-Int.sign ((1) * a + (-1) * c)),
          (-Int.sign ((1) * a + (1) * b + (-1) * d))⟩
private theorem SecondReverse (a b c d : ℤ) (h : SecondFormula (-a) (-b) (-c) (-d)) : SecondFormula a b c d := by
  unfold SecondFormula at *
  simpa only [mul_neg, ← neg_add, Int.sign_neg, SecondpzFunHneg] using h
set_option maxHeartbeats 10000000 in
private theorem SecondSectorNN (a b c d : ℤ) (h0 : (1 : ℤ) * c < 0) (h1 : (1 : ℤ) * d < 0) :
    SecondFormula a b c d := by
  unfold SecondFormula
  rcases lt_trichotomy (((1) * a : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy (((1) * b : ℤ)) 0 with h3 | h3 | h3
  <;> rcases lt_trichotomy (((1) * a + (1) * c : ℤ)) 0 with h4 | h4 | h4
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * c : ℤ)) 0 with h5 | h5 | h5
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * c + (1) * d : ℤ)) 0 with h6 | h6 | h6
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * d : ℤ)) 0 with h7 | h7 | h7
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * d : ℤ)) 0 with h8 | h8 | h8
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (1) * c : ℤ)) 0 with h9 | h9 | h9
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * c + (1) * d : ℤ)) 0 with h10 | h10 | h10
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b : ℤ)) 0 with h11 | h11 | h11
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * d : ℤ)) 0 with h12 | h12 | h12
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (1) * c + (1) * d : ℤ)) 0 with h13 | h13 | h13
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * c + (-1) * d : ℤ)) 0 with h14 | h14 | h14
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * c : ℤ)) 0 with h15 | h15 | h15
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (-1) * d : ℤ)) 0 with h16 | h16 | h16
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * c + (-1) * d : ℤ)) 0 with h17 | h17 | h17
  <;> (try (exfalso; omega))
  <;> (simp (disch := assumption) only [sgn_pos, sgn_neg, sgn_zero, neg_neg]; decide +kernel)
set_option maxHeartbeats 10000000 in
private theorem SecondSectorNZ (a b c d : ℤ) (h0 : (1 : ℤ) * c < 0) (h1 : (1 : ℤ) * d = 0) :
    SecondFormula a b c d := by
  unfold SecondFormula
  rcases lt_trichotomy (((1) * a : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy (((1) * b : ℤ)) 0 with h3 | h3 | h3
  <;> rcases lt_trichotomy (((1) * a + (1) * c : ℤ)) 0 with h4 | h4 | h4
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * c : ℤ)) 0 with h5 | h5 | h5
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * c + (1) * d : ℤ)) 0 with h6 | h6 | h6
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * d : ℤ)) 0 with h7 | h7 | h7
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * d : ℤ)) 0 with h8 | h8 | h8
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (1) * c : ℤ)) 0 with h9 | h9 | h9
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * c + (1) * d : ℤ)) 0 with h10 | h10 | h10
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b : ℤ)) 0 with h11 | h11 | h11
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * d : ℤ)) 0 with h12 | h12 | h12
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (1) * c + (1) * d : ℤ)) 0 with h13 | h13 | h13
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * c + (-1) * d : ℤ)) 0 with h14 | h14 | h14
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * c : ℤ)) 0 with h15 | h15 | h15
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (-1) * d : ℤ)) 0 with h16 | h16 | h16
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * c + (-1) * d : ℤ)) 0 with h17 | h17 | h17
  <;> (try (exfalso; omega))
  <;> (simp (disch := assumption) only [sgn_pos, sgn_neg, sgn_zero, neg_neg]; decide +kernel)
set_option maxHeartbeats 10000000 in
private theorem SecondSectorNP (a b c d : ℤ) (h0 : (1 : ℤ) * c < 0) (h1 : 0 < (1 : ℤ) * d) :
    SecondFormula a b c d := by
  unfold SecondFormula
  rcases lt_trichotomy (((1) * a : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy (((1) * b : ℤ)) 0 with h3 | h3 | h3
  <;> rcases lt_trichotomy (((1) * a + (1) * c : ℤ)) 0 with h4 | h4 | h4
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * c : ℤ)) 0 with h5 | h5 | h5
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * c + (1) * d : ℤ)) 0 with h6 | h6 | h6
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * d : ℤ)) 0 with h7 | h7 | h7
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * d : ℤ)) 0 with h8 | h8 | h8
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (1) * c : ℤ)) 0 with h9 | h9 | h9
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * c + (1) * d : ℤ)) 0 with h10 | h10 | h10
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b : ℤ)) 0 with h11 | h11 | h11
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * d : ℤ)) 0 with h12 | h12 | h12
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (1) * c + (1) * d : ℤ)) 0 with h13 | h13 | h13
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * c + (-1) * d : ℤ)) 0 with h14 | h14 | h14
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * c : ℤ)) 0 with h15 | h15 | h15
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (-1) * d : ℤ)) 0 with h16 | h16 | h16
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * c + (-1) * d : ℤ)) 0 with h17 | h17 | h17
  <;> (try (exfalso; omega))
  <;> (simp (disch := assumption) only [sgn_pos, sgn_neg, sgn_zero, neg_neg]; decide +kernel)
set_option maxHeartbeats 10000000 in
private theorem SecondSectorZN (a b c d : ℤ) (h0 : (1 : ℤ) * c = 0) (h1 : (1 : ℤ) * d < 0) :
    SecondFormula a b c d := by
  unfold SecondFormula
  rcases lt_trichotomy (((1) * a : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy (((1) * b : ℤ)) 0 with h3 | h3 | h3
  <;> rcases lt_trichotomy (((1) * a + (1) * c : ℤ)) 0 with h4 | h4 | h4
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * c : ℤ)) 0 with h5 | h5 | h5
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * c + (1) * d : ℤ)) 0 with h6 | h6 | h6
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * d : ℤ)) 0 with h7 | h7 | h7
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * d : ℤ)) 0 with h8 | h8 | h8
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (1) * c : ℤ)) 0 with h9 | h9 | h9
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * c + (1) * d : ℤ)) 0 with h10 | h10 | h10
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b : ℤ)) 0 with h11 | h11 | h11
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * d : ℤ)) 0 with h12 | h12 | h12
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (1) * c + (1) * d : ℤ)) 0 with h13 | h13 | h13
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * c + (-1) * d : ℤ)) 0 with h14 | h14 | h14
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * c : ℤ)) 0 with h15 | h15 | h15
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (-1) * d : ℤ)) 0 with h16 | h16 | h16
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * c + (-1) * d : ℤ)) 0 with h17 | h17 | h17
  <;> (try (exfalso; omega))
  <;> (simp (disch := assumption) only [sgn_pos, sgn_neg, sgn_zero, neg_neg]; decide +kernel)
set_option maxHeartbeats 10000000 in
private theorem SecondSectorZZ (a b c d : ℤ) (h0 : (1 : ℤ) * c = 0) (h1 : (1 : ℤ) * d = 0) :
    SecondFormula a b c d := by
  unfold SecondFormula
  rcases lt_trichotomy (((1) * a : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy (((1) * b : ℤ)) 0 with h3 | h3 | h3
  <;> rcases lt_trichotomy (((1) * a + (1) * c : ℤ)) 0 with h4 | h4 | h4
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * c : ℤ)) 0 with h5 | h5 | h5
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * c + (1) * d : ℤ)) 0 with h6 | h6 | h6
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * d : ℤ)) 0 with h7 | h7 | h7
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * d : ℤ)) 0 with h8 | h8 | h8
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (1) * c : ℤ)) 0 with h9 | h9 | h9
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * c + (1) * d : ℤ)) 0 with h10 | h10 | h10
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b : ℤ)) 0 with h11 | h11 | h11
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * d : ℤ)) 0 with h12 | h12 | h12
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (1) * c + (1) * d : ℤ)) 0 with h13 | h13 | h13
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * c + (-1) * d : ℤ)) 0 with h14 | h14 | h14
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * c : ℤ)) 0 with h15 | h15 | h15
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (-1) * d : ℤ)) 0 with h16 | h16 | h16
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * c + (-1) * d : ℤ)) 0 with h17 | h17 | h17
  <;> (try (exfalso; omega))
  <;> (simp (disch := assumption) only [sgn_pos, sgn_neg, sgn_zero, neg_neg]; decide +kernel)
private theorem SecondNegative (a b c d : ℤ) (h0 : (1 : ℤ) * c < 0) : SecondFormula a b c d := by
  rcases lt_trichotomy (((1) * d : ℤ)) 0 with h1 | h1 | h1
  · exact SecondSectorNN a b c d h0 h1
  · exact SecondSectorNZ a b c d h0 h1
  · exact SecondSectorNP a b c d h0 h1
theorem pzFun_B2_core (a b c d : ℤ) :
    pzFunH ⟨Int.sign ((1) * c), Int.sign ((1) * d), (-Int.sign ((1) * a)), (-Int.sign ((1) * b)),
        Int.sign ((1) * a + (1) * c), Int.sign ((1) * b + (1) * c),
        Int.sign ((1) * b + (1) * c + (1) * d), (-Int.sign ((1) * a + (-1) * d)),
        (-Int.sign ((1) * b + (1) * d)), Int.sign ((1) * a + (1) * b + (1) * c)⟩ +
        pzFunH ⟨(-Int.sign ((1) * d)), Int.sign ((1) * c + (1) * d), Int.sign ((1) * b),
        (-Int.sign ((1) * a + (1) * b)), (-Int.sign ((1) * b + (1) * d)),
        Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * a + (1) * b + (1) * c),
        Int.sign ((1) * b + (1) * c + (1) * d),
        (-Int.sign ((1) * a + (1) * b + (1) * c + (1) * d)), Int.sign ((1) * a + (-1) * d)⟩
        + pzFunH ⟨(-Int.sign ((1) * c + (1) * d)), Int.sign ((1) * c),
            Int.sign ((1) * a + (1) * b), (-Int.sign ((1) * a)),
            (-Int.sign ((1) * a + (1) * b + (1) * c + (1) * d)),
            Int.sign ((1) * a + (-1) * c + (-1) * d), Int.sign ((1) * a + (-1) * d),
            Int.sign ((1) * a + (1) * b + (1) * c), (-Int.sign ((1) * a + (1) * c)),
            (-Int.sign ((1) * b + (1) * c + (1) * d))⟩
      = pzFunH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
          Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
          Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
          (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ +
          pzFunH ⟨(-Int.sign ((1) * b)), Int.sign ((1) * a + (1) * b), (-Int.sign ((1) * d)),
          Int.sign ((1) * c + (1) * d), (-Int.sign ((1) * b + (-1) * d)),
          (-Int.sign ((1) * b + (1) * c + (1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d),
          Int.sign ((1) * a + (1) * b + (-1) * d),
          (-Int.sign ((1) * a + (1) * b + (-1) * c + (-1) * d)), (-Int.sign ((1) * b + (1) * c))⟩ +
          pzFunH ⟨(-Int.sign ((1) * a + (1) * b)), Int.sign ((1) * a),
          (-Int.sign ((1) * c + (1) * d)), Int.sign ((1) * c),
          (-Int.sign ((1) * a + (1) * b + (-1) * c + (-1) * d)),
          (-Int.sign ((1) * a + (1) * b + (1) * c)), (-Int.sign ((1) * b + (1) * c)),
          Int.sign ((1) * a + (-1) * c + (-1) * d), (-Int.sign ((1) * a + (-1) * c)),
          (-Int.sign ((1) * a + (1) * b + (-1) * d))⟩ := by
  change SecondFormula a b c d
  rcases lt_trichotomy (((1) * c : ℤ)) 0 with h0 | h0 | h0
  · exact SecondNegative a b c d h0
  · rcases lt_trichotomy (((1) * d : ℤ)) 0 with h1 | h1 | h1
    · exact SecondSectorZN a b c d h0 h1
    · exact SecondSectorZZ a b c d h0 h1
    · exact SecondReverse a b c d (SecondSectorZN (-a) (-b) (-c) (-d) (by omega) (by omega))
  · exact SecondReverse a b c d (SecondNegative (-a) (-b) (-c) (-d) (by omega))
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.PZ.IdentB2
section
section
namespace RamanujanPetersson
theorem pzFun_B2_main (N : Mat2) :
    pzHat pzFun (matSinv * N) + pzHat pzFun (matSinv * N * matUinv)
        + pzHat pzFun (matSinv * N * (matUinv * matUinv))
      = pzHat pzFun (N) + pzHat pzFun (N * matUinv) + pzHat pzFun (N * (matUinv * matUinv)) := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℤ, N = !![a, b; c, d] := ⟨_, _, _, _, mat_mk N⟩
  have e0 : (matSinv * !![a, b; c, d] * (matUinv * matUinv) : Mat2) =
      !![(-1) * c + (-1) * d, (1) * c; (1) * a + (1) * b, (-1) * a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matUinv, matSinv, matU, matS, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]
  have e1 : (!![a, b; c, d] * (matUinv * matUinv) : Mat2) =
      !![(-1) * a + (-1) * b, (1) * a; (-1) * c + (-1) * d, (1) * c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matUinv, matU, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
  have e2 : (matSinv * !![a, b; c, d] * matUinv : Mat2) =
      !![(-1) * d, (1) * c + (1) * d; (1) * b, (-1) * a + (-1) * b] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matUinv, matSinv, matU, matS, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]
  have e3 : (matSinv * !![a, b; c, d] : Mat2) = !![(1) * c, (1) * d; (-1) * a, (-1) * b] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matSinv, matS, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
  have e4 : (!![a, b; c, d] * matUinv : Mat2) =
      !![(-1) * b, (1) * a + (1) * b; (-1) * d, (1) * c + (1) * d] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matUinv, matU, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
  have e5 : (!![a, b; c, d] : Mat2) = !![(1) * a, (1) * b; (1) * c, (1) * d] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp []
  rw [e0, e1, e2, e3, e4, e5]
  simp only [pzHat_pzFun_mk]
  have s0 : sgOf ((-1) * c + (-1) * d) ((1) * c) ((1) * a + (1) * b) ((-1) * a) =
      ⟨(-Int.sign ((1) * c + (1) * d)), Int.sign ((1) * c), Int.sign ((1) * a + (1) * b),
      (-Int.sign ((1) * a)), (-Int.sign ((1) * a + (1) * b + (1) * c + (1) * d)),
      Int.sign ((1) * a + (-1) * c + (-1) * d), Int.sign ((1) * a + (-1) * d),
      Int.sign ((1) * a + (1) * b + (1) * c), (-Int.sign ((1) * a + (1) * c)),
      (-Int.sign ((1) * b + (1) * c + (1) * d))⟩ := by
    unfold sgOf
    congr 1 <;> first | (rw [← Int.sign_neg]; congr 1; ring) | (congr 1; ring)
  have s1 : sgOf ((-1) * a + (-1) * b) ((1) * a) ((-1) * c + (-1) * d) ((1) * c) =
      ⟨(-Int.sign ((1) * a + (1) * b)), Int.sign ((1) * a), (-Int.sign ((1) * c + (1) * d)),
      Int.sign ((1) * c), (-Int.sign ((1) * a + (1) * b + (-1) * c + (-1) * d)),
      (-Int.sign ((1) * a + (1) * b + (1) * c)), (-Int.sign ((1) * b + (1) * c)),
      Int.sign ((1) * a + (-1) * c + (-1) * d), (-Int.sign ((1) * a + (-1) * c)),
      (-Int.sign ((1) * a + (1) * b + (-1) * d))⟩ := by
    unfold sgOf
    congr 1 <;> first | (rw [← Int.sign_neg]; congr 1; ring) | (congr 1; ring)
  have s2 : sgOf ((-1) * d) ((1) * c + (1) * d) ((1) * b) ((-1) * a + (-1) * b) =
      ⟨(-Int.sign ((1) * d)), Int.sign ((1) * c + (1) * d), Int.sign ((1) * b),
      (-Int.sign ((1) * a + (1) * b)), (-Int.sign ((1) * b + (1) * d)),
      Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * a + (1) * b + (1) * c),
      Int.sign ((1) * b + (1) * c + (1) * d), (-Int.sign ((1) * a + (1) * b + (1) * c + (1) * d)),
      Int.sign ((1) * a + (-1) * d)⟩ := by
    unfold sgOf
    congr 1 <;> first | (rw [← Int.sign_neg]; congr 1; ring) | (congr 1; ring)
  have s3 : sgOf ((1) * c) ((1) * d) ((-1) * a) ((-1) * b) =
      ⟨Int.sign ((1) * c), Int.sign ((1) * d), (-Int.sign ((1) * a)), (-Int.sign ((1) * b)),
      Int.sign ((1) * a + (1) * c), Int.sign ((1) * b + (1) * c),
      Int.sign ((1) * b + (1) * c + (1) * d), (-Int.sign ((1) * a + (-1) * d)),
      (-Int.sign ((1) * b + (1) * d)), Int.sign ((1) * a + (1) * b + (1) * c)⟩ := by
    unfold sgOf
    congr 1 <;> first | (rw [← Int.sign_neg]; congr 1; ring) | (congr 1; ring)
  have s4 : sgOf ((-1) * b) ((1) * a + (1) * b) ((-1) * d) ((1) * c + (1) * d) =
      ⟨(-Int.sign ((1) * b)), Int.sign ((1) * a + (1) * b), (-Int.sign ((1) * d)),
      Int.sign ((1) * c + (1) * d), (-Int.sign ((1) * b + (-1) * d)),
      (-Int.sign ((1) * b + (1) * c + (1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d),
      Int.sign ((1) * a + (1) * b + (-1) * d),
      (-Int.sign ((1) * a + (1) * b + (-1) * c + (-1) * d)), (-Int.sign ((1) * b + (1) * c))⟩ := by
    unfold sgOf
    congr 1 <;> first | (rw [← Int.sign_neg]; congr 1; ring) | (congr 1; ring)
  have s5 : sgOf ((1) * a) ((1) * b) ((1) * c) ((1) * d) =
      ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
      Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
      Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
      (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ := by
    unfold sgOf
    congr 1 <;> first | (rw [← Int.sign_neg]; congr 1; ring) | (congr 1; ring)
  rw [s0, s1, s2, s3, s4, s5]
  exact pzFun_B2_core a b c d
end RamanujanPetersson
end
end
