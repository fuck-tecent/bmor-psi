import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.Eichler

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.Modular.ES.PZ.IdentTwelveCore
section
section
namespace RamanujanPetersson
private theorem TwelvepzEHneg (u v w x y z r s p q : ℤ) :
    pzEH ⟨-u, -v, -w, -x, -y, -z, -r, -s, -p, -q⟩ = pzEH ⟨u, v, w, x, y, z, r, s, p, q⟩ := by
  simp only [pzEH, Sg.neg, neg_neg]
  exact add_comm _ _
private theorem TwelvepzFunHneg (u v w x y z r s p q : ℤ) :
    pzFunH ⟨-u, -v, -w, -x, -y, -z, -r, -s, -p, -q⟩ = pzFunH ⟨u, v, w, x, y, z, r, s, p, q⟩ := by
  simp only [pzFunH, Sg.neg, neg_neg]
  exact add_comm _ _
private theorem TwelvepzHHneg (u v w x y z r s p q : ℤ) :
    pzHH ⟨-u, -v, -w, -x, -y, -z, -r, -s, -p, -q⟩ = pzHH ⟨u, v, w, x, y, z, r, s, p, q⟩ := by
  simp only [pzHH, Sg.neg, neg_neg]
  exact add_comm _ _
private theorem TwelvepzXHneg (u v w x y z r s p q : ℤ) :
    pzXH ⟨-u, -v, -w, -x, -y, -z, -r, -s, -p, -q⟩ = pzXH ⟨u, v, w, x, y, z, r, s, p, q⟩ := by
  simp only [pzXH, Sg.neg, neg_neg]
  exact add_comm _ _
private theorem TwelvepzYHneg (u v w x y z r s p q : ℤ) :
    pzYH ⟨-u, -v, -w, -x, -y, -z, -r, -s, -p, -q⟩ = pzYH ⟨u, v, w, x, y, z, r, s, p, q⟩ := by
  simp only [pzYH, Sg.neg, neg_neg]
  exact add_comm _ _
private theorem TwelvepzZHneg (u v w x y z r s p q : ℤ) :
    pzZH ⟨-u, -v, -w, -x, -y, -z, -r, -s, -p, -q⟩ = pzZH ⟨u, v, w, x, y, z, r, s, p, q⟩ := by
  simp only [pzZH, Sg.neg, neg_neg]
  exact add_comm _ _
private def TwelveFormula (a b c d : ℤ) : Prop :=
    pzFunH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
        Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
        Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
        (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ =
        -pzEH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
        Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
        Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
        (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ +
        pzHH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
        Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
        Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
        (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d)⟩
      + (pzXH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
          Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
          Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
          (-Int.sign ((1) * b + (-1) * d)),
          Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ - pzXH ⟨(-Int.sign ((1) * d)),
          Int.sign ((1) * c), Int.sign ((1) * b), (-Int.sign ((1) * a)),
          (-Int.sign ((1) * b + (1) * d)), Int.sign ((1) * a + (-1) * d),
          Int.sign ((1) * a + (1) * c + (-1) * d), Int.sign ((1) * b + (1) * c),
          (-Int.sign ((1) * a + (1) * c)), Int.sign ((1) * a + (-1) * b + (-1) * d)⟩)
      + (pzYH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
          Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
          Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
          (-Int.sign ((1) * b + (-1) * d)),
          Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ - pzYH ⟨Int.sign ((1) * b + (-1) * d),
          (-Int.sign ((1) * a + (1) * b + (-1) * c + (-1) * d)), Int.sign ((1) * b),
          (-Int.sign ((1) * a + (1) * b)), (-Int.sign ((1) * d)),
          Int.sign ((1) * a + (2) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
          (-Int.sign ((1) * a + (-1) * c + (-1) * d)), (-Int.sign ((1) * c + (1) * d)),
          Int.sign ((1) * a + (1) * b + (-1) * d)⟩)
      + (pzZH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
          Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
          Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
          (-Int.sign ((1) * b + (-1) * d)),
          Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ - pzZH ⟨Int.sign ((1) * b + (-1) * d),
          (-Int.sign ((1) * a + (1) * b + (-1) * c + (-1) * d)), Int.sign ((1) * b),
          (-Int.sign ((1) * a + (1) * b)), (-Int.sign ((1) * d)),
          Int.sign ((1) * a + (2) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
          (-Int.sign ((1) * a + (-1) * c + (-1) * d)), (-Int.sign ((1) * c + (1) * d)),
          Int.sign ((1) * a + (1) * b + (-1) * d)⟩)
private theorem TwelveReverse (a b c d : ℤ) (h : TwelveFormula (-a) (-b) (-c) (-d)) : TwelveFormula a b c d := by
  unfold TwelveFormula at *
  simpa only [mul_neg, ← neg_add, Int.sign_neg, TwelvepzEHneg, TwelvepzFunHneg, TwelvepzHHneg, TwelvepzXHneg, TwelvepzYHneg, TwelvepzZHneg] using h
set_option maxHeartbeats 10000000 in
private theorem TwelveSectorNN (a b c d : ℤ) (h0 : (1 : ℤ) * a < 0) (h1 : (1 : ℤ) * b < 0) :
    TwelveFormula a b c d := by
  unfold TwelveFormula
  rcases lt_trichotomy (((1) * c : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy (((1) * d : ℤ)) 0 with h3 | h3 | h3
  <;> rcases lt_trichotomy (((1) * a + (-1) * c : ℤ)) 0 with h4 | h4 | h4
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * d : ℤ)) 0 with h5 | h5 | h5
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * d : ℤ)) 0 with h6 | h6 | h6
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * c : ℤ)) 0 with h7 | h7 | h7
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (-1) * d : ℤ)) 0 with h8 | h8 | h8
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * c + (-1) * d : ℤ)) 0 with h9 | h9 | h9
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * d : ℤ)) 0 with h10 | h10 | h10
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * c + (-1) * d : ℤ)) 0 with h11 | h11 | h11
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * c : ℤ)) 0 with h12 | h12 | h12
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * b + (-1) * d : ℤ)) 0 with h13 | h13 | h13
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * c + (-1) * d : ℤ)) 0 with h14 | h14 | h14
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b : ℤ)) 0 with h15 | h15 | h15
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (2) * b + (-1) * d : ℤ)) 0 with h16 | h16 | h16
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * c + (1) * d : ℤ)) 0 with h17 | h17 | h17
  <;> (try (exfalso; omega))
  <;> (simp (disch := assumption) only [sgn_pos, sgn_neg, sgn_zero, neg_neg]; decide +kernel)
set_option maxHeartbeats 10000000 in
private theorem TwelveSectorNZ (a b c d : ℤ) (h0 : (1 : ℤ) * a < 0) (h1 : (1 : ℤ) * b = 0) :
    TwelveFormula a b c d := by
  unfold TwelveFormula
  rcases lt_trichotomy (((1) * c : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy (((1) * d : ℤ)) 0 with h3 | h3 | h3
  <;> rcases lt_trichotomy (((1) * a + (-1) * c : ℤ)) 0 with h4 | h4 | h4
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * d : ℤ)) 0 with h5 | h5 | h5
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * d : ℤ)) 0 with h6 | h6 | h6
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * c : ℤ)) 0 with h7 | h7 | h7
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (-1) * d : ℤ)) 0 with h8 | h8 | h8
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * c + (-1) * d : ℤ)) 0 with h9 | h9 | h9
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * d : ℤ)) 0 with h10 | h10 | h10
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * c + (-1) * d : ℤ)) 0 with h11 | h11 | h11
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * c : ℤ)) 0 with h12 | h12 | h12
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * b + (-1) * d : ℤ)) 0 with h13 | h13 | h13
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * c + (-1) * d : ℤ)) 0 with h14 | h14 | h14
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b : ℤ)) 0 with h15 | h15 | h15
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (2) * b + (-1) * d : ℤ)) 0 with h16 | h16 | h16
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * c + (1) * d : ℤ)) 0 with h17 | h17 | h17
  <;> (try (exfalso; omega))
  <;> (simp (disch := assumption) only [sgn_pos, sgn_neg, sgn_zero, neg_neg]; decide +kernel)
set_option maxHeartbeats 10000000 in
private theorem TwelveSectorNP (a b c d : ℤ) (h0 : (1 : ℤ) * a < 0) (h1 : 0 < (1 : ℤ) * b) :
    TwelveFormula a b c d := by
  unfold TwelveFormula
  rcases lt_trichotomy (((1) * c : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy (((1) * d : ℤ)) 0 with h3 | h3 | h3
  <;> rcases lt_trichotomy (((1) * a + (-1) * c : ℤ)) 0 with h4 | h4 | h4
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * d : ℤ)) 0 with h5 | h5 | h5
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * d : ℤ)) 0 with h6 | h6 | h6
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * c : ℤ)) 0 with h7 | h7 | h7
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (-1) * d : ℤ)) 0 with h8 | h8 | h8
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * c + (-1) * d : ℤ)) 0 with h9 | h9 | h9
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * d : ℤ)) 0 with h10 | h10 | h10
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * c + (-1) * d : ℤ)) 0 with h11 | h11 | h11
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * c : ℤ)) 0 with h12 | h12 | h12
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * b + (-1) * d : ℤ)) 0 with h13 | h13 | h13
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * c + (-1) * d : ℤ)) 0 with h14 | h14 | h14
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b : ℤ)) 0 with h15 | h15 | h15
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (2) * b + (-1) * d : ℤ)) 0 with h16 | h16 | h16
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * c + (1) * d : ℤ)) 0 with h17 | h17 | h17
  <;> (try (exfalso; omega))
  <;> (simp (disch := assumption) only [sgn_pos, sgn_neg, sgn_zero, neg_neg]; decide +kernel)
set_option maxHeartbeats 10000000 in
private theorem TwelveSectorZN (a b c d : ℤ) (h0 : (1 : ℤ) * a = 0) (h1 : (1 : ℤ) * b < 0) :
    TwelveFormula a b c d := by
  unfold TwelveFormula
  rcases lt_trichotomy (((1) * c : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy (((1) * d : ℤ)) 0 with h3 | h3 | h3
  <;> rcases lt_trichotomy (((1) * a + (-1) * c : ℤ)) 0 with h4 | h4 | h4
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * d : ℤ)) 0 with h5 | h5 | h5
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * d : ℤ)) 0 with h6 | h6 | h6
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * c : ℤ)) 0 with h7 | h7 | h7
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (-1) * d : ℤ)) 0 with h8 | h8 | h8
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * c + (-1) * d : ℤ)) 0 with h9 | h9 | h9
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * d : ℤ)) 0 with h10 | h10 | h10
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * c + (-1) * d : ℤ)) 0 with h11 | h11 | h11
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * c : ℤ)) 0 with h12 | h12 | h12
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * b + (-1) * d : ℤ)) 0 with h13 | h13 | h13
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * c + (-1) * d : ℤ)) 0 with h14 | h14 | h14
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b : ℤ)) 0 with h15 | h15 | h15
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (2) * b + (-1) * d : ℤ)) 0 with h16 | h16 | h16
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * c + (1) * d : ℤ)) 0 with h17 | h17 | h17
  <;> (try (exfalso; omega))
  <;> (simp (disch := assumption) only [sgn_pos, sgn_neg, sgn_zero, neg_neg]; decide +kernel)
set_option maxHeartbeats 10000000 in
private theorem TwelveSectorZZ (a b c d : ℤ) (h0 : (1 : ℤ) * a = 0) (h1 : (1 : ℤ) * b = 0) :
    TwelveFormula a b c d := by
  unfold TwelveFormula
  rcases lt_trichotomy (((1) * c : ℤ)) 0 with h2 | h2 | h2
  <;> rcases lt_trichotomy (((1) * d : ℤ)) 0 with h3 | h3 | h3
  <;> rcases lt_trichotomy (((1) * a + (-1) * c : ℤ)) 0 with h4 | h4 | h4
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * d : ℤ)) 0 with h5 | h5 | h5
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * d : ℤ)) 0 with h6 | h6 | h6
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * c : ℤ)) 0 with h7 | h7 | h7
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (-1) * d : ℤ)) 0 with h8 | h8 | h8
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * c + (-1) * d : ℤ)) 0 with h9 | h9 | h9
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * b + (1) * d : ℤ)) 0 with h10 | h10 | h10
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * c + (-1) * d : ℤ)) 0 with h11 | h11 | h11
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * c : ℤ)) 0 with h12 | h12 | h12
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (-1) * b + (-1) * d : ℤ)) 0 with h13 | h13 | h13
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b + (-1) * c + (-1) * d : ℤ)) 0 with h14 | h14 | h14
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (1) * b : ℤ)) 0 with h15 | h15 | h15
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * a + (2) * b + (-1) * d : ℤ)) 0 with h16 | h16 | h16
  <;> (try (exfalso; omega))
  <;> rcases lt_trichotomy (((1) * c + (1) * d : ℤ)) 0 with h17 | h17 | h17
  <;> (try (exfalso; omega))
  <;> (simp (disch := assumption) only [sgn_pos, sgn_neg, sgn_zero, neg_neg]; decide +kernel)
private theorem TwelveNegative (a b c d : ℤ) (h0 : (1 : ℤ) * a < 0) : TwelveFormula a b c d := by
  rcases lt_trichotomy (((1) * b : ℤ)) 0 with h1 | h1 | h1
  · exact TwelveSectorNN a b c d h0 h1
  · exact TwelveSectorNZ a b c d h0 h1
  · exact TwelveSectorNP a b c d h0 h1
theorem pzFun_twelve_core (a b c d : ℤ) :
    pzFunH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
        Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
        Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
        (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ =
        -pzEH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
        Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
        Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
        (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ +
        pzHH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
        Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
        Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
        (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d)⟩
      + (pzXH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
          Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
          Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
          (-Int.sign ((1) * b + (-1) * d)),
          Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ - pzXH ⟨(-Int.sign ((1) * d)),
          Int.sign ((1) * c), Int.sign ((1) * b), (-Int.sign ((1) * a)),
          (-Int.sign ((1) * b + (1) * d)), Int.sign ((1) * a + (-1) * d),
          Int.sign ((1) * a + (1) * c + (-1) * d), Int.sign ((1) * b + (1) * c),
          (-Int.sign ((1) * a + (1) * c)), Int.sign ((1) * a + (-1) * b + (-1) * d)⟩)
      + (pzYH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
          Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
          Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
          (-Int.sign ((1) * b + (-1) * d)),
          Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ - pzYH ⟨Int.sign ((1) * b + (-1) * d),
          (-Int.sign ((1) * a + (1) * b + (-1) * c + (-1) * d)), Int.sign ((1) * b),
          (-Int.sign ((1) * a + (1) * b)), (-Int.sign ((1) * d)),
          Int.sign ((1) * a + (2) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
          (-Int.sign ((1) * a + (-1) * c + (-1) * d)), (-Int.sign ((1) * c + (1) * d)),
          Int.sign ((1) * a + (1) * b + (-1) * d)⟩)
      + (pzZH ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
          Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
          Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
          (-Int.sign ((1) * b + (-1) * d)),
          Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ - pzZH ⟨Int.sign ((1) * b + (-1) * d),
          (-Int.sign ((1) * a + (1) * b + (-1) * c + (-1) * d)), Int.sign ((1) * b),
          (-Int.sign ((1) * a + (1) * b)), (-Int.sign ((1) * d)),
          Int.sign ((1) * a + (2) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
          (-Int.sign ((1) * a + (-1) * c + (-1) * d)), (-Int.sign ((1) * c + (1) * d)),
          Int.sign ((1) * a + (1) * b + (-1) * d)⟩) := by
  change TwelveFormula a b c d
  rcases lt_trichotomy (((1) * a : ℤ)) 0 with h0 | h0 | h0
  · exact TwelveNegative a b c d h0
  · rcases lt_trichotomy (((1) * b : ℤ)) 0 with h1 | h1 | h1
    · exact TwelveSectorZN a b c d h0 h1
    · exact TwelveSectorZZ a b c d h0 h1
    · exact TwelveReverse a b c d (TwelveSectorZN (-a) (-b) (-c) (-d) (by omega) (by omega))
  · exact TwelveReverse a b c d (TwelveNegative (-a) (-b) (-c) (-d) (by omega))
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.ES.PZ.IdentTwelve
section
section
namespace RamanujanPetersson
theorem pzFun_twelve_main (N : Mat2) :
    pzHat pzFun (N) = -pzHat pzE (N) + pzHat pzH (N)
      + (pzHat pzX (N) - pzHat pzX (matSinv * N * matSinv))
      + (pzHat pzY (N) - pzHat pzY (matUinv * matUinv * N * matUinv))
      + (pzHat pzZ (N) - pzHat pzZ (matUinv * matUinv * N * matUinv)) := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℤ, N = !![a, b; c, d] := ⟨_, _, _, _, mat_mk N⟩
  have e0 : (matUinv * matUinv * !![a, b; c, d] * matUinv : Mat2) =
      !![(1) * b + (-1) * d, (-1) * a + (-1) * b + (1) * c + (1) * d; (1) * b,
      (-1) * a + (-1) * b] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matUinv, matU, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring
  have e1 : (matSinv * !![a, b; c, d] * matSinv : Mat2) =
      !![(-1) * d, (1) * c; (1) * b, (-1) * a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matSinv, matS, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
  have e2 : (!![a, b; c, d] : Mat2) = !![(1) * a, (1) * b; (1) * c, (1) * d] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp []
  rw [e0, e1, e2]
  simp only [pzHat_pzFun_mk, pzHat_pzE_mk, pzHat_pzH_mk, pzHat_pzX_mk, pzHat_pzY_mk, pzHat_pzZ_mk]
  have s0 : sgOf ((1) * b + (-1) * d) ((-1) * a + (-1) * b + (1) * c +
      (1) * d) ((1) * b) ((-1) * a + (-1) * b) =
      ⟨Int.sign ((1) * b + (-1) * d), (-Int.sign ((1) * a + (1) * b + (-1) * c + (-1) * d)),
      Int.sign ((1) * b), (-Int.sign ((1) * a + (1) * b)), (-Int.sign ((1) * d)),
      Int.sign ((1) * a + (2) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
      (-Int.sign ((1) * a + (-1) * c + (-1) * d)), (-Int.sign ((1) * c + (1) * d)),
      Int.sign ((1) * a + (1) * b + (-1) * d)⟩ := by
    unfold sgOf
    congr 1 <;> first | (rw [← Int.sign_neg]; congr 1; ring) | (congr 1; ring)
  have s1 : sgOf ((-1) * d) ((1) * c) ((1) * b) ((-1) * a) =
      ⟨(-Int.sign ((1) * d)), Int.sign ((1) * c), Int.sign ((1) * b), (-Int.sign ((1) * a)),
      (-Int.sign ((1) * b + (1) * d)), Int.sign ((1) * a + (-1) * d),
      Int.sign ((1) * a + (1) * c + (-1) * d), Int.sign ((1) * b + (1) * c),
      (-Int.sign ((1) * a + (1) * c)), Int.sign ((1) * a + (-1) * b + (-1) * d)⟩ := by
    unfold sgOf
    congr 1 <;> first | (rw [← Int.sign_neg]; congr 1; ring) | (congr 1; ring)
  have s2 : sgOf ((1) * a) ((1) * b) ((1) * c) ((1) * d) =
      ⟨Int.sign ((1) * a), Int.sign ((1) * b), Int.sign ((1) * c), Int.sign ((1) * d),
      Int.sign ((1) * a + (-1) * c), Int.sign ((1) * a + (-1) * d),
      Int.sign ((1) * a + (1) * b + (-1) * d), Int.sign ((1) * b + (1) * c),
      (-Int.sign ((1) * b + (-1) * d)), Int.sign ((1) * a + (-1) * c + (-1) * d)⟩ := by
    unfold sgOf
    congr 1 <;> first | (rw [← Int.sign_neg]; congr 1; ring) | (congr 1; ring)
  rw [s0, s1, s2]
  exact pzFun_twelve_core a b c d
end RamanujanPetersson
end
end
