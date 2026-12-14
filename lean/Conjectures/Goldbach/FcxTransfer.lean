import Mathlib

private lemma fcx_gap_arith (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : a*b + b*c + c*a < a*b*c) : 42*(a*b + b*c + c*a) ≤ 41*a*b*c := by
  have key : ∀ a b c : ℕ, a ≤ b → b ≤ c → 2 ≤ a → 2 ≤ b → 2 ≤ c →
      a*b+b*c+c*a < a*b*c → 42*(a*b+b*c+c*a) ≤ 41*a*b*c := by
    intro a b c hab hbc ha hb hc h
    have hab2 : 2 ≤ b := le_trans ha hab
    rcases Nat.eq_or_lt_of_le ha with hae | ha3
    · obtain rfl : a = 2 := hae.symm
      have hmain : 2*b + 2*c < b*c := by nlinarith [h]
      rcases Nat.eq_or_lt_of_le hab2 with hbe | hb3
      · obtain rfl : b = 2 := hbe.symm
        nlinarith [hmain]
      · have hb3' : 3 ≤ b := by omega
        rcases Nat.eq_or_lt_of_le hb3' with hb3e | hb4
        · obtain rfl : b = 3 := hb3e.symm
          have hc7 : 7 ≤ c := by
            have h6 : 6 < c := by nlinarith [hmain]
            omega
          nlinarith [hc7]
        · have hb4' : 4 ≤ b := by omega
          rcases Nat.eq_or_lt_of_le hb4' with hb4e | hb5
          · obtain rfl : b = 4 := hb4e.symm
            have hc5 : 5 ≤ c := by
              have h4 : 4 < c := by nlinarith [hmain]
              omega
            nlinarith [hc5]
          · have hb5' : 5 ≤ b := by omega
            have hbc5 : 5*c ≤ b*c := Nat.mul_le_mul_right c hb5'
            nlinarith [hbc, hbc5]
    · rcases Nat.eq_or_lt_of_le ha3 with ha3e | ha4
      · obtain rfl : a = 3 := ha3e.symm
        have hb3' : 3 ≤ b := by omega
        rcases Nat.eq_or_lt_of_le hb3' with hb3e | hb4
        · obtain rfl : b = 3 := hb3e.symm
          have hc4 : 4 ≤ c := by
            have h3 : 3 < c := by nlinarith [h]
            omega
          nlinarith [hc4]
        · have hb4' : 4 ≤ b := by omega
          rcases Nat.eq_or_lt_of_le hb4' with hb4e | hb5
          · obtain rfl : b = 4 := hb4e.symm
            have hc3 : 3 ≤ c := by
              have h2 : 2 < c := by nlinarith [h]
              omega
            nlinarith [hc3]
          · have hb5' : 5 ≤ b := by omega
            have h1 : 14*b ≤ 14*c := Nat.mul_le_mul_left 14 hbc
            have h2 : 28*c ≤ 9*b*c := Nat.mul_le_mul_right c (by nlinarith)
            nlinarith [h1, h2]
      · have ha4' : 4 ≤ a := by omega
        have hb4 : 4 ≤ b := le_trans ha4' hab
        have hc4 : 4 ≤ c := le_trans ha4' (le_trans hab hbc)
        have h1 : (a*b)*4 ≤ (a*b)*c := Nat.mul_le_mul_left (a*b) hc4
        have h2 : (b*c)*4 ≤ (b*c)*a := Nat.mul_le_mul_left (b*c) ha4'
        have h3 : (c*a)*4 ≤ (c*a)*b := Nat.mul_le_mul_left (c*a) hb4
        nlinarith [h1, h2, h3]
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact key a b c hab hbc ha hb hc h
    · rcases le_total a c with hac | hca
      · have := key a c b hac hcb ha hc hb (by nlinarith [h])
        nlinarith [this]
      · have := key c a b hca hab hc ha hb (by nlinarith [h])
        nlinarith [this]
  · rcases le_total a c with hac | hca
    · have := key b a c hba hac hb ha hc (by nlinarith [h])
      nlinarith [this]
    · rcases le_total b c with hbc | hcb
      · have := key b c a hbc hca hb hc ha (by nlinarith [h])
        nlinarith [this]
      · have := key c b a hcb hba hc hb ha (by nlinarith [h])
        nlinarith [this]

private lemma fcx_rad_ineq (x a y b z c : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hhyp : a*b + b*c + c*a < a*b*c)
    (heq : x^a + y^b = z^c) :
    (∏ p ∈ (x^a * y^b * z^c).primeFactors, p)^42 < (z^c)^41 := by
  have hgap : 42*(a*b + b*c + c*a) ≤ 41*(a*b*c) := by
    have h0 := fcx_gap_arith a b c ha hb hc hhyp
    nlinarith [h0]
  set p0 : ℕ := x*y*z with hp0
  have hyb : 0 < y^b := by positivity
  have hxa : 0 < x^a := by positivity
  have hxlt : x^a < z^c := by rw [← heq]; exact Nat.lt_add_of_pos_right hyb
  have hylt : y^b < z^c := by rw [← heq]; exact Nat.lt_add_of_pos_left hxa
  have h1 : x^(a*b) < z^(b*c) := by
    rw [show b*c = c*b from mul_comm b c, pow_mul z c b, pow_mul x a b]
    exact Nat.pow_lt_pow_left hxlt (by omega)
  have h2 : y^(a*b) < z^(a*c) := by
    rw [show a*b = b*a from mul_comm a b, show a*c = c*a from mul_comm a c, pow_mul z c a, pow_mul y b a]
    exact Nat.pow_lt_pow_left hylt (by omega)
  have h3 : p0^(a*b) < z^(a*b + b*c + c*a) := by
    have step1 : x^(a*b) * (y^(a*b) * z^(a*b)) < z^(b*c) * (y^(a*b) * z^(a*b)) :=
      Nat.mul_lt_mul_of_pos_right h1 (by positivity)
    have step2 : z^(b*c) * (y^(a*b) * z^(a*b)) < z^(b*c) * (z^(a*c) * z^(a*b)) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h2 (by positivity)) (by positivity)
    have hL : p0^(a*b) = x^(a*b) * (y^(a*b) * z^(a*b)) := by
      rw [hp0, mul_pow, mul_pow, mul_assoc]
    have hR : z^(b*c) * (z^(a*c) * z^(a*b)) = z^(a*b + b*c + c*a) := by
      rw [← pow_add, ← pow_add]
      ring_nf
    rw [hL, ← hR]
    exact step1.trans step2
  have h4 : (p0^(a*b))^42 < (z^(a*b + b*c + c*a))^42 :=
    Nat.pow_lt_pow_left h3 (by norm_num)
  rw [← pow_mul z (a*b + b*c + c*a) 42] at h4
  have hS : (a*b + b*c + c*a)*42 ≤ 41*(a*b*c) := by
    rw [mul_comm (a*b + b*c + c*a) 42]
    exact hgap
  have h5 : (p0^(a*b))^42 < z^(41*(a*b*c)) := h4.trans_le (Nat.pow_le_pow_right (by omega) hS)
  have hL6 : (p0^(a*b))^42 = (p0^42)^(a*b) := by
    rw [← pow_mul p0 (a*b) 42, ← pow_mul p0 42 (a*b), mul_comm (a*b) 42]
  have hR6 : z^(41*(a*b*c)) = (z^(41*c))^(a*b) := by
    rw [← pow_mul z (41*c) (a*b)]
    rw [show (41*c)*(a*b) = 41*(a*b*c) from by ring]
  have h6 : (p0^42)^(a*b) < (z^(41*c))^(a*b) := by
    rw [← hL6, ← hR6]
    exact h5
  have h7 : p0^42 < z^(41*c) := (Nat.pow_lt_pow_iff_left (show a*b ≠ 0 by positivity)).mp h6
  have h8 : z^(41*c) = (z^c)^41 := by
    rw [mul_comm 41 c, pow_mul]
  have hpf : (x^a * y^b * z^c).primeFactors = (x*y*z).primeFactors := by
    have hL : (x^a * y^b * z^c).primeFactors = x.primeFactors ∪ y.primeFactors ∪ z.primeFactors := by
      rw [Nat.primeFactors_mul (by positivity) (by positivity),
          Nat.primeFactors_mul (by positivity) (by positivity),
          Nat.primeFactors_pow x (by omega), Nat.primeFactors_pow y (by omega), Nat.primeFactors_pow z (by omega)]
    have hR : (x*y*z).primeFactors = x.primeFactors ∪ y.primeFactors ∪ z.primeFactors := by
      rw [Nat.primeFactors_mul (by positivity) (by positivity),
          Nat.primeFactors_mul (by positivity) (by positivity)]
    rw [hL, hR]
  have hrad : (∏ p ∈ (x*y*z).primeFactors, p) ≤ p0 := by
    have hd := Nat.prod_primeFactors_dvd (x*y*z)
    rw [← hp0]
    exact Nat.le_of_dvd (by positivity) hd
  rw [hpf]
  have hpow : (∏ p ∈ (x*y*z).primeFactors, p)^42 ≤ p0^42 := Nat.pow_le_pow_left hrad 42
  rw [← h8]
  exact lt_of_le_of_lt hpow h7


theorem Conjectures.Goldbach.FcxTransfer : (by
  classical
  exact
    let sol := fun (x a y b z c : ℕ) =>
      0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      a*b + b*c + c*a < a*b*c ∧ Nat.Coprime x y ∧
      x^a ≤ y^b ∧ x^a + y^b = z^c
    let vals := {t : ℕ × ℕ × ℕ | ∃ x a y b z c : ℕ, sol x a y b z c ∧ t = (x^a,y^b,z^c)}
    {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ t.1+t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧
      (∏ p ∈ (t.1*t.2.1*t.2.2).primeFactors, p)^42 < t.2.2^41}.Finite → vals.Finite) := by
  classical
  dsimp only
  intro hfin
  have hsub : {t : ℕ × ℕ × ℕ | ∃ x a y b z c : ℕ,
      (0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      a*b + b*c + c*a < a*b*c ∧ Nat.Coprime x y ∧
      x^a ≤ y^b ∧ x^a + y^b = z^c) ∧ t = (x^a,y^b,z^c)} ⊆
      {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧
      Nat.Coprime t.1 t.2.1 ∧
      (∏ p ∈ (t.1*t.2.1*t.2.2).primeFactors, p)^42 < t.2.2^41} := by
    intro t ht
    obtain ⟨x, a, y, b, z, c, hsol, rfl⟩ := ht
    obtain ⟨hx, hy, hz, ha, hb, hc, hhyp, hcop, hle, heq⟩ := hsol
    exact ⟨pow_pos hx a, pow_pos hy b, heq, hcop.pow a b,
      fcx_rad_ineq x a y b z c hx hy hz ha hb hc hhyp heq⟩
  exact Set.Finite.subset hfin hsub
