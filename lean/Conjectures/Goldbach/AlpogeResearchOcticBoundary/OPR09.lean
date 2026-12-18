import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPR08

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module TwoAdicOcticApproximation.PowIdentity2 -/
section
namespace Arithmetic.TwoAdicEighthPowers
section
variable {B : Type} [CommRing B] {al p q k l r s a c t y m f g : B} (h2 : al ^ 4 = 2)
  (ha : a ^ 2 + k * t ^ 2 - al * p * c = al ^ 2 * r) (hc : c ^ 2 + l - al * q * (a * t) = al ^ 2 * s)
include h2 ha hc
theorem powIdentity_364 (hM : p ^ 2 * q ^ 2 - k * l = y * m) (hr : al ^ 2 * r = y * f) (hs : al ^ 2 * s = y * g) : ∃ W V,
    a * c ^ 9 = al ^ 6 * y * (a * c * (-5*l*q^2 * m * t ^ 4 + f * (3*l^2*q^2*t^2 + q^4*t^4*r) +
      g * (5*p^2*q^4*t^4 + s^3 + 3*l^2*s)) + al * W) + al ^ 13 * V +
      (t ^ 7 * (a*al^4*c*k^2*q^4*t - 3*al^7*c*k*p^2*q^5 + 2*al^6*k^2*p*q^5*t^2 - 4*al^3*c*k^2*l*q^3) +
      (-10*a*al^3*l^3*p*q^2*t^2 + a*c*l^4 + 4*al^2*l^4*p*q*t)) := by
  obtain ⟨u, hu⟩ : ∃ u, u = al*(-a*c*k*q^4*t^6 + al*(-5*a*l*p*q^4*t^4 + al*(3*a*c*q^2*s^2*t^2 + al*(5*a*p*q^4*s*t^4 +
      al*(-3*a*c*l*q^2*s*t^2 + al*(al*(al*(-al^2*c*k*q^3*s*t^5 + q*(c*s^3*t + q^2*(c*k*l*t^5 +
      c*r*s*t^3))) + p*q^3*(-k*q^2*t^7 - 7*l*s*t^3)) + q*(-c*l*q^2*r*t^3 - 3*c*l*s^2*t)) + p*q^3*(q^2*r*t^5 +
      7*s^2*t^3)) + 3*c*l^2*q*s*t)) - c*l^3*q*t) + 7*l^2*p*q^3*t^3) + 3*c*p^2*q^5*t^5 := ⟨_, rfl⟩
  obtain ⟨v, hvImpl⟩ : ∃ v, v = 15*a*l^2*p*q^2*t^2 + al*(-3*a*c*k*q^2*s*t^4 - a*c*l^3 + al*(al*(3*a*c*k*l*q^2*t^4 + al*(al*(-a*c*l*s^2 +
      al*(al^3*(al^2*(-al^4*l*p*q*s^2*t - l^3*p*q*t) + p*q*s*(3*l^2*t + s^2*t)) - c*k*q*s^2*t^3 -
      5*c*l*p^2*q^3*t^3) + 7*k*l*p*q^3*t^5) + p*(5*a*q^2*s^2*t^2 + 5*c*p*q^3*s*t^3) + q*(c*k^2*q^2*t^7 +
      3*c*k*l*s*t^3)) - 7*k*p*q^3*s*t^5) - 3*c*k*l^2*q*t^3 + p*q^2*(-5*a*k*q^2*t^6 - 15*a*l*s*t^2)) +
      p^3*q^5*t^5) := ⟨_, rfl⟩
  refine ⟨f * u + g * v + m * (al*(al*(a*p*q^4*t^6 + 5*c*l^2*q*t^3) - l*p*q^3*t^5)),
    3*a*k*l*p*q^4*t^6 + al^5*(-a*c*k*l^2*q^2*t^4 - al^2*k*l^2*p*q^3*t^5) + 3*c*k*l^3*q*t^3, ?_⟩
  linear_combination FamImpl.powIdentity_304 (A := -k * t ^ 2 + al ^ 2 * r) (B := -l + al ^ 2 * s) (x := al * p) (y := al * q)
    (a := a) (c := c) (b := t) (d := 1) (by linear_combination ha) (by linear_combination hc) - al ^ 9 * r * hu - al ^ 9 * s * hvImpl +
    al ^ 6 * (a * c * (3*l^2*q^2*t^2 + q^4*t^4*r) + al * u) * hr +
    al ^ 6 * (a * c * (5*p^2*q^4*t^4 + s^3 + 3*l^2*s) + al * v) * hs +
    (al*(-10*a*al*c*l*q^2*t^4 + 4*a*p*q^4*t^6 + 20*c*l^2*q*t^3) - 4*l*p*q^3*t^5) * hM +
    (al*(al*(2*a*c*l^3*s - 5*a*c*l*p^2*q^4*t^4 + a*c*q^2*t^4*(5*(y*m)*l + 8*k*l^2) + al*(al*(-3*a*c*l^2*s^2 +
      al*(al*(al*(al*(al*(al*(a*c*l*s^3 + al*(al*(al*(al*(a*c*k*l^2*q^2*t^4 + al*(al*(al^4*l*p*q*s^3*t +
      p*q*(k*l^2*q^2*t^5 + s*(l^3*t + 2*l*s^2*t))) + c*k*q^3*r*s*t^5) + p*q*s^2*(-3*l^2*t - s^2*t)) +
      q*(-c*r*s^3*t + q^2*r*(-c*k*l*t^5 - c*r*s*t^3))) + p*q*(q^2*(2*k*l^2*t^5 + k*q^2*r*t^7 +
      7*l*r*s*t^3) + s*(2*l^3*t + 4*l*s^2*t))) + 5*c*l*p^2*q^3*s*t^3 + q*(c*k*s^3*t^3 + 3*c*l*r*s^2*t +
      q^2*r*(2*c*k*s*t^5 + c*l*r*t^3))) + p*q*(q^2*(-7*k*l*s*t^5 - q^2*r^2*t^5 - 7*r*s^2*t^3) +
      s^2*(-6*l^2*t - 2*s^2*t)) + q^2*(2*a*c*k*l^2*t^4 + 3*a*c*l*r*s*t^2)) + p*(-5*c*p*q^3*s^2*t^3 +
      q^2*(-5*a*s^3*t^2 + q^2*(-3*a*k*l*t^6 - 5*a*r*s*t^4))) + q*(-3*c*k*l^3*t^3 - 3*c*k*l*s^2*t^3 +
      q^2*(-c*k^2*s*t^7 + r*(-2*c*k*l*t^5 - 2*c*r*s*t^3)) + r*s*(-3*c*l^2*t - 2*c*s^2*t))) + p*q*(q^2*(4*k*l^2*t^5 +
      2*k*q^2*r*t^7 + 7*k*s^2*t^5 + 14*l*r*s*t^3) + s*(4*l^3*t + 8*l*s^2*t)) + q^2*(-3*a*c*k*l*s*t^4 -
      3*a*c*r*s^2*t^2)) + p*(10*c*l*p*q^3*s*t^3 + q^2*(15*a*l*s^2*t^2 + q^2*(5*a*k*s*t^6 + 5*a*l*r*t^4))) +
      q*(q^2*r*(4*c*k*s*t^5 + 2*c*l*r*t^3) + r*(c*l^3*t + 6*c*l*s^2*t) + s*(3*c*k*l^2*t^3 + 2*c*k*s^2*t^3))) +
      p*q*(-12*l^2*s^2*t + q^2*(-14*k*l*s*t^5 - 7*l^2*r*t^3)) + q^2*(4*a*c*k*l^2*t^4 + a*c*k*q^2*r*t^6 +
      3*a*c*k*s^2*t^4 + 6*a*c*l*r*s*t^2) + s*(a*c*l^3 + 2*a*c*l*s^2)) + p*(a*p^2*q^6*t^6 + q^2*(-15*a*l^2*s*t^2 +
      a*q^2*t^6*(-(y*m) - 6*k*l))) + q*(-6*c*k*l*s^2*t^3 - 6*c*l^2*r*s*t + c*t^3*(-5*(y*m)*l^2 -
      6*k*l^3) + q^2*(-2*c*k^2*s*t^7 - 4*c*k*l*r*t^5))) + p*(-l*p^2*q^5*t^5 + q*(8*l^3*s*t + q^2*t^5*((y*m)*l +
      8*k*l^2))) + q^2*(-6*a*c*k*l*s*t^4 - 3*a*c*l^2*r*t^2)) + q*(6*c*k*l^2*s*t^3 + 2*c*l^3*r*t))) +
      c*q*t^3*(-10*(y*m)*l^2 - 12*k*l^3) + p*(a*q^4*t^6*(-2*(y*m) - 2*k*l) + p*(2*a*p*q^6*t^6 +
      10*c*l^2*q^3*t^3))) + p*(-2*l*p^2*q^5*t^5 + q^3*t^5*(2*(y*m)*l + 2*k*l^2))) * h2
theorem powIdentity_230 (hM : p ^ 2 * q ^ 2 - k * l = y * m) (hr : al ^ 2 * r = y * f) (hs : al ^ 2 * s = y * g) : ∃ W V,
    a ^ 9 * c = al ^ 6 * y * (a * c * (-5*k*p^2 * m * t ^ 4 + f * (5*p^4*q^2*t^2 + r^3 + 3*k^2*t^4*r) +
      g * (3*k^2*p^2*t^4 + p^4*s)) + al * W) + al ^ 13 * V +
      (t ^ 7 * (a*c*k^4*t - 10*al^3*c*k^3*p^2*q + 4*al^2*k^4*p*q*t^2) +
      (-3*a*al^7*l*p^5*q^2*t^2 + a*al^4*c*l^2*p^4 - 4*a*al^3*k*l^2*p^3*t^2 + 2*al^6*l^2*p^5*q*t)) := by
  obtain ⟨u, hu⟩ : ∃ u, u = al*(-a*c*k^3*t^6 + al*(al*(al*(al*(-a*c*k*r^2*t^2 + al*(al*(al*(al*(al*(-a*l*p^3*s + al*(-al^4*k*p*q*r^2*t^3 -
      k^3*p*q*t^7)) + p*q*r*(3*k^2*t^5 + r^2*t)) + p*(a*p^2*s^2 + a*r^2*s)) - 7*k*p^3*q*s*t^3) +
      p*(-5*a*k*p^2*q^2*t^4 + r*(-3*a*k*s*t^2 - a*l*r))) + p^2*(-3*a*c*k*s*t^2 + p*q*(7*k*l*t^3 +
      7*r*s*t))) + p*(3*a*k^2*s*t^4 + 3*a*k*l*r*t^2 + p*(5*c*q*r^2*t + p*(a*l^2 + 5*a*q^2*r*t^2 +
      5*c*p*q*s*t)))) + p^2*(3*a*c*k*l*t^2 + 3*a*c*r*s - 7*l*p*q*r*t)) + p*(-3*a*k^2*l*t^4 + p*(-15*c*k*q*r*t^3 -
      5*c*l*p^2*q*t))) + p^2*(-3*a*c*l*r + p^3*q^3*t^3)) + 15*c*k^2*p^2*q*t^5 := ⟨_, rfl⟩
  obtain ⟨v, hvImpl⟩ : ∃ v, v = 3*a*p^5*q^2*t^2 + al*(al*(al^3*(al*(-a*k*p^3*s*t^2 + al*(a*al*k*l*p^3*t^2 - l*p^5*q*t)) +
      p^5*q*s*t) + p*(-a*k^3*t^6 - 5*c*k*p^3*q*t^3)) + p^3*(-a*c*l*p + 7*k^2*q*t^5)) := ⟨_, rfl⟩
  refine ⟨f * u + g * v + m * (al*(al*p*(5*a*k^2*t^6 + c*p^3*q*t^3) - k*p^3*q*t^5)),
    al^5*(-a*c*k^2*l*p^2*t^4 - al^2*k^2*l*p^3*q*t^5) + p*(3*a*k^3*l*t^6 + 3*c*k*l*p^3*q*t^3), ?_⟩
  linear_combination FamImpl.powIdentity_242 (A := -k * t ^ 2 + al ^ 2 * r) (B := -l + al ^ 2 * s) (x := al * p) (y := al * q)
    (a := a) (c := c) (b := t) (d := 1) (by linear_combination ha) (by linear_combination hc) - al ^ 9 * r * hu - al ^ 9 * s * hvImpl +
    al ^ 6 * (a * c * (5*p^4*q^2*t^2 + r^3 + 3*k^2*t^4*r) + al * u) * hr +
    al ^ 6 * (a * c * (3*k^2*p^2*t^4 + p^4*s) + al * v) * hs +
    (al*(-10*a*al*c*k*p^2*t^4 + p*(20*a*k^2*t^6 + 4*c*p^3*q*t^3)) - 4*k*p^3*q*t^5) * hM +
    (al*(al*(2*a*c*k^3*r*t^6 + al*(al*(-3*a*c*k^2*r^2*t^4 + al*(al*(al*(al*(al*(al*(a*c*k*r^3*t^2 +
      al*(al*(al*(al*(al*(a*l*p^3*r*s + al*(al^4*k*p*q*r^3*t^3 + p*(k^2*l*p^2*q*t^5 + q*r*(k^3*t^7 +
      2*k*r^2*t^3)))) + p*(a*c*k^2*l*p*t^4 + q*r^2*(-3*k^2*t^5 - r^2*t))) + p*(-a*r^3*s + p^2*(-a*k*l*s*t^2 -
      a*r*s^2))) + p*(p^2*(l*p^2*q*s*t + q*(2*k^2*l*t^5 + 7*k*r*s*t^3)) + q*r*(2*k^3*t^7 + 4*k*r^2*t^3))) +
      p*(p^2*(5*a*k*q^2*r*t^4 + a*k*s^2*t^2 + 2*a*l*r*s) + r^2*(3*a*k*s*t^2 + a*l*r))) + p*(p*(2*a*c*k^2*l*t^4 +
      3*a*c*k*r*s*t^2 + p*(-p^2*q*s^2*t + q*r*(-7*k*l*t^3 - 7*r*s*t))) + q*r^2*(-6*k^2*t^5 - 2*r^2*t))) +
      p*(-3*a*k^3*l*t^6 + p*(-5*c*q*r^3*t + p*(-2*a*k*l*s*t^2 - 5*a*q^2*r^2*t^2 + p*q*(-3*c*k*l*t^3 -
      5*c*r*s*t) + r*(-a*l^2 - 2*a*s^2))) + r*(-3*a*k^2*s*t^4 + r*(-3*a*k*l*t^2 - 2*a*r*s)))) +
      p*(p*(p*(2*l*p^2*q*s*t + q*(4*k^2*l*t^5 + r*(14*k*s*t^3 + 7*l*r*t))) + r*(-3*a*c*k*l*t^2 -
      3*a*c*r*s)) + q*r*(4*k^3*t^7 + 8*k*r^2*t^3))) + p*(a*k^3*s*t^6 + p*(15*c*k*q*r^2*t^3 + p*(10*a*k*q^2*r*t^4 +
      2*a*k*s^2*t^2 + 4*a*l*r*s + p*q*(5*c*k*s*t^3 + 5*c*l*r*t))) + r*(3*a*k^2*l*t^4 + r*(6*a*k*s*t^2 +
      2*a*l*r)))) + p*(-12*k^2*q*r^2*t^5 + p*(4*a*c*k^2*l*t^4 + p*(a*c*l*p*s + q*(-7*k^2*s*t^5 -
      14*k*l*r*t^3)) + r*(6*a*c*k*s*t^2 + 3*a*c*l*r))) + r*(a*c*k^3*t^6 + 2*a*c*k*r^2*t^2)) +
      p*(a*k^2*t^6*(-5*(y*m) - 6*k*l) + p*(-15*c*k^2*q*r*t^5 + p*(-4*a*k*l*s*t^2 - 2*a*l^2*r +
      p*(c*p^2*q^3*t^3 + c*q*t^3*(-(y*m) - 6*k*l)))) + r*(-6*a*k^2*s*t^4 - 6*a*k*l*r*t^2))) +
      p*(8*k^3*q*r*t^7 + p*(-3*a*c*k^2*s*t^4 - 6*a*c*k*l*r*t^2 + p*(-k*p^2*q^3*t^5 + k*q*t^5*((y*m) +
      8*k*l))))) + p*(2*a*k^3*s*t^6 + 6*a*k^2*l*r*t^4)) + p^2*(-5*a*c*k*p^2*q^2*t^4 + a*c*k*t^4*(5*(y*m) +
      8*k*l))) + p*(a*k^2*t^6*(-10*(y*m) - 12*k*l) + p^2*(10*a*k^2*q^2*t^6 + p*(2*c*p^2*q^3*t^3 +
      c*q*t^3*(-2*(y*m) - 2*k*l))))) + p^3*(-2*k*p^2*q^3*t^5 + k*q*t^5*(2*(y*m) + 2*k*l))) * h2
theorem powIdentity_302 (hM : k * q ^ 2 - l * p ^ 2 = y * m) (hr : al ^ 2 = y * f) : ∃ W,
    t ^ 4 * (a ^ 5 * c) - a * c ^ 5 = al ^ 2 * y * (a * c * (m * t ^ 4 +
      f * (p ^ 2 * t ^ 4 * s - q ^ 2 * t ^ 2 * r + t ^ 4 * r ^ 2 - s ^ 2)) + al * W) +
      (t ^ 7 * (a*c*k^2*t - 3*al^3*c*k*p^2*q + 2*al^2*k^2*p*q*t^2) + (3*a*al^3*l*p*q^2*t^2 - a*c*l^2 - 2*al^2*l^2*p*q*t)) := by
  obtain ⟨u, hu⟩ : ∃ u, u = r * (al*(-a*c*k*t^6 + al*(-a*l*p*t^4 + al^2*(a*p*s*t^4 + al*(-al^2*k*p*q*t^7 + p*q*r*t^5) - c*q*s*t) +
      c*l*q*t) - p*q^3*t^3) + 3*c*p^2*q*t^5) +
    s * (-3*a*p*q^2*t^2 + al*(a*c*l + al*(-a*k*p*t^6 + al^3*(al^2*l*p*q*t - p*q*s*t) + c*k*q*t^3) +
      p^3*q*t^5)) +
    (a*k*l*p*t^6 + a*p^3*q^2*t^6 - c*k*l*q*t^3 - c*p^2*q^3*t^3) := ⟨_, rfl⟩
  refine ⟨al * p * q * m * t ^ 5 + f * u, ?_⟩
  linear_combination FamImpl.powIdentity_294 (A := -k * t ^ 2 + al ^ 2 * r) (B := -l + al ^ 2 * s) (x := al * p) (y := al * q)
    (a := a) (c := c) (b := t) (d := 1) (by linear_combination ha) (by linear_combination hc) - al ^ 5 * hu +
    al ^ 2 * (a * c * (p ^ 2 * t ^ 4 * s - q ^ 2 * t ^ 2 * r + t ^ 4 * r ^ 2 - s ^ 2) + al * u) * hr +
    al ^ 2 * (a * c * t ^ 4 + al ^ 2 * p * q * t ^ 5) * hM +
    (al*(-a*k*l*p*t^6 + al*(a*c*k*r*t^6 - a*c*l*s + al*(al*(al*(-a*p*r*s*t^4 + al*(al^2*p*q*(k*r*t^7 -
      l*s*t) + p*q*(-r^2*t^5 + s^2*t)) + c*q*r*s*t) + p*q*(2*k*r*t^7 - 2*l*s*t)) + p*(a*k*s*t^6 +
      a*l*r*t^4) + q*(-c*k*s*t^3 - c*l*r*t))) + c*k*l*q*t^3)) * h2
end

namespace submoduleCompletion
variable {κ : Type} [Field κ] {G : submoduleCompletion κ} {t : κ} (ht : t ∉ G.C)
include ht
theorem submoduleEqM {c y y' z z' : κ} (hc : c ∈ G.C) (hy : G.H t 3 y) (hy' : G.H t 3 y') (hz : G.H t 3 z) (hz' : G.H t 3 z')
    (e : t ^ 7 * z + c * t ^ 5 + z' = t ^ 7 * y + y') : c = 0 ∧ y = z ∧ y' = z' := by
  have h := expLeNorm (x := c * t) (y := y + z) (y' := y' + z') ht (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.mul)); decide)) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | apply submoduleCompletion.H.add)); decide)) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | apply submoduleCompletion.H.add)); decide)) (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev G.two, mul_zero, neg_zero, sub_self])) e)
  have h0 := (mul_eq_zero.1 h).resolve_right (detLogNeZero ht)
  have h1 : y + z = 0 := aevalIff (k := 3) (j := 3) (y := y' + z') ht (topInProof_8 7) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | apply submoduleCompletion.H.add)); decide)) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | apply submoduleCompletion.H.add)); decide))
    (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev G.two, mul_zero, sub_self])) e + t ^ 5 * h0) (by decide)
  exact ⟨h0, by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev G.two, mul_zero, neg_zero])) h1, by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev G.two, mul_zero, sub_self])) e + t ^ 5 * h0 + t ^ 7 * h1⟩
theorem monoOneLeTwo {y y' : κ} (hy : G.H t 3 y) (hy' : G.H t 3 y') (e : t ^ 5 = t ^ 7 * y + y') : False :=
  detLogNeZero ht (expLeNorm ht (H.sumIffAeval.mono one_le_two) hy hy' (by linear_combination e))
theorem powIdentity_347 {S f g m d u u' v v' y y' : κ} (hS : S ^ 2 = t) (hf : G.H t 2 f) (hg : G.H t 2 g) (hm : m ∈ G.C)
    (hd : d ∈ G.C) (hu : G.H t 3 u) (hu' : G.H t 3 u') (hvImpl : G.H t 3 v) (hv' : G.H t 3 v') (hy : G.H t 3 y)
    (hy' : G.H t 3 y')
    (e1 : t * ((m ^ 4 + d) * t ^ 4 + f * (t ^ 2 + t ^ 4 * f) + g * (t ^ 4 + g ^ 3 + g)) = t ^ 7 * u + u')
    (e2 : t * ((m ^ 4 + d) * t ^ 4 + f * (t ^ 2 + f ^ 3 + t ^ 4 * f) + g * (t ^ 4 + g)) = t ^ 7 * v + v')
    (e3Impl : t * (d * t ^ 4 + (t ^ 4 * g + t ^ 2 * f + t ^ 4 * f ^ 2 + g ^ 2)) = t ^ 7 * y + y') :
    ∃ j ∈ G.C, ∃ a ∈ G.C, ∃ b ∈ G.C, f = j * t ^ 2 + b ∧ g = a * t ^ 2 + (j + d + a ^ 2 + b ^ 2) ∧
      a ^ 2 ^ 1 = y ^ 2 + t ^ 2 * (v + y) ∧ a ^ 2 ^ 2 * t ^ 9 = t * g ^ 4 + (u' + y') ∧
      b ^ 2 ^ 2 = f ^ 4 + t ^ 6 * (v + y) ∧ b ^ 2 ^ 1 * t ^ 6 = y' ^ 2 + t * (u' + y') := by
  have two := G.two
  have b1Impl : (f + m * t) ^ 4 * t = t ^ 7 * (v + y) + (v' + y') := by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero, sub_self])) e2 + e3Impl
  have b2Impl : (g + m * t) ^ 4 * t = t ^ 7 * (u + y) + (u' + y') := by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero, sub_self])) e1 + e3Impl
  obtain ⟨j, hj, i, hi, a, ha, b, hb, rfl, rfl⟩ := powIdentity_232 ht hS hf hg hm hm hd (hvImpl.add hy) (hv'.add hy') (hu.add hy)
    (hu'.add hy') hy hy' b1Impl b2Impl (by linear_combination e3Impl)
  obtain ⟨-, c1, -⟩ := submoduleEqM (z := j ^ 4 * t ^ 2) (z' := b ^ 4 * t) ht (pow_mem hm 4) (hvImpl.add hy) (hv'.add hy') (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide))
    (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)) (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, neg_zero, sub_self])) b1Impl)
  obtain ⟨-, -, c3Impl⟩ := submoduleEqM (z := a ^ 4 * t ^ 2) (z' := i ^ 4 * t) ht (pow_mem hm 4) (hu.add hy) (hu'.add hy') (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide))
    (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)) (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, neg_zero, sub_self])) b2Impl)
  obtain ⟨ofNatCond, ofNatCond_2, dvdRflAlg⟩ := submoduleEqM (z := a + j ^ 2 * t ^ 2) (z' := b * t ^ 3 + i ^ 2 * t) ht
    (add_mem (add_mem (add_mem (add_mem hi hj) hd) (pow_mem ha 2)) (pow_mem hb 2)) hy hy' (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)) (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, neg_zero, sub_self])) e3Impl)
  refine ⟨j, hj, a, ha, b, hb, rfl, by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, neg_zero, sub_self])) ofNatCond, ?_, ?_, ?_, ?_⟩
  · rw [c1, ofNatCond_2]; linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, neg_zero, sub_self])) two
  · rw [c3Impl]; linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, neg_zero, sub_self])) two
  · rw [c1]; linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, neg_zero, sub_self])) two
  · rw [c3Impl, dvdRflAlg]; linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, neg_zero, sub_self])) two
theorem powIdentity_288 {f g m u u' : κ} (hf : G.H t 2 f) (hg : G.H t 2 g) (hm : m ∈ G.C) (hu : G.H t 3 u) (hu' : G.H t 3 u')
    (e : t ^ 3 * (m * t ^ 2 + f + t ^ 2 * g) = t ^ 7 * u + u') : ∃ j ∈ G.C, ∃ a ∈ G.C, ∃ b ∈ G.C,
      f = j * t ^ 2 + b ∧ g = a * t ^ 2 + (j + m) ∧ u = a ∧ u' = b * t ^ 3 := by
  obtain ⟨j, hj, a, ha, b, hb, rfl, rfl⟩ := powIdentity_334 hf hg hm hu hu' e
  exact ⟨j, hj, a, ha, b, hb, rfl, rfl, (submoduleEqM (z := a) (z' := b * t ^ 3) ht (zero_mem _) hu hu' (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | exact submoduleCompletion.H.comapIdentity (by assumption))); decide)) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide))
    (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev G.two, mul_zero, neg_zero, sub_self])) e)).2⟩
end submoduleCompletion
end Arithmetic.TwoAdicEighthPowers
end

/- Source module TwoAdicOcticApproximation.TwoFourNeZero -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Arithmetic.FourTermSeventhPowers

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
structure mvPowerSeries_2 (C : RealDepData K t) (μ π a δ s w b c r n Q : subringInProof_32 K t) : Prop extends matrixInProof_2 C μ (π ^ 2) a δ where
  hμ : pairedWronskianRatio μ < 1
  hπ : pairedWronskianRatio π < 1
  twoInProof_3 : addSubgroupLam π
  padicIntDistinct : addSubgroupLam w
  cbImpl : addSubgroupLam b
  cc : addSubgroupLam c
  valuationLtIsAlgebraic : subgroupEquiv 1 s
  grImpl : subgroupEquiv 1 r
  ha : a = 1 + (sumIffAeval K t) + π ^ 2 * (s + w)
  hs : pairedWronskianRatio (s ^ 2 - (sumIffAeval K t)) < 1
  hd : δ = b * (sumIffAeval K t) + c + π * r
  hb : b ^ 2 = 1 + π ^ 2 * b
  hc : c ^ 2 = 1 + π ^ 2 * w
  hQ : Q = s * (1 + (sumIffAeval K t)) + π * r * (sumIffAeval K t) + (w + c) * (sumIffAeval K t)
  hr : r ^ 2 = Q + n
  hn : pairedWronskianRatio (n ^ 2) ≤ max (pairedWronskianRatio (μ ^ 2)) (pairedWronskianRatio ((π ^ 2) ^ 2 * μ))

variable {C : RealDepData K t} {μ π a δ s w b c r n Q : subringInProof_32 K t}
theorem matrixInProof_2.freeAlgebraLePow (N : matrixInProof_2 C μ (π ^ 2) a δ) (hμ : pairedWronskianRatio μ < 1) (hπ : pairedWronskianRatio π < 1) (twoInProof_3 : addSubgroupLam π) (padicIntDistinct : addSubgroupLam w) (valuationLtIsAlgebraic : subgroupEquiv 1 s)
    (ha : a = 1 + (sumIffAeval K t) + π ^ 2 * (s + w)) (hs : pairedWronskianRatio (s ^ 2 - (sumIffAeval K t)) < 1) : ∃ b c r n Q, mvPowerSeries_2 C μ π a δ s w b c r n Q := by
  have subgroupEquiv_13 := N.subgroupEquiv_13
  obtain ⟨b, cbImpl, hb⟩ := C.powEqAdd_6 N.twoInProof_2
  obtain ⟨c, cc, hc⟩ := (show addSubgroupLam (1 + π ^ 2 * w) by (repeat' with_reducible first | assumption | exact addSubgroupLam.ackMembership | apply addSubgroupLam.add | apply addSubgroupLam.mul | apply addSubgroupLam.pow)).pNeNatDegree two_pos
  obtain ⟨tendstoGtAtTop, h0⟩ := N.distBound_4
  obtain ⟨m, hm, -⟩ := N.twoInProof_2.mulIdentity_10 (nonnegativeBound_2 four_ne_zero ((congrArg pairedWronskianRatio (h0.trans
    (show _ = (π ^ 2) ^ 4 * ((π ^ 2) ^ 4 * μ ^ 2 * tendstoGtAtTop) by ring))).trans_le (nonnegativeBound _ _)))
  have h1 : (m ^ 2) ^ 2 = ((π ^ 2) ^ 2 * μ) ^ 2 * tendstoGtAtTop :=
    mul_left_cancel₀ (pow_ne_zero 4 N.toOverBaseChange) (by rw [hm] at h0; linear_combination h0)
  obtain ⟨z, hz⟩ : ∃ z, (δ - b * (sumIffAeval K t) - c) ^ 2 = π ^ 2 * (s * (1 + (sumIffAeval K t)) + (δ - b * (sumIffAeval K t) - c) * (sumIffAeval K t) + (w + c) * (sumIffAeval K t) + (μ * z + m)) :=
    ⟨δ * a + μ ^ 3 * (π ^ 2) ^ 7 * (c ^ 2 + b ^ 2 * (sumIffAeval K t) ^ 2 + (sumIffAeval K t) + b * c * (sumIffAeval K t) - δ * (b * (sumIffAeval K t) + c)), by
      linear_combination hm + (1 + (sumIffAeval K t)) * ha - hc - (sumIffAeval K t) ^ 2 * hb +
        (c ^ 2 + b ^ 2 * (sumIffAeval K t) ^ 2 + (sumIffAeval K t) + b * c * (sumIffAeval K t) - δ * (b * (sumIffAeval K t) + c)) * N.two⟩
  obtain ⟨r, hr, -, grImpl⟩ := twoInProof_3.mulIdentity_10 (nonnegativeBound_2 two_ne_zero ((congrArg pairedWronskianRatio hz).trans_le (nonnegativeBound _ _)))
  refine ⟨b, c, r, μ * z + m, _, N, hμ, hπ, twoInProof_3, padicIntDistinct, cbImpl, cc, valuationLtIsAlgebraic, grImpl 1 (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul)); decide)), ha, hs, by linear_combination hr, hb, hc,
    rfl, mul_left_cancel₀ N.toOverBaseChange (by rw [hr] at hz; linear_combination hz), ?_⟩
  have h2 := nonnegativeBound_2 two_ne_zero ((congrArg pairedWronskianRatio h1).trans_le (nonnegativeBound _ _))
  rcases le_total (pairedWronskianRatio m) (pairedWronskianRatio μ) with h | h
  · refine le_max_of_le_left ?_
    rw [primrecSuccNonneg_2, primrecSuccNonneg_2]; exact pow_le_pow_left₀ (isOfFinOrderLeSpan _) (addGt_3 (nonnegativeBound _ _) h) 2
  · refine le_max_of_le_right (le_trans ?_ h2)
    rw [primrecSuccNonneg_2, primrecSuccNonneg_2]; exact pow_le_pow_left₀ (isOfFinOrderLeSpan _) (addGt_3 ((nonnegativeBound _ _).trans h) le_rfl) 2

namespace mvPowerSeries_2
variable (N : mvPowerSeries_2 C μ π a δ s w b c r n Q)
include N
omit [IsAlgClosed K]
theorem matrixGeneralLinearGroup_3 : subgroupEquiv 2 Q := by
  have := N.valuationLtIsAlgebraic; have := N.grImpl; have := N.twoInProof_3; have := N.padicIntDistinct; have := N.cc
  rw [N.hQ]; ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | exact subgroupEquiv.distBound_5 addSubgroupLam.ackMembership | apply subgroupEquiv.add | apply subgroupEquiv.mul)); decide)
theorem hw2Impl (L : List (ℕ × subringInProof_32 K t)) {l S y₀ y₁ : subringInProof_32 K t} (hL : L.Forall fun q => subgroupEquiv q.1 q.2) (cl : addSubgroupLam l)
    (h1 : pairedWronskianRatio (μ ^ 2) < pairedWronskianRatio l) (g₀ : subgroupEquiv 3 y₀) (g₁ : subgroupEquiv 3 y₁) (h : pairedWronskianRatio (Q ^ 4 * C.p - l * S - (sumIffAeval K t) ^ 7 * y₀ - y₁) < pairedWronskianRatio l) :
    ∃ R : KillingFormToSubmoduleCondition K t, R.SrcCompatAevalIffTgtData L ∧ ∃ y y', R.ValuationCondition 3 y ∧ R.ValuationCondition 3 y' ∧ ∀ v, R.ρ v S = R.T v ^ 7 * y v + y' v := by
  have := N.twoInProof_3; have := N.cbImpl; have := N.cc; have := C.gp
  have u := fun {f g : subringInProof_32 K t} => (N.twoInProof_2.pow 4).up (f := f) (g := g) (pow_ne_zero 4 N.tomatrixInProof_2.toOverBaseChange)
  refine N.tomatrixInProof_2.affineHeightGt L (π := (π ^ 2) ^ 4 * l) (y₀ := (π ^ 2) ^ 4 * y₀ + b ^ 8 * (sumIffAeval K t) * C.p)
    (y₁ := (π ^ 2) ^ 4 * y₁ + c ^ 8 * C.p) hL (by (repeat' with_reducible first | assumption | apply addSubgroupLam.mul | apply addSubgroupLam.pow))
    ((congrArg pairedWronskianRatio (by ring)).trans_lt (u ((nonnegativeBound_3 ((π ^ 2) ^ 4) _).trans_lt h1))) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.add | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | apply subgroupEquiv.add | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide)) ?_
  obtain ⟨B, _, ψ, hψ⟩ := tailGt (K := K) (t := t) ((isOfFinOrderLeSpan _).trans_lt (u h))
  have g1 := (hψ _).2 (u h)
  have g2 := (hψ _).2 (u h1)
  have continuousLinearMapInProof := congrArg ψ N.two
  rw [← hψ, show a * (1 + (sumIffAeval K t)) + π ^ 2 * δ * ((sumIffAeval K t) + μ * a) = c ^ 2 + b ^ 2 * (sumIffAeval K t) ^ 2 + 2 * (sumIffAeval K t) + π ^ 2 * (Q + μ * (δ * a)) by
    linear_combination (1 + (sumIffAeval K t)) * N.ha + π ^ 2 * (sumIffAeval K t) * N.hd - N.hc - (sumIffAeval K t) ^ 2 * N.hb - π ^ 2 * N.hQ]
  generalize δ * a = x
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at g1 g2 continuousLinearMapInProof ⊢
  have two : (2 : B) = 0 := by linear_combination continuousLinearMapInProof + ψ μ ^ 2 * ψ π ^ 8 * g2
  linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero])) g1 + ψ μ ^ 2 * ψ x ^ 4 * ψ C.p * g2
theorem subgroupEquivEqPow_2 {l S y y' : subringInProof_32 K t} (cl : addSubgroupLam l) (h1 : pairedWronskianRatio (μ ^ 2) < pairedWronskianRatio l) (h2 : pairedWronskianRatio ((π ^ 2) ^ 2 * μ) < pairedWronskianRatio l) (hy : subgroupEquiv 3 y)
    (hy' : subgroupEquiv 3 y') (h : pairedWronskianRatio ((s ^ 2 + (sumIffAeval K t) + π ^ 2 * s) ^ 4 * C.p - l ^ 2 * S - (sumIffAeval K t) ^ 7 * y - y') < pairedWronskianRatio (l ^ 2)) :
    ∃ u u', subgroupEquiv 3 u ∧ subgroupEquiv 3 u' ∧ ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v S = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have := N.twoInProof_3; have := N.padicIntDistinct; have := C.gp
  have u := fun {f g : subringInProof_32 K t} => (N.twoInProof_2.pow 8).up (f := f) (g := g) (pow_ne_zero 8 N.tomatrixInProof_2.toOverBaseChange)
  refine N.tomatrixInProof_2.logMax_2 (π := (π ^ 2) ^ 8 * l ^ 2) (y := (π ^ 2) ^ 8 * y + (sumIffAeval K t) * C.p)
    (y' := (π ^ 2) ^ 8 * y' + ((1 + π ^ 2 * w) ^ 8 + (π ^ 2) ^ 8 * (1 + π ^ 2 * w) ^ 4) * C.p) (by (repeat' with_reducible first | assumption | apply addSubgroupLam.mul | apply addSubgroupLam.pow))
    ((congrArg pairedWronskianRatio (by ring)).trans_lt (u ((nonnegativeBound_3 ((π ^ 2) ^ 4) _).trans_lt (nonnegativeStrictBound h2 h2.le)))) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.add | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.distBound_5 addSubgroupLam.ackMembership | apply subgroupEquiv.add | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide)) ?_
  obtain ⟨B, _, ψ, hψ⟩ := tailGt (K := K) (t := t) ((isOfFinOrderLeSpan _).trans_lt (u h))
  have g1 := (hψ _).2 (u h)
  have g2 := (hψ _).2 (u (nonnegativeStrictBound h1 h1.le))
  have continuousLinearMapInProof := congrArg ψ N.two
  rw [← hψ, show a = (sumIffAeval K t) + (1 + π ^ 2 * w) + π ^ 2 * s by linear_combination N.ha]
  generalize 1 + π ^ 2 * w = x
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at g1 g2 continuousLinearMapInProof ⊢
  have two : (2 : B) = 0 := by linear_combination continuousLinearMapInProof + g2
  linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero, sub_self])) g1
theorem submatrixInProof (R : KillingFormToSubmoduleCondition K t) (v : R.V) : R.ρ v C.x = R.T v := by
  rw [N.hx, map_add, map_mul, R.z N.hμ, zero_mul, add_zero]
theorem algebraMapEqSingle (R : KillingFormToSubmoduleCondition K t) (v : R.V) : R.ρ v C.z = 1 := by
  rw [N.hz, map_add, map_mul, R.z N.hμ, zero_mul, add_zero, map_one]
theorem residueEqZero (R : KillingFormToSubmoduleCondition K t) (v : R.V) : R.ρ v C.p = R.T v := by
  have := R.z C.speed v
  rwa [map_sub, map_mul, N.submatrixInProof, N.algebraMapEqSingle, mul_one, sub_eq_zero] at this
theorem submoduleInProof_2 (R : KillingFormToSubmoduleCondition K t) (v : R.V) : R.ρ v s ^ 2 = R.T v := by
  have := R.z N.hs v
  rwa [map_sub, map_pow, sub_eq_zero] at this
theorem small : pairedWronskianRatio (w + c) < 1 := by
  have z : subgroupEquiv 3 (0 : subringInProof_32 K t) := (subgroupEquiv.distBound_5 addSubgroupLam.aevalIff).mono (by decide)
  obtain ⟨R, -, y, y', hy, hy', e⟩ := N.hw2Impl [] (S := Q ^ 4 * C.p) trivial addSubgroupLam.ackMembership
    (by rw [nonnegativeEqOne, pow_two]; exact (nonnegativeBound _ _).trans_lt N.hμ) z z (by simp [evalEqZero_25, nonnegativeEqOne])
  refine (R.ker _).2 fun v => ?_
  have e1 := e v
  have h0 := KillingFormToSubmoduleCondition.comapIdentity (R := R) (N.padicIntDistinct.add N.cc) v
  have h1 := hy.1 v
  have h2 := hy'.1 v
  rw [N.hQ] at e1
  generalize w + c = h at *
  simp only [map_add, map_mul, map_pow, map_one] at e1
  rw [R.z N.hπ, N.residueEqZero] at e1
  have := submoduleCompletion.expLeNorm (x := R.ρ v h ^ 4 * R.T v) (y := y v + 1) (y' := y' v + R.T v ^ 3) (R.submoduleMembership_4 v) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.ackMembership | apply submoduleCompletion.H.add)); decide)) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | apply submoduleCompletion.H.add | apply submoduleCompletion.H.pow)); decide))
    (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev (R.G v).two, mul_zero, add_zero, neg_zero, sub_self])) e1 + (R.ρ v s ^ 2 + R.T v) * (1 + R.T v) ^ 4 * R.T v * N.submoduleInProof_2 R v)
  exact pow_eq_zero_iff four_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right (submoduleCompletion.detLogNeZero (R.submoduleMembership_4 v)))
theorem powIdentity_18 (R : KillingFormToSubmoduleCondition K t) (v : R.V) : R.ρ v Q ^ 2 = R.T v * (1 + R.T v) ^ 2 := by
  rw [N.hQ, map_add, map_add, map_mul, map_mul, map_mul, map_mul, R.z N.hπ, R.z N.small, map_add, map_one]
  linear_combination (1 + R.T v) ^ 2 * N.submoduleInProof_2 R v
theorem both {k k' j m : subringInProof_32 K t} (matrixInProof_23 : addSubgroupLam k) (computableInProof_146 : addSubgroupLam k') (cjImpl : addSubgroupLam j)
    (h : pairedWronskianRatio ((C.z ^ 8 - 1) * C.p - j * (k * (sumIffAeval K t) ^ 8 + k') * (C.x * C.z)) ≤ pairedWronskianRatio m) :
    pairedWronskianRatio ((sumIffAeval K t) * C.x' - C.x * C.t' - -(j * k) * C.x * (sumIffAeval K t)) ≤ pairedWronskianRatio m ∧ pairedWronskianRatio (C.z' - j * k' * C.z) ≤ pairedWronskianRatio m := by
  have := C.mvPolynomialInProof_10; have := C.existsIsUnitFactorial; have := C.subgroupEquiv_12; have := C.subgroupEquiv_8
  have h1 := (C.matrixInProof_104 (y := -(C.z * ((sumIffAeval K t) * C.x' - C.x * C.t' - -(j * k) * C.x * (sumIffAeval K t)))) (y' := C.x * (C.z' - j * k' * C.z))
    (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.existsCharZeroIsAlgClosed | apply subgroupEquiv.mul)); decide)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul)); decide))).trans ((congrArg pairedWronskianRatio (by rw [C.eighthPowerDifference]; ring)).trans_le h)
  rwa [nonnegativeIdentity, C.mvPolynomialIffMatrix fun R v => by rw [N.algebraMapEqSingle]; exact one_ne_zero,
    C.mvPolynomialIffMatrix fun R v => by rw [N.submatrixInProof]; exact submoduleCompletion.detLogNeZero (R.submoduleMembership_4 v), max_le_iff] at h1
end mvPowerSeries_2

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicOcticApproximation.AddSubgroupLamVal -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem addSubgroupLam.val {K F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t] {c : subringInProof_32 K t} (h : addSubgroupLam c) :
    ∃ k : K, (c : F) = algebraMap K F k ∧ pairedWronskianRatio c = ‖k‖ := by
  obtain ⟨k, e⟩ := h
  exact ⟨k, e, by rw [pairedWronskianRatio, e, ofRealEqComapIdentity]⟩

theorem oneInProof_2 : One := by
  intro K F _ _ _ _ _ _ D a la h2 hR hG hD
  have := hR.comapIdentity_2
  obtain ⟨C, hx, hz, -⟩ := hR.basicInProof h2
  have s1 : siImpl a = (C.z - 1 : subringInProof_32 K (a 1)) := by rw [siImpl, ← hz]; rfl
  have s2 : indepConditionFlow a = (C.x - sumIffAeval K (a 1) : subringInProof_32 K (a 1)) := by rw [indepConditionFlow, ← hx]; rfl
  obtain ⟨μ, twoInProof, hμ⟩ := primrecSuccNonneg_4 (C.z - 1) (C.x - sumIffAeval K (a 1))
  have m1 := (le_max_left _ _).trans hμ.ge
  have prodEqMul := (le_max_right _ _).trans hμ.ge
  have maxLeMaxRightMap : pairedWronskianRatio (2 : subringInProof_32 K (a 1)) < pairedWronskianRatio (μ ^ 4) := by
    rw [C.n2Impl, primrecSuccNonneg_2, ← pow_one (1 / 2 : ℝ), ← mvPolynomialEqPow_2 (1 / 4) 4 1 (by norm_num)]
    refine pow_lt_pow_left₀ (lt_of_not_ge fun b => hD ⟨?_, ?_⟩) (mPos_2 _).le four_ne_zero
    · rw [s1]; exact sqrtBoundLeRfl (m1.trans b)
    · rw [s2]; exact sqrtBoundLeRfl (prodEqMul.trans b)
  obtain ⟨φ, b, δ, N⟩ := C.dNotMemAdjoin twoInProof maxLeMaxRightMap.le m1 prodEqMul
  have twoInProof_2 := N.twoInProof_2
  have hφ : pairedWronskianRatio φ < 1 := by
    have := (twoInProof.pow 4).nonnegativeLtOne ((congrArg pairedWronskianRatio N.two.symm).trans_lt maxLeMaxRightMap)
    rw [primrecSuccNonneg_2] at this
    exact lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rwa [one_pow])
  have z1Impl : C.z - 1 = μ * b := by linear_combination N.hz
  have z2Impl : C.x - sumIffAeval K (a 1) = μ * (b + φ * δ) := by linear_combination N.hx
  rw [z1Impl] at s1 hμ
  rw [z2Impl] at s2 hμ
  obtain ⟨n, cn, hσ, hn⟩ : ∃ n, addSubgroupLam n ∧ pairedWronskianRatio (μ * b - n * (1 + sumIffAeval K (a 1))) < 1 ∧
      (n = 0 ∧ pairedWronskianRatio μ < 1 ∨ pairedWronskianRatio n = 1 ∧ pairedWronskianRatio (1 + n) = 1) := by
    rcases hG with ⟨v, v1, v2, v3, -⟩ | ⟨d1, d2⟩
    · rw [v1, s1] at v3
      refine ⟨toSubringInProof v v1.le, toSubringInProof_4 _ _, v3.isUnitIffEval h2 one_pos, Or.inr ⟨(nonnegativeEqNorm _ _).trans v1, ?_⟩⟩
      have e : pairedWronskianRatio (toSubringInProof v v1.le - 1 : subringInProof_32 K (a 1)) = 1 := by
        rw [← ofRealEqComapIdentity (t := a 1), map_sub, map_one] at v2; exact v2
      refine (nonnegativeIdentity_2 ?_).trans e
      rw [e, show 1 + toSubringInProof v v1.le - (toSubringInProof v v1.le - 1) = (2 : subringInProof_32 K (a 1)) by ring, C.n2Impl]; norm_num
    · rw [s1] at d1
      rw [s2] at d2
      refine ⟨0, addSubgroupLam.aevalIff, ?_, Or.inl ⟨rfl, hμ.trans_lt (max_lt (d1.isUnitIffEval h2 one_pos) (d2.isUnitIffEval h2 one_pos))⟩⟩
      rw [zero_mul, sub_zero]; exact d1.isUnitIffEval h2 one_pos
  obtain ⟨hm, v, c, g, s, comapIffValuation, cc, cg, normedFieldEqNorm, evalIdentity, hs⟩ := N.ackMembership hφ (fun h => (max_lt (twoInProof.valuationStrictBound_2 N.valueNeZero_2 h)
    (twoInProof.valuationStrictBound_2 N.valueNeZero_2 (nonnegativeLtR h ((nonnegativeBound _ _).trans_lt hφ)))).ne hμ.symm) cn hσ hn
  obtain ⟨j, cjImpl, argInProof⟩ := (show addSubgroupLam ((v - φ * (c + g)) * (1 + μ * (v - φ * g))) by (repeat' with_reducible first | assumption | exact addSubgroupLam.ackMembership | apply addSubgroupLam.add | apply addSubgroupLam.intermediateFieldGt | apply addSubgroupLam.mul)).pNeNatDegree two_pos
  have hj : pairedWronskianRatio (j ^ 2 - v) < 1 := (congrArg pairedWronskianRatio (by rw [argInProof]; ring)).trans_lt
    (nonnegativeLtR_2 ((nonnegativeBound μ ((v - φ * (c + g)) * (v - φ * g))).trans_lt hm) ((nonnegativeBound φ (c + g)).trans_lt hφ))
  have matrixCons : pairedWronskianRatio j = 1 := by
    have := (nonnegativeIdentity_2 (hj.trans_eq normedFieldEqNorm.symm)).trans normedFieldEqNorm
    rw [primrecSuccNonneg_2] at this
    exact (pow_eq_one_iff_of_nonneg (isOfFinOrderLeSpan _) two_ne_zero).1 this
  obtain ⟨i, condInr, -⟩ := cjImpl.mulIdentity_10 (g := 1) (nonnegativeEqOne.trans matrixCons.symm).le
  have minAnalyticAt : pairedWronskianRatio (v - φ * (c + g)) = 1 := (nonnegativeIdentity_2 (by
    rw [normedFieldEqNorm, sub_sub_cancel_left, nonnegativeIdentity]; exact (nonnegativeBound _ _).trans_lt hφ)).trans normedFieldEqNorm
  have n1 : pairedWronskianRatio (μ * (v - φ * (c + g))) = pairedWronskianRatio μ := by rw [twoInProof.primrecSuccNonneg_3, minAnalyticAt, mul_one]
  have n2Impl : pairedWronskianRatio (μ * φ * j) = pairedWronskianRatio (μ * φ) := by rw [(twoInProof.mul twoInProof_2).primrecSuccNonneg_3, matrixCons, mul_one]
  obtain ⟨α, a1, a2⟩ := (show addSubgroupLam (μ * φ ^ 2) by (repeat' with_reducible first | assumption | apply addSubgroupLam.mul | apply addSubgroupLam.pow)).val
  obtain ⟨v₁, b1Impl, b2Impl⟩ := (show addSubgroupLam (μ * (v - φ * (c + g))) by (repeat' with_reducible first | assumption | apply addSubgroupLam.add | apply addSubgroupLam.intermediateFieldGt | apply addSubgroupLam.mul)).val
  obtain ⟨v₂, c1, -⟩ := (show addSubgroupLam (μ * (v - φ * g)) by (repeat' with_reducible first | assumption | apply addSubgroupLam.intermediateFieldGt | apply addSubgroupLam.mul)).val
  obtain ⟨ρ, d1, d2⟩ := (show addSubgroupLam (μ * φ * j) by (repeat' with_reducible first | assumption | apply addSubgroupLam.mul)).val
  have inj := (algebraMap K F).injective
  refine ⟨α, v₁, v₂, ρ, (i * s : subringInProof_32 K (a 1)), inj ?_, ?_, ?_, ?_, inj ?_, ?_, leRflSqrtBound ?_, sqrtBoundLeRfl ?_⟩
  · rw [map_pow, map_ofNat, ← a1]
    exact (congrArg Subtype.val (show (μ * φ ^ 2) ^ 4 = 2 by linear_combination -N.two)).trans
      (map_ofNat (subringInProof_32 K (a 1)).subtype 2)
  · rw [← a2, ← b2Impl, n1]; exact twoInProof.valuationStrictBound_2 N.valueNeZero_2 ((congrArg pairedWronskianRatio (pow_two φ)).trans_lt ((nonnegativeBound _ _).trans_lt hφ))
  · rw [← b2Impl, n1]; exact hm
  · rw [← d2, n2Impl, ← ofRealEqComapIdentity (t := a 1), map_sub, ← b1Impl, ← c1]
    exact (congrArg pairedWronskianRatio (show μ * (v - φ * (c + g)) - μ * (v - φ * g) = μ * φ * -c by ring)).trans_le (nonnegativeBound _ _)
  · rw [map_pow, map_mul, map_mul, map_add, map_one, ← a1, ← b1Impl, ← c1, ← d1]
    exact congrArg Subtype.val (show (μ * φ * j) ^ 2 = μ * φ ^ 2 * (μ * (v - φ * (c + g))) * (1 + μ * (v - φ * g)) by
      linear_combination μ ^ 2 * φ ^ 2 * argInProof)
  · rw [s1, ← b1Impl, ← c1, ← d1]
    exact congrArg Subtype.val (show μ * b = μ * (v - φ * (c + g)) * sumIffAeval K (a 1) + μ * (v - φ * g) + μ * φ * j * (i * s) by
      linear_combination μ * evalIdentity + μ * φ * s * condInr)
  · exact (congrArg pairedWronskianRatio (show (i * s) ^ 2 - sumIffAeval K (a 1) = i ^ 2 * (s ^ 2 - v * sumIffAeval K (a 1) - (j ^ 2 - v) * sumIffAeval K (a 1)) by
      linear_combination -(1 + j * i) * sumIffAeval K (a 1) * condInr)).trans_lt
      ((nonnegativeBound_3 _ _).trans_lt (nonnegativeLtR_2 hs ((nonnegativeBound _ _).trans_lt hj)))
  · rw [s1, s2, ← d2, n2Impl]
    exact (congrArg pairedWronskianRatio (show μ * (b + φ * δ) - μ * b = μ * φ * δ by ring)).trans_le (nonnegativeBound _ _)

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicOcticApproximation.TermT3 -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Arithmetic.FourTermSeventhPowers

theorem powIdentity_1114 {B : Type} [CommRing B] {w p q k l r s a c t X Y D : B} (h2 : w ^ 8 = 2)
    (ha : a ^ 2 + k * t ^ 2 - w ^ 2 * p * c = w ^ 14 * r) (hc : c ^ 2 + l - w ^ 2 * q * (a * t) = w ^ 14 * s)
    (e : a ^ 8 + 1 = t ^ 8 + c ^ 8) (hX : X = p ^ 4 - l ^ 2) (hY : Y = q ^ 4 - k ^ 2) (hD : D = k * p ^ 2 - l * q ^ 2) :
    ∃ W₁ W₂ W₃ flatSndOfIsPullbackScheme, -(k ^ 4 + 1 + w ^ 8 * k ^ 2 * Y) * t ^ 8 + (l ^ 4 + 1 + w ^ 8 * l ^ 2 * X) +
      -(w ^ 12 * (3 * k * l + p ^ 2 * q ^ 2) * D) * t ^ 4 + -(q * (w ^ 14 * (p ^ 2 * Y - w ^ 8 * k * D))) * (a * t ^ 5) +
      w ^ 18 * k * p * Y * (c * t ^ 6) + -(w ^ 18 * l * q * X) * (a * t) +
      p * (w ^ 14 * (q ^ 2 * X + w ^ 8 * l * D)) * (c * t ^ 2) + -(p * q * (w ^ 24 * D)) * (a * c * t ^ 3) =
      -(w ^ 26 * (Y * W₁ + X * W₂) + w ^ 34 * D * W₃ + w ^ 36 * flatSndOfIsPullbackScheme) := by
  subst hX hY hD
  refine ⟨-c*p*r*t^4*w^6 + k*r*t^6*w^4 - p^2*s*t^4, a*q*s*t*w^6 - l*s*w^4 + q^2*r*t^2, k*s*t^4 + l*r*t^2,
    3*k^2*r^2*t^4 - 3*l^2*s^2 + p*(3*c*l*q^2*s*t^2 + p*(-3*a*k*q*r*t^3 + p*(-c*k*s*t^2 - c*l*r +
      p*s^2))) + q^3*(a*k*s*t^5 + a*l*r*t^3 - q*r^2*t^4) + w^2*(p*(a*c*p^2*q*r*t - a*c*q^3*s*t^3) +
      w^2*(p*(c*k^2*r*t^4 - 3*l*p*r^2) + q*(-a*l^2*s*t + 3*k*q*s^2*t^4) + w^2*(-k*l*q^2*s*t^4 +
      p*(-3*c*q^2*s^2*t^2 + p*(3*a*q*r^2*t + k*l*r*t^2)) + w^4*(3*a*l*q*s^2*t - 3*c*k*p*r^2*t^2 +
      w^2*(-3*k*p^2*r*s*t^2 + 3*l*q^2*r*s*t^2 + w^2*(-a*q^3*r*s*t^3 + c*p^3*r*s + w^4*(3*p^2*r^2*s -
      3*q^2*r*s^2*t^2 + w^2*(r^4 - s^4 + w^2*(-k*r^3*t^2 + l*s^3 + w^2*(-a*q*s^3*t + c*p*r^3)))))))))), ?_⟩
  have h1 := FamImpl.powIdentity_322 (a := a) (c := c) (A := -k * t ^ 2 + w ^ 14 * r) (B := -l + w ^ 14 * s) (x := w ^ 2 * p)
    (y := w ^ 2 * q) (b := t) (d := 1) (by linear_combination ha) (by linear_combination hc)
  have h3 := FamImpl.powIdentity_359 (a := a) (c := c) (A := -k * t ^ 2 + w ^ 14 * r) (B := -l + w ^ 14 * s) (x := w ^ 2 * p)
    (y := w ^ 2 * q) (b := t) (d := 1) (by linear_combination ha) (by linear_combination hc)
  linear_combination e - h1 + h3 - (-k^4*t^8 + l^4 + w^2*(-2*a*l^3*q*t + 2*c*k^3*p*t^6 + w^2*(3*k^2*l*p^2*t^4 - 3*k*l^2*q^2*t^4 +
      w^2*(2*a*k*l*q^3*t^5 + p*(3*c*l^2*q^2*t^2 + p*(-3*a*k^2*q*t^5 - 2*c*k*l*p*t^2)) + w^2*(p*(2*a*c*k*p^2*q*t^3 -
      2*a*c*l*q^3*t^3) + w^2*(-a*l^3*q*t + p*(a*l*p^3*q*t + c*k^3*t^6 - c*k*q^4*t^6) + w^4*(a*k*l*q^3*t^5 +
      2*k^3*r*t^6 - 2*l^3*s + p*(c*l^2*q^2*t^2 + p*(-a*k^2*q*t^5 - c*k*l*p*t^2)) + w^2*(6*a*l^2*q*s*t +
      p*(a*c*k*p^2*q*t^3 - a*c*l*q^3*t^3 - 6*c*k^2*r*t^4) + w^2*(p^2*(-3*k^2*s*t^4 - 6*k*l*r*t^2) +
      q^2*(6*k*l*s*t^4 + 3*l^2*r*t^2) + w^2*(p*(-6*c*l*q^2*s*t^2 + p*(6*a*k*q*r*t^3 + p*(2*c*k*s*t^2 +
      2*c*l*r))) + q^3*(-2*a*k*s*t^5 - 2*a*l*r*t^3) + w^2*(k^3*r*t^6 - k*q^4*r*t^6 - l^3*s + p*(2*a*c*q^3*s*t^3 +
      p^2*(-2*a*c*q*r*t + l*p*s)) + w^2*(3*a*l^2*q*s*t + p*(-a*p^3*q*s*t - 3*c*k^2*r*t^4 + c*q^4*r*t^4) +
      w^2*(p^2*(-k^2*s*t^4 - 3*k*l*r*t^2) + q^2*(3*k*l*s*t^4 + l^2*r*t^2) + w^2*(-3*k^2*r^2*t^4 +
      3*l^2*s^2 + p*(-3*c*l*q^2*s*t^2 + p*(3*a*k*q*r*t^3 + p*(c*k*s*t^2 + c*l*r))) + q^3*(-a*k*s*t^5 -
      a*l*r*t^3) + w^2*(-6*a*l*q*s^2*t + p*(-a*c*p^2*q*r*t + a*c*q^3*s*t^3 + 6*c*k*r^2*t^2) +
      w^2*(p*(-c*k^2*r*t^4 + p*r*(6*k*s*t^2 + 3*l*r)) + q*(a*l^2*s*t + q*(-3*k*s^2*t^4 - 6*l*r*s*t^2)) +
      w^2*(p*(3*c*q^2*s^2*t^2 + p*(-3*a*q*r^2*t - 2*c*p*r*s - k*l*r*t^2)) + q^2*(2*a*q*r*s*t^3 +
      k*l*s*t^4) + w^4*(-3*a*l*q*s^2*t + 3*c*k*p*r^2*t^2 + w^2*(3*k*p^2*r*s*t^2 - 3*l*q^2*r*s*t^2 +
      w^2*(a*q^3*r*s*t^3 - c*p^3*r*s + 2*k*r^3*t^2 - 2*l*s^3 + w^2*(2*a*q*s^3*t - 2*c*p*r^3 +
      w^2*(-3*p^2*r^2*s + 3*q^2*r*s^2*t^2 + w^4*(k*r^3*t^2 - l*s^3 + w^2*(a*q*s^3*t - c*p*r^3)))))))))))))))))))))))) * h2
theorem submoduleCompletion.xIdentity_174 {κ : Type} [Field κ] {G : submoduleCompletion κ} {t : κ} (ht : t ∉ G.C) (L : List κ) (h : ∀ x ∈ L, x ∈ G.C) :
    G.H t L.length (L.foldr (fun c x => c + t * x) 0) ∧ (L.foldr (fun c x => c + t * x) 0 = 0 → ∀ x ∈ L, x = 0) := by
  induction L with
  | nil => exact ⟨submoduleCompletion.H.comapIdentity (zero_mem _), fun _ _ h => nomatch h⟩
  | cons c L ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨h1, h3⟩ := ih h.2
    refine ⟨((submoduleCompletion.H.comapIdentity h.1).add (submoduleCompletion.H.sumIffAeval.mul h1)).mono (by simp [add_comm]), fun e => ?_⟩
    rw [List.foldr_cons] at e
    obtain ⟨b1Impl, b2Impl⟩ := submoduleCompletion.zero' ht h.1 h1 (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev G.two, mul_zero, neg_zero])) e)
    exact List.forall_mem_cons.2 ⟨b1Impl, h3 b2Impl⟩

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
theorem addSubgroupLam.xLeY {c f g : subringInProof_32 K t} (h : addSubgroupLam c) (h0 : c ≠ 0) (a : pairedWronskianRatio (c * f) ≤ pairedWronskianRatio (c * g)) : pairedWronskianRatio f ≤ pairedWronskianRatio g :=
  le_of_not_gt fun b => a.not_gt (h.up h0 b)
theorem addSubgroupLam.xLePow_3 {c f g : subringInProof_32 K t} (h : addSubgroupLam c) (a : pairedWronskianRatio f ≤ pairedWronskianRatio g) : pairedWronskianRatio (c * f) ≤ pairedWronskianRatio (c * g) := by
  rw [h.primrecSuccNonneg_3, h.primrecSuccNonneg_3]; exact mul_le_mul_of_nonneg_left a (isOfFinOrderLeSpan _)
theorem addSubgroupLam.detNeAlgebraMap {c : subringInProof_32 K t} (h : addSubgroupLam c) (h1 : pairedWronskianRatio c = 1) (g : subringInProof_32 K t) : pairedWronskianRatio (c * g) = pairedWronskianRatio g := by rw [h.primrecSuccNonneg_3, h1, one_mul]
theorem RealDepData.mulEqInr (C : RealDepData K t) {μ a b ρ htFinrankBound c0 ofNatCond valuePos_6 connInProof_2 x1 z2Impl xz : subringInProof_32 K t} (twoInProof : addSubgroupLam μ) (valueNeZero_2 : μ ≠ 0) (hμ : pairedWronskianRatio μ < 1)
    (hz : C.z = 1 + μ * a) (hx : C.x = (sumIffAeval K t) + μ * b) (ha : pairedWronskianRatio (a - (1 + (sumIffAeval K t))) < 1) (hb : pairedWronskianRatio (b - (1 + (sumIffAeval K t))) < 1)
    (h8Impl : addSubgroupLam htFinrankBound) (h0 : addSubgroupLam c0) (h4 : addSubgroupLam ofNatCond) (h5 : addSubgroupLam valuePos_6) (h6Impl : addSubgroupLam connInProof_2) (h1 : addSubgroupLam x1) (h2 : addSubgroupLam z2Impl) (h3 : addSubgroupLam xz)
    (h : pairedWronskianRatio (htFinrankBound * (sumIffAeval K t) ^ 8 + c0 + ofNatCond * (sumIffAeval K t) ^ 4 + valuePos_6 * (C.x * (sumIffAeval K t) ^ 5) + connInProof_2 * (C.z * (sumIffAeval K t) ^ 6) + x1 * (C.x * (sumIffAeval K t)) +
      z2Impl * (C.z * (sumIffAeval K t) ^ 2) + xz * (C.x * C.z * (sumIffAeval K t) ^ 3)) ≤ pairedWronskianRatio (μ * ρ)) :
    pairedWronskianRatio htFinrankBound ≤ pairedWronskianRatio ρ ∧ pairedWronskianRatio c0 ≤ pairedWronskianRatio ρ ∧ pairedWronskianRatio valuePos_6 ≤ pairedWronskianRatio ρ ∧ pairedWronskianRatio z2Impl ≤ pairedWronskianRatio ρ ∧ pairedWronskianRatio xz ≤ pairedWronskianRatio ρ := by
  obtain ⟨R, -⟩ := C.red [] trivial
  have all : ∀ {P : Fin 8 → Prop}, P 0 → P 1 → P 2 → P 3 → P 4 → P 5 → P 6 → P 7 → ∀ i, P i :=
    fun a0 a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 i => by
      fin_cases i
      exacts [a0, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7]
  have key := fun i => (nonnegativeBound_9 R ![(sumIffAeval K t) ^ 8, 1, (sumIffAeval K t) ^ 4, C.z * (sumIffAeval K t) ^ 6, C.z * (sumIffAeval K t) ^ 2, (b - a * (sumIffAeval K t)) * (sumIffAeval K t) ^ 5, (b - a * (sumIffAeval K t)) * (sumIffAeval K t),
    (a * (sumIffAeval K t) + b + μ * a * b) * (sumIffAeval K t) ^ 3] R.root (fun y m e => by
      rw [Fin.sum_univ_eight] at e
      have e' : y 0 * R.ρ _ ((sumIffAeval K t) ^ 8) + y 1 * R.ρ _ 1 + y 2 * R.ρ _ ((sumIffAeval K t) ^ 4) + y 3 * R.ρ _ (C.z * (sumIffAeval K t) ^ 6) +
        y 4 * R.ρ _ (C.z * (sumIffAeval K t) ^ 2) + y 5 * R.ρ _ ((b - a * (sumIffAeval K t)) * (sumIffAeval K t) ^ 5) + y 6 * R.ρ _ ((b - a * (sumIffAeval K t)) * (sumIffAeval K t)) +
        y 7 * R.ρ _ ((a * (sumIffAeval K t) + b + μ * a * b) * (sumIffAeval K t) ^ 3) = 0 := e
      have a1 := R.z ha R.root
      have a2 := R.z hb R.root
      rw [hz] at e'
      simp only [map_add, map_sub, map_mul, map_pow, map_one] at e' a1 a2
      rw [R.z hμ, sub_eq_zero.1 a1, sub_eq_zero.1 a2] at e'
      have b1Impl := (submoduleCompletion.xIdentity_174 (R.submoduleMembership_4 R.root) [y 1, y 6, y 4, y 6 + y 7, y 2, y 5 + y 7, y 3, y 5, y 0] (by
        simp only [List.forall_mem_cons]
        exact ⟨m 1, m 6, m 4, add_mem (m 6) (m 7), m 2, add_mem (m 5) (m 7), m 3, m 5, m 0, fun _ h => nomatch h⟩)).2 (by
        simp only [List.foldr]
        linear_combination (norm := (ring_nf; simp (disch := decide) only [ev (R.G R.root).two, mul_zero, add_zero, sub_self])) e')
      simp only [List.forall_mem_cons] at b1Impl
      obtain ⟨b1Impl, phiInProof, b4Impl, phiInProof_2, b2Impl, -, b3Impl, pointSubmoduleLePow, b0Impl, -⟩ := b1Impl
      exact all b0Impl b1Impl b2Impl b3Impl b4Impl pointSubmoduleLePow phiInProof (by rwa [phiInProof, zero_add] at phiInProof_2))
    ![htFinrankBound, c0, ofNatCond + xz, connInProof_2 + valuePos_6, z2Impl + x1, μ * valuePos_6, μ * x1, μ * xz]
    (all h8Impl h0 (h4.add h3) (h6Impl.add h5) (h2.add h1) (twoInProof.mul h5) (twoInProof.mul h1) (twoInProof.mul h3)) i).trans
    ((congrArg pairedWronskianRatio (by
      rw [Fin.sum_univ_eight]
      show htFinrankBound * (sumIffAeval K t) ^ 8 + c0 * 1 + (ofNatCond + xz) * (sumIffAeval K t) ^ 4 + (connInProof_2 + valuePos_6) * (C.z * (sumIffAeval K t) ^ 6) + (z2Impl + x1) * (C.z * (sumIffAeval K t) ^ 2) +
        μ * valuePos_6 * ((b - a * (sumIffAeval K t)) * (sumIffAeval K t) ^ 5) + μ * x1 * ((b - a * (sumIffAeval K t)) * (sumIffAeval K t)) + μ * xz * ((a * (sumIffAeval K t) + b + μ * a * b) * (sumIffAeval K t) ^ 3) = _
      rw [hx, hz]; ring)).trans_le h)
  have k4 : pairedWronskianRatio (z2Impl + x1) ≤ pairedWronskianRatio (μ * ρ) := key 4
  exact ⟨(key 0).trans (nonnegativeBound_3 _ _), (key 1).trans (nonnegativeBound_3 _ _), twoInProof.xLeY valueNeZero_2 (key 5),
    (congrArg pairedWronskianRatio (by ring)).trans_le (nonnegativeLeR (k4.trans (nonnegativeBound_3 _ _)) (twoInProof.xLeY valueNeZero_2 (key 6))), twoInProof.xLeY valueNeZero_2 (key 7)⟩
theorem matrixSubfield {c : subringInProof_32 K t} {n : ℕ} (hn : n ≠ 0) (h : c ^ n = 1) : pairedWronskianRatio c = 1 :=
  (pow_eq_one_iff_of_nonneg (isOfFinOrderLeSpan c) hn).1 (by rw [← primrecSuccNonneg_2, h, nonnegativeEqOne])
theorem RealDepData.isIntegralLeNorm (C : RealDepData K t) {u c r : subringInProof_32 K t} (isUnitComap : addSubgroupLam u) (cc : addSubgroupLam c) (h1 : pairedWronskianRatio c = 1)
    (h : pairedWronskianRatio (u ^ 2 - c ^ 2) ≤ pairedWronskianRatio (2 * r)) : ∃ d, addSubgroupLam d ∧ d ^ 2 = c ^ 2 ∧ pairedWronskianRatio (u - d) ≤ pairedWronskianRatio r := by
  have key : ∀ d, addSubgroupLam d → d ^ 2 = c ^ 2 → pairedWronskianRatio (2 : subringInProof_32 K t) ≤ pairedWronskianRatio (u + d) → pairedWronskianRatio (u - d) ≤ pairedWronskianRatio r := fun d cd e b => by
    rw [← e, show u ^ 2 - d ^ 2 = (u + d) * (u - d) by ring, (isUnitComap.add cd).primrecSuccNonneg_3, (addSubgroupLam.contDiffAtEqFderiv_2 2).primrecSuccNonneg_3] at h
    exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right b (isOfFinOrderLeSpan _)).trans h) (nonnegativePos C.valueNeZero_38)
  rcases le_or_gt (pairedWronskianRatio (2 : subringInProof_32 K t)) (pairedWronskianRatio (u + c)) with b | b
  · exact ⟨c, cc, rfl, key c cc rfl b⟩
  · refine ⟨-c, cc.existsCharZeroIsAlgClosed, neg_sq c, key _ cc.existsCharZeroIsAlgClosed (neg_sq c) (le_of_not_gt fun b' => ?_)⟩
    have := nonnegativeLtR_2 b b'
    rw [show u + c - (u + -c) = c * 2 by ring, cc.detNeAlgebraMap h1] at this
    exact this.false
variable [IsAlgClosed K]
theorem RealDepData.zeta (C : RealDepData K t) {w k : subringInProof_32 K t} (h2 : w ^ 8 = 2) (matrixInProof_23 : addSubgroupLam k) (h : pairedWronskianRatio (k ^ 4 + 1) ≤ pairedWronskianRatio (w ^ 27)) :
    ∃ z, addSubgroupLam z ∧ z ^ 8 = -1 ∧ pairedWronskianRatio (k ^ 2 - z ^ 4) ≤ pairedWronskianRatio (w ^ 19) ∧ pairedWronskianRatio (k - z ^ 2) ≤ pairedWronskianRatio (w ^ 11) := by
  obtain ⟨i, ci, hi⟩ := (addSubgroupLam.ackMembership.existsCharZeroIsAlgClosed : addSubgroupLam (-1 : subringInProof_32 K t)).pNeNatDegree two_pos
  obtain ⟨i', ci', e1, b1Impl⟩ := C.isIntegralLeNorm (r := w ^ 19) (matrixInProof_23.pow 2) ci (matrixSubfield four_ne_zero (by linear_combination (i ^ 2 - 1) * hi))
    (((congrArg pairedWronskianRatio (by linear_combination -hi)).trans_le h).trans_eq (congrArg pairedWronskianRatio (by linear_combination w ^ 19 * h2)))
  obtain ⟨j, cjImpl, rfl⟩ := ci'.pNeNatDegree two_pos
  rw [hi] at e1
  obtain ⟨j', coreCondition_6, e2, b2Impl⟩ := C.isIntegralLeNorm (r := w ^ 11) matrixInProof_23 cjImpl
    (matrixSubfield (n := 8) (by norm_num) (by linear_combination (j ^ 4 - 1) * e1))
    (b1Impl.trans_eq (congrArg pairedWronskianRatio (by linear_combination w ^ 11 * h2)))
  obtain ⟨z, zeroLocusGt, rfl⟩ := coreCondition_6.pNeNatDegree two_pos
  exact ⟨z, zeroLocusGt, by linear_combination e1 + (z ^ 4 + j ^ 2) * e2,
    (congrArg pairedWronskianRatio (by linear_combination -e2)).trans_le b1Impl, b2Impl⟩
theorem RealDepData.fullEqSingle (C : RealDepData K t) {μ a b w p q k l r s : subringInProof_32 K t} (twoInProof : addSubgroupLam μ) (hz : C.z = 1 + μ * a) (hx : C.x = (sumIffAeval K t) + μ * b)
    (ha : pairedWronskianRatio (a - (1 + (sumIffAeval K t))) < 1) (hb : pairedWronskianRatio (b - (1 + (sumIffAeval K t))) < 1) (padicIntDistinct : addSubgroupLam w) (h2 : w ^ 8 = 2) (hZDistinct_2 : pairedWronskianRatio μ = pairedWronskianRatio w) (cp : addSubgroupLam p)
    (isAdicCompleteIdeal : addSubgroupLam q) (matrixInProof_23 : addSubgroupLam k) (cl : addSubgroupLam l) (valuationIdentity_7 : pairedWronskianRatio p = 1) (instValuationSubringMax : pairedWronskianRatio q = 1)
    (h1 : C.x ^ 2 + k * (sumIffAeval K t) ^ 2 - w ^ 2 * p * C.z = w ^ 14 * r) (h3 : C.z ^ 2 + l - w ^ 2 * q * (C.x * (sumIffAeval K t)) = w ^ 14 * s) :
    ∃ z1Impl z2Impl al e1 e2, addSubgroupLam z1Impl ∧ addSubgroupLam z2Impl ∧ addSubgroupLam al ∧ addSubgroupLam e1 ∧ addSubgroupLam e2 ∧ z1Impl ^ 8 = -1 ∧ z2Impl ^ 8 = -1 ∧ al ^ 4 = 2 ∧
      pairedWronskianRatio (al * e1) < pairedWronskianRatio (2 : subringInProof_32 K t) ∧ pairedWronskianRatio (al * e2) < pairedWronskianRatio (2 : subringInProof_32 K t) ∧
      pairedWronskianRatio (C.x ^ 2 + (z1Impl * (sumIffAeval K t)) ^ 2 - al * (C.z * z2Impl) - e1 * (C.z * z2Impl)) < pairedWronskianRatio (2 * al) ∧
      pairedWronskianRatio (C.z ^ 2 + z2Impl ^ 2 - al * (C.x * (z1Impl * (sumIffAeval K t))) - e2 * (C.x * (z1Impl * (sumIffAeval K t)))) < pairedWronskianRatio (2 * al) := by
  have finsuppStrictBound : w ≠ 0 := by rintro rfl; exact C.valueNeZero_38 (by simpa using h2.symm)
  have hw : pairedWronskianRatio w < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← primrecSuccNonneg_2, h2, C.n2Impl]; norm_num)
  obtain ⟨X, hX⟩ : ∃ X, X = p ^ 4 - l ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = q ^ 4 - k ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = k * p ^ 2 - l * q ^ 2 := ⟨_, rfl⟩
  have mvPolynomialBound_4 : addSubgroupLam X := by rw [hX]; (repeat' with_reducible first | assumption | apply addSubgroupLam.intermediateFieldGt | apply addSubgroupLam.pow)
  have ratFunc_6 : addSubgroupLam Y := by rw [hY]; (repeat' with_reducible first | assumption | apply addSubgroupLam.intermediateFieldGt | apply addSubgroupLam.pow)
  have continuousGtFderiv : addSubgroupLam D := by rw [hD]; (repeat' with_reducible first | assumption | apply addSubgroupLam.intermediateFieldGt | apply addSubgroupLam.mul | apply addSubgroupLam.pow)
  obtain ⟨W₁, W₂, W₃, flatSndOfIsPullbackScheme, e⟩ := powIdentity_1114 h2 h1 h3 C.eq hX hY hD
  have mono : ∀ {x : subringInProof_32 K t} (i j n : ℕ) (y : subringInProof_32 K t), pairedWronskianRatio x ≤ pairedWronskianRatio (w ^ i) → n ≤ j + i → pairedWronskianRatio (w ^ j * x * y) ≤ pairedWronskianRatio (w ^ n) :=
    fun i j n y h hn => ((nonnegativeBound _ _).trans ((padicIntDistinct.pow j).xLePow_3 h)).trans (by
      rw [← pow_add, primrecSuccNonneg_2, primrecSuccNonneg_2]; exact pow_le_pow_of_le_one (isOfFinOrderLeSpan _) hw.le hn)
  have z0 : ∀ x : subringInProof_32 K t, pairedWronskianRatio x ≤ pairedWronskianRatio (w ^ 0) := fun x => by rw [pow_zero, nonnegativeEqOne]; exact succGt x
  have step : ∀ i j n, n + 25 ≤ 26 + i → n + 25 ≤ 34 + j → n + 25 ≤ 36 + 0 → pairedWronskianRatio X ≤ pairedWronskianRatio (w ^ i) → pairedWronskianRatio Y ≤ pairedWronskianRatio (w ^ i) →
      pairedWronskianRatio D ≤ pairedWronskianRatio (w ^ j) → pairedWronskianRatio X ≤ pairedWronskianRatio (w ^ (n + 8)) ∧ pairedWronskianRatio Y ≤ pairedWronskianRatio (w ^ (n + 8)) ∧ pairedWronskianRatio D ≤ pairedWronskianRatio (w ^ n) ∧
        pairedWronskianRatio (k ^ 4 + 1) ≤ pairedWronskianRatio (w ^ (n + 16)) ∧ pairedWronskianRatio (l ^ 4 + 1) ≤ pairedWronskianRatio (w ^ (n + 16)) := fun i j n a1 a2 a3 mvPolynomialBound_3 toNNRealInProof_4 derivOfComplex => by
    obtain ⟨aclInProof, b0Impl, pointSubmoduleLePow, b2Impl, b3Impl⟩ := C.mulEqInr (ρ := w ^ (n + 24)) twoInProof (nonnegativeNeZero ((nonnegativePos finsuppStrictBound).trans_eq hZDistinct_2.symm)) (hZDistinct_2.trans_lt hw)
      hz hx ha hb (by (repeat' with_reducible first | assumption | exact addSubgroupLam.ackMembership | apply addSubgroupLam.add | apply addSubgroupLam.existsCharZeroIsAlgClosed | apply addSubgroupLam.mul | apply addSubgroupLam.pow)) (by (repeat' with_reducible first | assumption | exact addSubgroupLam.ackMembership | apply addSubgroupLam.add | apply addSubgroupLam.mul | apply addSubgroupLam.pow)) (by (repeat' with_reducible first | assumption | apply addSubgroupLam.add | apply addSubgroupLam.existsCharZeroIsAlgClosed | apply addSubgroupLam.mul | apply addSubgroupLam.pow | exact addSubgroupLam.contDiffAtEqFderiv_2 _)) (by (repeat' with_reducible first | assumption | apply addSubgroupLam.intermediateFieldGt | apply addSubgroupLam.existsCharZeroIsAlgClosed | apply addSubgroupLam.mul | apply addSubgroupLam.pow)) (by (repeat' with_reducible first | assumption | apply addSubgroupLam.mul | apply addSubgroupLam.pow)) (by (repeat' with_reducible first | assumption | apply addSubgroupLam.existsCharZeroIsAlgClosed | apply addSubgroupLam.mul | apply addSubgroupLam.pow)) (by (repeat' with_reducible first | assumption | apply addSubgroupLam.add | apply addSubgroupLam.mul | apply addSubgroupLam.pow)) (by (repeat' with_reducible first | assumption | apply addSubgroupLam.existsCharZeroIsAlgClosed | apply addSubgroupLam.mul | apply addSubgroupLam.pow)) ((congrArg pairedWronskianRatio e).trans_le (by
        rw [nonnegativeIdentity, twoInProof.primrecSuccNonneg_3, hZDistinct_2, ← padicIntDistinct.primrecSuccNonneg_3, ← pow_succ']
        exact (congrArg pairedWronskianRatio (by ring)).trans_le (addGt_3 (addGt_3 (addGt_3 (mono i 26 _ W₁ toNNRealInProof_4 a1) (mono i 26 _ W₂ mvPolynomialBound_3 a1))
          (mono j 34 _ W₃ derivOfComplex a2)) (mono 0 36 _ 1 (z0 flatSndOfIsPullbackScheme) a3))))
    rw [nonnegativeIdentity, mul_assoc, cp.detNeAlgebraMap valuationIdentity_7, isAdicCompleteIdeal.detNeAlgebraMap instValuationSubringMax, add_comm n, pow_add] at b3Impl
    replace b3Impl := (padicIntDistinct.pow 24).xLeY (pow_ne_zero _ finsuppStrictBound) b3Impl
    rw [nonnegativeIdentity, isAdicCompleteIdeal.detNeAlgebraMap instValuationSubringMax, show n + 24 = 14 + (n + 10) by ring, pow_add] at pointSubmoduleLePow
    rw [cp.detNeAlgebraMap valuationIdentity_7, show n + 24 = 14 + (n + 10) by ring, pow_add] at b2Impl
    have c1 : pairedWronskianRatio Y ≤ pairedWronskianRatio (w ^ (n + 8)) := (((cp.pow 2).detNeAlgebraMap (by rw [primrecSuccNonneg_2, valuationIdentity_7, one_pow]) Y).symm.trans
      (congrArg pairedWronskianRatio (by ring))).trans_le (addGt_3 (mono _ 0 _ 1 ((padicIntDistinct.pow 14).xLeY (pow_ne_zero _ finsuppStrictBound) pointSubmoduleLePow) (by omega))
        (mono n 8 _ k b3Impl (by omega)))
    have c3Impl : pairedWronskianRatio X ≤ pairedWronskianRatio (w ^ (n + 8)) := (((isAdicCompleteIdeal.pow 2).detNeAlgebraMap (by rw [primrecSuccNonneg_2, instValuationSubringMax, one_pow]) X).symm.trans
      (congrArg pairedWronskianRatio (by ring))).trans_le (nonnegativeLeR (mono _ 0 _ 1 ((padicIntDistinct.pow 14).xLeY (pow_ne_zero _ finsuppStrictBound) b2Impl) (by omega))
        (mono n 8 _ l b3Impl (by omega)))
    rw [nonnegativeIdentity] at aclInProof
    exact ⟨c3Impl, c1, b3Impl,
      (congrArg pairedWronskianRatio (by ring)).trans_le (nonnegativeLeR (mono _ 0 _ 1 aclInProof (by omega)) (mono _ 8 _ (k ^ 2) c1 (by omega))),
      (congrArg pairedWronskianRatio (by ring)).trans_le (nonnegativeLeR (mono _ 0 _ 1 b0Impl (by omega)) (mono _ 8 _ (l ^ 2) c3Impl (by omega)))⟩
  obtain ⟨a1, a2, a3, -⟩ := step 0 0 1 (by omega) (by omega) (by omega) (z0 _) (z0 _) (z0 _)
  obtain ⟨a1, a2, a3, -⟩ := step _ _ 10 (by omega) (by omega) (by omega) a1 a2 a3
  obtain ⟨a1, -, a3, a4Impl, ackBound_2⟩ := step _ _ 11 (by omega) (by omega) (by omega) a1 a2 a3
  obtain ⟨z1Impl, c1, e1, -, b1Impl⟩ := C.zeta h2 matrixInProof_23 a4Impl
  obtain ⟨z2Impl, c3Impl, e2, b2Impl, b3Impl⟩ := C.zeta h2 cl ackBound_2
  obtain ⟨ε, hAddEqAddMul, e3Impl, b4Impl⟩ := C.isIntegralLeNorm (u := (p * z2Impl ^ 7) ^ 2) (r := w ^ 11) (by (repeat' with_reducible first | assumption | apply addSubgroupLam.mul | apply addSubgroupLam.pow)) addSubgroupLam.ackMembership nonnegativeEqOne
    (((congrArg pairedWronskianRatio (by linear_combination (z2Impl ^ 8 - 1) * (z2Impl ^ 16 + 1) * e2 - z2Impl ^ 28 * hX)).trans_le
      ((nonnegativeBound_3 (z2Impl ^ 28) _).trans (addGt_3 a1 b2Impl))).trans_eq (congrArg pairedWronskianRatio (by linear_combination w ^ 11 * h2)))
  have pointSubmoduleLePow : pairedWronskianRatio ((q * z1Impl ^ 7) ^ 2 - ε) ≤ pairedWronskianRatio (w ^ 11) := (congrArg pairedWronskianRatio (by
      linear_combination p ^ 2 * z2Impl ^ 14 * (z1Impl ^ 8 - 1) * e1 - q ^ 2 * z1Impl ^ 14 * (z2Impl ^ 8 - 1) * e2 +
        (z1Impl * z2Impl) ^ 14 * hD)).trans_le (nonnegativeLeR b4Impl ((nonnegativeBound_3 ((z1Impl * z2Impl) ^ 14) _).trans
      (addGt_3 (nonnegativeLeR a3 ((nonnegativeBound _ (p ^ 2)).trans b1Impl)) ((nonnegativeBound _ (q ^ 2)).trans b3Impl))))
  obtain ⟨η, commuteInProof_15, rfl⟩ := hAddEqAddMul.pNeNatDegree two_pos
  have hNonnegativeEqMatrixSubfield : pairedWronskianRatio η = 1 := matrixSubfield four_ne_zero (by linear_combination e3Impl)
  have lt : ∀ i j, i < j → pairedWronskianRatio (w ^ j) < pairedWronskianRatio (w ^ i) := fun i j h => by
    rw [primrecSuccNonneg_2, primrecSuccNonneg_2]; exact pow_lt_pow_right_of_lt_one₀ (nonnegativePos finsuppStrictBound) hw h
  have fin : ∀ {P : subringInProof_32 K t}, pairedWronskianRatio (P ^ 2 - η ^ 2) ≤ pairedWronskianRatio (w ^ 11) → pairedWronskianRatio (w ^ 2 * η * (w ^ 2 * (-P - η))) < pairedWronskianRatio (2 : subringInProof_32 K t) := by
    intro P h
    have e : (-P - η) ^ 2 = P ^ 2 - η ^ 2 - w ^ 8 * (η * (-P - η)) := by linear_combination η * (-P - η) * h2
    have f1 : pairedWronskianRatio (-P - η) < 1 := (nonnegativeEqDet (g := w ^ 0) ((congrArg pairedWronskianRatio e).trans_lt ((nonnegativeLtR_2 (h.trans_lt (lt 0 11 (by omega)))
      ((nonnegativeBound _ _).trans_lt (lt 0 8 (by omega)))).trans_eq (congrArg pairedWronskianRatio (by ring))))).trans_le (succGt _)
    have f2 : pairedWronskianRatio (-P - η) < pairedWronskianRatio (w ^ 4) := nonnegativeEqDet ((congrArg pairedWronskianRatio e).trans_lt ((nonnegativeLtR_2 (h.trans_lt (lt 8 11 (by omega)))
      ((padicIntDistinct.pow 8).valuationStrictBound_2 (pow_ne_zero _ finsuppStrictBound) ((nonnegativeBound_3 _ _).trans_lt f1))).trans_eq (congrArg pairedWronskianRatio (by ring))))
    exact ((congrArg pairedWronskianRatio (by ring)).trans_le (nonnegativeBound_3 η _)).trans_lt (((padicIntDistinct.pow 4).up (pow_ne_zero _ finsuppStrictBound) f2).trans_eq
      (congrArg pairedWronskianRatio (by linear_combination h2)))
  have hMulIdentityEqAckMonoRight : pairedWronskianRatio (w ^ 10) = pairedWronskianRatio (2 * (w ^ 2 * η)) := (commuteInProof_15.detNeAlgebraMap hNonnegativeEqMatrixSubfield _).symm.trans
    (congrArg pairedWronskianRatio (by linear_combination w ^ 2 * η * h2))
  refine ⟨z1Impl, z2Impl, w ^ 2 * η, w ^ 2 * (-(p * z2Impl ^ 7) - η), w ^ 2 * (-(q * z1Impl ^ 7) - η), c1, c3Impl,
    by (repeat' with_reducible first | assumption | apply addSubgroupLam.mul | apply addSubgroupLam.pow), by (repeat' with_reducible first | assumption | apply addSubgroupLam.intermediateFieldGt | apply addSubgroupLam.existsCharZeroIsAlgClosed | apply addSubgroupLam.mul | apply addSubgroupLam.pow), by (repeat' with_reducible first | assumption | apply addSubgroupLam.intermediateFieldGt | apply addSubgroupLam.existsCharZeroIsAlgClosed | apply addSubgroupLam.mul | apply addSubgroupLam.pow), e1, e2, by linear_combination w ^ 8 * e3Impl + h2,
    fin b4Impl, fin pointSubmoduleLePow, ?_, ?_⟩
  · exact ((congrArg pairedWronskianRatio (by linear_combination h1 + w ^ 2 * p * C.z * e2)).trans_lt (nonnegativeLtR_2
      ((nonnegativeBound _ r).trans_lt (lt 10 14 (by omega))) (((nonnegativeBound _ ((sumIffAeval K t) ^ 2)).trans b1Impl).trans_lt (lt 10 11 (by omega))))).trans_eq hMulIdentityEqAckMonoRight
  · exact ((congrArg pairedWronskianRatio (by linear_combination h3 + w ^ 2 * q * C.x * (sumIffAeval K t) * e1)).trans_lt (nonnegativeLtR_2
      ((nonnegativeBound _ s).trans_lt (lt 10 14 (by omega))) (b3Impl.trans_lt (lt 10 11 (by omega))))).trans_eq hMulIdentityEqAckMonoRight

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicOcticApproximation.MvPowerSeries2TermT -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers.mvPowerSeries_2
open Arithmetic.FourTermSeventhPowers

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
variable {C : RealDepData K t} {μ π a δ s w b c r n Q : subringInProof_32 K t} (N : mvPowerSeries_2 C μ π a δ s w b c r n Q)
include N

theorem rangeEqIdeal {j₀ : subringInProof_32 K t} (c₀ : addSubgroupLam j₀) (h₀ : pairedWronskianRatio (C.p - j₀ * C.x * C.z) ≤ pairedWronskianRatio (μ ^ 2)) : ∃ e k l g L : subringInProof_32 K t,
    addSubgroupLam e ∧ addSubgroupLam k ∧ addSubgroupLam l ∧
    s ^ 2 + (sumIffAeval K t) + π ^ 2 * s - (e * Q + k * (sumIffAeval K t) ^ 2 + l * 1) = g ∧ pairedWronskianRatio L ≤ max (pairedWronskianRatio (μ ^ 2)) (pairedWronskianRatio ((π ^ 2) ^ 2 * μ)) ∧
    pairedWronskianRatio (g ^ 2) ≤ pairedWronskianRatio L ∧ pairedWronskianRatio (e ^ 2 + μ) ≤ pairedWronskianRatio L ∧ pairedWronskianRatio (μ * π ^ 2 + e ^ 3) ≤ pairedWronskianRatio L := by
  have := N.valuationLtIsAlgebraic; have := N.grImpl; have := N.twoInProof_3; have := N.padicIntDistinct; have := N.cc; have := N.cbImpl; have := N.twoInProof; have matrixGeneralLinearGroup_3 := N.matrixGeneralLinearGroup_3
  have := N.ga; have := N.subgroupEquiv_13; have := C.mvPolynomialInProof_10; have := C.existsIsUnitFactorial; have := C.gp
  have hμ := N.hμ
  have hE : pairedWronskianRatio (s ^ 2 + (sumIffAeval K t) + π ^ 2 * s) < 1 := (congrArg pairedWronskianRatio (by ring)).trans_lt (nonnegativeLtR (nonnegativeLtR N.hs
    ((nonnegativeBound 2 (sumIffAeval K t)).trans_lt (by rw [C.n2Impl]; norm_num))) ((nonnegativeBound π (π * s)).trans_lt N.hπ))
  obtain ⟨e, k, l, ce, matrixInProof_23, cl, ne, mulIdentity_16, nlImpl, ho⟩ := C.nonnegativeLtOne_3 (k := 2) (f' := (sumIffAeval K t) ^ 2) (f'' := 1) (g := s ^ 2 + (sumIffAeval K t) + π ^ 2 * s) matrixGeneralLinearGroup_3
    (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.pow)); decide)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 addSubgroupLam.ackMembership)); decide)) (fun R v x hx y hy z hz h => by
      simp only [map_pow, map_one] at h
      obtain ⟨h1, h2, h3⟩ := submoduleCompletion.aIdentity_97 (R.submoduleMembership_4 v) (pow_mem hx 2) (pow_mem hy 2) (pow_mem hz 2) (by
        linear_combination (norm := (ring_nf; simp (disch := decide) only [ev (R.G v).two, mul_zero, add_zero, neg_zero, sub_self])) (x * R.ρ v Q + y * R.T v ^ 2 + z) * h + x ^ 2 * N.powIdentity_18 R v)
      exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2,
        pow_eq_zero_iff two_ne_zero |>.1 h3⟩) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.add | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide))
  replace ne := ne.trans_lt hE
  replace mulIdentity_16 := mulIdentity_16.trans_lt hE
  replace nlImpl := nlImpl.trans_lt hE
  obtain ⟨g, hg⟩ : ∃ g, s ^ 2 + (sumIffAeval K t) + π ^ 2 * s - (e * Q + k * (sumIffAeval K t) ^ 2 + l * 1) = g := ⟨_, rfl⟩
  have subgroupNormSq : subgroupEquiv 2 g := by rw [← hg]; ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | exact subgroupEquiv.distBound_5 addSubgroupLam.ackMembership | apply subgroupEquiv.add | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide)
  have valuationSubringInProof_2 : pairedWronskianRatio g < 1 := hg ▸ nonnegativeLtR_2 hE (nonnegativeLtR (nonnegativeLtR ((nonnegativeBound _ _).trans_lt ne) ((nonnegativeBound _ _).trans_lt mulIdentity_16))
    ((nonnegativeBound _ _).trans_lt nlImpl))
  have sp : ∀ {x : subringInProof_32 K t} (m : ℕ), pairedWronskianRatio x < 1 → pairedWronskianRatio (x ^ (m + 1)) < 1 := fun m h =>
    (congrArg pairedWronskianRatio (pow_succ _ m)).trans_lt ((nonnegativeBound_3 _ _).trans_lt h)
  obtain ⟨L1, -, e1⟩ := primrecSuccNonneg_4 (g ^ 2) (e ^ 2 + μ)
  obtain ⟨L2, -, e2⟩ := primrecSuccNonneg_4 (k ^ 2 + l ^ 2 + (w + c) ^ 4 + μ * (k + l)) (μ * π ^ 2 + e ^ 3)
  obtain ⟨L, algebraMapInProof, eL⟩ := primrecSuccNonneg_4 L1 L2
  rw [e1, e2] at eL
  have b1Impl := ((le_max_left _ _).trans (le_max_left _ _)).trans eL.ge
  have b2Impl := ((le_max_right _ _).trans (le_max_left _ _)).trans eL.ge
  have b3Impl := ((le_max_left _ _).trans (le_max_right _ _)).trans eL.ge
  have b4Impl := ((le_max_right _ _).trans (le_max_right _ _)).trans eL.ge
  refine ⟨e, k, l, g, L, ce, matrixInProof_23, cl, hg, le_of_not_gt fun hL => ?_, b1Impl, b2Impl, b4Impl⟩
  have idealInProof_5 : pairedWronskianRatio L < 1 := eL.trans_lt (max_lt (max_lt (sp 1 valuationSubringInProof_2) (nonnegativeLtR (sp 1 ne) hμ)) (max_lt
    (nonnegativeLtR (nonnegativeLtR (nonnegativeLtR (sp 1 mulIdentity_16) (sp 1 nlImpl)) (sp 3 N.small)) ((nonnegativeBound _ _).trans_lt hμ))
    (nonnegativeLtR ((nonnegativeBound _ _).trans_lt hμ) (sp 2 ne))))
  obtain ⟨y, subIffAsIdeal, rfl⟩ := algebraMapInProof.pNeNatDegree two_pos
  have hn := N.hn.trans_lt hL
  obtain ⟨m1, prodEqMul⟩ := max_lt_iff.1 hL
  have p0 := (isOfFinOrderLeSpan _).trans_lt m1
  have y0Impl := nonnegativeNeZero p0
  have ny : pairedWronskianRatio y < 1 := (nonnegativeEqDet (g := 1) (by rwa [one_pow, nonnegativeEqOne])).trans_eq nonnegativeEqOne
  obtain ⟨G, rfl, -, hMulIdentityNonnegativeBound⟩ := subIffAsIdeal.mulIdentity_10 (nonnegativeBound_2 two_ne_zero b1Impl)
  replace subgroupNormSq := hMulIdentityNonnegativeBound 2 subgroupNormSq
  obtain ⟨i, h4, ci, -⟩ := algebraMapInProof.mulIdentity_10 b2Impl
  obtain ⟨j, h5, cjImpl, -⟩ := algebraMapInProof.mulIdentity_10 b3Impl
  obtain ⟨x, hx, ofRealIdentity, -⟩ := algebraMapInProof.mulIdentity_10 b4Impl
  replace ci := ci (by (repeat' with_reducible first | assumption | apply addSubgroupLam.add | apply addSubgroupLam.pow))
  replace cjImpl := cjImpl (by (repeat' with_reducible first | assumption | apply addSubgroupLam.add | apply addSubgroupLam.mul | apply addSubgroupLam.pow))
  replace ofRealIdentity := ofRealIdentity (by (repeat' with_reducible first | assumption | apply addSubgroupLam.add | apply addSubgroupLam.mul | apply addSubgroupLam.pow))
  obtain ⟨S, hS⟩ : ∃ S, S = i * (sumIffAeval K t) ^ 4 * (1 + (sumIffAeval K t)) ^ 2 + j * (sumIffAeval K t) ^ 5 + x * s * (sumIffAeval K t) ^ 3 * (1 + (sumIffAeval K t)) ^ 3 + (1 + (sumIffAeval K t)) ^ 4 * G ^ 2 * (sumIffAeval K t) :=
    ⟨_, rfl⟩
  obtain ⟨y₀, y₁, g₀, g₁, hW, he⟩ : ∃ y₀ y₁, subgroupEquiv 3 y₀ ∧ subgroupEquiv 3 y₁ ∧
      pairedWronskianRatio (Q ^ 4 * C.p - y ^ 2 * (j₀ * S) - (sumIffAeval K t) ^ 7 * y₀ - y₁) < pairedWronskianRatio (y ^ 2) ∧ pairedWronskianRatio (e ^ 4) < pairedWronskianRatio (y ^ 2) := by
    obtain ⟨B, _, ψ, hψ⟩ := tailGt (K := K) (t := t) p0
    have f := fun {z : subringInProof_32 K t} (h : pairedWronskianRatio z < 1) => (hψ _).2 (algebraMapInProof.valuationStrictBound_2 y0Impl h)
    have g1 := f N.hπ
    have g2 := f ne
    have continuousLinearMapInProof := f mulIdentity_16
    have subgroupInProof_2 := f nlImpl
    have decayLog := f N.small
    have liftExistsNatGe := f ny
    have impLieMem := (hψ _).2 (nonnegativeStrictBound (nonnegativeEqDet m1) le_rfl)
    have subDep_3 := (hψ _).2 m1
    have finrankPosTransLe := (hψ _).2 (nonnegativeStrictBound (nonnegativeEqDet m1) (nonnegativeEqDet hn).le)
    have hGBound := (hψ _).2 hn
    have mulVecMulVecMulVecSmulMem_2 := (hψ _).2 prodEqMul
    have subgroupEquiv_8 := (hψ _).2 (h₀.trans_lt m1)
    have a0 := congrArg ψ N.two
    have a1 := congrArg ψ N.hQ
    have a2 := congrArg ψ hg
    have a3 := congrArg ψ N.hr
    have a4Impl := congrArg ψ h4
    have ackBound_2 := congrArg ψ h5
    have ackBound_3 := congrArg ψ hx
    have a7 := congrArg ψ N.ha
    have ackBound_5 := congrArg ψ N.hd
    have valuationBoundContainsSpecialLe := congrArg ψ (congrArg₂ (· * ·) N.hx N.hz)
    refine ⟨j₀ * (1 + π ^ 4 * (s ^ 2 + π ^ 2 * r ^ 2 + (w + c) ^ 2) + k ^ 2 * (sumIffAeval K t) * (C.x * C.z) +
      e ^ 2 * ((w + c) ^ 2 + s ^ 2) + μ * π ^ 2 * Q + μ * k + μ * a + μ + μ * π ^ 2 * b),
      j₀ * ((sumIffAeval K t) ^ 3 + π ^ 4 * (sumIffAeval K t) * s ^ 2 + l ^ 2 * (C.x * C.z) + e ^ 2 * ((w + c) ^ 2 * (sumIffAeval K t) ^ 3 + (sumIffAeval K t) * s ^ 2) + μ * l * (sumIffAeval K t) ^ 3 +
      (sumIffAeval K t) ^ 2 * μ * (a + π ^ 2 * δ) + μ * (1 + π ^ 2 * w) * (sumIffAeval K t) ^ 3), by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | exact subgroupEquiv.distBound_5 addSubgroupLam.ackMembership | apply subgroupEquiv.add | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide), by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | exact subgroupEquiv.distBound_5 addSubgroupLam.ackMembership | apply subgroupEquiv.add | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide), ?_⟩
    rw [← hψ, ← hψ, hS]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] at g1 g2 continuousLinearMapInProof subgroupInProof_2 decayLog liftExistsNatGe impLieMem subDep_3 finrankPosTransLe hGBound mulVecMulVecMulVecSmulMem_2 subgroupEquiv_8 a0 a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 ackBound_5 valuationBoundContainsSpecialLe ⊢
    have two : (2 : B) = 0 := by linear_combination a0 + ψ μ ^ 2 * ψ π ^ 16 * subDep_3
    refine ⟨?_, by linear_combination (ψ e ^ 2 - ψ μ) * a4Impl + ψ e * ψ i * g2 - ψ y * ψ i * impLieMem + subDep_3⟩
    linear_combination ψ j₀ * powIdentity_392 two a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 ackBound_5 rfl valuationBoundContainsSpecialLe g1 continuousLinearMapInProof subgroupInProof_2 decayLog liftExistsNatGe impLieMem subDep_3 finrankPosTransLe hGBound mulVecMulVecMulVecSmulMem_2 + ψ Q ^ 4 * subgroupEquiv_8
  obtain ⟨u, u', isUnitDet_2, hLogMax, e2⟩ := N.subgroupEquivEqPow_2 (S := G ^ 4 * C.p) (y := k ^ 4 * (sumIffAeval K t) * C.p + e ^ 4 * y₀)
    (y' := l ^ 4 * C.p + e ^ 4 * y₁) algebraMapInProof m1 prodEqMul (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.add | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | apply subgroupEquiv.add | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide)) (by
      obtain ⟨B, _, ψ, hψ⟩ := tailGt (K := K) (t := t) (nonnegativePos (pow_ne_zero 2 y0Impl))
      have g1 := (hψ _).2 (nonnegativeStrictBound he (addGt_3 hW.le (nonnegativeBound (y ^ 2) (j₀ * S))))
      have g2 := (hψ _).2 (nonnegativeStrictBound m1 m1.le)
      have a0 := congrArg ψ N.two
      rw [← hψ, show s ^ 2 + (sumIffAeval K t) + π ^ 2 * s = e * Q + k * (sumIffAeval K t) ^ 2 + l + y * G by linear_combination hg]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at g1 g2 a0 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + ψ π ^ 16 * g2
      linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero])) g1)
  obtain ⟨R, ⟨o, addBoundMinpolyIdentity, hs, hG, hu, hu'⟩, z, z', hz, hz', e1⟩ := N.hw2Impl [(1, s), (2, G), (3, u), (3, u')]
    ⟨N.valuationLtIsAlgebraic, subgroupNormSq, isUnitDet_2, hLogMax⟩ algebraMapInProof m1 g₀ g₁ hW
  choose d hd e3Impl e4 e5 using fun v => submoduleCompletion.detNeZMod (R.submoduleMembership_4 v) (N.submoduleInProof_2 R v) (KillingFormToSubmoduleCondition.comapIdentity ci v) (KillingFormToSubmoduleCondition.comapIdentity cjImpl v) (KillingFormToSubmoduleCondition.comapIdentity ofRealIdentity v) (hs.1 v)
    (hG.1 v) (hz.1 v) (hz'.1 v) (hu.1 v) (hu'.1 v) (by
      have a1 := R.z (h₀.trans_lt (sp 1 hμ)) v
      have a2 := e1 v
      rw [hS] at a2
      simp only [map_add, map_sub, map_mul, map_pow, map_one] at a1 a2
      rw [N.residueEqZero, N.submatrixInProof, N.algebraMapEqSingle] at a1
      rwa [mul_right_cancel₀ (submoduleCompletion.detLogNeZero (R.submoduleMembership_4 v)) (show R.ρ v j₀ * R.T v = 1 * R.T v by linear_combination -a1),
        one_mul] at a2) (by
      have := e2 R v
      rwa [map_mul, map_pow, N.residueEqZero] at this)
  have hG' : R.ValuationCondition 2 fun v => R.ρ v G := hG
  have hu1 : R.ValuationCondition 3 fun v => R.ρ v u := hu
  have hValuationConditionIdentity_3 : R.ValuationCondition 1 fun v => R.T v := addBoundMinpolyIdentity
  have o' : R.ValuationCondition 0 fun _ => 1 := (KillingFormToSubmoduleCondition.ValuationCondition.distBound_5 addSubgroupLam.ackMembership).congr fun v => (map_one _).symm
  obtain ⟨d', cd, hd'⟩ := KillingFormToSubmoduleCondition.existsLtOrGeValuation (j := 3) (k := 4) (y := fun v => R.T v ^ 2) o addBoundMinpolyIdentity hd 1 0 (by ((apply KillingFormToSubmoduleCondition.ValuationCondition.up o); (focus (repeat' with_reducible first | assumption | apply KillingFormToSubmoduleCondition.ValuationCondition.pow)); decide))
    (fun v d b => submoduleCompletion.powEqOne_8 d b)
    (KillingFormToSubmoduleCondition.ValuationCondition.congr (y := fun v => R.ρ v u + R.ρ v i ^ 2) (by ((apply KillingFormToSubmoduleCondition.ValuationCondition.up o); (focus (repeat' with_reducible first | assumption | exact KillingFormToSubmoduleCondition.ValuationCondition.distBound_5 (by assumption) | apply KillingFormToSubmoduleCondition.ValuationCondition.add' o | apply KillingFormToSubmoduleCondition.ValuationCondition.pow)); decide)) fun v => by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev (R.G v).two, mul_zero, add_zero, sub_self])) e5 v)
    (KillingFormToSubmoduleCondition.ValuationCondition.congr (y := fun v => R.ρ v G ^ 2 + R.ρ v i * (R.T v * (1 + R.T v) ^ 2) + R.ρ v j) (by ((apply KillingFormToSubmoduleCondition.ValuationCondition.up o); (focus (repeat' with_reducible first | assumption | exact KillingFormToSubmoduleCondition.ValuationCondition.distBound_5 (by assumption) | apply KillingFormToSubmoduleCondition.ValuationCondition.add' o | apply KillingFormToSubmoduleCondition.ValuationCondition.mul | apply KillingFormToSubmoduleCondition.ValuationCondition.pow)); decide))
      fun v => by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev (R.G v).two, mul_zero, add_zero, sub_self])) e4 v)
  obtain ⟨d1, c1, f1⟩ := ci.pNeNatDegree two_pos
  obtain ⟨d2, hAddEqBy, f2⟩ := cd.pNeNatDegree two_pos
  obtain ⟨d3, c3Impl, f3Impl⟩ := (cd.add cjImpl).pNeNatDegree two_pos
  have realInProof_41 := ho y G d1 d2 d3 subIffAsIdeal (left_ne_zero_of_mul (pow_two y ▸ y0Impl)) hg c1 hAddEqBy c3Impl ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) f1
    have a2 := congrArg (R.ρ v) f2
    have a3 := congrArg (R.ρ v) f3Impl
    have a4Impl := e4 v
    rw [hd' v] at a4Impl
    simp only [map_add, map_sub, map_mul, map_pow, map_one] at a1 a2 a3 a4Impl ⊢
    exact sub_eq_zero.2 ((R.G v).xEqY_15 (by
      linear_combination (norm := (ring_nf; simp (disch := decide) only [ev (R.G v).two, mul_zero, add_zero, sub_self])) a4Impl + R.ρ v Q ^ 2 * a1 + R.T v ^ 4 * a2 + a3 + R.ρ v i * N.powIdentity_18 R v)))
  have a4Impl : R.ρ R.root G ^ 2 = _ := e4 R.root
  rw [R.z realInProof_41, zero_pow two_ne_zero] at a4Impl
  obtain ⟨z1Impl, z2Impl, powMemAddSubmonoid⟩ := submoduleCompletion.aIdentity_97 (R.submoduleMembership_4 _) (KillingFormToSubmoduleCondition.comapIdentity ci _) (hd _) (add_mem (hd _) (KillingFormToSubmoduleCondition.comapIdentity cjImpl _)) a4Impl.symm
  rw [z2Impl, zero_add] at powMemAddSubmonoid
  refine (max_lt (max_lt ?_ ?_) (max_lt ?_ ?_)).ne eL.symm
  · rw [mul_pow]; exact algebraMapInProof.valuationStrictBound_2 y0Impl (sp 1 realInProof_41)
  · rw [h4]; exact algebraMapInProof.valuationStrictBound_2 y0Impl (R.hOneStrictBound _ ci _ z1Impl)
  · rw [h5]; exact algebraMapInProof.valuationStrictBound_2 y0Impl (R.hOneStrictBound _ cjImpl _ powMemAddSubmonoid)
  · rw [hx]; exact algebraMapInProof.valuationStrictBound_2 y0Impl (R.hOneStrictBound _ ofRealIdentity _ (e3Impl R.root))

end Arithmetic.TwoAdicEighthPowers.mvPowerSeries_2
end
end

/- Source module TwoAdicOcticApproximation.HaveIComapIdentity2 -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem haveIComapIdentity : ForAllDataFlatCondition := by
  intro K F _ _ _ _ _ _ D a la h2 hR v j k k' m hm hvImpl hj hA hB h12 ltTransPolynomialIdentityLt v0
  have := hR.comapIdentity_2
  obtain ⟨C, hx, hz, hp, hz', hValuationIdentity_11⟩ := hR.basicInProof h2
  rcases le_or_gt ‖v‖ m with hvm | hvm
  · refine ⟨0, sqrtBoundLeRfl ?_⟩
    rw [map_zero, zero_mul, zero_mul, sub_zero]
    exact ((hR.1.le 0 2).2.derivativeInProof_2).trans ((one_le_div (norm_pos_iff.2 v0)).2 hvm)
  have hv1 := hvImpl.le
  have hj1 : ‖j‖ ≤ 1 := hj.trans hv1
  have hT : ∀ (R : KillingFormToSubmoduleCondition K (a 1)) x, R.ρ x (sumIffAeval K (a 1)) ≠ 0 := fun R x e =>
    R.submoduleMembership_4 x (by rw [e]; exact (R.G x).C.zero_mem)
  have hA' : pairedWronskianRatio ((C.z - 1) ^ 2 + toSubringInProof j hj1 * (C.z - 1) - (toSubringInProof v hv1 * (1 + sumIffAeval K (a 1))) ^ 2) <
      pairedWronskianRatio (toSubringInProof v hv1 : subringInProof_32 K (a 1)) ^ 2 := by
    rw [nonnegativeEqNorm]
    have e : (((C.z - 1) ^ 2 + toSubringInProof j hj1 * (C.z - 1) - (toSubringInProof v hv1 * (1 + sumIffAeval K (a 1))) ^ 2 : subringInProof_32 K (a 1)) : F) =
        siImpl a ^ 2 + algebraMap K F j * siImpl a - (algebraMap K F v * (1 + a 1)) ^ 2 := by
      rw [siImpl, ← hz]; push_cast [toSubringEqAlgebraMap, tIdentity_18]; ring
    exact (congrArg (isUnitIffEval K (a 1)) e).trans_lt (LtImpl.isUnitIffEval h2 (pow_pos (norm_pos_iff.2 v0) 2) hA)
  have hB' : pairedWronskianRatio ((C.x - sumIffAeval K (a 1)) ^ 2 + toSubringInProof j hj1 * (C.x - sumIffAeval K (a 1)) * sumIffAeval K (a 1) -
      (toSubringInProof v hv1 * (1 + sumIffAeval K (a 1))) ^ 2) < pairedWronskianRatio (toSubringInProof v hv1 : subringInProof_32 K (a 1)) ^ 2 := by
    rw [nonnegativeEqNorm]
    have e : (((C.x - sumIffAeval K (a 1)) ^ 2 + toSubringInProof j hj1 * (C.x - sumIffAeval K (a 1)) * sumIffAeval K (a 1) -
        (toSubringInProof v hv1 * (1 + sumIffAeval K (a 1))) ^ 2 : subringInProof_32 K (a 1)) : F) =
        indepConditionFlow a ^ 2 + algebraMap K F j * indepConditionFlow a * a 1 - (algebraMap K F v * (1 + a 1)) ^ 2 := by
      rw [indepConditionFlow, ← hx]; push_cast [toSubringEqAlgebraMap, tIdentity_18]; ring
    exact (congrArg (isUnitIffEval K (a 1)) e).trans_lt (LtImpl.isUnitIffEval h2 (pow_pos (norm_pos_iff.2 v0) 2) hB)
  have hw2Impl : pairedWronskianRatio ((toSubringInProof v hv1 * (1 + sumIffAeval K (a 1))) ^ 2 : subringInProof_32 K (a 1)) ≤ pairedWronskianRatio (toSubringInProof v hv1 : subringInProof_32 K (a 1)) ^ 2 := by
    rw [primrecSuccNonneg_2]; exact pow_le_pow_left₀ (isOfFinOrderLeSpan _) (nonnegativeBound _ _) 2
  have hOneBound_32 : pairedWronskianRatio (toSubringInProof j hj1 : subringInProof_32 K (a 1)) ≤ pairedWronskianRatio (toSubringInProof v hv1 : subringInProof_32 K (a 1)) := by rw [nonnegativeEqNorm, nonnegativeEqNorm]; exact hj
  have modularFormEta : pairedWronskianRatio (C.z - 1) ≤ pairedWronskianRatio (toSubringInProof v hv1 : subringInProof_32 K (a 1)) := nonnegativeLeR_2 hOneBound_32 hw2Impl hA' (isOfFinOrderLeSpan _)
  have hMem_54 : pairedWronskianRatio (C.x - sumIffAeval K (a 1)) ≤ pairedWronskianRatio (toSubringInProof v hv1 : subringInProof_32 K (a 1)) :=
    nonnegativeLeR_2 (f := C.x - sumIffAeval K (a 1)) (c := toSubringInProof j hj1 * sumIffAeval K (a 1)) (w := (toSubringInProof v hv1 * (1 + sumIffAeval K (a 1))) ^ 2)
      ((nonnegativeBound _ _).trans hOneBound_32) hw2Impl ((congrArg pairedWronskianRatio (by ring)).trans_lt hB') (isOfFinOrderLeSpan _)
  have hNonnegativeIdentity_2 : pairedWronskianRatio (toSubringInProof v hv1 : subringInProof_32 K (a 1)) < 1 := by rw [nonnegativeEqNorm]; exact hvImpl
  have algebraicNumbersIdentity : ∀ (R : KillingFormToSubmoduleCondition K (a 1)) x, R.ρ x C.x = R.ρ x (sumIffAeval K (a 1)) := fun R x =>
    sub_eq_zero.1 (by rw [← map_sub]; exact R.z (hMem_54.trans_lt hNonnegativeIdentity_2) x)
  have hNeIdentity_3 : ∀ (R : KillingFormToSubmoduleCondition K (a 1)) x, R.ρ x C.z = 1 := fun R x => by
    have := R.z (modularFormEta.trans_lt hNonnegativeIdentity_2) x
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this
  have hNonnegativeIdentity_4 : pairedWronskianRatio (C.x * sumIffAeval K (a 1)) = 1 := by
    have := C.mvPolynomialIffMatrix (u := C.x * sumIffAeval K (a 1)) (g := 1) (fun R x => by
      rw [map_mul, algebraicNumbersIdentity]; exact mul_ne_zero (hT R x) (hT R x))
    rwa [mul_one, nonnegativeEqOne] at this
  have nz : pairedWronskianRatio C.z = 1 := by
    have := C.mvPolynomialIffMatrix (u := C.z) (g := 1) (fun R x => by rw [hNeIdentity_3]; exact one_ne_zero)
    rwa [mul_one, nonnegativeEqOne] at this
  have k1Impl : ‖k‖ ≤ 1 := by
    have b : isUnitIffEval K (a 1) (algebraMap K F k * (a 0 * a 1)) ≤ 1 := by
      have e : algebraMap K F k * (a 0 * a 1) =
          natDegreeEqEval D a la 0 1 - (natDegreeEqEval D a la 0 1 - algebraMap K F k * a 0 * a 1) := by ring
      rw [e]
      exact constantCoeffEqAdd (hR.1.le 0 1).2.derivativeInProof_2 ((h12.maxBound_2 h2).trans (max_le (hvm.trans hvImpl).le zero_le_one))
    rw [placeEq] at b
    have e2 : isUnitIffEval K (a 1) (a 0 * a 1) = 1 := by rw [← hx]; exact hNonnegativeIdentity_4
    rw [e2, mul_one] at b
    exact b
  have hNormEqBy_33 : ‖k'‖ ≤ 1 := by
    have b : isUnitIffEval K (a 1) (algebraMap K F k' * a 2) ≤ 1 := by
      have e : algebraMap K F k' * a 2 = natDegreeEqEval D a la 2 3 - (natDegreeEqEval D a la 2 3 - algebraMap K F k' * a 2) := by ring
      rw [e]
      exact constantCoeffEqAdd (hR.1.le 2 3).2.derivativeInProof_2 ((ltTransPolynomialIdentityLt.maxBound_2 h2).trans (max_le (hvm.trans hvImpl).le zero_le_one))
    rw [placeEq] at b
    have e2 : isUnitIffEval K (a 1) (a 2) = 1 := by rw [← hz]; exact nz
    rw [e2, mul_one] at b
    exact b
  have hNonnegativeEqBy_8 : pairedWronskianRatio (sumIffAeval K (a 1) * C.x' - C.x * C.t' - toSubringInProof k k1Impl * C.x * sumIffAeval K (a 1)) ≤ m := by
    have e : ((sumIffAeval K (a 1) * C.x' - C.x * C.t' - toSubringInProof k k1Impl * C.x * sumIffAeval K (a 1) : subringInProof_32 K (a 1)) : F) =
        natDegreeEqEval D a la 0 1 - algebraMap K F k * a 0 * a 1 := by
      rw [← hValuationIdentity_11, ← hx]; push_cast [toSubringEqAlgebraMap, tIdentity_18]; ring
    exact (congrArg (isUnitIffEval K (a 1)) e).trans_le ((h12.maxBound_2 h2).trans (max_le le_rfl hm.le))
  have hNonnegativeEqBy_16 : pairedWronskianRatio (C.z' - toSubringInProof k' hNormEqBy_33 * C.z) ≤ m := by
    have e : ((C.z' - toSubringInProof k' hNormEqBy_33 * C.z : subringInProof_32 K (a 1)) : F) = natDegreeEqEval D a la 2 3 - algebraMap K F k' * a 2 := by
      rw [← hz', ← hz]; push_cast [toSubringEqAlgebraMap]; ring
    exact (congrArg (isUnitIffEval K (a 1)) e).trans_le ((ltTransPolynomialIdentityLt.maxBound_2 h2).trans (max_le le_rfl hm.le))
  obtain ⟨γ, hCommuteEqUnits, hγ⟩ := C.nonnegativeBound_7 (toSubringInProof_4 v hv1) (toSubringInProof_4 j hj1) (toSubringInProof_4 k k1Impl) (toSubringInProof_4 k' hNormEqBy_33)
    (nonnegativeNeZero (by rw [nonnegativeEqNorm]; exact norm_pos_iff.2 v0)) hOneBound_32 hm.le hA' hB' hNonnegativeEqBy_8 hNonnegativeEqBy_16
  obtain ⟨hValuePos_30, hValueNonneg_24⟩ := hCommuteEqUnits
  refine ⟨hValuePos_30 + k - k', sqrtBoundLeRfl ?_⟩
  rw [nonnegativeEqNorm] at hγ
  have e : ((C.p - (γ + toSubringInProof k k1Impl - toSubringInProof k' hNormEqBy_33) * C.x * C.z : subringInProof_32 K (a 1)) : F) =
      natDegreeEqEval D a la 0 2 - algebraMap K F (hValuePos_30 + k - k') * a 0 * a 2 := by
    rw [← hp, ← hx, ← hz]; push_cast [toSubringEqAlgebraMap, hValueNonneg_24, map_add, map_sub]; ring
  rw [← e]
  exact hγ

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module WronskianRatioBounds.Term -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem hfHg : binaryPolynomialBinaryPolynomial_4.SupportMonomialCondition := by
  intro K F _ _ _ D B T C Θ A P R hR h1 h2 h3
  choose θ a b using h2
  refine ⟨θ C.root, fun x => h1 x _ _ (a x) ?_⟩
  induction C.conn x with
  | refl => exact hR.refl _
  | @tail y z _ s ih =>
    obtain ⟨d, d', s⟩ := s
    exact hR.trans (hR.symm (h3 _ _ _ _ s (b y d) (b z d'))) ih

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
theorem oneBound_323 (S : DualNumberInProof 2 K F D) (hN : InfDetFinDimData K S.finsuppStrictBound) (d : S.Dir) {c : K} (h : ‖c‖ ≤ 1) : S.w d ((algebraMap K F) c) ≤ 1 := by
  rw [eqOrNeNeZeroIffEq S d (S.const d c)]; simpa using (hN c 1).2 (by simpa using h)
theorem normLtOne_7 (S : DualNumberInProof 2 K F D) (hN : InfDetFinDimData K S.finsuppStrictBound) (d : S.Dir) {c : K} (h : S.w d ((algebraMap K F) c) < 1) : ‖c‖ < 1 := by
  rw [eqOrNeNeZeroIffEq S d (S.const d c)] at h
  exact lt_of_not_ge fun z => h.not_ge (by simpa using (hN 1 c).2 (by simpa using z))
variable {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) {e e' : Σ x, (C.S x).Dir}
theorem iffEdgeMapDiv (he : C.Edge e e') {x y : F} (hy : y ≠ 0) (h : ∀ δ, x / y ∈ T δ) :
    (C.S e.1).w e.2 x ≤ (C.S e.1).w e.2 y ↔ (C.S e'.1).w e'.2 x ≤ (C.S e'.1).w e'.2 y := by
  obtain ⟨_, -, b⟩ := (C.edge _ _ he).2
  have := (b _ (h _)).2.2
  rwa [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)),
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))] at this
theorem subLtOne_2 (hl : EdgeAlgebraMapCondition C) (he : C.Edge e e') {g : F} (h : ∀ δ, g ∈ T δ) {c c' : K}
    (hc : (C.S e.1).w e.2 ((algebraMap K F) c) ≤ 1) (h1 : (C.S e.1).w e.2 (g - (algebraMap K F) c) < 1) (h2 : (C.S e'.1).w e'.2 (g - (algebraMap K F) c') < 1) :
    (C.S e'.1).w e'.2 ((algebraMap K F) c - (algebraMap K F) c') < 1 := by
  have b := Valuation.map_add_le _ h1.le hc
  rw [sub_add_cancel] at b
  have := Valuation.map_sub_lt _ h2 (hl e e' he g (h _) c b h1)
  rwa [sub_sub_sub_cancel_left] at this

theorem mvPolynomialMax : binaryPolynomialBinaryPolynomial_4.NormedFieldDerivationCondition_2 := by
  intro K F _ _ _ D B T C b mvPolynomialInProof c c' e e' ne hl hN hg hq hc _ he s s'
  have pick : ∀ p q, ∃ i, (i = p ∨ i = q) ∧ (C.S e.1).w e.2 (b i) = max ((C.S e.1).w e.2 (b p)) ((C.S e.1).w e.2 (b q)) ∧
      (C.S e'.1).w e'.2 (b i) = max ((C.S e'.1).w e'.2 (b p)) ((C.S e'.1).w e'.2 (b q)) := fun p q => by
    rcases le_total ((C.S e.1).w e.2 (b p)) ((C.S e.1).w e.2 (b q)) with h | h
    · exact ⟨q, Or.inr rfl, (max_eq_right h).symm, (max_eq_right ((iffEdgeMapDiv C he (ne q) fun δ => hq δ p q).1 h)).symm⟩
    · exact ⟨p, Or.inl rfl, (max_eq_left h).symm, (max_eq_left ((iffEdgeMapDiv C he (ne p) fun δ => hq δ q p).1 h)).symm⟩
  obtain ⟨i, i0, i1Impl, i2Impl⟩ := pick 0 1
  obtain ⟨j, j0Impl, j1Impl, j2Impl⟩ := pick 2 3
  refine normLtOne_7 _ (hN _) e'.2 ?_
  rw [map_sub]
  exact subLtOne_2 C hl he (fun δ => hg δ i j) (oneBound_323 _ (hN _) _ hc) (s i j i0 j0Impl i1Impl j1Impl) (s' i j i0 j0Impl i2Impl j2Impl)

theorem mvPolynomialAlgebraMap_10 : binaryPolynomialBinaryPolynomial_4.NormedFieldDerivationCondition := by
  intro K F _ _ _ D B T C a mvPolynomialInProof polynomialMvPolynomial padicValNatInProof e e' ne hl hN hg hq tendstoGtCoeff _ t3Impl hDLeMax t0 hZeroLtOneDistinct notBallCountable he s s'
  obtain ⟨u, hu⟩ : ∃ u : Fin 4 → F, ∀ i, u i = algebraMap K F (polynomialMvPolynomial i - padicValNatInProof i) := ⟨_, fun _ => rfl⟩
  have wittVector : u 3 = 0 := by rw [hu, t3Impl, hDLeMax, sub_zero, map_zero]
  have u0 : u 0 = u 1 + u 2 := by rw [hu, hu, hu, t0, hZeroLtOneDistinct, ← map_add]; congr 1; ring
  have up : ∀ i, (C.S e'.1).w e'.2 (a i) = maxCoordinateValuation ((C.S e'.1).w e'.2) a →
      (C.S e.1).w e.2 (a i) = maxCoordinateValuation ((C.S e.1).w e.2) a := fun i h => by
    obtain ⟨k, hk⟩ := existsExistsMemEqSupUniv ((C.S e.1).w e.2) a
    exact le_antisymm (leSupMemUnivLe_2 _ _ _)
      (hk.ge.trans ((iffEdgeMapDiv C he (ne i) fun δ => hq δ k i).2 ((leSupMemUnivLe_2 _ _ _).trans h.ge)))
  obtain ⟨m, hm⟩ : ∃ m, ∀ i, i ≠ m → (C.S e'.1).w e'.2 (a i) = maxCoordinateValuation ((C.S e'.1).w e'.2) a := by
    by_cases h : ∃ m, (C.S e'.1).w e'.2 (a m) ≠ maxCoordinateValuation ((C.S e'.1).w e'.2) a
    · obtain ⟨m, h⟩ := h
      refine ⟨m, fun i hi => ?_⟩
      have := notBallCountable (i, m) hi
      rcases max_choice ((C.S e'.1).w e'.2 (a i)) ((C.S e'.1).w e'.2 (a m)) with b | b
      · exact b.symm.trans this
      · exact (h (b.symm.trans this)).elim
    · exact ⟨0, fun i _ => by_contra fun z => h ⟨i, z⟩⟩
  have key : ∀ i j, i ≠ m → j ≠ m → ∀ x, x = u j - u i → (C.S e'.1).w e'.2 x < 1 := fun i j hi hj x hx => by
    have := subLtOne_2 C hl he (fun δ => hg δ i j) (by
      rw [map_sub]; exact Valuation.map_sub_le _ (oneBound_323 _ (hN _) _ (tendstoGtCoeff j)) (oneBound_323 _ (hN _) _ (tendstoGtCoeff i)))
      (s i j (up i (hm i hi)) (up j (hm j hj))) (s' i j (hm i hi) (hm j hj))
    rw [hx, hu, hu]
    convert this using 2
    simp only [map_sub]; ring
  obtain ⟨b1Impl, b2Impl⟩ : (C.S e'.1).w e'.2 (u 1) < 1 ∧ (C.S e'.1).w e'.2 (u 2) < 1 := by
    fin_cases m
    · exact ⟨key 3 1 (by decide) (by decide) _ (by rw [wittVector, sub_zero]), key 3 2 (by decide) (by decide) _ (by rw [wittVector, sub_zero])⟩
    · exact ⟨key 2 0 (by decide) (by decide) _ (by rw [u0]; ring), key 3 2 (by decide) (by decide) _ (by rw [wittVector, sub_zero])⟩
    · exact ⟨key 3 1 (by decide) (by decide) _ (by rw [wittVector, sub_zero]), key 1 0 (by decide) (by decide) _ (by rw [u0]; ring)⟩
    · exact ⟨key 2 0 (by decide) (by decide) _ (by rw [u0]; ring), key 1 0 (by decide) (by decide) _ (by rw [u0]; ring)⟩
  intro i
  refine normLtOne_7 _ (hN _) e'.2 ?_
  rw [← hu]
  fin_cases i
  · exact (congrArg _ u0).trans_lt (Valuation.map_add_lt _ b1Impl b2Impl)
  · exact b1Impl
  · exact b2Impl
  · exact (congrArg _ wittVector).trans_lt (by simp)

end Arithmetic.TwoAdicEighthPowers
end
end
