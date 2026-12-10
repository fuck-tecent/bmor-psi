import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.Defs

/-!
Shared objects of the proof of Theorem 1.1 (Section 3 of the paper), used by all lemma files.

Reading guide (sigma = 1/2 + eta, r = eta/8):
* `wt` is the weight w of (3.19), written as a Fejer superposition of exponentials
  `wt x = ∫_{-1}^{1} (1-|ξ|) exp((20 - 2 π i ξ)(1 - x)) dξ = exp(20(1-x)) (sin π(x-1) / (π(x-1)))^2`;
  only `wt k = [k = 1]` for natural `k` and `|wt x| ≤ exp(20(1-x))` are ever used.
* `Wker s t = Γ(s) Γ(t) Efun(s+t)` is the double Mellin transform (3.22) with λ = μ = 0.
* `Mmain` is the parity-weighted main term (3.10); its first summand is written as a torus
  integral `Zmix` (equal to Δ(q) P_q(z), but only its boundedness is needed).
* `Mcont`, `Fq` are the honest (junk-free) continued main term and the error of Section 3.6.
-/

namespace GouB2

noncomputable section

/-! ### Lines and the weight -/

/-- The point `1/2 + η + i x` of the denominator line. -/
def sg (η x : ℝ) : ℂ := ((1 / 2 + η : ℝ) : ℂ) + (x : ℂ) * Complex.I

/-- The point `2 η + i w` of the line carrying `z = s + t - 1`. -/
def zl (η w : ℝ) : ℂ := ((2 * η : ℝ) : ℂ) + (w : ℂ) * Complex.I

/-- The complex rate `20 - 2 π i ξ`. -/
def cxi (ξ : ℝ) : ℂ := 20 - 2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I

/-- The weight `w` of (3.19) as a Fejer integral. -/
def wt (x : ℝ) : ℂ :=
  ∫ ξ in (-1 : ℝ)..1, ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ * (1 - (x : ℂ)))

/-- `F(x) = x w(x)`, the function `F` of Section 3.3 for `W(u,v) = w(u+v)`. -/
def Fw (x : ℝ) : ℂ := (x : ℂ) * wt x

/-- The entire function with `Γ(z) Efun(z) =` Mellin transform of `wt` at `z`. -/
def Efun (z : ℂ) : ℂ :=
  ∫ ξ in (-1 : ℝ)..1, ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ) * (cxi ξ) ^ (-z)

/-- The double Mellin kernel (3.22) for `λ = μ = 0`. -/
def Wker (s t : ℂ) : ℂ := Complex.Gamma s * Complex.Gamma t * Efun (s + t)

/-- The kernel on the product of the two lines, including the factor `N^(s+t)`. -/
def kerN (η : ℝ) (N : ℕ) (p : ℝ × ℝ) : ℂ :=
  Wker (sg η p.1) (sg η p.2) * (N : ℂ) ^ (sg η p.1 + sg η p.2)

/-! ### Prime sums -/

/-- `Ψ(χ, δ) = Σ_m Λ(m) χ(m) exp(-δ m)`. -/
def Psi {q : ℕ} (χ : DirichletCharacter ℂ q) (δ : ℂ) : ℂ :=
  ∑' m : ℕ, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ (m : ZMod q) *
    Complex.exp (-(δ * (m : ℂ)))

/-- `Σ_{m,n} Λ(m) χ(m) Λ(n) conj χ(n) w((m+n)/N)`, written through the Fejer integral. -/
def Schi {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) : ℂ :=
  ∫ ξ in (-1 : ℝ)..1, ((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ) *
    (Psi χ (cxi ξ / (N : ℂ)) * Psi (star χ) (cxi ξ / (N : ℂ)))

/-- The contribution of the primitive characters of conductor `q`, with the parity twist. -/
def Tq (q N : ℕ) : ℂ :=
  if h : q = 0 then 0 else
    haveI : NeZero q := ⟨h⟩
    ∑ χ ∈ prim q, χ (-1 : ZMod q) * Schi χ N

/-- Number of primitive characters modulo `q` (with value 1 at `q = 1`). -/
def phiStar (q : ℕ) : ℕ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    if q = 1 then 1 else (prim q).card

/-- Sum over primitive characters modulo `q` of `χ(-1) χ(m) conj χ(n)`. -/
def charSum (q m n : ℕ) : ℂ :=
  if h : q = 0 then 0 else
    haveI : NeZero q := ⟨h⟩
    ∑ χ ∈ prim q, χ (-1 : ZMod q) * χ (m : ZMod q) * (star χ) (n : ZMod q)

/-- The detector obtained by summing `charSum` over all conductors `q ∣ N`. -/
def detectSum (N m n : ℕ) : ℂ := ∑ q ∈ N.divisors, charSum q m n

/-- The largest divisor of `N` coprime to `k`. -/
def coprimePart (N k : ℕ) : ℕ :=
  ∏ p ∈ N.primeFactors.filter (fun p => ¬ p ∣ k), p ^ (N.factorization p)

/-- A majorant of the terms with `(mn, N) > 1` in the weighted detector sum. -/
def discTerm (N m n : ℕ) : ℝ :=
  if Nat.Coprime (m * n) N then 0 else
    ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n *
      Real.exp (20 * (1 - ((m + n : ℕ) : ℝ) / (N : ℝ))) *
      (if coprimePart N (m * n) ∣ m + n then (Nat.totient (coprimePart N (m * n)) : ℝ) else 0)

/-! ### Logarithmic derivatives and ratios with the parity twist -/

/-- `L'/L (s, χ)`. -/
def LD {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s

/-- The parity-weighted sum of products of logarithmic derivatives. -/
def Lam (q : ℕ) [NeZero q] (s t : ℂ) : ℂ :=
  ∑ χ ∈ prim q, χ (-1 : ZMod q) * LD χ s * LD (star χ) t

/-- The parity-weighted ratios sum, left side of (3.3). -/
def Rsgn (q : ℕ) [NeZero q] (a b s t : ℂ) : ℂ :=
  ∑ χ ∈ prim q, χ (-1 : ZMod q) *
    (DirichletCharacter.LFunction χ a * DirichletCharacter.LFunction (star χ) b /
      (DirichletCharacter.LFunction χ s * DirichletCharacter.LFunction (star χ) t))

/-- `h_0 - h_1` of Section 3.1, with `h_e = X_e(1-b) X_e(1-a)`. -/
def hdiff (q : ℕ) (a b : ℂ) : ℂ :=
  Xqe q 0 (1 - b) * Xqe q 0 (1 - a) - Xqe q 1 (1 - b) * Xqe q 1 (1 - a)

/-- `h_0 + h_1` of Section 3.1. -/
def hsum (q : ℕ) (a b : ℂ) : ℂ :=
  Xqe q 0 (1 - b) * Xqe q 0 (1 - a) + Xqe q 1 (1 - b) * Xqe q 1 (1 - a)

/-! ### Singular series objects, Section 2.1 and 2.2 -/

/-- The local factor `F_p(z)` of (2.3). -/
def Fp (p : ℕ) (z : ℂ) : ℂ := (1 - 2 / (p : ℂ) + (p : ℂ) ^ (-1 - z)) / (1 - 1 / (p : ℂ)) ^ 2

/-- The Euler product of `F_p(z)` over primes not dividing `q`. -/
def Gq (q : ℕ) (z : ℂ) : ℂ := ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then Fp p z else 1

/-- `(q/φ(q))^2`. -/
def qfac (q : ℕ) : ℂ := ((q : ℂ) / (Nat.totient q : ℂ)) ^ 2

/-- `D_q(z)` of (2.4). Away from `z = 1` only. -/
def Dq (q : ℕ) (z : ℂ) : ℂ :=
  qfac q * riemannZeta z * Gq q z * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (z - 1))

/-- `C_q(z)` of (2.6), second expression. Away from `z = 0` only. -/
def Cq (q : ℕ) (z : ℂ) : ℂ :=
  qfac q * riemannZeta (1 - z) * Gq q z * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (z - 1))

/-- `K_q(h)` of Section 2.2, exactly as in the verified projection module. -/
def Kq (q h : ℕ) : ℝ :=
  (q:ℝ)/(Nat.totient q:ℝ)^2 *
    (∑ d ∈ (q.gcd h).divisors, (d:ℝ) * (ArithmeticFunction.moebius (q/d):ℝ)) *
    (∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then
      if p ∣ h then (p:ℝ) / ((p:ℝ)-1) else (p:ℝ)*((p:ℝ)-2)/((p:ℝ)-1)^2 else 1)

/-- `(1/2πi) ∫_{(2η)} (N/q)^z D_q(z) Fhat(z) dz` with `Fhat(z) = Γ(1+z) Efun(1+z)`. -/
def Iq (η : ℝ) (q N : ℕ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) * ∫ w : ℝ, (N : ℂ) ^ (zl η w) * (q : ℂ) ^ (-(zl η w)) * Dq q (zl η w) *
    (Complex.Gamma (1 + zl η w) * Efun (1 + zl η w))

/-! ### The parity-weighted main term (3.10) -/

/-- The mixed Taylor coefficient `∂_u ∂_v f (0,0)` as an iterated circle integral of radius `r`. -/
def mixCoeff (r : ℝ) (f : ℂ → ℂ → ℂ) : ℂ :=
  ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ 2 *
    circleIntegral (fun u => circleIntegral (fun v => f u v / (u ^ 2 * v ^ 2)) 0 r) 0 r

/-- Mixed coefficient of `Z_q(s+u, t+v; s, t)` (it equals `P_q(s+t-1)` of (2.7)). -/
def Zmix (η : ℝ) (q : ℕ) (s t : ℂ) : ℂ := mixCoeff (η / 8) (fun u v => Zq q (s + u) (t + v) s t)

/-- `Δ(q) = M_0(q) - M_1(q)`. -/
def Delta (q : ℕ) [NeZero q] : ℂ := (Me q 0 : ℂ) - (Me q 1 : ℂ)

/-- `M_0 X_0(a) X_0(b) - M_1 X_1(a) X_1(b)`. -/
def Xdiff (q : ℕ) [NeZero q] (a b : ℂ) : ℂ :=
  (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b - (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b

/-- The main term (3.10) of the parity-weighted logarithmic-derivative sum. -/
def Mmain (η : ℝ) (q : ℕ) [NeZero q] (s t : ℂ) : ℂ :=
  Delta q * Zmix η q s t + Xdiff q s t * Cq q (s + t - 1)

/-! ### Junk-free continuation of the ratios main term, Section 3.6 -/

/-- `1/ζ(w)` with the correct value `0` at the pole `w = 1`. -/
def invZeta (w : ℂ) : ℂ := by
  classical
  exact if w = 1 then 0 else (riemannZeta w)⁻¹

/-- `1/ζ_q(w)` with the correct value at `w = 1`. -/
def invZetaQ (q : ℕ) (w : ℂ) : ℂ := invZeta w * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-w))⁻¹

/-- `Z_q(a,b;c,d)` with honest reciprocal zeta factors (still singular on `a + b = 1`). -/
def ZqH (q : ℕ) (a b c d : ℂ) : ℂ :=
  zetaQ q (a + b) * zetaQ q (c + d) * invZetaQ q (a + d) * invZetaQ q (b + c) * Aq q a b c d

/-- The two main terms with honest reciprocal zeta factors. -/
def rawH (q : ℕ) [NeZero q] (a b s t : ℂ) : ℂ :=
  ((prim q).card : ℂ) * ZqH q a b s t + Hq q a b * ZqH q (1 - b) (1 - a) s t

/-- The main term continued across `a + b = 1` in the variable `a`. -/
def Mcont (q : ℕ) [NeZero q] (a b s t : ℂ) : ℂ := by
  classical
  exact if a + b = 1 then Filter.limUnder (nhdsWithin a {a}ᶜ) (fun z : ℂ => rawH q z b s t)
    else rawH q a b s t

/-- The error of the ratios formula, `R_q - M_q`, as a function of the numerator arguments. -/
def Fq (q : ℕ) [NeZero q] (a b s t : ℂ) : ℂ := Rsum q a b s t - Mcont q a b s t

end

end GouB2
