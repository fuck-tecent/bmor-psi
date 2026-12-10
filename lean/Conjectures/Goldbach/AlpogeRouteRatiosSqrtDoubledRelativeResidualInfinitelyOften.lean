import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledSelectorPrincipalUpper
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledPrincipalAbelBudget
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledCoprimeResidualProjection
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFourMultipleTotientLaplaceBudget
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFourMultipleAnchoredMassLaplaceFloor
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledPrincipalAnchorDeletions

/-!
# A relative residual lower bound along an unbounded sequence

Compare the principal term with the doubled moment (62364f2d0) by
the Abel and deletion bounds (73a74b6a4, 22c76bdce). The exact
projection (698022edb) reduces the question to a mass lower bound.
The two Laplace estimates (1a0b9cbbe, 65f6bfc6c) force this on
arbitrarily large multiples of four. No zero location result is used
beyond the hypotheses of the imported estimates.
-/

open Filter Conjectures.Goldbach

namespace RelativeLaplace
noncomputable section

def W (x : ℝ) (k : ℕ) :=
  ((4*(k+1) : ℕ) : ℝ)^2 * Real.exp (-((4*(k+1) : ℕ) : ℝ)/x)

def T (x : ℝ) (k : ℕ) :=
  W x k * ((4*(k+1) : ℕ) : ℝ) / ((4*(k+1) : ℕ).totient:ℝ)

private lemma large_mass (m : ℕ → ℝ) (B : ℕ)
    (hs : ∀ x : ℝ, 0 < x → Summable (fun k : ℕ => W x k * m (4*(k+1))))
    (hl : ∀ᶠ x : ℝ in atTop, 3/8 ≤ (∑' k : ℕ, W x k * m (4*(k+1))) / x^3) :
    ∃ N : ℕ, B ≤ N ∧ 4 ∣ N ∧
      (1/5:ℝ)*N/N.totient + 1/512 ≤ m N := by
  by_contra! h
  let E (k : ℕ) := if k < B then
    ((4*(k+1):ℕ):ℝ)^2 * |m (4*(k+1))| else 0
  have hE : Summable E :=
    summable_of_ne_finset_zero (s := Finset.range B) (by
      intro k hk
      simp only [E, ite_eq_right (mt Finset.mem_range.mpr hk)])
  have hbudget :
      (∀ x : ℝ, 0 < x → Summable (W x) ∧ Summable (T x)) ∧
      (∀ᶠ x : ℝ in atTop, (∑' k, W x k)/x^3 ≤ 1 ∧ (∑' k, T x k)/x^3 ≤ 7/4) :=
    AlpogeRouteRatiosSqrtFourMultipleTotientLaplaceBudget
  obtain ⟨x, hfloor, ⟨hw, ht⟩, hx, hC⟩ :=
    (hl.and (hbudget.2.and ((eventually_ge_atTop (1:ℝ)).and
      (eventually_ge_atTop (64 * ∑' k, E k))))).exists
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hsmall : (∑' k, E k) / x^3 ≤ 1/64 := by
    rw [div_le_iff₀ (by positivity : 0 < x^3)]
    linarith only [hC, le_self_pow₀ hx (by decide : (3:ℕ) ≠ 0)]
  obtain ⟨hsw, hst⟩ := hbudget.1 x hx0
  have hdom (k : ℕ) :
      W x k * m (4*(k+1)) ≤ (1/5:ℝ)*T x k + (1/512)*W x k + E k := by
    have hW : 0 ≤ W x k := by unfold W; positivity
    have hT : 0 ≤ T x k := by unfold T; positivity
    by_cases hk : k < B
    · apply le_add_of_nonneg_of_le (by positivity)
      simp only [E, ite_eq_left hk]
      refine (mul_le_mul_of_nonneg_left (le_abs_self _) hW).trans ?_
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      unfold W
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hx0.le))
    · simp only [E, ite_eq_right hk, add_zero]
      refine (mul_le_mul_of_nonneg_left (h (4*(k+1)) (by omega) (dvd_mul_right _ _)).le hW).trans_eq ?_
      unfold T
      ring
  have htot := (hs x hx0).tsum_le_tsum hdom
    (((hst.mul_left (1/5:ℝ)).add (hsw.mul_left (1/512:ℝ))).add hE)
  rw [Summable.tsum_add ((hst.mul_left _).add (hsw.mul_left _)) hE,
    Summable.tsum_add (hst.mul_left _) (hsw.mul_left _), tsum_mul_left, tsum_mul_left] at htot
  have hi := div_le_div_of_nonneg_right htot (show 0 ≤ x^3 by positivity)
  rw [add_div, add_div, mul_div_assoc, mul_div_assoc] at hi
  linarith only [hi, hfloor, hw, ht, hsmall]

end
end RelativeLaplace

private lemma half_ratio {N : ℕ} (hn : 0 < N) (h : 4 ∣ N) :
    ((N/2).totient:ℝ) / (N.totient:ℝ) = 1/2 := by
  have hp : (0:ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have he : N.totient = 2 * (N/2).totient := by
    have h₂ : 2 ∣ N := dvd_trans (by decide : 2 ∣ 4) h
    have ht := Nat.mul_div_cancel' h₂
    have hh : Even (N/2) := by
      obtain ⟨k,hk⟩ := h
      exact ⟨k, by omega⟩
    exact (congrArg Nat.totient ht.symm).trans (Nat.totient_two_mul_of_even hh)
  rw [div_eq_div_iff hp.ne' (by norm_num : (2:ℝ) ≠ 0), one_mul, mul_comm]
  exact_mod_cast he.symm

private lemma normalize_upper {x φ I A B : ℝ} (hx : 0 < x) (hφ : 0 < φ)
    (hi : I ≤ 43/100) (ha : |A - x^2 * I| / (x * φ) ≤ 1/1024)
    (hd : 0 ≤ A - B) :
    B/(x * φ) ≤ (43/100)*(x/φ) + 1/1024 := by
  have h : (A - x^2 * I) / (x * φ) ≤ 1/1024 :=
    (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans ha
  have hf : x^2 * I / (x * φ) ≤ (43/100)*(x/φ) := by
    rw [show x^2 * I / (x * φ) = I*(x/φ) by field_simp]
    exact mul_le_mul_of_nonneg_right hi (by positivity)
  have hb := div_le_div_of_nonneg_right (sub_nonneg.mp hd) (show 0 ≤ x*φ by positivity)
  rw [sub_div] at h
  linarith only [hf, h, hb]

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledRelativeResidualInfinitelyOften : (by
  classical
  exact
    let w := fun u : ℝ =>
      u^64*Real.exp (84*(1-u))*(Real.sinc (2*Real.pi*(u-1)))^2
    let Λ := ArithmeticFunction.vonMangoldt
    let integralMain := (Real.pi/8)*(∫ u : ℝ in Set.Ioi (0 : ℝ), u^2*w u)
    let count := fun (N : ℕ) (p : ℕ × ℕ) =>
      Real.sqrt ((p.1 : ℝ)/N*((p.2 : ℝ)/N))*Λ p.1*Λ p.2*
        w (((p.1 : ℝ)+(p.2 : ℝ))/N)
    let anchor := fun (η : ℝ) (n : ℕ) => if n = 0 then (0 : ℝ) else 1-(n : ℝ)^(η-5/2)
    let coprimeCount := fun (N : ℕ) (η : ℝ) (p : ℕ × ℕ) =>
      if N.Coprime (p.1*p.2) then count N p*anchor η p.1*anchor η p.2 else 0
    let prim := fun (q : ℕ) [NeZero q] =>
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let P0 := fun (N : ℕ) (η : ℝ) =>
      (∑' p : ℕ × ℕ, coprimeCount N η p)/((N : ℝ)*(N.totient : ℝ))
    let coeff := fun (N j n : ℕ) (η : ℝ) =>
      if N.Coprime n then
        Λ n/Real.sqrt (n : ℝ)*anchor η n*((n : ℝ)/(N : ℝ))^(j+1)*
          Real.exp (-84*(n : ℝ)/(N : ℝ))
      else 0
    let F := fun (q N j : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η θ : ℝ) =>
      ∑' n : ℕ, (coeff N j n η : ℂ)*χ (n : ZMod q)*
        Complex.exp (((2*Real.pi*θ*(n : ℝ)/(N : ℝ) : ℝ) : ℂ)*Complex.I)
    let spectrum := fun (q N : ℕ) [NeZero q] (η : ℝ) =>
      ∫ θ : ℝ in Set.Icc (-2 : ℝ) 2,
        ((1-|θ|/2)/2)*(Complex.exp (-((2*Real.pi*θ : ℝ) : ℂ)*Complex.I)*
          (∑ χ ∈ prim q, χ (-1 : ZMod q)*∑ j ∈ Finset.range 65,
            (Nat.choose 64 j : ℂ)*F q N j χ η θ*star (F q N (64-j) χ η (-θ)))).re
    let remaining := fun (N : ℕ) (η : ℝ) =>
      Real.exp 84/(N.totient : ℝ)*(∑ q ∈ (N/2).divisors.filter (fun q => 2 ≤ q),
        if hq : q = 0 then 0 else @spectrum q N ⟨hq⟩ η)
    let mass := fun (N : ℕ) (η : ℝ) =>
      ∑ n ∈ Finset.range (N+1),
        if N.Coprime n then
          Real.sqrt ((n : ℝ)*((N-n : ℕ) : ℝ))/(N : ℝ)^2*
            Λ n*Λ (N-n)*anchor η n*anchor η (N-n)
        else 0
    let ap4 := ∀ r : (ZMod 4)ˣ,
      Filter.Tendsto (fun x : ℝ =>
        (∑ n ∈ (Finset.range (⌊x⌋₊+1)).filter (fun n : ℕ => (n : ZMod 4) = (r : ZMod 4)),
           ArithmeticFunction.vonMangoldt n)/x)
        Filter.atTop (nhds (1/2 : ℝ))
    (∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) →
    ap4 → ∀ B : ℕ,
      ∃ N : ℕ, B ≤ N ∧ 4000000000000000000 ≤ N ∧ 4 ∣ N ∧
        -(1/3 : ℝ)*(N : ℝ)/(N.totient : ℝ) ≤ remaining N (1/32)) := by
  intro w Λ integralMain count anchor coprimeCount prim P0 coeff F spectrum remaining mass ap4
    hRH hAP B
  obtain ⟨hs, hl⟩ := AlpogeRouteRatiosSqrtFourMultipleAnchoredMassLaplaceFloor hAP
  obtain ⟨N, hB, h4, hm⟩ := RelativeLaplace.large_mass
    (fun N => mass N (1/32)) (max B 4000000000000000000) hs hl
  obtain ⟨hBN, hN⟩ := max_le_iff.mp hB
  have hpos : 0 < N := by omega
  have hEven : Even N := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4)
  refine ⟨N, hBN, hN, h4, ?_⟩
  have hmain : integralMain ≤ 43/100 := by
    have he : (fun u : ℝ => u^2*w u) =
        fun u : ℝ => u^66*Real.exp (84*(1-u))*Real.sinc (2*Real.pi*(u-1))^2 := by
      funext u
      dsimp only [w]
      ring
    dsimp only [integralMain]
    rw [he]
    exact AlpogeRouteRatiosSqrtDoubledSelectorPrincipalUpper
  have hd := (AlpogeRouteRatiosSqrtDoubledPrincipalAnchorDeletions N hN (1/32)
    (by norm_num) (by norm_num)).2.2.1
  have ha := (AlpogeRouteRatiosSqrtDoubledPrincipalAbelBudget hRH N hN).2
  have hu : P0 N (1/32) ≤ (43/100)*((N:ℝ)/N.totient) + 1/1024 :=
    normalize_upper (by exact_mod_cast hpos)
      (by exact_mod_cast Nat.totient_pos.mpr hpos) hmain ha hd
  have heq : P0 N (1/32) + remaining N (1/32) =
      ((N/2).totient:ℝ)/N.totient * mass N (1/32) :=
    AlpogeRouteRatiosSqrtDoubledCoprimeResidualProjection N (by omega) hEven (1/32)
      (by norm_num) (by norm_num)
  rw [half_ratio hpos h4] at heq
  rw [mul_div_assoc] at hm ⊢
  have ht : (0:ℝ) ≤ (N:ℝ)/N.totient := by positivity
  linarith only [ht, heq, hm, hu]
