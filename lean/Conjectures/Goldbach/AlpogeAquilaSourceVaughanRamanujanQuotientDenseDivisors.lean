import Main
import Conjectures.NegMoments.MertensLiouvilleRhClosure
import Conjectures.NegMoments.ExpsumUniformGrhClosure
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanQuotientDenseDivisors.LargeDCounts
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanQuotientDenseDivisors.DenseRegime1
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanQuotientDenseDivisors.DenseRegime2Close

open GoldbachDenseDivisors

theorem Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanQuotientDenseDivisors : (by
  classical
  exact
    let A := fun (N h U q v : ℕ) =>
      ∑ d ∈ (q/v).divisors.filter (fun d =>
          U < d ∧ U < (q/v)/d ∧ d.Coprime h ∧ ((q/v)/d).Coprime h ∧
            (N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ)),
        (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((q/v)/d) : ℝ)
    let S := fun (N a q J : ℕ) =>
      ((Finset.Icc (J+1) N) ×ˢ (Finset.Icc (J+1) N)).filter (fun x : ℕ × ℕ =>
        x.1*x.2 ≤ N ∧ (x.1*x.2).Coprime (a*q*N))
    let w := fun x : ℕ × ℕ =>
      (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2
    let F := fun (N a q t D k l R : ℕ) (I : Finset ℕ) =>
      let s := k.lcm l
      let g := k.gcd l
      let Bₛ := ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
      let E := fun (u v : ℕ) => ∏ p ∈ u.primeFactors.filter
        (fun p => ¬ p^u.factorization p ∣ v), p^u.factorization p
      (∑ b ∈ (Finset.range s).filter (fun b : ℕ =>
          (a*q*b) % k = N % k ∧ (a*t*b) % l = N % l),
        ∑ m ∈ (s/g).divisors.filter (fun m =>
          R < g*m^2 ∧ Bₛ < E (g*m) l ∧ Bₛ < E (g*m) k),
          ∑ d ∈ m.divisors.filter (fun d => g*d ≤ R),
            (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
              (((I.filter (fun r => r.Coprime D ∧ r % (g*d) = b % (g*d))).card : ℝ) -
                ((I.card : ℝ)*(D.totient : ℝ)) / ((D : ℝ)*(g : ℝ)*(d : ℝ)))) / ((s/g : ℕ) : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Real.log (N : ℝ)
      let U := ⌊(N : ℝ)^(1/100 : ℝ)⌋₊
      let M := ⌊(N : ℝ)^(11/20 : ℝ)⌋₊
      let J := ⌊(N : ℝ)^(1/2000 : ℝ)⌋₊
      let K := ⌊(N : ℝ)^(1/250 : ℝ)⌋₊
      let G := ⌊(N : ℝ)^(1/10000 : ℝ)⌋₊
      let G₀ := ⌊(N : ℝ)^(1/20000 : ℝ)⌋₊
      let H := ⌊(N : ℝ)^(1/10 : ℝ)⌋₊
      ∀ a h V W R : ℕ, 1 ≤ a → 1 ≤ h → h ∣ a → a.Coprime N →
        (a : ℝ) ≤ L^42 → (h : ℝ) ≤ L^15 →
        L^70 ≤ (V : ℝ) → V ≤ W → (W : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) →
        1 ≤ R → (R : ℝ) ≤ (N : ℝ)^(51/100 : ℝ) →
        let Q : Finset ℕ := (Finset.Icc 1 ((N-1)/(a*R))).filter (fun q : ℕ =>
          q.Coprime N ∧ (N : ℝ)^(49/100 : ℝ) < (q : ℝ))
        let VQ := fun q : ℕ => q.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)
        |∑ q ∈ Q, ∑ t ∈ Q.filter (fun t => q.gcd t ≤ U ∧ (q+H < t ∨ t+H < q)),
          ∑ v ∈ VQ q, ∑ z ∈ VQ t,
            let I := (Finset.Ico R (2*R)).filter (fun r : ℕ =>
              M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N)
            ∑ x ∈ (S N a q J).filter (fun x : ℕ × ℕ => K < x.1*x.2), ∑ y ∈ (S N a t J).filter (fun y : ℕ × ℕ =>
              K < y.1*y.2 ∧ R ≤ G * (x.1*x.2).lcm (y.1*y.2) ∧
                (x.1*x.2).gcd (y.1*y.2) ≤ G₀ ∧
                (x.1*x.2).gcd (y.1*y.2) ∣ max q t-min q t),
                A N h U q v * A N h U t z * w x * w y *
                  F N a q t (h*N) (x.1*x.2) (y.1*y.2) R I| ≤ C * (N : ℝ)^2 / ((R : ℝ)*L^52)) := by
  obtain ⟨c, A, x₀, hc, hA, hx₀, H⟩ :=
    Conjectures.NegMoments.MertensLiouvilleRhClosure riemannHypothesis
  obtain ⟨Cμ, hCμ, hM⟩ := mertens_of_rh_envelope
    ⟨c, A, x₀, hc, hA, hx₀, fun x hx => (H x hx).1⟩
  apply dense_target_of_count hCμ hM
  have hexp : regime1ExpsumEnvelope := by
    obtain ⟨B, y₀, hB, hy₀, h⟩ := Conjectures.NegMoments.ExpsumUniformGrhClosure LFunction_eq_zero_re
    exact ⟨B, y₀, hB, hy₀, fun x α hx => (h x α hx).1⟩
  obtain ⟨C₁, h₁, N₁, hN₁, H₁⟩ := regime1_frozen_of_expsum hexp
  obtain ⟨C₂, h₂, N₂, _, H₂⟩ :=
    regime2_frozen_bound_of_rh_closure riemannHypothesis Conjectures.NegMoments.MertensLiouvilleRhClosure
  refine ⟨C₁ + C₂, add_pos h₁ h₂, max N₁ N₂, hN₁.trans (le_max_left ..), ?_⟩
  intro N hN he a h V W R hr
  have b₁ := H₁ N ((le_max_left ..).trans hN) he a h V W R hr
  have b₂ := H₂ N ((le_max_right ..).trans hN) he a h V W R hr
  rw [regime1_count_partition]
  exact ((abs_add_le _ _).trans (add_le_add b₁ b₂)).trans_eq (by ring)
