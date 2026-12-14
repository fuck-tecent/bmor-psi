import Main
import Conjectures.NegMoments.ExpsumUniformGrhClosure
import Conjectures.Goldbach.AlpogeAquilaGrhShortVonMangoldtRow.Core

theorem Conjectures.Goldbach.AlpogeAquilaGrhShortVonMangoldtRow : (by
  classical
  exact
    let Lshort := fun (Z n : ℕ) =>
      ∑ k ∈ n.divisors.filter (fun k => k ≤ Z),
        (ArithmeticFunction.moebius k : ℝ) * Real.log ((n/k : ℕ) : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Real.log (N : ℝ)
      let U := ⌊(N : ℝ)^(1/100 : ℝ)⌋₊
      let M := ⌊(N : ℝ)^(11/20 : ℝ)⌋₊
      let Z := ⌊(N : ℝ)^(1/1000 : ℝ)⌋₊
      ∀ a h V W r : ℕ, 1 ≤ a → 1 ≤ h → h ∣ a → a.Coprime N →
        (a : ℝ) ≤ L^42 → (h : ℝ) ≤ L^15 →
        L^70 ≤ (V : ℝ) → V ≤ W → (W : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) →
        1 ≤ r → r.Coprime h → (r : ℝ) ≤ (N : ℝ)^(51/100 : ℝ) →
        |∑ v ∈ (Finset.Icc V W).filter (fun v => v.Coprime N),
          ∑ d ∈ (Finset.Icc (U+1) ((N-1)/(a*r*v*(U+1)))).filter
            (fun d => d.Coprime (h*N) ∧ (N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ)),
          ∑ e ∈ (Finset.Icc (max (U+1) (M/(d*r)+1)) ((N-1)/(a*r*v*d))).filter
            (fun e => e.Coprime (h*N) ∧ (N : ℝ)^(49/100 : ℝ) < ((v*d*e : ℕ) : ℝ)),
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) *
              Lshort Z (N-a*r*v*d*e)| ≤ C * (N : ℝ)^(1999/2000 : ℝ) / (r : ℝ)) := by
  obtain ⟨C,x0,hC,hx0,h⟩ := Conjectures.NegMoments.ExpsumUniformGrhClosure LFunction_eq_zero_re
  exact AquilaAudited.fromExpsum ⟨C, x0, hC, hx0, fun x α hx => (h x α hx).1⟩
