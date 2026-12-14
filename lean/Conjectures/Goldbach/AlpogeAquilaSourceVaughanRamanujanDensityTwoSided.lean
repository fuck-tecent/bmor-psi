import Mathlib
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanDensityOneSided
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanQuotientSparseDensity

open Finset
open scoped Classical

open private
  AquilaDensityOneSidedProof.kernel
  AquilaDensityOneSidedProof.moment
  AquilaDensityOneSidedProof.source
  AquilaDensityOneSidedProof.baseSource
  AquilaDensityOneSidedProof.mark
  AquilaDensityOneSidedProof.weight
  AquilaDensityOneSidedProof.edge
  AquilaDensityOneSidedProof.cell
  AquilaDensityOneSidedProof.channel
  AquilaDensityOneSidedProof.oneSide
  from Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanDensityOneSided

namespace AquilaDensityTwoSidedProof

private abbrev allDivisors (_ _ _ : ℕ) : Prop := True

private abbrev bothSides (e k l : ℕ) : Prop := 1 < e.gcd k ∧ 1 < e.gcd l

private theorem all_filter (m R g k l : ℕ) :
    m.divisors.filter (fun d => R < g*d ∧ allDivisors (m/d) k l) =
      m.divisors.filter (fun d => R < g*d) := by
  exact Finset.filter_congr fun _ _ => iff_of_eq (and_true _)

private theorem split_kernel (N a q t D k l R : ℕ) (I : Finset ℕ) :
    AquilaDensityOneSidedProof.kernel allDivisors N a q t D k l R I =
      AquilaDensityOneSidedProof.kernel AquilaDensityOneSidedProof.oneSide N a q t D k l R I + AquilaDensityOneSidedProof.kernel bothSides N a q t D k l R I := by
  classical
  simp only [AquilaDensityOneSidedProof.kernel, ← add_div, ← Finset.sum_add_distrib]
  apply congrArg (fun z : ℝ => z/((k.lcm l/k.gcd l : ℕ) : ℝ))
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro m hm
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have hmd : m ≠ 0 := (Nat.mem_divisors.mp hd).2
  have he : 0 < m/d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hmd)
    (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
  have hk := Nat.gcd_pos_of_pos_left (k/k.gcd l) he
  have hl := Nat.gcd_pos_of_pos_left (l/k.gcd l) he
  by_cases hR : R < (k.gcd l)*d
  · by_cases h : AquilaDensityOneSidedProof.oneSide (m/d) (k/k.gcd l) (l/k.gcd l)
    · have hn : ¬ bothSides (m/d) (k/k.gcd l) (l/k.gcd l) := by
        intro hh
        rcases h with h | h
        · exact (Nat.ne_of_gt hh.1) h
        · exact (Nat.ne_of_gt hh.2) h
      simp only [allDivisors, hR, and_true, true_and, ite_true, h, hn, ite_false, add_zero]
    · have hb : bothSides (m/d) (k/k.gcd l) (l/k.gcd l) := by
        have h₁ : (m/d).gcd (k/k.gcd l) ≠ 1 := fun h₁ => h (Or.inl h₁)
        have h₂ : (m/d).gcd (l/k.gcd l) ≠ 1 := fun h₂ => h (Or.inr h₂)
        exact ⟨by omega, by omega⟩
      simp only [allDivisors, hR, and_true, true_and, ite_true, h, ite_false, zero_add]
      exact (ite_eq_left hb).symm
  · simp only [hR, false_and, ite_false, add_zero]

private theorem split_moment (N a h U V W M J K R G G₀ H : ℕ) :
    AquilaDensityOneSidedProof.moment allDivisors N a h U V W M J K R G G₀ H =
      AquilaDensityOneSidedProof.moment AquilaDensityOneSidedProof.oneSide N a h U V W M J K R G G₀ H +
        AquilaDensityOneSidedProof.moment bothSides N a h U V W M J K R G G₀ H := by
  classical
  simp only [AquilaDensityOneSidedProof.moment, split_kernel, mul_add, Finset.sum_add_distrib]

end AquilaDensityTwoSidedProof

open AquilaDensityTwoSidedProof in
set_option maxHeartbeats 2500000 in
theorem Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanDensityTwoSided : (by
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
          ∑ d ∈ m.divisors.filter (fun d => R < g*d ∧ 1 < (m/d).gcd (k/g) ∧ 1 < (m/d).gcd (l/g)),
            (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
              (((I.card : ℝ)*(D.totient : ℝ)) / ((D : ℝ)*(g : ℝ)*(d : ℝ)))) / ((s/g : ℕ) : ℝ)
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
  classical
  obtain ⟨C, hC, T, hT, hall⟩ := Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanQuotientSparseDensity
  obtain ⟨D, hD, S₀, hS₀, hone⟩ := Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanDensityOneSided
  refine ⟨C+D, by positivity, max T S₀, hT.trans (le_max_left ..), ?_⟩
  intro N hN he L U M J K G G₀ H a h V W R ha hh hha haN haL hhL hVL hVW hW hR hRN
  have hA := hall N ((le_max_left T S₀).trans hN) he a h V W R
    ha hh hha haN haL hhL hVL hVW hW hR hRN
  have hB := hone N ((le_max_right T S₀).trans hN) he a h V W R
    ha hh hha haN haL hhL hVL hVW hW hR hRN
  have hA' : |AquilaDensityOneSidedProof.moment allDivisors N a h U V W M J K R G G₀ H| ≤
      C * (N : ℝ)^2 / ((R : ℝ)*L^52) := by
    simp only [AquilaDensityOneSidedProof.moment, AquilaDensityOneSidedProof.kernel, all_filter]
    exact hA
  change |AquilaDensityOneSidedProof.moment AquilaDensityOneSidedProof.oneSide N a h U V W M J K R G G₀ H| ≤ _ at hB
  change |AquilaDensityOneSidedProof.moment bothSides N a h U V W M J K R G G₀ H| ≤ _
  have hdiff : AquilaDensityOneSidedProof.moment bothSides N a h U V W M J K R G G₀ H =
      AquilaDensityOneSidedProof.moment allDivisors N a h U V W M J K R G G₀ H -
        AquilaDensityOneSidedProof.moment AquilaDensityOneSidedProof.oneSide N a h U V W M J K R G G₀ H := by
    linarith only [split_moment N a h U V W M J K R G G₀ H]
  rw [hdiff]
  exact ((abs_sub _ _).trans (add_le_add hA' hB)).trans_eq (by ring)
