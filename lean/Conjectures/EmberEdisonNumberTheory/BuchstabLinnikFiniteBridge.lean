import Mathlib
import Conjectures.Goldbach.PortLinnikBinaryExponentList
import Conjectures.Goldbach.PortLinnikPositiveDyadicPadding

/-
Independent proof of a statement motivated by Visio-Vanitas and collaborators.
Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/1+1/OnePlusOne/Linnik/Reduction.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabLinnikFiniteBridge :
    (∀ (C e K : ℕ), 1 ≤ K → K ≤ e → 2 ^ e + 4 ≤ C →
  (∀ n : ℕ, 4 ≤ n → n ≤ C → Even n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q) →
  ∀ N : ℕ, Even N → 2 * K + 4 ≤ N → N ≤ C + (2 ^ (K + 1) - 2) * 2 ^ e →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      ∃ exponents : List ℕ, exponents.length = K ∧
        (∀ k ∈ exponents, 1 ≤ k) ∧
        N = p + q + (exponents.map (fun k => (2 : ℕ)^k)).sum) := by
  intro C e K hK hKe hCap base N hEven hMin hMax
  by_cases hNear : N ≤ C + 2 * K
  · have hEvenBase : Even (N - 2 * K) := by
      rw [Nat.even_iff] at hEven ⊢
      omega
    obtain ⟨p, q, hp, hq, hSum⟩ := base (N - 2 * K) (by omega) (by omega) hEvenBase
    refine ⟨p, q, hp, hq, List.replicate K 1, by simp, ?_, ?_⟩
    · intro k hk
      exact (List.mem_replicate.mp hk).2.ge
    · have hReplicate :
          ((List.replicate K 1).map (fun k => (2 : ℕ)^k)).sum = 2 * K := by
        simp [Nat.mul_comm]
      rw [hReplicate]
      omega
  let P : ℕ := 2 ^ e
  let j : ℕ := (N - C - 1) / P + 1
  let d : ℕ := j * P
  have hP : 0 < P := by dsimp [P]; positivity
  have hPC : P + 4 ≤ C := hCap
  have hRemainder := Nat.mod_lt (N - C - 1) hP
  have hDecomp : d + (N - C - 1) % P = N - C - 1 + P := by
    dsimp [d, j]
    rw [Nat.add_mul, one_mul, Nat.mul_comm ((N - C - 1) / P) P]
    have hd := Nat.div_add_mod (N - C - 1) P
    omega
  have hCover : N ≤ C + d := by omega
  have hBaseMin : 4 ≤ N - d := by omega
  have hBaseMax : N - d ≤ C := by omega
  have hScaleEven : 2 ∣ P := by
    change 2 ∣ (2 : ℕ)^e
    exact dvd_pow_self 2 (by omega)
  have hEvenBase : Even (N - d) := by
    have hdEven : 2 ∣ d := dvd_trans hScaleEven (dvd_mul_left P j)
    rw [Nat.even_iff] at hEven ⊢
    have hdMod := Nat.mod_eq_zero_of_dvd hdEven
    omega
  obtain ⟨p, q, hp, hq, hSum⟩ := base (N - d) hBaseMin hBaseMax hEvenBase
  let U : ℕ := 2 ^ (K + 1) - 2
  have hj : j ≤ U := by
    have hMax' : N ≤ C + U * P := hMax
    by_contra! h
    have hMul := Nat.mul_le_mul_right P (show U + 1 ≤ j by omega)
    rw [Nat.add_mul, one_mul] at hMul
    change U * P + P ≤ d at hMul
    omega
  let digits : ℕ → ℕ → List ℕ :=
    Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
      (fun _ previous m =>
        let rest := (previous (m / 2)).map (fun k => k + 1)
        if m % 2 = 1 then 0 :: rest else rest)
  have hdigit :
      (∀ b m : ℕ, m < 2 ^ b → ((digits b m).map (fun k => (2 : ℕ)^k)).sum = m) ∧
      (∀ b m : ℕ, (digits b m).length ≤ b) ∧
      (∀ b m : ℕ, 1 ≤ b → m ≤ 2 ^ b - 2 → (digits b m).length ≤ b - 1) :=
    Conjectures.Goldbach.PortLinnikBinaryExponentList
  have hPow : 2 ≤ (2 : ℕ)^(K+1) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ K+1 by omega)
  have hjLt : j < 2^(K+1) := by dsimp [U] at hj; omega
  have hDigitSum := hdigit.1 (K+1) j hjLt
  let xs := (digits (K+1) j).map (fun k => k + e)
  have hlen : xs.length ≤ K := by
    simpa [xs] using hdigit.2.2 (K+1) j (by omega) hj
  have hTerms : ∀ k ∈ xs, e ≤ k := by
    intro k hk
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
    omega
  have hShiftedSum : (xs.map (fun k => (2 : ℕ)^k)).sum = d := by
    dsimp [xs, d, P]
    rw [List.map_map]
    change ((digits (K+1) j).map (fun k => (2 : ℕ)^(k+e))).sum = j * 2^e
    simp only [pow_add]
    rw [List.sum_map_mul_right, hDigitSum]
  cases hx : xs with
  | nil =>
    have hjPos : 0 < j := Nat.succ_pos _
    have hdPos : 0 < d := Nat.mul_pos hjPos hP
    rw [hx] at hShiftedSum
    simp at hShiftedSum
    omega
  | cons k rest =>
    have hHead := hTerms k (by rw [hx]; simp)
    have hTail : ∀ i ∈ rest, 1 ≤ i := by
      intro i hi
      have h := hTerms i (by rw [hx]; exact List.mem_cons_of_mem _ hi)
      omega
    have hLength : (k :: rest).length ≤ K := hx ▸ hlen
    let m := K - (k :: rest).length
    have hm : m + 1 ≤ k := by simp only [m, List.length_cons] at *; omega
    obtain ⟨out, hOutLen, hOutPos, hOutSum⟩ :=
      Conjectures.Goldbach.PortLinnikPositiveDyadicPadding m k rest hm hTail
    have hOutLength : out.length = K :=
      hOutLen.trans (Nat.add_sub_of_le hLength)
    refine ⟨p, q, hp, hq, out, hOutLength, hOutPos, ?_⟩
    rw [hOutSum, ← hx, hShiftedSum]
    omega
