import Mathlib
import Main
import Conjectures.Goldbach.KcOmegaTargetBetahat
import Conjectures.Goldbach.KcOmegaBetahatSumV2

namespace KcOmegaAAT

open Finset
open scoped BigOperators Classical

noncomputable section

private def gammaF (k : ℕ) : ℝ :=
  if 7 ≤ k then ((k : ℝ) - 6) / (2 * (k : ℝ) + 4) else 0

private def phiTable (n : ℕ) : ℕ → ℕ → ℝ :=
  Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => (1 : ℝ))
    (fun t phi s =>
      if s ≤ t then phi s
      else 1 - ∑ i ∈ Finset.Icc 1 (t + 1),
        (Nat.choose (t + 1) i : ℝ) * (gammaF (n - (t + 1) + i)) ^ i * phi (t + 1 - i))

private lemma gammaF_nonneg (k : ℕ) : 0 ≤ gammaF k := by
  unfold gammaF
  split_ifs with h
  · have hk : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
    exact div_nonneg (by linarith) (by linarith)
  · exact le_rfl

private lemma gammaF_lt_half (k : ℕ) : gammaF k < 1 / 2 := by
  unfold gammaF
  split_ifs with h
  · have hk : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · norm_num

private lemma gammaF_mono {a b : ℕ} (h : a ≤ b) : gammaF a ≤ gammaF b := by
  unfold gammaF
  by_cases h1 : 7 ≤ a
  · have h2 : 7 ≤ b := le_trans h1 h
    rw [ite_eq_left h1, ite_eq_left h2]
    have ha : (7 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
    have hab : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · rw [ite_eq_right h1]
    by_cases h2 : 7 ≤ b
    · rw [ite_eq_left h2]
      have hb : (7 : ℝ) ≤ (b : ℝ) := by exact_mod_cast h2
      exact div_nonneg (by linarith) (by linarith)
    · rw [ite_eq_right h2]

private lemma phiTable_eq_diag (n : ℕ) : ∀ t s : ℕ, s ≤ t → phiTable n t s = phiTable n s s := by
  intro t
  induction t with
  | zero =>
    intro s hs
    have hs0 : s = 0 := by omega
    subst hs0; rfl
  | succ t ih =>
    intro s hs
    by_cases hst : s ≤ t
    · change (if s ≤ t then phiTable n t s else _) = phiTable n s s
      rw [ite_eq_left hst]
      exact ih s hst
    · have heq : s = t + 1 := by omega
      subst heq; rfl

private lemma phiTable_diag_pos {n : ℕ} (hn : 7 ≤ n) (d : ℕ) (hd : d ≤ n) :
    0 < phiTable n d d := by
  have hsum := Conjectures.Goldbach.KcOmegaBetahatSumV2 n hn (n - d) (Nat.sub_le n d)
  dsimp only at hsum
  have hsub : n - (n - d) = d := by omega
  rw [hsub] at hsum
  let termFn : (Fin d → ℕ) → ℝ := fun v =>
    if (∑ i : Fin d, v i) ≤ d ∧
        (∀ K ∈ Finset.Icc (n - d + 1) n,
          ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < K - (n - d)), v i < K - (n - d)) then
      ((Nat.factorial d : ℝ) / ((∏ i : Fin d, (Nat.factorial (v i) : ℝ)) *
        (Nat.factorial (d - ∑ i : Fin d, v i) : ℝ))) *
      (∏ i : Fin d, (gammaF (n - d + 1 + (i : ℕ)) - gammaF (n - d + (i : ℕ))) ^ (v i)) *
        (1 - gammaF n) ^ (d - ∑ i : Fin d, v i)
    else 0
  have heq : phiTable n d d =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin d => Finset.range (n + 1)), termFn v := by
    refine hsum.trans ?_
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [termFn]
    by_cases hc : (∑ i : Fin d, v i) ≤ d ∧
        (∀ K ∈ Finset.Icc (n - d + 1) n,
          ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < K - (n - d)), v i < K - (n - d))
    · rw [ite_eq_left hc, ite_eq_left hc]; rfl
    · rw [ite_eq_right hc, ite_eq_right hc]
  rw [heq]
  let v0 : Fin d → ℕ := fun _ => 0
  have hv0_mem : v0 ∈ Fintype.piFinset (fun _ : Fin d => Finset.range (n + 1)) :=
    Fintype.mem_piFinset.mpr fun _ => Finset.mem_range.mpr (Nat.succ_pos n)
  have hv0_cond : (∑ i : Fin d, v0 i) ≤ d ∧
      ∀ K ∈ Finset.Icc (n - d + 1) n,
        ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < K - (n - d)), v0 i < K - (n - d) := by
    refine ⟨by simp [v0], fun K hK => ?_⟩
    have hK1 := (Finset.mem_Icc.mp hK).1
    simp only [v0, Finset.sum_const_zero]
    omega
  have hterm_nn : ∀ v ∈ Fintype.piFinset (fun _ : Fin d => Finset.range (n + 1)), 0 ≤ termFn v := by
    intro v _
    dsimp only [termFn]
    split_ifs
    · have h1 : 0 ≤ (Nat.factorial d : ℝ) / ((∏ i : Fin d, (Nat.factorial (v i) : ℝ)) *
          (Nat.factorial (d - ∑ i : Fin d, v i) : ℝ)) := by positivity
      have h2 : 0 ≤ ∏ i : Fin d, (gammaF (n - d + 1 + (i : ℕ)) - gammaF (n - d + (i : ℕ))) ^ (v i) :=
        Finset.prod_nonneg fun i _ => pow_nonneg (sub_nonneg.mpr (gammaF_mono (by omega))) _
      have h3 : 0 ≤ (1 - gammaF n) ^ (d - ∑ i : Fin d, v i) :=
        pow_nonneg (by linarith [gammaF_lt_half n]) _
      exact mul_nonneg (mul_nonneg h1 h2) h3
    · exact le_rfl
  have hsingle : termFn v0 ≤ ∑ v ∈ Fintype.piFinset (fun _ : Fin d => Finset.range (n + 1)), termFn v :=
    Finset.single_le_sum hterm_nn hv0_mem
  have hv0_pos : 0 < termFn v0 := by
    dsimp only [termFn]
    rw [ite_eq_left hv0_cond]
    simp only [v0, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one, one_mul,
      Finset.sum_const_zero, Nat.sub_zero, pow_zero, mul_one]
    have hfac : (Nat.factorial d : ℝ) ≠ 0 := by positivity
    rw [div_self hfac, one_mul]
    exact pow_pos (by linarith [gammaF_lt_half n]) d
  exact lt_of_lt_of_le hv0_pos hsingle

private lemma phiTable_succ_diag (n t : ℕ) :
    phiTable n (t + 1) (t + 1) =
      1 - ∑ i ∈ Finset.Icc 1 (t + 1),
        (Nat.choose (t + 1) i : ℝ) * (gammaF (n - (t + 1) + i)) ^ i *
          phiTable n t (t + 1 - i) := by
  change (if t + 1 ≤ t then phiTable n t (t + 1) else
    1 - ∑ i ∈ Finset.Icc 1 (t + 1),
      (Nat.choose (t + 1) i : ℝ) * (gammaF (n - (t + 1) + i)) ^ i *
        phiTable n t (t + 1 - i)) = _
  rw [ite_eq_right (by omega)]

lemma betaHat_pos {n : ℕ} (hn : 7 ≤ n) : 0 < 1 - phiTable n n n := by
  have hn1 : n - 1 + 1 = n := by omega
  have hstep : phiTable n n n =
      1 - ∑ i ∈ Finset.Icc 1 n, (Nat.choose n i : ℝ) * (gammaF i) ^ i * phiTable n (n - i) (n - i) := by
    have h0 := phiTable_succ_diag n (n - 1)
    rw [hn1] at h0
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 := (Finset.mem_Icc.mp hi).1
    have hin := (Finset.mem_Icc.mp hi).2
    rw [Nat.sub_self, Nat.zero_add, phiTable_eq_diag n (n - 1) (n - i) (by omega)]
  rw [hstep, sub_sub_cancel]
  have h7mem : 7 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by norm_num, hn⟩
  have hnn : ∀ i ∈ Finset.Icc 1 n,
      0 ≤ (Nat.choose n i : ℝ) * (gammaF i) ^ i * phiTable n (n - i) (n - i) := by
    intro i _
    have h1 : 0 ≤ (Nat.choose n i : ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ (gammaF i) ^ i := pow_nonneg (gammaF_nonneg i) i
    have h3 : 0 ≤ phiTable n (n - i) (n - i) := (phiTable_diag_pos hn (n - i) (Nat.sub_le n i)).le
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have hsingle := Finset.single_le_sum hnn h7mem
  have h7pos : 0 < (Nat.choose n 7 : ℝ) * (gammaF 7) ^ 7 * phiTable n (n - 7) (n - 7) := by
    have hc : 0 < (Nat.choose n 7 : ℝ) := by exact_mod_cast Nat.choose_pos hn
    have hg7 : 0 < gammaF 7 := by unfold gammaF; norm_num
    have hp : 0 < phiTable n (n - 7) (n - 7) := phiTable_diag_pos hn (n - 7) (Nat.sub_le n 7)
    positivity
  exact lt_of_lt_of_le h7pos hsingle

lemma H_nonneg {j N : ℕ} (hN : 100 ≤ N) :
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let S : ℕ → ℝ := fun N => 2 * C₂ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    0 ≤ S N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ (j - 1) /
      (((Nat.factorial (j - 1)) : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
  intro C₂ S
  have hC2_nn : 0 ≤ C₂ := by
    refine tprod_nonneg fun p => ?_
    split_ifs with h
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    · norm_num
  have hS_nn : 0 ≤ S N := by
    dsimp only [S]
    refine mul_nonneg (by linarith) (Finset.prod_nonneg fun p hp => ?_)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have := (Finset.mem_filter.mp hp).2; exact_mod_cast (show 3 ≤ p by omega)
    exact div_nonneg (by linarith) (by linarith)
  have hL_ge2 : 2 ≤ Real.log (N : ℝ) := by
    have he2 : Real.exp 2 ≤ (N : ℝ) := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 ≤ 9 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos 1]
      have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) he2
  have hL2_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg (by linarith)
  positivity

end

end KcOmegaAAT

theorem Conjectures.Goldbach.KcOmegaAlmostAllTargets : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun N => 2 * C₂ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let H : ℕ → ℕ → ℝ := fun j N => S N * (N:ℝ) * (Real.log (Real.log (N:ℝ)))^(j-1) / (((Nat.factorial (j-1)):ℝ) * (Real.log (N:ℝ))^2)
    let piJ : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j)).card
    let piJb : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card
    let gamma : ℕ → ℝ := fun k => if 7 ≤ k then ((k:ℝ)-6)/(2*(k:ℝ)+4) else 0
    let betaHat : ℕ → ℝ := fun n => 1 - ((Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => (1:ℝ)) (fun t phi s => if s ≤ t then phi s else 1 - ∑ i ∈ Finset.Icc 1 (t+1), (Nat.choose (t+1) i : ℝ) * (gamma (n - (t+1) + i))^i * phi (t+1-i)) n) n)
    ∀ j : ℕ, 8 ≤ j → ∃ Q : ℝ, 1 ≤ Q ∧ ∀ A : ℝ, 0 < A → ∃ X₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ a len : ℕ, X ≤ a → a + len ≤ 2*X → (Real.log (X:ℝ))^(Q + A) ≤ (len:ℝ) →
        (((Finset.Icc a (a+len)).filter (fun N => Even N ∧
          ¬((1/2) * betaHat (j-1) * H j N ≤ (piJb j N : ℝ) ∧ (piJ j N : ℝ) ≤ 4 * H j N))).card : ℝ) ≤
          C * (len:ℝ) / (Real.log (X:ℝ))^A) := by
  classical
  intro C₂ S H piJ piJb gamma betaHat j hj8
  have hGRH : ∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re ≤ β₀ :=
    ⟨1 / 2, by norm_num, fun d _ χ s h0 h1 hz => (LFunction_eq_zero_re d χ s h0 h1 hz).le⟩
  have hbh_pos : 0 < betaHat (j - 1) := KcOmegaAAT.betaHat_pos (by omega)
  refine ⟨1, le_rfl, fun A hA => ?_⟩
  obtain ⟨N₀, hN₀⟩ := Conjectures.Goldbach.KcOmegaTargetBetahat hGRH j (by omega)
    ((1 / 2 : ℝ) * betaHat (j - 1)) (by positivity)
  refine ⟨max 100 N₀, 1, one_pos, fun X hX a len ha _ _ => ?_⟩
  have hX100 : 100 ≤ X := le_trans (le_max_left _ _) hX
  have hXN₀ : N₀ ≤ X := le_trans (le_max_right _ _) hX
  have hemp : (Finset.Icc a (a + len)).filter (fun N => Even N ∧
      ¬ ((1 / 2 : ℝ) * betaHat (j - 1) * H j N ≤ (piJb j N : ℝ) ∧
        (piJ j N : ℝ) ≤ 4 * H j N)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro N hN hbad
    have hNa : a ≤ N := (Finset.mem_Icc.mp hN).1
    have hNN₀ : N₀ ≤ N := le_trans hXN₀ (le_trans ha hNa)
    have hN100 : 100 ≤ N := le_trans hX100 (le_trans ha hNa)
    obtain ⟨hEven, hnot⟩ := hbad
    obtain ⟨hlo, _, hhi⟩ := hN₀ N hNN₀ hEven
    have hHnn : 0 ≤ H j N := KcOmegaAAT.H_nonneg (j := j) hN100
    apply hnot
    constructor
    · refine le_trans ?_ hlo
      have : (1 / 2 : ℝ) * betaHat (j - 1) = betaHat (j - 1) - (1 / 2 : ℝ) * betaHat (j - 1) := by ring
      exact le_of_eq (congrArg (· * H j N) this)
    · refine le_trans hhi ?_
      have hcoef : 4 - 3 * betaHat (j - 1) + (1 / 2 : ℝ) * betaHat (j - 1) ≤ 4 := by linarith
      exact mul_le_mul_of_nonneg_right hcoef hHnn
  rw [hemp, Finset.card_empty, Nat.cast_zero]
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  positivity
