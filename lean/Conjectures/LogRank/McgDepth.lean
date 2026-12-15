import Mathlib
import Conjectures.LogRank.McgDepth.Round
/- Based on Sam McGuire, Dimension-free log-rank and lifting for AND-functions,
https://eccc.weizmann.ac.il/report/2026/370/ (Sections 2–4).
See also the round and binary-search constructions in
https://github.com/cslib-community/cslib-frontier/blob/96bd6bb2698e37b5ea60a8748d47cae5c599c59d/CslibFrontier/Computability/DecisionTree/AndSparsity.lean
We replace the probabilistic proof by deterministic doubling weights.
-/
namespace MCdepth
open Finset MCdepth.Tree

private theorem half (M : ℕ) (h : 0 < M) : (M-1)^M * 2 ≤ M^M := by
  have aux (k : ℕ) : (M-1)^k * (M+k) ≤ M^k * M := by
    induction k with
    | zero => simp
    | succ k ih =>
      have e : (M-1)*(M+(k+1)) ≤ (M+k)*M := by
        cases M with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel]; nlinarith
      rw [pow_succ,pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ e).trans (by
        rw [← mul_assoc]
        exact (Nat.mul_le_mul_right _ ih).trans_eq (by ring))
  apply Nat.le_of_mul_le_mul_right _ h
  simpa [mul_assoc,two_mul] using aux M

private theorem dsize (C l : ℕ) (hl : 0 < l) :
    (8*(C*l^2)*l)*(width (C*l^2) l+1) ≤ (8*C*(3+8*C))*l^7 := by
  unfold width
  have h1 : l ≤ l^4 := Nat.le_self_pow (by decide) _
  have h2 : 1 ≤ l^4 := hl.trans_le h1
  calc
    _ = (8*C*l^3)*(2*l+1+8*C*l^4) := by ring
    _ ≤ (8*C*l^3)*(3*l^4+8*C*l^4) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

private theorem start {n : ℕ} (a : B n → ℝ) (b l : ℕ) (hb : 0 < b) (hl : 0 < l)
    (hs : (terms a).card < 2^l) (pack : Packed (val a) b) :
    Can (val a) (fun _ => True) ((8*b*l)*(width b l+1)) := by
  let M := 8*b
  have hM : 0 < M := by unfold M; positivity
  have hL : (live a ∅ (fun _ => True)).card < 2^l := by
    have e : fixOn a ∅ = a := by funext S; simp [fixOn]
    simpa [live,e] using hs
  refine (solve a b l hb hl hs pack (M*l) ∅ (fun _ => True) (fun _ _ _ _ => trivial) ?_).mono
    fun X _ => ⟨trivial,empty_subset X⟩
  change (M-1)^(M*l) * _ < M^(M*l)
  by_cases he : M = 1
  · simp [he, Nat.ne_of_gt hl]
  · refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hL (pow_pos (by omega) _)) ?_
    rw [pow_mul (M-1) M l,pow_mul M M l,← mul_pow]
    exact Nat.pow_le_pow_left (half M hM) _
end MCdepth
open MCdepth

theorem Conjectures.LogRank.McgDepth : (by
  classical
  exact
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (a : Finset (Fin n) → ℝ),
    let f := fun X : Finset (Fin n) => ∑ S ∈ X.powerset, a S
    let s := (Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅ ∧ a S ≠ 0)).card
    (∀ X, f X = 0 ∨ f X = 1) →
    ∃ b : ℕ, b ≤ C*(1+Nat.log 2 s)^7 ∧
    ∃ (query : ℕ → Finset (Fin n)) (out : ℕ → ℝ), ∀ X : Finset (Fin n),
    let step := fun v : ℕ => 2*v + (if query v ⊆ X then 1 else 0)
    f X = out ((step^[b]) 1)) := by
  classical
  obtain ⟨C,hC,h⟩ := bound
  refine ⟨8*C*(3+8*C),by positivity,?_⟩
  intro n a f s hf
  let l := 1+Nat.log 2 s
  have hl : 0 < l := by unfold l;omega
  have hs : (terms a).card < 2^l := by
    change s < 2^(1+Nat.log 2 s)
    rw [add_comm]
    exact Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨t,ht⟩ := start a (C*l^2) l (by positivity) hl hs (h n a hf)
  refine ⟨_,dsize C l hl,fun v => MCdepth.Tree.ask (MCdepth.Tree.node t v),
    fun v => MCdepth.Tree.output (MCdepth.Tree.node t v),?_⟩
  intro X step
  exact (ht X trivial).trans (congrArg MCdepth.Tree.output (MCdepth.Tree.run t X _).2.symm)
