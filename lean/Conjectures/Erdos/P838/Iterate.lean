import Conjectures.Erdos.P838.Contract
import Conjectures.Erdos.P838.GeoBoundary

noncomputable section
open Finset Filter
open scoped Classical Topology
namespace Erdos838
namespace Contract

variable {P : Finset Pt} {K J m : ℕ} {s : ℝ}

theorem iterate (hsplice : Splice) (hP : Regular P)
    (hs : 0 < s) (hu : lnN (prodCount P) ≤ s*K) (hj : 2 * lnN (prodCount P) ≤ J)
    (hsl : 1 + 2*lnN P.card ≤ s)
    (m : ℕ) (hsize : factor K J ^ m < P.card) :
    ∃ W ⊆ P, P.card ≤ factor K J ^ m * W.card ∧
      (lnN (prodCount W) ≤ lnN (numConvex P) + 8*s ∨
       lnN (prodCount W) ≤ lnN (prodCount P) - m*s) := by
  induction m with
  | zero =>
    refine ⟨P,Subset.rfl,by simp,Or.inr ?_⟩
    simp
  | succ m ih =>
    have hp := factor_pos K J
    have hh : factor K J ^ m ≤ factor K J ^ (m+1) :=
      Nat.pow_le_pow_right hp (Nat.le_succ _)
    obtain ⟨T,ht,hc,he⟩ := ih (hh.trans_lt hsize)
    by_cases h : lnN (prodCount T) ≤ lnN (numConvex P) + 8*s
    · exact ⟨T,ht,hc.trans (Nat.mul_le_mul_right _ hh), Or.inl h⟩
    have he' := he.resolve_left h
    have hi := lnN_mono (prodCount_mono ht)
    have hsmall : factor K J < T.card := by
      by_contra! hbad
      rw [pow_succ] at hsize
      exact hsize.not_ge (hc.trans (Nat.mul_le_mul_left _ hbad))
    obtain ⟨W,hw,hwc,hl⟩ := shrink (K := K) (J := J) hsplice (hP.mono ht)
      hs (hi.trans hu) (by linarith) hsmall
    refine ⟨W,hw.trans ht,?_,Or.inr ?_⟩
    · rw [pow_succ,Nat.mul_assoc]
      exact hc.trans (Nat.mul_le_mul_left _ hwc)
    · have ha := lnN_mono (card_le_card (hw.trans ht))
      have hb := lnN_mono (numConvex_mono ht)
      rw [Nat.cast_succ]
      linarith

theorem extraction_finite (hsplice : Splice) (hP : Regular P)
    (hs : 0 < s) (hu : lnN (prodCount P) ≤ s*K) (hj : 2 * lnN (prodCount P) ≤ J)
    (hsl : 1 + 2*lnN P.card ≤ s)
    (hsize : (K : ℝ) * lnN (factor K J) < lnN P.card) :
    ∃ W ⊆ P, 0 < W.card ∧ lnN P.card - K * lnN (factor K J) ≤ lnN W.card ∧
      lnN (prodCount W) ≤ lnN (numConvex P) + 8*s := by
  have hT : factor K J ^ K < P.card := by
    by_contra! h
    have hl := lnN_mono h
    rw [lnN_pow] at hl
    exact hsize.not_ge hl
  obtain ⟨W,hw,hc,he⟩ := iterate hsplice hP hs hu hj hsl K hT
  have hp : 0 < W.card := by
    by_contra! h
    rw [show W.card = 0 by omega,Nat.mul_zero] at hc
    omega
  have hl := lnN_mono hc
  rw [lnN_mul (pow_pos (factor_pos K J) _) hp,lnN_pow] at hl
  refine ⟨W,hw,hp,by linarith,he.elim id ?_⟩
  intro h
  linarith [lnN_nonneg (numConvex P)]

def levels (n : ℕ) : ℕ := ⌈272 * lnN n ^ 2⌉₊

theorem levels_bound {n : ℕ} (hn : 1 ≤ lnN n) :
    lnN (levels n+1) ≤ Real.log 274 + 2 * Real.log (lnN n) := by
  have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 272 * lnN n ^ 2)
  have h2 : ((levels n+1 : ℕ) : ℝ) ≤ 274 * lnN n ^ 2 := by
    rw [Nat.cast_add,Nat.cast_one, levels]
    nlinarith
  have h := Real.log_le_log (by positivity) h2
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,Nat.cast_ofNat] at h
  exact h

theorem log_factor {n : ℕ} (hn : 1 ≤ lnN n) (K : ℕ) :
    lnN (factor K (levels n)) ≤
    (2*K+1 : ℝ) * (Real.log 274 + 2 * Real.log (lnN n)) + lnN 3 := by
  rw [factor,lnN_mul (by positivity) (by positivity),lnN_mul (by positivity) (by positivity),
    lnN_pow,Nat.cast_mul,Nat.cast_ofNat]
  have h := mul_le_mul_of_nonneg_left (levels_bound hn) (by positivity : 0 ≤ (2*K+1 : ℝ))
  linarith

theorem prod_le_convex_sq (hP : Regular P) :
    lnN (prodCount P) ≤ 2 * lnN (numConvex P) := by
  have hi := lnN_mono (Nat.mul_le_mul (card_chains_le_numConvex hP.inj true)
    (card_chains_le_numConvex hP.inj false))
  rw [lnN_mul (numConvex_pos P) (numConvex_pos P)] at hi
  exact hi.trans_eq (two_mul _).symm

theorem upper {n : ℕ} (hn : 2 ≤ n) : normalized n ≤ 68 :=
  normalized_le_of_upper (fun _ h => numConvex_le_prodCount_add_one h.inj) hn

end Contract
end Erdos838
