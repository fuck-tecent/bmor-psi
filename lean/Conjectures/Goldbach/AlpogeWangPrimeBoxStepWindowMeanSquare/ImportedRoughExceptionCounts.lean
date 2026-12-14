import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Upstream source: AlpogeWangPrimeBoxRoughExceptionCounts
-- Goldbach-Proofs main commit d8f35491045d479ef669db204a50f940a220d016; author stardustlc666.
-- Original source SHA256 d4ac95a1777bd2ab277b8d1303a0fb09aa554d9011a2afbe0f08864d8c40a418.
-- Adapted with task-local names.
open Finset
namespace StepWindowOwnedWangPrimeBad
private def multiples (X m:ℕ) := (Icc 1 X).filter (fun n => m ∣ n)
private lemma mult_bound (X m:ℕ) (hm:0 < m) : ((multiples X m).card:ℝ) ≤ (X:ℝ)/m := by
  have hc : (multiples X m).card ≤ (Icc 1 (X/m)).card := by
    apply card_le_card_of_injOn (fun n:ℕ => n/m)
    · intro n hn
      obtain ⟨hs,hdiv⟩ := mem_filter.mp hn
      obtain ⟨hpos,hub⟩ := mem_Icc.mp hs
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hpos hdiv) hm,Nat.div_le_div_right hub⟩
    · intro i hi j hj eq
      have ei := Nat.div_mul_cancel (mem_filter.mp hi).2
      have ej := Nat.div_mul_cancel (mem_filter.mp hj).2
      change i/m=j/m at eq
      rw [eq] at ei
      exact ei.symm.trans ej
  simp [Nat.card_Icc] at hc
  exact (le_div_iff₀ (by exact_mod_cast hm : 0 < (m:ℝ))).mpr (by exact_mod_cast (Nat.mul_le_mul_right m hc).trans (Nat.div_mul_le_self X m))
private lemma tel (Z n:ℕ) (hz:2 ≤ Z) (hn:Z ≤ n) :
    (∑ j ∈ Ico Z n,1/(j:ℝ)^2) ≤ 1/((Z:ℝ)-1)-1/((n:ℝ)-1) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hj' : (2:ℝ) ≤ j := by exact_mod_cast hz.trans hj
    have hp : (0:ℝ) < j := by linarith
    have hd : 0 < (j:ℝ)-1 := by linarith
    have step : 1/(j:ℝ)^2 ≤ 1/((j:ℝ)-1)-1/j := calc
      _ ≤ 1/((j:ℝ)*(j-1)) := by apply one_div_le_one_div_of_le (by positivity); nlinarith
      _ = _ := by field_simp; ring
    rw [sum_Ico_succ_top hj,Nat.cast_succ]
    simpa only [add_sub_cancel_right] using (show (∑ i ∈ Ico Z j,1/(i:ℝ)^2)+1/(j:ℝ)^2 ≤ 1/((Z:ℝ)-1)-1/(j:ℝ) by linarith)
end StepWindowOwnedWangPrimeBad
open StepWindowOwnedWangPrimeBad
theorem Conjectures.Goldbach.StepWindowOwnedRoughExceptionCounts : (by
  classical
  exact
    ∀ (X Z d : ℕ) (t : ℝ), 2 ≤ X → 2 ≤ Z → 0 < d → d ≤ X →
      0 < t → (X : ℝ)^t ≤ (Z : ℝ) →
      let squareBad := (Finset.Icc 1 X).filter
        (fun n => ∃ p : ℕ, p.Prime ∧ Z ≤ p ∧ p^2 ∣ n)
      let unitBad := (Finset.Icc 1 X).filter
        (fun n => ¬ n.Coprime d ∧ ∀ p ∈ n.primeFactors, Z ≤ p)
      (squareBad.card : ℝ) ≤ (X : ℝ)/((Z : ℝ)-1) ∧
      (unitBad.card : ℝ) ≤ (X : ℝ)/(t*(Z : ℝ))) := by
  classical
  intro X Z d t hX hZ hd hdX ht hZt squareBad unitBad
  have x : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have z : (1:ℝ) < Z := by exact_mod_cast (show 1 < Z by omega)
  have cover (S P:Finset ℕ) (f:ℕ→ℕ) (h:S ⊆ P.biUnion (fun p => multiples X (f p))) (hf:∀ p ∈ P,0 < f p) :
      (S.card:ℝ) ≤ ∑ p ∈ P,(X:ℝ)/(f p:ℝ) := by
    have c := (card_le_card h).trans (card_biUnion_le (s:=P) (t:=fun p => multiples X (f p)))
    apply le_trans (b:=∑ p ∈ P,((multiples X (f p)).card:ℝ)) (by exact_mod_cast c)
    exact sum_le_sum fun p hp => mult_bound X (f p) (hf p hp)
  constructor
  · let M := max Z (X+1)
    let Q := Ico Z M
    have hs : squareBad ⊆ Q.biUnion (fun p => multiples X (p^2)) := by
      intro n hn
      obtain ⟨hn,p,hp,hpz,hdiv⟩ := mem_filter.mp hn
      have ub := (Nat.le_of_dvd (mem_Icc.mp hn).1 hdiv).trans (mem_Icc.mp hn).2
      have pp : p ≤ p^2 := by nlinarith [hp.two_le]
      exact mem_biUnion.mpr ⟨p,mem_Ico.mpr ⟨hpz,lt_of_lt_of_le (by omega : p < X+1) (le_max_right ..)⟩,mem_filter.mpr ⟨hn,hdiv⟩⟩
    have ts := tel Z M hZ (le_max_left ..)
    have hM : 0 < (M:ℝ)-1 := by
      have e : (Z:ℝ) ≤ M := by exact_mod_cast (le_max_left Z (X+1))
      linarith
    calc
      _ ≤ ∑ p ∈ Q,(X:ℝ)/((p^2:ℕ):ℝ) := cover _ _ _ hs (fun p hp => pow_pos (by have := (mem_Ico.mp hp).1; omega) _)
      _ = (X:ℝ)*(∑ p ∈ Q,1/(p:ℝ)^2) := by simp only [mul_sum,Nat.cast_pow,mul_one_div]
      _ ≤ (X:ℝ)*(1/((Z:ℝ)-1)) := mul_le_mul_of_nonneg_left (ts.trans (sub_le_self _ (by positivity))) (Nat.cast_nonneg _)
      _ = _ := by ring
  · let P := d.primeFactors.filter (Z ≤ ·)
    have hs : unitBad ⊆ P.biUnion (fun p => multiples X p) := by
      intro n hn
      obtain ⟨hn,hc,hr⟩ := mem_filter.mp hn
      obtain ⟨p,hp,hpn,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have hz := hr p (Nat.mem_primeFactors.mpr ⟨hp,hpn,(Nat.ne_of_gt (mem_Icc.mp hn).1)⟩)
      exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.ne'⟩,hz⟩,mem_filter.mpr ⟨hn,hpn⟩⟩
    have hzp (p:ℕ) (hp:p ∈ P) := (mem_filter.mp hp).2
    have prodle : Z^P.card ≤ d := calc
      _ = ∏ _ ∈ P,Z := (prod_const Z).symm
      _ ≤ ∏ p ∈ P,p := prod_le_prod' hzp
      _ ≤ d := Nat.le_of_dvd hd ((prod_dvd_prod_of_subset P d.primeFactors id (filter_subset ..)).trans (Nat.prod_primeFactors_dvd d))
    have exp : (X:ℝ)^(t*(P.card:ℝ)) ≤ (X:ℝ)^((1:ℝ)) := calc
      _ = ((X:ℝ)^t)^P.card := Real.rpow_mul_natCast (Nat.cast_nonneg _) _ _
      _ ≤ (Z:ℝ)^P.card := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) hZt _
      _ ≤ _ := by rw [Real.rpow_one]; exact_mod_cast prodle.trans hdX
    have tc := (Real.rpow_le_rpow_left_iff x).mp exp
    have denom : 0 < t*(Z:ℝ) := by positivity
    calc
      _ ≤ ∑ p ∈ P,(X:ℝ)/(p:ℝ) := cover _ _ id hs (fun p hp => lt_of_lt_of_le (show 0 < Z by omega) (hzp p hp))
      _ ≤ ∑ _ ∈ P,(X:ℝ)/(Z:ℝ) := sum_le_sum fun p hp => div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast hzp p hp)
      _ = (P.card:ℝ)*((X:ℝ)/(Z:ℝ)) := by simp
      _ ≤ _ := by
        apply (le_div_iff₀ denom).mpr
        calc
          _ = (t*(P.card:ℝ))*(X:ℝ) := by field_simp <;> ring
          _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right tc (Nat.cast_nonneg X)
