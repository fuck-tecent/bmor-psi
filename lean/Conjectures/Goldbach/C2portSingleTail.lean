import Mathlib
import Conjectures.Goldbach.TgfqtPowersError

/-
Source mapping: Changlong Du, OurGoldbachProofs/char2-twin-primes-goldbach,
revision 2e6d1e78, Part63MovingPrimePower.one_power_error
→ Conjectures.Goldbach.C2portSingleTail.
This is an independent formalization of the bound, with an elementary
degree-stratified count in place of the original supporting chain.
It reuses three lemmas from the archived TgfqtPowersError module;
no source code from the referenced project is reproduced.
Upstream project: MIT; applicable Apache-2.0 notices remain upstream.
-/

open Polynomial Finset
open Conjectures.Goldbach.TgfqtPowersError_aux

private theorem c2Geometric (Q : ℕ) (hQ : 2 ≤ Q) (m : ℕ) :
    (∑ d ∈ range (m+1), Q^d) ≤ 2*Q^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = (∑ d ∈ range (m+1), Q^d) + Q^(m+1) := sum_range_succ _ _
      _ ≤ 2*Q^m + Q^(m+1) := Nat.add_le_add_right ih _
      _ ≤ _ := by
        have h : 2*Q^m ≤ Q^(m+1) := by
          rw [pow_succ, Nat.mul_comm 2]
          exact Nat.mul_le_mul_left _ hQ
        omega

private theorem c2Support (K : Type) [Field K] [Fintype K] (n : ℕ) : (by
  classical
  exact
    ∃ T : Finset K[X], T.card ≤ 2*Fintype.card K^(n/2) ∧
      ∀ F : K[X], F.Monic → F.natDegree=n →
        let E := weight F - (if Irreducible F then (n:ℝ) else 0)
        0 ≤ E ∧ E ≤ (↑(n/2 : ℕ) : ℝ) ∧ (F ∉ T → E = 0)) := by
  classical
  choose s hs hc using monics K
  let D := range (n/2+1)
  let G := fun d : ℕ => (s d).image (fun P => P^(n/d))
  refine ⟨D.biUnion G, ?_, ?_⟩
  · refine card_biUnion_le.trans ((sum_le_sum fun d _ =>
      card_image_le.trans (hc d)).trans ?_)
    exact c2Geometric _ (Fintype.one_lt_card : 1 < Fintype.card K) _
  intro F hFm hFdeg E
  dsimp only [E]
  by_cases hirr : Irreducible F
  · simp [hirr, weight_irred hFm hirr, hFdeg]
  simp only [ite_eq_right hirr, sub_zero]
  by_cases hpower : ∃ P : K[X], P.Monic ∧ Irreducible P ∧
      ∃ a : ℕ, 0 < a ∧ F=P^a
  · obtain ⟨P,hPm,hPi,a,ha,hpow⟩ := hpower
    have ha2 : 2 ≤ a := by
      by_contra! hh
      have h1 : a = 1 := by omega
      exact hirr (by simpa [hpow,h1] using hPi)
    have hpos := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hPi)
    have hd : a*P.natDegree = n := by simpa only [hpow, natDegree_pow] using hFdeg
    have hle : P.natDegree ≤ n/2 := by
      have h := Nat.mul_le_mul_right P.natDegree ha2
      omega
    have hmem : F ∈ D.biUnion G := by
      apply mem_biUnion.mpr
      refine ⟨P.natDegree, mem_range.mpr (by omega), mem_image.mpr
        ⟨P, (hs _ _).mpr ⟨hPm,rfl⟩, ?_⟩⟩
      rw [← hd, Nat.mul_div_cancel _ hpos, hpow]
    rw [hpow, weight_power P hPm hPi a ha]
    exact ⟨by positivity, by exact_mod_cast hle, fun h => (h (hpow ▸ hmem)).elim⟩
  · have hw : weight F = 0 := by
      unfold weight
      apply finsum_eq_zero_of_forall_eq_zero
      intro P
      exact ite_eq_right (fun hp => hpower ⟨P,hp⟩)
    simp [hw]

private theorem c2RootPow (Q n : ℕ) (hQ : 1 ≤ Q) :
    (Q:ℝ)^(n/2 : ℕ) ≤ (Real.sqrt (Q:ℝ))^n := by
  have hQ' : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have h0 : 0 ≤ (Q:ℝ) := by positivity
  have hs : 1 ≤ Real.sqrt (Q:ℝ) := by
    simpa using Real.sqrt_le_sqrt hQ'
  calc
    _ = (Real.sqrt (Q:ℝ))^(2*(n/2)) := by
      rw [pow_mul, Real.sq_sqrt h0]
    _ ≤ _ := pow_le_pow_right₀ hs (by omega)



theorem Conjectures.Goldbach.C2portSingleTail : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K] [CharP K 2],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (P : Polynomial K) => P.Monic ∧ P.natDegree = n
    let B := fun (n : ℕ) (h : Polynomial K) (J : Polynomial K → Prop) (f g : Polynomial K → ℝ) => ∑ᶠ P : Polynomial K, if M n P ∧ J P then f P * g (P+h) else 0
    let L := fun F : Polynomial K => ∑ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ F=P^a then (P.natDegree : ℝ) else 0
    let U := fun (n : ℕ) (P : Polynomial K) => if Irreducible P then (n:ℝ) else 0
    ∀ (n : ℕ) (h : Polynomial K), 0 < n → h.degree < n → ∀ (J : Polynomial K → Prop) (f : Polynomial K → ℝ), (∀ P, M n P → |f P| ≤ n) → |B n h J L f - B n h J (U n) f| ≤ (n:ℝ)^2*(Real.sqrt q)^n) := by
  classical
  intro K _ _ _ q M B L U n h hn hh J f hf
  obtain ⟨s, hs, _⟩ := monics K n
  obtain ⟨T, hT, herr⟩ := c2Support K n
  let A := s.filter J
  let E := fun P : Polynomial K => weight P - (if Irreducible P then (n:ℝ) else 0)
  have hAB (g : Polynomial K → ℝ) :
      B n h J g f = ∑ P ∈ A, g P * f (P+h) := by
    dsimp only [B]
    rw [finsum_eq_sum_of_support_subset _ (s := A)]
    · apply sum_congr rfl
      intro P hP
      obtain ⟨hPs,hJ⟩ := mem_filter.mp hP
      exact ite_eq_left ⟨(hs P).mp hPs,hJ⟩
    intro P hP
    apply mem_filter.mpr
    by_contra hbad
    have hp : ¬ (M n P ∧ J P) := fun hp => hbad ⟨(hs P).mpr hp.1,hp.2⟩
    exact hP (ite_eq_right hp)
  have hdiff : B n h J L f - B n h J (U n) f =
      ∑ P ∈ A, E P * f (P+h) := by
    rw [hAB L, hAB (U n), ← sum_sub_distrib]
    apply sum_congr rfl
    intro P _
    change L P * f (P+h) - U n P * f (P+h) = (L P - U n P) * f (P+h)
    exact (sub_mul _ _ _).symm
  have hshift (P : Polynomial K) (hP : P ∈ s) : M n (P+h) := by
    obtain ⟨hPm,hPd⟩ := (hs P).mp hP
    have hd : h.degree < P.degree := by
      rw [degree_eq_natDegree hPm.ne_zero,hPd]
      exact hh
    exact ⟨hPm.add_of_left hd, (natDegree_add_eq_left_of_degree_lt hd).trans hPd⟩
  let R := A ∩ T
  have hcut : (∑ P ∈ R, E P * f (P+h)) = ∑ P ∈ A, E P*f (P+h) := by
    apply sum_subset (inter_subset_left (s₂ := T))
    intro P hPA hPR
    have hnot : P ∉ T := fun hPt => hPR (mem_inter.mpr ⟨hPA,hPt⟩)
    obtain ⟨hPm,hPd⟩ := (hs P).mp ((mem_filter.mp hPA).1)
    change (weight P - (if Irreducible P then (n:ℝ) else 0)) * f (P+h) = 0
    rw [(herr P hPm hPd).2.2 hnot, zero_mul]
  let m := n/2
  have hm : (m:ℝ)*2 ≤ (n:ℝ) := by
    exact_mod_cast (show m*2 ≤ n by dsimp [m]; omega)
  have hCard : (R.card:ℝ) ≤ 2*q^m := by
    have hc : R.card ≤ 2*Fintype.card K^m :=
      (card_le_card (inter_subset_right (s₁ := A))).trans hT
    dsimp only [q]
    exact_mod_cast hc
  have hQ : 1 ≤ Fintype.card K := (Fintype.one_lt_card : 1 < Fintype.card K).le
  have hpow : q^m ≤ (Real.sqrt q)^n := c2RootPow _ _ hQ
  have hn0 : (0:ℝ) ≤ n := by positivity
  have hstep : (R.card:ℝ) * ((m:ℝ)*n) ≤ (n:ℝ)^2*(Real.sqrt q)^n := by
    calc
      _ ≤ (2*q^m) * ((m:ℝ)*n) := mul_le_mul_of_nonneg_right hCard (by positivity)
      _ = ((m:ℝ)*2) * ((n:ℝ)*q^m) := by ring
      _ ≤ (n:ℝ) * ((n:ℝ)*q^m) :=
        mul_le_mul_of_nonneg_right hm (by dsimp [q]; positivity)
      _ ≤ (n:ℝ) * ((n:ℝ)*(Real.sqrt q)^n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hn0) hn0
      _ = _ := by ring
  rw [hdiff, ← hcut]
  calc
    _ ≤ ∑ P ∈ R, |E P * f (P+h)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _P ∈ R, (m:ℝ)*n := by
      apply sum_le_sum
      intro P hP
      have hPs := (mem_filter.mp ((mem_inter.mp hP).1)).1
      obtain ⟨hPm,hPd⟩ := (hs P).mp hPs
      obtain ⟨he0,hen,_⟩ := herr P hPm hPd
      rw [abs_mul, abs_of_nonneg (show 0 ≤ E P from he0)]
      exact mul_le_mul hen (hf _ (hshift P hPs)) (abs_nonneg _) (by positivity)
    _ = (R.card:ℝ) * ((m:ℝ)*n) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := hstep

