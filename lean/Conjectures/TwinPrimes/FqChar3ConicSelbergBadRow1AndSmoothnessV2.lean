import Mathlib
import Conjectures.TwinPrimes.FqChar3ConicSubgroupParsevalPairing
import Conjectures.TwinPrimes.F3ConicRationalDualCertificate
import Conjectures.TwinPrimes.FqChar3ConicCubicBoxPoissonCrt

-- Copyright the Goldbach-Proofs contributors, Apache-2.0; see repository LICENSE.
-- Adapted from irosphis, F3ConicSelbergBadRow1AndSmoothness (f4a1d6d33).
-- Mathematical source: nap (Changlong Du), fq-char3-two-point-chowla at
-- 8d2c9e4, Section 7 Proposition 7.5 and Section 8 Proposition 8.1.
-- Changes: arbitrary finite fields of characteristic three, variable shift
-- modulus, normalized gcd, and moving prime threshold D / 10^20. Cesaro
-- convergence for both endpoints gives a surviving mass of 1/10 - 10^(-20);
-- the rational score bound is rechecked at this displaced value.

-- Seven dyadic blocks: adapted to arbitrary characteristic-three fields and growing moduli
-- from Conjectures.TwinPrimes.F3ConicSelbergBadRow1AndSmoothness.
namespace SS2
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
open Polynomial Finset FqPairing
open scoped Classical

noncomputable def block (M i : ℕ) : Finset ℕ :=
  Ico (M*2^(12*i)) (M*2^(12*(i+1)))
noncomputable def evt (p v : (Polynomial K)) : ℝ := if p ∣ v then 1 else 0
noncomputable def hits (J : Finset ℕ) (v : (Polynomial K)) := ∑ d ∈ J, ct d v
noncomputable def gain (J : Finset ℕ) (v : (Polynomial K)) := (1+mass (K := K) J-hits J v)^2
noncomputable def gains (M i : ℕ) (v : (Polynomial K)) := ∏ j ∈ range i, gain (block M j) v
noncomputable def w (D : (Polynomial K)) := (Fintype.card K : ℝ)^(-(D.natDegree : ℤ))
noncomputable def bvar (J : Finset ℕ) :=
  1 + mass (K := K) J - ∑ d ∈ J, wt (K := K) d * (Fintype.card K : ℝ)^(-(d:ℤ))
noncomputable def prodvar (M i : ℕ) := ∏ j ∈ range i, bvar (K := K) (block M j)
noncomputable def sumW (k l : ℕ) (Q W D : (Polynomial K)) (g : (Polynomial K) → ℝ) :=
  (∑ x, evt D (U k l Q W x) * g (U k l Q W x)) / den (K := K) k l
noncomputable def repDeg (N : ℕ) (V : (Polynomial K)) : ℕ :=
    ∑ d ∈ Finset.range (N+1), d * (@Finset.filter (Vec K d)
      (fun c => Irreducible (monicPoly d c) ∧ (monicPoly d c)^2 ∣ V)
      (Classical.decPred _) Finset.univ).card
noncomputable def bigSimpleDeg (N a : ℕ) (V : (Polynomial K)) : ℕ :=
    ∑ d ∈ Finset.range (N+1), if a < d then d * (@Finset.filter (Vec K d)
      (fun c => Irreducible (monicPoly d c) ∧ monicPoly d c ∣ V ∧ ¬((monicPoly d c)^2 ∣ V))
      (Classical.decPred _) Finset.univ).card else 0
end SS2

namespace SS2
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
open Polynomial Finset FqPairing

omit [Fintype K] [CharP K 3] in
private lemma diff_monic_coprime {p q : (Polynomial K)} (hp : p.Monic) (hip : Irreducible p)
    (hq : q.Monic) (hiq : Irreducible q) (hd : p ≠ q) : IsCoprime p q := by
  refine hip.coprime_iff_not_dvd.mpr fun h => hd ?_
  have hh := hip.associated_of_dvd hiq h
  exact hp.normalize_eq_self.symm.trans
    ((normalize_eq_normalize_iff.mpr (dvd_dvd_iff_associated.mpr hh)).trans hq.normalize_eq_self)

private lemma monicSigmaInj :
    Function.Injective (fun i : Sigma (Vec K) => monicPoly i.1 i.2) := by
  rintro ⟨d,c⟩ ⟨e,t⟩ h
  change monicPoly d c = monicPoly e t at h
  have he := congrArg Polynomial.natDegree h
  rw [crtDeg, crtDeg] at he
  subst e
  have hc : c = t := shpoly_inj d (add_left_cancel h)
  rw [hc]

lemma disjoint_degrees (N a : ℕ) (v p q : (Polynomial K)) (hv : v.natDegree = N) (ha : a < N)
    (hp : p.Monic) (hip : Irreducible p) (hdp : p ∣ v) (hq : q.Monic)
    (hiq : Irreducible q) (hdq : q ∣ v) (hd : q.natDegree < p.natDegree)
    (hd' : p.natDegree ≤ a) :
    bigSimpleDeg N a v + p.natDegree + q.natDegree ≤ N := by
  classical
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hv
    omega
  let T (d : ℕ) := @Finset.filter (Vec K d)
    (fun c => Irreducible (monicPoly d c) ∧ monicPoly d c ∣ v ∧ ¬(monicPoly d c ^ 2 ∣ v))
    (Classical.decPred _) univ
  let S := ((range (N+1)).filter (fun d => a < d)).sigma T
  let F (i : Sigma (Vec K)) := monicPoly i.1 i.2
  have hm (i : Sigma (Vec K)) : (F i).Monic := crtMonic _ _
  have hs (i : Sigma (Vec K)) (hi : i ∈ S) :
      a < (F i).natDegree ∧ Irreducible (F i) ∧ F i ∣ v := by
    obtain ⟨hdc, hc⟩ := mem_sigma.mp hi
    obtain ⟨_, hir, hdv, _⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hc
    exact ⟨by rw [show (F i).natDegree = i.1 from crtDeg _ _]; exact (mem_filter.mp hdc).2,
      hir, hdv⟩
  let B := ∏ i ∈ S, F i
  have hb : B ∣ v := by
    refine Finset.prod_dvd_of_coprime ?_ (fun i hi => (hs i hi).2.2)
    intro i hi j hj hij
    exact diff_monic_coprime (hm i) (hs i hi).2.1 (hm j) (hs j hj).2.1
      (fun h => hij (monicSigmaInj h))
  have hbc (r : (Polynomial K)) (hr : r.Monic) (hir : Irreducible r) (h : r.natDegree ≤ a) :
      IsCoprime B r := by
    refine IsCoprime.prod_left fun i hi => ?_
    refine diff_monic_coprime (hm i) (hs i hi).2.1 hr hir fun he => ?_
    exact (hs i hi).1.not_ge (by rwa [he])
  have hpq := diff_monic_coprime hp hip hq hiq (fun he => hd.ne (congrArg _ he.symm))
  have hprod : B * p * q ∣ v :=
    ((hbc q hq hiq (hd.le.trans hd')).mul_left hpq).mul_dvd
      ((hbc p hp hip hd').mul_dvd hb hdp) hdq
  have hdeg : B.natDegree = bigSimpleDeg N a v := by
    unfold B
    rw [natDegree_prod S F (fun i _ => (hm i).ne_zero)]
    unfold S
    rw [sum_sigma, sum_filter]
    unfold bigSimpleDeg
    refine sum_congr rfl fun d _ => ?_
    simp only [F, crtDeg, sum_const, smul_eq_mul]
    rw [mul_comm]
  have hz := ne_zero_of_dvd_ne_zero hv0 hb
  have hle := natDegree_le_of_dvd hprod hv0
  rwa [natDegree_mul (mul_ne_zero hz hp.ne_zero) hq.ne_zero, natDegree_mul hz hp.ne_zero,
    hv, hdeg] at hle

end SS2

namespace SS2
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
open FqPairing Polynomial Finset
open scoped Classical

def Good (M i : ℕ) (Q D : (Polynomial K)) : Prop :=
  D.Monic ∧ Squarefree D ∧ IsCoprime D Q ∧
  ∀ j < i, ∀ d ∈ block M j, ∀ x ∈ ir (K := K) d, IsCoprime D (monicPoly d x)

omit [DecidableEq K] [CharP K 3] in
lemma Good.less {M i : ℕ} {Q D : (Polynomial K)} (h : Good M (i+1) Q D) : Good M i Q D :=
  ⟨h.1,h.2.1,h.2.2.1, fun j hj => h.2.2.2 j (by omega)⟩

lemma blo {M i d : ℕ} (hd : d ∈ block M i) : M ≤ d :=
  (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^(12*i))).trans (mem_Ico.mp hd).1

lemma bhi {M i d : ℕ} (hi : i < 7) (hd : d ∈ block M i) : d < M*2^84 :=
  (mem_Ico.mp hd).2.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

lemma sep {M i j d e : ℕ} (hij : i < j) (hd : d ∈ block M i) (he : e ∈ block M j) : d < e :=
  (mem_Ico.mp hd).2.trans_le ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (show 12*(i+1) ≤ 12*j by omega))).trans (mem_Ico.mp he).1)

lemma cop_diff {d e : ℕ} {x : Vec K d} {y : Vec K e} (hx : x ∈ ir (K := K) d) (hy : y ∈ ir (K := K) e)
    (hne : monicPoly d x ≠ monicPoly e y) : IsCoprime (monicPoly d x) (monicPoly e y) := by
  refine (crtPrime hx).coprime_iff_not_dvd.mpr fun h => hne ?_
  have hh := (crtPrime hx).associated_of_dvd (crtPrime hy) h
  exact (crtMonic d x).normalize_eq_self.symm.trans
    ((normalize_eq_normalize_iff.mpr (dvd_dvd_iff_associated.mpr hh)).trans
      (crtMonic e y).normalize_eq_self)

lemma Good.insert {M i d : ℕ} {Q D : (Polynomial K)} {x : Vec K d} (h : Good M i Q D)
    (hq : Q ≠ 0) (hM : Q.natDegree < M) (hd : d ∈ block M i)
    (hx : x ∈ ir (K := K) d) (hc : IsCoprime D (monicPoly d x)) : Good M i Q (D * monicPoly d x) := by
  refine ⟨h.1.mul (crtMonic d x),
    squarefree_mul_iff.mpr ⟨hc.isRelPrime,h.2.1,(crtPrime hx).squarefree⟩,
    h.2.2.1.mul_left (crtCop hx hq (hM.trans_le (blo hd))), ?_⟩
  intro j hj e he y hy
  refine (h.2.2.2 j hj e he y hy).mul_left (cop_diff hx hy ?_)
  intro hxy
  exact (sep hj he hd).ne' (by simpa only [crtDeg] using congrArg natDegree hxy)

lemma w_mul (D : (Polynomial K)) (hD : D.Monic) (d : ℕ) (x : Vec K d) :
    w (D * monicPoly d x) = (Fintype.card K : ℝ)^(-(d:ℤ)) * w D := by
  unfold w
  rw [natDegree_mul hD.ne_zero (crtMonic d x).ne_zero, crtDeg, Nat.cast_add, neg_add_rev,
    zpow_add₀ (by positivity)]

omit [DecidableEq K] [CharP K 3] in
lemma sumW_mul (k l : ℕ) (Q W D p : (Polynomial K)) (hc : IsCoprime D p) (g : (Polynomial K) → ℝ) :
    sumW k l Q W D (fun v => evt p v * g v) = sumW k l Q W (D * p) g := by
  unfold sumW
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have he (v : (Polynomial K)) : D * p ∣ v ↔ D ∣ v ∧ p ∣ v :=
    ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,fun h => hc.mul_dvd h.1 h.2⟩
  unfold evt
  rw [he]
  by_cases h : D ∣ U k l Q W x <;> by_cases hp : p ∣ U k l Q W x <;> simp [h,hp]

lemma smallstep (k l D M i d : ℕ)
    (h : 2 * (D + 2*(i+1)*(M*2^84)) + 2 < 3 * min k l) (hd : d ≤ 2*(M*2^84)) :
    2 * (D+d+2*i*(M*2^84)) + 2 < 3 * min k l := by
  rw [Nat.mul_add 2 i, Nat.mul_one, Nat.add_mul] at h
  omega
end SS2

namespace SS2
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
open Polynomial Finset FqPairing

noncomputable def budget (M : ℕ) := ∏ j ∈ range 7, (1 + mass (K := K) (block M j))^2

omit [DecidableEq K] [CharP K 3] in
lemma budget_pos (M : ℕ) : 0 < budget (K := K) M := by
  refine prod_pos fun j _ => ?_
  have h : 0 ≤ mass (K := K) (block M j) := sum_nonneg fun d _ => by unfold wt; positivity
  positivity

omit [DecidableEq K] [CharP K 3] in
lemma gains_nonneg (M : ℕ) (v : (Polynomial K)) : 0 ≤ gains M 7 v :=
  prod_nonneg fun _ _ => sq_nonneg _

lemma bad (M N a : ℕ) (b : ℝ) (v : (Polynomial K)) (hv : v.natDegree = N) (p : (Polynomial K))
    (hp : p.Monic) (hi : Irreducible p) (hlo : M*2^84 < p.natDegree) (hhi : p.natDegree ≤ a)
    (ha : a < N) (hN : (N:ℝ) < b+p.natDegree+M) (hb : b < (bigSimpleDeg N a v:ℝ))
    (hd : p ∣ v) : gains M 7 v = budget (K := K) M := by
  refine prod_congr rfl fun j hj => ?_
  have hzero : hits (block M j) v = 0 := by
    refine sum_eq_zero fun d hd' => ?_
    rw [crtCt]
    refine sum_eq_zero fun c hc => ite_eq_right fun h => ?_
    have hl := (bhi (mem_range.mp hj) hd').trans hlo
    have hsum := disjoint_degrees N a v p (monicPoly d c) hv ha hp hi hd
      (crtMonic d c) (crtPrime hc) h (by rwa [crtDeg]) hhi
    rw [crtDeg] at hsum
    have he : (bigSimpleDeg N a v : ℝ) + p.natDegree + d ≤ N := by exact_mod_cast hsum
    have hm : (M : ℝ) ≤ d := by exact_mod_cast blo hd'
    linarith only [he, hm, hN, hb]
  rw [gain, hzero, sub_zero]

end SS2

namespace SS2
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
open Polynomial Finset FqPairing

lemma dyad_mass (n : ℕ) (hn : 4 ≤ n) : 1/4 ≤ mass (K := K) (Ico n (n*2)) := by
  have hs : (∑ _ ∈ Ico n (n*2), (1:ℝ)) ≤ ∑ d ∈ Ico n (n*2), 4*(n:ℝ)*wt (K := K) d := by
    refine sum_le_sum fun d hd => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hd
    calc
      (1:ℝ) ≤ 2*d*wt (K := K) d := by
        unfold wt
        rw [zpow_neg, zpow_natCast, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
        exact ir_lb (K := K) d (hn.trans h₁)
      _ ≤ 4*n*wt (K := K) d := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show 2*d ≤ 4*n by omega)) (by unfold wt; positivity)
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show n*2-n = n by omega, mul_one, ← mul_sum] at hs
  unfold mass
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < n by exact_mod_cast (show 0 < n by omega))).mp
  linarith only [hs]

lemma block_mass (M i : ℕ) (hm : 4 ≤ M) : 3 ≤ mass (K := K) (block M i) := by
  let n := M * 2^(12*i)
  have hn : 4 ≤ n := hm.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have aux (k : ℕ) : (k:ℝ)/4 ≤ ∑ d ∈ Ico n (n*2^k), wt (K := K) d := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : n ≤ n*2^k := Nat.le_mul_of_pos_right _ (by positivity)
      rw [pow_succ, ← mul_assoc, ← sum_Ico_consecutive (wt (K := K)) hk (by omega), Nat.cast_succ]
      have hh := dyad_mass (K := K) _ (hn.trans hk)
      unfold mass at hh
      linarith only [ih, hh]
  unfold block mass
  rw [Nat.mul_add, Nat.mul_one, pow_add, ← mul_assoc]
  simpa only [Nat.cast_ofNat, show (12:ℝ)/4 = 3 by norm_num] using aux 12

lemma bvar_bounds (J : Finset ℕ) : 0 ≤ bvar (K := K) J ∧ bvar (K := K) J ≤ 1+mass (K := K) J := by
  have hp (d : ℕ) : 0 ≤ wt (K := K) d := by unfold wt; positivity
  unfold bvar
  constructor
  · apply sub_nonneg.mpr
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    exact sum_le_sum fun d _ => mul_le_of_le_one_right (hp d)
      (zpow_le_one_of_nonpos₀ (qone (K := K)).le (by omega))
  · exact sub_le_self _ (sum_nonneg fun d _ => mul_nonneg (hp d) (by positivity))

lemma total_var (M : ℕ) (hm : 4 ≤ M) :
    prodvar (K := K) M 7 * 16384 ≤ ∏ i ∈ range 7, (1 + mass (K := K) (block M i))^2 := by
  unfold prodvar
  rw [show (16384:ℝ) = ∏ _ ∈ range 7, (4:ℝ) by norm_num, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => mul_nonneg (bvar_bounds (K := K) _).1 (by norm_num)) (fun i _ => ?_)
  have h : 4 ≤ 1 + mass (K := K) (block M i) := by linarith only [block_mass (K := K) M i hm]
  rw [pow_two]
  exact mul_le_mul (bvar_bounds (K := K) _).2 h (by norm_num) (by linarith only [h])

end SS2

namespace SS2
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
open Polynomial Finset FqPairing
open scoped Classical

set_option maxHeartbeats 800000 in
lemma upper (M N a k l : ℕ) (b : ℝ) (Q W : (Polynomial K)) (J : Finset ℕ)
    (E : (Polynomial K) → Prop) [DecidablePred E] (hm : 4 ≤ M) (hp : 0 < mass (K := K) J)
    (hv : ∀ x, (U k l Q W x).natDegree = N)
    (hE : ∀ v, E v → b < (bigSimpleDeg N a v:ℝ))
    (hJ : ∀ d ∈ J, M*2^84 < d ∧ d ≤ a ∧ a < N ∧ (N:ℝ) < b+d+M)
    (havg : ∀ d ∈ J, ∀ x ∈ ir (K := K) d, sumW k l Q W (monicPoly d x) (gains M 7) =
      (Fintype.card K : ℝ)^(-(d:ℤ)) * prodvar (K := K) M 7) :
    (∑ x, if E (U k l Q W x) then row J (U k l Q W x) else 0) / den (K := K) k l < 7/40000 := by
  have hfirst (d : ℕ) (hd : d ∈ J) :
      (∑ x, ct d (U k l Q W x) * gains M 7 (U k l Q W x)) / den (K := K) k l =
        wt (K := K) d * prodvar (K := K) M 7 := by
    have hct (v : (Polynomial K)) : ct d v = ∑ c ∈ ir (K := K) d, evt (monicPoly d c) v := crtCt d v
    simp only [hct, sum_mul]
    rw [sum_comm, sum_div, wt, ← nsmul_eq_mul, ← sum_const, sum_mul]
    exact sum_congr rfl (havg d hd)
  have hmean :
      (∑ x, row J (U k l Q W x) * gains M 7 (U k l Q W x)) / den (K := K) k l =
        prodvar (K := K) M 7 := by
    simp only [row, mul_assoc, ← mul_sum]
    rw [mul_div_assoc]
    simp only [sum_mul]
    rw [sum_comm, sum_div, sum_congr rfl hfirst, ← sum_mul, ← mass, ← mul_assoc,
      one_div, inv_mul_cancel₀ hp.ne', one_mul]
  have hpoint (x : Vec K k × Vec K l) :
      (if E (U k l Q W x) then row J (U k l Q W x) else 0) * budget (K := K) M ≤
        row J (U k l Q W x) * gains M 7 (U k l Q W x) := by
    split
    · rename_i he
      unfold row
      rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [sum_mul, sum_mul]
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hlo,hhi,ha,hN⟩ := hJ d hd
      rw [crtCt, sum_mul, sum_mul]
      refine sum_le_sum fun c hc => ?_
      split
      · rename_i hdv
        rw [bad M N a b _ (hv x) _ (crtMonic d c) (crtPrime hc)
          (by rwa [crtDeg]) (by rwa [crtDeg]) ha (by rwa [crtDeg]) (hE _ he) hdv]
      · rw [zero_mul, zero_mul]
    · rw [zero_mul]
      refine mul_nonneg ?_ (gains_nonneg M _)
      unfold row
      exact mul_nonneg (by positivity) (sum_nonneg fun d _ => by unfold ct; positivity)
  apply (mul_lt_mul_iff_left₀ (budget_pos (K := K) M)).mp
  rw [div_mul_eq_mul_div, sum_mul]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (sum_le_sum fun x _ => hpoint x)
    (by unfold den; positivity)) ?_
  rw [hmean]
  have hh : prodvar (K := K) M 7 * 16384 ≤ budget (K := K) M := total_var (K := K) M hm
  linarith only [hh, budget_pos (K := K) M]

end SS2

namespace SS2
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
open Finset Polynomial FqPairing
open scoped Classical

omit [DecidableEq K] [CharP K 3] in
lemma ctSwap {ι : Type} (k l : ℕ) (Q W D : (Polynomial K)) (s : Finset ι) (f : ι → (Polynomial K) → ℝ) :
    sumW k l Q W D (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, sumW k l Q W D (f i) := by
  simp only [sumW, mul_sum]
  rw [sum_comm, sum_div]

lemma joint (k l : ℕ) (Q W D : (Polynomial K)) (J : Finset ℕ) (g : (Polynomial K) → ℝ) (A : ℝ)
    (h1 : ∀ d ∈ J, ∀ x ∈ ir (K := K) d, sumW k l Q W D (fun v => evt (monicPoly d x) v * g v) =
      (Fintype.card K : ℝ)^(-(d:ℤ)) * A)
    (h2 : ∀ d ∈ J, ∀ x ∈ ir (K := K) d, ∀ e ∈ J, ∀ y ∈ ir (K := K) e, monicPoly d x ≠ monicPoly e y →
      sumW k l Q W D (fun v => evt (monicPoly d x) v * evt (monicPoly e y) v * g v) =
        (Fintype.card K : ℝ)^(-(d:ℤ)) * (Fintype.card K : ℝ)^(-(e:ℤ)) * A) :
    (∀ d ∈ J, sumW k l Q W D (fun v => ct d v * g v) = wt (K := K) d * A) ∧
    (∀ d ∈ J, ∀ e ∈ J, sumW k l Q W D (fun v => ct d v * ct e v * g v) =
      (wt (K := K) d * wt (K := K) e + (if d = e then wt (K := K) d * (1 - (Fintype.card K : ℝ)^(-(d:ℤ))) else 0)) * A) := by
  have hct (d : ℕ) (v : (Polynomial K)) : ct d v = ∑ x ∈ ir (K := K) d, evt (monicPoly d x) v := crtCt d v
  constructor
  · intro d hd
    simp only [hct, sum_mul, ctSwap]
    rw [wt, ← nsmul_eq_mul, ← sum_const, sum_mul]
    exact sum_congr rfl (h1 d hd)
  intro d hd e he
  have hsq (p v : (Polynomial K)) : evt p v * evt p v = evt p v := by
    unfold evt
    split <;> simp
  calc
    _ = ∑ a ∈ ir (K := K) d ×ˢ ir (K := K) e, ((Fintype.card K : ℝ)^(-((d+e:ℕ):ℤ)) +
        crtDiag 0 a * (1 - (Fintype.card K : ℝ)^(-(d:ℤ)))) * A := by
      rw [sum_product]
      simp only [hct, sum_mul, mul_sum, ctSwap, crtDiag, true_and, Nat.cast_add, neg_add,
        zpow_add₀ (by positivity : (Fintype.card K : ℝ) ≠ 0)]
      rw [sum_comm]
      refine sum_congr rfl fun x hx => ?_
      refine sum_congr rfl fun y hy => ?_
      by_cases h : monicPoly d x = monicPoly e y
      · have hde := (crtDeg d x).symm.trans ((congrArg natDegree h).trans (crtDeg e y))
        subst e
        simp only [← h, hsq, h1 d hd x hx, ite_true]
        ring
      · rw [h2 d hd x hx e he y hy h, ite_eq_right h, zero_mul, add_zero]
    _ = _ := by
      rw [← sum_mul, sum_add_distrib, ← sum_mul, crtSumMain, crtSumDiag]
      simp only [true_and, ite_mul, zero_mul]

end SS2

namespace SS2
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
open Polynomial Finset FqPairing
open scoped Classical

set_option maxHeartbeats 800000 in
omit [DecidableEq K] [CharP K 3] in
lemma one (k l : ℕ) (Q W D : (Polynomial K)) (J : Finset ℕ) (g : (Polynomial K) → ℝ) (A : ℝ)
    (h0 : sumW k l Q W D g = A)
    (h1 : ∀ d ∈ J, sumW k l Q W D (fun v => ct d v * g v) = wt (K := K) d * A)
    (h2 : ∀ d ∈ J, ∀ e ∈ J, sumW k l Q W D (fun v => ct d v * ct e v * g v) =
      (wt (K := K) d * wt (K := K) e + (if d = e then wt (K := K) d * (1 - (Fintype.card K : ℝ)^(-(d:ℤ))) else 0)) * A) :
    sumW k l Q W D (fun v => gain J v * g v) = bvar (K := K) J * A := by
  have hsum (H : ℕ → (Polynomial K) → ℝ) :
      sumW k l Q W D (fun v => ∑ d ∈ J, H d v) = ∑ d ∈ J, sumW k l Q W D (H d) := by
    simp only [sumW, Finset.mul_sum]
    rw [sum_comm, Finset.sum_div]
  have hf : sumW k l Q W D (fun v => hits J v * g v) = mass (K := K) J * A := by
    simp only [hits, mass, Finset.sum_mul]
    rw [hsum (fun d v => ct d v * g v)]
    exact sum_congr rfl h1
  have hs : sumW k l Q W D (fun v => hits J v * hits J v * g v) =
      (mass (K := K) J * mass (K := K) J + (mass (K := K) J - ∑ d ∈ J, wt (K := K) d * (Fintype.card K : ℝ)^(-(d:ℤ)))) * A := by
    have hdiag (d : ℕ) (hd : d ∈ J) :
        (∑ e ∈ J, if d = e then wt (K := K) d * (1 - (Fintype.card K : ℝ)^(-(d:ℤ))) else 0) =
          wt (K := K) d - wt (K := K) d * (Fintype.card K : ℝ)^(-(d:ℤ)) := by
      rw [sum_ite_eq, ite_eq_left hd, mul_sub, mul_one]
    simp only [hits, Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
    rw [hsum (fun d v => ∑ e ∈ J, ct d v * ct e v * g v)]
    calc
      _ = ∑ d ∈ J, ∑ e ∈ J,
          (wt (K := K) d * wt (K := K) e + (if d = e then wt (K := K) d * (1 - (Fintype.card K : ℝ)^(-(d:ℤ))) else 0)) * A := by
        refine sum_congr rfl fun d hd => ?_
        rw [hsum (fun e v => ct d v * ct e v * g v)]
        exact sum_congr rfl (h2 d hd)
      _ = _ := by
        simp only [← Finset.sum_mul, sum_add_distrib]
        rw [sum_congr rfl hdiag, sum_sub_distrib, ← Finset.sum_mul_sum]
        rfl
  calc
    _ = (1 + mass (K := K) J)^2 * sumW k l Q W D g -
        (2 * (1 + mass (K := K) J)) * sumW k l Q W D (fun v => hits J v * g v) +
        sumW k l Q W D (fun v => hits J v * hits J v * g v) := by
      simp only [gain, sumW, ← mul_div_assoc, ← sub_div, ← add_div, Finset.mul_sum,
        ← sum_sub_distrib, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      ring
    _ = _ := by rw [h0, hf, hs, bvar]; ring

end SS2

namespace SS2
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
open Finset Polynomial FqPairing
open scoped Classical

lemma degU (k l : ℕ) (Q W : (Polynomial K))
    (hmax : 3 * Q.natDegree + 3 * max k l ≤ W.natDegree) (x : Vec K k × Vec K l) :
    (U k l Q W x).natDegree = W.natDegree := by
  have hw : W.natDegree = W.natDegree := rfl
  have ha : (W + Q^3 * poly k x.1 ^ 3).natDegree = W.natDegree := by
    rcases shpoly_small k x.1 with h | h
    · simp only [h, zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero]
    refine (natDegree_add_eq_left_of_natDegree_lt ?_).trans hw
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_pow, natDegree_pow]
    omega
  rw [U, mul_sub, ← add_sub_assoc]
  rcases shpoly_small l x.2 with h | h
  · simpa only [h, zero_pow (by decide : 3 ≠ 0), mul_zero, sub_zero] using ha
  refine (natDegree_sub_eq_left_of_natDegree_lt ?_).trans ha
  refine natDegree_mul_le.trans_lt ?_
  refine (Nat.add_le_add_left natDegree_mul_le _).trans_lt ?_
  rw [natDegree_pow, natDegree_X, natDegree_pow, ha]
  omega

lemma base_count (k l : ℕ) (Q W D : (Polynomial K)) (hD : D.Monic) (hs : Squarefree D)
    (hc : IsCoprime D Q) (hk : 2*D.natDegree+2 < 3*min k l) :
    sumW k l Q W D (fun _ => 1) = w D := by
  have h : (crtN k l Q W 0 D 1 : ℝ) = (Fintype.card K : ℝ) ^ ((k : ℤ) + (l : ℤ) - ((D * 1).natDegree : ℤ)) :=
    (Conjectures.TwinPrimes.FqChar3ConicCubicBoxPoissonCrt K).2.1 k l Q W 0 D 1
      hD monic_one (by rw [mul_one]; exact hs) isCoprime_one_right
      (by rw [mul_one]; exact hc) (by rw [mul_one]; exact hk)
  have h' : (crtN k l Q W 0 D 1 : ℝ) / den (K := K) k l = w D := by
    rw [h, mul_one, den, sub_eq_add_neg, ← Nat.cast_add, zpow_add₀ (by positivity : (Fintype.card K : ℝ) ≠ 0),
      zpow_natCast, mul_div_cancel_left₀ _ (by positivity), w]
  simpa only [sumW, evt, mul_one, crtNsum, one_dvd, and_true] using h'

end SS2

namespace SS2
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
open FqPairing Polynomial Finset
open scoped Classical

lemma exact_prod (M k l : ℕ) (Q W : (Polynomial K)) (hq : Q ≠ 0) (hM : Q.natDegree < M)
    (i : ℕ) (hi : i ≤ 7) (D : (Polynomial K)) (hd : Good M i Q D)
    (hr : 2 * (D.natDegree + 2*i*(M*2^84)) + 2 < 3 * min k l) :
    sumW k l Q W D (gains M i) = w D * prodvar (K := K) M i := by
  induction i generalizing D with
  | zero =>
    simp only [prodvar,range_zero,prod_empty,mul_one]
    exact base_count k l Q W D hd.1 hd.2.1 hd.2.2.1 (by simpa using hr)
  | succ i ih =>
    have hi' : i < 7 := hi
    have h0 := ih (by omega) D hd.less (by simpa using (smallstep k l D.natDegree M i 0 hr (by omega)))
    have h1 (d : ℕ) (hd' : d ∈ block M i) (x : Vec K d) (hx : x ∈ ir (K := K) d) :
        sumW k l Q W D (fun v => evt (monicPoly d x) v * gains M i v) =
          (Fintype.card K : ℝ)^(-(d:ℤ)) * (w D * prodvar (K := K) M i) := by
      have hc := hd.2.2.2 i (Nat.lt_succ_self i) d hd' x hx
      have hn := hd.less.insert hq hM hd' hx hc
      rw [sumW_mul k l Q W D _ hc, ih (by omega) _ hn, w_mul D hd.1, mul_assoc]
      rw [natDegree_mul hd.1.ne_zero (crtMonic d x).ne_zero, crtDeg]
      exact smallstep k l D.natDegree M i d hr (by have := bhi hi' hd'; omega)
    have h2 (d : ℕ) (hd' : d ∈ block M i) (x : Vec K d) (hx : x ∈ ir (K := K) d)
        (e : ℕ) (he : e ∈ block M i) (y : Vec K e) (hy : y ∈ ir (K := K) e)
        (hne : monicPoly d x ≠ monicPoly e y) :
        sumW k l Q W D (fun v => evt (monicPoly d x) v * evt (monicPoly e y) v * gains M i v) =
          (Fintype.card K : ℝ)^(-(d:ℤ)) * (Fintype.card K : ℝ)^(-(e:ℤ)) * (w D * prodvar (K := K) M i) := by
      have hc := hd.2.2.2 i (Nat.lt_succ_self i) d hd' x hx
      have hn := hd.less.insert hq hM hd' hx hc
      have hc' := (hd.2.2.2 i (Nat.lt_succ_self i) e he y hy).mul_left (cop_diff hx hy hne)
      have hn' := hn.insert hq hM he hy hc'
      simp only [mul_assoc]
      rw [sumW_mul k l Q W D _ hc (fun v => evt (monicPoly e y) v * gains M i v),
        sumW_mul k l Q W _ _ hc', ih (by omega) _ hn', w_mul _ hn.1, w_mul D hd.1]
      · ring
      rw [natDegree_mul hn.1.ne_zero (crtMonic e y).ne_zero,
        natDegree_mul hd.1.ne_zero (crtMonic d x).ne_zero, crtDeg,crtDeg, Nat.add_assoc D.natDegree d e]
      exact smallstep k l D.natDegree M i (d+e) hr
        (by have := bhi hi' hd'; have := bhi hi' he; omega)
    obtain ⟨hf,hg⟩ := joint k l Q W D _ _ _ h1 h2
    have hl := one k l Q W D _ _ _ h0 hf hg
    have hg' : gains (K := K) M (i+1) = fun v => gain (block M i) v * gains M i v := by
      funext v
      unfold gains
      rw [prod_range_succ,mul_comm]
    rw [hg',hl]
    unfold prodvar
    rw [prod_range_succ]
    ring

end SS2


namespace SS2
open Polynomial Finset FqPairing
open scoped Classical

set_option maxHeartbeats 800000 in
lemma params (gap n r k l s N : ℕ)
    (hn : (gap+12) * 10^42 ≤ n) (hr : r = n / 10^42 ∨ r = n / 10^42 + 1)
    (hs : 10^48 * s ≤ 2*n)
    (hc : 2*(n+r)/3 ≤ k+l+2*s+gap) (hk : k ≤ l+gap) (hl : l ≤ k+gap)
    (hlo : 3*s + 3*max k l ≤ N) (hhi : N ≤ n+r-1+3*s) :
    let H := n / 10^42
    let a := n / 3 - 5 * H
    let b := (2*a:ℝ)-(H:ℝ)
    let M := 1000*H
    let J := band (10^40) n N
    s < M ∧ 4 ≤ M ∧ ∀ d ∈ J, M*2^84 < d ∧ d ≤ a ∧ a < N ∧ (N:ℝ) < b+d+M ∧
      2*(d+14*(M*2^84))+2 < 3*min k l := by
  intro H a b M J
  have hH : gap+12 ≤ H := (Nat.le_div_iff_mul_le (by positivity : 0 < 10^42)).mpr hn
  have hHs : s ≤ H := by unfold H; omega
  refine ⟨by omega,by omega,?_⟩
  intro d hd
  obtain ⟨hbl,hbu⟩ := (mem_filter.mp hd).2
  have h₁ : (H:ℝ) ≤ n/((10^42:ℕ):ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self n (10^42)
  have h₂ : (n:ℝ)/((10^42:ℕ):ℝ) < (H:ℝ)+1 := by
    rw [div_lt_iff₀ (by positivity), mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ n (by positivity : 0 < 10^42)
  norm_num at h₁ h₂ hbl hbu
  have hdl : n ≤ 3*d + 600*(H+1) := by
    have : (n:ℝ) ≤ 3*d + 600*((H:ℝ)+1) := by linarith only [hbl,h₂]
    exact_mod_cast this
  have hdu : 3*d + 300*H ≤ n := by
    have : 3*(d:ℝ) + 300*H ≤ n := by linarith only [hbu,h₁]
    exact_mod_cast this
  have hHn : 10^42 * H ≤ n := Nat.mul_div_le n (10^42)
  have hrh : r ≤ H + 1 := by omega
  clear hbl hbu h₁ h₂ hs hr hd hn
  refine ⟨?_,?_,?_,?_,?_⟩
  · clear * - hdl hH hHn
    omega
  · clear * - hdu
    omega
  · clear * - hc hlo hH hHn
    omega
  · clear * - hhi hdl hrh hHs hH
    have hae : n ≤ 3*a + 15*H + 2 := by unfold a; omega
    have hhi' : N ≤ n+r+3*s := hhi.trans (Nat.add_le_add_right (Nat.sub_le _ _) _)
    have hh : N+H < 2*a+d+M := by unfold M; linarith only [hae,hhi',hdl,hrh,hHs,hH]
    have h : (N:ℝ)+H < 2*(a:ℝ)+d+M := by exact_mod_cast hh
    unfold b
    linarith only [h]
  · clear * - hc hk hl hHs hH hHn hdu
    omega

set_option maxHeartbeats 1000000 in
theorem second (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3] :
  let q : ℕ := Fintype.card K;
  let poly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicPoly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => Polynomial.X ^ k + poly k c;
  let QstarOf : ℕ → Polynomial K := fun C =>
    (Finset.range (C + 1)).lcm (fun d =>
      (Finset.univ : Finset (Fin d → K)).lcm (fun c => (monicPoly d c) ^ 3));
  ∀ (K_gap : ℕ), ∃ (n₀ : ℕ),
    ∀ (C n r : ℕ), 1 ≤ C → n₀ ≤ n →
      (r = n / 10 ^ 42 ∨ r = n / 10 ^ 42 + 1) → ¬(3 ∣ n + r) →
      ∀ (k₁ k₂ : ℕ) (S U₀ : Polynomial K),
        S.Monic → QstarOf C ∣ S → 10 ^ 48 * S.natDegree ≤ 2 * n →
        (2 * (n + r)) / 3 ≤ k₁ + k₂ + 2 * S.natDegree + K_gap →
        k₁ ≤ k₂ + K_gap → k₂ ≤ k₁ + K_gap →
        U₀ ≠ 0 → U₀.natDegree ≤ n + r - 1 + 3 * S.natDegree →
        (∀ i : ℕ, i % 3 = 2 → U₀.coeff i = 0) →
        3 * S.natDegree + 3 * max k₁ k₂ ≤ U₀.natDegree →
        let N_box : ℕ := U₀.natDegree;
        (let delta : ℝ := (1 : ℝ) / ((10 ^ 40 : ℕ) : ℝ);
         let H : ℕ := n / 10 ^ 42;
         let a : ℕ := n / 3 - 5 * H;
         let b : ℝ := (2 * a : ℝ) - (H : ℝ);
         let p₁ : ℝ :=
           ∑ d ∈ Finset.range (N_box + 1),
             if (1 / 3 - 2 * delta) * (n : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (1 / 3 - delta) * (n : ℝ) then
               (((@Finset.filter (Fin d → K)
                 (fun c => Irreducible (monicPoly d c)) (Classical.decPred _) Finset.univ).card : ℝ) *
                 (q : ℝ) ^ (-(d : ℤ)))
             else 0;
         let f₁ : Polynomial K → ℝ := fun V =>
           (1 / p₁) * ∑ d ∈ Finset.range (N_box + 1),
             if (1 / 3 - 2 * delta) * (n : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (1 / 3 - delta) * (n : ℝ) then
               ((@Finset.filter (Fin d → K)
                 (fun c => Irreducible (monicPoly d c) ∧ monicPoly d c ∣ V)
                 (Classical.decPred _) Finset.univ).card : ℝ)
             else 0;
         let repDeg : Polynomial K → ℕ := fun V =>
           ∑ d ∈ Finset.range (N_box + 1),
             d * (@Finset.filter (Fin d → K)
               (fun c => Irreducible (monicPoly d c) ∧ (monicPoly d c) ^ 2 ∣ V)
               (Classical.decPred _) Finset.univ).card;
         let bigSimpleDeg : Polynomial K → ℕ := fun V =>
           ∑ d ∈ Finset.range (N_box + 1),
             if a < d then
               d * (@Finset.filter (Fin d → K)
                 (fun c => Irreducible (monicPoly d c) ∧ monicPoly d c ∣ V ∧ ¬((monicPoly d c) ^ 2 ∣ V))
                 (Classical.decPred _) Finset.univ).card
             else 0;
         ((∑ xy : (Fin k₁ → K) × (Fin k₂ → K),
             let V := U₀ + S ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3);
             if repDeg V ≤ H ∧ b < (bigSimpleDeg V : ℝ) then f₁ V else 0) /
             ((q : ℝ) ^ (k₁ + k₂)))
           < (7 / 40000 : ℝ)) := by
  intro q p mp qs gap
  refine ⟨(gap+12)*10^42,?_⟩
  intro C n r _ hn hr _ k l Q W hQ _ hs hc hk hl _ hhi _ hlo N delta H a b p1 f1 rep big
  let M := 1000*H
  let J := band (10^40) n N
  obtain ⟨hq,hm,hj⟩ := params gap n r k l Q.natDegree N hn hr hs hc hk hl hlo hhi
  have hmp : p1 = mass (K := K) J := by
    unfold mass J band
    rw [Finset.sum_filter]
    rfl
  have hrow : f1 = row (K := K) J := by
    funext v
    unfold f1
    rw [hmp]
    unfold row J band
    rw [Finset.sum_filter]
    rfl
  rw [hrow]
  have hm0 : 0 ≤ mass (K := K) J := sum_nonneg fun d _ => by unfold wt; positivity
  rcases hm0.eq_or_lt with hz | hp
  · simp only [row, ← hz, div_zero, zero_mul, ite_self, sum_const_zero, zero_div]
    norm_num
  refine upper M N a k l b Q W J (fun v => rep v ≤ H ∧ b < (big v : ℝ))
    hm hp (degU k l Q W hlo) (fun _ h => h.2) ?_ ?_
  · intro d hd
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hj d hd
    exact ⟨h₁,h₂,h₃,h₄⟩
  intro d hd x hx
  obtain ⟨hlow,_,_,_,hsize⟩ := hj d hd
  have hg : Good M 7 Q (monicPoly d x) := by
    refine ⟨crtMonic d x,(crtPrime hx).squarefree,crtCop hx hQ.ne_zero ?_,?_⟩
    · exact hq.trans ((Nat.le_mul_of_pos_right M (by positivity : 0 < 2^84)).trans_lt hlow)
    intro j hj e he y hy
    apply crtCop hx (crtMonic e y).ne_zero
    rw [crtDeg]
    exact (bhi hj he).trans hlow
  rw [exact_prod M k l Q W hQ.ne_zero hq 7 le_rfl _ hg, w, crtDeg]
  rw [crtDeg]
  exact hsize

end SS2
namespace SFAux
open Polynomial
open scoped Classical
variable {R : Type} [Field R] [Fintype R] [DecidableEq R] [CharP R 3]
noncomputable def w (D : R[X]) := (Fintype.card R : ℝ) ^ (-(D.natDegree : ℤ))
noncomputable def evt (p v : R[X]) : ℝ := if p ∣ v then 1 else 0
end SFAux
namespace SX
variable {R : Type} [Field R] [Fintype R] [DecidableEq R] [CharP R 3]
open Polynomial Finset FqPairing SFAux Filter Topology
open scoped Classical
abbrev Pick (R : Type) [Field R] := Fin 36 → Finset R[X]
noncomputable def pr (d : ℕ) := (ir (K := R) d).image (monicPoly d)
noncomputable def bucket (a b : ℕ) : Finset R[X] := (Ioc a b).biUnion pr
noncomputable def bin (N j : ℕ) : Finset R[X] :=
  bucket (TCert.loInt j * N / 2700) (TCert.hiInt j * N / 2700)
noncomputable def tiny (N q : ℕ) : Finset R[X] := bucket q (N / 10)
noncomputable def choices (N : ℕ) (μ : List ℕ) : Finset (Pick R) :=
  Fintype.piFinset (fun i : Fin 36 => (bin (R := R) N i.val).powersetCard (μ.count i.val))
noncomputable def modP (f : (Pick R)) := ∏ i, ∏ p ∈ f i, p
noncomputable def sigma (N q : ℕ) (v : R[X]) :=
  ∑ p ∈ tiny (R := R) N q, ((p.natDegree:ℝ)/N) * evt p v
noncomputable def stats (N : ℕ) (v : R[X]) (μ : List ℕ) : ℝ :=
  ∏ j ∈ range 36, (Nat.choose ((bin (R := R) N j).filter (· ∣ v)).card (μ.count j):ℝ)
noncomputable def score (N q : ℕ) (v : R[X]) : ℝ :=
  ((TCert.F0.zip (TCert.num.take 214)).map (fun p => ((p.2 : ℝ) / 1000000) * stats N v p.1)).sum +
    sigma N q v * ((TCert.F1.zip (TCert.num.drop 214)).map
      (fun p => ((p.2 : ℝ) / 1000000) * stats N v p.1)).sum
def event (N : ℕ) (v : R[X]) : Prop :=
  (∃ p : R[X], p.Monic ∧ Irreducible p ∧ p ∣ v ∧ (1:ℝ)/10*(N:ℝ) < p.natDegree) ∧
    (∀ p : R[X], p.Monic → Irreducible p → p ∣ v → (p.natDegree:ℝ) ≤ (33:ℝ)/100*(N:ℝ))
end SX

namespace SX
variable {R : Type} [Field R] [Fintype R] [DecidableEq R] [CharP R 3]
open FqPairing SFAux Polynomial Finset
open scoped Classical

lemma mem_bucket {a b : ℕ} {p : R[X]} :
    p ∈ bucket a b ↔ p.Monic ∧ Irreducible p ∧ a < p.natDegree ∧ p.natDegree ≤ b := by
  unfold bucket pr
  simp only [mem_biUnion,mem_Ioc,mem_image]
  constructor
  · rintro ⟨d,h,x,hx,rfl⟩
    exact ⟨crtMonic d x,crtPrime hx,by rwa [crtDeg]⟩
  · rintro ⟨hm,hi,h⟩
    have he := ir_repr p.natDegree p hm rfl
    refine ⟨_,h,_,?_,he.symm⟩
    exact mem_filter.mpr ⟨mem_univ _,he ▸ hi⟩

lemma mem_bin {N j : ℕ} {p : R[X]} : p ∈ bin (R := R) N j ↔ p.Monic ∧ Irreducible p ∧
    TCert.loInt j * N < 2700 * p.natDegree ∧ 2700 * p.natDegree ≤ TCert.hiInt j * N := by
  rw [bin,mem_bucket]; refine and_congr_right fun _ => and_congr_right fun _ => ?_; omega

lemma mem_tiny {N q : ℕ} {p : R[X]} : p ∈ tiny (R := R) N q ↔ p.Monic ∧ Irreducible p ∧
    q < p.natDegree ∧ 10*p.natDegree ≤ N := by
  rw [tiny,mem_bucket]; refine and_congr_right fun _ => and_congr_right fun _ => ?_; omega

lemma edges (j : ℕ) (hj : j < 36) : 270 ≤ TCert.loInt j ∧ TCert.loInt j < TCert.hiInt j ∧
    TCert.hiInt j ≤ 2700 ∧ (TCert.hiInt j ≤ 891 ↔ j < 9) := by
  unfold TCert.loInt TCert.hiInt
  split_ifs <;> omega

lemma large {N j : ℕ} {p : R[X]} (hj : j < 36) (hp : p ∈ bin (R := R) N j) : N < 10*p.natDegree := by
  have := (Nat.mul_le_mul_right N (edges j hj).1).trans_lt (mem_bin.mp hp).2.2.1
  omega

lemma bin_unique {N i j : ℕ} {p : R[X]} (hi : i < 36) (hj : j < 36)
    (hp : p ∈ bin (R := R) N i) (hp' : p ∈ bin (R := R) N j) : i = j := by
  have sep (u v : ℕ) (hu : u < v) (hv : v < 36) : TCert.hiInt u ≤ TCert.loInt v := by
    unfold TCert.loInt TCert.hiInt
    split_ifs <;> omega
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((mem_bin.mp hp').2.2.1.not_ge
      ((mem_bin.mp hp).2.2.2.trans (Nat.mul_le_mul_right N (sep i j h hj))))
  · exact h
  · exact False.elim ((mem_bin.mp hp).2.2.1.not_ge
      ((mem_bin.mp hp').2.2.2.trans (Nat.mul_le_mul_right N (sep j i h hi))))

lemma bin_exists {N : ℕ} {p : R[X]} (hm : p.Monic) (hi : Irreducible p)
    (hl : N < 10*p.natDegree) (hu : p.natDegree ≤ N) : ∃ j < 36, p ∈ bin (R := R) N j := by
  have h : ∃ j, 2700*p.natDegree ≤ TCert.hiInt j * N :=
    ⟨35, Nat.mul_le_mul_left 2700 hu⟩
  let j := Nat.find h
  have hj : j ≤ 35 := Nat.find_min' h (show 2700*p.natDegree ≤ TCert.hiInt 35 * N
    from Nat.mul_le_mul_left 2700 hu)
  refine ⟨j,by omega,mem_bin.mpr ⟨hm,hi,?_,Nat.find_spec h⟩⟩
  by_cases hz : j = 0
  · rw [hz,show TCert.loInt 0 = 270 by decide]
    omega
  have he : TCert.loInt j = TCert.hiInt (j-1) := by
    unfold TCert.loInt TCert.hiInt
    split_ifs <;> omega
  rw [he]
  exact lt_of_not_ge (Nat.find_min h (show j-1 < j by omega))

end SX

namespace SX
variable {R : Type} [Field R] [Fintype R] [DecidableEq R] [CharP R 3]
open FqPairing SFAux Polynomial Finset
open scoped Classical

noncomputable def bag (f : (Pick R)) : Finset R[X] := univ.biUnion f
noncomputable def bag1 (z : R[X] × (Pick R)) : Finset R[X] := insert z.1 (bag z.2)

variable {N q : ℕ} {μ : List ℕ} {f : (Pick R)}

omit [CharP R 3] in
lemma in_bin (hf : f ∈ choices (R := R) N μ) {i : Fin 36} {p : R[X]} (hp : p ∈ f i) :
    p ∈ bin (R := R) N i := (mem_powersetCard.mp (Fintype.mem_piFinset.mp hf i)).1 hp

lemma split_bag (hf : f ∈ choices (R := R) N μ) : (↑(univ : Finset (Fin 36)) : Set (Fin 36)).PairwiseDisjoint f := by
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr fun p h h' => hij ?_
  exact Fin.ext (bin_unique i.isLt j.isLt (in_bin hf h) (in_bin hf h'))

lemma bag_inj (N : ℕ) (μ : List ℕ) : Set.InjOn bag (choices (R := R) N μ : Set (Pick R)) := by
  have h (f g : (Pick R)) (hf : f ∈ choices (R := R) N μ) (hg : g ∈ choices (R := R) N μ)
      (he : bag f = bag g) (i : Fin 36) : f i ⊆ g i := by
    intro p hp
    have hp' : p ∈ bag g := he ▸ (show p ∈ bag f from mem_biUnion.mpr ⟨i,mem_univ _,hp⟩)
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp'
    rwa [show i = j from Fin.ext (bin_unique i.isLt j.isLt (in_bin hf hp) (in_bin hg hj))]
  intro f hf g hg he
  exact funext fun i => Subset.antisymm (h f g hf hg he i) (h g f hg hf he.symm i)

lemma bag_info (hf : f ∈ choices (R := R) N μ) {p : R[X]} (hp : p ∈ bag f) :
    p.Monic ∧ Irreducible p ∧ N < 10*p.natDegree := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  have hb := in_bin hf hi
  exact ⟨(mem_bin.mp hb).1,(mem_bin.mp hb).2.1,large i.isLt hb⟩

lemma bag_not (hf : f ∈ choices (R := R) N μ) {p : R[X]} (hp : p ∈ tiny (R := R) N q) : p ∉ bag f := by
  intro h
  exact (bag_info hf h).2.2.not_ge (mem_tiny.mp hp).2.2.2

lemma bag1_inj (N q : ℕ) (μ : List ℕ) :
    Set.InjOn bag1 (↑(tiny (R := R) N q ×ˢ choices (R := R) N μ) : Set (R[X] × (Pick R))) := by
  rintro ⟨p,f⟩ hf ⟨u,g⟩ hg he
  obtain ⟨hp,hf⟩ := mem_product.mp hf
  obtain ⟨hu,hg⟩ := mem_product.mp hg
  change insert p (bag f) = insert u (bag g) at he
  have he' : p = u := (mem_insert.mp (he ▸ (mem_insert_self p (bag f)) :
    p ∈ insert u (bag g))).resolve_right (bag_not hg hp)
  subst u
  have hv := congrArg (fun s : Finset R[X] => s.erase p) he
  simp only [erase_insert (bag_not hf hp),erase_insert (bag_not hg hp)] at hv
  exact Prod.ext rfl (bag_inj N μ hf hg hv)

lemma bag_degree (hf : f ∈ choices (R := R) N μ) (hm : ∀ j ∈ μ, j < 36) :
    2700 * (∑ p ∈ bag f, p.natDegree) ≤ (μ.map TCert.hiInt).sum * N := by
  rw [← TCert.wt_map μ TCert.hiInt 36 hm,TCert.weight,sum_range, sum_mul,
    bag,sum_biUnion (split_bag hf), mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine (sum_le_sum fun p hp => (mem_bin.mp (in_bin hf hp)).2.2.2).trans ?_
  rw [sum_const,smul_eq_mul,(mem_powersetCard.mp (Fintype.mem_piFinset.mp hf i)).2,
    Nat.mul_assoc]
end SX

namespace SX
variable {R : Type} [Field R] [Fintype R] [DecidableEq R] [CharP R 3]
open FqPairing SFAux Finset Polynomial Filter Topology
open scoped Classical

noncomputable def avg (k l : ℕ) (Q W : R[X]) (f : R[X] → ℝ) :=
  (∑ x, f (U k l Q W x)) / den (K := R) k l

lemma avg_crtN (k l : ℕ) (Q W p : R[X]) :
    avg k l Q W (evt p) = (crtN k l Q W 0 p 1 : ℝ) / den (K := R) k l := by
  simp only [avg, evt, crtNsum, one_dvd, and_true]

lemma avg_exact (k l : ℕ) (Q W p : R[X]) (hm : p.Monic) (hs : Squarefree p)
    (hc : IsCoprime p Q) (hk : 2 * p.natDegree + 2 < 3 * min k l) :
    avg k l Q W (evt p) = SFAux.w p := by
  have h : (crtN k l Q W 0 p 1 : ℝ) =
      (Fintype.card R : ℝ) ^ ((k:ℤ) + (l:ℤ) - ((p * 1).natDegree : ℤ)) :=
    (Conjectures.TwinPrimes.FqChar3ConicCubicBoxPoissonCrt R).2.1 k l Q W 0 p 1 hm monic_one
      (by rwa [mul_one]) isCoprime_one_right (by rwa [mul_one]) (by rwa [mul_one])
  rw [avg_crtN, h, mul_one, den, sub_eq_add_neg, ← Nat.cast_add, zpow_add₀ (by positivity : (Fintype.card R : ℝ) ≠ 0),
    zpow_natCast, mul_div_cancel_left₀ _ (by positivity), SFAux.w]

lemma err_deg (k l d : ℕ) (Q W : R[X]) (S : Finset R[X])
    (hS : ∀ p ∈ S, p.Monic ∧ Squarefree p ∧ IsCoprime p Q ∧ p.natDegree = d) :
    (∑ p ∈ S, |avg k l Q W (evt p) - SFAux.w p|) ≤
    ∑ a ∈ @Finset.filter (Vec R d × Vec R 0) (crtGood Q) (Classical.decPred _) univ,
      |crtV k l Q W 0 a - (Fintype.card R : ℝ)^(-((d+0:ℕ):ℤ))| := by
  let f (p : R[X]) : Vec R d × Vec R 0 := (fun i => p.coeff i, 0)
  have h0 : monicPoly (K := R) 0 0 = 1 := by simp [monicPoly, poly]
  have hf (p : R[X]) (hp : p ∈ S) : monicPoly d (f p).1 = p :=
    (ir_repr d p (hS p hp).1 (hS p hp).2.2.2).symm
  refine sum_le_sum_of_injOn f ?_ ?_ ?_ (fun _ _ _ => abs_nonneg _)
  · intro p hp q hq h
    exact (hf p hp).symm.trans ((congrArg (fun a : Vec R d × Vec R 0 => monicPoly d a.1) h).trans (hf q hq))
  · intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have h1 : monicPoly 0 (f p).2 = 1 := h0
    simp only [crtGood, hf p hp, h1, mul_one]
    exact ⟨(hS p hp).2.1, isCoprime_one_right, (hS p hp).2.2.1⟩
  · intro p hp
    have h1 : monicPoly 0 (f p).2 = 1 := h0
    rw [avg_crtN, SFAux.w, (hS p hp).2.2.2, crtV, hf p hp, h1, Nat.add_zero]

lemma err : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N k l : ℕ, N₀ ≤ N →
    331*N ≤ 1000*min k l → ∀ (Q W : R[X]) (S : Finset R[X]),
    (∀ p ∈ S, p.Monic ∧ Squarefree p ∧ IsCoprime p Q ∧ 50*p.natDegree ≤ 33*N) →
    (∑ p ∈ S, |avg k l Q W (evt p) - SFAux.w p|) ≤ ε := by
  intro ε hε
  obtain ⟨L,hL,hcrt⟩ := (Conjectures.TwinPrimes.FqChar3ConicCubicBoxPoissonCrt R).2.2
    (1/1000) (by norm_num)
  have ht : (Fintype.card R : ℝ)^(-(1/1000:ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (qone (K := R)) (by norm_num)
  have hl := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (by positivity) ht).const_mul L
  rw [mul_zero] at hl
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (hl.eventually_le_const hε)
  refine ⟨max N₀ 10, ?_⟩
  intro N k l hN hk Q W S hS
  have hi (p : R[X]) (hp : p ∈ S) : p.natDegree ∈ range N := by
    have := (hS p hp).2.2.2
    rw [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to hi]
  let E := L * (Fintype.card R : ℝ)^(-(1/1000:ℝ) * (N:ℝ))
  refine (sum_le_sum (g := fun _ => E) ?_).trans ?_
  · intro d _
    by_cases hh : 2*d + 2 < 3*min k l
    · rw [sum_eq_zero]
      · unfold E
        positivity
      intro p hp
      obtain ⟨hp,hd⟩ := mem_filter.mp hp
      obtain ⟨hm,hs,hc,_⟩ := hS p hp
      rw [avg_exact k l Q W p hm hs hc (by rwa [hd]), sub_self, abs_zero]
    by_cases hh' : 50*d ≤ 33*N
    · refine (err_deg k l d Q W _ ?_).trans ((hcrt k l d 0 Q W 0).trans ?_)
      · intro p hp
        obtain ⟨hp,hd⟩ := mem_filter.mp hp
        obtain ⟨hm,hs,hc,_⟩ := hS p hp
        exact ⟨hm,hs,hc,hd⟩
      apply mul_le_mul_of_nonneg_left _ hL.le
      apply Real.rpow_le_rpow_of_exponent_le (qone (K := R)).le
      have hn : 1000 * ((d-k) + (d-l)) + d + N ≤ 1000 * d := by omega
      have hr : 1000 * (((d-k:ℕ):ℝ) + ((d-l:ℕ):ℝ)) + d + N ≤ 1000 * (d:ℝ) := by
        exact_mod_cast hn
      simp only [Nat.add_zero, Int.cast_natCast]
      linarith only [hr]
    rw [sum_eq_zero]
    · unfold E
      positivity
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact (hh' (hd ▸ (hS p hp).2.2.2)).elim
  rw [sum_const, card_range, nsmul_eq_mul]
  unfold E
  rw [Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ Fintype.card R), mul_left_comm]
  simpa only [pow_one] using hN₀ N (by omega)

end SX

namespace SX
variable {R : Type} [Field R] [Fintype R] [DecidableEq R] [CharP R 3]
open FqPairing SFAux Polynomial Finset UniqueFactorizationMonoid

def Nice (q : ℕ) (s : Finset R[X]) : Prop :=
  ∀ p ∈ s, p.Monic ∧ Irreducible p ∧ q < p.natDegree

noncomputable def mp (s : Finset R[X]) := ∏ p ∈ s, p

omit [Fintype R] [DecidableEq R] [CharP R 3] in
lemma Nice.monic {q : ℕ} {s : Finset R[X]} (h : Nice q s) : (mp s).Monic :=
  monic_prod_of_monic s id fun p hp => (h p hp).1

omit [Fintype R] [CharP R 3] in
lemma Nice.factors {q : ℕ} {s : Finset R[X]} (h : Nice q s) :
    normalizedFactors (mp s) = s.val := by
  change normalizedFactors (s.prod id) = _
  rw [← prod_val, normalizedFactors_prod_eq _ (fun p hp => (h p hp).2.1)]
  exact (Multiset.map_congr rfl fun p hp => (h p hp).1.normalize_eq_self).trans
    (Multiset.map_id' _)

omit [Fintype R] [DecidableEq R] [CharP R 3] in
lemma Nice.deg {q : ℕ} {s : Finset R[X]} (h : Nice q s) :
    (mp s).natDegree = ∑ p ∈ s, p.natDegree :=
  natDegree_prod_of_monic s id fun p hp => (h p hp).1

omit [Fintype R] [CharP R 3] in
lemma Nice.info {Q : R[X]} {s : Finset R[X]} (h : Nice Q.natDegree s) (hq : Q ≠ 0) :
    (mp s).Monic ∧ Squarefree (mp s) ∧ IsCoprime (mp s) Q ∧
    (mp s).natDegree = ∑ p ∈ s, p.natDegree := by
  refine ⟨h.monic, ?_, ?_, h.deg⟩
  · rw [squarefree_iff_nodup_normalizedFactors h.monic.ne_zero, h.factors]
    exact s.nodup
  refine IsCoprime.prod_left fun p hp => ?_
  obtain ⟨_,hi,hd⟩ := h p hp
  exact hi.coprime_iff_not_dvd.mpr fun hdv => hd.not_ge (natDegree_le_of_dvd hdv hq)

omit [Fintype R] [CharP R 3] in
lemma Nice.inj {q : ℕ} {s t : Finset R[X]} (h : Nice q s) (h' : Nice q t)
    (he : mp s = mp t) : s = t := by
  apply Finset.val_injective
  rw [← h.factors, ← h'.factors, he]

omit [DecidableEq R] [CharP R 3] in
lemma Nice.wt {q : ℕ} {s : Finset R[X]} (h : Nice q s) :
    SFAux.w (mp s) = ∏ p ∈ s, SFAux.w p := by
  simp only [SFAux.w, h.deg, zpow_neg, zpow_natCast, prod_inv_distrib, prod_pow_eq_pow_sum]

omit [Fintype R] [CharP R 3] in
lemma Nice.ev {q : ℕ} {s : Finset R[X]} (h : Nice q s) (v : R[X]) :
    evt (mp s) v = ∏ p ∈ s, evt p v := by
  unfold evt
  by_cases ha : ∀ p ∈ s, p ∣ v
  · have hd : mp s ∣ v := by
      by_cases hv : v = 0
      · rw [hv]; exact dvd_zero _
      rw [dvd_iff_normalizedFactors_le_normalizedFactors h.monic.ne_zero hv, h.factors,
        Multiset.le_iff_subset s.nodup]
      intro p hp
      exact (Polynomial.mem_normalizedFactors_iff hv).mpr
        ⟨(h p hp).2.1, (h p hp).1, ha p hp⟩
    rw [ite_eq_left hd]
    exact (prod_eq_one fun p hp => ite_eq_left (ha p hp)).symm
  push Not at ha
  obtain ⟨p,hp,hv⟩ := ha
  have hd : ¬ mp s ∣ v := fun h' => hv ((dvd_prod_of_mem id hp).trans h')
  rw [ite_eq_right hd]
  exact (prod_eq_zero hp (ite_eq_right hv)).symm

end SX

namespace SX
variable {R : Type} [Field R] [Fintype R] [DecidableEq R] [CharP R 3]
open FqPairing SFAux Finset Polynomial Filter Topology
open scoped Classical

omit [DecidableEq R] [CharP R 3] in
private lemma avg_weighted {ι : Type} (k l : ℕ) (Q W : R[X]) (S : Finset ι)
    (c : ι → ℝ) (F : ι → R[X] → ℝ) :
    avg k l Q W (fun v => ∑ x ∈ S, c x * F x v) =
    ∑ x ∈ S, c x * avg k l Q W (F x) := by
  unfold avg
  rw [sum_comm, sum_div]
  exact sum_congr rfl fun x _ => by rw [← mul_sum, mul_div_assoc]

lemma transfer {ι : Type} (Q : ℕ → R[X]) (hq : ∀ n, Q n ≠ 0) (k l N : ℕ → ℕ) (W : ℕ → R[X])
    (hN : Tendsto N atTop atTop)
    (hk : ∀ᶠ n in atTop, 331*N n ≤ 1000*min (k n) (l n))
    (S : ℕ → Finset ι) (r : ι → Finset R[X]) (c : ℕ → ι → ℝ) (L : ℝ)
    (h : ∀ᶠ n in atTop, Set.InjOn r (S n : Set ι) ∧ ∀ x ∈ S n,
      Nice (Q n).natDegree (r x) ∧ 50 * (∑ p ∈ r x, p.natDegree) ≤ 33*N n ∧ |c n x| ≤ 1)
    (hm : Tendsto (fun n => ∑ x ∈ S n, c n x * ∏ p ∈ r x, SFAux.w p) atTop (𝓝 L)) :
    Tendsto (fun n => avg (k n) (l n) (Q n) (W n)
      (fun v => ∑ x ∈ S n, c n x * ∏ p ∈ r x, evt p v)) atTop (𝓝 L) := by
  apply hm.congr_dist
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N₀, h₀⟩ := err (R := R) (ε/2) (half_pos hε)
  filter_upwards [hN.eventually (eventually_ge_atTop N₀), hk, h] with n hn hkl hs
  obtain ⟨hinj, hnice⟩ := hs
  let f (x : ι) := mp (r x)
  have hf : Set.InjOn f (S n : Set ι) := by
    intro x hx y hy hxy
    exact hinj hx hy ((hnice x hx).1.inj (hnice y hy).1 hxy)
  have hs : ∀ p ∈ (S n).image f,
      p.Monic ∧ Squarefree p ∧ IsCoprime p (Q n) ∧ 50*p.natDegree ≤ 33*N n := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨h1, h2, _⟩ := hnice x hx
    obtain ⟨hm, hsq, hc, hd⟩ := h1.info (hq n)
    exact ⟨hm, hsq, hc, by unfold f; rwa [hd]⟩
  have he := h₀ (N n) (k n) (l n) hn hkl (Q n) (W n) _ hs
  rw [sum_image hf] at he
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, Real.dist_eq,
    avg_weighted _ _ _ _ _ _ (fun x v => ∏ p ∈ r x, evt p v), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans_lt (lt_of_le_of_lt ?_ (he.trans_lt (half_lt_self hε)))
  refine sum_le_sum fun x hx => ?_
  obtain ⟨h1, _, hc⟩ := hnice x hx
  rw [← h1.wt, ← funext h1.ev, ← mul_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hc

end SX


namespace SX
variable {R : Type} [Field R] [Fintype R] [DecidableEq R] [CharP R 3]
open FqPairing SFAux Finset Polynomial Filter Topology UniqueFactorizationMonoid
open scoped Classical

lemma sum_deg {A : Type} [AddCommMonoid A] (J : Finset ℕ) (g : ℕ → A) :
    (∑ p ∈ J.biUnion (pr (R := R)), g p.natDegree) = ∑ d ∈ J, (ir (K := R) d).card • g d := by
  rw [sum_biUnion]
  · refine sum_congr rfl fun d _ => ?_
    have h : Function.Injective (monicPoly (K := R) d) := fun _ _ e => shpoly_inj d (add_left_cancel e)
    unfold pr
    rw [sum_image h.injOn]
    simp only [crtDeg, sum_const]
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨c,_,rfl⟩ := mem_image.mp hp
    obtain ⟨b,_,he⟩ := mem_image.mp hq
    exact hij (by simpa only [crtDeg] using congrArg natDegree he.symm)

lemma bucket_sum (a b : ℕ) (g : ℕ → ℝ) :
    (∑ p ∈ bucket (R := R) a b, g p.natDegree * SFAux.w p) = ∑ d ∈ Ioc a b, g d * wt (K := R) d := by
  unfold bucket SFAux.w wt
  rw [sum_deg (R := R) _ (fun d => g d * (Fintype.card R : ℝ)^(-(d:ℤ)))]
  exact sum_congr rfl fun d _ => by rw [nsmul_eq_mul, mul_left_comm]

lemma prime_total (d : ℕ) (hd : d ≠ 0) :
    d * (ir (K := R) d).card + ∑ i ∈ d.properDivisors, i * (ir (K := R) i).card = (Fintype.card R)^d := by
  let Q : R[X] := X^((Fintype.card R)^d) - X
  have ho := Nat.one_lt_pow hd (Fintype.one_lt_card (α := R))
  have hn : Q ≠ 0 := X_pow_sub_X_ne_zero ho
  have h3 : Nat.card R = Fintype.card R := Nat.card_eq_fintype_card
  have iq {p : R[X]} (hi : Irreducible p) : p.natDegree ∣ d ↔ p ∣ Q := by
    simpa only [h3, Q] using hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := d)
  have eq : d.divisors.biUnion (pr (R := R)) = (normalizedFactors Q).toFinset := by
    ext p
    rw [mem_biUnion, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hn]
    constructor
    · rintro ⟨i, hi, hp⟩
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hp
      refine ⟨crtPrime hc, crtMonic _ _, ?_⟩
      rw [← iq (crtPrime hc), crtDeg]
      exact (Nat.mem_divisors.mp hi).1
    · rintro ⟨hi, hm, hv⟩
      rw [← iq hi] at hv
      have he := ir_repr _ p hm rfl
      refine ⟨_, Nat.mem_divisors.mpr ⟨hv,hd⟩,
        mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, ?_⟩, he.symm⟩⟩
      exact he ▸ hi
  have hz : (Fintype.card R : R) = 0 := by
    obtain ⟨n, _, hq⟩ := FiniteField.card R 3
    apply (CharP.cast_eq_zero_iff R 3 _).mpr
    rw [hq]
    apply dvd_pow_self
    intro he
    exact (Fintype.one_lt_card (α := R)).ne' (by rw [hq, he, pow_zero])
  have hsep : Q.Separable := by
    change IsCoprime Q (derivative Q)
    have hder : derivative Q = -1 := by simp [Q, derivative_X_pow, hz, hd]
    rw [hder]
    exact ⟨0, -1, by ring⟩
  have hnd := (squarefree_iff_nodup_normalizedFactors hn).mp hsep.squarefree
  have h := sum_deg (R := R) d.divisors (fun i => i)
  rw [eq, ← Nat.cons_self_properDivisors hd, sum_cons] at h
  simp only [smul_eq_mul, mul_comm (ir (K := R) _).card] at h
  rw [← h]
  change (((normalizedFactors Q).toFinset.val).map natDegree).sum = _
  rw [Multiset.toFinset_val, hnd.dedup, ← natDegree_multiset_prod _ (zero_notMem_normalizedFactors _),
    prod_normalizedFactors_eq hn, natDegree_normalize]
  exact natDegree_X_pow_sub_X ho

lemma prime_asymp : Tendsto (fun d : ℕ => (d:ℝ) * wt (K := R) d) atTop (𝓝 1) := by
  let k (d : ℕ) := d - (d/2 + 1)
  have hk : Tendsto k atTop atTop := tendsto_atTop.2 fun n => by
    filter_upwards [eventually_ge_atTop (2*n+2)] with d h
    unfold k
    omega
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (Fintype.card R : ℝ)⁻¹)
    (inv_lt_one_of_one_lt₀ (qone (K := R)))).comp hk
  have hu (d : ℕ) (h : d ≠ 0) : d*(ir (K := R) d).card ≤ (Fintype.card R)^d :=
    (Nat.le_add_right _ _).trans_eq (prime_total (R := R) d h)
  have hl : Tendsto (fun d => 1 - ((Fintype.card R : ℝ)⁻¹)^k d) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ne_atTop 0] with d hd
    have hs : d.properDivisors ⊆ range (d/2+1) := by
      intro i hi
      have : 2*i ≤ d := (Nat.le_div_iff_mul_le (Nat.pos_of_mem_properDivisors hi)).mp
        (Nat.one_lt_div_of_mem_properDivisors hi)
      exact mem_range.mpr (by omega)
    have hsum := (sum_le_sum (s := d.properDivisors)
      (fun i hi => hu i (Nat.pos_of_mem_properDivisors hi).ne')).trans
      (sum_le_sum_of_subset hs)
    have hg : (∑ i ∈ range (d/2+1), (Fintype.card R)^i) + 1 ≤ (Fintype.card R)^(d/2+1) := by
      have hq := Fintype.one_lt_card (α := R)
      have hh := geom_sum_mul_add (Fintype.card R - 1) (d/2+1)
      rw [Nat.sub_add_cancel (by omega)] at hh
      exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) 1).trans_eq hh
    have ht := prime_total (R := R) d hd
    have h : (Fintype.card R)^d ≤ d*(ir (K := R) d).card + (Fintype.card R)^(d/2+1) := by omega
    unfold wt k
    rw [inv_pow, pow_sub₀ _ (by positivity) (by omega), mul_inv_rev, inv_inv,
      sub_le_iff_le_add, zpow_neg, zpow_natCast, ← mul_assoc, ← add_mul, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast h
  · filter_upwards [eventually_ne_atTop 0] with d hd
    unfold wt
    rw [zpow_neg, zpow_natCast, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hu d hd

end SX

namespace SX
variable {R : Type} [Field R] [Fintype R] [DecidableEq R] [CharP R 3]
open FqPairing SFAux Finset Polynomial Filter Topology
open scoped Classical

omit [CharP R 3] in
private lemma sym_iter (s : Finset R[X]) (k : ℕ) :
    (∑ u ∈ s.powersetCard k, ∏ p ∈ u, w p) * (∑ p ∈ s, w p) -
      (∑ u ∈ s.powersetCard k, (∏ p ∈ u, w p) * ∑ p ∈ u, w p) =
      (∑ u ∈ s.powersetCard (k+1), ∏ p ∈ u, w p) * ((k:ℝ) + 1) := by
  rw [sum_mul, ← sum_sub_distrib]
  calc
    _ = ∑ u ∈ s.powersetCard k, ∑ p ∈ s \ u, (∏ q ∈ u, w q) * w p := by
      refine sum_congr rfl fun u hu => ?_
      rw [← mul_sub, ← sum_sdiff_eq_sub (mem_powersetCard.mp hu).1, mul_sum]
    _ = ∑ u ∈ s.powersetCard (k+1), ∑ _ ∈ u, ∏ q ∈ u, w q := by
      rw [sum_sigma', sum_sigma']
      refine sum_bij' (fun ⟨u,p⟩ _ => ⟨insert p u,p⟩)
        (fun ⟨u,p⟩ _ => ⟨u.erase p,p⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨u,p⟩ h
        simp only [mem_sigma, mem_powersetCard, Finset.mem_sdiff] at h ⊢
        exact ⟨⟨insert_subset h.2.1 h.1.1, by rw [card_insert_of_notMem h.2.2, h.1.2]⟩,
          mem_insert_self ..⟩
      · rintro ⟨u,p⟩ h
        simp only [mem_sigma, mem_powersetCard, Finset.mem_sdiff] at h ⊢
        exact ⟨⟨(erase_subset p u).trans h.1.1, by rw [card_erase_of_mem h.2, h.1.2,
          Nat.add_sub_cancel]⟩, h.1.1 h.2, notMem_erase _ _⟩
      · rintro ⟨u,p⟩ h
        simp only [mem_sigma, Finset.mem_sdiff] at h
        simp only [erase_insert h.2.2]
      · rintro ⟨u,p⟩ h
        simp only [mem_sigma] at h
        simp only [insert_erase h.2]
      · rintro ⟨u,p⟩ h
        simp only [mem_sigma, Finset.mem_sdiff] at h
        simp only [prod_insert h.2.2, mul_comm]
    _ = _ := by
      rw [sum_mul]
      refine sum_congr rfl fun u hu => ?_
      rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hu).2, Nat.cast_add, Nat.cast_one,
        mul_comm]

omit [CharP R 3] in
lemma limit_sym (s : ℕ → Finset R[X]) (L : ℝ)
    (hs : Tendsto (fun n => ∑ p ∈ s n, SFAux.w p) atTop (𝓝 L))
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p ∈ s n, SFAux.w p ≤ ε) (k : ℕ) :
    Tendsto (fun n => ∑ u ∈ (s n).powersetCard k, ∏ p ∈ u, SFAux.w p)
      atTop (𝓝 (L^k / k.factorial)) := by
  induction k with
  | zero => simpa only [powersetCard_zero, sum_singleton, prod_empty, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
  | succ k ih =>
    have hw (p : R[X]) : 0 ≤ w p := by unfold w; positivity
    have hc : Tendsto (fun n => ∑ u ∈ (s n).powersetCard k,
        (∏ p ∈ u, w p) * ∑ p ∈ u, w p) atTop (𝓝 0) := by
      refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ?_, fun b hb => ?_⟩
      · exact ha.trans_le (sum_nonneg fun u _ => mul_nonneg
          (prod_nonneg fun p _ => hw p) (sum_nonneg fun p _ => hw p))
      · obtain ⟨ε,hε,he⟩ := exists_pos_mul_lt hb (L^k / k.factorial * (k:ℝ))
        rw [mul_assoc] at he
        filter_upwards [ht ε hε, (ih.mul_const (k * ε)).eventually_lt_const he] with n hn h
        refine lt_of_le_of_lt ?_ h
        rw [sum_mul]
        refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun p _ => hw p)
        obtain ⟨hus, huk⟩ := mem_powersetCard.mp hu
        rw [← huk, ← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun p hp => hn p (hus hp)
    have hh := ((ih.mul hs).sub hc).div_const ((k:ℝ)+1)
    simp only [sym_iter, mul_div_cancel_right₀ _ (show (k:ℝ)+1 ≠ 0 by positivity), sub_zero] at hh
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      show L^k * L / (((k:ℝ)+1) * k.factorial) = L^k / k.factorial * L / ((k:ℝ)+1) by
        rw [div_eq_mul_inv, mul_inv_rev]
        ring]
    exact hh

end SX

namespace SX
variable {R : Type} [Field R] [Fintype R] [DecidableEq R] [CharP R 3]
open FqPairing SFAux Finset Polynomial
open scoped Classical

omit [CharP R 3] in
private lemma choices_prod (N : ℕ) (μ : List ℕ) (F : R[X] → ℝ) :
    (∑ f ∈ choices (R := R) N μ, ∏ i, ∏ p ∈ f i, F p) =
    ∏ j ∈ range 36, ∑ s ∈ (bin (R := R) N j).powersetCard (μ.count j), ∏ p ∈ s, F p := by
  rw [← Fin.prod_univ_eq_prod_range]
  exact (prod_univ_sum (fun i : Fin 36 => (bin (R := R) N i.val).powersetCard (μ.count i.val))
    (fun _ s => ∏ p ∈ s, F p)).symm

omit [CharP R 3] in
lemma main_product (N : ℕ) (μ : List ℕ) :
    (∑ f ∈ choices (R := R) N μ, ∏ i, ∏ p ∈ f i, SFAux.w p) =
    ∏ j ∈ range 36, ∑ s ∈ (bin (R := R) N j).powersetCard (μ.count j), ∏ p ∈ s, SFAux.w p :=
  choices_prod N μ SFAux.w

omit [CharP R 3] in
lemma expand (N : ℕ) (v : R[X]) (μ : List ℕ) :
    stats N v μ = ∑ f ∈ choices (R := R) N μ, ∏ i, ∏ p ∈ f i, evt p v := by
  rw [choices_prod N μ (fun p => evt p v), stats]
  refine prod_congr rfl fun j _ => ?_
  have he : ((bin (R := R) N j).filter (· ∣ v)).powersetCard (μ.count j) =
      ((bin (R := R) N j).powersetCard (μ.count j)).filter (fun s => ∀ p ∈ s, p ∣ v) := by
    ext s
    simp only [mem_filter, mem_powersetCard, subset_iff]
    grind
  rw [← card_powersetCard, he, ← sum_boole]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : ∀ p ∈ s, p ∣ v
  · rw [ite_eq_left h]
    exact (prod_eq_one (fun p hp => ite_eq_left (h p hp))).symm
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨p,hp,hn⟩ := h
    exact (prod_eq_zero hp (ite_eq_right hn)).symm

end SX

namespace SX
variable {R : Type} [Field R] [Fintype R] [DecidableEq R] [CharP R 3]
open FqPairing SFAux Finset Polynomial Filter Topology

private lemma cut_top {a t : ℕ} (ha : 0 < a) (ht : 0 < t) :
    Tendsto (fun n : ℕ => a*n/t) atTop atTop := by
  refine tendsto_atTop.mpr fun m => ?_
  filter_upwards [eventually_ge_atTop (m*t)] with n hn
  exact (Nat.le_div_iff_mul_le ht).mpr (hn.trans (Nat.le_mul_of_pos_left n ha))

private lemma cut_ratio (a t : ℕ) (ht : 0 < t) :
    Tendsto (fun n : ℕ => ((a*n/t : ℕ):ℝ)/n) atTop (𝓝 ((a:ℝ)/t)) := by
  have hl := tendsto_const_nhds (x := (a:ℝ)/t) |>.sub tendsto_one_div_atTop_nhds_zero_nat
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h : (a:ℝ)*n < (t:ℝ)*(((a*n/t : ℕ):ℝ)+1) := by
      exact_mod_cast Nat.lt_mul_div_succ (a*n) ht
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (a*n) t

private lemma sum_shift (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Ioc a b, f i =
      (∑ i ∈ range b, f (i+1)) - ∑ i ∈ range a, f (i+1) := by
  rw [show Ioc a b = Ico (a+1) (b+1) by ext; rw [mem_Ioc, mem_Ico]; omega,
    ← sum_Ico_add', sum_Ico_eq_sub _ hab]

private lemma limit_inv (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    Tendsto (fun N : ℕ => ∑ d ∈ Ioc (a*N/2700) (b*N/2700), (d:ℝ)⁻¹)
      atTop (𝓝 (Real.log ((b:ℝ)/a))) := by
  have hb := ha.trans hab
  have ta := cut_top ha (show 0 < 2700 by norm_num)
  have tb := cut_top hb (show 0 < 2700 by norm_num)
  have hl := ((cut_ratio b 2700 (by norm_num)).div (cut_ratio a 2700 (by norm_num))
    (by positivity)).log (by positivity)
  rw [div_div_div_cancel_right₀ (by positivity)] at hl
  have h := ((Real.tendsto_harmonic_sub_log.comp tb).sub
    (Real.tendsto_harmonic_sub_log.comp ta)).add hl
  rw [sub_self, zero_add] at h
  apply h.congr'
  filter_upwards [ta.eventually (eventually_gt_atTop 0), tb.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with n h₁ h₂ hn
  have hu : a*n/2700 ≤ b*n/2700 := Nat.div_le_div_right (Nat.mul_le_mul_right _ hab.le)
  simp only [Function.comp_apply, Pi.div_apply]
  rw [div_div_div_cancel_right₀ (by positivity), Real.log_div (by positivity) (by positivity),
    sum_shift _ hu]
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  ring

omit [DecidableEq R] [CharP R 3] in
lemma limit_band (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (hp : Tendsto (fun d : ℕ => (d:ℝ) * wt (K := R) d) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => ∑ d ∈ Ioc (a*N/2700) (b*N/2700), wt (K := R) d)
      atTop (𝓝 (Real.log ((b:ℝ)/a))) := by
  have ht := limit_inv a b ha hab
  apply ht.congr_dist
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let B := |Real.log ((b:ℝ)/a)| + 1
  have hB : 0 < B := by unfold B; positivity
  have hL : Real.log ((b:ℝ)/a) < B := (le_abs_self _).trans_lt (lt_add_one _)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hp _ (div_pos hε hB))
  filter_upwards [ht.eventually (gt_mem_nhds hL),
    (cut_top ha (show 0 < 2700 by norm_num)).eventually (eventually_ge_atTop m)] with n hn hn'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm, Real.dist_eq, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans_lt
  refine lt_of_le_of_lt ?_ ((mul_lt_mul_of_pos_left hn (div_pos hε hB)).trans_eq
    (div_mul_cancel₀ ε hB.ne'))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd' := (mem_Ioc.mp hd).1
  have hd0 : 0 < d := by omega
  have hdm := hm d (hn'.trans hd'.le)
  rw [Real.dist_eq] at hdm
  rw [show wt (K := R) d - (d:ℝ)⁻¹ = ((d:ℝ)*wt (K := R) d - 1)*(d:ℝ)⁻¹ by field_simp,
    abs_mul,abs_of_pos (by positivity : 0 < (d:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_right hdm.le (by positivity)
lemma cut_cesaro (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 1)) (b : ℕ) (hb : 0 < b) :
    Tendsto (fun N : ℕ => (∑ i ∈ range (N / b), f (i + 1)) / N) atTop (𝓝 (1 / (b : ℝ))) := by
  have ht : Tendsto (fun n : ℕ => n / b) atTop atTop := by
    simpa only [one_mul] using cut_top (show 0 < 1 by decide) hb
  have hr : Tendsto (fun n : ℕ => ((n / b : ℕ) : ℝ) / n) atTop (𝓝 (1 / (b : ℝ))) := by
    simpa only [one_mul, Nat.cast_one] using cut_ratio 1 b hb
  have h := ((hf.comp (tendsto_add_atTop_nat 1)).cesaro.comp ht).mul hr
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  change ((↑(n / b : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (n / b), f (i + 1)) * _ = _
  rw [mul_comm _ (∑ i ∈ range (n / b), f (i + 1)), mul_assoc, ← mul_div_assoc,
    inv_mul_cancel₀ (by positivity), mul_one_div]

omit [DecidableEq R] [CharP R 3] in
lemma limit_tiny (hp : Tendsto (fun d : ℕ => (d:ℝ) * wt (K := R) d) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => ∑ d ∈ Ioc (N / 10 ^ 20) (N / 10), ((d : ℝ) / N) * wt (K := R) d)
      atTop (𝓝 (1 / 10 - 1 / (10 ^ 20 : ℝ))) := by
  let f (d : ℕ) := (d : ℝ) * wt (K := R) d
  have h := (cut_cesaro f hp 10 (by norm_num)).sub (cut_cesaro f hp (10 ^ 20) (by norm_num))
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  apply h.congr
  intro n
  have hl : n / 10 ^ 20 ≤ n / 10 := Nat.div_le_div_left (by norm_num) (by norm_num)
  have hs : (∑ d ∈ Ioc (n / 10 ^ 20) (n / 10), ((d : ℝ) / n) * wt (K := R) d) =
      (∑ d ∈ Ioc (n / 10 ^ 20) (n / 10), f d) / n := by
    rw [sum_div]
    exact sum_congr rfl fun d _ => by unfold f; ring
  rw [hs, sum_shift _ hl, sub_div]

end SX
namespace SX
variable {R : Type} [Field R] [Fintype R] [DecidableEq R] [CharP R 3]
open FqPairing SFAux Finset Polynomial Filter Topology
open scoped Classical

lemma many (μ : List ℕ) : Tendsto (fun N : ℕ =>
    ∑ f ∈ choices (R := R) N μ, ∏ i, ∏ p ∈ f i, SFAux.w p) atTop (𝓝 (TCert.bMu μ)) := by
  simp only [main_product, TCert.bMu]
  refine tendsto_finsetProd (f := fun j N => ∑ s ∈ (bin (R := R) N j).powersetCard (μ.count j),
    ∏ p ∈ s, SFAux.w p) _ (fun j hj => ?_)
  have hj' := mem_range.mp hj
  refine limit_sym (fun N => bin (R := R) N j) (TCert.w j) ?_ ?_ (μ.count j)
  · apply (limit_band (R := R) _ _ (TCert.lo_pos j) (edges j hj').2.1 prime_asymp).congr
    intro N
    simpa only [one_mul, bin] using
      (bucket_sum (R := R) (TCert.loInt j*N/2700) (TCert.hiInt j*N/2700) (fun _ => 1)).symm
  · intro ε hε
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (Fintype.card R : ℝ)⁻¹) (inv_lt_one_of_one_lt₀ (qone (K := R)))
    obtain ⟨m,hm⟩ := eventually_atTop.mp (ht.eventually_le_const hε)
    filter_upwards [eventually_ge_atTop (10*m)] with N hN p hp
    have hd := large hj' hp
    rw [SFAux.w,zpow_neg,zpow_natCast,← inv_pow]
    exact hm _ (by omega)

lemma little : Tendsto (fun N : ℕ =>
    ∑ p ∈ tiny (R := R) N (N / 10 ^ 20), (p.natDegree:ℝ)/N * SFAux.w p) atTop (𝓝 (1 / 10 - 1 / (10 ^ 20 : ℝ))) := by
  apply (limit_tiny (R := R) prime_asymp).congr
  intro N
  exact (bucket_sum (R := R) (N / 10 ^ 20) (N/10) (fun d => (d:ℝ)/N)).symm

end SX


namespace SX
variable {R : Type} [Field R] [Fintype R] [DecidableEq R] [CharP R 3]
open FqPairing SFAux Finset Polynomial
open scoped Classical

omit [Fintype R] [CharP R 3] in
lemma reduced (k l N : ℕ) (Q W : R[X]) (hQ : Q ≠ 0)
    (hn : ∀ x, (U k l Q W x).natDegree = N) (hn' : 3*Q.natDegree < N)
    (x : Vec R k × Vec R l) :
    let g := GCDMonoid.gcd W (Q^3)
    let V := U k l Q W x / g
    V.natDegree = N - g.natDegree ∧ ∀ p : R[X], Irreducible p → Q.natDegree < p.natDegree →
      (p ∣ V ↔ p ∣ U k l Q W x) := by
  intro g V
  have hd : g ∣ Q^3 := GCDMonoid.gcd_dvd_right _ _
  have hg : g ≠ 0 := ne_zero_of_dvd_ne_zero (pow_ne_zero _ hQ) hd
  have hu : g ∣ U k l Q W x :=
    dvd_add (GCDMonoid.gcd_dvd_left _ _) (dvd_mul_of_dvd_left hd _)
  have he : g * V = U k l Q W x := EuclideanDomain.mul_div_cancel' hg hu
  constructor
  · have hv : V ≠ 0 := by
      intro hz
      have h := hn x
      rw [← he, hz, mul_zero, natDegree_zero] at h
      omega
    have h := natDegree_mul hg hv
    rw [he, hn] at h
    omega
  · intro p hp hl
    have hpg : ¬ p ∣ g := fun h =>
      hl.not_ge (natDegree_le_of_dvd (hp.prime.dvd_of_dvd_pow (h.trans hd)) hQ)
    rw [← he, hp.prime.dvd_mul, or_iff_right hpg]

lemma same_score (N q : ℕ) (v u : R[X]) (hq : 10*q ≤ N)
    (he : ∀ p : R[X], Irreducible p → q < p.natDegree → (p ∣ v ↔ p ∣ u)) :
    score N q v = score N q u := by
  have hs : stats N v = stats N u := by
    funext μ
    refine prod_congr rfl fun j hj => ?_
    have hf : (bin (R := R) N j).filter (· ∣ v) = (bin (R := R) N j).filter (· ∣ u) := by
      refine filter_congr fun p hp => he p (mem_bin.mp hp).2.1 ?_
      have := large (mem_range.mp hj) hp
      omega
    rw [hf]
  have ht : sigma N q v = sigma N q u := by
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨_,hi,hl,_⟩ := mem_tiny.mp hp
    simp only [evt, he p hi hl]
  unfold score
  rw [hs, ht]

end SX

namespace SX
variable {R : Type} [Field R] [Fintype R] [DecidableEq R] [CharP R 3]
open FqPairing SFAux Polynomial Finset
open scoped Classical

private lemma histogram (f : ℕ → ℕ) (n : ℕ) :
    ∃ t : List ℕ, (∀ j ∈ t, j < n) ∧ t.Pairwise (· ≤ ·) ∧
      (∀ j < n, t.count j = f j) ∧
      (t.map TCert.loInt).sum = ∑ j ∈ range n, f j * TCert.loInt j := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨t, ht, ho, hc, hs⟩ := ih
    refine ⟨t ++ List.replicate (f n) n, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rcases List.mem_append.mp hj with h | h
      · exact Nat.lt_succ_of_lt (ht j h)
      · exact Nat.lt_succ_of_le (List.mem_replicate.mp h).2.le
    · refine List.pairwise_append.mpr ⟨ho, List.pairwise_replicate.mpr (.inr le_rfl), ?_⟩
      intro i hi j hj
      exact (ht i hi).le.trans (List.mem_replicate.mp hj).2.ge
    · intro j hj
      simp only [List.count_append, List.count_replicate, beq_iff_eq]
      by_cases h : n = j
      · subst j
        rw [ite_eq_left rfl, List.count_eq_zero_of_not_mem (fun hn => (ht n hn).false), zero_add]
      · rw [ite_eq_right h, add_zero, hc _ (by omega)]
    · rw [List.map_append, List.sum_append, hs, List.map_replicate, List.sum_replicate,
        smul_eq_mul, sum_range_succ]

omit [Fintype R] [CharP R 3] in
private lemma sum_degrees (v : R[X]) (hv : v ≠ 0) (S : Finset R[X])
    (hS : ∀ p ∈ S, p.Monic ∧ Irreducible p ∧ p ∣ v) :
    (∑ p ∈ S, p.natDegree) ≤ v.natDegree := by
  have hd : (∏ p ∈ S, p) ∣ v := by
    refine Finset.prod_dvd_of_coprime ?_ (fun p hp => (hS p hp).2.2)
    intro p hp r hr hpr
    obtain ⟨hm, hi, _⟩ := hS p hp
    obtain ⟨hm', hi', _⟩ := hS r hr
    refine hi.coprime_iff_not_dvd.mpr fun h => hpr ?_
    have hh := hi.associated_of_dvd hi' h
    exact hm.normalize_eq_self.symm.trans
      ((normalize_eq_normalize_iff.mpr (dvd_dvd_iff_associated.mpr hh)).trans hm'.normalize_eq_self)
  rw [← natDegree_prod S (fun p => p) (fun p hp => (hS p hp).1.ne_zero)]
  exact natDegree_le_of_dvd hd hv

private noncomputable def bigFactors (N : ℕ) (v : R[X]) (j : ℕ) :=
  (bin (R := R) N j).filter (· ∣ v)

private lemma factor_limit (N q : ℕ) (v : R[X]) (hv : v.natDegree = N) (hv0 : v ≠ 0) :
    (∑ j ∈ range 36, (bigFactors N v j).card * TCert.loInt j) * N +
      2700 * (∑ p ∈ (tiny (R := R) N q).filter (· ∣ v), p.natDegree) ≤ 2700 * N := by
  let T := (tiny (R := R) N q).filter (· ∣ v)
  let L := (range 36).biUnion (bigFactors N v)
  have hs : ∀ p ∈ L ∪ T, p.Monic ∧ Irreducible p ∧ p ∣ v := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · obtain ⟨j, _, hj⟩ := mem_biUnion.mp h
      obtain ⟨hb, hd⟩ := mem_filter.mp hj
      exact ⟨(mem_bin.mp hb).1, (mem_bin.mp hb).2.1, hd⟩
    · obtain ⟨ht, hd⟩ := mem_filter.mp h
      exact ⟨(mem_tiny.mp ht).1, (mem_tiny.mp ht).2.1, hd⟩
  have hdis : Disjoint L T := by
    refine disjoint_left.mpr fun p hl ht => ?_
    obtain ⟨j, hj, hp⟩ := mem_biUnion.mp hl
    exact (large (mem_range.mp hj) (mem_filter.mp hp).1).not_ge
      (mem_tiny.mp (mem_filter.mp ht).1).2.2.2
  have hdeg := sum_degrees v hv0 (L ∪ T) hs
  rw [sum_union hdis, hv] at hdeg
  have hpair : (↑(range 36) : Set ℕ).PairwiseDisjoint (bigFactors N v) := by
    intro i hi j hj hij
    exact disjoint_left.mpr fun p hp hp' => hij
      (bin_unique (mem_range.mp hi) (mem_range.mp hj) (mem_filter.mp hp).1 (mem_filter.mp hp').1)
  have hm : (∑ j ∈ range 36, (bigFactors N v j).card * TCert.loInt j) * N ≤
      2700 * (∑ p ∈ L, p.natDegree) := by
    rw [sum_mul, sum_biUnion hpair, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_assoc, ← smul_eq_mul, ← sum_const, mul_sum]
    exact sum_le_sum fun p hp => (mem_bin.mp (mem_filter.mp hp).1).2.2.1.le
  exact (Nat.add_le_add_right hm _).trans
    (by rw [← Nat.left_distrib]; exact Nat.mul_le_mul_left _ hdeg)

omit [CharP R 3] in
private lemma sigma_formula (N q : ℕ) (v : R[X]) : sigma N q v =
    ((∑ p ∈ (tiny (R := R) N q).filter (· ∣ v), p.natDegree : ℕ) : ℝ) / N := by
  rw [sigma, Nat.cast_sum, sum_div, sum_filter]
  simp only [evt, mul_ite, mul_one, mul_zero]

private lemma sigma_limits (N q : ℕ) (v : R[X]) (hN : 0 < N) (hv : v.natDegree = N)
    (hv0 : v ≠ 0) (t : List ℕ)
    (hs : (t.map TCert.loInt).sum = ∑ j ∈ range 36, (bigFactors N v j).card * TCert.loInt j) :
    (t.map TCert.loInt).sum ≤ 2700 ∧ 0 ≤ sigma N q v ∧
      sigma N q v ≤ 1 - ((t.map TCert.loInt).sum : ℝ) / 2700 := by
  let z := ∑ p ∈ (tiny (R := R) N q).filter (· ∣ v), p.natDegree
  have hlim := factor_limit N q v hv hv0
  rw [← hs] at hlim
  rw [sigma_formula]
  refine ⟨Nat.le_of_mul_le_mul_right (le_trans (Nat.le_add_right _ _) hlim) hN, by positivity, ?_⟩
  have hcast : ((t.map TCert.loInt).sum : ℝ) * N + 2700 * z ≤ 2700 * (N : ℝ) := by
    exact_mod_cast hlim
  rw [div_le_iff₀ (by positivity : (0:ℝ) < N)]
  change (z : ℝ) ≤ _
  linarith only [hcast]

private lemma table_event (N : ℕ) (v : R[X]) (hv : v.natDegree = N) (hv0 : v ≠ 0)
    (t : List ℕ) (ht : ∀ j ∈ t, j < 36)
    (hc : ∀ j < 36, t.count j = (bigFactors N v j).card)
    (h : t ≠ [] ∧ ∀ j ∈ t, j < 9) : event N v := by
  have hm (j : ℕ) (hj : j < 36) : j ∈ t ↔ (bigFactors N v j).Nonempty := by
    rw [← List.count_pos_iff, hc _ hj, card_pos]
  constructor
  · obtain ⟨j, hj⟩ := t.exists_mem_of_ne_nil h.1
    obtain ⟨p, hp⟩ := (hm j (ht j hj)).mp hj
    obtain ⟨hb, hd⟩ := mem_filter.mp hp
    refine ⟨p, (mem_bin.mp hb).1, (mem_bin.mp hb).2.1, hd, ?_⟩
    have hgt : (N : ℝ) < 10 * p.natDegree := by exact_mod_cast large (ht j hj) hb
    linarith
  · intro p hp hi hd
    by_cases hl : N < 10 * p.natDegree
    · obtain ⟨j, hj, hb⟩ := bin_exists hp hi hl ((natDegree_le_of_dvd hd hv0).trans_eq hv)
      have he := (edges j hj).2.2.2.mpr
        (h.2 j ((hm j hj).mpr ⟨p, mem_filter.mpr ⟨hb, hd⟩⟩))
      have hu := (mem_bin.mp hb).2.2.2.trans (Nat.mul_le_mul_right N he)
      have ht' : 2700 * (p.natDegree : ℝ) ≤ 891 * (N : ℝ) := by exact_mod_cast hu
      linarith
    · have hle : 10 * (p.natDegree : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_not_gt hl
      linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

omit [CharP R 3] in
private lemma table_score (N q : ℕ) (v : R[X]) (t : List ℕ)
    (hc : ∀ j < 36, t.count j = (bigFactors N v j).card) :
    score N q v = TCert.phi t (sigma N q v) := by
  have hs (μ : List ℕ) : stats N v μ = (TCert.cMu t μ : ℝ) := by
    rw [stats, TCert.cMu, Nat.cast_prod]
    refine prod_congr rfl fun j hj => ?_
    rw [hc _ (mem_range.mp hj)]
    rfl
  simp only [score, TCert.phi, hs]

lemma pointwise (N q : ℕ) (v : R[X]) (hN : 0 < N) (hv : v.natDegree=N)
    (hp : ∀ (t : List ℕ), (∀ j ∈ t, j < 36) → t.Pairwise (· ≤ ·) →
      (t.map TCert.loInt).sum ≤ 2700 → ∀ (σ : ℝ), 0 ≤ σ →
      σ ≤ 1 - ((t.map TCert.loInt).sum : ℝ) / 2700 →
      TCert.phi t σ ≤ (if t ≠ [] ∧ ∀ j ∈ t, j < 9 then (1 : ℝ) else 0) - 1 / 100000) :
    score N q v ≤ (if event N v then (1:ℝ) else 0) := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hv
    omega
  obtain ⟨t, ht, ho, hc, hs⟩ := histogram (fun j => (bigFactors N v j).card) 36
  obtain ⟨hts, hz, hu⟩ := sigma_limits N q v hN hv hv0 t hs
  rw [table_score N q v t hc]
  refine (hp t ht ho hts (sigma N q v) hz hu).trans ?_
  split
  next h => rw [ite_eq_left (table_event N v hv hv0 t ht hc h)]; norm_num
  next => split <;> norm_num

end SX


namespace SX
open TCert

def zblock (j : ℕ) : Bool :=
  (List.range (2700 / loInt j)).all (fun m =>
    sweep j ((m+1)*loInt j) ((m+1)*hiInt j) (if j<9 then 0 else m+1)
      (scaleRows j (m+1) (start (j+1) a0))
      [])

def zband (a k : ℕ) : Bool := (List.range k).all (fun i => zblock (a+i))

lemma zband_ok {a k j : ℕ} (hb : zband a k = true) (h : a ≤ j ∧ j < a+k) :
    zblock j = true := by
  have hh := List.all_eq_true.mp hb (j-a) (List.mem_range.mpr (by omega))
  change zblock (a+(j-a)) = true at hh
  rwa [show a + (j - a) = j by omega] at hh

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checkZBand0 : zband 0 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checkZBand6 : zband 6 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checkZBand8 : zband 8 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checkZBand10 : zband 10 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checkZBand12 : zband 12 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checkZBand15 : zband 15 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checkZBand19 : zband 19 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checkZBand25 : zband 25 11 = true := by decide +kernel

lemma all_zblocks (j : ℕ) (hj : j < 36) : zblock j = true := by
  by_cases h6 : j < 6
  · exact zband_ok checkZBand0 (by omega)
  by_cases h8 : j < 8
  · exact zband_ok checkZBand6 (by omega)
  by_cases h10 : j < 10
  · exact zband_ok checkZBand8 (by omega)
  by_cases h12 : j < 12
  · exact zband_ok checkZBand10 (by omega)
  by_cases h15 : j < 15
  · exact zband_ok checkZBand12 (by omega)
  by_cases h19 : j < 19
  · exact zband_ok checkZBand15 (by omega)
  by_cases h25 : j < 25
  · exact zband_ok checkZBand19 (by omega)
  by_cases h36 : j < 36
  · exact zband_ok checkZBand25 (by omega)
  omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem zzero : sweep 0 0 0 0 (start 0 a0) [] = true := by decide +kernel

lemma zrun (j : ℕ) (hj : j ≤ 36) :
    sweep j 0 0 0 (start j a0) [] = true := by
  induction j with
  | zero => exact zzero
  | succ j ih =>
    rw [sweep, List.all_eq_true]
    intro m hm
    rw [List.mem_range, Nat.lt_succ_iff, Nat.sub_zero] at hm
    cases m with
    | zero =>
      have hh := ih (by omega)
      rw [start_succ j hj a0] at hh
      simpa only [Nat.zero_mul, Nat.zero_add, ite_self, scaleRows] using hh
    | succ m =>
      have hh := (List.all_eq_true.mp (all_zblocks j hj)) m (List.mem_range.mpr (by omega))
      simp only [Nat.zero_add]
      exact hh

lemma zjoin (l u b : ℕ) (p q : ℤ) (hz : endpoint l u b p 0 = true)
    (h : endpoint l u b p q = true) : endpoint l 2700 b p q = true := by
  simp only [endpoint, Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨by simpa only [Nat.sub_self,Nat.cast_zero,mul_zero,zero_mul] using hz.1,h.2⟩

lemma point : ∀ (t : List ℕ), (∀ j ∈ t, j < 36) → t.Pairwise (· ≤ ·) →
    (t.map loInt).sum ≤ 2700 → ∀ (σ : ℝ), 0 ≤ σ →
    σ ≤ 1 - ((t.map loInt).sum : ℝ) / 2700 →
    phi t σ ≤ (if t ≠ [] ∧ ∀ j ∈ t, j < 9 then (1 : ℝ) else 0) - 1 / 100000 := by
  intro t ht _ hlo σ h1 h2
  have hl : 0 + weight t loInt 36 ≤ 2700 := by rw [zero_add,wt_map t loInt 36 ht]; exact hlo
  have he := sweep_sound t 36 0 0 0 a0 a1 hl (running 36 le_rfl)
  have hz := sweep_sound t 36 0 0 0 a0 [] hl (zrun 36 le_rfl)
  have h := zjoin _ _ _ _ _ hz he
  rw [zero_add,zero_add,wt_map t loInt 36 ht,wt_map t big 36 ht] at h
  have hh := linear _ _ _ _ _ h hlo σ (by norm_num; exact h1) h2
  simp only [lo_nonempty,big_zero] at hh
  unfold phi
  rw [a0_eq,a1_eq,cast_cost,cast_cost]
  exact hh
end SX
namespace SX
open TCert

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma small_upper : qs qu ql a1 ≤ 1000000 := by decide +kernel

lemma lower_moving_aux (x y : ℝ) (hu : y ≤ 1000000)
    (hm : 769 / 1000000 < x + 1 / 10 * y) :
    7 / 10000 < x + (1 / 10 - 1 / (10 ^ 20 : ℝ)) * y := by
  linarith

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma lower_moving :
    (7 : ℝ) / 10000 < rs a0 + (1 / 10 - 1 / (10 ^ 20 : ℝ)) * rs a1 := by
  have hu := (qs_bounds log_goal a1).2.trans ((Rat.cast_le (K := ℝ)).mpr small_upper)
  rw [Rat.cast_ofNat] at hu
  have hm := (main_goal log_goal).1
  unfold mainTerm at hm
  rw [a0_eq, a1_eq] at hm
  exact lower_moving_aux _ _ hu hm
end SX

namespace SX
variable {R : Type} [Field R] [Fintype R] [DecidableEq R] [CharP R 3]
open FqPairing SFAux Finset Polynomial Filter Topology
open scoped Classical

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma cert_zero : ∀ p ∈ TCert.a0, (∀ j ∈ p.1, j < 36) ∧
    (p.1.map TCert.hiInt).sum ≤ 1782 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma cert_one : ∀ p ∈ TCert.a1, (∀ j ∈ p.1, j < 36) ∧
    (p.1.map TCert.hiInt).sum ≤ 1512 := by decide +kernel

omit [DecidableEq R] [CharP R 3] in
private lemma avg_plus (k l : ℕ) (Q W : R[X]) (f g : R[X] → ℝ) :
    avg k l Q W (fun v => f v + g v) = avg k l Q W f + avg k l Q W g := by
  rw [avg, sum_add_distrib, add_div]
  rfl

omit [DecidableEq R] [CharP R 3] in
private lemma avg_cons (k l : ℕ) (Q W : R[X]) (u : R[X] → ℝ) (c : ℝ) (f g : R[X] → ℝ) :
    avg k l Q W (fun v => u v * (c * f v + g v)) =
      c * avg k l Q W (fun v => u v * f v) + avg k l Q W (fun v => u v * g v) := by
  simp only [avg, mul_add, mul_left_comm (u _) c, sum_add_distrib, ← mul_sum, add_div, mul_div_assoc]

omit [CharP R 3] in
private lemma linear_limit (k l N : ℕ → ℕ) (Q : ℕ → R[X]) (W : ℕ → R[X]) (A : TCert.Rows)
    (u : ℕ → R[X] → ℝ) (z : ℝ) (h : ∀ p ∈ A, Tendsto (fun n =>
      avg (k n) (l n) (Q n) (W n) (fun v => u n v * stats (N n) v p.1))
      atTop (𝓝 (z * TCert.bMu p.1))) :
    Tendsto (fun n => avg (k n) (l n) (Q n) (W n) (fun v => u n v *
      (A.map (fun p => ((p.2:ℝ) / 1000000) * stats (N n) v p.1)).sum))
      atTop (𝓝 (z * TCert.rs A)) := by
  induction A with
  | nil =>
    simp only [TCert.rs, List.map_nil, List.sum_nil, mul_zero, avg, Finset.sum_const_zero, zero_div]
    exact tendsto_const_nhds
  | cons p A ih =>
    have hp := h p List.mem_cons_self
    have hr := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.sum_cons, avg_cons]
    rw [show TCert.rs (p::A) = ((p.2:ℝ)/1000000) * TCert.bMu p.1 + TCert.rs A by
      rw [TCert.rs, List.map_cons, List.sum_cons]; rfl, mul_add, mul_left_comm z]
    exact (hp.const_mul _).add hr

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
omit [CharP R 3] in
lemma total (k l N : ℕ → ℕ) (Q : ℕ → R[X]) (W : ℕ → R[X])
    (h0 : ∀ μ : List ℕ, (∀ j ∈ μ, j < 36) → (μ.map TCert.hiInt).sum ≤ 1782 →
      Tendsto (fun n => avg (k n) (l n) (Q n) (W n) (fun v => stats (N n) v μ))
        atTop (𝓝 (TCert.bMu μ)))
    (h1 : ∀ μ : List ℕ, (∀ j ∈ μ, j < 36) → (μ.map TCert.hiInt).sum ≤ 1512 →
      Tendsto (fun n => avg (k n) (l n) (Q n) (W n)
        (fun v => sigma (N n) (N n / 10 ^ 20) v * stats (N n) v μ))
        atTop (𝓝 ((1 / 10 - 1 / (10 ^ 20 : ℝ)) * TCert.bMu μ))) :
    ∀ᶠ n in atTop, 7/10000 ≤ avg (k n) (l n) (Q n) (W n) (score (N n) (N n / 10 ^ 20)) := by
  have hl : Tendsto (fun n => avg (k n) (l n) (Q n) (W n) (score (N n) (N n / 10 ^ 20)))
      atTop (𝓝 (TCert.rs TCert.a0 + (1 / 10 - 1 / (10 ^ 20 : ℝ)) * TCert.rs TCert.a1)) := by
    have ha := linear_limit k l N Q W TCert.a0 (fun _ _ => 1) 1 (by
      intro p hp
      simp only [one_mul]
      exact h0 p.1 (cert_zero p hp).1 (cert_zero p hp).2)
    have hb := linear_limit k l N Q W TCert.a1 (fun n => sigma (N n) (N n / 10 ^ 20)) ((1 / 10 - 1 / (10 ^ 20 : ℝ)))
      (fun p hp => h1 p.1 (cert_one p hp).1 (cert_one p hp).2)
    simp only [one_mul] at ha
    unfold score
    simp only [TCert.a0_eq, TCert.a1_eq, avg_plus]
    exact ha.add hb
  exact hl.eventually_const_le lower_moving

end SX

namespace SX
variable {R : Type} [Field R] [Fintype R] [DecidableEq R] [CharP R 3]
open FqPairing SFAux Finset Polynomial Filter Topology
open scoped Classical

lemma bag_eq (N : ℕ) (μ : List ℕ) (g : R[X] → ℝ) :
    (∑ f ∈ choices (R := R) N μ, (1:ℝ) * ∏ p ∈ bag f, g p) =
      ∑ f ∈ choices (R := R) N μ, ∏ i, ∏ p ∈ f i, g p := by
  exact sum_congr rfl fun f hf => by rw [one_mul,bag,prod_biUnion (split_bag hf)]

lemma bag1_eq (N q : ℕ) (μ : List ℕ) (g : R[X] → ℝ) :
    (∑ z ∈ tiny (R := R) N q ×ˢ choices (R := R) N μ, ((z.1.natDegree:ℝ)/N) * ∏ p ∈ bag1 z, g p) =
      (∑ p ∈ tiny (R := R) N q, ((p.natDegree:ℝ)/N) * g p) *
      (∑ f ∈ choices (R := R) N μ, ∏ i, ∏ p ∈ f i, g p) := by
  rw [sum_product, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum]
  exact sum_congr rfl fun f hf => by
    change _ * (∏ x ∈ insert p (bag f), g x) = _
    rw [prod_insert (bag_not hf hp),bag,prod_biUnion (split_bag hf),mul_assoc]

lemma bag_nice {N q : ℕ} {μ : List ℕ} {f : (Pick R)} (hf : f ∈ choices (R := R) N μ) (hq : 10*q ≤ N) :
    Nice q (bag f) := by
  intro p hp
  obtain ⟨hm,hi,h⟩ := bag_info hf hp
  exact ⟨hm,hi,by omega⟩


theorem smooth_moving (k l N : ℕ → ℕ) (Q W : ℕ → R[X]) (hq : ∀ n, Q n ≠ 0)
    (hdeg : ∀ n, (Q n).natDegree ≤ N n / 10 ^ 20)
    (hn : Tendsto N atTop atTop) (hk : ∀ᶠ n in atTop, 331*N n ≤ 1000*min (k n) (l n)) :
    ∀ᶠ n in atTop, 7/10000 ≤ avg (k n) (l n) (Q n) (W n) (score (N n) (N n / 10 ^ 20)) := by
  have hsize (n : ℕ) : 10 * (Q n).natDegree ≤ N n := by have := hdeg n; omega
  apply total k l N Q W
  · intro μ hm ht
    have h := transfer Q hq k l N W hn hk (fun n => choices (R := R) (N n) μ)
      bag (fun _ _ => 1) (TCert.bMu μ)
    simp only [bag_eq, ← expand] at h
    apply h _ ((many (R := R) μ).comp hn)
    filter_upwards with n
    have hN := hsize n
    refine ⟨bag_inj _ _,fun f hf => ⟨bag_nice hf hN,?_,by norm_num⟩⟩
    have := (bag_degree hf hm).trans (Nat.mul_le_mul_right (N n) ht)
    omega
  · intro μ hm ht
    have h := transfer Q hq k l N W hn hk (fun n => tiny (R := R) (N n) (N n / 10 ^ 20) ×ˢ choices (R := R) (N n) μ)
      bag1 (fun n z => (z.1.natDegree:ℝ)/N n) ((1 / 10 - 1 / (10 ^ 20 : ℝ)) * TCert.bMu μ)
    simp only [bag1_eq, ← expand] at h
    refine h ?_ (((little (R := R)).mul (many (R := R) μ)).comp hn)
    filter_upwards with n
    have hN := hsize n
    refine ⟨bag1_inj _ _ _,?_⟩
    rintro ⟨p,f⟩ hpf
    obtain ⟨hp,hf⟩ := mem_product.mp hpf
    obtain ⟨hp1,hp2,hp3,hp4⟩ := mem_tiny.mp hp
    have hp5 : 10*p.natDegree ≤ N n := hp4
    refine ⟨?_,?_,?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · exact ⟨hp1,hp2,(hdeg n).trans_lt hp3⟩
      · exact bag_nice hf hN _ hu
    · change 50 * (∑ x ∈ insert p (bag f), x.natDegree) ≤ _
      rw [sum_insert (bag_not hf hp)]
      have := (bag_degree hf hm).trans (Nat.mul_le_mul_right (N n) ht)
      omega
    · change |(p.natDegree:ℝ)/N n| ≤ 1
      rw [abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by exact_mod_cast (by omega : p.natDegree ≤ N n)) (by positivity)

end SX

namespace SX
open FqPairing SFAux Finset Polynomial Filter Topology
open scoped Classical

theorem uniform_smooth (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3] :
    ∃ M : ℕ, ∀ (D k l : ℕ) (Q W : K[X]), M ≤ D → 331 * D ≤ 1000 * min k l →
      Q ≠ 0 → Q.natDegree ≤ D / 10 ^ 20 →
      7 / 10000 ≤ avg k l Q W (score D (D / 10 ^ 20)) := by
  by_contra! h
  choose D k l Q W hd hk hq hdeg hbad using h
  have hD : Tendsto D atTop atTop := tendsto_atTop.2 fun n => by
    filter_upwards [eventually_ge_atTop n] with i hi using hi.trans (hd i)
  obtain ⟨i, hi⟩ := (smooth_moving k l D Q W hq hdeg hD (Eventually.of_forall hk)).exists
  exact (hbad i).not_ge hi

set_option maxHeartbeats 1500000 in
theorem first (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3] :
  let q : ℕ := Fintype.card K;
  let poly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicPoly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => Polynomial.X ^ k + poly k c;
  let QstarOf : ℕ → Polynomial K := fun C =>
    (Finset.range (C + 1)).lcm (fun d =>
      (Finset.univ : Finset (Fin d → K)).lcm (fun c => (monicPoly d c) ^ 3));
  ∀ (K_gap : ℕ), ∃ (n₀ : ℕ),
    ∀ (C n r : ℕ), 1 ≤ C → n₀ ≤ n →
      (r = n / 10 ^ 42 ∨ r = n / 10 ^ 42 + 1) → ¬(3 ∣ n + r) →
      ∀ (k₁ k₂ : ℕ) (S U₀ : Polynomial K),
        S.Monic → QstarOf C ∣ S → 10 ^ 48 * S.natDegree ≤ 2 * n →
        (2 * (n + r)) / 3 ≤ k₁ + k₂ + 2 * S.natDegree + K_gap →
        k₁ ≤ k₂ + K_gap → k₂ ≤ k₁ + K_gap →
        U₀ ≠ 0 → U₀.natDegree ≤ n + r - 1 + 3 * S.natDegree →
        (∀ i : ℕ, i % 3 = 2 → U₀.coeff i = 0) →
        3 * S.natDegree + 3 * max k₁ k₂ ≤ U₀.natDegree →
        let N_box : ℕ := U₀.natDegree;
        (let g₀ : Polynomial K := GCDMonoid.gcd U₀ (S ^ 3);
         let N' : ℕ := N_box - g₀.natDegree;
         (((@Finset.filter ((Fin k₁ → K) × (Fin k₂ → K))
             (fun xy =>
               let U := U₀ + S ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3);
               let Utilde := U / g₀;
               (∃ p : Polynomial K, p.Monic ∧ Irreducible p ∧ p ∣ Utilde ∧
                 (1 : ℝ) / 10 * (N' : ℝ) < (p.natDegree : ℝ)) ∧
               (∀ p : Polynomial K, p.Monic → Irreducible p → p ∣ Utilde →
                 (p.natDegree : ℝ) ≤ (33 : ℝ) / 100 * (N' : ℝ)))
             (Classical.decPred _) Finset.univ).card : ℝ) / ((q : ℝ) ^ (k₁ + k₂))
           ≥ (7 / 10000 : ℝ))) := by
  intro q poly' monicPoly' QstarOf gap
  obtain ⟨M, hM⟩ := uniform_smooth K
  refine ⟨2 * M + 1000 * (gap + 1), ?_⟩
  intro C n r _ hn _ _ k l Q W hQ _ hs hc hk hl _ hhi _ hlo N g D
  have hq := hQ.ne_zero
  have hg : g.natDegree ≤ 3 * Q.natDegree := by
    rw [← natDegree_pow]
    exact natDegree_le_of_dvd (GCDMonoid.gcd_dvd_right _ _) (pow_ne_zero _ hq)
  have hD : D = W.natDegree - g.natDegree := rfl
  have hsize : Q.natDegree ≤ D / 10 ^ 20 := by omega
  have hcut : 10 * (D / 10 ^ 20) ≤ D := by omega
  have hpos : 0 < D := by omega
  have havg := hM D k l Q W (by omega) (by omega) hq hsize
  have hu := SS2.degU k l Q W hlo
  let V (x : Vec K k × Vec K l) := U k l Q W x / g
  change 7 / 10000 ≤ ((univ.filter fun x => event D (V x)).card : ℝ) / den (K := K) k l
  rw [← sum_boole]
  refine havg.trans (div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by unfold den; positivity))
  obtain ⟨hv, he⟩ := reduced k l W.natDegree Q W hq hu (by omega) x
  have ht := same_score D (D / 10 ^ 20) (V x) (U k l Q W x) hcut
    (fun p hp hd => he p hp (hsize.trans_lt hd))
  rw [← ht]
  exact pointwise D _ (V x) hpos hv point

end SX


set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem Conjectures.TwinPrimes.FqChar3ConicSelbergBadRow1AndSmoothnessV2 : ((
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3],
  let q : ℕ := Fintype.card K;
  let poly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicPoly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => Polynomial.X ^ k + poly k c;
  let QstarOf : ℕ → Polynomial K := fun C =>
    (Finset.range (C + 1)).lcm (fun d =>
      (Finset.univ : Finset (Fin d → K)).lcm (fun c => (monicPoly d c) ^ 3));
  ∀ (K_gap : ℕ), ∃ (n₀ : ℕ),
    ∀ (C n r : ℕ), 1 ≤ C → n₀ ≤ n →
      (r = n / 10 ^ 42 ∨ r = n / 10 ^ 42 + 1) → ¬(3 ∣ n + r) →
      ∀ (k₁ k₂ : ℕ) (S U₀ : Polynomial K),
        S.Monic → QstarOf C ∣ S → 10 ^ 48 * S.natDegree ≤ 2 * n →
        (2 * (n + r)) / 3 ≤ k₁ + k₂ + 2 * S.natDegree + K_gap →
        k₁ ≤ k₂ + K_gap → k₂ ≤ k₁ + K_gap →
        U₀ ≠ 0 → U₀.natDegree ≤ n + r - 1 + 3 * S.natDegree →
        (∀ i : ℕ, i % 3 = 2 → U₀.coeff i = 0) →
        3 * S.natDegree + 3 * max k₁ k₂ ≤ U₀.natDegree →
        let N_box : ℕ := U₀.natDegree;
        (let g₀ : Polynomial K := GCDMonoid.gcd U₀ (S ^ 3);
         let N' : ℕ := N_box - g₀.natDegree;
         (((@Finset.filter ((Fin k₁ → K) × (Fin k₂ → K))
             (fun xy =>
               let U := U₀ + S ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3);
               let Utilde := U / g₀;
               (∃ p : Polynomial K, p.Monic ∧ Irreducible p ∧ p ∣ Utilde ∧
                 (1 : ℝ) / 10 * (N' : ℝ) < (p.natDegree : ℝ)) ∧
               (∀ p : Polynomial K, p.Monic → Irreducible p → p ∣ Utilde →
                 (p.natDegree : ℝ) ≤ (33 : ℝ) / 100 * (N' : ℝ)))
             (Classical.decPred _) Finset.univ).card : ℝ) / ((q : ℝ) ^ (k₁ + k₂))
           ≥ (7 / 10000 : ℝ))) ∧
        (let delta : ℝ := (1 : ℝ) / ((10 ^ 40 : ℕ) : ℝ);
         let H : ℕ := n / 10 ^ 42;
         let a : ℕ := n / 3 - 5 * H;
         let b : ℝ := (2 * a : ℝ) - (H : ℝ);
         let p₁ : ℝ :=
           ∑ d ∈ Finset.range (N_box + 1),
             if (1 / 3 - 2 * delta) * (n : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (1 / 3 - delta) * (n : ℝ) then
               (((@Finset.filter (Fin d → K)
                 (fun c => Irreducible (monicPoly d c)) (Classical.decPred _) Finset.univ).card : ℝ) *
                 (q : ℝ) ^ (-(d : ℤ)))
             else 0;
         let f₁ : Polynomial K → ℝ := fun V =>
           (1 / p₁) * ∑ d ∈ Finset.range (N_box + 1),
             if (1 / 3 - 2 * delta) * (n : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (1 / 3 - delta) * (n : ℝ) then
               ((@Finset.filter (Fin d → K)
                 (fun c => Irreducible (monicPoly d c) ∧ monicPoly d c ∣ V)
                 (Classical.decPred _) Finset.univ).card : ℝ)
             else 0;
         let repDeg : Polynomial K → ℕ := fun V =>
           ∑ d ∈ Finset.range (N_box + 1),
             d * (@Finset.filter (Fin d → K)
               (fun c => Irreducible (monicPoly d c) ∧ (monicPoly d c) ^ 2 ∣ V)
               (Classical.decPred _) Finset.univ).card;
         let bigSimpleDeg : Polynomial K → ℕ := fun V =>
           ∑ d ∈ Finset.range (N_box + 1),
             if a < d then
               d * (@Finset.filter (Fin d → K)
                 (fun c => Irreducible (monicPoly d c) ∧ monicPoly d c ∣ V ∧ ¬((monicPoly d c) ^ 2 ∣ V))
                 (Classical.decPred _) Finset.univ).card
             else 0;
         ((∑ xy : (Fin k₁ → K) × (Fin k₂ → K),
             let V := U₀ + S ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3);
             if repDeg V ≤ H ∧ b < (bigSimpleDeg V : ℝ) then f₁ V else 0) /
             ((q : ℝ) ^ (k₁ + k₂)))
           < (7 / 40000 : ℝ))
)) := by
  intro K _ _ _ _ q poly monicPoly QstarOf gap
  obtain ⟨m, hm⟩ := SX.first K gap
  obtain ⟨u, hu⟩ := SS2.second K gap
  refine ⟨max m u, ?_⟩
  intro C n r hC hn hr hd k l Q W hQ hdiv hs hc hk hl hw hhi ho hlo
  exact ⟨hm C n r hC (le_of_max_le_left hn) hr hd k l Q W hQ hdiv hs hc hk hl hw hhi ho hlo,
    hu C n r hC (le_of_max_le_right hn) hr hd k l Q W hQ hdiv hs hc hk hl hw hhi ho hlo⟩

