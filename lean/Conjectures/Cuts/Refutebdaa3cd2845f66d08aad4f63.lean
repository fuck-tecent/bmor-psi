import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

open Finset GoldbachDensityCircle GoldbachDensityTransfer GoldbachDensity ArithmeticFunction Filter
open scoped Topology
noncomputable section
namespace SaddleTest

open AddCircle MeasureTheory
private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def GRH : Prop := ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2

-- Adapted from BinaryShiftSimultaneousRichness and GrhGoldbachExceptionDensity.
theorem mean_square (hGRH : GRH) {ε : ℝ} (he : 0<ε) (P₀ : ℕ) :
    ∃ A : ℝ, 0<A ∧ ∃ N : ℕ, ∀ X : ℕ, N≤X → ∃ Q : ℕ, P₀ ≤ Q ∧ X ≤ Q^4 ∧
      ∑ n ∈ range (X+1), ‖((Real.exp (-(n:ℝ)/X)*mangoldtConvolution n:ℝ):ℂ)-majorArcCoefficient X Q n‖^2
        ≤ A*(X:ℝ)^(2+(1/2+ε)) := by
  classical
  have hη : 0 < ε/3 := by positivity
  obtain ⟨L,hL,Hloc⟩ := rational_arc_error hGRH hη
  obtain ⟨B,hB,Hminor⟩ := minor_profile_bound (show 0<ε/3 by positivity)
  obtain ⟨D,hD,Henergy⟩ := combined_arc_energy hη
  obtain ⟨X₀,_,Hcut⟩ := exists_arc_cutoffs P₀
  let N := ⌈max 256 X₀⌉₊
  have hx {X : ℕ} (h : N≤X) : max 256 X₀ ≤ (X:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr h)
  let F (X : ℕ) := positiveFrequencySeries (mangoldtWeight X)
  let V (X Q : ℕ) := arcModel X (Q:ℝ) Q (majorProfile X)
  let m (X Q n : ℕ) := fourierCoeff (fun t => (V X Q t)^2) (n:ℤ)
  let A := (L+B)^2*D
  refine ⟨A, by positivity, N, ?_⟩
  intro X hN
  have solve :
      ∃ Q : ℕ, P₀ ≤ Q ∧ X ≤ Q^4 ∧
      ∑ n ∈ range (X+1), ‖((Real.exp (-(n:ℝ)/X)*mangoldtConvolution n:ℝ):ℂ)-majorArcCoefficient X Q n‖^2
        ≤ A*(X:ℝ)^(2+(1/2+ε)) := by
    have h256 : (256:ℝ)≤X := (le_max_left ..).trans (hx hN)
    have h1 : (1:ℝ)≤X := by linarith
    have hp : 0<(X:ℝ) := by linarith
    obtain ⟨M,Q,hPQ,hQ,hQM,hMs,hs,hdir,hwidth,hpow,hsize⟩ :=
      Hcut X ((le_max_right ..).trans (hx hN))
    have hQx : (Q:ℝ)≤X := ((Nat.cast_le.mpr hQM).trans hMs).trans (Real.sqrt_le_self_iff.mpr (Or.inr h1))
    refine ⟨Q,hPQ,by exact_mod_cast hpow,?_⟩
    have hc (n : ℕ) : majorArcCoefficient X Q n = m X Q n :=
      (arcModel_coeff_eq_majorArcCoefficient Q n hp hs (majorProfile_continuous hp)).symm
    simp only [hc]
    · let S := (X:ℝ)^(3/4+ε/3)
      have hsup := global_error_of_rational_approximations (F X) (majorProfile X)
        hp (Nat.cast_nonneg Q) hs (hQ.trans_le hQM) hQM hdir hwidth
        (show 0 ≤ B*S from mul_nonneg hB.le (Real.rpow_nonneg hp.le _))
        (A:=L*S)
        (fun i hi b hb => by
          obtain ⟨hq,hqM,_,ha⟩ := mem_majorArcIndices.mp hi
          exact Hloc X i b h256 hq ha ((Nat.cast_le.mpr hqM).trans hMs) hb)
        (fun i hi b _ hminor => by
          obtain ⟨hq,hqM,_,_⟩ := mem_majorArcIndices.mp hi
          exact Hminor hp hq hQ (((Nat.cast_le.mpr hqM).trans hMs).trans (Real.sqrt_le_self_iff.mpr (Or.inr h1))) hsize hminor)
      have hF : MemLp (F X) 2 haarAddCircle := (series_continuous
        (mangoldtWeight_summable h1)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hV := arcModel_memLp X (Q:ℝ) Q _ (majorProfile_continuous hp) 2
      have hcoeff := finite_coefficient_error (range (X+1)) (F X) (V X Q) hF hV
        (Filter.Eventually.of_forall hsup)
      have hco (n : ℕ) : fourierCoeff (fun t => (F X t)^2) (n:ℤ) =
          ((Real.exp (-(n:ℝ)/X)*mangoldtConvolution n:ℝ):ℂ) := mangoldt_series_coefficient h1 n
      simp only [hco] at hcoeff
      apply hcoeff.trans
      calc
        _ ≤ (L*S+B*S)^2 * (D*(X:ℝ)^(1+ε/3)) := mul_le_mul_of_nonneg_left
          (Henergy X Q h1 hQ hQx hs) (sq_nonneg _)
        _ = A*((X:ℝ)^(3/4+ε/3)*(X:ℝ)^(3/4+ε/3)*(X:ℝ)^(1+ε/3)) := by dsimp [A,S]; ring
        _ = _ := by rw [← Real.rpow_add hp,← Real.rpow_add hp]; congr 2; ring
  exact solve


def singular (n P : ℕ) := ∏ p ∈ primesThrough P, (1+localTerm n p)

lemma shrink (C : ℝ) (hC : 0 < C) :
    ∃ K : ℕ, ∀ P ≥ K, ∀ n : ℕ, n ≤ P^4 →
      C*(n:ℝ)^(1/16:ℝ)/Real.sqrt P ≤ 1/100 := by
  have htop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨K,hK⟩ := eventually_atTop.mp (htop.eventually_ge_atTop (100*C))
  refine ⟨max 2 K,?_⟩
  intro P hP n hsize
  obtain ⟨hp,hk⟩ := max_le_iff.mp hP
  have hp₀ : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hsp := Real.sqrt_pos.mpr hp₀
  have hu : (n:ℝ)^(1/16:ℝ) ≤ (P:ℝ)^(1/4:ℝ) := by
    apply (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hsize : (n:ℝ) ≤ (P:ℝ)^4) (by norm_num : 0 ≤ (1/16:ℝ))).trans_eq
    rw [← Real.rpow_natCast (P:ℝ) 4,← Real.rpow_mul hp₀.le]
    norm_num
  have hv : (P:ℝ)^(1/4:ℝ)*(P:ℝ)^(1/4:ℝ) = Real.sqrt P := by
    rw [← Real.rpow_add hp₀,Real.sqrt_eq_rpow]; norm_num
  clear hp
  apply (div_le_iff₀ hsp).2
  have hh := hK P hk
  change 100*C ≤ (P:ℝ)^(1/4:ℝ) at hh
  nlinarith only [mul_le_mul_of_nonneg_left hu hC.le,
    mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hp₀.le (1/4)),hv]

def errorTerm (X P n : ℕ) : ℝ :=
  ‖((Real.exp (-(n:ℝ)/X)*mangoldtConvolution n:ℝ):ℂ)-majorArcCoefficient X P n‖

lemma approximation : ∃ K : ℕ, ∀ X P n : ℕ, K ≤ P → 0 < n → n ≤ X → X ≤ P^4 →
    errorTerm X P n ≤ (X:ℝ)/100 →
    |mangoldtConvolution n - singular n P * n| ≤ (X:ℝ)/8 := by
  obtain ⟨A,hA,hErr⟩ := majorArcCoefficient_error (by norm_num : 0 < (1/16:ℝ))
  obtain ⟨B,hB,hTail⟩ := truncated_singular_error (by norm_num : (0:ℝ)<1/16)
  obtain ⟨K,hK⟩ := shrink (2*A) (by positivity)
  obtain ⟨J,hJ⟩ := shrink B hB
  refine ⟨K+J+1, ?_⟩
  intro X P n hP hn hnx hsize herr
  have hX : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hx : (n:ℝ) ≤ X := by exact_mod_cast hnx
  have hp : 0 < P := by omega
  have hmaj := hErr hX hp hn
  have hm : 2*(X:ℝ)/Real.sqrt P * (A*(n:ℝ)^(1/16:ℝ)) ≤ (X:ℝ)/100 := by
    convert mul_le_mul_of_nonneg_left (hK P (by omega) n (hnx.trans hsize)) hX.le using 1 <;> ring
  have ht : |singular n P - truncatedSingular n P| ≤ 1/100 :=
    (hTail n P hn hp).trans (hJ P (by omega) n (hnx.trans hsize))
  let e := Real.exp (-(n:ℝ)/X)
  have he : 1/4 ≤ e := by
    apply le_trans _ (Real.exp_le_exp.mpr ((le_div_iff₀ hX).mpr (by linarith) : -1 ≤ -(n:ℝ)/X))
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have h := norm_sub_le_norm_sub_add_norm_sub
    (((e*mangoldtConvolution n):ℝ):ℂ) (majorArcCoefficient X P n)
    ((truncatedSingular n P * (n*e) : ℝ):ℂ)
  have hb := h.trans (add_le_add herr (hmaj.trans hm))
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show e * mangoldtConvolution n - truncatedSingular n P * (n * e) =
      e * (mangoldtConvolution n - truncatedSingular n P * n) by ring, abs_mul,
    abs_of_pos (show 0 < e by linarith)] at hb
  have hb' := (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans hb
  have hd := mul_le_mul ht hx (Nat.cast_nonneg _) (by norm_num)
  rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), ← abs_mul] at hd
  have hab : |mangoldtConvolution n - truncatedSingular n P * n| ≤ (X:ℝ) / 10 := by linarith only [hb',hX]
  rw [abs_le] at hd hab ⊢
  constructor <;> linarith

lemma exceptions (h : GRH) : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∃ (P : ℕ) (E : Finset ℕ), X ≤ P^4 ∧ (E.card:ℝ) ≤ C*(X:ℝ)^(5/8:ℝ) ∧
    ∀ n : ℕ, 0 < n → n ≤ X → n ∉ E →
      |mangoldtConvolution n - singular n P * n| ≤ (X:ℝ)/8 := by
  classical
  obtain ⟨K,hK⟩ := approximation
  obtain ⟨A,hA,N,H⟩ := mean_square h (show (0:ℝ)<1/8 by norm_num) K
  refine ⟨10000*A,by positivity,N+1,?_⟩
  intro X hX
  have hp : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  obtain ⟨P,hP,hsize,hb⟩ := H X (by omega)
  let E := (range (X+1)).filter fun n => (X:ℝ)/100 < errorTerm X P n
  refine ⟨P,E,hsize,?_,?_⟩
  · have hterm : ∀ n ∈ E, ((X:ℝ)/100)^2 ≤ errorTerm X P n ^ 2 := by
      intro n hn
      exact pow_le_pow_left₀ (by positivity) (mem_filter.mp hn).2.le _
    have hsum : (E.card:ℝ) * ((X:ℝ)/100)^2 ≤ A*(X:ℝ)^(2+(1/2+1/8):ℝ) := by
      rw [← nsmul_eq_mul]
      exact (card_nsmul_le_sum _ _ _ hterm).trans
        ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans hb)
    have e : (X:ℝ)^(2+(1/2+1/8):ℝ) = (X:ℝ)^2*(X:ℝ)^(5/8:ℝ) := by
      rw [Real.rpow_add hp, Real.rpow_two]; norm_num
    rw [e] at hsum
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    linarith only [hsum]
  · intro n hn hnx he
    apply hK X P n hP hn hnx hsize
    exact le_of_not_gt fun h' => he (mem_filter.mpr ⟨mem_range.mpr (by omega),h'⟩)


lemma sg_one {n P : ℕ} (he : Even n) (hp : 2 ≤ P) : 1 ≤ singular n P := by
  have hp' : (2:ℝ) ≤ P := by exact_mod_cast hp
  exact le_trans ((le_div_iff₀ (by linarith : 0 < (P:ℝ)-1)).mpr (by linarith))
    (singular_product_lower he P hp)

lemma local_nn {p : ℕ} (hp : p.Prime) (n : ℕ) : 0 ≤ 1+localTerm n p := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h' : 0 < (p:ℝ)-1 := by linarith
  unfold localTerm
  split
  · positivity
  · rw [neg_div]
    have : 1/((p:ℝ)-1)^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    linarith

lemma prime_mass (B : ℝ) : ∃ J : ℕ,
    B ≤ ∑ p ∈ (range J).filter Nat.Prime, 1/(p:ℝ) := by
  by_contra! h
  apply not_summable_one_div_on_primes
  apply summable_of_sum_range_le (c := B)
  · intro n
    simp only [Set.indicator]
    split <;> positivity
  · intro n
    simpa [sum_filter, Set.indicator] using (h n).le

lemma sum_prod (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    1 + ∑ p ∈ S, f p ≤ ∏ p ∈ S, (1+f p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    rw [sum_insert hp,prod_insert hp]
    have hs := sum_nonneg (s := S) (fun i _ => hf i)
    nlinarith only [ih,mul_le_mul_of_nonneg_left ih (hf p),mul_nonneg (hf p) hs]

lemma local_compare {m p L : ℕ} (hp : p.Prime) (hL : 2 ≤ L) (hm : L.factorial ∣ m) :
    (1+localTerm 2 p)*(1+if p ≤ L then 1/(p:ℝ) else 0) ≤
      (1+localTerm m p)*(if p = 2 then 2 else 1) := by
  have hm' : ∀ q : ℕ, 0 < q → q ≤ L → q ∣ m :=
    fun q hq h => (Nat.dvd_factorial hq h).trans hm
  by_cases h2 : p = 2
  · subst p
    norm_num [localTerm,hm' 2 (by omega) hL,hL]
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : 0 < (p:ℝ)-1 := by linarith
  have ht : ¬p ∣ 2 := fun hd => h2 (le_antisymm (Nat.le_of_dvd (by omega) hd) hp.two_le)
  rw [ite_eq_right h2,mul_one,localTerm,ite_eq_right ht,localTerm]
  by_cases hpl : p ≤ L
  · rw [ite_eq_left hpl,ite_eq_left (hm' p hp.pos hpl)]
    have ha : -1/((p:ℝ)-1)^2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
    have hb : 1/(p:ℝ) ≤ 1/((p:ℝ)-1) := one_div_le_one_div_of_le h0 (by linarith)
    nlinarith only [ha,hb,mul_nonpos_of_nonpos_of_nonneg ha (by positivity : 0 ≤ 1/(p:ℝ))]
  · rw [ite_eq_right hpl,add_zero,mul_one]
    split
    · have ha : -1/((p:ℝ)-1)^2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
      linarith [one_div_pos.mpr h0]
    · exact le_rfl

-- The factors through L amplify the coefficient of degree one.
lemma sg_big (B : ℝ) : ∃ J : ℕ, ∀ L P m : ℕ, 2 ≤ L → J ≤ L → L ≤ P →
    L.factorial ∣ m → B ≤ singular m P := by
  obtain ⟨J,hJ⟩ := prime_mass (2*B)
  refine ⟨J,?_⟩
  intro L P m hL hj hp hm
  let f (p : ℕ) : ℝ := if p ≤ L then 1/(p:ℝ) else 0
  have hf (p : ℕ) : 0 ≤ f p := by unfold f; split <;> positivity
  let S := primesThrough P
  have hin : (range J).filter Nat.Prime ⊆ S := by
    intro p h
    simp only [S,primesThrough,mem_filter,mem_range] at h ⊢
    exact ⟨by omega,h.2⟩
  have hsub : 2*B ≤ ∑ p ∈ S, f p := by
    apply hJ.trans
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hin (fun p _ _ => hf p))
    apply sum_le_sum
    intro p h
    have hp' := mem_range.mp (mem_filter.mp h).1
    exact le_of_eq (ite_eq_left (by omega : p ≤ L)).symm
  have hprod := sum_prod S f hf
  have h2 : 2 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩
  have hc : (∏ p ∈ S, (1+localTerm 2 p)*(1+f p)) ≤
      ∏ p ∈ S, (1+localTerm m p)*(if p = 2 then 2 else 1) := by
    apply prod_le_prod₀
    · intro p h
      exact mul_nonneg (local_nn (mem_filter.mp h).2 2) (by linarith [hf p])
    · intro p h
      exact local_compare (mem_filter.mp h).2 hL hm
  rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq' S 2 (fun _ => (2:ℝ)), ite_eq_left h2] at hc
  have h1 := sg_one (n := 2) (by decide) (hL.trans hp)
  change 1 ≤ ∏ p ∈ S, (1+localTerm 2 p) at h1
  have hpos : 0 ≤ ∏ p ∈ S, (1+f p) := prod_nonneg fun p _ => by linarith [hf p]
  change B ≤ ∏ p ∈ S, (1+localTerm m p)
  linarith only [hsub,hprod,hc,mul_le_mul_of_nonneg_right h1 hpos]


lemma divides_bound {m : ℕ} (hm : 0 < m) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p ∣ m) : ∏ p ∈ S, p ≤ m := by
  have hi : S ⊆ m.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(hs p hp).1,(hs p hp).2,hm.ne'⟩
  exact Nat.le_of_dvd hm ((prod_dvd_prod_of_subset _ _ id hi).trans (Nat.prod_primeFactors_dvd m))

lemma large_bound {m L : ℕ} (hL : 2 ≤ L) (hm : 0 < m) (hx : m ≤ L.factorial^16)
    (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ p ∣ m ∧ L < p) :
    ∏ p ∈ S, (1+localTerm m p) ≤ Real.exp 16 := by
  have hc : S.card ≤ L*16 := by
    apply (Nat.pow_le_pow_iff_right (by omega : 1 < L)).mp
    calc
      _ = ∏ _p ∈ S, L := (prod_const _).symm
      _ ≤ ∏ p ∈ S, p := prod_le_prod fun p h => (hs p h).2.2.le
      _ ≤ m := divides_bound hm S fun p h => ⟨(hs p h).1,(hs p h).2.1⟩
      _ ≤ (L^L)^16 := hx.trans (Nat.pow_le_pow_left (Nat.factorial_le_pow L) 16)
      _ = _ := (pow_mul ..).symm
  have hl : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  calc
    _ ≤ ∏ _p ∈ S, Real.exp (1/(L:ℝ)) := by
      apply prod_le_prod₀ (fun p h => local_nn (hs p h).1 m)
      intro p h
      rw [localTerm,ite_eq_left (hs p h).2.1, add_comm]
      have hh : (L:ℝ)+1 ≤ p := by exact_mod_cast (hs p h).2.2
      exact (add_le_add_left (one_div_le_one_div_of_le hl (by linarith : (L:ℝ) ≤ p-1)) _).trans
        (Real.add_one_le_exp _)
    _ ≤ _ := by
      rw [prod_const,← Real.exp_nat_mul,Real.exp_le_exp,mul_one_div,div_le_iff₀ hl,mul_comm]
      exact_mod_cast hc

lemma sg_bound {m L d : ℕ} (P : ℕ) (hL : 2 ≤ L) (hm : 0 < m) (hx : m ≤ L.factorial^16)
    (hd : 0 < d) (hdv : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ L → p ∣ d) :
    singular m P ≤ d * Real.exp 16 := by
  let S := (primesThrough P).filter fun p => p ∣ m
  let U := S.filter fun p => p ≤ L
  have hs (p : ℕ) (h : p ∈ S) : p.Prime ∧ p ∣ m :=
    ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  have hu (p : ℕ) (h : p ∈ U) : p.Prime ∧ p ∣ d := by
    obtain ⟨hs',hp⟩ := mem_filter.mp h
    exact ⟨(hs p hs').1, hdv p (hs p hs').1 (hs p hs').2 hp⟩
  have ha : ∏ p ∈ U, (1+localTerm m p) ≤ (d:ℝ) := by
    apply le_trans (b := ∏ p ∈ U, (p:ℝ))
    · apply prod_le_prod₀ fun p h => local_nn (hu p h).1 m
      intro p h
      have hp : (2:ℝ) ≤ p := by exact_mod_cast (hu p h).1.two_le
      rw [localTerm,ite_eq_left (hs p (mem_filter.mp h).1).2]
      have hh : 1/((p:ℝ)-1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    · rw [← Nat.cast_prod]; exact_mod_cast divides_bound hd U hu
  have hb : ∏ p ∈ S with ¬p ≤ L, (1+localTerm m p) ≤ Real.exp 16 := by
    apply large_bound hL hm hx
    intro p h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    exact ⟨(hs p h1).1,(hs p h1).2,lt_of_not_ge h2⟩
  have hn : 0 ≤ ∏ p ∈ S with ¬p ≤ L, (1+localTerm m p) :=
    prod_nonneg fun p h => local_nn (hs p (mem_filter.mp h).1).1 m
  have hh := mul_le_mul ha hb hn (Nat.cast_nonneg d)
  unfold U at hh
  rw [prod_filter_mul_prod_filter_not] at hh
  apply le_trans _ hh
  apply prod_le_prod_of_subset_of_le_one₀ (filter_subset _ _)
  · exact fun p h => local_nn (mem_filter.mp h).2 m
  · intro p h h'
    have hnd : ¬p ∣ m := fun hpm => h' (mem_filter.mpr ⟨h,hpm⟩)
    rw [localTerm,ite_eq_right hnd]
    exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))

lemma sg_other {n L i : ℕ} (P : ℕ) (hL : 2 ≤ L) (hn : 0 < n)
    (hx : n+6*i ≤ L.factorial^16) (hd : L.factorial ∣ n+6) (hi : i ≠ 1) :
    singular (n+6*i) P ≤ 6*((i:ℝ)+1)*Real.exp 16 := by
  let d := (n+6*i-(n+6))+(n+6-(n+6*i))
  have hp : 0 < d := by unfold d; omega
  have hl : d ≤ 6*(i+1) := by unfold d; omega
  refine le_trans (sg_bound P hL (by omega : 0 < n+6*i) hx hp ?_) ?_
  · intro p h hpm hpl
    have hpn := (Nat.dvd_factorial h.pos hpl).trans hd
    exact dvd_add (Nat.dvd_sub hpm hpn) (Nat.dvd_sub hpn hpm)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (Real.exp_pos _).le


-- Prime power removal follows BinaryShiftSimultaneousRichness.
noncomputable def np (k : ℕ) : ℝ := if k.Prime then 0 else vonMangoldt k

theorem np_nonneg (k : ℕ) : 0 ≤ np k := by
  unfold np; split_ifs
  · exact le_rfl
  · exact vonMangoldt_nonneg

theorem np_sum {n : ℕ} (hn : 1 ≤ n) : ∑ k ∈ range (n+1), np k ≤ 2*Real.sqrt n*Real.log n := by
  classical
  have h := Chebyshev.psi_sub_theta_le (x := (n:ℝ)) (by exact_mod_cast hn)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
  refine le_trans (le_of_eq ?_) h
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
  have h0 : np 0 = 0 := by simp [np]
  rw [h0, zero_add, sum_filter]
  have : Ico (0+1) (n+1) = Ioc 0 n := by ext; simp; omega
  rw [this]
  apply sum_congr rfl
  intro k _
  unfold np
  by_cases hk : k.Prime <;> simp [hk]

def cnt (m : ℕ) : ℕ := ((Icc 2 m).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card

theorem conv_le {n : ℕ} (hn : 1 ≤ n) :
    mangoldtConvolution n ≤ (Real.log n)^2*(cnt n) + 4*Real.sqrt n*(Real.log n)^2 := by
  classical
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log n := Real.log_nonneg hn'
  have hΛ (j : ℕ) (hj : j ≤ n) : vonMangoldt j ≤ Real.log n := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h]; simpa using hl
    · exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hj))
  have ht : ∀ k ∈ range (n+1), vonMangoldt k*vonMangoldt (n-k) ≤
      (if Nat.Prime k ∧ Nat.Prime (n-k) then (Real.log n)^2 else 0) + (np k*Real.log n + np (n-k)*Real.log n) := by
    intro k hk
    have hkn : k ≤ n := by have := mem_range.mp hk; omega
    have a0 : 0 ≤ vonMangoldt k := vonMangoldt_nonneg
    have b0 : 0 ≤ vonMangoldt (n-k) := vonMangoldt_nonneg
    have a1 := hΛ k hkn
    have b1 := hΛ (n-k) (Nat.sub_le _ _)
    have n1 := mul_nonneg (np_nonneg k) hl
    have n2 := mul_nonneg (np_nonneg (n-k)) hl
    by_cases h1 : Nat.Prime k
    · by_cases h2 : Nat.Prime (n-k)
      · rw [ite_eq_left ⟨h1,h2⟩]
        nlinarith
      · have e2 : np (n-k) = vonMangoldt (n-k) := by simp [np, h2]
        rw [ite_eq_right (fun h => h2 h.2), e2]
        nlinarith
    · have e1 : np k = vonMangoldt k := by simp [np, h1]
      rw [ite_eq_right (fun h => h1 h.1)]
      rw [e1] at n1 ⊢
      nlinarith
  unfold mangoldtConvolution
  refine (sum_le_sum ht).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  have hflip : ∑ k ∈ range (n+1), np (n-k)*Real.log n = ∑ k ∈ range (n+1), np k*Real.log n :=
    sum_flip (fun k => np k*Real.log n)
  rw [hflip, ← sum_mul]
  have hnp := mul_le_mul_of_nonneg_right (np_sum hn) hl
  have hc : ∑ k ∈ range (n+1), (if Nat.Prime k ∧ Nat.Prime (n-k) then (Real.log n)^2 else 0) ≤ (Real.log n)^2*(cnt n) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold cnt
    norm_cast
    apply card_le_card
    intro k hk
    simp only [mem_filter, mem_range, mem_Icc] at hk ⊢
    exact ⟨⟨hk.2.1.two_le, by omega⟩, hk.2⟩
  nlinarith

def pool (n : ℕ) := (Ico 3 n).filter Nat.Prime
def pairs (n m : ℕ) := (pool n).filter fun p => m-p ∈ pool n

def core (m H : ℕ) := (range (m+1)).filter fun p =>
  H ≤ p ∧ H ≤ m-p ∧ p.Prime ∧ (m-p).Prime

lemma trim (S : Finset ℕ) (m H : ℕ)
    (h : ∀ p ∈ S, p ≤ m ∧ p.Prime ∧ (m-p).Prime) :
    S.card ≤ (core m H).card + 2*H := by
  have hs : S ⊆ core m H ∪ (range H ∪ (range H).image (fun q => m-q)) := by
    intro p hp
    obtain ⟨hpm,h1,h2⟩ := h p hp
    by_cases h3 : H ≤ p
    · by_cases h4 : H ≤ m-p
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),h3,h4,h1,h2⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨m-p,mem_range.mpr (by omega),by omega⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_range.mpr (by omega)))
  refine (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
  apply (card_union_le ..).trans
  have ha : ((range H).image (fun q => m-q)).card ≤ (range H).card := card_image_le
  rw [card_range] at ha ⊢
  omega

lemma core_bound {m H : ℕ} (hH : 3 ≤ H) :
    (Real.log H)^2 * (core m H).card ≤ mangoldtConvolution m := by
  have hn : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hl := Real.log_nonneg hn
  rw [mul_comm, ← nsmul_eq_mul]
  unfold mangoldtConvolution
  refine (card_nsmul_le_sum (core m H) (fun k => vonMangoldt k*vonMangoldt (m-k)) _ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun k _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg))
  intro k hk
  obtain ⟨_,ha,hb,h1,h2⟩ := mem_filter.mp hk
  rw [vonMangoldt_apply_prime h1, vonMangoldt_apply_prime h2,sq]
  have hpos : 0 < (H:ℝ) := by linarith
  have hlog := Real.log_le_log hpos (Nat.cast_le.mpr ha)
  exact mul_le_mul hlog (Real.log_le_log hpos (Nat.cast_le.mpr hb)) hl (hl.trans hlog)

def weight (X n i : ℕ) : ℝ := (Real.log X)^2 * (pairs n (n+6*i)).card

lemma sandwich {n i H X : ℕ} (hn : 0 < n) (hH : 3 ≤ H) (hX : X = H^2)
    (hi : 6*i < H) (hx : n+6*i ≤ X) :
    mangoldtConvolution (n+6*i) ≤ weight X n i + 6*H*(Real.log X)^2 ∧
    weight X n i ≤ 4*mangoldtConvolution (n+6*i) + 2*H*(Real.log X)^2 := by
  let m := n+6*i
  have hm : 1 ≤ m := by unfold m; omega
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hlog := Real.log_nonneg hm'
  have hlog' := Real.log_le_log (by linarith : 0 < (m:ℝ)) (Nat.cast_le.mpr hx)
  have hsq : (Real.log m)^2 ≤ (Real.log X)^2 := by nlinarith
  have hs : Real.sqrt m ≤ (H:ℝ) := (Real.sqrt_le_left (by positivity)).mpr (by
    exact_mod_cast (show m ≤ H^2 by rw [← hX]; exact hx))
  have sub : core m H ⊆ pairs n m := by
    intro p h
    simp only [core,pairs,pool,mem_filter,mem_Ico,mem_range] at h ⊢
    unfold m at *
    exact ⟨⟨⟨by omega,by omega⟩,h.2.2.2.1⟩,⟨by omega,by omega⟩,h.2.2.2.2⟩
  constructor
  · have hc : cnt m ≤ (core m H).card + 2*H := by
      apply trim
      intro p hp
      exact ⟨(mem_Icc.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩
    have hcnt : (cnt m:ℝ) ≤ (pairs n m).card + 2*(H:ℝ) := by
      exact_mod_cast hc.trans (Nat.add_le_add_right (card_le_card sub) _)
    apply (conv_le hm).trans
    have h1 := mul_le_mul hsq hcnt (Nat.cast_nonneg _) (sq_nonneg _)
    have h2 := mul_le_mul hs hsq (sq_nonneg _) (Nat.cast_nonneg _)
    change _ ≤ (Real.log X)^2*(pairs n m).card + _
    linarith only [h1,h2]
  · have hc : (pairs n m).card ≤ (core m H).card + 2*H := by
      apply trim
      intro p hp
      simp only [pairs,pool,mem_filter,mem_Ico] at hp
      exact ⟨by unfold m; omega,hp.1.2,hp.2.2⟩
    have hc' : ((pairs n m).card:ℝ) ≤ (core m H).card + 2*(H:ℝ) := by exact_mod_cast hc
    have he : Real.log X = 2*Real.log H := by rw [hX,Nat.cast_pow,Real.log_pow]; norm_num
    have h1 := mul_le_mul_of_nonneg_left hc' (sq_nonneg (Real.log X))
    change (Real.log X)^2*(pairs n m).card ≤ 4*mangoldtConvolution m + _
    rw [he] at h1 ⊢
    linarith only [h1,core_bound (m := m) hH]

lemma small_error : ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
    6*(H:ℝ)*(Real.log (↑(H^2:ℕ):ℝ))^2 ≤ (↑(H^2:ℕ):ℝ)/8 := by
  have h1 : (fun x : ℝ => (Real.log x)^2) =o[atTop] (fun x : ℝ => x) := by
    simpa using isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1 by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (h1.bound (c := 1/192) (by norm_num)))
  refine ⟨N,?_⟩
  intro H hH
  have h := hN H hH
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)] at h
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg H)]


lemma excluded_count {T : ℕ} {C : ℝ} (hT : 128 ≤ T) (_hC : 0 < C) (ht : 17*C < T)
    (E : Finset ℕ) (hc : (E.card:ℝ) ≤ C*((↑(T^16:ℕ):ℝ)^(5/8:ℝ))) :
    ((range (17*T)).biUnion fun i => E.image fun m => m-6*i).card < T^13 := by
  have he : (↑(T^16:ℕ):ℝ)^(5/8:ℝ) = (T:ℝ)^10 := by
    rw [Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg T)]
    norm_num
  rw [he] at hc
  have hpos : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have ha : (17:ℝ)*T*E.card < (T:ℝ)^12 := by
    calc
      _ ≤ 17*(T:ℝ)*(C*(T:ℝ)^10) := by gcongr
      _ = (17*C)*(T:ℝ)^11 := by ring
      _ < (T:ℝ)*(T:ℝ)^11 := by gcongr
      _ = _ := by ring
  have ha' : 17*T*E.card < T^12 := by exact_mod_cast ha
  apply lt_of_le_of_lt card_biUnion_le
  apply lt_of_le_of_lt (sum_le_sum (g := fun _ => E.card) (fun i _ => card_image_le))
  rw [sum_const,card_range,smul_eq_mul]
  exact ha'.trans_le (Nat.pow_le_pow_right (by omega) (by omega))

-- A translate of the exceptional set rules out at most its cardinality in candidates.
lemma selection {T : ℕ} (hT : 128 ≤ T) (E : Finset ℕ)
    (hc : ((range (17*T)).biUnion fun i => E.image fun m => m-6*i).card < T^13) :
    ∃ n : ℕ, T^16 ≤ 2*n ∧ n ≤ T^16 ∧ T ∣ n+6 ∧
      ∀ i : ℕ, i < 17*T → n+6*i ≤ T^16 ∧ n+6*i ∉ E := by
  let f (j : ℕ) := T^16 - T*(j+128) - 6
  have ht : 0 < T := by omega
  have hp : 128 ≤ T^13 := hT.trans (Nat.le_self_pow (by omega) T)
  have hb : 8*T^14 ≤ T^16 := by
    calc
      _ ≤ T^2*T^14 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  have hf (j : ℕ) (hj : j ∈ range (T^13)) :
      T^16 ≤ 2*f j ∧ f j + T*(j+128)+6 = T^16 := by
    have h := mem_range.mp hj
    have hh : T*(j+128) ≤ 2*T^14 := by
      calc
        _ ≤ T*(2*T^13) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have h14 := Nat.pow_le_pow_right ht (by omega : 13 ≤ 14)
    unfold f
    omega
  have hin : Set.InjOn f ↑(range (T^13)) := by
    intro j hj k hk he
    have hj' := (hf j hj).2
    have hk' := (hf k hk).2
    have h := Nat.eq_of_mul_eq_mul_left ht (show T*(j+128) = T*(k+128) by omega)
    omega
  rw [← card_range (T^13),← card_image_of_injOn hin] at hc
  obtain ⟨n,hn,hgood⟩ := exists_mem_notMem_of_card_lt_card hc
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
  obtain ⟨h1,h2⟩ := hf j hj
  refine ⟨f j,h1,by omega,?_,?_⟩
  · rw [show f j + 6 = T^16 - T*(j+128) by omega]
    exact Nat.dvd_sub (dvd_pow_self T (by omega)) (dvd_mul_right T _)
  · intro i hi
    have : 128*T ≤ T*(j+128) := by rw [mul_comm 128]; exact Nat.mul_le_mul_left _ (by omega)
    refine ⟨by omega,fun h => hgood (mem_biUnion.mpr ⟨i,mem_range.mpr hi,?_⟩)⟩
    exact mem_image.mpr ⟨f j+6*i,h,by omega⟩

lemma log_size {n T : ℕ} (hT : 128 ≤ T) (hn : 0 < n) (hx : n ≤ T^16) :
    Nat.log 2 n + 1 < 17*T ∧ 6*(17*T) < T^8 := by
  have hpow := Nat.pow_lt_pow_left (Nat.lt_two_pow_self (n := T)) (by omega : 16 ≠ 0)
  rw [← pow_mul] at hpow
  have h := Nat.log_lt_of_lt_pow hn.ne' (hx.trans_lt hpow)
  refine ⟨by omega, ?_⟩
  exact lt_of_lt_of_le (by nlinarith : 6*(17*T) < T^2) (Nat.pow_le_pow_right (by omega) (by omega))


def scale (X : ℕ) := (Real.log X)^2 / (X:ℝ)
def coef (X n i : ℕ) := scale X * (pairs n (n+6*i)).card
def cap : ℝ := 24*Real.exp 16 + 1

lemma compare_coef {n X H P i : ℕ} (hn : 0 < n) (hX : X = H^2)
    (hH : 3 ≤ H) (hhalf : X ≤ 2*n) (hi : 6*i < H) (hx : n+6*i ≤ X)
    (hs : 1 ≤ singular (n+6*i) P)
    (hsmall : 6*(H:ℝ)*(Real.log X)^2 ≤ (X:ℝ)/8)
    (hgood : |mangoldtConvolution (n+6*i) - singular (n+6*i) P * (n+6*i:ℕ)| ≤ (X:ℝ)/8) :
    singular (n+6*i) P / 2 - 1/4 ≤ coef X n i ∧ coef X n i ≤ 4*singular (n+6*i) P + 1 := by
  obtain ⟨h1,h2⟩ := sandwich hn hH hX hi hx
  have he : coef X n i = weight X n i / X := by unfold coef scale weight; ring
  have hp : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  have h3 : (X:ℝ) ≤ 2*↑(n+6*i:ℕ) := by exact_mod_cast (by omega : X ≤ 2*(n+6*i))
  have h4 : (↑(n+6*i:ℕ):ℝ) ≤ X := Nat.cast_le.mpr hx
  have hn' : 0 ≤ singular (n+6*i) P := by linarith
  rw [abs_le] at hgood
  rw [he,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · linarith only [h1,hgood.1,hsmall,mul_le_mul_of_nonneg_left h3 hn']
  · linarith only [h2,hgood.2,hsmall,hp,mul_le_mul_of_nonneg_left h4 hn']

lemma weights_exist (h : GRH) (B : ℝ) (J : ℕ) :
    ∃ X n : ℕ, 65536 ≤ n ∧ Even n ∧ 0 < scale X ∧ J ≤ Nat.log 2 n + 1 ∧
      B ≤ coef X n 1 ∧
      ∀ i : ℕ, i ≤ Nat.log 2 n + 1 →
        1/4 ≤ coef X n i ∧ (i ≠ 1 → coef X n i ≤ cap*((i:ℝ)+1)) := by
  obtain ⟨C,hC,N,hN⟩ := exceptions h
  obtain ⟨M,hM⟩ := small_error
  obtain ⟨K,hK⟩ := sg_big (2*B+1)
  obtain ⟨D,hD⟩ := exists_nat_gt (17*C)
  let L := 131072 + N + M + K + D + 2*2^J
  let T := L.factorial
  have hlt : L ≤ T := Nat.self_le_factorial _
  have hl : 2 ≤ L := by unfold L; omega
  have ht : 128 ≤ T := by unfold L at hlt; omega
  have hc : 17*C < T := hD.trans_le (Nat.cast_le.mpr (by unfold L at hlt; omega))
  have h8 : T ≤ T^8 := Nat.le_self_pow (by omega) _
  have h16 : T ≤ T^16 := Nat.le_self_pow (by omega) _
  obtain ⟨P,E,hP,hE,hgood⟩ := hN (T^16) (by unfold L at hlt; omega)
  obtain ⟨n,hh,hx,hd,hshift⟩ := selection ht E (excluded_count ht hC hc E hE)
  have hn : 65536 ≤ n := by unfold L at hlt; omega
  have hn' : 0 < n := by omega
  have he : Even n := by
    have h2 := (Nat.dvd_factorial (by omega : 0 < 2) hl).trans hd
    rw [even_iff_two_dvd]
    omega
  have hj : J ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) (by unfold L at hlt; omega)
  have hscale : 0 < scale (T^16) := by
    have hx' : (1:ℝ) < ↑(T^16:ℕ) := by exact_mod_cast (by omega : 1 < T^16)
    unfold scale
    exact div_pos (sq_pos_of_pos (Real.log_pos hx')) (by linarith)
  have hp : L ≤ P := by
    apply (Nat.pow_le_pow_iff_left (by omega : 4 ≠ 0)).mp
    exact (Nat.pow_le_pow_left hlt 4).trans
      ((Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ 16)).trans hP)
  have hsm := hM (T^8) (by unfold L at hlt; omega)
  have heq : T^16 = (T^8)^2 := by ring
  rw [← heq] at hsm
  obtain ⟨hlog,hbig⟩ := log_size ht hn' hx
  have H (i : ℕ) (hi : i < 17*T) :
      singular (n+6*i) P / 2 - 1/4 ≤ coef (T^16) n i ∧
      coef (T^16) n i ≤ 4*singular (n+6*i) P + 1 := by
    obtain ⟨hs,hs'⟩ := hshift i hi
    have hev : Even (n+6*i) := he.add ((by decide : Even 6).mul_right i)
    exact compare_coef hn' heq (by omega) hh (by omega) hs (sg_one hev (by omega))
      hsm (hgood _ (by omega) hs hs')
  refine ⟨T^16,n,hn,he,hscale,by omega,?_,?_⟩
  · have hmass := hK L P (n+6) hl (by unfold L; omega) hp hd
    have h1 := (H 1 (by omega)).1
    rw [mul_one] at h1
    linarith only [hmass,h1]
  · intro i hi
    have hti : i < 17*T := by omega
    obtain ⟨ha,hb⟩ := H i hti
    constructor
    · have hs := sg_one (he.add ((by decide : Even 6).mul_right i)) (by omega : 2 ≤ P)
      linarith only [hs,ha]
    · intro hi'
      have hc' := sg_other P hl hn' (hshift i hti).1 hd hi'
      unfold cap
      linarith only [hc',hb,Nat.cast_nonneg (α := ℝ) i]


lemma cap_pos : 0 < cap := by unfold cap; positivity

lemma tilt_bound {a : ℕ → ℝ} {k J : ℕ} {x : ℝ}
    (hj : 2 ≤ J) (hcap : 8*cap+1 < (J:ℝ)) (hk : J ≤ k) (hx : 0 < x)
    (ha : ∀ i : ℕ, i ≤ k → 1/4 ≤ a i ∧ (i ≠ 1 → a i ≤ cap*((i:ℝ)+1)))
    (hm : (∑ i ∈ range (k+1), ((i:ℝ)-1)*(a i*x^i)) = 0) :
    x ≤ 1-1/(2*(J:ℝ)) := by
  let S := (range (k+1)).erase 0
  let f (i : ℕ) := ((i:ℝ)-1)*(a i*x^i)
  have hs : ∑ i ∈ S, f i = a 0 := by
    rw [sum_erase_eq_sub (mem_range.mpr (by omega : 0 < k+1))]
    change (∑ i ∈ range (k+1), ((i:ℝ)-1)*(a i*x^i)) - f 0 = _
    rw [hm]
    simp [f]
  have hf (i : ℕ) (h : i ∈ S) : 0 ≤ f i := by
    simp only [S,mem_erase,mem_range] at h
    have h1 : (1:ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
    have h2 : 0 ≤ a i := le_trans (by norm_num) (ha i (by omega)).1
    exact mul_nonneg (sub_nonneg.mpr h1) (by positivity)
  have hu := single_le_sum hf (show J ∈ S by simp [S]; omega)
  rw [hs] at hu
  have h0 := (ha 0 (by omega)).2 (by omega)
  norm_num at h0
  have hj' : (2:ℝ) ≤ J := by exact_mod_cast hj
  have hpow : x^J ≤ 1/2 := by
    by_contra! hb
    have hl := mul_le_mul (ha J hk).1 hb.le (by norm_num) (by linarith [(ha J hk).1])
    unfold f at hu
    linarith only [h0,hu,hcap,mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ (J:ℝ)-1)]
  have he := one_add_mul_le_pow (by linarith : -2 ≤ x-1) J
  rw [show 1+(x-1) = x by ring] at he
  rw [le_sub_comm,div_le_iff₀ (by linarith : 0 < 2*(J:ℝ))]
  linarith only [he,hpow]

lemma moment_term {x t : ℝ} (hx : 0 < x) (hxt : x ≤ t) (ht : 1/2 ≤ t)
    (i : ℕ) (a : ℝ) (ha : i ≠ 1 → a ≤ cap*((i:ℝ)+1)) :
    (i:ℝ)*((i:ℝ)-1)*(a*x^i) ≤ 2*cap*x*((i:ℝ)^3*t^i) := by
  have hc := cap_pos
  have ht' : 0 < t := by linarith
  by_cases hz : i = 0
  · subst i; norm_num
  by_cases ho : i = 1
  · subst i; norm_num; positivity
  have hi : (1:ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
  have hpow : x^i ≤ 2*x*t^i := by
    have he : x^i*t ≤ x*t^i := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
      rw [pow_succ,pow_succ]
      calc
        _ ≤ t^j*x*t := by gcongr
        _ = _ := by ring
    linarith only [he,mul_le_mul_of_nonneg_left ht (pow_nonneg hx.le i)]
  have hfac : (i:ℝ)*((i:ℝ)-1)*(cap*((i:ℝ)+1)) ≤ cap*(i:ℝ)^3 := by
    linarith only [mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) i)]
  calc
    _ = (i:ℝ)*((i:ℝ)-1)*a*x^i := by ring
    _ ≤ cap*(i:ℝ)^3*(2*x*t^i) := mul_le_mul
      ((mul_le_mul_of_nonneg_left (ha ho) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hi))).trans hfac)
      hpow (by positivity) (by positivity)
    _ = _ := by ring

-- The mean bounds the tilt independently of the coefficient of degree one.
lemma barrier : ∃ (J : ℕ) (B : ℝ), ∀ (a : ℕ → ℝ) (k : ℕ), J ≤ k → B ≤ a 1 →
    (∀ i : ℕ, i ≤ k → 1/4 ≤ a i ∧ (i ≠ 1 → a i ≤ cap*((i:ℝ)+1))) →
    ∀ x : ℝ, 0 < x → (∑ i ∈ range (k+1), ((i:ℝ)-1)*(a i*x^i)) = 0 →
      (∑ i ∈ range (k+1), (i:ℝ)*((i:ℝ)-1)*(a i*x^i)) ≤
        ∑ i ∈ range (k+1), a i*x^i := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (8*cap+1)
  have hj : 2 ≤ J := by
    have : (1:ℝ) < J := by linarith [cap_pos]
    exact_mod_cast this
  let t := 1-1/(2*(J:ℝ))
  have hj' : (2:ℝ) ≤ J := by exact_mod_cast hj
  have ht : 1/2 ≤ t := by
    unfold t
    have h : 1/(2*(J:ℝ)) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have ht' : 0 < t := by linarith
  have ht1 : ‖t‖ < 1 := by
    rw [Real.norm_of_nonneg ht'.le]
    unfold t
    exact sub_lt_self _ (by positivity)
  let g (i : ℕ) := (i:ℝ)^3*t^i
  have hsum : Summable g := summable_pow_mul_geometric_of_norm_lt_one 3 ht1
  refine ⟨J,2*cap*(∑' i, g i),?_⟩
  intro a k hk hB ha x hx hm
  have hxt : x ≤ t := tilt_bound hj hJ hk hx ha hm
  have hc := cap_pos
  calc
    _ ≤ ∑ i ∈ range (k+1), 2*cap*x*g i := by
      apply sum_le_sum
      intro i hi
      exact moment_term hx hxt ht i (a i) (ha i (Nat.le_of_lt_succ (mem_range.mp hi))).2
    _ = 2*cap*x*∑ i ∈ range (k+1), g i := (mul_sum ..).symm
    _ ≤ 2*cap*x*∑' i, g i := mul_le_mul_of_nonneg_left
        (hsum.sum_le_tsum _ fun i _ => by unfold g; positivity) (by positivity)
    _ = 2*cap*(∑' i, g i)*x := by ring
    _ ≤ a 1*x^1 := by rw [pow_one]; exact mul_le_mul_of_nonneg_right hB hx.le
    _ ≤ _ := by
      apply single_le_sum (f := fun i => a i*x^i) _ (mem_range.mpr (by omega : 1 < k+1))
      intro i hi
      have hpos := (ha i (Nat.le_of_lt_succ (mem_range.mp hi))).1
      exact mul_nonneg (by linarith) (by positivity)

end SaddleTest

open SaddleTest

theorem Conjectures.Cuts.Refutebdaa3cd2845f66d08aad4f63 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let R := fun m : ℕ => (P.filter (fun p => m-p ∈ P)).card
      let B := fun (x : ℝ) (i : ℕ) => (R (n+6*i) : ℝ)*x^i
      ∃ x : ℝ, 1 < k*x ∧ k*x < (k:ℝ)-1 ∧
        (∑ i ∈ Finset.range (k+1), ((i:ℝ)-1)*B x i) = 0 ∧
        (∑ i ∈ Finset.range (k+1), B x i) <
          ∑ i ∈ Finset.range (k+1), (i:ℝ)*((i:ℝ)-1)*B x i) := by
  classical
  intro H
  obtain ⟨J,B,hbar⟩ := barrier
  obtain ⟨X,n,hn,he,hs,hk,hB,ha⟩ := weights_exist LFunction_eq_zero_re B J
  let k := Nat.log 2 n + 1
  obtain ⟨x,hx,_,hm,hv⟩ := H n hn he
  have hx' : 0 < x := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) h
    change 1 < (k:ℝ)*x at hx
    linarith
  let w (i : ℕ) := ((pairs n (n+6*i)).card:ℝ)*x^i
  change (∑ i ∈ range (k+1), ((i:ℝ)-1)*w i) = 0 at hm
  change (∑ i ∈ range (k+1), w i) <
    ∑ i ∈ range (k+1), (i:ℝ)*((i:ℝ)-1)*w i at hv
  have hid (i : ℕ) : coef X n i*x^i = scale X*w i := by
    unfold coef w
    ring
  have hmean : (∑ i ∈ range (k+1), ((i:ℝ)-1)*(coef X n i*x^i)) = 0 := by
    calc
      _ = scale X * ∑ i ∈ range (k+1), ((i:ℝ)-1)*w i := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        rw [hid]
        ring
      _ = 0 := by rw [hm,mul_zero]
  have hb := hbar (coef X n) k hk hB ha x hx' hmean
  apply (not_le.mpr (mul_lt_mul_of_pos_left hv hs))
  rw [mul_sum,mul_sum]
  simp only [hid] at hb
  convert hb using 1
  apply sum_congr rfl
  intro i _
  ring
