import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.PolynomialSmallWindow
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.MinorParameterModel
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.KernelReduction
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.LargeGcdSplit

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.MinorLocalTail (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardDensityTail

open Finset MaynardPrimePowerWindow

noncomputable def delta (d : ℕ) : ℝ := 1 / (8 * (d : ℝ))

noncomputable def densityWeight (d : ℕ) (C : ℝ) (D : ℕ) : ℝ :=
  ∏ p ∈ D.primeFactors, C / (p : ℝ) ^ (max 2 (windowExponent d D p))

private noncomputable def major (d : ℕ) (C : ℝ) (D : ℕ) : ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p => C*(p:ℝ)^(-(3/2:ℝ))) D * (D:ℝ)^(-delta d)

private theorem delta_pos {d : ℕ} (hd : 0 < d) : 0 < delta d := by
  unfold delta
  positivity

theorem densityWeight_nonneg (d : ℕ) {C : ℝ} (hC : 0 ≤ C) (D : ℕ) :
    0 ≤ densityWeight d C D := prod_nonneg fun p _ => by positivity

private theorem major_nonneg (d : ℕ) {C : ℝ} (hC : 0 ≤ C) (D : ℕ) : 0 ≤ major d C D := by
  by_cases hD : D = 0
  · simp [hD,major]
  · simp only [major, ArithmeticFunction.prodPrimeFactors_apply hD]
    exact mul_nonneg (prod_nonneg fun p _ => by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem major_one (d : ℕ) (C : ℝ) : major d C 1 = 1 := by simp [major]

private theorem major_mul (d : ℕ) (C : ℝ) {m n : ℕ} (h : m.Coprime n) :
    major d C (m*n) = major d C m * major d C n := by
  unfold major
  rw [(ArithmeticFunction.IsMultiplicative.prodPrimeFactors _).map_mul_of_coprime h,
    Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

private theorem weighted_local {d : ℕ} (hd : 0 < d) {C : ℝ} (hC : 0 ≤ C)
    (D p : ℕ) (hp : p.Prime) :
    (p:ℝ)^((D.factorization p : ℝ)*(2*delta d)) *
      (C / (p:ℝ)^(max 2 (windowExponent d D p))) ≤ C*(p:ℝ)^(-(3/2 : ℝ)) := by
  let e := D.factorization p
  let s := windowExponent d D p
  let b := max 2 s
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hpR : 1 ≤ (p:ℝ) := by exact_mod_cast hp.pos
  have hp0 : 0 < (p:ℝ) := zero_lt_one.trans_le hpR
  have hw : e ≤ d*s := (ceilDiv_le_iff_le_mul hd).mp (le_rfl : e ⌈/⌉ d ≤ e ⌈/⌉ d)
  have hw' : (e:ℝ)*delta d ≤ (s:ℝ)/8 := by
    dsimp [delta]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<8)).mpr
    have he : (e:ℝ) ≤ (d:ℝ)*s := by exact_mod_cast hw
    calc
      _ = (e:ℝ) / d := by field_simp
      _ ≤ _ := (div_le_iff₀ hdR).mpr (by simpa [mul_comm] using he)
  have hs : (s:ℝ) ≤ b := by exact_mod_cast le_max_right 2 s
  have h2 : (2:ℝ) ≤ b := by exact_mod_cast le_max_left 2 s
  have he : (e:ℝ)*(2*delta d) - (b:ℝ) ≤ -(3/2:ℝ) := by linarith
  change (p:ℝ)^((e:ℝ)*(2*delta d)) * (C/(p:ℝ)^b) ≤ _
  calc
    _ = C * (p:ℝ)^((e:ℝ)*(2*delta d) - (b:ℝ)) := by
      rw [Real.rpow_sub hp0, Real.rpow_natCast]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hpR he) hC

private theorem prod_nat_rpow {S : Finset ℕ} (f : ℕ → ℕ) (t : ℝ) :
    ((∏ p ∈ S, f p : ℕ) : ℝ)^t = ∏ p ∈ S, (f p : ℝ)^t := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih => rw [prod_insert ha, prod_insert ha, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]

private theorem weighted_le_major {d : ℕ} (hd : 0 < d) {C : ℝ} (hC : 0 ≤ C) (D : ℕ) :
    (D:ℝ)^(delta d) * densityWeight d C D ≤ major d C D := by
  by_cases hD : D = 0
  · simp [hD,delta_pos hd |>.ne',major]
  have hD0 : 0 < (D:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hD
  have hfac : (D:ℝ)^(2*delta d) =
      ∏ p ∈ D.primeFactors, (p:ℝ)^((D.factorization p:ℝ)*(2*delta d)) := by
    calc
      _ = ((∏ p ∈ D.primeFactors, p^(D.factorization p) : ℕ):ℝ)^(2*delta d) :=
        congrArg (fun n : ℕ => (n:ℝ)^(2*delta d)) (Nat.prod_primeFactors_pow_factorization hD)
      _ = _ := by
        rw [prod_nat_rpow]
        apply prod_congr rfl
        intro p _
        rw [Nat.cast_pow, Real.rpow_natCast_mul (Nat.cast_nonneg _)]
  have hh : (D:ℝ)^(2*delta d) * densityWeight d C D ≤
      ∏ p ∈ D.primeFactors, C*(p:ℝ)^(-(3/2 : ℝ)) := by
    rw [hfac, densityWeight, ← prod_mul_distrib]
    apply prod_le_prod₀ (fun p _ => by positivity)
    intro p hp
    exact weighted_local hd hC D p (Nat.mem_primeFactors.mp hp).1
  calc
    _ = ((D:ℝ)^(2*delta d) * densityWeight d C D) * (D:ℝ)^(-delta d) := by
      rw [mul_right_comm, ← Real.rpow_add hD0, show 2*delta d + -delta d = delta d by ring]
    _ ≤ _ := by
      rw [major, ArithmeticFunction.prodPrimeFactors_apply hD]
      exact mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hD0.le _)

private theorem maj_power {d : ℕ} (C : ℝ) {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    major d C (p^e) = C*(p:ℝ)^(-(3/2:ℝ)) * ((p:ℝ)^(-delta d))^e := by
  rw [major, ArithmeticFunction.prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
    Nat.primeFactors_prime_pow he.ne' hp, prod_singleton, Nat.cast_pow]
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _), mul_comm (e:ℝ), Real.rpow_mul_natCast (Nat.cast_nonneg _)]

private theorem local_series {d : ℕ} (hd : 0 < d) {C : ℝ} (hC : 0 ≤ C) {p : ℕ} (hp : p.Prime) :
    Summable (fun e : ℕ => ‖major d C (p^e)‖) ∧
    (∑' e : ℕ, major d C (p^e)) ≤
      1 + (C/(1-(2:ℝ)^(-delta d))) * (p:ℝ)^(-(3/2:ℝ)) := by
  let r := (2:ℝ)^(-delta d)
  let a := C*(p:ℝ)^(-(3/2:ℝ))
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (delta_pos hd))
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hrp : (p:ℝ)^(-delta d) ≤ r := Real.rpow_le_rpow_of_nonpos (by norm_num)
    (by exact_mod_cast hp.two_le) (neg_nonpos.mpr (delta_pos hd).le)
  let u (e : ℕ) := (if e = 0 then (1:ℝ) else 0) + a*r^e
  have hu : HasSum u (1 + a*(1-r)⁻¹) := (hasSum_ite_eq (0:ℕ) (1:ℝ)).add
    ((hasSum_geometric_of_lt_one hr0 hr1).mul_left a)
  have hle (e : ℕ) : major d C (p^e) ≤ u e := by
    rcases e with _ | e
    · simp only [u, pow_zero, major_one, ↓reduceIte, mul_one]; linarith
    · rw [maj_power C hp (Nat.succ_pos e)]
      change a * ((p:ℝ)^(-delta d)) ^ (e+1) ≤ _
      simp only [u,Nat.succ_ne_zero,↓reduceIte,zero_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg p) _) hrp _) ha0
  have hm : Summable (fun e : ℕ => major d C (p^e)) :=
    Summable.of_nonneg_of_le (fun e => major_nonneg d hC _) hle hu.summable
  refine ⟨?_, ?_⟩
  · simpa only [Real.norm_of_nonneg (major_nonneg d hC _)] using hm
  · calc
      _ ≤ ∑' e, u e := Summable.tsum_le_tsum hle hm hu.summable
      _ = 1 + a*(1-r)⁻¹ := hu.tsum_eq
      _ = _ := by dsimp [a,r]; ring

private theorem major_summable {d : ℕ} (hd : 0 < d) {C : ℝ} (hC : 0 ≤ C) :
    Summable (major d C) := by
  classical
  let b (p : ℕ) := (p:ℝ)^(-(3/2:ℝ))
  have hb (p : ℕ) : 0 ≤ b p := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hbS : Summable b := Real.summable_nat_rpow.mpr (by norm_num)
  let K := C/(1-(2:ℝ)^(-delta d))
  have hK : 0 ≤ K := div_nonneg hC (sub_nonneg.mpr <|
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (delta_pos hd))).le)
  apply summable_of_sum_le (fun n => major_nonneg d hC n)
    (c := Real.exp (K * ∑' n : ℕ, b n))
  intro S
  let P := S.biUnion Nat.primeFactors
  let U := (S.erase 0).subtype (· ∈ Nat.factoredNumbers P)
  have hmem {n : ℕ} (hn : n ∈ S.erase 0) : n ∈ Nat.factoredNumbers P := by
    apply Nat.mem_factoredNumbers.mpr
    obtain ⟨hn0,hnS⟩ := mem_erase.mp hn
    exact ⟨hn0, fun p hp => mem_biUnion.mpr ⟨n, hnS, List.mem_toFinset.mpr hp⟩⟩
  have hmap : U.map (Function.Embedding.subtype _) = S.erase 0 := Finset.subtype_map_of_mem (fun _ hn => hmem hn)
  have hr := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := major d C) (major_one d C) (fun h => major_mul d C h)
    (fun hp => (local_series hd hC hp).1) P
  calc
    _ = ∑ n ∈ S.erase 0, major d C n := by
      by_cases hs : 0 ∈ S
      · simpa only [show major d C 0 = 0 by simp [major], add_zero] using
          (sum_erase_add S (major d C) hs).symm
      · rw [erase_eq_of_notMem hs]
    _ = ∑ n ∈ U, major d C n := by
      conv_lhs => rw [← hmap, sum_map]
      rfl
    _ ≤ ∑' n : Nat.factoredNumbers P, major d C n :=
      hr.2.summable.sum_le_tsum U (fun n _ => major_nonneg d hC n)
    _ = ∏ p ∈ P.filter Nat.Prime, ∑' e : ℕ, major d C (p^e) := hr.2.tsum_eq
    _ ≤ ∏ p ∈ P.filter Nat.Prime, Real.exp (K*b p) := by
      apply prod_le_prod₀ (fun p _ => tsum_nonneg (fun _ => major_nonneg d hC _))
      intro p hp
      have hl := (local_series hd hC (mem_filter.mp hp).2).2
      exact hl.trans (by simpa only [add_comm] using Real.add_one_le_exp (K*b p))
    _ = Real.exp (∑ p ∈ P.filter Nat.Prime, K*b p) := (Real.exp_sum ..).symm
    _ ≤ _ := by
      rw [← mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (hbS.sum_le_tsum _ (fun p _ => hb p)) hK)

theorem weighted_summable {d : ℕ} (hd : 0 < d) {C : ℝ} (hC : 0 ≤ C) :
    Summable (fun D : ℕ => (D:ℝ)^(delta d) * densityWeight d C D) :=
  Summable.of_nonneg_of_le
    (fun D => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg D) _) (densityWeight_nonneg d hC D))
    (weighted_le_major hd hC) (major_summable hd hC)

theorem tail_bounds {d : ℕ} (hd : 0 < d) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℕ, 0 < T →
      (∀ S : Finset ℕ, (∀ D ∈ S, T < D) →
        (∑ D ∈ S, densityWeight d C D) ≤ K*(T:ℝ)^(-delta d)) ∧
      (∑' D : ℕ, if T < D then densityWeight d C D else 0) ≤ K*(T:ℝ)^(-delta d) := by
  classical
  let g (D : ℕ) := (D:ℝ)^(delta d)*densityWeight d C D
  have hsum : Summable g := weighted_summable hd hC
  have hpos (D : ℕ) : 0 ≤ g D :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (densityWeight_nonneg d hC _)
  let K := 1 + ∑' D : ℕ, g D
  have hs0 : 0 ≤ ∑' D : ℕ, g D := tsum_nonneg hpos
  have hK : 0 < K := by dsimp [K]; linarith
  refine ⟨K,hK,fun T hT => ?_⟩
  have hT0 : 0 < (T:ℝ) := by exact_mod_cast hT
  let c := (T:ℝ)^(-delta d)
  have hc : 0 ≤ c := Real.rpow_nonneg hT0.le _
  have hdom (D : ℕ) : (if T<D then densityWeight d C D else 0) ≤ c*g D := by
    by_cases h : T<D
    · simp only [h,↓reduceIte]
      have hD : 0 < (D:ℝ) := by exact_mod_cast hT.trans h
      calc
        _ = (D:ℝ)^(-delta d)*g D := by
          dsimp [g]
          rw [← mul_assoc, ← Real.rpow_add hD, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hT0 (by exact_mod_cast h.le) (neg_nonpos.mpr (delta_pos hd).le)) (hpos D)
    · simpa only [h,↓reduceIte] using mul_nonneg hc (hpos D)
  have htail_nonneg (D : ℕ) : 0 ≤ (if T<D then densityWeight d C D else 0) := by
    split_ifs
    · exact densityWeight_nonneg d hC D
    · rfl
  have hs : Summable (fun D : ℕ => if T<D then densityWeight d C D else 0) :=
    Summable.of_nonneg_of_le htail_nonneg hdom (hsum.mul_left c)
  have htail : (∑' D : ℕ, if T<D then densityWeight d C D else 0) ≤ K*c := by
    calc
      _ ≤ ∑' D : ℕ, c*g D := Summable.tsum_le_tsum hdom hs (hsum.mul_left c)
      _ = c * ∑' D : ℕ, g D := tsum_mul_left
      _ ≤ _ := by dsimp [K]; nlinarith
  refine ⟨fun S hST => ?_, htail⟩
  calc
    _ = ∑ D ∈ S, (if T<D then densityWeight d C D else 0) :=
      sum_congr rfl fun D hD => by simp [hST D hD]
    _ ≤ _ := (hs.sum_le_tsum S (fun D _ => htail_nonneg D)).trans htail

theorem density_tsum_tail {d : ℕ} (hd : 0 < d) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℕ, 0 < T →
      (∑' D : ℕ, if T<D then densityWeight d C D else 0) ≤ K*(T:ℝ)^(-(1/(8*(d:ℝ)))) := by
  obtain ⟨K,hK,h⟩ := tail_bounds hd hC
  exact ⟨K,hK,fun T hT => (h T hT).2⟩

noncomputable def crtDensity (ρ : ℕ → ℕ → ℝ) (D : ℕ) : ℝ :=
  ∏ p ∈ D.primeFactors, ρ p (D.factorization p)

def PrimePowerBound (d : ℕ) (C : ℝ) (ρ : ℕ → ℕ → ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ e : ℕ, 0 < e →
    0 ≤ ρ p e ∧ ρ p e ≤ C/(p:ℝ)^(max 2 ((e+d-1)/d))

theorem crtDensity_bounds {d : ℕ} {C : ℝ} {ρ : ℕ → ℕ → ℝ} (hρ : PrimePowerBound d C ρ)
    (D : ℕ) : 0 ≤ crtDensity ρ D ∧ crtDensity ρ D ≤ densityWeight d C D := by
  have hterm (p : ℕ) (hp : p ∈ D.primeFactors) := by
    obtain ⟨hpr,hdiv,hD⟩ := Nat.mem_primeFactors.mp hp
    exact hρ p hpr _ (hpr.factorization_pos_of_dvd hD hdiv)
  exact ⟨prod_nonneg (fun p hp => (hterm p hp).1), prod_le_prod₀
    (fun p hp => (hterm p hp).1) (fun p hp => (hterm p hp).2)⟩

theorem dominated_crt_summable {d : ℕ} (hd : 0 < d) {C : ℝ} (hC : 0 ≤ C)
    {ρ : ℕ → ℕ → ℝ} (hρ : PrimePowerBound d C ρ) :
    Summable (fun D : ℕ => (D:ℝ)^(delta d) * crtDensity ρ D) :=
  Summable.of_nonneg_of_le (fun D => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (crtDensity_bounds hρ D).1) (fun D => mul_le_mul_of_nonneg_left (crtDensity_bounds hρ D).2
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (weighted_summable hd hC)

theorem dominated_crt_tail {d : ℕ} (hd : 0 < d) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ ρ : ℕ → ℕ → ℝ, PrimePowerBound d C ρ → ∀ T : ℕ, 0 < T →
      (∀ S : Finset ℕ, (∀ D ∈ S, T<D) → (∑ D ∈ S, crtDensity ρ D) ≤ K*(T:ℝ)^(-delta d)) ∧
      (∑' D : ℕ, if T<D then crtDensity ρ D else 0) ≤ K*(T:ℝ)^(-delta d) := by
  classical
  obtain ⟨K,hK,h⟩ := tail_bounds hd hC
  refine ⟨K,hK,fun ρ hρ T hT => ?_⟩
  have hf (S : Finset ℕ) (hs : ∀ D ∈ S, T<D) : (∑ D ∈ S, crtDensity ρ D) ≤ K*(T:ℝ)^(-delta d) :=
    (sum_le_sum (fun D _ => (crtDensity_bounds hρ D).2)).trans ((h T hT).1 S hs)
  refine ⟨hf, ?_⟩
  apply Real.tsum_le_of_sum_le (fun D => by split_ifs; exact (crtDensity_bounds hρ D).1; rfl)
  intro S
  rw [← sum_filter]
  exact hf _ (fun D hD => (mem_filter.mp hD).2)

end MaynardDensityTail

namespace MaynardMinorModel

open Finset MaynardDensityTail MaynardMinorCRT MaynardMinorBox
open MaynardLattice MaynardKernelReduction MaynardMinorIndex MaynardActualTypeIIBad

noncomputable section

def localConstant (n k θ : ℕ) : ℕ := 4*k + (n*θ)^2

variable {n k θ : ℕ} (hk : 1 ≤ k) (hn : 3*k < n) (hθ : 2 ≤ θ)
  (v : Fin (n-k) → Fin n → ℤ)

include hθ

theorem prime_count (p : ℕ) [hp : Fact p.Prime]
    (hv : LinearIndependent (ZMod p) (fun i j => (v i j:ZMod p))) :
    let hkn : k ≤ n := by omega
    (zeroes (forms hkn θ v) p).card ≤ localConstant n k θ * p^(2*(n-k)-2) := by
  intro hkn
  by_cases hdiv : p ∣ n*θ
  · have hpθ := Nat.le_of_dvd (show 0 < n*θ from Nat.mul_pos (by omega) (by omega)) hdiv
    have hpc : p^2 ≤ localConstant n k θ :=
      (Nat.pow_le_pow_left hpθ 2).trans (Nat.le_add_left ..)
    calc
      _ ≤ Fintype.card (Params (n-k) → ZMod p) := Finset.card_le_univ _
      _ = p^(2*(n-k)) := by simp [Params, ZMod.card, two_mul]
      _ = p^2 * p^(2*(n-k)-2) := by rw [← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ 2*(n-k))]
      _ ≤ _ := Nat.mul_le_mul_right _ hpc
  · rw [mod_p_count]
    exact (frozen_mod_p_bad_count p n k θ hk hn hdiv _ hv).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right ..))

private theorem prime_density (p : ℕ) [hp : Fact p.Prime]
    (hv : LinearIndependent (ZMod p) (fun i j => (v i j:ZMod p))) :
    density (forms (by omega : k ≤ n) θ v) p ≤ (localConstant n k θ : ℝ)/(p:ℝ)^2 := by
  rw [density_eq]
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := Nat.mul_le_mul_right (p^2) (prime_count hk hn hθ v p hv)
  rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ 2*(n-k))] at h
  rw [show Fintype.card (Params (n-k)) = 2*(n-k) by simp [Params,two_mul]]
  exact_mod_cast h

omit hθ in
private theorem power_density (p e : ℕ) [hp : Fact p.Prime] (he : 0 < e)
    (hv : LinearIndependent (ZMod p) (fun i j => (v i j:ZMod p))) :
    density (forms (by omega : k ≤ n) θ v) (p^e) ≤
      (localConstant n k θ : ℝ)/(p:ℝ)^(e ⌈/⌉ (2*k)) := by
  let A := zeroes (forms (by omega : k ≤ n) θ v) (p^e)
  let s := e ⌈/⌉ (2*k)
  have hs : s ≤ e := (ceilDiv_le_iff_le_mul (by omega : 0 < 2*k)).mpr
    (Nat.le_mul_of_pos_left _ (by omega))
  have h := prime_power_count (by omega : k ≤ n) θ v p e he hk (by omega) hv
  have hcard : A.card * p^s ≤ localConstant n k θ * (p^e)^(2*(n-k)) := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hp.out.pos e)
    calc
      _ = (p^e * A.card) * p^s := by rw [mul_assoc]
      _ ≤ ((p^e)^(2*(n-k)) * ((2*k) * p^(e-s))) * p^s := Nat.mul_le_mul_right _ h
      _ = p^e * ((2*k) * (p^e)^(2*(n-k))) := by
        rw [mul_assoc, mul_assoc, ← pow_add, Nat.sub_add_cancel hs]
        ring
      _ ≤ _ := by
        have hc : 2*k ≤ localConstant n k θ := (by omega : 2*k ≤ 4*k).trans (Nat.le_add_right ..)
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  rw [density_eq, Nat.cast_pow, show Fintype.card (Params (n-k)) = 2*(n-k) by simp [Params,two_mul]]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast hcard

theorem parameter_prime_power_bound
    (hv : ∀ p : ℕ, p.Prime → LinearIndependent (ZMod p) (fun i j => (v i j:ZMod p))) :
    PrimePowerBound (2*k) (localConstant n k θ : ℝ)
      (fun p e => density (forms (by omega : k ≤ n) θ v) (p^e)) := by
  intro p hp e he
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨density_nonneg _ _, ?_⟩
  change _ ≤ _ / (p : ℝ)^(max 2 (e ⌈/⌉ (2*k)))
  by_cases hs : e ⌈/⌉ (2*k) ≤ 2
  · rw [max_eq_left hs]
    exact (density_prime_pow_le _ hp he).trans (prime_density hk hn hθ v p (hv p hp))
  · rw [max_eq_right (le_of_not_ge hs)]
    exact power_density hk hn v p e he (hv p hp)

theorem parameter_density_tail :
    ∃ K : ℝ, 0 < K ∧ ∀ v : Fin (n-k) → Fin n → ℤ,
      (∀ p : ℕ, p.Prime → LinearIndependent (ZMod p) (fun i j => (v i j:ZMod p))) →
      ∀ T : ℕ, 0 < T → ∀ S : Finset ℕ, (∀ D ∈ S, T<D) →
        (∑ D ∈ S, density (forms (by omega : k ≤ n) θ v) D) ≤ K*(T:ℝ)^(-delta (2*k)) := by
  obtain ⟨K,hK,h⟩ := dominated_crt_tail (by omega : 0 < 2*k) (Nat.cast_nonneg (localConstant n k θ))
  refine ⟨K,hK,?_⟩
  intro w hw T hT S hS
  have hh := (h _ (parameter_prime_power_bound hk hn hθ w hw) T hT).1 S hS
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hh
  intro D hD
  exact density_prod _ (hT.trans (hS D hD))

theorem kernel_small_moduli :
    ∃ K : ℝ, 0 < K ∧ ∀ (U : Matrix (Fin k) (Fin n) ℤ)
      (B : Module.Basis (Fin (n-k)) ℤ U.mulVecLin.ker)
      (b : Params (n-k) → ℤ) (Y : Params (n-k) → ℕ)
      (T : ℕ), 0 < T → ∀ S : Finset ℕ, (∀ D ∈ S, T<D) → (∀ D ∈ S, ∀ i, D ≤ Y i) →
        ((pairs b Y S (fun D z => D ∣ minorGcd
          (rows (by omega : k ≤ n) θ (kernelColumns U B).col z))).card : ℝ) ≤
        K*(T:ℝ)^(-delta (2*k)) * ∏ i, (Y i:ℝ) := by
  classical
  obtain ⟨K,hK,h⟩ := parameter_density_tail hk hn hθ
  refine ⟨2^Fintype.card (Params (n-k)) * K, by positivity, ?_⟩
  intro U B b Y T hT S hS hY
  let w := (kernelColumns U B).col
  have hw (p : ℕ) (_ : p.Prime) : LinearIndependent (ZMod p) (fun i j => (w i j:ZMod p)) :=
    kernel_mod_independent p U B
  have hbound := polynomial_pairs_count _ b Y S (fun D hD => hT.trans (hS D hD)) hY
    (h w hw T hT S hS)
  simp only [divisibility, ← mul_assoc] at hbound
  exact hbound

end
end MaynardMinorModel
