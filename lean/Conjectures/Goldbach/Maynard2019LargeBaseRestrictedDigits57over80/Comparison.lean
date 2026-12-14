import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.Euler
import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.Profile

namespace LargeBaseDigits
noncomputable section
open Finset Filter Maynard2019PrimesMissingDecimalDigit
open scoped Classical

lemma mul_prod_primes_injOn {z_sep : ℕ} {D_set : Finset ℕ} {T_set : Finset (Finset ℕ)}
    (hD : ∀ d ∈ D_set, 1 ≤ d ∧ isRough z_sep d)
    (hT : ∀ T ∈ T_set, T ⊆ brunPrimes z_sep) :
    Set.InjOn (fun x : ℕ × Finset ℕ => x.1 * ∏ p ∈ x.2, p) ((D_set ×ˢ T_set : Finset _) : Set (ℕ × Finset ℕ)) := by
  intro x hx y hy heq
  rcases Finset.mem_product.mp hx with ⟨hxD, hxT⟩
  rcases Finset.mem_product.mp hy with ⟨hyD, hyT⟩
  dsimp only at heq
  have hx1 := (hD x.1 hxD).1; have hxr := (hD x.1 hxD).2
  have hy1 := (hD y.1 hyD).1; have hyr := (hD y.1 hyD).2
  have hxT' := hT x.2 hxT; have hyT' := hT y.2 hyT
  have hpx_pos : 0 < ∏ p ∈ x.2, p := Finset.prod_pos fun p hp => (mem_brunPrimes.mp (hxT' hp)).2.2.pos
  have hpy_pos : 0 < ∏ p ∈ y.2, p := Finset.prod_pos fun p hp => (mem_brunPrimes.mp (hyT' hp)).2.2.pos
  have hcop_x : Nat.Coprime x.1 (∏ p ∈ x.2, p) :=
    Nat.coprime_prod_right_iff.mpr fun p hp => by
      have hp_p := (mem_brunPrimes.mp (hxT' hp)).2.2
      have hp_lt := (mem_brunPrimes.mp (hxT' hp)).2.1
      exact (hp_p.coprime_iff_not_dvd.mpr fun hdvd => by have := hxr p hp_p hdvd; omega).symm
  have hcop_y : Nat.Coprime y.1 (∏ p ∈ y.2, p) :=
    Nat.coprime_prod_right_iff.mpr fun p hp => by
      have hp_p := (mem_brunPrimes.mp (hyT' hp)).2.2
      have hp_lt := (mem_brunPrimes.mp (hyT' hp)).2.1
      exact (hp_p.coprime_iff_not_dvd.mpr fun hdvd => by have := hyr p hp_p hdvd; omega).symm
  have hcop_xy : Nat.Coprime x.1 (∏ p ∈ y.2, p) :=
    Nat.coprime_prod_right_iff.mpr fun p hp => by
      have hp_p := (mem_brunPrimes.mp (hyT' hp)).2.2
      have hp_lt := (mem_brunPrimes.mp (hyT' hp)).2.1
      exact (hp_p.coprime_iff_not_dvd.mpr fun hdvd => by have := hxr p hp_p hdvd; omega).symm
  have hcop_yx : Nat.Coprime y.1 (∏ p ∈ x.2, p) :=
    Nat.coprime_prod_right_iff.mpr fun p hp => by
      have hp_p := (mem_brunPrimes.mp (hxT' hp)).2.2
      have hp_lt := (mem_brunPrimes.mp (hxT' hp)).2.1
      exact (hp_p.coprime_iff_not_dvd.mpr fun hdvd => by have := hyr p hp_p hdvd; omega).symm
  have hdvd1 : x.1 ∣ y.1 := hcop_xy.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right x.1 _)
  have hdvd2 : y.1 ∣ x.1 := hcop_yx.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right y.1 _)
  have h1 : x.1 = y.1 := Nat.dvd_antisymm hdvd1 hdvd2
  rw [h1] at heq
  have hprod : ∏ p ∈ x.2, p = ∏ p ∈ y.2, p := Nat.eq_of_mul_eq_mul_left (by omega) heq
  have h2 : x.2 = y.2 := prod_primes_injOn (fun p hp => (mem_brunPrimes.mp hp).2.2)
    (Finset.mem_powerset.mpr hxT') (Finset.mem_powerset.mpr hyT') hprod
  exact Prod.ext h1 h2


def multSum (X d : ℕ) (f : ℕ → ℝ) := ∑ x ∈ (range X).filter (fun x => d ∣ x), f x

def indexRow (X d : ℕ) := (range X).filter (fun n => d*n < X)

lemma multSum_expand {X d : ℕ} (hd : 1 ≤ d) (f : ℕ → ℝ) :
    multSum X d f = ∑ n ∈ indexRow X d, f (d*n) := by
  symm
  refine sum_bij (fun n _ => d*n) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    exact mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp hn).2,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  · intro x hx
    obtain ⟨h1,n,rfl⟩ := mem_filter.mp hx
    have h2 := mem_range.mp h1
    exact ⟨n,mem_filter.mpr ⟨mem_range.mpr ((Nat.le_mul_of_pos_left n hd).trans_lt h2),h2⟩,rfl⟩

lemma multSum_factor {X d : ℕ} (hd : 1 ≤ d) (f : ℕ → ℝ) (p : ℕ) :
    multSum X (d*p) f = ∑ n ∈ indexRow X d, if p ∣ n then f (d*n) else 0 := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun n _ => d*n) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp h1).2,mul_dvd_mul_left d h2⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  · intro x hx
    obtain ⟨h1,n,rfl⟩ := mem_filter.mp hx
    have h2 := mem_range.mp h1
    rw [mul_assoc] at h2
    exact ⟨p*n,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      ((Nat.le_mul_of_pos_left (p*n) hd).trans_lt h2),h2⟩,dvd_mul_right _ _⟩,(mul_assoc d p n).symm⟩

lemma siftSum_expand {X d z : ℕ} (hz : 3 ≤ z) (f : ℕ → ℝ) :
    siftSum f X d z = ∑ n ∈ indexRow X d, (if isRough z n then (1:ℝ) else 0)*f (d*n) := by
  have he : siftSet X d z = (indexRow X d).filter (isRough z) := by
    ext n
    rw [mem_siftSet,mem_filter,indexRow,mem_filter,mem_range]
    refine ⟨fun h => ⟨⟨h.2.1,h.2.2.1⟩,h.2.2.2⟩,?_⟩
    rintro ⟨⟨h₁,h₂⟩,hr⟩
    refine ⟨?_,h₁,h₂,hr⟩
    by_contra! hh
    have hh' := hr 2 Nat.prime_two (by rw [show n = 0 by omega];exact dvd_zero _)
    omega
  simp only [siftSum,he,sum_filter,ite_mul,one_mul,zero_mul]

def signedCount (S : Finset (Finset ℕ)) (g : Finset ℕ → ℕ) (F : ℕ → ℝ) :=
  ∑ T ∈ S, (-1:ℝ)^(g T) * F (∏ p ∈ T, p)

def upperBrun (C z b : ℕ) (F : ℕ → ℝ) :=
  signedCount (brunUpperSets C z b) card F

def errBrun (C z b : ℕ) (F : ℕ → ℝ) :=
  ∑ j : Fin (brunNumBlocks z), signedCount (brunErrSets C z b j)
    (fun T => (T \ brunDyadicBlock C z j.1).card) F

def onMult (X d : ℕ) (f : ℕ → ℝ) (p : ℕ) := multSum X (d*p) f

lemma signedCount_mult {X d : ℕ} (hd : 1 ≤ d) (f : ℕ → ℝ)
    (S : Finset (Finset ℕ)) (g : Finset ℕ → ℕ) :
    signedCount S g (onMult X d f) =
      ∑ n ∈ indexRow X d, (∑ T ∈ S, if (∏ p ∈ T, p) ∣ n then (-1:ℝ)^(g T) else 0) * f (d*n) := by
  unfold signedCount onMult
  simp_rw [multSum_factor hd, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun T _ => by split <;> simp_all

theorem sandwich_mult {X d C z b : ℕ} (hd : 1 ≤ d) (hc : 2 ≤ C) (hz : 3 ≤ z)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    upperBrun C z b (onMult X d f) - errBrun C z b (onMult X d f) ≤ siftSum f X d z ∧
      siftSum f X d z ≤ upperBrun C z b (onMult X d f) := by
  unfold upperBrun errBrun
  simp_rw [signedCount_mult hd,siftSum_expand hz]
  rw [sum_comm (s:=univ),← sum_sub_distrib]
  constructor
  · refine sum_le_sum fun n _ => ?_
    rw [← sum_mul,← sub_mul]
    exact mul_le_mul_of_nonneg_right (brun_indicator_sandwich hc (by omega)).1 (hf _)
  · refine sum_le_sum fun n _ => ?_
    exact mul_le_mul_of_nonneg_right (brun_indicator_sandwich hc (by omega)).2 (hf _)

def allErr (C z b : ℕ) :=
  (univ : Finset (Fin (brunNumBlocks z))).biUnion (brunErrSets C z b)

def errorList (S : Finset (Finset ℕ)) (d : ℕ) (r : ℕ → ℝ) :=
  ∑ T ∈ S, r (d*∏ p ∈ T, p)

lemma signed_error {M : ℝ} {X d : ℕ} (S : Finset (Finset ℕ)) (g : Finset ℕ → ℕ)
    {r f : ℕ → ℝ} (h : ∀ p, |multSum X p f - M/p| ≤ r p) :
    |signedCount S g (onMult X d f) - M/d * signedCount S g (fun p => 1/p)| ≤
      errorList S d r := by
  rw [signedCount,signedCount,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun T _ => ?_
  rw [onMult,show (M/(d:ℝ))*((-1:ℝ)^(g T)*(1/(↑(∏ p ∈ T, p : ℕ):ℝ))) =
    (-1:ℝ)^(g T)*(M/↑(d*∏ p ∈ T,p:ℕ)) by
      rw [Nat.cast_mul];simp only [div_eq_mul_inv,mul_inv];ring,
    ← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact h _

lemma sandwich_error {X d C z b : ℕ} (hd : 1 ≤ d) (hc : 2 ≤ C) (hz : 3 ≤ z)
    {M : ℝ} {r f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : ∀ p, |multSum X p f - M/p| ≤ r p) :
    let U := M/d * upperBrun C z b (fun p => 1/p)
    let E := M/d * errBrun C z b (fun p => 1/p)
    let R := errorList (brunUpperSets C z b) d r
    let R' := errorList (allErr C z b) d r
    U - E - R - R' ≤ siftSum f X d z ∧ siftSum f X d z ≤ U + R := by
  intro U E R R'
  obtain ⟨h1,h2⟩ := sandwich_mult (X:=X) (b:=b) hd hc hz f hf
  have hu : |upperBrun C z b (onMult X d f) - U| ≤ R := signed_error _ _ h
  have he : |errBrun C z b (onMult X d f) - E| ≤ R' := by
    unfold E errBrun R' errorList allErr
    rw [mul_sum,← sum_sub_distrib,sum_biUnion (brunErrSets_pairwiseDisjoint C z b)]
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun _ _ => signed_error _ _ h
  exact ⟨by linarith [(abs_le.mp hu).1,(abs_le.mp he).2],by linarith [(abs_le.mp hu).2]⟩

lemma upper_main {C z b : ℕ} (hc : 2 ≤ C) (hz : 100 ≤ z) (hb : 7 ≤ b)
    (hblk : ∀ j : Fin (brunNumBlocks z), ∑ p ∈ brunDyadicBlock C z j.1, (1:ℝ)/p ≤ 2) :
    upperBrun C z b (fun p => 1/p) ≤ 20 / Real.log ((↑(z-1:ℕ):ℝ)/10) := by
  simpa only [upperBrun,signedCount,Nat.cast_prod,mul_one_div] using
    brun_upper_main_sum_le hc hz hb hblk

lemma err_main {C z b : ℕ} (hc : 20 ≤ C) (hz : 10000 ≤ z) (hcz : C ≤ z) (hb : 7 ≤ b)
    (hblk : ∀ j : Fin (brunNumBlocks z), ∑ p ∈ brunDyadicBlock C z j.1, (1:ℝ)/p ≤ 2) :
    errBrun C z b (fun p => 1/p) ≤ 10^4 * ((1:ℝ)/4)^b / Real.log z := by
  simpa only [errBrun,signedCount,Nat.cast_prod,mul_one_div] using
    brun_err_main_sum_le hc hz hcz hb hblk

lemma allErr_subset (C z b : ℕ) : allErr C z b ⊆ brunUpperSets C z b := by
  intro T hT
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hT
  obtain ⟨hs,he⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hs,?_⟩
  intro i
  rcases lt_trichotomy i j with h | rfl | h
  · rw [he.1 i h,card_empty];exact Nat.zero_le _
  · exact he.2.1.le
  · exact he.2.2 i h

def bundleErr (C z b d : ℕ) (r : ℕ → ℝ) := errorList (brunUpperSets C z b) d r

structure BrunPair (X : ℕ) (M : ℝ) (f g r : ℕ → ℝ) : Prop where
  mass : 0 ≤ M
  fp : ∀ n, 0 ≤ f n
  gp : ∀ n, 0 ≤ g n
  fbound : ∀ p, |multSum X p f - M/p| ≤ r p
  gbound : ∀ p, |multSum X p g - M/p| ≤ r p

lemma BrunPair.pos {X : ℕ} {M : ℝ} {f g r : ℕ → ℝ} (P : BrunPair X M f g r) (n : ℕ) :
    0 ≤ r n := (abs_nonneg _).trans (P.fbound n)

lemma pair_rough_error {X d C z b : ℕ} {M : ℝ} {f g r : ℕ → ℝ} (P : BrunPair X M f g r)
    (hd : 1 ≤ d) (hc : 2 ≤ C) (hz : 3 ≤ z) :
    |siftSum f X d z - siftSum g X d z| ≤
      M/d * errBrun C z b (fun p => 1/p) + 3 * bundleErr C z b d r := by
  obtain ⟨h₁,h₂⟩ := sandwich_error (b:=b) hd hc hz P.fp P.fbound
  obtain ⟨h₃,h₄⟩ := sandwich_error (b:=b) hd hc hz P.gp P.gbound
  have hle : errorList (allErr C z b) d r ≤ errorList (brunUpperSets C z b) d r :=
    sum_le_sum_of_subset_of_nonneg (allErr_subset C z b) (fun _ _ _ => P.pos _)
  rw [bundleErr,abs_le]
  constructor <;> linarith

lemma pair_rough_upper {X d C z b : ℕ} {M : ℝ} {f g r : ℕ → ℝ} (P : BrunPair X M f g r)
    (hd : 1 ≤ d) (hc : 2 ≤ C) (hz : 3 ≤ z) :
    siftSum f X d z + siftSum g X d z ≤
      2 * (M/d * upperBrun C z b (fun p => 1/p)) + 2 * bundleErr C z b d r := by
  have h₁ := (sandwich_error (b:=b) hd hc hz P.fp P.fbound).2
  have h₂ := (sandwich_error (b:=b) hd hc hz P.gp P.gbound).2
  unfold bundleErr
  linarith

lemma brun_prod_limit {C z b : ℕ} (hc : 2 ≤ C) (hz : 2 ≤ z)
    {T : Finset ℕ} (ht : T ∈ brunUpperSets C z b) :
    (↑(∏ p ∈ T, p:ℕ):ℝ) ≤ (↑(∏ p ∈ brunPrimes C, p:ℕ):ℝ) * (z:ℝ)^(4*b+8) := by
  obtain ⟨h1,h2⟩ := mem_filter.mp ht
  apply (prod_le_of_card_blocks_le hc hz (mem_powerset.mp h1) h2).trans
  have hs : brunBaseBlock C z ⊆ brunPrimes C := by
    intro p hp
    obtain ⟨h3,h4⟩ := mem_filter.mp hp
    obtain ⟨ht',_,hp'⟩ := mem_brunPrimes.mp h3
    exact mem_brunPrimes.mpr ⟨ht',h4,hp'⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (Nat.le_of_dvd (prod_pos (fun p hp => (mem_brunPrimes.mp hp).2.2.pos))
    (prod_dvd_prod_of_subset _ _ _ hs))

lemma bundle_aggregate {C z b D L : ℕ} (hc : 2 ≤ C) (hz : 2 ≤ z)
    (hs : (D:ℝ)*(↑(∏ p ∈ brunPrimes C, p:ℕ):ℝ)*(z:ℝ)^(4*b+8) ≤ L)
    {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) {J : Finset ℕ}
    (hj : ∀ d ∈ J, 1 ≤ d ∧ d ≤ D ∧ isRough z d) :
    (∑ d ∈ J, bundleErr C z b d r) ≤ ∑ n ∈ Icc 1 L, r n := by
  let S := brunUpperSets C z b
  let P (x : ℕ × Finset ℕ) := x.1 * ∏ p ∈ x.2, p
  have ht : ∀ T ∈ S, T ⊆ brunPrimes z := fun T hT => mem_powerset.mp (mem_filter.mp hT).1
  have hi : Set.InjOn P ↑(J ×ˢ S) :=
    mul_prod_primes_injOn (fun d hd => ⟨(hj d hd).1,(hj d hd).2.2⟩) ht
  have hsub : (J ×ˢ S).image P ⊆ Icc 1 L := by
    intro n hn
    obtain ⟨⟨d,T⟩,h,rfl⟩ := mem_image.mp hn
    obtain ⟨hd,hT⟩ := mem_product.mp h
    obtain ⟨h1,h2,_⟩ := hj d hd
    refine mem_Icc.mpr ⟨Nat.mul_pos h1
      (prod_pos (fun p hp => (mem_brunPrimes.mp (ht T hT hp)).2.2.pos)),?_⟩
    apply Nat.cast_le (α:=ℝ) |>.mp
    dsimp only [P]
    rw [Nat.cast_mul]
    rw [mul_assoc] at hs
    exact (mul_le_mul (Nat.cast_le.mpr h2) (brun_prod_limit hc hz hT)
      (by positivity) (by positivity)).trans hs
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hr n))
  rw [sum_image hi,sum_product]
  exact le_rfl

def positivePart (q m k n : ℕ) : ℝ :=
  if n.Coprime q then indSet (digits q m k) n else density q m k

def modelPart (q m k _n : ℕ) := density q m k

def commonMass (q m k : ℕ) := density q m k * (↑(q^k:ℕ):ℝ)

def sieveResidual (q m k d : ℕ) := |unitWeight q m k d 0| + density q m k

lemma supported_mult (q m k d : ℕ) :
    multSum (q^k) d (positivePart q m k) - multSum (q^k) d (modelPart q m k) =
      unitWeight q m k d 0 := by
  have hEq : ((range (q^k)).filter (fun n => d ∣ n)).filter (fun n => n.Coprime q) =
      (range (q^k)).filter (fun n : ℕ => n.Coprime q ∧ (d:ℤ) ∣ (n:ℤ) - 0) := by
    ext n
    simp only [mem_filter,sub_zero,Int.natCast_dvd_natCast]
    tauto
  rw [multSum,multSum,← sum_sub_distrib,unitWeight,← hEq]
  conv_rhs => rw [sum_filter]
  refine sum_congr rfl fun n _ => ?_
  simp only [positivePart,modelPart,discrepancy,oneWeight,mul_one]
  split_ifs <;> ring

lemma row_card {X d : ℕ} (hx : 0 < X) (hd : 1 ≤ d) : (indexRow X d).card = (X-1)/d + 1 := by
  have he : indexRow X d = range ((X-1)/d+1) := by
    ext n
    rw [indexRow,mem_filter,mem_range,mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hd,mul_comm n]
    have hle := Nat.le_mul_of_pos_left n hd
    omega
  rw [he,card_range]

lemma model_error {q m k : ℕ} (hq : 1 < q) (hm : 2 ≤ m) (d : ℕ) :
    |multSum (q^k) d (modelPart q m k) - commonMass q m k/d| ≤ density q m k := by
  have hdp : 0 ≤ density q m k := by
    have := localFactor_pos hq hm;unfold density;positivity
  let X := q^k
  have hx : 0 < X := by unfold X;positivity
  by_cases hd : d = 0
  · subst d
    have he : (range (q^k)).filter (fun n => 0 ∣ n) = {0} := by
      ext n
      rw [mem_filter,mem_range,mem_singleton,zero_dvd_iff]
      exact ⟨fun h => h.2,fun h => ⟨by rw [h];exact hx,h⟩⟩
    rw [multSum,he,sum_singleton]; simp [modelPart,abs_of_nonneg hdp]
  have hd1 : 1 ≤ d := by omega
  rw [multSum_expand hd1]
  simp only [modelPart,sum_const,nsmul_eq_mul,commonMass]
  rw [row_card (X:=q^k) hx hd1]
  have h1 : X ≤ d * ((X-1)/d+1) := by have := Nat.lt_mul_div_succ (X-1) hd1;omega
  have h2 : d * ((X-1)/d+1) ≤ X+d := by
    rw [mul_add,mul_one]
    have := Nat.mul_div_le (X-1) d
    omega
  have h1' : (X:ℝ) ≤ d*(↑((X-1)/d+1:ℕ):ℝ) := by exact_mod_cast h1
  have h2' : (d:ℝ)*(↑((X-1)/d+1:ℕ):ℝ) ≤ X+d := by exact_mod_cast h2
  change |(↑((X-1)/d+1:ℕ):ℝ) * density q m k - density q m k * (X:ℝ) / d| ≤ _
  rw [sub_div' (by positivity : (d:ℝ) ≠ 0)]
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<d),div_le_iff₀ (by positivity),abs_le]
  constructor <;> nlinarith only [mul_le_mul_of_nonneg_right h1' hdp,
    mul_le_mul_of_nonneg_right h2' hdp,mul_nonneg (Nat.cast_nonneg d) hdp]

lemma actual_pair {q m : ℕ} (hq : 1 < q) (hm : 2 ≤ m) (k : ℕ) :
    BrunPair (q^k) (commonMass q m k) (positivePart q m k) (modelPart q m k)
      (sieveResidual q m k) := by
  have hdp : 0 ≤ density q m k := by
    have := localFactor_pos hq hm;unfold density;positivity
  refine ⟨mul_nonneg hdp (by positivity),fun n => ?_,fun _ => hdp,fun d => ?_,fun d => ?_⟩
  · unfold positivePart indSet
    split
    · split <;> norm_num
    · exact hdp
  · rw [sieveResidual,← supported_mult]
    exact (abs_sub_le _ _ _).trans (add_le_add le_rfl (model_error hq hm _))
  · exact (model_error hq hm _).trans (le_add_of_nonneg_left (abs_nonneg _))

lemma positive_sift {q m z d X k : ℕ} (hq : 0 < q) (hz : q < z) (hd : isRough z d) :
    siftSum (discrepancy q m k) X d z =
      siftSum (positivePart q m k) X d z - siftSum (modelPart q m k) X d z := by
  rw [siftSum,siftSum,siftSum,← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  have h := rough_coprime hq hz (rough_product.mpr ⟨hd,(mem_siftSet.mp hn).2.2.2⟩)
  rw [positivePart,ite_eq_left h,modelPart,discrepancy,oneWeight,mul_one]

lemma positive_sift_abs {q m z z' d X k : ℕ} (hq : 1 < q) (hm : 2 ≤ m)
    (hz : q < z) (hz' : z ≤ z') (hd : isRough z d) :
    ∑ n ∈ siftSet X d z', |discrepancy q m k (d*n)| ≤
      siftSum (positivePart q m k) X d z + siftSum (modelPart q m k) X d z := by
  refine (sum_le_sum_of_subset_of_nonneg (siftSet_subset_of_le hz') fun _ _ _ => abs_nonneg _).trans ?_
  rw [siftSum,siftSum,← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  have h := rough_coprime (by omega : 0 < q) hz (rough_product.mpr ⟨hd,(mem_siftSet.mp hn).2.2.2⟩)
  have hP := actual_pair hq hm k
  have he : discrepancy q m k (d*n) = positivePart q m k (d*n) - modelPart q m k (d*n) := by
    rw [positivePart,ite_eq_left h,modelPart,discrepancy,oneWeight,mul_one]
  rw [he]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hP.fp _),abs_of_nonneg (hP.gp _)])

def sieveMass (q m k : ℕ) := localFactor q m / Real.log q * (m:ℝ)^k

lemma average_mass {q : ℕ} (hq : 1 < q) (m k : ℕ) :
    commonMass q m k / Real.log (↑(q^k:ℕ):ℝ) = sieveMass q m k / k := main_scale hq k

lemma sieveMass_pos {q m : ℕ} (hq : 1 < q) (hm : 2 ≤ m) (k : ℕ) : 0 < sieveMass q m k := by
  have hp := localFactor_pos hq hm
  have hl := Real.log_pos (show (1:ℝ) < q by exact_mod_cast hq)
  unfold sieveMass
  positivity

end
end LargeBaseDigits
