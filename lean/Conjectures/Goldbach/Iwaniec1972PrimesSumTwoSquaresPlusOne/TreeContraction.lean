import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.GlobalContraction
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.SmallCutoff

open Filter Finset Real
namespace IwaniecShift

noncomputable def treeWeight (b : Bool) (y : ℝ) (z : ℕ) :=
  let L := 1+log y
  let r := log z/L
  (if b then min (1/2) r else r)/sqrt L

noncomputable def nextPrimes (b : Bool) (y : ℝ) (z : ℕ) : Finset ℕ :=
  (inertPrimes z).filter fun p => b = false ∨ (p:ℝ)^2 < y

theorem child_valid {b : Bool} {y : ℝ} {z p : ℕ}
    (valid : b = false → (z:ℝ) ≤ y) (hp : p ∈ nextPrimes b y z) :
    2 ≤ p ∧ 1 ≤ y/p ∧ ((!b) = false → (p:ℝ) ≤ y/p) := by
  obtain ⟨hp,hb⟩ := mem_filter.mp hp
  have h2 := (mem_filter.mp hp).2.1.two_le
  have h2' : (2:ℝ) ≤ p := by exact_mod_cast h2
  have hpos : 0 < (p:ℝ) := by linarith
  have hpz : (p:ℝ) ≤ z := by exact_mod_cast (mem_range.mp (mem_filter.mp hp).1).le
  have hpy : (p:ℝ) ≤ y := by
    rcases hb with h | h
    · exact hpz.trans (valid h)
    · nlinarith
  refine ⟨h2,(one_le_div hpos).mpr hpy,?_⟩
  cases b with
  | false => simp
  | true =>
    simp only [Bool.not_true,reduceCtorEq,false_or,true_implies] at hb ⊢
    apply (le_div_iff₀ hpos).mpr
    nlinarith

theorem treeWeight_nonneg {b : Bool} {y : ℝ} {z : ℕ} (hy : 1 ≤ y) (hz : 1 ≤ z) :
    0 ≤ treeWeight b y z := by
  have hl := Real.log_nonneg hy
  have hz' := Real.log_nonneg (show (1:ℝ) ≤ z by exact_mod_cast hz)
  unfold treeWeight
  split_ifs <;> positivity

private theorem weight_kernel (b : Bool) {y : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hy : (p:ℝ) ≤ y) :
    treeWeight b (y/p) p =
      profile b (sieveCoordinate (1+log y) p) / sqrt ((1+log y)-log p) := by
  have h1 : 1 < (p:ℝ) := by exact_mod_cast (show 1<p by omega)
  have h0 := zero_lt_one.trans h1
  have hl := log_pos h1
  have hy0 := h0.trans_le hy
  have hly := log_le_log h0 hy
  let L := 1+log y
  have hd : 0 < L-log p := by dsimp [L]; linarith
  have hcoord : (sieveCoordinate L p)^2 = (L-log p)/log p := by
    unfold sieveCoordinate
    rw [←div_sub_one hl.ne',Real.sq_sqrt (by rw [div_sub_one hl.ne']; positivity)]
  unfold treeWeight
  rw [Real.log_div hy0.ne' h0.ne',show 1+(log y-log p) = L-log p by dsimp [L]; ring]
  change (if b then min (1/2) (log p/(L-log p)) else _) / _ = profile b (sieveCoordinate L p) / _
  congr 1
  cases b with
  | false => simp [profile,hcoord]
  | true =>
    simp only [ite_true,profile,hcoord]
    by_cases h : 2 ≤ (L-log p)/log p
    · rw [max_eq_right h,min_eq_right]
      · simp
      · apply (div_le_div_iff₀ hd (by norm_num : (0:ℝ)<2)).mpr
        linarith only [(le_div_iff₀ hl).mp h]
    · rw [max_eq_left (le_of_not_ge h),min_eq_left]
      apply (div_le_div_iff₀ (by norm_num : (0:ℝ)<2) hd).mpr
      linarith only [(div_le_iff₀ hl).mp (le_of_not_ge h)]

theorem tree_contraction : ∃ m : ℕ, 2 ≤ m ∧ ∀ (b : Bool) (y : ℝ) (z : ℕ),
    1 ≤ y → 2 ≤ z → (b = false → (z:ℝ) ≤ y) →
    ∑ p ∈ (nextPrimes b y z).filter (m < ·), treeWeight (!b) (y/p) p / ((p:ℝ)-1) ≤
      (39/40:ℝ)*treeWeight b y z := by
  obtain ⟨M,H⟩ := global_contraction
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨m,hm,hM⟩ := ((eventually_ge_atTop (2:ℕ)).and (ht.eventually_ge_atTop M)).exists
  refine ⟨m,hm,?_⟩
  intro b y z hy hz valid
  let S := (nextPrimes b y z).filter (m < ·)
  change ∑ p ∈ S, _ ≤ _
  by_cases hem : S.Nonempty
  · let n := S.max' hem
    have hn : n ∈ S := S.max'_mem hem
    obtain ⟨hn',hmn⟩ := mem_filter.mp hn
    obtain ⟨hnp,hncase⟩ := mem_filter.mp hn'
    obtain ⟨hn2,hny,_⟩ := child_valid valid hn'
    have hn1 : 1 < (n:ℝ) := by exact_mod_cast (show 1<n by omega)
    have hn0 := zero_lt_one.trans hn1
    have hny' : (n:ℝ) ≤ y := (one_le_div hn0).mp hny
    have hnz : (n:ℝ) ≤ z := by exact_mod_cast (mem_range.mp (mem_filter.mp hnp).1).le
    let L := 1+log y
    have hlpos : 0 < L := by have := log_nonneg hy; dsimp [L]; linarith
    have hns := log_pos hn1
    have hnsz := log_le_log hn0 hnz
    have hgap : log n + 1 ≤ L := by have := log_le_log hn0 hny'; dsimp [L]; linarith
    have hupper (h : (!b) = false) : 2*log n ≤ L := by
      cases b with
      | false => simp at h
      | true =>
        have hh : (n:ℝ)^2 < y := hncase.resolve_left (by decide)
        have ha := log_le_log (by positivity : 0<(n:ℝ)^2) hh.le
        rw [Real.log_pow] at ha
        norm_num1 at ha
        dsimp [L]; linarith
    let W (p : ℕ) := profile (!b) (sieveCoordinate L p)/sqrt (L-log p)
    have hpW (p : ℕ) : 0 ≤ primeDensity p*W p := by
      unfold primeDensity W profile
      split_ifs <;> simp_all only [zero_mul] <;>
        first | positivity | (have h := (show p.Prime ∧ p % 4 = 3 by assumption).1.one_lt
                              have : (1:ℝ) < p := by exact_mod_cast h
                              positivity)
    have heq (p : ℕ) (h : p ∈ S) : treeWeight (!b) (y/p) p/((p:ℝ)-1) = primeDensity p*W p := by
      obtain ⟨h,_⟩ := mem_filter.mp h
      obtain ⟨h2,hy',_⟩ := child_valid valid h
      have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0<p by omega)
      have hpp := (mem_filter.mp (mem_filter.mp h).1).2
      rw [weight_kernel (!b) h2 ((one_le_div hp0).mp hy')]
      simp [primeDensity,hpp,W,L,div_eq_mul_inv,mul_comm]
    have hsum := H (!b) m n L hm hmn.le hM hgap hupper
    have hcoord : 1+(sieveCoordinate L n)^2 = L/log n := by
      unfold sieveCoordinate
      rw [Real.sq_sqrt (sub_nonneg.mpr ((one_le_div hns).mpr (by linarith)))]; ring
    have hfac : log n/L ≤ (if b then min (1/2) (log z/L) else log z/L) := by
      have hzratio := div_le_div_of_nonneg_right hnsz hlpos.le
      cases b with
      | false => exact hzratio
      | true => exact le_min ((div_le_iff₀ hlpos).mpr (by linarith only [hupper rfl])) hzratio
    calc
      _ = ∑ p ∈ S, primeDensity p*W p := sum_congr rfl heq
      _ ≤ ∑ p ∈ Ioc m n, primeDensity p*W p := sum_le_sum_of_subset_of_nonneg
        (fun p hp => mem_Ioc.mpr ⟨(mem_filter.mp hp).2,S.le_max' _ hp⟩) (fun p _ _ => hpW p)
      _ ≤ _ := hsum
      _ = (39/40)*(log n/L)/sqrt L := by rw [hcoord]; simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring
      _ ≤ _ := by
        unfold treeWeight
        change _ ≤ (39/40)*((if b then min (1/2) (log z/L) else log z/L)/sqrt L)
        exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by norm_num : (0:ℝ)≤39/40)) (sqrt_nonneg L))).trans_eq (mul_div_assoc ..)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hem,sum_empty]
    exact mul_nonneg (by norm_num) (treeWeight_nonneg hy (by omega))

end IwaniecShift
