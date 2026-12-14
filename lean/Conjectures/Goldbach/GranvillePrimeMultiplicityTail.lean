import Mathlib
open Finset
namespace GranPrimeMult

private lemma shiftOne (f : ℕ → ℝ) (n : ℕ) :
    ∑ x ∈ Icc 1 n, f x = ∑ i ∈ range n, f (i+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), sum_range_succ, ih]

private lemma telesc (J n : ℕ) :
    (∑ p ∈ Icc 2 (n+1), (((J/(p-1):ℕ):ℝ) - ((J/p:ℕ):ℝ))) =
      J - ((J/(n+1):ℕ):ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),ih,Nat.add_sub_cancel]
    ring

theorem repeatMean (J : ℕ) :
    (∑ u ∈ Finset.Icc 1 J, ((ArithmeticFunction.cardFactors u : ℝ) - u.primeFactors.card)) ≤ (J:ℝ) := by
  let P := (Icc 2 (J+1)).filter Nat.Prime
  let F (u p : ℕ) := (u.factorization p : ℝ) - (if p ∣ u then (1:ℝ) else 0)
  let D (p : ℕ) := ((J/(p-1):ℕ):ℝ) - ((J/p:ℕ):ℝ)
  have line (u : ℕ) (hu : u ∈ Icc 1 J) :
      (ArithmeticFunction.cardFactors u : ℝ) - u.primeFactors.card = ∑ p ∈ P, F u p := by
    obtain ⟨a,b⟩ := mem_Icc.mp hu
    have sub : u.primeFactors ⊆ P := by
      intro p hp
      obtain ⟨p1,p2,_⟩ := Nat.mem_primeFactors.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨p1.two_le, (Nat.le_of_dvd a p2).trans (by omega)⟩,p1⟩
    rw [← sum_subset sub (f:= F u) (by
      intro p hp hn
      have nd : ¬p ∣ u := fun h => hn (Nat.mem_primeFactors.mpr
        ⟨(mem_filter.mp hp).2,h,by omega⟩)
      simp [F,nd,Nat.factorization_eq_zero_of_not_dvd nd])]
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization,Finsupp.sum,Nat.support_factorization,
      Nat.cast_sum]
    unfold F
    rw [sum_sub_distrib, sum_congr rfl (show ∀ p ∈ u.primeFactors,
      (if p ∣ u then (1:ℝ) else 0) = 1 from fun p hp =>
      ite_eq_left (Nat.mem_primeFactors.mp hp).2.1),sum_const,nsmul_eq_mul,mul_one]
  have col (p : ℕ) (hp : p ∈ P) : ∑ u ∈ Icc 1 J, F u p ≤ D p := by
    rw [shiftOne (fun u => F u p)]
    unfold F D
    rw [sum_sub_distrib,← Nat.cast_sum,← Nat.factorization_prod_apply
      (g:=fun i : ℕ => i+1) (by intros;omega),← Nat.factorial_eq_prod_range_add_one,
      ← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.card_multiples]
    apply sub_le_sub _ le_rfl
    exact_mod_cast Nat.factorization_factorial_le_div_pred (mem_filter.mp hp).2 J
  rw [sum_congr rfl line,sum_comm]
  calc
    _ ≤ ∑ p ∈ P, D p := sum_le_sum col
    _ ≤ ∑ p ∈ Icc 2 (J+1), D p := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
      intro p hp _
      have l := (mem_Icc.mp hp).1
      apply sub_nonneg.mpr
      exact_mod_cast Nat.div_le_div_left (Nat.sub_le p 1) (by omega : 0 < p-1))
    _ ≤ _ := by unfold D; rw [telesc]; simp

end GranPrimeMult


open Finset Filter
namespace GranPrimeMult

lemma largePrimes {N B : ℝ} {u : ℕ} (hb : 0 < B) (hn : 1 < N)
    (hbn : B^4 < N) (hu : 1 ≤ u) (ub : (u:ℝ) ≤ B*N) :
    u.primeFactors.card ≤ ((Nat.primesLE ⌊N ^ (1 / 4 : ℝ)⌋₊).filter (fun p => p ∣ u)).card + 4 := by
  let y := N ^ (1 / 4 : ℝ)
  let s := (Nat.primesLE ⌊y⌋₊).filter (fun p => p ∣ u)
  let t := u.primeFactors \ s
  have hd : (∏ p ∈ t, p) ∣ u :=
    (prod_dvd_prod_of_subset _ _ _ (sdiff_subset : t ⊆ u.primeFactors)).trans (Nat.prod_primeFactors_dvd _)
  have a : (∏ p ∈ t, (p:ℝ)) ≤ u := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd hu hd)
  have hY : y^4 = N := by
    unfold y
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ N)]
    norm_num
  have hy : 1 ≤ y := Real.one_le_rpow hn.le (by norm_num)
  have b : B < y := by
    by_contra! h
    have := pow_le_pow_left₀ (by linarith : 0 ≤ y) h 4
    linarith
  have small : t.card ≤ 4 := by
    by_contra! h
    have lo : y ^ t.card ≤ ∏ p ∈ t, (p:ℝ) := by
      rw [← prod_const]
      apply prod_le_prod₀ (fun _ _ => by linarith)
      intro p hp
      obtain ⟨hp,hs⟩ := mem_sdiff.mp hp
      obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
      by_contra! lt
      exact hs (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor lt.le,pr⟩,dv⟩)
    have v : y^5 ≤ B*N := (pow_le_pow_right₀ hy h).trans (lo.trans (a.trans ub))
    rw [pow_succ,hY,mul_comm] at v
    exact (mul_lt_mul_of_pos_right b (by linarith : 0 < N)).not_ge v
  have hsub : u.primeFactors ⊆ s ∪ t := by
    intro p hp
    by_cases h : p ∈ s
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hp,h⟩)
  exact (card_le_card hsub).trans ((card_union_le s t).trans (Nat.add_le_add_left small _))

end GranPrimeMult

open GranPrimeMult





theorem Conjectures.Goldbach.GranvillePrimeMultiplicityTail : (by
  classical
  exact (
      ∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ N : ℝ in Filter.atTop,
          let J := ⌊B * N⌋₊
          let w := fun u : ℕ => (((Nat.primesLE ⌊N ^ (1 / 4 : ℝ)⌋₊).filter
            (fun p => p ∣ u)).card : ℝ)
          let μ := (∑ u ∈ Finset.Icc 1 J, w u) / (J : ℝ)
          0 < J ∧ |μ - Real.log (Real.log N)| ≤ C ∧
          (∑ u ∈ Finset.Icc 1 J, (w u - μ) ^ 2) / (J : ℝ) ≤ C * Real.log (Real.log N)
    ) →
    let bad := fun (B δ N : ℝ) => ((Finset.Icc 1 ⌊B * N⌋₊).filter (fun u : ℕ =>
      (1 + δ) * Real.log (Real.log N) < (ArithmeticFunction.cardFactors u : ℝ))).card
    (∀ (B δ : ℝ), 0 < B → 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in Filter.atTop,
      (bad B δ N : ℝ) ≤ C * N / Real.log (Real.log N)) ∧
    (
      ∀ (B δ : ℝ), 0 < B → 0 < δ →
        Filter.Tendsto (fun N : ℝ =>
          ((((Finset.Icc 1 ⌊B * N⌋₊).filter (fun u : ℕ =>
            (1 + δ) * Real.log (Real.log N) < (ArithmeticFunction.cardFactors u : ℝ))).card : ℝ) / N))
          Filter.atTop (nhds 0)
    )) := by
  intro moment
  let bad := fun (B δ N : ℝ) => ((Finset.Icc 1 ⌊B * N⌋₊).filter (fun u : ℕ =>
    (1 + δ) * Real.log (Real.log N) < (ArithmeticFunction.cardFactors u : ℝ))).card
  have high : Tendsto (fun N : ℝ => Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have bound (B δ : ℝ) (hb : 0 < B) (hd : 0 < δ) :
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop, (bad B δ N : ℝ) ≤ C*N / Real.log (Real.log N) := by
    obtain ⟨C, hc, h⟩ := moment B hb
    refine ⟨2*(δ+C)*B/δ^2,by positivity,?_⟩
    filter_upwards [h, eventually_gt_atTop (1:ℝ), eventually_gt_atTop (B^4),
      high.eventually (eventually_gt_atTop (0:ℝ)),
      high.eventually (eventually_ge_atTop (4*(C+4)/δ))] with N hm hn hbn hL hs
    let L := Real.log (Real.log N)
    let J := ⌊B*N⌋₊
    let S := Finset.Icc 1 J
    let w := fun u : ℕ => (((Nat.primesLE ⌊N ^ (1 / 4 : ℝ)⌋₊).filter
      (fun p => p ∣ u)).card : ℝ)
    let μ := (∑ u ∈ S, w u) / (J : ℝ)
    let E := fun u : ℕ => (ArithmeticFunction.cardFactors u : ℝ) - u.primeFactors.card
    let R := S.filter (fun u => (1+δ)*L < (ArithmeticFunction.cardFactors u : ℝ))
    let g := fun u => δ*L*E u + (w u - μ)^2
    change 0 < L at hL
    change 4*(C+4)/δ ≤ L at hs
    change 0 < J ∧ |μ-L| ≤ C ∧ (∑ u ∈ S, (w u - μ)^2) / (J : ℝ) ≤ C*L at hm
    obtain ⟨hj, hm, hv⟩ := hm
    have hp : (J:ℝ) ≤ B*N := Nat.floor_le (by nlinarith)
    have gpos (u : ℕ) : 0 ≤ g u := by
      have e : 0 ≤ E u := by
        apply sub_nonneg.mpr
        exact_mod_cast (show u.primeFactors.card ≤ ArithmeticFunction.cardFactors u from
          List.toFinset_card_le u.primeFactorsList)
      unfold g
      positivity
    have gp (u : ℕ) (hu : u ∈ R) : (δ*L)^2/2 ≤ g u := by
      obtain ⟨hu, tall⟩ := mem_filter.mp hu
      obtain ⟨lo, hi⟩ := mem_Icc.mp hu
      have uu : (u:ℝ) ≤ B*N := (Nat.cast_le.mpr hi).trans hp
      have small : (u.primeFactors.card:ℝ) ≤ w u + 4 := by
        unfold w
        exact_mod_cast largePrimes hb hn hbn lo uu
      have mid := (abs_le.mp hm).2
      have z := (div_le_iff₀ hd).mp hs
      have gap : 3*(δ*L)/4 ≤ E u + (w u - μ) := by
        unfold E
        linarith only [z,mid,tall,small]
      unfold g
      linarith only [mul_le_mul_of_nonneg_left gap (mul_pos hd hL).le,
        sq_nonneg (w u - μ - δ*L/2)]
    have cap : (R.card:ℝ) * ((δ*L)^2/2) ≤ (δ+C)*L*(B*N) := by
      calc
        _ = ∑ _u ∈ R, (δ*L)^2/2 := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ u ∈ S, g u := (sum_le_sum gp).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun u _ _ => gpos u))
        _ = δ*L*(∑ u ∈ S, E u) + ∑ u ∈ S, (w u - μ)^2 := by
          unfold g
          rw [sum_add_distrib,mul_sum]
        _ ≤ δ*L*J + C*L*J := add_le_add
          (mul_le_mul_of_nonneg_left (repeatMean J) (mul_pos hd hL).le)
          ((div_le_iff₀ (by exact_mod_cast hj : (0:ℝ) < J)).mp hv)
        _ = (δ+C)*L*J := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
    change (R.card:ℝ) ≤ 2*(δ+C)*B/δ^2*N/L
    refine (mul_le_mul_iff_left₀ (by positivity : 0 < (δ*L)^2/2)).mp (cap.trans ?_)
    exact le_of_eq (by field_simp)
  refine ⟨bound,?_⟩
  intro B δ hb hd
  obtain ⟨C, _, h⟩ := bound B δ hb hd
  have up : Tendsto (fun N : ℝ => C / Real.log (Real.log N)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with N hn
    exact div_nonneg (Nat.cast_nonneg _) hn.le
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with N hN hn
  apply (div_le_iff₀ hn).mpr
  rw [div_mul_eq_mul_div]
  exact hN
