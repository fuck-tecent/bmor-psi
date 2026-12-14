import Mathlib
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Library.CircleMethod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

section
namespace KawadaWooley.QuarticWeight
open Finset
noncomputable section

/-- Ratio of the prescribed prime-power weight to p^{-e/4}, depending on e mod 4. -/
def correction (p e : ℕ) : ℝ :=
  if e % 4 = 1 then 4*(p:ℝ)^(-(1/4):ℝ)
  else if e % 4 = 2 then (p:ℝ)^(-(1/2):ℝ)
  else if e % 4 = 3 then (p:ℝ)^(-(1/4):ℝ) else 1

/-- Kawada and Wooley's multiplicative quartic weight. -/
def w4 (q : ℕ) : ℝ :=
  (q:ℝ)^(-(1/4):ℝ) * q.factorization.prod correction

@[simp] theorem w4_one : w4 1 = 1 := by simp [w4]

theorem w4_coprime {a b : ℕ} (h : a.Coprime b) :
    w4 (a*b) = w4 a * w4 b := by
  rw [w4,w4,w4,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    Nat.factorization_mul_of_coprime h,Finsupp.prod_add_index_of_disjoint h.disjoint_primeFactors]
  ring

private theorem w4_prime_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    w4 (p^e) = (p:ℝ)^(-(e:ℝ)/4) * correction p e := by
  simp only [w4,Nat.prod_factorization_eq_prod_primeFactors,Nat.primeFactors_prime_pow he.ne' hp,
    Finset.prod_singleton,Nat.factorization_pow_self hp,Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg p)]
  congr 2
  ring

/-- The defining prime-power values from §2, including u=0. -/
theorem w4_prime_power {p : ℕ} (hp : p.Prime) (u v : ℕ) (hv : 1 ≤ v) (hv' : v ≤ 4) :
    w4 (p^(4*u+v)) = if v = 1 then 4*(p:ℝ)^(-(u:ℝ)-1/2) else (p:ℝ)^(-(u:ℝ)-1) := by
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [w4_prime_pow hp (by omega)]
  interval_cases v <;> simp only [correction,Nat.mul_add_mod_self_left,Nat.reduceMod,
    Nat.reduceEqDiff,ite_true,ite_false,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,mul_one]
  · rw [← mul_assoc, mul_comm _ 4,mul_assoc,← Real.rpow_add hpR]
    congr 2
    ring
  · rw [← Real.rpow_add hpR]
    congr 1
    ring
  · rw [← Real.rpow_add hpR]
    congr 1
    ring
  · congr 1
    ring

private theorem correction_nonneg (p e : ℕ) : 0 ≤ correction p e := by
  unfold correction
  split_ifs <;> positivity

private theorem correction_le (p e : ℕ) (hp : p.Prime) :
    correction p e ≤ if p < 256 then (4:ℝ) else 1 := by
  have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have hquarter := Real.rpow_le_one_of_one_le_of_nonpos h1 (show -(1/4:ℝ) ≤ 0 by norm_num)
  have hhalf := Real.rpow_le_one_of_one_le_of_nonpos h1 (show -(1/2:ℝ) ≤ 0 by norm_num)
  by_cases hsmall : p < 256
  · unfold correction
    split_ifs <;> linarith
  · rw [ite_eq_right hsmall]
    have hbig : (256:ℝ) ≤ p := by exact_mod_cast le_of_not_gt hsmall
    have h4 : 4 ≤ (p:ℝ)^(1/4:ℝ) := by
      calc
        (4:ℝ) = 256^(1/4:ℝ) := by
          rw [show (256:ℝ) = 4^4 by norm_num,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4)]
          norm_num
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) hbig (by norm_num)
    have hbase := Real.rpow_pos_of_pos (zero_lt_one.trans_le h1) (1/4:ℝ)
    have h4small : 4*(p:ℝ)^(-(1/4):ℝ) ≤ 1 := by
      rw [Real.rpow_neg (Nat.cast_nonneg _) _,← div_eq_mul_inv,div_le_one hbase]
      exact h4
    unfold correction
    split_ifs <;> linarith

private theorem correction_lower (p e : ℕ) (hp : p.Prime) :
    (p:ℝ)^(-(e:ℝ)/4) ≤ correction p e := by
  have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have he : 0 ≤ (e:ℝ) := Nat.cast_nonneg _
  unfold correction
  split_ifs with h₁ h₂ h₃
  · have h : 1 ≤ (e:ℝ) := by exact_mod_cast (show 1 ≤ e by omega)
    have hj := Real.rpow_le_rpow_of_exponent_le h1 (show -(e:ℝ)/4 ≤ -(1/4) by linarith)
    linarith only [hj,Real.rpow_nonneg (Nat.cast_nonneg p) (-(1/4):ℝ)]
  · have h : 2 ≤ (e:ℝ) := by exact_mod_cast (show 2 ≤ e by omega)
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  · have h : 3 ≤ (e:ℝ) := by exact_mod_cast (show 3 ≤ e by omega)
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  · exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)

theorem w4_nonneg (q : ℕ) : 0 ≤ w4 q := by
  rw [w4,Nat.prod_factorization_eq_prod_primeFactors]
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (prod_nonneg fun p _ => correction_nonneg _ _)

/-- Both inequalities in (2.2), with an absolute constant for the upper bound. -/
theorem w4_bounds {q : ℕ} (hq : 0 < q) :
    (q:ℝ)^(-(1/2):ℝ) ≤ w4 q ∧ w4 q ≤ 4^256*(q:ℝ)^(-(1/4):ℝ) := by
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [w4,Nat.prod_factorization_eq_prod_primeFactors]
  have hp (p : ℕ) (h : p ∈ q.primeFactors) := Nat.prime_of_mem_primeFactors h
  constructor
  · have hprod := Nat.multiplicative_factorization (fun n : ℕ => (n:ℝ)^(-(1/4):ℝ))
      (fun x y _ => by rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]) (by simp) hq.ne'
    rw [Nat.prod_factorization_eq_prod_primeFactors] at hprod
    have he : (q:ℝ)^(-(1/4):ℝ) ≤ ∏ p ∈ q.primeFactors, correction p (q.factorization p) := by
      rw [hprod]
      refine prod_le_prod₀ (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) fun p h => ?_
      rw [Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg p)]
      convert correction_lower p (q.factorization p) (hp p h) using 2
      ring
    calc
      _ = (q:ℝ)^(-(1/4):ℝ)*(q:ℝ)^(-(1/4):ℝ) := by rw [← Real.rpow_add hqr]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hqr.le _)
  · rw [mul_comm (4^256)]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hqr.le _)
    calc
      _ ≤ ∏ p ∈ q.primeFactors, if p < 256 then (4:ℝ) else 1 :=
        prod_le_prod₀ (fun _ _ => correction_nonneg _ _) fun p h => correction_le _ _ (hp p h)
      _ = 4^((q.primeFactors.filter fun p => p < 256).card) := by rw [← prod_filter]; simp
      _ ≤ _ := by
        apply pow_le_pow_right₀ (by norm_num)
        exact (card_le_card (t := range 256) (fun p h => mem_range.mpr (mem_filter.mp h).2)).trans_eq (card_range _)

end
end KawadaWooley.QuarticWeight
end

section
noncomputable section
namespace KawadaWooley.QuarticArcCover
open Finset MeasureTheory
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

private def reflected (q a : ℕ) := if a=0 then 0 else q-a

private theorem reflected_mem {q a : ℕ} (ha : a∈coprimeResidues q) :
    reflected q a∈coprimeResidues q := by
  obtain ⟨hr,hcop⟩ := mem_filter.mp ha
  have hlt := mem_range.mp hr
  by_cases h : a=0
  · simpa [reflected,h] using ha
  · apply mem_filter.mpr
    rw [reflected,ite_eq_right h]
    exact ⟨mem_range.mpr (by omega), (Nat.coprime_self_sub_left hlt.le).mpr hcop⟩

private theorem reflected_twice {q a : ℕ} (ha : a∈coprimeResidues q) :
    reflected q (reflected q a)=a := by
  have hlt := mem_range.mp (mem_filter.mp ha).1
  by_cases h : a=0
  · simp [h,reflected]
  · simp [reflected,h,show q-a ≠0 by omega]
    omega

private theorem sum_reflected (q : ℕ) (F : ℕ → ℝ) :
    (∑ a ∈ coprimeResidues q,F (reflected q a)) = ∑ a ∈ coprimeResidues q,F a := by
  exact sum_bij' (fun a _ => reflected q a) (fun a _ => reflected q a)
    (fun _ ha => reflected_mem ha) (fun _ ha => reflected_mem ha)
    (fun _ ha => reflected_twice ha) (fun _ ha => reflected_twice ha) (fun _ _ => rfl)

private theorem reflection {q a : ℕ} (hq : 0<q) (ha : a∈coprimeResidues q)
    (f : ℝ→ℝ) (hper : Function.Periodic f 1) (heven : ∀ x,f (-x)=f x) (β : ℝ) :
    f ((a:ℝ)/q-β) = f ((reflected q a:ℝ)/q+β) := by
  by_cases h : a=0
  · simp [h,reflected,heven]
  · have hlt := mem_range.mp (mem_filter.mp ha).1
    rw [reflected,ite_eq_right h,Nat.cast_sub hlt.le]
    have hqr : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
    rw [show ((q:ℝ)-a)/q+β = -((a:ℝ)/q-β)+1 by field_simp; ring,hper,heven]

/-- The reduced numerators permute under reflection, including the unique residue at q=1. -/
theorem sum_halves (q : ℕ) (hq : 0<q) (w : ℝ) (f : ℝ→ℝ) (hf : Continuous f)
    (hper : Function.Periodic f 1) (heven : ∀ x,f (-x)=f x) :
    (∑ a ∈ coprimeResidues q,∫ x in (a:ℝ)/q-w..(a:ℝ)/q+w,f x) =
      2*∑ a ∈ coprimeResidues q,∫ β in (0:ℝ)..w,f ((a:ℝ)/q+β) := by
  let I := fun a : ℕ => ∫ β in (0:ℝ)..w,f ((a:ℝ)/q+β)
  have hloc (a : ℕ) (ha : a∈coprimeResidues q) :
      (∫ x in (a:ℝ)/q-w..(a:ℝ)/q+w,f x)=I (reflected q a)+I a := by
    let c := (a:ℝ)/q
    have hminus : (∫ x in c-w..c,f x)=∫ β in (0:ℝ)..w,f (c-β) := by
      rw [intervalIntegral.integral_comp_sub_left]
      simp
    have hplus : (∫ x in c..c+w,f x)=I a := by
      dsimp [I,c]
      rw [intervalIntegral.integral_comp_add_left]
      simp
    change (∫ x in c-w..c+w,f x)=_
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (c-w) c)
        (hf.intervalIntegrable c (c+w)),hminus,hplus]
    congr 1
    exact intervalIntegral.integral_congr (fun β _ => reflection hq ha f hper heven β)
  calc
    _ = ∑ a ∈ coprimeResidues q,(I (reflected q a)+I a) := sum_congr rfl hloc
    _ = _ := by rw [sum_add_distrib,sum_reflected]; dsimp [I];ring

/-- A continuous nonnegative integrand supported on a finite family of rational arcs
is bounded by the sum of its full arc integrals. Overlap requires no disjointness input. -/
theorem finite_cover (J : Finset ℕ) (w : ℕ→ℝ) (l r : ℝ) (hlr : l≤r)
    (hw : ∀ q∈J,0≤w q) (f : ℝ→ℝ) (hf : Continuous f) (hn : ∀ x,0≤f x)
    (hcov : ∀ x∈Set.Icc l r, f x=0 ∨
      ∃ q∈J,∃ a∈coprimeResidues q,x∈Set.Icc ((a:ℝ)/q-w q) ((a:ℝ)/q+w q)) :
    (∫ x in l..r,f x) ≤ ∑ q∈J,∑ a∈coprimeResidues q,
      ∫ x in (a:ℝ)/q-w q..(a:ℝ)/q+w q,f x := by
  let I := fun q a : ℕ => Set.Icc ((a:ℝ)/q-w q) ((a:ℝ)/q+w q)
  let g := fun (q a : ℕ) => (I q a).indicator f
  have hg q a : Integrable (g q a) := (hf.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
  have hgn q a x : 0≤g q a x := Set.indicator_nonneg (fun y _ => hn y) x
  let G := fun x => ∑ q∈J,∑ a∈coprimeResidues q,g q a x
  have hG : Integrable G := integrable_finsetSum _ (fun q _ => integrable_finsetSum _ (fun a _ => hg q a))
  have hGn x : 0≤G x := sum_nonneg (fun q _ => sum_nonneg (fun a _ => hgn q a x))
  have hle (x : ℝ) (hx : x∈Set.Icc l r) : f x≤G x := by
    rcases hcov x hx with hz|⟨q,hq,a,ha,hI⟩
    · rw [hz];exact hGn x
    have hh : g q a x=f x := Set.indicator_of_mem hI f
    rw [←hh]
    exact (single_le_sum (fun b _ => hgn q b x) ha).trans
      (single_le_sum (fun d _ => sum_nonneg (fun b _ => hgn d b x)) hq)
  rw [intervalIntegral.integral_of_le hlr]
  apply (setIntegral_mono_on (hf.intervalIntegrable _ _).1 hG.integrableOn measurableSet_Ioc
    (fun x hx => hle x ⟨hx.1.le,hx.2⟩)).trans
  apply (setIntegral_le_integral hG (Filter.Eventually.of_forall hGn)).trans_eq
  dsimp [G]
  rw [integral_finsetSum _ (fun q _ => integrable_finsetSum _ (fun a _ => hg q a))]
  apply sum_congr rfl
  intro q hq
  rw [integral_finsetSum _ (fun a _ => hg q a)]
  apply sum_congr rfl
  intro a _
  dsimp [g,I]
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith [hw q hq])]

/-- Reduction of a one-period integral to positive rational offsets for an even integrand. -/
theorem positive_cover (J : Finset ℕ) (w : ℕ→ℝ) (l : ℝ)
    (hq : ∀ q∈J,0<q) (hw : ∀ q∈J,0≤w q)
    (f : ℝ→ℝ) (hf : Continuous f) (hn : ∀ x,0≤f x)
    (hper : Function.Periodic f 1) (heven : ∀ x,f (-x)=f x)
    (hcov : ∀ x∈Set.Icc l (l+1), f x=0 ∨
      ∃ q∈J,∃ a∈coprimeResidues q,x∈Set.Icc ((a:ℝ)/q-w q) ((a:ℝ)/q+w q)) :
    (∫ x in (0:ℝ)..1,f x) ≤ 2*∑ q∈J,∑ a∈coprimeResidues q,∫ β in (0:ℝ)..w q,f ((a:ℝ)/q+β) := by
  have h := finite_cover J w l (l+1) (by linarith) hw f hf hn hcov
  have hp := hper.intervalIntegral_add_eq 0 l
  rw [zero_add] at hp
  rw [hp]
  apply h.trans_eq
  rw [mul_sum]
  exact sum_congr rfl (fun q hq' => sum_halves q (hq q hq') _ f hf hper heven)

end KawadaWooley.QuarticArcCover
end
end
