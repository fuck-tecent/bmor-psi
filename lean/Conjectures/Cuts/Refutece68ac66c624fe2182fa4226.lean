import Mathlib
/- The totient product calculation follows AlpogeRouteParityDirichletNormalizedL1.lean
   in the Goldbach project (Apache-2.0). -/
open Finset Filter MeasureTheory Complex
open scoped Topology
namespace GallagherWeight
noncomputable section

private lemma totient_ratio {N : ℕ} (hn : 0 < N) :
    (N:ℝ)/(N.totient:ℝ) = ∏ p ∈ N.primeFactors, (p:ℝ)/((p:ℝ)-1) := by
  rw [prod_div_distrib]
  have hφ : 0 < (N.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hd (p : ℕ) (h : p ∈ N.primeFactors) : 0 < (p:ℝ)-1 := by
    have := Nat.prime_of_mem_primeFactors h
    exact sub_pos.mpr (by exact_mod_cast this.one_lt)
  apply (div_eq_div_iff hφ.ne' (prod_pos hd).ne').mpr
  have h := congrArg (fun n : ℕ => (n:ℝ)) (Nat.totient_mul_prod_primeFactors N)
  push_cast at h
  have heq : (∏ p ∈ N.primeFactors, ((p-1:ℕ):ℝ)) =
      ∏ p ∈ N.primeFactors, ((p:ℝ)-1) := by
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  rw [heq] at h
  linarith
private theorem product_majorant (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    1 + ∑ p ∈ S, (1:ℝ)/p ≤ ∏ p ∈ S, (p:ℝ)/(p-1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have h := ih (fun n hn => hS n (mem_insert_of_mem hn))
    have hp' : (1:ℝ) < p := by exact_mod_cast (hS p (mem_insert_self p S)).one_lt
    have hx : (1:ℝ)/p ≤ 1/((p:ℝ)-1) := by gcongr <;> linarith
    have hr : (p:ℝ)/(p-1) = 1+1/(p-1) := by field_simp; ring
    have hs : 0 ≤ ∑ n ∈ S, (1:ℝ)/n := by positivity
    rw [sum_insert hp,prod_insert hp,hr]
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 1/((p:ℝ)-1) by positivity),
      mul_nonneg hs (show 0 ≤ 1/((p:ℝ)-1) by positivity)]
private theorem ratio_large (B : ℝ) : ∃ q : ℕ, 1 ≤ q ∧ B < (q:ℝ)/q.totient := by
  classical
  by_contra! H
  apply Nat.Primes.not_summable_one_div
  apply summable_of_sum_le (c:=B) (fun _ => by positivity)
  intro S
  let P : Finset ℕ := S.image (fun p : Nat.Primes => (p : ℕ))
  let q := ∏ p ∈ P, p
  have hP : ∀ p ∈ P, Nat.Prime p := by
    intro p hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    exact a.property
  have hq : 0 < q := Finset.prod_pos (fun p hp => (hP p hp).pos)
  have hsub : P ⊆ q.primeFactors := fun p hp => Nat.mem_primeFactors.mpr
    ⟨hP p hp, Finset.dvd_prod_of_mem _ hp,hq.ne'⟩
  calc
    _ = ∑ p ∈ P, (1:ℝ)/p := (Finset.sum_image (f := fun n : ℕ => (1:ℝ)/n) (s := S) (g := fun p : Nat.Primes => (p:ℕ)) (fun _ _ _ _ h => Subtype.ext h)).symm
    _ ≤ ∑ p ∈ q.primeFactors, (1:ℝ)/p := Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ (q:ℝ)/q.totient := by
      rw [totient_ratio hq]
      linarith [product_majorant q.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)]
    _ ≤ B := H q hq

private def phase (q r n : ℕ) : ℂ :=
  Complex.exp (2*Real.pi*Complex.I*((r*n:ℝ)/(q:ℝ)))
private def coef (q M n : ℕ) : ℂ := if n ∈ Ioc M (2*M) then (phase q 1 n)⁻¹ else 0
private def kernel (n : ℕ) (t : ℝ) : ℂ := (n:ℂ)^(-(t:ℂ)*I)
private theorem norm_phase (q r n : ℕ) : ‖phase q r n‖ = 1 := by
  simp [phase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
private theorem mass (q M : ℕ) :
    ∑ n ∈ Icc 1 (2*M), ‖coef q M n‖^2 = (M:ℝ) := by
  classical
  simp only [coef,apply_ite norm, norm_inv,norm_phase,inv_one,norm_zero,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0)]
  rw [← Finset.sum_filter]
  have h : (Icc 1 (2*M)).filter (fun n => n ∈ Ioc M (2*M)) = Ioc M (2*M) := by ext; simp; omega
  rw [h]; simp [Nat.card_Ioc]; omega
private def twist (q r M : ℕ) (t : ℝ) := ∑ n ∈ Icc 1 (2*M), coef q M n * phase q r n * kernel n t
private theorem resonant (q M : ℕ) (hM : 0 < M) (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    (M:ℝ)/2 ≤ ‖twist q 1 M t‖ := by
  classical
  have subset : Ioc M (2*M) ⊆ Icc 1 (2*M) := by intro n hn; simp only [mem_Ioc,mem_Icc] at *; omega
  have split : twist q 1 M t = ∑ n ∈ Ioc M (2*M), kernel n t := by
    unfold twist
    symm
    apply Finset.sum_subset_zero_on_sdiff subset
    · intro n hn
      simp [coef,(mem_sdiff.mp hn).2]
    · intro n hn
      simp [coef,hn,phase,Complex.exp_ne_zero]
  let z := Complex.exp (((Real.log M * t:ℝ):ℂ)*I)
  have hz : ‖z‖ = 1 := by exact Complex.norm_exp_ofReal_mul_I _
  have hterm (n : ℕ) (hn : n ∈ Ioc M (2*M)) : (1:ℝ)/2 ≤ (z * kernel n t).re := by
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
    have hn' : 0 < n := by omega
    have hMr : (0:ℝ) < M := by exact_mod_cast hM
    have hnr : (0:ℝ) < n := by exact_mod_cast hn'
    have hlo : Real.log M ≤ Real.log n := Real.log_le_log hMr (by exact_mod_cast hl.le)
    have hhi : Real.log n ≤ 1 + Real.log M := by
      calc
        _ ≤ Real.log (2*(M:ℝ)) := Real.log_le_log hnr (by exact_mod_cast hr)
        _ ≤ _ := by rw [Real.log_mul (by norm_num) hMr.ne']; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    let a := (Real.log M - Real.log n)*t
    have ha : |a| ≤ 1 := by
      rw [show a = _ from rfl,abs_mul]
      exact (mul_le_mul (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ht) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have he : z * kernel n t = Complex.exp ((a:ℂ)*I) := by
      rw [kernel,Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn'.ne'), ← Complex.natCast_log]
      dsimp [z,a]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [he,Complex.exp_ofReal_mul_I_re]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x:=a),sq_abs a, mul_self_le_mul_self (abs_nonneg a) ha]
  calc
    _ = ∑ n ∈ Ioc M (2*M), (1:ℝ)/2 := by simp only [Finset.sum_const, Nat.card_Ioc, show 2*M-M=M by omega, nsmul_eq_mul]; ring
    _ ≤ ∑ n ∈ Ioc M (2*M), (z * kernel n t).re := sum_le_sum hterm
    _ = (z * twist q 1 M t).re := by rw [split,Finset.mul_sum,Complex.re_sum]
    _ ≤ _ := (Complex.re_le_norm _).trans_eq (by rw [norm_mul,hz,one_mul])

private def row (q M d : ℕ) (t : ℝ) :=
  ∑ r ∈ (Icc 1 d).filter (fun r => Nat.Coprime r d), ‖∑ n ∈ Icc 1 (2*M),
    coef q M n * phase d r n * kernel n t‖^2
private theorem row_integrable (q M d : ℕ) :
    IntegrableOn (row q M d) (Set.Icc (-1:ℝ) 1) := by
  apply Continuous.integrableOn_Icc
  unfold row
  apply continuous_finsetSum
  intro r hr
  apply Continuous.pow
  apply Continuous.norm
  apply continuous_finsetSum
  intro n hn
  apply continuous_const.mul
  unfold kernel
  rw [show (fun t : ℝ => (n:ℂ)^(-(t:ℂ)*I)) = fun t : ℝ => Complex.exp (Complex.log n * (-(t:ℂ)*I)) by
    funext t; exact Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp hn).1; omega)) _]
  fun_prop
private theorem lower (q M : ℕ) (hq : 1 ≤ q) (hM : 0 < M) :
    (M:ℝ)^2/2 ≤ ∫ t in Set.Icc (-1:ℝ) 1, row q M q t := by
  have hh : ∀ t ∈ Set.Icc (-1:ℝ) 1, ((M:ℝ)/2)^2 ≤ row q M q t := by
    intro t ht
    have h1 : 1 ∈ (Icc 1 q).filter (fun r => Nat.Coprime r q) := by simp [hq]
    have hs := Finset.single_le_sum (s := (Icc 1 q).filter (fun r => Nat.Coprime r q))
      (f := fun r => ‖twist q r M t‖^2) (fun i _ => sq_nonneg _) h1
    exact (pow_le_pow_left₀ (by positivity) (resonant q M hM t ht) 2).trans hs
  have hi := setIntegral_mono_on (μ := volume) (integrableOn_const (C := ((M:ℝ)/2)^2) measure_Icc_lt_top.ne)
    (row_integrable q M q) measurableSet_Icc hh
  simp [Real.volume_Icc,div_pow] at hi
  linarith
end
end GallagherWeight
theorem Conjectures.Cuts.Refutece68ac66c624fe2182fa4226 : ¬ (letI := Classical.propDecidable;
∃ C : ℝ, 0 < C ∧
  ∀ Q N : ℕ, 1 ≤ Q → 1 ≤ N →
    ∀ T : ℝ, 1 ≤ T →
      ∀ a : ℕ → ℂ,
        Finset.sum (Finset.Icc 1 Q) (fun q : ℕ =>
          ((q : ℝ) / (Nat.totient q : ℝ)) *
            MeasureTheory.integral
              (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (-T) T))
              (fun t : ℝ =>
                Finset.sum ((Finset.Icc 1 q).filter (fun r : ℕ => Nat.Coprime r q)) (fun r : ℕ =>
                  ‖Finset.sum (Finset.Icc 1 N) (fun n : ℕ =>
                    a n * Complex.exp (2 * Real.pi * Complex.I * ((r * n : ℝ) / (q : ℝ))) *
                      ((n : ℂ) ^ (-(t : ℂ) * Complex.I)))‖ ^ 2))) ≤
          C * ((Q : ℝ) ^ 2 * T + (N : ℝ)) *
            Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ‖a n‖ ^ 2)) := by


  classical
  rintro ⟨C,hC,H⟩
  obtain ⟨q,hq,hbig⟩ := GallagherWeight.ratio_large (8*C)
  let M := q^2
  have hM : 0 < M := by dsimp [M]; positivity
  have h := H q (2*M) hq (by omega) 1 le_rfl (GallagherWeight.coef q M)
  have h' : (∑ d ∈ Finset.Icc 1 q, ((d:ℝ)/d.totient) *
      ∫ t in Set.Icc (-1:ℝ) 1, GallagherWeight.row q M d t) ≤ C*((q:ℝ)^2*1+(↑(2*M):ℝ))*(∑ n ∈ Icc 1 (2*M), ‖GallagherWeight.coef q M n‖^2) := by
    simp [GallagherWeight.row,GallagherWeight.phase,GallagherWeight.kernel] at h ⊢
    convert! h using 1 <;> congr! 12
  rw [GallagherWeight.mass] at h'
  have hs := Finset.single_le_sum (s := Finset.Icc 1 q)
    (f := fun d : ℕ => ((d:ℝ)/d.totient) * ∫ t in Set.Icc (-1:ℝ) 1, GallagherWeight.row q M d t)
    (fun d hd => mul_nonneg (by positivity) (integral_nonneg fun t => Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (Finset.mem_Icc.mpr ⟨hq,le_rfl⟩)
  have hl := mul_le_mul_of_nonneg_left (GallagherWeight.lower q M hq hM) (show 0 ≤ (q:ℝ)/q.totient by positivity)
  have hf := hl.trans (hs.trans h')
  have hMeq : (q:ℝ)^2 = M := by exact_mod_cast (rfl : q^2=M)
  push_cast at hf
  rw [hMeq] at hf
  nlinarith [mul_lt_mul_of_pos_right hbig (show 0 < (M:ℝ)^2 by positivity)]
