import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

private noncomputable def totientCorrection (p : ℕ) : ℝ :=
  1 + 1 / (((p:ℝ)-1)*((p:ℝ)+1))

private theorem totient_correction_prod (r : ℕ) :
    (∏ p ∈ Icc 2 (r+1), totientCorrection p) = 2*((r:ℝ)+1)/(r+2) := by
  induction r with
  | zero => norm_num [Icc_eq_empty_of_lt]
  | succ r ih =>
    rw [prod_Icc_succ_top (by omega),ih]
    unfold totientCorrection
    push_cast
    ring_nf
    field_simp
    ring

private theorem totient_squarefree_harmonic {n : ℕ} (hn : 0 < n) :
    (∏ p ∈ n.primeFactors, (1+(p:ℝ)⁻¹)) ≤ (harmonic n : ℝ) := by
  classical
  let F := fun s : Finset ℕ => ∏ p ∈ s, p
  have hinj : Set.InjOn F n.primeFactors.powerset := by
    intro s hs t ht he
    have hsf : (F s).primeFactors = s :=
      Nat.primeFactors_prod fun p hp => (Nat.mem_primeFactors.mp (mem_powerset.mp hs hp)).1
    have htf : (F t).primeFactors = t :=
      Nat.primeFactors_prod fun p hp => (Nat.mem_primeFactors.mp (mem_powerset.mp ht hp)).1
    rw [←hsf,←htf,he]
  have hsubset : n.primeFactors.powerset.image F ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    apply mem_Icc.mpr
    refine ⟨prod_pos (fun p hp => (Nat.mem_primeFactors.mp (mem_powerset.mp hs hp)).1.pos),?_⟩
    apply Nat.le_of_dvd hn
    exact (prod_dvd_prod_of_subset s n.primeFactors id (mem_powerset.mp hs)).trans (Nat.prod_primeFactors_dvd n)
  rw [prod_one_add,harmonic_eq_sum_Icc,Rat.cast_sum]
  apply sum_le_sum_of_injOn F hinj hsubset
  · intro s _
    simp [F,Rat.cast_inv,prod_inv_distrib]
  · intro i _ _
    simp only [Rat.cast_inv,Rat.cast_natCast]
    positivity

private theorem totient_ratio_bound {n : ℕ} (hn : 0 < n) :
    (n:ℝ)/n.totient ≤ 2*(1+Real.log n) := by
  classical
  have hp2 {p : ℕ} (hp : p ∈ n.primeFactors) : 2 ≤ p := (Nat.mem_primeFactors.mp hp).1.two_le
  have hp2r {p : ℕ} (hp : p ∈ n.primeFactors) : (2:ℝ) ≤ p := by exact_mod_cast hp2 hp
  have hcorr {p : ℕ} (hp : 2 ≤ p) : 1 ≤ totientCorrection p := by
    have h : (2:ℝ) ≤ p := by exact_mod_cast hp
    unfold totientCorrection
    exact le_add_of_nonneg_right (div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith)))
  have hsub : n.primeFactors ⊆ Icc 2 n := fun p hp =>
    mem_Icc.mpr ⟨hp2 hp,Nat.le_of_dvd hn (Nat.mem_primeFactors.mp hp).2.1⟩
  have hbound : (∏ p ∈ n.primeFactors, totientCorrection p) ≤ 2 := by
    refine (prod_le_prod_of_subset_of_one_le₀ hsub (fun p hp => zero_le_one.trans (hcorr (hp2 hp)))
      (fun p hp _ => hcorr (mem_Icc.mp hp).1)).trans ?_
    obtain ⟨r,rfl⟩ : ∃ r, n = r+1 := ⟨n-1,by omega⟩
    rw [totient_correction_prod,div_le_iff₀ (by positivity)]
    linarith
  have hcast (p : ℕ) (hp : p ∈ n.primeFactors) : ((p-1:ℕ):ℝ) = (p:ℝ)-1 := by
    have hle : 1 ≤ p := (by omega : 1 ≤ 2).trans (hp2 hp)
    rw [Nat.cast_sub hle,Nat.cast_one]
  have he := congrArg (fun b : ℕ => (b:ℝ)) (Nat.totient_mul_prod_primeFactors n)
  simp only [Nat.cast_mul,Nat.cast_prod] at he
  rw [prod_congr rfl hcast] at he
  have hphi : (n.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hn).ne'
  have hden : (∏ p ∈ n.primeFactors, ((p:ℝ)-1)) ≠ 0 :=
    (prod_pos (fun p hp => by have h := hp2r hp; linarith)).ne'
  calc
    _ = ∏ p ∈ n.primeFactors, (p:ℝ)/((p:ℝ)-1) := by
      rw [prod_div_distrib,div_eq_div_iff hphi hden]
      linarith only [he]
    _ = (∏ p ∈ n.primeFactors, (1+(p:ℝ)⁻¹)) * ∏ p ∈ n.primeFactors, totientCorrection p := by
      rw [←prod_mul_distrib]
      apply prod_congr rfl
      intro p hp
      have h := hp2r hp
      unfold totientCorrection
      field_simp [show (p:ℝ)-1 ≠ 0 by linarith,show (p:ℝ)+1 ≠ 0 by linarith,
        show (p:ℝ) ≠ 0 by linarith]
      ring
    _ ≤ (1+Real.log n)*2 := by
      exact mul_le_mul ((totient_squarefree_harmonic hn).trans (harmonic_le_one_add_log n)) hbound
        (prod_nonneg (fun p hp => zero_le_one.trans (hcorr (hp2 hp))))
        (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hn)))
    _ = _ := mul_comm _ _

open Finset ArithmeticFunction

private theorem weight_mu_norm (j : ℕ) : ‖(moebius j : ℂ)‖ ≤ 1 := by
  by_cases hz : moebius j = 0
  · simp [hz]
  · rcases moebius_ne_zero_iff_eq_or.mp hz with h | h <;> simp [h]

private theorem weight_summand {C : ℝ} (hC : 0 ≤ C)
    (hphi : ∀ n : ℕ, 0 < n → (n:ℝ)/n.totient ≤ C*(1+Real.log n))
    {R d m : ℕ} (hd : 0 < d) (hm : 0 < m) (hmR : m ≤ R/d) (hc : m.Coprime d) :
    ‖((d:ℂ)*(moebius d : ℂ)/(d.totient : ℂ)) * ((moebius m : ℂ)^2/(m.totient : ℂ))‖ ≤
      (C*(1+Real.log (2*(R:ℝ))))*(m:ℝ)⁻¹ := by
  have hTd : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hTm : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hprod := (Nat.le_div_iff_mul_le hd).mp hmR
  have hlog : Real.log ((m*d:ℕ):ℝ) ≤ Real.log (2*(R:ℝ)) := by
    apply Real.log_le_log (by exact_mod_cast Nat.mul_pos hm hd)
    exact_mod_cast (show m*d ≤ 2*R by omega)
  have hyp := (hphi (m*d) (Nat.mul_pos hm hd)).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog) hC)
  rw [Nat.totient_mul hc,Nat.cast_mul,Nat.cast_mul] at hyp
  simp only [norm_mul,norm_div,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ (((d:ℝ)*1)/d.totient) * (1^2/m.totient) := by
      gcongr <;> exact weight_mu_norm _
    _ = (((m:ℝ)*d)/((m.totient:ℝ)*d.totient)) * (m:ℝ)⁻¹ := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hyp (by positivity)

private theorem weight_budget_point {C : ℝ} (hC : 0 ≤ C)
    (hphi : ∀ n : ℕ, 0 < n → (n:ℝ)/n.totient ≤ C*(1+Real.log n))
    {R d : ℕ} (hd : d ∈ Icc 1 R) :
    ‖(d:ℂ)*(moebius d : ℂ)/(d.totient : ℂ) *
      (∑ m ∈ (Icc 1 (R/d)).filter (Nat.Coprime · d), (moebius m : ℂ)^2/(m.totient : ℂ))‖ ≤
      C*(1+Real.log (2*(R:ℝ)))^2 := by
  let I := (Icc 1 (R/d)).filter (Nat.Coprime · d)
  let L := 1+Real.log (2*(R:ℝ))
  have hd0 := (mem_Icc.mp hd).1
  have hR : 0 < R := hd0.trans (mem_Icc.mp hd).2
  have hlog : Real.log (R:ℝ) ≤ Real.log (2*(R:ℝ)) :=
    Real.log_le_log (by exact_mod_cast hR) (by linarith [Nat.cast_nonneg (α := ℝ) R])
  have hL : 0 ≤ L := by
    have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*R by omega) : (1:ℝ) ≤ 2*R)
    dsimp [L]; linarith
  have hi : I ⊆ Icc 1 R := by
    intro m hm
    obtain ⟨hb,_⟩ := mem_filter.mp hm
    exact mem_Icc.mpr ⟨(mem_Icc.mp hb).1,(mem_Icc.mp hb).2.trans (Nat.div_le_self ..)⟩
  have hsum : (∑ m ∈ I,(m:ℝ)⁻¹) ≤ L := by
    calc
      _ ≤ ∑ m ∈ Icc 1 R,(m:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg hi (by intros; positivity)
      _ = (harmonic R : ℝ) := by simp [harmonic_eq_sum_Icc]
      _ ≤ _ := (harmonic_le_one_add_log R).trans (add_le_add le_rfl hlog)
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ m ∈ I, (C*L)*(m:ℝ)⁻¹ := by
      apply sum_le_sum
      intro m hm
      obtain ⟨hb,hcop⟩ := mem_filter.mp hm
      exact weight_summand hC hphi hd0 (mem_Icc.mp hb).1 (mem_Icc.mp hb).2 hcop
    _ = (C*L)*(∑ m ∈ I,(m:ℝ)⁻¹) := (mul_sum ..).symm
    _ ≤ (C*L)*L := mul_le_mul_of_nonneg_left hsum (mul_nonneg hC hL)
    _ = _ := by dsimp [L]; ring

theorem Conjectures.Goldbach.AlpogeWangRamanujanTruncatedDivisorWeightBudget : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let c := fun (q : ℕ) (n : ℤ) =>
      ∑ d ∈ (q.gcd n.natAbs).divisors, (d : ℂ) * (ArithmeticFunction.moebius (q/d) : ℂ)
    let g := fun (R n : ℕ) =>
      ∑ r ∈ Finset.Icc 1 R, (ArithmeticFunction.moebius r : ℂ) * c r (n : ℤ)/(r.totient : ℂ)
    let u := fun (q n : ℕ) =>
      if n.Coprime q then (q : ℂ)/(q.totient : ℂ) else 0
    let weight := fun (R d : ℕ) =>
      (d : ℂ)*(ArithmeticFunction.moebius d : ℂ)/(d.totient : ℂ) *
        ∑ m ∈ (Finset.Icc 1 (R/d)).filter (Nat.Coprime · d),
          (ArithmeticFunction.moebius m : ℂ)^2/(m.totient : ℂ)
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ), 0 < R →
      (∀ d ∈ Finset.Icc 1 R, ‖weight R d‖ ≤ C*(1+Real.log (2*(R : ℝ)))^2) ∧
      (∑ d ∈ Finset.Icc 1 R, ‖weight R d‖) ≤ C*(R : ℝ)*(1+Real.log (2*(R : ℝ)))^2) := by
  classical
  refine ⟨2, by norm_num, ?_⟩
  intro R hR
  let W := fun d : ℕ => (d:ℂ)*(moebius d : ℂ)/(d.totient : ℂ) *
    ∑ m ∈ (Icc 1 (R/d)).filter (Nat.Coprime · d), (moebius m : ℂ)^2/(m.totient : ℂ)
  let L := 1+Real.log (2*(R:ℝ))
  have hp (d : ℕ) (hd : d ∈ Icc 1 R) : ‖W d‖ ≤ 2*L^2 :=
    weight_budget_point (by norm_num : (0:ℝ) ≤ 2) (fun _ hn => totient_ratio_bound hn) hd
  refine ⟨hp, ?_⟩
  change (∑ d ∈ Icc 1 R, ‖W d‖) ≤ 2*(R:ℝ)*L^2
  calc
    _ ≤ ∑ _d ∈ Icc 1 R, 2*L^2 := sum_le_sum hp
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]; ring
