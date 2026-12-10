import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared10
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared12
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared3
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared4
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared5
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared6
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared9

section

namespace B33MovingBoundarySigned

open Finset ArithmeticFunction B33MovingBoundaryMass B33TrueShift
open scoped Classical
noncomputable section

private theorem tags_subset {b U : ℕ} (hb : 0 < b) :
    (Ioc 0 U).filter (fun d => d ∣ b) ⊆ b.divisors := by
  intro d hd
  exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hb.ne'⟩

private theorem tagged_abs_le {b : ℕ} (hb : 0 < b) (U : ℕ) (f : ℕ → ℝ)
    (hf : ∀ d ∈ (Ioc 0 U).filter (fun d => d ∣ b),|f d| ≤ 1) :
    |∑ e ∈ (Ioc 0 U).filter (fun d => d ∣ b),(moebius e:ℝ)*f e| ≤ tau b := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ (Ioc 0 U).filter (fun d => d ∣ b),(1:ℝ) := by
      apply sum_le_sum
      intro e he
      rw [abs_mul]
      simpa using mul_le_mul (B33Kernel.moebius_abs_le e) (hf e he) (abs_nonneg _) zero_le_one
    _ ≤ _ := by
      unfold tau
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast card_le_card (tags_subset hb)

private theorem trunc_abs_le {a : ℕ} (ha : 0 < a) (U : ℕ) : |trunc U (a:ℤ)| ≤ tau a := by
  unfold trunc
  simp only [Int.natCast_dvd_natCast,←sum_filter]
  simpa only [mul_one] using tagged_abs_le ha U (fun _ => 1) (fun _ _ => by norm_num)

def signedMass (n U : ℕ) (S : Finset (ℕ × ℕ)) (D : (ℕ × ℕ) → ℕ → ℕ → ℝ) : ℝ :=
  ∑ j ∈ S, vonMangoldt j.1*
    (∑ p ∈ (remainder n j).divisors,vonMangoldt p*trunc U ((remainder n j/p:ℕ):ℤ)*
      (∑ e ∈ (Ioc 0 U).filter (fun d => d ∣ j.2),(moebius e:ℝ)*D j p e))

theorem signed_le (n U : ℕ) (S : Finset (ℕ × ℕ)) (hS : ∀ j ∈ S,valid n j)
    (D : (ℕ × ℕ) → ℕ → ℕ → ℝ) (hD : ∀ j p e,|D j p e| ≤ 1) :
    |signedMass n U S D| ≤ absoluteMass n S := by
  unfold signedMass absoluteMass
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j hj
  let m := remainder n j
  have hm : 0 < m := Nat.sub_pos_of_lt (hS j hj).2.2
  have hb := (hS j hj).2.1
  rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg,mul_assoc,mul_sum]
  apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p hp
  have hpos : 0 < m/p := Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hp))
    (Nat.pos_of_mem_divisors hp)
  rw [abs_mul,abs_mul,abs_of_nonneg vonMangoldt_nonneg]
  calc
    _ ≤ (vonMangoldt p*tau (m/p))*tau j.2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (trunc_abs_le hpos U) vonMangoldt_nonneg)
        (tagged_abs_le hb U (D j p) (fun e _ => hD j p e)) (abs_nonneg _) (by unfold tau; positivity)
    _ = _ := by dsimp only [m]; ring

end
end B33MovingBoundarySigned

end

section

namespace B33MovingBoundaryDecay

open Finset Filter B33MovingBoundaryMass B33MovingBoundaryCount B33MovingBoundarySigned
open B33CoprimeProgressionCount B33DivisorMoment
open B33RHKernelMain (L)
open B33FrozenData (small)
noncomputable section

theorem signed_shell_log_rates (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ U : ℕ,∀ S : Finset (ℕ × ℕ),
      (∀ j ∈ S,valid n j) → (∀ j ∈ S,j.1 ≤ small n) →
      ∀ lo hi : ℕ → ℤ,
      (∀ j ∈ S,(remainder n j:ℤ) ∈ Ioc (lo j.1) (hi j.1)) →
      (∀ q ∈ Ioc 0 (small n),span (lo q) (hi q) ≤ (n:ℝ)/(L n)^(2*a+68)) →
      ∀ D : (ℕ × ℕ) → ℕ → ℕ → ℝ,(∀ j p e,|D j p e| ≤ 1) →
        |signedMass n U S D| ≤ 2*(n:ℝ)/(L n)^a := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    B33LogPower.eventually_log_le_rpow (2*a+67) (by norm_num : (0:ℝ) < 9/16)
      (by norm_num : (0:ℝ) < 1)] with n hn hlog
  intro U S hS hQ lo hi hI hV D hD
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hh : (harmonic n:ℝ) ≤ L n := harmonic_le_one_add_log n
  have hQpow : (small n:ℝ) ≤ (n:ℝ)^(7/16:ℝ) := Nat.floor_le (by positivity)
  have hQn : small n ≤ n := by
    exact_mod_cast hQpow.trans (Real.rpow_le_self_of_one_le hn₁ (by norm_num))
  have hQlog : (small n:ℝ) ≤ (n:ℝ)/(L n)^(2*a+67) := by
    apply (le_div_iff₀ (pow_pos hL _)).2
    have h := mul_le_mul hQpow (show (L n)^(2*a+67) ≤ (n:ℝ)^(9/16:ℝ) by simpa only [one_mul] using hlog)
      (by positivity) (by positivity)
    exact h.trans_eq (by rw [←Real.rpow_add hnR,show (7/16:ℝ)+9/16=1 by norm_num,Real.rpow_one])
  have hH : ((n:ℝ)/(L n)^(2*a+68))*(harmonic (small n):ℝ) ≤ (n:ℝ)/(L n)^(2*a+67) := calc
    _ ≤ ((n:ℝ)/(L n)^(2*a+68))*L n :=
      mul_le_mul_of_nonneg_left ((real_harmonic_mono hQn).trans hh) (by positivity)
    _ = _ := by
      rw [show 2*a+68=2*a+67+1 by omega,pow_succ]
      field_simp
  apply (signed_le n U S hS D hD).trans
  apply (shell_mass n (small n) S hS hQ lo hi _ hI hV).trans
  have hs : Real.sqrt
      (((n:ℝ)/(L n)^(2*a+68)*(harmonic (small n):ℝ)+small n)*((n:ℝ)*(harmonic n:ℝ)^63)) ≤
        2*(n:ℝ)/(L n)^(a+2) := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have hHL : (n:ℝ)*(harmonic n:ℝ)^63 ≤ (n:ℝ)*(L n)^63 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (real_harmonic_nonneg _) hh _) (Nat.cast_nonneg _)
    calc
      _ ≤ (2*(n:ℝ)/(L n)^(2*a+67))*((n:ℝ)*(L n)^63) := by
        apply mul_le_mul _ hHL (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (real_harmonic_nonneg _) _))
          (by positivity)
        linear_combination hH+hQlog
      _ = 2*((n:ℝ)/(L n)^(a+2))^2 := by
        have hpow : (L n)^(2*a+67) = ((L n)^(a+2))^2*(L n)^63 := by
          rw [←pow_mul,←pow_add,show (a+2)*2+63=2*a+67 by omega]
        rw [hpow]
        field_simp
        <;> ring
      _ ≤ _ := by
        rw [show 2*(n:ℝ)/(L n)^(a+2) = 2*((n:ℝ)/(L n)^(a+2)) by ring]
        nlinarith only [sq_nonneg ((n:ℝ)/(L n)^(a+2))]
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq (by rw [pow_add]; field_simp <;> ring)

end
end B33MovingBoundaryDecay

end

section

namespace B33MixedModulusIndex

open Real B33MixedConductorForm

theorem modulus_injective {n q e q' e' V : ℕ}
    (hq : q.Prime) (hq' : q'.Prime) (hV : V < q) (he' : e' ≤ V) (he'₀ : 0 < e')
    (hg : common n e = common n e') (hc : modulus n q e = modulus n q' e') :
    q=q' ∧ e=e' := by
  have heq : q*e=q'*e' := by rw [←modulus_mul_common n q e,←modulus_mul_common n q' e',hc,hg]
  have hd : q ∣ q'*e' := heq ▸ dvd_mul_right q e
  have hqq : q ∣ q' := (hq.dvd_mul.mp hd).resolve_right
    (fun h => (not_le_of_gt (he'.trans_lt hV)) (Nat.le_of_dvd he'₀ h))
  have hqEq := (Nat.dvd_prime_two_le hq' hq.two_le).1 hqq
  exact ⟨hqEq,Nat.eq_of_mul_eq_mul_left hq.pos (by simpa only [←hqEq] using heq)⟩

theorem modulus_squarefree {n q e V : ℕ} (hq : q.Prime) (hV : V < q) (he : e ≤ V)
    (he₀ : 0 < e) (hs : Squarefree e) : Squarefree (modulus n q e) := by
  have hg : common n e ∣ e := Nat.gcd_dvd_right _ _
  have hd : e/common n e ∣ e := Nat.div_dvd_of_dvd hg
  have hc : q.Coprime e := hq.coprime_iff_not_dvd.2
    (fun h => (not_le_of_gt (he.trans_lt hV)) (Nat.le_of_dvd he₀ h))
  exact (Nat.squarefree_mul (hc.coprime_dvd_right hd)).2 ⟨hq.squarefree,hs.squarefree_of_dvd hd⟩

theorem typeII_scale_inequalities {x Q R P δ : ℝ} (hx : 1 < x)
    (hQ : 0 < Q) (hR : 0 ≤ R) (hδ : δ ≤ 1/4096)
    (hQmax : Q ≤ x^(7/16+1/4096:ℝ)) (hRmax : R ≤ x^(1/16+1/4096:ℝ))
    (hPmin : x^(59/128-1/4096:ℝ) < P) (hPmax : P ≤ x^(9/16-1/256+1/4096:ℝ)) :
    Q^7*R^12 < x^(4-10*(1/4096):ℝ) ∧
      x^(2*δ+(1/4096):ℝ)*Q < P ∧ P < x^(1-1/4096:ℝ)/Q := by
  have hx₀ : 0 < x := by linarith
  have hp₀ : 0 ≤ P := (Real.rpow_pos_of_pos hx₀ _).le.trans hPmin.le
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ (x^(7/16+1/4096:ℝ))^7*(x^(1/16+1/4096:ℝ))^12 := by gcongr
      _ = x^((7/16+1/4096)*7+(1/16+1/4096)*12:ℝ) := by
        rw [←Real.rpow_mul_natCast hx₀.le,←Real.rpow_mul_natCast hx₀.le,←Real.rpow_add hx₀]
        norm_num
      _ < _ := Real.rpow_lt_rpow_of_exponent_lt hx (by norm_num)
  · calc
      _ ≤ x^(2*(1/4096)+1/4096:ℝ)*x^(7/16+1/4096:ℝ) := by
        exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith))
          hQmax hQ.le (by positivity)
      _ ≤ x^(59/128-1/4096:ℝ) := by
        rw [←Real.rpow_add hx₀]
        exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
      _ < _ := hPmin
  · apply (lt_div_iff₀ hQ).2
    calc
      _ ≤ x^(9/16-1/256+1/4096:ℝ)*x^(7/16+1/4096:ℝ) := by gcongr
      _ < _ := by
        rw [←Real.rpow_add hx₀]
        exact Real.rpow_lt_rpow_of_exponent_lt hx (by norm_num)

end B33MixedModulusIndex

end

section

namespace B33PrincipalBoundary

open Finset ArithmeticFunction B33MixedConductorForm B33MovingBoundaryMass B33DivisorMoment
open B33CoprimeProgressionCount B33LatticeCount
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

theorem scaled_trunc_abs {g u U : ℕ} (hg : 0 < g) (hu : 0 < u) :
    |B33TrueShift.trunc U ((g*u:ℕ):ℤ)| ≤ tau g*tau u := by
  rw [B33ShortFactorSplit.trunc_mul hg hu U]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _b ∈ g.divisors,tau u := by
      apply sum_le_sum
      intro b _
      rw [abs_mul]
      have hh : |∑ d ∈ u.divisors,(if d.Coprime g ∧ b*d ≤ U then (moebius d:ℝ) else 0)| ≤ tau u := by
        apply (abs_sum_le_sum_abs _ _).trans
        calc
          _ ≤ ∑ _d ∈ u.divisors,(1:ℝ) := by
            apply sum_le_sum
            intro d _
            by_cases h : d.Coprime g ∧ b*d ≤ U
            · simpa only [ite_eq_left h] using B33Kernel.moebius_abs_le d
            · simp [h]
          _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one]; rfl
      simpa only [one_mul] using mul_le_mul (B33Kernel.moebius_abs_le b) hh (abs_nonneg _) zero_le_one
    _ = _ := by rw [sum_const,nsmul_eq_mul]; rfl

theorem totient_normalization {n q e U : ℕ} (hq : q.Prime) (hqU : U < q) (he : 0 < e)
    (heU : e ≤ U) (hs : Squarefree e) :
    (tau (common n e))/(modulus n q e).totient ≤
      (2*tau e/((q:ℝ)*e))*(common n e:ℝ) := by
  let g := common n e
  let c := modulus n q e
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n he
  have hc : 0 < c := mod_positive hq.pos he
  have hqcop : q.Coprime e := hq.coprime_iff_not_dvd.2
    (fun h => (not_le_of_gt (heU.trans_lt hqU)) (Nat.le_of_dvd he h))
  have hgc : c.Coprime g := by
    have h : Squarefree (c*g) := by
      rw [modulus_mul_common]
      exact (Nat.squarefree_mul hqcop).2 ⟨hq.squarefree,hs⟩
    exact (Nat.squarefree_mul_iff.mp h).1
  have heq : (c:ℝ)*g=(q:ℝ)*e := by exact_mod_cast modulus_mul_common n q e
  have hh : tau g*tau c = 2*tau e := by
    unfold tau
    rw [←Nat.cast_mul,←hgc.symm.card_divisors_mul,mul_comm g c,modulus_mul_common,
      hqcop.card_divisors_mul,hq.divisors,Nat.cast_mul]
    have hp : ({1,q} : Finset ℕ).card = 2 := card_pair hq.ne_one.symm
    rw [hp]
    norm_num
  have ht : (c:ℝ) ≤ (c.totient:ℝ)*tau c := by
    unfold tau
    exact_mod_cast B33PrincipalWeights.totient_mul_card hc
  have hφ : (0:ℝ) < c.totient := by exact_mod_cast Nat.totient_pos.mpr hc
  have hcr : (0:ℝ) < c := by exact_mod_cast hc
  change tau g/(c.totient:ℝ) ≤ _
  calc
    _ ≤ tau g*tau c/(c:ℝ) := by
      apply (div_le_div_iff₀ hφ hcr).2
      rw [mul_assoc,mul_comm (tau c)]
      exact mul_le_mul_of_nonneg_left ht (by unfold tau; positivity)
    _ = _ := by
      change _ = (2*tau e/((q:ℝ)*e))*(g:ℝ)
      rw [hh,←heq]
      have hgR : (g:ℝ) ≠ 0 := by exact_mod_cast hg.ne'
      field_simp

def scaledMass (n q e : ℕ) (S : Finset ℕ) : ℝ :=
  tau (common n e)/(modulus n q e).totient*(∑ m ∈ S,Real.log m*tau m)

theorem scaled_shell {n q e U : ℕ} (hn : 1 ≤ n) (hq : q.Prime) (hqU : U < q) (he : 0 < e)
    (heU : e ≤ U) (hs : Squarefree e) (S : Finset ℕ)
    (hS : S ⊆ Ioc 0 (n/common n e)) (lo hi : ℤ) (V : ℝ)
    (hI : ∀ m ∈ S,((common n e*m:ℕ):ℤ) ∈ Ioc lo hi) (hV : span lo hi ≤ V) :
    scaledMass n q e S ≤ (2*tau e/((q:ℝ)*e))*(L n)*
      Real.sqrt ((V+(common n e:ℝ))*(n:ℝ)*(harmonic n:ℝ)^3) := by
  let g := common n e
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n he
  have hgR : (0:ℝ) < g := by exact_mod_cast hg
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hV₀ : 0 ≤ V := (le_max_right _ _).trans hV
  have hcount : S.card ≤ apCount lo hi 0 g := by
    unfold apCount
    apply card_le_card_of_injOn (fun m => ((g*m:ℕ):ℤ))
    · intro m hm
      refine mem_filter.mpr ⟨hI m hm,?_⟩
      rw [Int.modEq_zero_iff_dvd]
      change (g:ℤ) ∣ ((g*m:ℕ):ℤ)
      rw [Nat.cast_mul]
      exact dvd_mul_right _ _
    · intro a ha b hb h
      change ((g*a:ℕ):ℤ) = ((g*b:ℕ):ℤ) at h
      exact Nat.eq_of_mul_eq_mul_left hg (by exact_mod_cast h)
  have hcard : (S.card:ℝ) ≤ V/(g:ℝ)+1 := by
    have ha := (abs_le.mp (apCount_bound lo hi 0 g hg)).2
    have hh := div_le_div_of_nonneg_right hV hgR.le
    exact (by exact_mod_cast hcount : (S.card:ℝ) ≤ apCount lo hi 0 g).trans (by unfold span at hh; linarith)
  have ht : (∑ m ∈ S,(tau m)^2) ≤ ((n:ℝ)/(g:ℝ))*(harmonic n:ℝ)^3 := by
    apply (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)).trans
    apply (sum_divisor_second_power_le _).trans
    exact mul_le_mul Nat.cast_div_le
      (pow_le_pow_left₀ (real_harmonic_nonneg _) (real_harmonic_mono (Nat.div_le_self _ _)) 3)
      (by exact pow_nonneg (real_harmonic_nonneg _) _) (by positivity)
  have hsum : (∑ m ∈ S,tau m) ≤
      Real.sqrt ((V/(g:ℝ)+1)*(((n:ℝ)/(g:ℝ))*(harmonic n:ℝ)^3)) := by
    apply (sq_le_sq₀ (sum_nonneg (fun m _ => by unfold tau; positivity)) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (pow_nonneg (real_harmonic_nonneg _) _)))]
    exact (sq_sum_le_card_mul_sum_sq (s := S) (f := tau)).trans
      (mul_le_mul hcard ht (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
  have hM : ∑ m ∈ S,Real.log m*tau m ≤ L n*
      Real.sqrt ((V/(g:ℝ)+1)*(((n:ℝ)/(g:ℝ))*(harmonic n:ℝ)^3)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hsum hL)
    rw [mul_sum]
    apply sum_le_sum
    intro m hm
    have hmI := mem_Ioc.mp (hS hm)
    apply mul_le_mul_of_nonneg_right _ (by unfold tau; positivity)
    have h := Real.log_le_log (by exact_mod_cast hmI.1 : (0:ℝ) < m)
      (by exact_mod_cast hmI.2.trans (Nat.div_le_self n g) : (m:ℝ) ≤ n)
    unfold L
    linarith
  have hM₀ : 0 ≤ ∑ m ∈ S,Real.log m*tau m := by
    apply sum_nonneg
    intro m hm
    exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (mem_Ioc.mp (hS hm)).1))
      (by unfold tau; positivity)
  have hgS : (g:ℝ)*Real.sqrt ((V/(g:ℝ)+1)*(((n:ℝ)/(g:ℝ))*(harmonic n:ℝ)^3)) =
      Real.sqrt ((V+(g:ℝ))*(n:ℝ)*(harmonic n:ℝ)^3) := by
    conv_lhs => lhs; rw [←Real.sqrt_sq hgR.le]
    rw [←Real.sqrt_mul (sq_nonneg (g:ℝ))]
    congr 1
    field_simp
    <;> ring
  unfold scaledMass
  apply (mul_le_mul (totient_normalization hq hqU he heU hs) hM hM₀
    (by unfold tau; positivity)).trans_eq
  change _ = (2*tau e/((q:ℝ)*e))*L n*Real.sqrt ((V+(g:ℝ))*(n:ℝ)*(harmonic n:ℝ)^3)
  rw [←hgS]
  ring

def signedMass (n q e U : ℕ) (S : Finset ℕ) (D : ℕ → ℕ → ℝ) : ℝ :=
  (∑ m ∈ S,∑ p ∈ m.divisors,vonMangoldt p*
    B33TrueShift.trunc U ((common n e*(m/p):ℕ):ℤ)*D m p)/(modulus n q e).totient

theorem signed_le_scaled {n q e U : ℕ} (hq : 0 < q) (he : 0 < e) (S : Finset ℕ)
    (hS : ∀ m ∈ S,0 < m) (D : ℕ → ℕ → ℝ) (hD : ∀ m p,|D m p| ≤ 1) :
    |signedMass n q e U S D| ≤ scaledMass n q e S := by
  let g := common n e
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n he
  have hφ : (0:ℝ) ≤ (modulus n q e).totient := by positivity
  unfold signedMass scaledMass
  rw [abs_div,abs_of_nonneg hφ,div_mul_eq_mul_div,mul_sum]
  apply div_le_div_of_nonneg_right _ hφ
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro m hm
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ p ∈ m.divisors,vonMangoldt p*(tau g*tau m) := by
      apply sum_le_sum
      intro p hp
      have hd := Nat.dvd_of_mem_divisors hp
      have hu : 0 < m/p := Nat.div_pos (Nat.le_of_dvd (hS m hm) hd) (Nat.pos_of_mem_divisors hp)
      rw [abs_mul,abs_mul,abs_of_nonneg vonMangoldt_nonneg]
      have hτ : tau (m/p) ≤ tau m := by
        unfold tau
        exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (hS m hm).ne' (Nat.div_dvd_of_dvd hd))
      have hh : |B33TrueShift.trunc U ((g*(m/p):ℕ):ℤ)| ≤ tau g*tau m :=
        (scaled_trunc_abs hg hu).trans (mul_le_mul_of_nonneg_left hτ (by unfold tau; positivity))
      simpa only [mul_one] using mul_le_mul (mul_le_mul_of_nonneg_left hh vonMangoldt_nonneg)
        (hD m p) (abs_nonneg _) (by unfold tau; positivity)
    _ = _ := by
      rw [←sum_mul,vonMangoldt_sum]
      change _ = tau g*(Real.log m*tau m)
      ring

end
end B33PrincipalBoundary

end

section

namespace B33PrincipalBoundaryTotal

open Finset Filter ArithmeticFunction B33MixedConductorForm B33PrincipalBoundary
open B33CoprimeProgressionCount B33DivisorMoment
open B33MovingBoundaryMass (tau)
open B33RHKernelMain (L)
open B33FrozenData (U)
open scoped Classical
noncomputable section

def mass (n : ℕ) (Q : Finset ℕ) (S : ℕ → ℕ → Finset ℕ) (D : ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ q ∈ Q,vonMangoldt q*
    (∑ e ∈ Ioc 0 (U n),(moebius e:ℝ)*signedMass n q e (U n) (S q e) (D q e))

theorem shell_bound {n : ℕ} (hn : 1 ≤ n) (Q : Finset ℕ)
    (hQ : Q ⊆ Icc 1 n) (hqP : ∀ q ∈ Q,q.Prime ∧ U n < q)
    (S : ℕ → ℕ → Finset ℕ) (D : ℕ → ℕ → ℕ → ℕ → ℝ) (hD : ∀ q e m p,|D q e m p| ≤ 1)
    (lo hi : ℕ → ℕ → ℤ) (V : ℝ) (hU : (U n:ℝ) ≤ V)
    (hS : ∀ q ∈ Q,∀ e ∈ Ioc 0 (U n),S q e ⊆ Ioc 0 (n/common n e))
    (hI : ∀ q ∈ Q,∀ e ∈ Ioc 0 (U n),∀ m ∈ S q e,((common n e*m:ℕ):ℤ) ∈ Ioc (lo q e) (hi q e))
    (hV : ∀ q ∈ Q,∀ e ∈ Ioc 0 (U n),span (lo q e) (hi q e) ≤ V) :
    |mass n Q S D| ≤ 2*(L n)^5*Real.sqrt (2*V*(n:ℝ)*(L n)^3) := by
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hV₀ : 0 ≤ V := (Nat.cast_nonneg _).trans hU
  let Z := Real.sqrt (2*V*(n:ℝ)*(L n)^3)
  have hZ : 0 ≤ Z := Real.sqrt_nonneg _
  have hh : (harmonic n:ℝ) ≤ L n := harmonic_le_one_add_log n
  have hu : U n ≤ n := B33ScaleLoss.U_le hn
  have heb (q e : ℕ) (hq : q ∈ Q) (he : e ∈ Ioc 0 (U n)) :
      |(moebius e:ℝ)*signedMass n q e (U n) (S q e) (D q e)| ≤
        (2*(L n)*Z)*((1/(q:ℝ))*(tau e/(e:ℝ))) := by
    obtain ⟨hqP,hqU⟩ := hqP q hq
    obtain ⟨he₀,heU⟩ := mem_Ioc.mp he
    by_cases hs : Squarefree e
    · rw [abs_mul]
      have hm := (signed_le_scaled (U := U n) hqP.pos he₀ (S q e) (fun m hm => (mem_Ioc.mp (hS q hq e he hm)).1)
        (D q e) (hD q e)).trans (scaled_shell hn hqP hqU he₀ heU hs _ (hS q hq e he)
          _ _ V (hI q hq e he) (hV q hq e he))
      have hg : (common n e:ℝ) ≤ V := (by exact_mod_cast
        (Nat.le_of_dvd he₀ (Nat.gcd_dvd_right n e)).trans heU : (common n e:ℝ) ≤ U n).trans hU
      have hz : Real.sqrt ((V+(common n e:ℝ))*(n:ℝ)*(harmonic n:ℝ)^3) ≤ Z := by
        apply Real.sqrt_le_sqrt
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
          (pow_le_pow_left₀ (real_harmonic_nonneg _) hh _) (pow_nonneg (real_harmonic_nonneg _) _)
          (by positivity)
      have hτ : 0 ≤ tau e := by unfold tau; positivity
      refine (mul_le_mul (B33Kernel.moebius_abs_le e)
        (hm.trans (mul_le_mul_of_nonneg_left hz (by positivity))) (abs_nonneg _) zero_le_one).trans_eq ?_
      ring
    · rw [moebius_eq_zero_of_not_squarefree hs,Int.cast_zero,zero_mul,abs_zero]
      unfold tau
      positivity
  have heMass : ∑ e ∈ Ioc 0 (U n),tau e/(e:ℝ) ≤ (L n)^2 :=
    (B33PrincipalWeights.divisor_harmonic (U n)).trans
      (pow_le_pow_left₀ (real_harmonic_nonneg _) ((real_harmonic_mono hu).trans hh) 2)
  have hqMass := B33WeightedMain.prime_mass_bound hn Q hQ
  unfold mass
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ q ∈ Q,vonMangoldt q*
        (∑ e ∈ Ioc 0 (U n),(2*(L n)*Z)*((1/(q:ℝ))*(tau e/(e:ℝ)))) := by
      apply sum_le_sum
      intro q hq
      rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg]
      apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
      apply (abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum (fun e he => heb q e hq he)
    _ = (2*(L n)*Z)*
        ((∑ q ∈ Q,vonMangoldt q/(q:ℝ))*(∑ e ∈ Ioc 0 (U n),tau e/(e:ℝ))) := by
      rw [sum_mul_sum,mul_sum]
      apply sum_congr rfl
      intro q _
      rw [mul_sum,mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ (2*(L n)*Z)*((L n)^2*(L n)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hqMass heMass (sum_nonneg (fun e _ => by unfold tau; positivity)) (sq_nonneg _)
    _ = _ := by unfold Z; ring

theorem shell_log_rates (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ Q : Finset ℕ,Q ⊆ Icc 1 n →
      (∀ q ∈ Q,q.Prime ∧ U n < q) →
      ∀ (S : ℕ → ℕ → Finset ℕ) (D : ℕ → ℕ → ℕ → ℕ → ℝ),(∀ q e m p,|D q e m p| ≤ 1) →
      ∀ lo hi : ℕ → ℕ → ℤ,
      (∀ q ∈ Q,∀ e ∈ Ioc 0 (U n),S q e ⊆ Ioc 0 (n/common n e)) →
      (∀ q ∈ Q,∀ e ∈ Ioc 0 (U n),∀ m ∈ S q e,((common n e*m:ℕ):ℤ) ∈ Ioc (lo q e) (hi q e)) →
      (∀ q ∈ Q,∀ e ∈ Ioc 0 (U n),span (lo q e) (hi q e) ≤ (n:ℝ)/(L n)^(2*a+13)) →
      |mass n Q S D| ≤ 4*(n:ℝ)/(L n)^a := by
  filter_upwards [eventually_ge_atTop (1:ℕ),B33LogPower.eventually_log_le_rpow (2*a+13)
    (by norm_num : (0:ℝ) < 15/16) (by norm_num : (0:ℝ) < 1)] with n hn hlog
  intro Q hQ hqP S D hD lo hi hS hI hV
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  let V := (n:ℝ)/(L n)^(2*a+13)
  have hU : (U n:ℝ) ≤ V := by
    apply (le_div_iff₀ (pow_pos hL _)).2
    have h := mul_le_mul (B33ScaleLoss.U_bound (n := n))
      (show (L n)^(2*a+13) ≤ (n:ℝ)^(15/16:ℝ) by simpa only [one_mul] using hlog)
      (by positivity) (by positivity)
    exact h.trans_eq (by rw [←Real.rpow_add hnR,show (1/16:ℝ)+15/16=1 by norm_num,Real.rpow_one])
  have hs : Real.sqrt (2*V*(n:ℝ)*(L n)^3) ≤ 2*((n:ℝ)/(L n)^(a+5)) := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have hpow : (L n)^(2*a+13) = ((L n)^(a+5))^2*(L n)^3 := by
      rw [←pow_mul,←pow_add,show (a+5)*2+3=2*a+13 by omega]
    have he : 2*V*(n:ℝ)*(L n)^3 = 2*((n:ℝ)/(L n)^(a+5))^2 := by
      dsimp [V]
      rw [hpow]
      field_simp
    rw [he]
    nlinarith only [sq_nonneg ((n:ℝ)/(L n)^(a+5))]
  apply (shell_bound hn Q hQ hqP S D hD lo hi V hU hS hI hV).trans
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq
    (by rw [pow_add]; field_simp <;> norm_num)

end
end B33PrincipalBoundaryTotal

end

section

namespace B33BoundaryReindex

open Finset ArithmeticFunction B33MixedConductorForm B33MovingBoundaryMass
open B33TrueShift (trunc)
open scoped Classical
noncomputable section

def cofactors (n e : ℕ) : Finset ℕ := Ioc 0 (n/common n e)

def congruent (n q e p u : ℕ) : Prop :=
  (modulus n q e:ℤ) ∣ (residue n e:ℤ)-(p:ℤ)*u

theorem congruent_iff {n q e p u : ℕ} (he : 0 < e) (h : p*(common n e*u) ≤ n) :
    congruent n q e p u ↔ q*e ∣ n-p*(common n e*u) := by
  let g := common n e
  let c := modulus n q e
  have hg : (0:ℤ) < (g:ℤ) := by exact_mod_cast Nat.gcd_pos_of_pos_right n he
  have hn : (residue n e:ℤ)*(g:ℤ) = n := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left n e)
  have hc : (c:ℤ)*(g:ℤ) = ((q*e:ℕ):ℤ) := by exact_mod_cast modulus_mul_common n q e
  have hprod : (p:ℤ)*((g:ℤ)*u) ≤ n := by exact_mod_cast h
  unfold congruent
  rw [←Int.natCast_dvd_natCast, Nat.cast_sub h, ←hc]
  push_cast
  rw [show (n:ℤ)-(p:ℤ)*((g:ℤ)*u)=((residue n e:ℤ)-(p:ℤ)*u)*(g:ℤ) by
    rw [sub_mul,hn]; ring]
  exact (Int.mul_dvd_mul_iff_right hg.ne').symm

def geoTerms (n q e p : ℕ) (M : ℕ → Prop) : Finset ℕ :=
  (cofactors n e).filter (fun u => p*(common n e*u)<n ∧ M u ∧ congruent n q e p u)

def otherTerms (n q e p : ℕ) (M : ℕ → Prop) : Finset ℕ :=
  (Ioc 0 n).filter (fun b => q*b<n ∧ e ∣ b ∧ p ∣ n-q*b ∧
    common n e ∣ (n-q*b)/p ∧ M (((n-q*b)/p)/common n e))

theorem geometry {n q e p : ℕ} (hq : 0 < q) (he : 0 < e) (hp : 0 < p)
    (M : ℕ → Prop) (F : ℕ → ℝ) :
    (∑ u ∈ geoTerms n q e p M,F (common n e*u)) =
      ∑ b ∈ otherTerms n q e p M,F ((n-q*b)/p) := by
  let g := common n e
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n he
  have geometry_forward (u : ℕ) (hu : u ∈ geoTerms n q e p M) :
      let b := (n-p*(g*u))/q
      0 < b ∧ b ≤ n ∧ q*b<n ∧ e ∣ b ∧ (n-q*b)/p=g*u ∧ g*u/g=u := by
    obtain ⟨huI,hlt,_,hc⟩ := mem_filter.mp hu
    have hu₀ : 0 < u := (mem_Ioc.mp huI).1
    have ht : q*e ∣ n-p*(g*u) := (congruent_iff he hlt.le).1 hc
    have hqD := (dvd_mul_right q e).trans ht
    have hEq : q*((n-p*(g*u))/q)=n-p*(g*u) := Nat.mul_div_cancel' hqD
    have hb : 0 < (n-p*(g*u))/q := Nat.div_pos
      (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hqD) hq
    have hP : 0 < p*(g*u) := Nat.mul_pos hp (Nat.mul_pos hg hu₀)
    have hback : n-q*((n-p*(g*u))/q)=p*(g*u) := by rw [hEq,Nat.sub_sub_self hlt.le]
    have heD : e ∣ (n-p*(g*u))/q := by
      obtain ⟨t,ht⟩ := ht
      rw [ht,mul_assoc,Nat.mul_div_cancel_left _ hq]
      exact dvd_mul_right _ _
    exact ⟨hb,(Nat.div_le_self _ _).trans (Nat.sub_le _ _),by rw [hEq]; omega,heD,
      by rw [hback,Nat.mul_div_cancel_left _ hp],Nat.mul_div_cancel_left _ hg⟩
  apply sum_bij (fun u _ => (n-p*(g*u))/q)
  · intro u hu
    obtain ⟨hb,hbN,hbQ,heD,hpEq,hgEq⟩ := geometry_forward u hu
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨hb,hbN⟩,hbQ,heD,?_,?_,?_⟩
    · have huN := (mem_filter.mp hu).2.1
      have hqD := (dvd_mul_right q e).trans ((congruent_iff he huN.le).1 (mem_filter.mp hu).2.2.2)
      change p ∣ n-q*((n-p*(g*u))/q)
      rw [Nat.mul_div_cancel' hqD,Nat.sub_sub_self huN.le]
      exact dvd_mul_right _ _
    · rw [hpEq]; exact dvd_mul_right _ _
    · rw [hpEq,hgEq]; exact (mem_filter.mp hu).2.2.1
  · intro u hu v hv h
    have hu' := (geometry_forward u hu).2.2.2.2.1
    have hv' := (geometry_forward v hv).2.2.2.2.1
    change (n-p*(g*u))/q = (n-p*(g*v))/q at h
    rw [h,hv'] at hu'
    exact Nat.eq_of_mul_eq_mul_left hg hu'.symm
  · intro b hb
    obtain ⟨hbI,hbQ,heD,hpD,hgD,hM⟩ := mem_filter.mp hb
    let u := ((n-q*b)/p)/g
    have hgEq : g*u=(n-q*b)/p := Nat.mul_div_cancel' hgD
    have hpEq : p*(g*u)=n-q*b := by rw [hgEq,Nat.mul_div_cancel' hpD]
    have hb₀ := (mem_Ioc.mp hbI).1
    have hqb : 0 < q*b := Nat.mul_pos hq hb₀
    have hu₀ : 0 < u := Nat.div_pos (Nat.le_of_dvd
      (Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hbQ) hpD) hp) hgD) hg
    have huN : u ≤ n/g := Nat.div_le_div_right ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
    have hu_lt : p*(g*u)<n := by rw [hpEq]; omega
    refine ⟨u,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hu₀,huN⟩,hu_lt,hM,?_⟩,?_⟩
    · apply (congruent_iff he hu_lt.le).2
      rw [hpEq, Nat.sub_sub_self hbQ.le]
      exact Nat.mul_dvd_mul_left q heD
    · rw [hpEq,Nat.sub_sub_self hbQ.le,Nat.mul_div_cancel_left _ hq]
  · intro u hu
    rw [(geometry_forward u hu).2.2.2.2.1]

theorem principal {n e p : ℕ} (he : 0 < e) (hp : 0 < p)
    (M : ℕ → Prop) (hM : ∀ u, M u → p*(common n e*u) ≤ n) (F : ℕ → ℝ) :
    (∑ u ∈ (cofactors n e).filter M,F (common n e*u)) =
      ∑ m ∈ (cofactors n e).filter (fun m => p ∣ m ∧ M (m/p)),F (common n e*(m/p)) := by
  let g := common n e
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n he
  apply sum_bij (fun u _ => p*u)
  · intro u hu
    obtain ⟨huI,huM⟩ := mem_filter.mp hu
    have hu₀ : 0 < u := (mem_Ioc.mp huI).1
    have hb : (p*u)*g ≤ n := by
      convert hM u huM using 1
      ring
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp hu₀,(Nat.le_div_iff_mul_le hg).2 hb⟩,
      dvd_mul_right p u,by rwa [Nat.mul_div_cancel_left _ hp]⟩
  · intro u _ v _ huv
    exact Nat.eq_of_mul_eq_mul_left hp huv
  · intro m hm
    obtain ⟨hmI,hmp,hmM⟩ := mem_filter.mp hm
    obtain ⟨hm₀,hmN⟩ := mem_Ioc.mp hmI
    have hu₀ := Nat.div_pos (Nat.le_of_dvd hm₀ hmp) hp
    exact ⟨m/p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hu₀,(Nat.div_le_self _ _).trans hmN⟩,hmM⟩,
      Nat.mul_div_cancel' hmp⟩
  · intro _ _
    rw [Nat.mul_div_cancel_left _ hp]

end
end B33BoundaryReindex

end

section

namespace B33BoundaryAssemble

open Finset Filter ArithmeticFunction B33MixedConductorForm B33BoundaryReindex
open B33MovingBoundaryMass
open B33FrozenData (U small)
open B33TrueShift (trunc)
open B33CoprimeProgressionCount (span)
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

abbrev Mask := ℕ → ℕ → ℕ → ℕ → Prop

def geometry (n : ℕ) (Q P : Finset ℕ) (D : Mask) : ℝ :=
  ∑ q ∈ Q,vonMangoldt q*∑ e ∈ Ioc 0 (U n),(moebius e:ℝ)*
    ∑ p ∈ P,vonMangoldt p*∑ u ∈ geoTerms n q e p (D q e p),
      trunc (U n) ((common n e*u:ℕ):ℤ)

def principalMask (n q e : ℕ) (D : Mask) (p u : ℕ) : Prop :=
  D q e p u ∧ u.Coprime (modulus n q e)

def principal (n : ℕ) (Q P : Finset ℕ) (D : Mask) : ℝ :=
  ∑ q ∈ Q,vonMangoldt q*∑ e ∈ Ioc 0 (U n),(moebius e:ℝ)*
    ((∑ p ∈ P,vonMangoldt p*∑ u ∈ (cofactors n e).filter (principalMask n q e D p),
      trunc (U n) ((common n e*u:ℕ):ℤ))/(modulus n q e).totient)

def shellPairs (n : ℕ) (Q : Finset ℕ) (lo hi : ℕ → ℤ) : Finset (ℕ × ℕ) :=
  (Q.product (Ioc 0 n)).filter (fun j => valid n j ∧
    (remainder n j:ℤ) ∈ Ioc (lo j.1) (hi j.1))

def geometryIndicator (n : ℕ) (P : Finset ℕ) (D : Mask) (j : ℕ × ℕ) (p e : ℕ) : ℝ :=
  if p ∈ P ∧ common n e ∣ remainder n j/p ∧
    D j.1 e p ((remainder n j/p)/common n e) then 1 else 0

def shellProducts (n q e : ℕ) (lo hi : ℕ → ℤ) : Finset ℕ :=
  (cofactors n e).filter (fun m => ((common n e*m:ℕ):ℤ) ∈ Ioc (lo q) (hi q))

def principalIndicator (n : ℕ) (P : Finset ℕ) (D : Mask) (q e m p : ℕ) : ℝ :=
  if p ∈ P ∧ principalMask n q e D p ((m/p)) then 1 else 0

def onShell (n : ℕ) (Q P : Finset ℕ) (lo hi : ℕ → ℤ) (D : Mask) : Prop :=
  ∀ q ∈ Q,∀ e ∈ Ioc 0 (U n),∀ p ∈ P,∀ u,
    D q e p u → p*(common n e*u)<n ∧
      ((p*(common n e*u):ℕ):ℤ) ∈ Ioc (lo q) (hi q)

theorem principal_eq (n : ℕ) (Q P : Finset ℕ) (D : Mask) (lo hi : ℕ → ℤ)
    (hp : ∀ p ∈ P,0 < p) (hD : onShell n Q P lo hi D) :
    principal n Q P D =
      B33PrincipalBoundaryTotal.mass n Q (fun q e => shellProducts n q e lo hi)
        (principalIndicator n P D) := by
  unfold principal B33PrincipalBoundaryTotal.mass B33PrincipalBoundary.signedMass
  apply sum_congr rfl
  intro q hq
  apply congrArg (fun x : ℝ => vonMangoldt q*x)
  apply sum_congr rfl
  intro e he
  apply congrArg (fun x : ℝ => (moebius e:ℝ)*(x/(modulus n q e).totient))
  let g := common n e
  let A := shellProducts n q e lo hi
  have houter (p : ℕ) (hpP : p ∈ P) :
      (∑ u ∈ (cofactors n e).filter (principalMask n q e D p),trunc (U n) ((g*u:ℕ):ℤ)) =
        ∑ m ∈ A.filter (fun m => p ∣ m ∧ principalMask n q e D p (m/p)),
          trunc (U n) ((g*(m/p):ℕ):ℤ) := by
    rw [B33BoundaryReindex.principal (mem_Ioc.mp he).1 (hp p hpP) (principalMask n q e D p)
      (fun u hu => (hD q hq e he p hpP u hu.1).1.le) (fun a => trunc (U n) (a:ℤ))]
    apply sum_congr _ (fun _ _ => rfl)
    ext m
    simp only [A,shellProducts,mem_filter]
    constructor
    · rintro ⟨hm,hd,hu⟩
      have hw := (hD q hq e he p hpP _ hu.1).2
      have heq : p*(g*(m/p))=g*m := by rw [mul_left_comm,Nat.mul_div_cancel' hd]
      rw [heq] at hw
      exact ⟨⟨hm,hw⟩,hd,hu⟩
    · rintro ⟨⟨hm,_⟩,hd,hu⟩
      exact ⟨hm,hd,hu⟩
  let F (m p : ℕ) := vonMangoldt p*trunc (U n) ((g*(m/p):ℕ):ℤ)
  have hw (m : ℕ) (hm : m ∈ A) :
      (∑ p ∈ P,if p ∣ m ∧ principalMask n q e D p (m/p) then F m p else 0) =
        ∑ p ∈ m.divisors,F m p*principalIndicator n P D q e m p := by
    have hm₀ : m ≠ 0 := ((mem_Ioc.mp (mem_filter.mp hm).1).1).ne'
    have hf : P.filter (fun p => p ∣ m) = m.divisors.filter (fun p => p ∈ P) := by
      ext p
      simp [Nat.mem_divisors,hm₀,and_comm]
    calc
      _ = ∑ p ∈ P.filter (fun p => p ∣ m),
          (if principalMask n q e D p (m/p) then F m p else 0) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro p _
        by_cases hh : p ∣ m <;> simp [hh]
      _ = _ := by
        rw [hf,sum_filter]
        apply sum_congr rfl
        intro p _
        by_cases hh : p ∈ P <;> simp [principalIndicator,hh,mul_ite]
  calc
    _ = ∑ p ∈ P,vonMangoldt p*∑ m ∈ A.filter (fun m => p ∣ m ∧ principalMask n q e D p (m/p)),
        trunc (U n) ((g*(m/p):ℕ):ℤ) :=
      sum_congr rfl (fun p hpP => congrArg (fun x : ℝ => vonMangoldt p*x) (houter p hpP))
    _ = ∑ m ∈ A,∑ p ∈ P,
        if p ∣ m ∧ principalMask n q e D p (m/p) then F m p else 0 := by
      simp_rw [sum_filter,mul_sum,mul_ite,mul_zero,F]
      exact sum_comm
    _ = _ := sum_congr rfl hw

theorem geometry_eq (n : ℕ) (Q P : Finset ℕ) (D : Mask) (lo hi : ℕ → ℤ)
    (hq : ∀ q ∈ Q,0 < q) (hp : ∀ p ∈ P,0 < p)
    (hD : onShell n Q P lo hi D) :
    geometry n Q P D =
      B33MovingBoundarySigned.signedMass n (U n) (shellPairs n Q lo hi)
        (geometryIndicator n P D) := by
  let B := Ioc 0 n
  let E := Ioc 0 (U n)
  let C (q b p e : ℕ) : Prop := q*b<n ∧ e ∣ b ∧ p ∣ n-q*b ∧
    common n e ∣ (n-q*b)/p ∧ D q e p (((n-q*b)/p)/common n e)
  let F (q b p e : ℕ) : ℝ :=
    (moebius e:ℝ)*(vonMangoldt p*trunc (U n) (((n-q*b)/p:ℕ):ℤ))
  have hterm (q : ℕ) (hqQ : q ∈ Q) :
      (∑ e ∈ E,(moebius e:ℝ)*∑ p ∈ P,vonMangoldt p*∑ u ∈ geoTerms n q e p (D q e p),
        trunc (U n) ((common n e*u:ℕ):ℤ)) =
      ∑ b ∈ B,∑ p ∈ P,∑ e ∈ E,(if C q b p e then F q b p e else 0) := by
    calc
      _ = ∑ e ∈ E,(moebius e:ℝ)*∑ p ∈ P,vonMangoldt p*∑ b ∈ otherTerms n q e p (D q e p),
          trunc (U n) (((n-q*b)/p:ℕ):ℤ) := by
        apply sum_congr rfl
        intro e he
        apply congrArg (fun x : ℝ => (moebius e:ℝ)*x)
        exact sum_congr rfl (fun p hpP => congrArg (fun x : ℝ => vonMangoldt p*x)
          (B33BoundaryReindex.geometry (hq q hqQ) (mem_Ioc.mp he).1 (hp p hpP) (D q e p)
            (fun a => trunc (U n) (a:ℤ))))
      _ = ∑ e ∈ E,∑ p ∈ P,∑ b ∈ B,(if C q b p e then F q b p e else 0) := by
        simp_rw [otherTerms,sum_filter,mul_sum,mul_ite,mul_zero]
        rfl
      _ = _ := by
        conv_lhs =>
          enter [2,e]
          rw [sum_comm]
        rw [sum_comm]
        exact sum_congr rfl (fun _ _ => sum_comm)
  have hpair (q b : ℕ) (hqQ : q ∈ Q) (hb : b ∈ B) :
      (∑ p ∈ P,∑ e ∈ E,(if C q b p e then F q b p e else 0)) =
      if valid n (q,b) ∧ (remainder n (q,b):ℤ) ∈ Ioc (lo q) (hi q) then
        ∑ p ∈ (remainder n (q,b)).divisors,vonMangoldt p*
          trunc (U n) ((remainder n (q,b)/p:ℕ):ℤ)*
          (∑ e ∈ E.filter (fun e => e ∣ b),(moebius e:ℝ)*geometryIndicator n P D (q,b) p e)
      else 0 := by
    let m := n-q*b
    by_cases h : valid n (q,b) ∧ (remainder n (q,b):ℤ) ∈ Ioc (lo q) (hi q)
    · rw [ite_eq_left h]
      have hbN : q*b<n := h.1.2.2
      have hm : m ≠ 0 := (Nat.sub_pos_of_lt hbN).ne'
      have hr : remainder n (q,b) = m := rfl
      rw [hr]
      have hf : P.filter (fun p => p ∣ m) = m.divisors.filter (fun p => p ∈ P) := by
        ext p
        simp [Nat.mem_divisors,hm,and_comm]
      let W (p e : ℕ) : Prop := e ∣ b ∧ common n e ∣ m/p ∧ D q e p ((m/p)/common n e)
      calc
        _ = ∑ p ∈ P.filter (fun p => p ∣ m),∑ e ∈ E,(if W p e then F q b p e else 0) := by
          rw [sum_filter]
          apply sum_congr rfl
          intro p _
          by_cases hpd : p ∣ m
          · simp [C,W,m,hbN,hpd]
          · rw [ite_eq_right hpd]
            exact sum_eq_zero (fun e _ => by simp [C,m,hpd])
        _ = _ := by
          rw [hf,sum_filter]
          apply sum_congr rfl
          intro p _
          by_cases hpP : p ∈ P
          · rw [ite_eq_left hpP,mul_sum,sum_filter]
            apply sum_congr rfl
            intro e _
            by_cases hed : e ∣ b <;>
              simp [W,geometryIndicator,hpP,hed,F,m,remainder,mul_ite,mul_comm,mul_left_comm]
          · rw [ite_eq_right hpP]
            simp [geometryIndicator,hpP]
    · rw [ite_eq_right h]
      apply sum_eq_zero
      intro p hpP
      apply sum_eq_zero
      intro e he
      apply ite_eq_right
      rintro ⟨hbQ,_,hpD,hgD,hu⟩
      have heq : p*(common n e*((m/p)/common n e)) = m := by
        rw [Nat.mul_div_cancel' hgD,Nat.mul_div_cancel' hpD]
      have hh := (hD q hqQ e he p hpP _ hu).2
      rw [heq] at hh
      exact h ⟨⟨hq q hqQ,(mem_Ioc.mp hb).1,hbQ⟩,hh⟩
  unfold geometry B33MovingBoundarySigned.signedMass shellPairs
  rw [sum_filter]
  refine Eq.trans ?_ (Finset.sum_product Q B _).symm
  apply sum_congr rfl
  intro q hqQ
  rw [hterm q hqQ,mul_sum]
  apply sum_congr rfl
  intro b hb
  rw [hpair q b hqQ hb,mul_ite,mul_zero]

def centered (n : ℕ) (Q P : Finset ℕ) (D : Mask) : ℝ :=
  geometry n Q P D-principal n Q P D

theorem centered_kernel (n : ℕ) (Q P : Finset ℕ) (D : Mask)
    (hD : ∀ q ∈ Q,∀ e ∈ Ioc 0 (U n),∀ p ∈ P,∀ u,
      D q e p u → p*(common n e*u)<n) :
    (centered n Q P D:ℂ) =
      ∑ q ∈ Q,(vonMangoldt q:ℂ)*∑ e ∈ Ioc 0 (U n),(moebius e:ℂ)*
        ∑ p ∈ P,∑ u ∈ (cofactors n e).filter (D q e p),B33CenteredGrid.weight n p q e u := by
  unfold centered geometry principal
  simp only [Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_intCast,Complex.ofReal_natCast]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  rw [←mul_sub,←sum_sub_distrib]
  apply congrArg (fun x : ℂ => (vonMangoldt q:ℂ)*x)
  apply sum_congr rfl
  intro e he
  rw [←mul_sub,sum_div,←sum_sub_distrib]
  apply congrArg (fun x : ℂ => (moebius e:ℂ)*x)
  apply sum_congr rfl
  intro p hp
  rw [mul_div_assoc,←mul_sub]
  simp only [geoTerms,principalMask,sum_filter]
  rw [sum_div,←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro u hu
  unfold B33CenteredGrid.weight B33CenteredRectangleKernel.error congruent
  by_cases hh : D q e p u
  · have hlt := hD q hq e he p hp u hh
    simp only [hh,hlt,true_and,ite_true,Int.natAbs_natCast]
    split_ifs <;> ring
  · simp [hh]

theorem centered_partition (n : ℕ) (Q P : Finset ℕ) (D D₁ D₂ : Mask)
    (hD : ∀ q ∈ Q,∀ e ∈ Ioc 0 (U n),∀ p ∈ P,∀ u,
      D q e p u → p*(common n e*u)<n)
    (h : ∀ q e p u,D q e p u ↔ D₁ q e p u ∨ D₂ q e p u)
    (hdis : ∀ q e p u,D₁ q e p u → ¬D₂ q e p u) :
    centered n Q P D = centered n Q P D₁+centered n Q P D₂ := by
  have h₁ q hq e he p hp u (hu : D₁ q e p u) :=
    hD q hq e he p hp u ((h q e p u).2 (Or.inl hu))
  have h₂ q hq e he p hp u (hu : D₂ q e p u) :=
    hD q hq e he p hp u ((h q e p u).2 (Or.inr hu))
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,centered_kernel n Q P D hD,centered_kernel n Q P D₁ h₁,
    centered_kernel n Q P D₂ h₂]
  simp only [←sum_add_distrib,←mul_add,sum_filter]
  apply sum_congr rfl
  intro q hq
  apply congrArg (fun x : ℂ => (vonMangoldt q:ℂ)*x)
  apply sum_congr rfl
  intro e he
  apply congrArg (fun x : ℂ => (moebius e:ℂ)*x)
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro u hu
  by_cases h₁ : D₁ q e p u
  · simp [h,h₁,hdis q e p u h₁]
  · by_cases h₂ : D₂ q e p u <;> simp [h,h₁,h₂]

theorem centered_shell_log_rates (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ Q P : Finset ℕ,Q ⊆ Icc 1 n →
      (∀ q ∈ Q,q.Prime ∧ U n < q ∧ q ≤ small n) → (∀ p ∈ P,0 < p) →
      ∀ (lo hi : ℕ → ℤ) (D : Mask),onShell n Q P lo hi D →
      (∀ q ∈ Ioc 0 (small n),span (lo q) (hi q) ≤ (n:ℝ)/(L n)^(2*a+68)) →
      |centered n Q P D| ≤ 6*(n:ℝ)/(L n)^a := by
  filter_upwards [B33MovingBoundaryDecay.signed_shell_log_rates a,
    B33PrincipalBoundaryTotal.shell_log_rates a] with n hG hP
  intro Q P hQ hqP hp lo hi D hD hV
  have hq : ∀ q ∈ Q,0 < q := fun q h => (hqP q h).1.pos
  have hgeom : |geometry n Q P D| ≤ 2*(n:ℝ)/(L n)^a := by
    rw [geometry_eq n Q P D lo hi hq hp hD]
    exact hG (U n) (shellPairs n Q lo hi) (fun _ hj => (mem_filter.mp hj).2.1)
      (fun j hj => (hqP j.1 (mem_product.mp (mem_filter.mp hj).1).1).2.2) lo hi
      (fun _ hj => (mem_filter.mp hj).2.2) hV (geometryIndicator n P D)
      (fun _ _ _ => by unfold geometryIndicator; split_ifs <;> norm_num)
  have hL : 1 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hprincipal : |principal n Q P D| ≤ 4*(n:ℝ)/(L n)^a := by
    rw [principal_eq n Q P D lo hi hp hD]
    apply hP Q hQ (fun q h => ⟨(hqP q h).1,(hqP q h).2.1⟩)
      (fun q e => shellProducts n q e lo hi) (principalIndicator n P D)
      (fun _ _ _ _ => by unfold principalIndicator; split_ifs <;> norm_num)
      (fun q _ => lo q) (fun q _ => hi q)
    · intro q hq e he
      exact filter_subset _ _
    · intro q hq e he m hm
      exact (mem_filter.mp hm).2
    · intro q hq e he
      exact (hV q (mem_Ioc.mpr ⟨(hqP q hq).1.pos,(hqP q hq).2.2⟩)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hL (by omega)))
  unfold centered
  exact ((abs_sub _ _).trans (add_le_add hgeom hprincipal)).trans_eq (by ring)

end
end B33BoundaryAssemble

end

section

namespace B33FrozenGridMasks

open Finset B33MixedConductorForm B33MovingBoundaryGrid B33BoundaryAssemble
open B33BoundaryReindex (cofactors)
open B33FrozenData (B2 B3)
open B33CoprimeProgressionCount (span)
open scoped Classical
noncomputable section

def band (n e : ℕ) : Finset ℕ := Ioc (B2 n/common n e) (B3 n/common n e)

def dyadic (a : ℕ) : ℕ := 2^a.log2

def sharp (n : ℕ) : Mask :=
  fun q e p u => u ∈ band n e ∧ includes n q p (common n e*u)

def grid (n H : ℕ) : Mask :=
  fun q e p u => u ∈ band n e ∧ includesCell n q p (dyadic (common n e*u)) H
    (cell (dyadic (common n e*u)) H (common n e*u))

def lost (n H : ℕ) : Mask :=
  fun q e p u => sharp n q e p u ∧ ¬grid n H q e p u

def loShell (n _V : ℕ) : ℕ → ℤ := lowerProduct n

def loShellEnd (n V : ℕ) (q : ℕ) : ℤ := lowerProduct n q+V

def hiShell (n V : ℕ) (q : ℕ) : ℤ := upperProduct n q-V

def hiShellEnd (n _V : ℕ) : ℕ → ℤ := upperProduct n

def lowerLost (n H V : ℕ) : Mask := fun q e p u =>
  lost n H q e p u ∧ ((p*(common n e*u):ℕ):ℤ) ∈ Ioc (loShell n V q) (loShellEnd n V q)

def upperLost (n H V : ℕ) : Mask := fun q e p u =>
  lost n H q e p u ∧ ¬((p*(common n e*u):ℕ):ℤ) ∈ Ioc (loShell n V q) (loShellEnd n V q)

theorem sharp_lt {n q e p u : ℕ} (h : sharp n q e p u) : p*(common n e*u)<n := by
  have hh := (exact_product_iff n q p _).1 h.2
  push_cast at hh
  have hq : (0:ℤ) ≤ (q:ℤ)*B2 n := by positivity
  exact_mod_cast (show (p:ℤ)*((common n e:ℤ)*u)<n by omega)

theorem sharp_mem_cofactors {n q e p u : ℕ} (he : 0 < e) (hp : 0 < p)
    (h : sharp n q e p u) : u ∈ cofactors n e := by
  have hg := Nat.gcd_pos_of_pos_right n he
  have hu : 0 < u := (Nat.zero_le _).trans_lt (mem_Ioc.mp h.1).1
  have hb : common n e*u ≤ n :=
    ((Nat.le_mul_of_pos_left _ hp).trans_lt (sharp_lt h)).le
  exact mem_Ioc.mpr ⟨hu,(Nat.le_div_iff_mul_le hg).2 (by rwa [mul_comm])⟩

theorem grid_sharp {n H q e p u : ℕ} (h : grid n H q e p u) : sharp n q e p u :=
  ⟨h.1,inside_of_cell h.2⟩

theorem sharp_split (n H q e p u : ℕ) :
    sharp n q e p u ↔ grid n H q e p u ∨ lost n H q e p u := by
  unfold lost
  exact ⟨fun h => (em (grid n H q e p u)).elim Or.inl (fun hn => Or.inr ⟨h,hn⟩),
    fun h => h.elim grid_sharp (fun hl => hl.1)⟩

theorem lost_split (n H V q e p u : ℕ) :
    lost n H q e p u ↔ lowerLost n H V q e p u ∨ upperLost n H V q e p u := by
  unfold lowerLost upperLost
  tauto

theorem lower_onShell (n H V : ℕ) (Q P : Finset ℕ) :
    onShell n Q P (loShell n V) (loShellEnd n V) (lowerLost n H V) := by
  intro q _ e _ p _ u hu
  exact ⟨sharp_lt hu.1.1,hu.2⟩

theorem upper_onShell (n H V : ℕ) (Q P : Finset ℕ) (hHV : n ≤ H*V) :
    onShell n Q P (hiShell n V) (hiShellEnd n V) (upperLost n H V) := by
  intro q _ e he p _ u hu
  have hg : 0 < common n e := Nat.gcd_pos_of_pos_right n (mem_Ioc.mp he).1
  have hu₀ : 0 < u := (Nat.zero_le _).trans_lt (mem_Ioc.mp hu.1.1.1).1
  have ha : dyadic (common n e*u) ≤ common n e*u := Nat.log2_self_le (Nat.mul_pos hg hu₀).ne'
  have hcell : ¬includesCell n q p (dyadic (common n e*u)) H
      (cell (dyadic (common n e*u)) H (common n e*u)) := fun hc => hu.1.2 ⟨hu.1.1.1,hc⟩
  exact ⟨sharp_lt hu.1.1,(omitted_shell ha hHV hu.1.1.2 hcell).resolve_left hu.2⟩

theorem shell_width (n V q : ℕ) :
    span (loShell n V q) (loShellEnd n V q) = V ∧
      span (hiShell n V q) (hiShellEnd n V q) = V := by
  have h (x : ℤ) : ((x+(V:ℤ):ℤ):ℝ)-(x:ℝ) = (V:ℝ) := by push_cast; ring
  have h' (x : ℤ) : (x:ℝ)-((x-(V:ℤ):ℤ):ℝ) = (V:ℝ) := by push_cast; ring
  unfold loShell loShellEnd hiShell hiShellEnd span
  simp only [h,h',max_eq_left (by positivity : (0:ℝ) ≤ V),and_self]

end
end B33FrozenGridMasks

end

section

namespace B33RankinGeometrySource

open Finset ArithmeticFunction B33BoundaryAssemble B33MixedConductorForm
open B33MovingBoundaryMass B33MovingBoundarySigned B33FrozenData
open B33RankinGeometryCount
open scoped Classical
noncomputable section

def divisorBad (D : Finset ℕ) (a : ℕ) : Prop := ∃ s ∈ D,s ∣ a

def badMask (n : ℕ) (D : Finset ℕ) (mask : Mask) : Mask :=
  fun q e p u => mask q e p u ∧ divisorBad D (common n e*u)

def exceptionalPairs (n : ℕ) (Q D : Finset ℕ) : Finset (ℕ×ℕ) :=
  (shellPairs n Q (fun _ => 0) (fun _ => (n:ℤ))).filter
    (fun j => divisorBad D (remainder n j))

theorem bad_indicator_zero (n : ℕ) (P D : Finset ℕ) (mask : Mask)
    (j : ℕ×ℕ) (p e : ℕ) (hp : p ∈ (remainder n j).divisors)
    (hj : ¬ divisorBad D (remainder n j)) :
    geometryIndicator n P (badMask n D mask) j p e=0 := by
  unfold geometryIndicator
  split_ifs with h
  · obtain ⟨s,hs,hsa⟩ := h.2.2.2
    have hsa' : s ∣ remainder n j/p := by
      simpa only [Nat.mul_div_cancel' h.2.1] using hsa
    exact (hj ⟨s,hs,hsa'.trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hp))⟩).elim
  · rfl

theorem signed_exceptional_restrict (n : ℕ) (Q P D : Finset ℕ) (mask : Mask) :
    signedMass n (U n) (shellPairs n Q (fun _ => 0) (fun _ => (n:ℤ)))
      (geometryIndicator n P (badMask n D mask)) =
    signedMass n (U n) (exceptionalPairs n Q D)
      (geometryIndicator n P (badMask n D mask)) := by
  unfold signedMass exceptionalPairs
  rw [sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases hj : divisorBad D (remainder n j)
  · simp only [hj,ite_true]
  · simp only [hj,ite_false]
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro p hp
    have hz : (∑ e ∈ (Ioc 0 (U n)).filter (fun d => d ∣ j.2),
        (moebius e:ℝ)*geometryIndicator n P (badMask n D mask) j p e)=0 := by
      apply sum_eq_zero
      intro e _
      rw [bad_indicator_zero n P D mask j p e hp hj,mul_zero]
    rw [hz,mul_zero]

theorem geometry_eq_exceptional (n : ℕ) (Q P D : Finset ℕ) (mask : Mask)
    (hq : ∀ q ∈ Q,0 < q) (hp : ∀ p ∈ P,0 < p)
    (hMask : onShell n Q P (fun _ => 0) (fun _ => (n:ℤ)) mask) :
    geometry n Q P (badMask n D mask)=
      signedMass n (U n) (exceptionalPairs n Q D)
        (geometryIndicator n P (badMask n D mask)) := by
  rw [geometry_eq n Q P (badMask n D mask) (fun _ => 0) (fun _ => (n:ℤ)) hq hp
    (fun q hq e he p hp u hu => hMask q hq e he p hp u hu.1)]
  exact signed_exceptional_restrict n Q P D mask

theorem original_bad_geometry (n : ℕ) (Q P D : Finset ℕ) (mask : Mask)
    (hq : ∀ q ∈ Q,0 < q) (hp : ∀ p ∈ P,0 < p)
    (hd : ∀ s ∈ D,0 < s) (hcop : ∀ q ∈ Q,∀ s ∈ D,q.Coprime s)
    (hMask : onShell n Q P (fun _ => 0) (fun _ => (n:ℤ)) mask) :
    |geometry n Q P (badMask n D mask)| ≤ (B33RHKernelMain.L n)^2 * Real.sqrt
      (((n:ℝ)*(∑ q ∈ Q,1/(q:ℝ))*(∑ s ∈ D,1/(s:ℝ))+
        (Q.card:ℝ)*(D.card:ℝ))*((n:ℝ)*(harmonic n:ℝ)^63)) := by
  have hS (j : ℕ×ℕ) (hj : j ∈ exceptionalPairs n Q D) :
      j.1 ∈ Q ∧ valid n j ∧ ∃ s ∈ D,s ∣ remainder n j := by
    obtain ⟨hj,hbad⟩ := mem_filter.mp hj
    obtain ⟨hjprod,hvalid,_⟩ := mem_filter.mp hj
    exact ⟨(mem_product.mp hjprod).1,hvalid,hbad⟩
  rw [geometry_eq_exceptional n Q P D mask hq hp hMask]
  exact (signed_le n (U n) (exceptionalPairs n Q D) (fun j hj => (hS j hj).2.1)
    (geometryIndicator n P (badMask n D mask))
    (fun _ _ _ => by unfold geometryIndicator; split_ifs <;> norm_num)).trans
      (bad_absolute_mass n Q D (exceptionalPairs n Q D) hq hd hcop hS)

theorem grid_submask_window (n H : ℕ) (Q P : Finset ℕ) (mask : Mask)
    (hp : ∀ p ∈ P,0 < p)
    (hgrid : ∀ q e p u,mask q e p u → B33FrozenGridMasks.grid n H q e p u) :
    onShell n Q P (fun _ => 0) (fun _ => (n:ℤ)) mask := by
  intro q _ e he p hpP u hu
  have hh := B33FrozenGridMasks.grid_sharp (hgrid q e p u hu)
  have hg : 0 < common n e := Nat.gcd_pos_of_pos_right n (mem_Ioc.mp he).1
  have hu₀ : 0 < u := (Nat.zero_le _).trans_lt (mem_Ioc.mp hh.1).1
  have hprod : 0 < p*(common n e*u) := Nat.mul_pos (hp p hpP) (Nat.mul_pos hg hu₀)
  refine ⟨B33FrozenGridMasks.sharp_lt hh,mem_Ioc.mpr ⟨?_,?_⟩⟩
  · change (0:ℤ) < ((p*(common n e*u):ℕ):ℤ)
    exact_mod_cast hprod
  · change ((p*(common n e*u):ℕ):ℤ) ≤ (n:ℤ)
    exact_mod_cast (B33FrozenGridMasks.sharp_lt hh).le

end
end B33RankinGeometrySource

end

section

namespace B33RankinHarmonicMass

open Finset B33RankinGeometrySource B33MovingBoundaryMass B33DivisorMoment
open scoped Classical
noncomputable section

theorem multiples_reciprocal (N s : ℕ) (hs : 0 < s) :
    (∑ a ∈ (Ioc 0 N).filter (fun a => s ∣ a),1/(a:ℝ)) ≤
      (1/(s:ℝ))*(harmonic N:ℝ) := by
  have hI : Ioc 0 N=Ico 1 (N+1) := by ext a; simp only [mem_Ioc,mem_Ico]; omega
  rw [hI,B33RowCoprimeCompletion.multiples_interval (by omega) (by omega) hs]
  simp only [Nat.sub_self,Nat.zero_div,Nat.zero_add,Nat.add_sub_cancel]
  have hsub : Ico 1 (N/s+1) ⊆ Ioc 0 N := by
    intro a ha
    obtain ⟨ha,hN⟩ := mem_Ico.mp ha
    exact mem_Ioc.mpr ⟨ha,(Nat.lt_succ_iff.mp hN).trans (Nat.div_le_self N s)⟩
  calc
    _ = (1/(s:ℝ))*∑ a ∈ Ico 1 (N/s+1),1/(a:ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      simp only [Nat.cast_mul,one_div,mul_inv_rev]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [real_harmonic_eq_sum]
      simpa only [one_div] using sum_le_sum_of_subset_of_nonneg
        (f:=fun a : ℕ => 1/(a:ℝ)) hsub (fun _ _ _ => by positivity)

theorem bad_reciprocal (N : ℕ) (D A : Finset ℕ)
    (hd : ∀ s ∈ D,0 < s) (hA : A ⊆ Ioc 0 N)
    (hbad : ∀ a ∈ A,divisorBad D a) :
    (∑ a ∈ A,1/(a:ℝ)) ≤ (harmonic N:ℝ)*(∑ s ∈ D,1/(s:ℝ)) := by
  calc
    _ ≤ ∑ a ∈ A,∑ s ∈ D,if s ∣ a then 1/(a:ℝ) else 0 := by
      apply sum_le_sum
      intro a ha
      obtain ⟨s,hs,hsa⟩ := hbad a ha
      have hh := single_le_sum (s:=D) (f:=fun d => if d ∣ a then 1/(a:ℝ) else 0)
        (fun d _ => by split_ifs <;> positivity) hs
      simpa only [if_pos hsa] using hh
    _ = ∑ s ∈ D,∑ a ∈ A.filter (fun a => s ∣ a),1/(a:ℝ) := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ s ∈ D,(1/(s:ℝ))*(harmonic N:ℝ) := by
      apply sum_le_sum
      intro s hs
      have hsub : A.filter (fun a => s ∣ a) ⊆ (Ioc 0 N).filter (fun a => s ∣ a) :=
        filter_subset_filter _ hA
      exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (multiples_reciprocal N s (hd s hs))
    _ = _ := by rw [←sum_mul]; ring

theorem bad_divisor_square (N : ℕ) (D A : Finset ℕ)
    (hd : ∀ s ∈ D,0 < s) (hA : A ⊆ Ioc 0 N)
    (hbad : ∀ a ∈ A,divisorBad D a) :
    (∑ a ∈ A,(tau a)^2/(a:ℝ)) ≤ Real.sqrt
      ((harmonic N:ℝ)^16*((harmonic N:ℝ)*(∑ s ∈ D,1/(s:ℝ)))) := by
  let x := fun a : ℕ => (tau a)^2*Real.sqrt (1/(a:ℝ))
  let y := fun a : ℕ => Real.sqrt (1/(a:ℝ))
  have hsqrt (a : ℕ) : (Real.sqrt (1/(a:ℝ)))^2=1/(a:ℝ) :=
    Real.sq_sqrt (by positivity)
  have hxy (a : ℕ) : x a*y a=(tau a)^2/(a:ℝ) := by
    dsimp only [x,y]
    rw [mul_assoc,←pow_two,hsqrt]
    ring
  have hx (a : ℕ) : (x a)^2=(tau a)^4/(a:ℝ) := by
    dsimp only [x]
    rw [mul_pow,hsqrt]
    ring
  have hcs := sum_mul_sq_le_sq_mul_sq A x y
  simp only [hxy,hx,y,hsqrt] at hcs
  have hfourth : (∑ a ∈ A,(tau a)^4/(a:ℝ)) ≤ (harmonic N:ℝ)^16 := by
    exact (sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => by unfold tau; positivity)).trans
      (B33SharedZero.harmonic_divisor_fourth N)
  apply (sq_le_sq₀ (sum_nonneg (fun _ _ => by unfold tau; positivity))
    (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (mul_nonneg (pow_nonneg (real_harmonic_nonneg N) 16)
    (mul_nonneg (real_harmonic_nonneg N) (sum_nonneg (fun _ _ => by positivity))))]
  exact hcs.trans (mul_le_mul hfourth (bad_reciprocal N D A hd hA hbad)
    (sum_nonneg (fun _ _ => by positivity)) (pow_nonneg (real_harmonic_nonneg N) 16))

end
end B33RankinHarmonicMass

end

section

namespace B33RankinPrincipalWeights

open Finset B33MovingBoundaryMass B33DivisorMoment
open scoped Classical
noncomputable section

theorem inverse_totient_le_divisor (e : ℕ) (he : 0 < e) :
    1/(e.totient:ℝ) ≤ tau e/(e:ℝ) := by
  have hφ : (0:ℝ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr he
  have heR : (0:ℝ) < e := by exact_mod_cast he
  have h : (e:ℝ) ≤ (e.totient:ℝ)*tau e := by
    unfold tau
    exact_mod_cast B33PrincipalWeights.totient_mul_card he
  exact (div_le_div_iff₀ hφ heR).mpr (by nlinarith only [h])

theorem inverse_totient_harmonic (U : ℕ) :
    (∑ e ∈ Ioc 0 U,1/(e.totient:ℝ)) ≤ (harmonic U:ℝ)^2 := by
  exact (sum_le_sum (fun e he => inverse_totient_le_divisor e (mem_Ioc.mp he).1)).trans
    (B33PrincipalWeights.divisor_harmonic U)

theorem multiples_totient_harmonic (U d : ℕ) (hd : 0 < d) :
    (∑ e ∈ (Ioc 0 U).filter (fun e => d ∣ e),(d.totient:ℝ)/(e.totient:ℝ)) ≤
      (harmonic U:ℝ)^2 := by
  have hI : Ioc 0 U=Ico 1 (U+1) := by ext a; simp only [mem_Ioc,mem_Ico]; omega
  rw [hI,B33RowCoprimeCompletion.multiples_interval (by omega) (by omega) hd]
  simp only [Nat.sub_self,Nat.zero_div,Nat.zero_add,Nat.add_sub_cancel]
  have hsub : Ico 1 (U/d+1) ⊆ Ioc 0 U := by
    intro k hk
    obtain ⟨hk,hU⟩ := mem_Ico.mp hk
    exact mem_Ioc.mpr ⟨hk,(Nat.lt_succ_iff.mp hU).trans (Nat.div_le_self U d)⟩
  calc
    _ ≤ ∑ k ∈ Ico 1 (U/d+1),1/(k.totient:ℝ) := by
      apply sum_le_sum
      intro k hk
      have hk₀ : 0 < k := (mem_Ico.mp hk).1
      have hkφ : (0:ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr hk₀
      have hdkφ : (0:ℝ) < (d*k).totient := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hd hk₀)
      apply (div_le_div_iff₀ hdkφ hkφ).mpr
      simpa only [one_mul,Nat.cast_mul] using
        (Nat.cast_le (α:=ℝ)).mpr (Nat.totient_super_multiplicative d k)
    _ ≤ ∑ k ∈ Ioc 0 U,1/(k.totient:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := inverse_totient_harmonic U

theorem gcd_inverse_totient (a U : ℕ) (ha : 0 < a) :
    (∑ e ∈ Ioc 0 U,((a.gcd e:ℕ):ℝ)/(e.totient:ℝ)) ≤
      tau a*(harmonic U:ℝ)^2 := by
  calc
    _ = ∑ e ∈ Ioc 0 U,∑ d ∈ a.divisors,
        if d ∣ e then (d.totient:ℝ)/(e.totient:ℝ) else 0 := by
      apply sum_congr rfl
      intro e _
      rw [←sum_filter,←sum_div]
      have hf : a.divisors.filter (fun d => d ∣ e)=(a.gcd e).divisors := by
        ext d
        simp [Nat.mem_divisors,Nat.dvd_gcd_iff,ha.ne',
          (Nat.gcd_pos_of_pos_left e ha).ne',and_assoc]
      rw [hf]
      exact congrArg (fun x : ℝ => x/(e.totient:ℝ))
        (by exact_mod_cast (Nat.sum_totient (a.gcd e)).symm)
    _ ≤ ∑ _d ∈ a.divisors,(harmonic U:ℝ)^2 := by
      rw [sum_comm]
      apply sum_le_sum
      intro d hd
      rw [←sum_filter]
      exact multiples_totient_harmonic U d (Nat.pos_of_mem_divisors hd)
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; rfl

theorem gcd_of_principal_unit (n q e u : ℕ)
    (hu : u.Coprime (B33MixedConductorForm.modulus n q e)) :
    (B33MixedConductorForm.common n e*u).gcd e=B33MixedConductorForm.common n e := by
  let g := B33MixedConductorForm.common n e
  let d := e/g
  have heq : g*d=e := Nat.mul_div_cancel' (Nat.gcd_dvd_right n e)
  have hud : u.Coprime d := hu.coprime_dvd_right (dvd_mul_left d q)
  change (g*u).gcd e=g
  rw [←heq,Nat.gcd_mul_left,hud.gcd_eq_one,mul_one]

theorem principal_inverse_totient (n q e : ℕ) (hq : q.Prime)
    (he : 0 < e) (hqe : q.Coprime e) (hs : Squarefree e) :
    1/(B33MixedConductorForm.modulus n q e).totient ≤
      2*(B33MixedConductorForm.common n e:ℝ)/((q:ℝ)*(e.totient:ℝ)) := by
  let g := B33MixedConductorForm.common n e
  let d := e/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n he
  have heq : g*d=e := Nat.mul_div_cancel' (Nat.gcd_dvd_right n e)
  have hd : 0 < d := Nat.pos_of_mul_pos_left (heq ▸ he)
  have hgd : g.Coprime d := (Nat.squarefree_mul_iff.mp (heq.symm ▸ hs)).1
  have hqd : q.Coprime d := hqe.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right n e))
  have heφ : e.totient=g.totient*d.totient := by rw [←heq,Nat.totient_mul hgd]
  have hcφ : (B33MixedConductorForm.modulus n q e).totient=(q-1)*d.totient := by
    change (q*d).totient=(q-1)*d.totient
    rw [Nat.totient_mul hqd,Nat.totient_prime hq]
  have hnat : q*e.totient ≤ 2*g*(B33MixedConductorForm.modulus n q e).totient := by
    rw [heφ,hcφ]
    calc
      _ ≤ q*(g*d.totient) := Nat.mul_le_mul_left q (Nat.mul_le_mul_right _ (Nat.totient_le g))
      _ ≤ (2*(q-1))*(g*d.totient) := Nat.mul_le_mul_right _ (by have := hq.two_le; omega)
      _ = _ := by ring
  have hφ : (0:ℝ) < (B33MixedConductorForm.modulus n q e).totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hq.pos hd)
  have hden : (0:ℝ) < (q:ℝ)*(e.totient:ℝ) := by
    exact mul_pos (by exact_mod_cast hq.pos) (by exact_mod_cast Nat.totient_pos.mpr he)
  apply (div_le_div_iff₀ hφ hden).mpr
  simpa only [one_mul,Nat.cast_mul,Nat.cast_ofNat] using (Nat.cast_le (α:=ℝ)).mpr hnat

end
end B33RankinPrincipalWeights

end

section

namespace B33RankinPrincipalRow

open Finset ArithmeticFunction B33BoundaryAssemble B33BoundaryReindex
open B33MixedConductorForm B33MovingBoundaryMass B33FrozenData
open B33RankinGeometrySource B33RankinPrincipalWeights
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

theorem cofactor_reindex {R : Type*} [AddCommMonoid R] (n e : ℕ) (he : 0 < e)
    (F : ℕ → R) :
    (∑ u ∈ cofactors n e,F (common n e*u))=
      ∑ a ∈ (Ioc 0 n).filter (fun a => common n e ∣ a),F a := by
  have hg : 0 < common n e := Nat.gcd_pos_of_pos_right n he
  apply sum_bij (fun u _ => common n e*u)
  · intro u hu
    obtain ⟨hu,hun⟩ := mem_Ioc.mp hu
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hg hu,
      by simpa only [mul_comm] using (Nat.le_div_iff_mul_le hg).mp hun⟩,dvd_mul_right _ _⟩
  · intro u _ v _ huv
    exact Nat.eq_of_mul_eq_mul_left hg huv
  · intro a ha
    obtain ⟨ha,hdiv⟩ := mem_filter.mp ha
    obtain ⟨ha₀,han⟩ := mem_Ioc.mp ha
    refine ⟨a/common n e,mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha₀ hdiv) hg,
      Nat.div_le_div_right han⟩,Nat.mul_div_cancel' hdiv⟩
  · intro u _
    rfl

def pointRow (n q e : ℕ) (P : Finset ℕ) (mask : Mask) (a : ℕ) : ℝ :=
  if common n e ∣ a then B33TrueShift.trunc (U n) (a:ℤ)*
    (∑ p ∈ P,if principalMask n q e mask p (a/common n e) then vonMangoldt p else 0)
  else 0

theorem principal_row_reindex (n q e : ℕ) (P : Finset ℕ) (mask : Mask) (he : 0 < e) :
    (∑ p ∈ P,vonMangoldt p*∑ u ∈ (cofactors n e).filter (principalMask n q e mask p),
      B33TrueShift.trunc (U n) ((common n e*u:ℕ):ℤ))=
      ∑ a ∈ Ioc 0 n,pointRow n q e P mask a := by
  have hg : 0 < common n e := Nat.gcd_pos_of_pos_right n he
  calc
    _ = ∑ u ∈ cofactors n e,B33TrueShift.trunc (U n) ((common n e*u:ℕ):ℤ)*
        (∑ p ∈ P,if principalMask n q e mask p u then vonMangoldt p else 0) := by
      simp only [sum_filter,mul_sum,mul_ite,mul_zero]
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro p _
      split_ifs <;> ring
    _ = ∑ a ∈ (Ioc 0 n).filter (fun a => common n e ∣ a),
        B33TrueShift.trunc (U n) (a:ℤ)*
          (∑ p ∈ P,if principalMask n q e mask p (a/common n e) then vonMangoldt p else 0) := by
      rw [←cofactor_reindex n e he]
      apply sum_congr rfl
      intro u _
      rw [Nat.mul_div_cancel_left u hg]
    _ = _ := by rw [sum_filter]; rfl

theorem prime_mask_sum (n a : ℕ) (P : Finset ℕ) (test : ℕ → Prop)
    (ha : 0 < a) (hp : ∀ p ∈ P,0 < p)
    (hprod : ∀ p ∈ P,test p → p*a<n) :
    (∑ p ∈ P,if test p then vonMangoldt p else 0) ≤ (n:ℝ)/(a:ℝ)*L n := by
  let F := P.filter test
  have hsub : F ⊆ Ioc 0 (n/a) := by
    intro p hpF
    obtain ⟨hpP,hpT⟩ := mem_filter.mp hpF
    exact mem_Ioc.mpr ⟨hp p hpP,(Nat.le_div_iff_mul_le ha).mpr (hprod p hpP hpT).le⟩
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hcard : (F.card:ℝ) ≤ (n:ℝ)/a := by
    apply (Nat.cast_le.mpr (card_le_card hsub)).trans
    simpa only [Nat.card_Ioc,Nat.sub_zero] using (Nat.cast_div_le (α:=ℝ) (m:=n) (n:=a))
  rw [←sum_filter]
  calc
    _ ≤ ∑ _p ∈ F,L n := by
      apply sum_le_sum
      intro p hpF
      have hpP := (mem_filter.mp hpF).1
      have hpN : p ≤ n := (mem_Ioc.mp (hsub hpF)).2.trans (Nat.div_le_self _ _)
      have hlog := Real.log_le_log (by exact_mod_cast hp p hpP : (0:ℝ) < p)
        (by exact_mod_cast hpN : (p:ℝ) ≤ n)
      exact vonMangoldt_le_log.trans (by unfold L; linarith only [hlog])
    _ = (F.card:ℝ)*L n := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hL

theorem trunc_abs (n a : ℕ) (ha : 0 < a) :
    |B33TrueShift.trunc (U n) (a:ℤ)| ≤ tau a := by
  have h := B33PrincipalBoundary.scaled_trunc_abs (g:=1) (u:=a) (U:=U n) (by norm_num) ha
  simpa only [one_mul,tau,Nat.divisors_one,card_singleton,Nat.cast_one,one_mul] using h

end
end B33RankinPrincipalRow

end

section

namespace B33RankinPrincipalPoint

open Finset ArithmeticFunction B33BoundaryAssemble B33BoundaryReindex
open B33MixedConductorForm B33MovingBoundaryMass B33FrozenData
open B33RankinGeometrySource B33RankinPrincipalWeights B33RankinPrincipalRow
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

theorem point_bound (n q e a : ℕ) (P D : Finset ℕ) (mask : Mask)
    (hq : q.Prime) (he : 0 < e) (hqe : q.Coprime e) (ha : a ∈ Ioc 0 n)
    (hp : ∀ p ∈ P,0 < p)
    (hMask : ∀ p ∈ P,∀ u,mask q e p u → p*(common n e*u)<n) :
    |(moebius e:ℝ)*pointRow n q e P (badMask n D mask) a/
        ((modulus n q e).totient:ℝ)| ≤
      if divisorBad D a then
        (2*(n:ℝ)*L n/(q:ℝ))*(tau a/(a:ℝ))*((a.gcd e:ℝ)/(e.totient:ℝ))
      else 0 := by
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hR : 0 ≤ (2*(n:ℝ)*L n/(q:ℝ))*(tau a/(a:ℝ))*
      ((a.gcd e:ℝ)/(e.totient:ℝ)) := by unfold tau; positivity
  by_cases hbad : divisorBad D a
  · rw [if_pos hbad]
    by_cases hga : common n e ∣ a
    · by_cases hunit : (a/common n e).Coprime (modulus n q e)
      · by_cases hs : Squarefree e
        · have hgcd := gcd_of_principal_unit n q e (a/common n e) hunit
          rw [Nat.mul_div_cancel' hga] at hgcd
          have hpoint : pointRow n q e P (badMask n D mask) a=
              B33TrueShift.trunc (U n) (a:ℤ)*
                (∑ p ∈ P,if mask q e p (a/common n e) then vonMangoldt p else 0) := by
            unfold pointRow
            rw [if_pos hga]
            apply congrArg (fun z : ℝ => B33TrueShift.trunc (U n) (a:ℤ)*z)
            apply sum_congr rfl
            intro p _
            have hpred : principalMask n q e (badMask n D mask) p (a/common n e) ↔
                mask q e p (a/common n e) := by
              dsimp only [principalMask,badMask]
              rw [Nat.mul_div_cancel' hga]
              exact ⟨fun h => h.1.1,fun h => ⟨⟨h,hbad⟩,hunit⟩⟩
            simp only [hpred]
          have hsum := prime_mask_sum n a P (fun p => mask q e p (a/common n e))
            (mem_Ioc.mp ha).1 hp (fun p hpP hm => by
              simpa only [Nat.mul_div_cancel' hga] using hMask p hpP (a/common n e) hm)
          have hsum₀ : 0 ≤ ∑ p ∈ P,
              if mask q e p (a/common n e) then vonMangoldt p else 0 := by
            apply sum_nonneg
            intro p _
            split_ifs <;> first | exact vonMangoldt_nonneg | exact le_rfl
          have hφ : 0 ≤ ((modulus n q e).totient:ℝ) := Nat.cast_nonneg _
          rw [hpoint,abs_div,abs_mul,abs_mul,abs_of_nonneg hsum₀,abs_of_nonneg hφ]
          rw [←mul_assoc]
          have htr : |(moebius e:ℝ)| * |B33TrueShift.trunc (U n) (a:ℤ)| ≤ tau a := by
            simpa only [one_mul] using mul_le_mul (B33Kernel.moebius_abs_le e)
              (trunc_abs n a (mem_Ioc.mp ha).1) (abs_nonneg _) zero_le_one
          calc
            _ ≤ (tau a*((n:ℝ)/(a:ℝ)*L n))/((modulus n q e).totient:ℝ) := by
              apply div_le_div_of_nonneg_right _ hφ
              exact mul_le_mul htr hsum hsum₀ (by unfold tau; positivity)
            _ = (tau a*((n:ℝ)/(a:ℝ)*L n))*(1/((modulus n q e).totient:ℝ)) := by ring
            _ ≤ (tau a*((n:ℝ)/(a:ℝ)*L n))*
                (2*(common n e:ℝ)/((q:ℝ)*(e.totient:ℝ))) :=
              mul_le_mul_of_nonneg_left (principal_inverse_totient n q e hq he hqe hs)
                (by unfold tau; positivity)
            _ = _ := by
              rw [hgcd]
              simp only [div_eq_mul_inv,mul_inv_rev]
              ring
        · simp only [moebius_eq_zero_of_not_squarefree hs,Int.cast_zero,zero_mul,zero_div,abs_zero]
          exact hR
      · simpa only [pointRow,if_pos hga,principalMask,hunit,and_false,ite_false,
          sum_const_zero,mul_zero,zero_div,abs_zero] using hR
    · simpa only [pointRow,if_neg hga,mul_zero,zero_div,abs_zero] using hR
  · rw [if_neg hbad]
    by_cases hga : common n e ∣ a
    · simp only [pointRow,if_pos hga,principalMask,badMask,Nat.mul_div_cancel' hga,
        hbad,and_false,false_and,ite_false,sum_const_zero,mul_zero,zero_div,abs_zero,le_refl]
    · simp only [pointRow,if_neg hga,mul_zero,zero_div,abs_zero,le_refl]

end
end B33RankinPrincipalPoint

end

section

namespace B33RankinPrincipalSource

open Finset ArithmeticFunction B33BoundaryAssemble B33BoundaryReindex
open B33MixedConductorForm B33MovingBoundaryMass B33FrozenData
open B33RankinGeometrySource B33RankinPrincipalWeights B33RankinPrincipalRow
open B33RankinPrincipalPoint B33RankinHarmonicMass
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def badCofactors (n : ℕ) (D : Finset ℕ) : Finset ℕ :=
  (Ioc 0 n).filter (divisorBad D)

theorem principal_cofactor_expansion (n : ℕ) (Q P : Finset ℕ) (mask : Mask) :
    principal n Q P mask = ∑ q ∈ Q,vonMangoldt q*
      (∑ a ∈ Ioc 0 n,∑ e ∈ Ioc 0 (U n),
        (moebius e:ℝ)*pointRow n q e P mask a/((modulus n q e).totient:ℝ)) := by
  unfold B33BoundaryAssemble.principal
  apply sum_congr rfl
  intro q _
  apply congrArg (fun z : ℝ => vonMangoldt q*z)
  calc
    _ = ∑ e ∈ Ioc 0 (U n),∑ a ∈ Ioc 0 n,
        (moebius e:ℝ)*pointRow n q e P mask a/((modulus n q e).totient:ℝ) := by
      apply sum_congr rfl
      intro e he
      rw [principal_row_reindex n q e P mask (mem_Ioc.mp he).1,sum_div,mul_sum]
      apply sum_congr rfl
      intro a _
      ring
    _ = _ := sum_comm

theorem original_bad_principal_weight (n : ℕ) (Q P D : Finset ℕ) (mask : Mask)
    (hq : ∀ q ∈ Q,q.Prime ∧ U n < q) (hp : ∀ p ∈ P,0 < p)
    (hMask : onShell n Q P (fun _ => 0) (fun _ => (n:ℤ)) mask) :
    |principal n Q P (badMask n D mask)| ≤
      2*(n:ℝ)*L n*(∑ q ∈ Q,vonMangoldt q/(q:ℝ))*(harmonic (U n):ℝ)^2*
        (∑ a ∈ badCofactors n D,(tau a)^2/(a:ℝ)) := by
  let B := ∑ a ∈ badCofactors n D,(tau a)^2/(a:ℝ)
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hB : 0 ≤ B := by dsimp only [B]; apply sum_nonneg; intro a _; unfold tau; positivity
  have hrow (q : ℕ) (hqQ : q ∈ Q) (a : ℕ) (ha : a ∈ Ioc 0 n) :
      (∑ e ∈ Ioc 0 (U n),|(moebius e:ℝ)*pointRow n q e P (badMask n D mask) a/
        ((modulus n q e).totient:ℝ)|) ≤
      if divisorBad D a then
        (2*(n:ℝ)*L n/(q:ℝ))*(harmonic (U n):ℝ)^2*((tau a)^2/(a:ℝ)) else 0 := by
    have hpoint (e : ℕ) (he : e ∈ Ioc 0 (U n)) :=
      point_bound n q e a P D mask (hq q hqQ).1 (mem_Ioc.mp he).1
        ((hq q hqQ).1.coprime_iff_not_dvd.mpr (fun hdiv =>
          (not_le_of_gt ((mem_Ioc.mp he).2.trans_lt (hq q hqQ).2))
            (Nat.le_of_dvd (mem_Ioc.mp he).1 hdiv))) ha hp
        (fun p hpP u hu => (hMask q hqQ e he p hpP u hu).1)
    by_cases hbad : divisorBad D a
    · simp only [if_pos hbad] at hpoint ⊢
      calc
        _ ≤ ∑ e ∈ Ioc 0 (U n),(2*(n:ℝ)*L n/(q:ℝ))*(tau a/(a:ℝ))*
            ((a.gcd e:ℝ)/(e.totient:ℝ)) := sum_le_sum hpoint
        _ = (2*(n:ℝ)*L n/(q:ℝ))*(tau a/(a:ℝ))*
            (∑ e ∈ Ioc 0 (U n),(a.gcd e:ℝ)/(e.totient:ℝ)) := by rw [mul_sum]
        _ ≤ (2*(n:ℝ)*L n/(q:ℝ))*(tau a/(a:ℝ))*(tau a*(harmonic (U n):ℝ)^2) :=
          mul_le_mul_of_nonneg_left (gcd_inverse_totient a (U n) (mem_Ioc.mp ha).1)
            (by unfold tau; positivity)
        _ = _ := by ring
    · simpa only [if_neg hbad,sum_const_zero] using sum_le_sum hpoint
  have hrowSum (q : ℕ) (hqQ : q ∈ Q) :
      (∑ a ∈ Ioc 0 n,∑ e ∈ Ioc 0 (U n),
        |(moebius e:ℝ)*pointRow n q e P (badMask n D mask) a/
          ((modulus n q e).totient:ℝ)|) ≤
        (2*(n:ℝ)*L n/(q:ℝ))*(harmonic (U n):ℝ)^2*B := by
    calc
      _ ≤ ∑ a ∈ Ioc 0 n,if divisorBad D a then
          (2*(n:ℝ)*L n/(q:ℝ))*(harmonic (U n):ℝ)^2*((tau a)^2/(a:ℝ)) else 0 :=
        sum_le_sum (hrow q hqQ)
      _ = _ := by
        dsimp only [B,badCofactors]
        rw [←sum_filter,←mul_sum]
  rw [principal_cofactor_expansion]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ q ∈ Q,vonMangoldt q*
        (∑ a ∈ Ioc 0 n,∑ e ∈ Ioc 0 (U n),
          |(moebius e:ℝ)*pointRow n q e P (badMask n D mask) a/
            ((modulus n q e).totient:ℝ)|) := by
      apply sum_le_sum
      intro q _
      rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg]
      apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _))
    _ ≤ ∑ q ∈ Q,vonMangoldt q*
        ((2*(n:ℝ)*L n/(q:ℝ))*(harmonic (U n):ℝ)^2*B) :=
      sum_le_sum (fun q hqQ => mul_le_mul_of_nonneg_left (hrowSum q hqQ) vonMangoldt_nonneg)
    _ = _ := by
      change _ = 2*(n:ℝ)*L n*(∑ q ∈ Q,vonMangoldt q/(q:ℝ))*(harmonic (U n):ℝ)^2*B
      simp only [mul_sum,sum_mul]
      apply sum_congr rfl
      intro q _
      ring

theorem original_bad_principal (n : ℕ) (Q P D : Finset ℕ) (mask : Mask)
    (hq : ∀ q ∈ Q,q.Prime ∧ U n < q) (hp : ∀ p ∈ P,0 < p)
    (hd : ∀ s ∈ D,0 < s)
    (hMask : onShell n Q P (fun _ => 0) (fun _ => (n:ℤ)) mask) :
    |principal n Q P (badMask n D mask)| ≤
      2*(n:ℝ)*L n*(∑ q ∈ Q,vonMangoldt q/(q:ℝ))*(harmonic (U n):ℝ)^2*
        Real.sqrt ((harmonic n:ℝ)^16*((harmonic n:ℝ)*(∑ s ∈ D,1/(s:ℝ)))) := by
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  exact (original_bad_principal_weight n Q P D mask hq hp hMask).trans
    (mul_le_mul_of_nonneg_left
      (bad_divisor_square n D (badCofactors n D) hd (filter_subset _ _)
        (fun _ ha => (mem_filter.mp ha).2))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) hL)
        (sum_nonneg (fun _ _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))))
          (sq_nonneg _)))

end
end B33RankinPrincipalSource

end

section

namespace B33CompatibleGeometryCount

open Finset B33RankinGeometryCount B33RankinGeometrySource B33MovingBoundaryMass
open B33MovingBoundarySigned B33BoundaryAssemble B33FrozenData
open scoped Classical
noncomputable section

theorem coprime_remainder (n q b : ℕ) (hqn : q.Coprime n) (hprod : q*b ≤ n) :
    q.Coprime (n-q*b) := by
  apply (Nat.coprime_add_mul_left_right q (n-q*b) b).mp
  rwa [Nat.sub_add_cancel hprod]

theorem compatible_bad_pair_count (n : ℕ) (Q D : Finset ℕ) (S : Finset (ℕ×ℕ))
    (hq : ∀ q ∈ Q,0 < q) (hd : ∀ s ∈ D,0 < s)
    (hqn : ∀ q ∈ Q,q.Coprime n)
    (hS : ∀ j ∈ S,j.1 ∈ Q ∧ valid n j ∧ ∃ s ∈ D,s ∣ remainder n j) :
    (S.card:ℝ) ≤ (n:ℝ)*(∑ q ∈ Q,1/(q:ℝ))*(∑ s ∈ D,1/(s:ℝ))+
      (Q.card:ℝ)*(D.card:ℝ) := by
  have hrow (q : ℕ) (hqQ : q ∈ Q) :
      ((S.filter (fun j => j.1=q)).card:ℝ) ≤
        (n:ℝ)*(1/(q:ℝ))*(∑ s ∈ D,1/(s:ℝ))+(D.card:ℝ) := by
    let Dq := D.filter (fun s => q.Coprime s)
    let F := S.filter (fun j => j.1=q)
    have hF (j : ℕ×ℕ) (hj : j ∈ F) :
        j.1 ∈ ({q}:Finset ℕ) ∧ valid n j ∧ ∃ s ∈ Dq,s ∣ remainder n j := by
      obtain ⟨hjS,hjq⟩ := mem_filter.mp hj
      obtain ⟨_,hv,s,hs,hdiv⟩ := hS j hjS
      have hqrem : q.Coprime (remainder n j) := by
        have hh := coprime_remainder n j.1 j.2 (hjq.symm ▸ hqn q hqQ) hv.2.2.le
        simpa only [remainder,hjq] using hh
      exact ⟨mem_singleton.mpr hjq,hv,s,mem_filter.mpr ⟨hs,hqrem.coprime_dvd_right hdiv⟩,hdiv⟩
    have hc := bad_pair_count n {q} Dq F
      (fun r hr => by rw [mem_singleton.mp hr]; exact hq q hqQ)
      (fun s hs => hd s (mem_filter.mp hs).1)
      (fun r hr s hs => by rw [mem_singleton.mp hr]; exact (mem_filter.mp hs).2) hF
    simp only [sum_singleton,card_singleton,Nat.cast_one,one_mul] at hc
    apply hc.trans
    exact add_le_add
      (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
          (by positivity))
      (by exact_mod_cast card_le_card (filter_subset (fun s => q.Coprime s) D))
  have hf := card_eq_sum_card_fiberwise (f:=Prod.fst) (s:=S) (t:=Q)
    (fun j hj => (hS j hj).1)
  calc
    _ = ∑ q ∈ Q,((S.filter (fun j => j.1=q)).card:ℝ) := by exact_mod_cast hf
    _ ≤ ∑ q ∈ Q,((n:ℝ)*(1/(q:ℝ))*(∑ s ∈ D,1/(s:ℝ))+(D.card:ℝ)) := sum_le_sum hrow
    _ = _ := by simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,←sum_mul]

theorem compatible_bad_geometry (n : ℕ) (Q P D : Finset ℕ) (mask : Mask)
    (hq : ∀ q ∈ Q,0 < q) (hp : ∀ p ∈ P,0 < p)
    (hd : ∀ s ∈ D,0 < s) (hqn : ∀ q ∈ Q,q.Coprime n)
    (hMask : onShell n Q P (fun _ => 0) (fun _ => (n:ℤ)) mask) :
    |geometry n Q P (badMask n D mask)| ≤ (B33RHKernelMain.L n)^2*Real.sqrt
      (((n:ℝ)*(∑ q ∈ Q,1/(q:ℝ))*(∑ s ∈ D,1/(s:ℝ))+
        (Q.card:ℝ)*(D.card:ℝ))*((n:ℝ)*(harmonic n:ℝ)^63)) := by
  have hS (j : ℕ×ℕ) (hj : j ∈ exceptionalPairs n Q D) :
      j.1 ∈ Q ∧ valid n j ∧ ∃ s ∈ D,s ∣ remainder n j := by
    obtain ⟨hj,hbad⟩ := mem_filter.mp hj
    obtain ⟨hjprod,hvalid,_⟩ := mem_filter.mp hj
    exact ⟨(mem_product.mp hjprod).1,hvalid,hbad⟩
  rw [geometry_eq_exceptional n Q P D mask hq hp hMask]
  apply (signed_le n (U n) (exceptionalPairs n Q D) (fun j hj => (hS j hj).2.1)
    (geometryIndicator n P (badMask n D mask))
    (fun _ _ _ => by unfold geometryIndicator; split_ifs <;> norm_num)).trans
  apply (mass_le n (exceptionalPairs n Q D) (fun j hj => (hS j hj).2.1)).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
    (compatible_bad_pair_count n Q D (exceptionalPairs n Q D) hq hd hqn hS)
    (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (B33DivisorMoment.real_harmonic_nonneg n) 63)))

end
end B33CompatibleGeometryCount

end
