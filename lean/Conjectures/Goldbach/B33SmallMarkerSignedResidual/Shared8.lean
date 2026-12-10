import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared6
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared7
import Mathlib

section

namespace B33NonzeroAggregation

open Finset ArithmeticFunction B33NonzeroClasses B33NonzeroDyadic B33ZeroCompatibility
open B33DyadicBase B33NonzeroShift
open scoped Classical
noncomputable section

abbrev Tags := ℕ × ℕ × ℕ × ℕ

def tags (U : ℕ) : Finset Tags :=
  let D := Icc 1 U
  D.product (D.product (D.product D))

theorem tags_mem {U e f g d : ℕ} (h : (e,f,g,d) ∈ tags U) :
    e ∈ Icc 1 U ∧ f ∈ Icc 1 U ∧ g ∈ Icc 1 U ∧ d ∈ Icc 1 U := by
  have he := Finset.mem_product.mp h
  have hf := Finset.mem_product.mp he.2
  exact ⟨he.1,hf.1,Finset.mem_product.mp hf.2⟩

theorem sum_tags {R : Type*} [AddCommMonoid R] (U : ℕ) (F : Tags → R) :
    (∑ t ∈ tags U,F t) = ∑ e ∈ Icc 1 U,∑ f ∈ Icc 1 U,∑ g ∈ Icc 1 U,∑ d ∈ Icc 1 U,F (e,f,g,d) := by
  let D := Icc 1 U
  calc
    _ = ∑ e ∈ D,∑ z ∈ D.product (D.product D), F (e,z) := Finset.sum_product _ _ _
    _ = _ := by
      apply sum_congr rfl
      intro e _
      calc
        _ = ∑ f ∈ D,∑ z ∈ D.product D,F (e,f,z) := Finset.sum_product _ _ _
        _ = _ := Finset.sum_congr rfl (fun f _ => Finset.sum_product _ _ _)

private def sign (G : ℕ) : Tags → ℂ
  | (e,f,g,d) =>
      if closeTags G d e f g then (moebius d:ℂ)*((moebius e:ℂ)*(moebius f:ℂ)*(moebius g:ℂ)) else 0

private theorem moebius_norm (d : ℕ) : ‖(moebius d:ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  exact B33Kernel.moebius_abs_le d

private theorem sign_bound (G : ℕ) (t : Tags) : ‖sign G t‖ ≤ 1 := by
  obtain ⟨e,f,g,d⟩ := t
  simp only [sign]
  split_ifs
  · simp only [norm_mul]
    exact (mul_le_mul (moebius_norm d) (mul_le_mul
      (mul_le_mul (moebius_norm e) (moebius_norm f) (norm_nonneg _) zero_le_one)
      (moebius_norm g) (norm_nonneg _) (by norm_num)) (by positivity) zero_le_one).trans_eq (by norm_num)
  · rw [norm_zero]
    norm_num

def qWindow (N q lo hi U G P W J : ℕ) : ℂ :=
  ∑ p ∈ markers N q P,∑ k ∈ Ico 1 J,((J-k:ℕ):ℂ) *
    B33ZeroAssembly.signedNonzero N p q U G k (B33ZeroWindow.rowBox N lo hi (p,q)) W 3

theorem qWindow_tags (N q lo hi U G P W J : ℕ) :
    qWindow N q lo hi U G P W J =
      ∑ t ∈ tags U,sign G t*tagWindow N q t.2.2.2 t.1 t.2.1 t.2.2.1 lo hi P W J := by
  let F := fun (p k : ℕ) (t : Tags) =>
    B33ZeroAssembly.nonzeroFrequencies N p q t.2.2.2 t.1 t.2.1 t.2.2.1 k
      (B33ZeroWindow.rowBox N lo hi (p,q)) W 3
  have hr (p k : ℕ) :
      B33ZeroAssembly.signedNonzero N p q U G k (B33ZeroWindow.rowBox N lo hi (p,q)) W 3 =
        ∑ t ∈ tags U,sign G t*F p k t := by
    rw [B33ZeroAssembly.signedNonzero_tags,sum_tags]
    rfl
  unfold qWindow
  simp_rw [hr,mul_sum]
  calc
    _ = ∑ p ∈ markers N q P,∑ t ∈ tags U,∑ k ∈ Ico 1 J,((J-k:ℕ):ℂ)*(sign G t*F p k t) :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑ t ∈ tags U,∑ p ∈ markers N q P,∑ k ∈ Ico 1 J,((J-k:ℕ):ℂ)*(sign G t*F p k t) :=
      sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro t _
      simp_rw [mul_left_comm _ (sign G t),← mul_sum]
      rfl

theorem qWindow_of_tag_bounds (N q lo hi U G P W J : ℕ) (B : Tags → ℝ)
    (hB : ∀ t ∈ tags U,
      ‖tagWindow N q t.2.2.2 t.1 t.2.1 t.2.2.1 lo hi P W J‖ ≤ B t) :
    ‖qWindow N q lo hi U G P W J‖ ≤ ∑ t ∈ tags U,B t := by
  rw [qWindow_tags]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro t ht
  rw [norm_mul]
  exact (mul_le_mul (sign_bound G t) (hB t ht) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

def good (q d e f g W J : ℕ) : Prop :=
  (frequencyPeriod d e f g:ℝ) ≤ (modulus q d e f g:ℝ)/(2*W) ∧
    J/shiftPeriod d e f g+1 ≤ frequencyPeriod d e f g

theorem bad_small_products {q d e f g W J G : ℕ}
    (hq : 0 < q) (hW : 0 < W) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hclose : closeTags G d e f g) (hbad : ¬good q d e f g W J) :
    d*e ≤ (2*W*G)/q ∨ f*g ≤ G*J := by
  let m₀ := d.lcm e
  let m₁ := f.lcm g
  let c₀ := m₀.gcd m₁
  let r := m₁/c₀
  let C := shiftPeriod d e f g
  let r₁ := frequencyPeriod d e f g
  have hC : 0 < C := shiftPeriod_pos hd he hf
  have hm₀ : 0 < m₀ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd.ne' he.ne')
  have hcr : c₀ ∣ m₁ := Nat.gcd_dvd_right _ _
  have hcC : c₀ ∣ C := Nat.dvd_lcm_left _ _
  have hc₀ : 0 < c₀ := Nat.gcd_pos_of_pos_left _ hm₀
  have hmm : modulus q d e f g = q*(m₀*r) := by
    obtain ⟨_,_,heq,_⟩ := B33TagModuli.shift_moduli (m₁ := m₁) hm₀
    change q*d.lcm (labels e f g) = _
    rw [heq]
    exact congrArg (fun z : ℕ => q*z) (Nat.lcm_assoc d e (f.lcm g)).symm
  have hfreq : r₁ ≤ r := Nat.div_le_self _ _
  by_cases hk : J/C+1 ≤ r₁
  · have hWidth : q*m₀ ≤ 2*W := by
      by_contra! hb
      have hWR : (2:ℝ)*W ≤ (q:ℝ)*m₀ := by exact_mod_cast hb.le
      apply hbad
      refine ⟨?_,hk⟩
      have hW' : (0:ℝ) < 2*(W:ℝ) := by positivity
      apply (le_div_iff₀ hW').mpr
      calc
        _ ≤ (r:ℝ)*((q:ℝ)*m₀) := mul_le_mul (by exact_mod_cast hfreq) hWR
          (by positivity) (by positivity)
        _ = _ := by rw [hmm]; push_cast; ring
    left
    apply (Nat.le_div_iff_mul_le hq).mpr
    calc
      _ = d.gcd e*(q*m₀) := by
        rw [← Nat.gcd_mul_lcm d e]
        dsimp only [m₀]
        ring
      _ ≤ G*(2*W) := Nat.mul_le_mul hclose.1.le hWidth
      _ = _ := by ring
  · have hr : r₁ ≤ J/C := by omega
    have hfg : f*g ≤ G*C*r₁ :=
      B33TagModuli.reduced_shift_period hc₀ hC hcr hcC hclose.2.2.2.2.2.le
    right
    calc
      _ ≤ G*C*r₁ := hfg
      _ = G*(r₁*C) := by ring
      _ ≤ G*J := Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le hC).mp hr)

def tagCost (N q P W J G : ℕ) : Tags → ℝ
  | (e,f,g,d) =>
      if closeTags G d e f g then
        if good q d e f g W J then scaledGoodCost q d e f g N P J W
        else (J:ℝ)^2*crudeBaseCost N q e g P W
      else 0

theorem qWindow_bound {N q lo hi U G P W J : ℕ}
    (hN : 0 < N) (hP : 0 < P) (hq : q.Prime) (hqU : U < q) (hqN : q.Coprime N)
    (hlo : lo ≤ N/P) (hW : 0 < W) :
    ‖qWindow N q lo hi U G P W J‖ ≤ ∑ t ∈ tags U,tagCost N q P W J G t := by
  rw [qWindow_tags]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  rintro ⟨e,f,g,d⟩ ht
  obtain ⟨he,hf,hg,hd⟩ := tags_mem ht
  have hle (a : ℕ) (ha : a ∈ Icc 1 U) : q.Coprime a := by
    apply hq.coprime_iff_not_dvd.mpr
    intro hdiv
    exact (not_le_of_gt hqU) ((Nat.le_of_dvd (mem_Icc.mp ha).1 hdiv).trans (mem_Icc.mp ha).2)
  simp only [tagCost]
  by_cases hnear : closeTags G d e f g
  · rw [ite_eq_left hnear,norm_mul]
    apply (mul_le_mul_of_nonneg_right (sign_bound _ _) (norm_nonneg _)).trans
    rw [one_mul]
    by_cases htgood : good q d e f g W J
    · rw [ite_eq_left htgood]
      exact good_window_at_scale hN hP hq.pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1
        (mem_Icc.mp hf).1 (mem_Icc.mp hg).1 hqN (hle d hd) (hle f hf) hlo hW htgood.1 htgood.2
    · rw [ite_eq_right htgood]
      exact crude_window_bound hN hP hq.pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1
        (mem_Icc.mp hf).1 (mem_Icc.mp hg).1 hqN (hle d hd) (hle f hf) hlo hW
  · simp [sign,hnear]

def markerPairs (N P : ℕ) (Q : Finset ℕ) : Finset (ℕ × ℕ) :=
  ((Ico P (P+P)).product Q).filter (fun j => j.1.Coprime N ∧ j.1.Coprime j.2)

theorem sum_markerPairs {R : Type*} [AddCommMonoid R] (N P : ℕ) (Q : Finset ℕ)
    (F : ℕ × ℕ → R) :
    (∑ j ∈ markerPairs N P Q,F j) = ∑ q ∈ Q,∑ p ∈ markers N q P,F (p,q) := by
  classical
  unfold markerPairs markers
  simp_rw [sum_filter]
  calc
    _ = ∑ p ∈ Ico P (P+P),∑ q ∈ Q,if p.Coprime N ∧ p.Coprime q then F (p,q) else 0 :=
      Finset.sum_product _ _ _
    _ = _ := sum_comm

theorem candidate_block_bound {N lo hi U G P J : ℕ} (Q : Finset ℕ) (W : ℕ → ℕ)
    (hN : 0 < N) (hP : 0 < P) (hlo : lo ≤ N/P)
    (hQ : ∀ q ∈ Q,q.Prime ∧ U < q ∧ q.Coprime N ∧ 0 < W q) :
    ‖B33ZeroWindow.weightedWindow (markerPairs N P Q) J (fun j k =>
      B33ZeroAssembly.signedNonzero N j.1 j.2 U G k (B33ZeroWindow.rowBox N lo hi j) (W j.2) 3)‖ ≤
        ∑ q ∈ Q,vonMangoldt q * (∑ t ∈ tags U,tagCost N q P (W q) J G t) := by
  unfold B33ZeroWindow.weightedWindow
  rw [sum_markerPairs]
  simp_rw [← mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro q hq
  obtain ⟨hqP,hqU,hqN,hW⟩ := hQ q hq
  change ‖(vonMangoldt q:ℂ)*qWindow N q lo hi U G P (W q) J‖ ≤ _
  rw [norm_mul,Complex.norm_of_nonneg (vonMangoldt_nonneg (n := q))]
  exact mul_le_mul_of_nonneg_left (qWindow_bound hN hP hqP hqU hqN hlo hW) vonMangoldt_nonneg

end
end B33NonzeroAggregation

end

section

namespace B33TagMass

open Finset B33DyadicBase B33NonzeroEnvelope
noncomputable section

theorem amplitude_split {N q e g U P : ℕ} (hN : 0 < N) (hq : 0 < q)
    (he : 0 < e) (hg : 0 < g) (heU : e ≤ U) (hgU : g ≤ U) :
    let B := e.lcm g
    let c := q*B
    amplitude q B N P ≤
      ((3+2*Real.log c)*(c.divisors.card:ℝ)) *
        (Real.sqrt q * U * ((N.gcd e:ℝ)*(N.gcd g:ℝ)) + (P:ℝ)/Real.sqrt q) := by
  dsimp only
  let B := e.lcm g
  let c := q*B
  let T := (3+2*Real.log c)*(c.divisors.card:ℝ)
  have hB : 0 < B := Nat.pos_of_ne_zero (Nat.lcm_ne_zero he.ne' hg.ne')
  have hBr : (0:ℝ) < B := by exact_mod_cast hB
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hT : 0 ≤ T := by dsimp [T]; have := Real.log_natCast_nonneg c; positivity
  have hBK : Real.sqrt (B:ℝ) ≤ U := by
    have hBU : B ≤ U^2 :=
      (Nat.le_of_dvd (Nat.mul_pos he hg) (Nat.lcm_dvd_mul e g)).trans
        (by rw [pow_two]; exact Nat.mul_le_mul heU hgU)
    exact (Real.sqrt_le_sqrt (show (B:ℝ) ≤ (U:ℝ)^2 by exact_mod_cast hBU)).trans_eq
      (Real.sqrt_sq (by positivity))
  have hgcd : Real.sqrt (B.gcd N:ℝ) ≤ (N.gcd e:ℝ)*(N.gcd g:ℝ) := by
    simpa only [B,Nat.gcd_comm (e.lcm g) N] using B33TagCounting.gcd_lcm_sqrt_factor
      (e := e) (g := g) hN
  have h₁ : Real.sqrt (c:ℝ)*Real.sqrt (B.gcd N:ℝ) ≤
      Real.sqrt q * U * ((N.gcd e:ℝ)*(N.gcd g:ℝ)) := by
    change Real.sqrt (((q*B:ℕ):ℝ))*_ ≤ _
    rw [Nat.cast_mul, Real.sqrt_mul (by positivity : 0 ≤ (q:ℝ))]
    gcongr
  have h₂ : ((P:ℝ)/c)*Real.sqrt (c:ℝ)*Real.sqrt (B.gcd N:ℝ) ≤ (P:ℝ)/Real.sqrt q := by
    have hbnd : (B.gcd N:ℝ) ≤ (1:ℝ)*(B:ℝ) := by
      rw [one_mul]
      exact_mod_cast Nat.gcd_le_left N hB
    have hh := B33BalancedCompletion.full_period_bound (by positivity : 0 ≤ (P:ℝ))
      hqr hBr (zero_le_one : (0:ℝ) ≤ 1) hbnd
    simpa only [c,Nat.cast_mul,Real.sqrt_one,mul_one,mul_right_comm] using hh
  calc
    _ = T*(Real.sqrt (c:ℝ)*Real.sqrt (B.gcd N:ℝ) +
          ((P:ℝ)/c)*Real.sqrt (c:ℝ)*Real.sqrt (B.gcd N:ℝ)) := by
      change (1+(P:ℝ)/c)*(T*Real.sqrt (c:ℝ)*Real.sqrt (B.gcd N:ℝ)) = _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hT

theorem mass_times_divisors {N q e g U P : ℕ} (hN : 0 < N) (hq : 0 < q)
    (he : 0 < e) (hg : 0 < g) (heU : e ≤ U) (hgU : g ≤ U) (H : ℝ)
    (hH : let c := q*(e.lcm g); (3+2*Real.log c)*(c.divisors.card:ℝ)^2 ≤ H) :
    mass N q e g P*((q*(e.lcm g)).divisors.card:ℝ) ≤
      ((N.divisors.card:ℝ)*(3*((N/P:ℕ):ℝ)+3)*H) *
        (Real.sqrt q * U * ((N.gcd e:ℝ)*(N.gcd g:ℝ)) + (P:ℝ)/Real.sqrt q) := by
  let B := e.lcm g
  let c := q*B
  let T := (3+2*Real.log c)*(c.divisors.card:ℝ)
  let X := ((N.divisors.card:ℝ)*(3*((N/P:ℕ):ℝ)+3))
  let Y := Real.sqrt q * U * ((N.gcd e:ℝ)*(N.gcd g:ℝ)) + (P:ℝ)/Real.sqrt q
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hTc : T*(c.divisors.card:ℝ) ≤ H := by
    change (3+2*Real.log c)*(c.divisors.card:ℝ)*(c.divisors.card:ℝ) ≤ H
    rw [mul_assoc,← pow_two]
    exact hH
  calc
    _ = (X*(c.divisors.card:ℝ))*amplitude q B N P := by
      change ((N.divisors.card:ℝ)*amplitude q B N P*(3*((N/P:ℕ):ℝ)+3))*(c.divisors.card:ℝ) = _
      dsimp only [X]
      ring
    _ ≤ (X*(c.divisors.card:ℝ))*(T*Y) := mul_le_mul_of_nonneg_left
      (amplitude_split hN hq he hg heU hgU) (by positivity)
    _ = X*(T*(c.divisors.card:ℝ))*Y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTc hX) hY

private theorem gcd_sum_natCast (N U : ℕ) (hN : 0 < N) :
    (∑ e ∈ Icc 1 U,(N.gcd e:ℝ)) ≤ (U:ℝ)*(N.divisors.card:ℝ) := by
  simp only [Nat.gcd_comm N]
  exact_mod_cast B33GcdFrequency.gcd_sum_le U N hN

theorem two_label_mass (N U : ℕ) (hN : 0 < N) :
    (∑ e ∈ Icc 1 U,∑ g ∈ Icc 1 U,(N.gcd e:ℝ)*(N.gcd g:ℝ)) ≤
      (U:ℝ)^2*(N.divisors.card:ℝ)^2 := by
  simp_rw [← mul_sum,← sum_mul]
  have h := gcd_sum_natCast N U hN
  exact (mul_le_mul h h (sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq (by ring)

theorem small_pair_mass (N U Y : ℕ) (hN : 0 < N) :
    (∑ e ∈ Icc 1 U,∑ d ∈ Icc 1 U,∑ g ∈ Icc 1 U,
      if d*e ≤ Y then (N.gcd e:ℝ)*(N.gcd g:ℝ) else 0) ≤
      (Y:ℝ)*U*(N.divisors.card:ℝ)^2*(harmonic U:ℝ) := by
  have heq (e d : ℕ) :
      (∑ g ∈ Icc 1 U,if d*e ≤ Y then (N.gcd e:ℝ)*(N.gcd g:ℝ) else 0) =
        (if d*e ≤ Y then (N.gcd e:ℝ) else 0)*(∑ g ∈ Icc 1 U,(N.gcd g:ℝ)) := by
    rw [mul_sum]
    simp only [ite_mul,zero_mul]
  simp_rw [heq,← sum_mul,Nat.gcd_comm N]
  have h := B33TagCounting.small_product_gcd hN U Y
  have hg := B33GcdFrequency.gcd_sum_le U N hN
  have hp : (∑ g ∈ Icc 1 U,(g.gcd N:ℝ)) ≤ (U:ℝ)*(N.divisors.card:ℝ) := by exact_mod_cast hg
  have := B33DivisorMoment.real_harmonic_nonneg U
  exact (mul_le_mul h hp (sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq (by ring)

end
end B33TagMass

end

section

namespace B33TagBudget

open Finset Filter ArithmeticFunction B33NonzeroAggregation B33NonzeroDyadic B33DyadicBase B33NonzeroClasses
open B33TagMass
open scoped Classical
noncomputable section

private theorem good_root {C J D : ℕ} (hC : 0 < C) (hCJ : C ≤ J) :
    (C:ℝ)*Real.sqrt (2*(D:ℝ)*(((J/C+1:ℕ):ℝ)*(J:ℝ)^2)) ≤
      2*(J:ℝ)^2*D*Real.sqrt ((C:ℝ)/J) := by
  have hCr : (0:ℝ) < C := by exact_mod_cast hC
  have hJr : (0:ℝ) < J := by exact_mod_cast hC.trans_le hCJ
  have hCJr : (C:ℝ) ≤ J := by exact_mod_cast hCJ
  have h₁ : (1:ℝ) ≤ (J:ℝ)/C := (le_div_iff₀ hCr).mpr (by simpa using hCJr)
  have hK : ((J/C+1:ℕ):ℝ) ≤ 2*((J:ℝ)/C) := by
    rw [Nat.cast_add,Nat.cast_one]
    have hqd : ((J/C:ℕ):ℝ) ≤ (J:ℝ)/C := Nat.cast_div_le
    linarith
  have hD : Real.sqrt (D:ℝ) ≤ D := by
    exact Real.sqrt_le_self_iff.mpr (by exact_mod_cast (show D=0 ∨ 1≤D by omega))
  have hswap : (C:ℝ)*Real.sqrt ((J:ℝ)/C) = (J:ℝ)*Real.sqrt ((C:ℝ)/J) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
  have hroot : Real.sqrt (2*(D:ℝ)*(((J/C+1:ℕ):ℝ)*(J:ℝ)^2)) ≤
      2*Real.sqrt (D:ℝ)*Real.sqrt ((J:ℝ)/C)*J := by
    calc
      _ ≤ Real.sqrt (2*(D:ℝ)*((2*((J:ℝ)/C))*(J:ℝ)^2)) := by
        apply Real.sqrt_le_sqrt
        gcongr
      _ = Real.sqrt (4*(D:ℝ)*(((J:ℝ)/C)*(J:ℝ)^2)) := by congr 1; ring
      _ = _ := by
        rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity : (0:ℝ) ≤ 4),
          Real.sqrt_mul (by positivity : 0 ≤ (J:ℝ)/C),Real.sqrt_sq hJr.le]
        rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
        ring
  calc
    _ ≤ (C:ℝ)*(2*Real.sqrt (D:ℝ)*Real.sqrt ((J:ℝ)/C)*J) :=
      mul_le_mul_of_nonneg_left hroot hCr.le
    _ = (2*(J:ℝ))*Real.sqrt (D:ℝ)*((C:ℝ)*Real.sqrt ((J:ℝ)/C)) := by ring
    _ ≤ (2*(J:ℝ))*(D:ℝ)*((C:ℝ)*Real.sqrt ((J:ℝ)/C)) := by gcongr
    _ = _ := by rw [hswap]; ring

theorem scaled_good_le {q d e f g N P J W : ℕ}
    (hC : 0 < shiftPeriod d e f g) (hCJ : shiftPeriod d e f g ≤ J) :
    scaledGoodCost q d e f g N P J W ≤
      (20*(J:ℝ)^2/W)*(mass N q e g P*((q*(e.lcm g)).divisors.card:ℝ)) *
        Real.sqrt ((shiftPeriod d e f g:ℝ)/J) := by
  let c := q*(e.lcm g)
  let C := shiftPeriod d e f g
  let M := mass N q e g P
  let Y := Real.sqrt (2*(c.divisors.card:ℝ)*(((J/C+1:ℕ):ℝ)*(J:ℝ)^2))
  have hM : 0 ≤ M := mass_nonneg N q e g P
  calc
    _ = (10*M/W)*((C:ℝ)*Y) := by
      change (10*M*C/W)*Y = _
      ring
    _ ≤ (10*M/W)*(2*(J:ℝ)^2*(c.divisors.card:ℝ)*Real.sqrt ((C:ℝ)/J)) :=
      mul_le_mul_of_nonneg_left (good_root hC hCJ) (by positivity)
    _ = _ := by ring

private theorem nested_sum (U : ℕ) (E G : ℕ → ℕ → ℝ) :
    (∑ e ∈ Icc 1 U,∑ f ∈ Icc 1 U,∑ g ∈ Icc 1 U,∑ d ∈ Icc 1 U,E e d*G g f) =
      (∑ e ∈ Icc 1 U,∑ d ∈ Icc 1 U,E e d)*(∑ g ∈ Icc 1 U,∑ f ∈ Icc 1 U,G g f) := by
  let S := Icc 1 U
  calc
    _ = ∑ e ∈ S,∑ f ∈ S,∑ g ∈ S,(∑ d ∈ S,E e d)*G g f := by simp_rw [← sum_mul]; rfl
    _ = ∑ e ∈ S,∑ f ∈ S,(∑ d ∈ S,E e d)*(∑ g ∈ S,G g f) := by simp_rw [← mul_sum]
    _ = ∑ e ∈ S,(∑ d ∈ S,E e d)*(∑ f ∈ S,∑ g ∈ S,G g f) := by simp_rw [← mul_sum]
    _ = _ := by rw [sum_comm (t := S) (f := fun f g => G g f),← sum_mul]

def gcdWeight (N : ℕ) : Tags → ℝ
  | (e,_,g,_) => (N.gcd e:ℝ)*(N.gcd g:ℝ)

private theorem one_side (N U : ℕ) (hN : 0 < N) :
    (∑ e ∈ Icc 1 U,∑ _d ∈ Icc 1 U,(N.gcd e:ℝ)) ≤ (U:ℝ)^2*(N.divisors.card:ℝ) := by
  have hbase : (∑ e ∈ Icc 1 U,(N.gcd e:ℝ)) ≤ (U:ℝ)*(N.divisors.card:ℝ) := by
    simp only [Nat.gcd_comm N]
    exact_mod_cast B33GcdFrequency.gcd_sum_le U N hN
  have hcard : (Icc 1 U).card=U := by rw [Nat.card_Icc]; omega
  simp only [sum_const,nsmul_eq_mul,hcard,← mul_sum]
  exact (mul_le_mul_of_nonneg_left hbase (by positivity)).trans_eq (by ring)

theorem four_label_mass (N U : ℕ) (hN : 0 < N) :
    (∑ t ∈ tags U,gcdWeight N t) ≤ (U:ℝ)^4*(N.divisors.card:ℝ)^2 := by
  rw [sum_tags]
  simp only [gcdWeight]
  rw [nested_sum]
  have h := one_side N U hN
  exact (mul_le_mul h h (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)
    (by positivity)).trans_eq (by ring)

theorem small_de_mass (N U Y : ℕ) (hN : 0 < N) :
    (∑ t ∈ tags U,if t.2.2.2*t.1 ≤ Y then gcdWeight N t else 0) ≤
      (Y:ℝ)*(U:ℝ)^2*(N.divisors.card:ℝ)^2*(harmonic U:ℝ) := by
  rw [sum_tags]
  have heq (e d g : ℕ) :
      (if d*e ≤ Y then (N.gcd e:ℝ)*(N.gcd g:ℝ) else 0) =
        (if d*e ≤ Y then (N.gcd e:ℝ) else 0)*(N.gcd g:ℝ) := by split_ifs <;> simp
  simp_rw [gcdWeight,heq]
  rw [nested_sum]
  have hs : (∑ e ∈ Icc 1 U,∑ d ∈ Icc 1 U,if d*e ≤ Y then (N.gcd e:ℝ) else 0) ≤
      (Y:ℝ)*((N.divisors.card:ℝ)*(harmonic U:ℝ)) := by
    simpa only [Nat.gcd_comm N] using B33TagCounting.small_product_gcd hN U Y
  have := B33DivisorMoment.real_harmonic_nonneg U
  exact (mul_le_mul hs (one_side N U hN) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)
    (by positivity)).trans_eq (by ring)

theorem small_fg_mass (N U Y : ℕ) (hN : 0 < N) :
    (∑ t ∈ tags U,if t.2.1*t.2.2.1 ≤ Y then gcdWeight N t else 0) ≤
      (Y:ℝ)*(U:ℝ)^2*(N.divisors.card:ℝ)^2*(harmonic U:ℝ) := by
  rw [sum_tags]
  have heq (e f g : ℕ) :
      (if f*g ≤ Y then (N.gcd e:ℝ)*(N.gcd g:ℝ) else 0) =
        (N.gcd e:ℝ)*(if f*g ≤ Y then (N.gcd g:ℝ) else 0) := by split_ifs <;> simp
  simp_rw [gcdWeight,heq]
  rw [nested_sum]
  have hs : (∑ g ∈ Icc 1 U,∑ f ∈ Icc 1 U,if f*g ≤ Y then (N.gcd g:ℝ) else 0) ≤
      (Y:ℝ)*((N.divisors.card:ℝ)*(harmonic U:ℝ)) := by
    simpa only [Nat.gcd_comm N] using B33TagCounting.small_product_gcd hN U Y
  have hnn : 0 ≤ ∑ g ∈ Icc 1 U,∑ f ∈ Icc 1 U,if f*g ≤ Y then (N.gcd g:ℝ) else 0 :=
    sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by split_ifs <;> positivity))
  exact (mul_le_mul (one_side N U hN) hs hnn (by positivity)).trans_eq (by ring)

def count1 (q W G : ℕ) (t : Tags) : ℝ :=
  if t.2.2.2*t.1 ≤ (2*W*G)/q then 1 else 0

def count2 (J G : ℕ) (t : Tags) : ℝ :=
  if t.2.1*t.2.2.1 ≤ G*J then 1 else 0

def prefactor (N P W J : ℕ) (H : ℝ) : ℝ :=
  (20*(J:ℝ)^2/W)*((N.divisors.card:ℝ)*(3*((N/P:ℕ):ℝ)+3)*H)

theorem tagCost_bound {N P W J G q U e f g d : ℕ} (H : ℝ)
    (hN : 0 < N) (hW : 0 < W) (hq : 0 < q) (he : e ∈ Icc 1 U)
    (hf : f ∈ Icc 1 U) (hg : g ∈ Icc 1 U) (hd : d ∈ Icc 1 U)
    (hGJ : G^6 ≤ J) (hH₀ : 0 ≤ H)
    (hH : let c := q*(e.lcm g); (3+2*Real.log c)*(c.divisors.card:ℝ)^2 ≤ H) :
    tagCost N q P W J G (e,f,g,d) ≤ prefactor N P W J H *
      (Real.sqrt q * U * gcdWeight N (e,f,g,d) *
        (Real.sqrt ((G:ℝ)^6/J)+count1 q W G (e,f,g,d)+count2 J G (e,f,g,d)) +
        (P:ℝ)/Real.sqrt q) := by
  let τ := ((q*(e.lcm g)).divisors.card:ℝ)
  let M := mass N q e g P
  let Z := 20*(J:ℝ)^2/W
  let K := ((N.divisors.card:ℝ)*(3*((N/P:ℕ):ℝ)+3)*H)
  let a := Real.sqrt ((G:ℝ)^6/J)
  let a₁ := count1 q W G (e,f,g,d)
  let a₂ := count2 J G (e,f,g,d)
  let S := Real.sqrt q*U*gcdWeight N (e,f,g,d)
  let R := (P:ℝ)/Real.sqrt q
  have hS : 0 ≤ S := by simp only [S,gcdWeight]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hM : 0 ≤ M := mass_nonneg N q e g P
  have hτ : 0 ≤ τ := by dsimp only [τ]; positivity
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha₁ : 0 ≤ a₁ := by dsimp only [a₁,count1]; split_ifs <;> norm_num
  have ha₂ : 0 ≤ a₂ := by dsimp only [a₂,count2]; split_ifs <;> norm_num
  have hMτ : M*τ ≤ K*(S+R) :=
    mass_times_divisors hN hq (mem_Icc.mp he).1 (mem_Icc.mp hg).1
      (mem_Icc.mp he).2 (mem_Icc.mp hg).2 H hH
  change tagCost N q P W J G (e,f,g,d) ≤ Z*K*(S*(a+a₁+a₂)+R)
  simp only [tagCost]
  by_cases hn : B33ZeroCompatibility.closeTags G d e f g
  · rw [ite_eq_left hn]
    by_cases hgood : good q d e f g W J
    · rw [ite_eq_left hgood]
      let C := shiftPeriod d e f g
      have hC : 0 < C := shiftPeriod_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1 (mem_Icc.mp hf).1
      have hCG : C ≤ G^6 := B33TagModuli.common_period
        (Nat.ne_of_gt (mem_Icc.mp hd).1) (Nat.ne_of_gt (mem_Icc.mp he).1)
        (Nat.ne_of_gt (mem_Icc.mp hf).1) (Nat.ne_of_gt (mem_Icc.mp hg).1)
        hn.1.le hn.2.1.le hn.2.2.1.le hn.2.2.2.1.le hn.2.2.2.2.1.le hn.2.2.2.2.2.le
      have hCJ : C ≤ J := hCG.trans hGJ
      have hJ : (0:ℝ) < J := by exact_mod_cast hC.trans_le hCJ
      have ha_le : a ≤ 1 := by
        change Real.sqrt ((G:ℝ)^6/J) ≤ 1
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt ((div_le_one hJ).mpr (by exact_mod_cast hGJ))
      have hCroot : Real.sqrt ((C:ℝ)/J) ≤ a := Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right (by exact_mod_cast hCG) hJ.le)
      calc
        _ ≤ Z*(M*τ)*Real.sqrt ((C:ℝ)/J) := scaled_good_le hC hCJ
        _ ≤ Z*(K*(S+R))*a := mul_le_mul
          (mul_le_mul_of_nonneg_left hMτ hZ) hCroot (Real.sqrt_nonneg _) (by positivity)
        _ = Z*K*(S*a+R*a) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [ha₁,ha₂]) hS)
            ((mul_le_mul_of_nonneg_left ha_le hR).trans_eq (mul_one _))
    · rw [ite_eq_right hgood]
      have hab : 1 ≤ a+a₁+a₂ := by
        rcases bad_small_products hq hW (mem_Icc.mp hd).1 (mem_Icc.mp he).1
          (mem_Icc.mp hf).1 hn hgood with h₁ | h₂
        · have h : a₁=1 := by simp [a₁,count1,h₁]
          linarith only [h,ha,ha₂]
        · have h : a₂=1 := by simp [a₂,count2,h₂]
          linarith only [h,ha,ha₁]
      calc
        _ = (Z/2)*(M*τ) := by
          change (J:ℝ)^2*(10*M*τ/W) = (Z/2)*(M*τ)
          dsimp [Z]
          ring
        _ ≤ Z*(M*τ) := mul_le_mul_of_nonneg_right (by linarith only [hZ]) (by positivity)
        _ ≤ Z*(K*(S+R)) := mul_le_mul_of_nonneg_left hMτ hZ
        _ = Z*K*(S+R) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (add_le_add ((mul_one S).symm.trans_le (mul_le_mul_of_nonneg_left hab hS)) le_rfl)
          (by positivity)
  · rw [ite_eq_right hn]
    positivity

private theorem card_tags (U : ℕ) : (tags U).card = U^4 := by
  let D := Icc 1 U
  have hD : D.card=U := by
    change (Icc 1 U).card=U
    rw [Nat.card_Icc]
    omega
  have h₂ : (D.product D).card = U*U := (Finset.card_product D D).trans (by rw [hD])
  have h₃ : (D.product (D.product D)).card = U*(U*U) :=
    (Finset.card_product D (D.product D)).trans (by rw [hD,h₂])
  exact (Finset.card_product D (D.product (D.product D))).trans (by rw [hD,h₃]; ring)

def labelLoss (N U q W J G : ℕ) : ℝ :=
  let a := Real.sqrt ((G:ℝ)^6/J)
  let Y₁ := (2*W*G)/q
  let Y₂ := G*J
  a*((U:ℝ)^4*(N.divisors.card:ℝ)^2) +
    (((Y₁+Y₂:ℕ):ℝ)*(U:ℝ)^2*(N.divisors.card:ℝ)^2*(harmonic U:ℝ))

theorem weighted_label_mass (N U q W J G : ℕ) (hN : 0 < N) :
    (∑ t ∈ tags U,gcdWeight N t*(Real.sqrt ((G:ℝ)^6/J)+count1 q W G t+count2 J G t)) ≤
      labelLoss N U q W J G := by
  let a := Real.sqrt ((G:ℝ)^6/J)
  let Y₁ := (2*W*G)/q
  let Y₂ := G*J
  calc
    _ = ∑ t ∈ tags U,(a*gcdWeight N t+
          (if t.2.2.2*t.1 ≤ Y₁ then gcdWeight N t else 0)+
          (if t.2.1*t.2.2.1 ≤ Y₂ then gcdWeight N t else 0)) := by
      apply sum_congr rfl
      intro t _
      dsimp only [count1,count2,Y₁,Y₂,a]
      split_ifs <;> ring
    _ = a*(∑ t ∈ tags U,gcdWeight N t) +
          (∑ t ∈ tags U,if t.2.2.2*t.1 ≤ Y₁ then gcdWeight N t else 0) +
          (∑ t ∈ tags U,if t.2.1*t.2.2.1 ≤ Y₂ then gcdWeight N t else 0) := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum]
    _ ≤ a*((U:ℝ)^4*(N.divisors.card:ℝ)^2) +
          (Y₁:ℝ)*(U:ℝ)^2*(N.divisors.card:ℝ)^2*(harmonic U:ℝ) +
          (Y₂:ℝ)*(U:ℝ)^2*(N.divisors.card:ℝ)^2*(harmonic U:ℝ) := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (four_label_mass N U hN) (Real.sqrt_nonneg _))
        (small_de_mass N U Y₁ hN)) (small_fg_mass N U Y₂ hN)
    _ = _ := by dsimp only [labelLoss,Y₁,Y₂,a]; push_cast; ring

def qCost (N q U G P W J : ℕ) (H : ℝ) : ℝ :=
  prefactor N P W J H *
    ((Real.sqrt q*U)*labelLoss N U q W J G+(P:ℝ)/Real.sqrt q*(U:ℝ)^4)

theorem sum_tagCost {N P W J G q U : ℕ} (H : ℝ)
    (hN : 0 < N) (hW : 0 < W) (hq : 0 < q) (hGJ : G^6 ≤ J) (hH₀ : 0 ≤ H)
    (hH : ∀ e ∈ Icc 1 U, ∀ g ∈ Icc 1 U,
      let c := q*(e.lcm g); (3+2*Real.log c)*(c.divisors.card:ℝ)^2 ≤ H) :
    (∑ t ∈ tags U,tagCost N q P W J G t) ≤ qCost N q U G P W J H := by
  let Z := prefactor N P W J H
  let L := Real.sqrt q*U
  let R := (P:ℝ)/Real.sqrt q
  let b := fun t : Tags =>
    gcdWeight N t*(Real.sqrt ((G:ℝ)^6/J)+count1 q W G t+count2 J G t)
  have hZ : 0 ≤ Z := by dsimp only [Z,prefactor]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  calc
    _ ≤ ∑ t ∈ tags U,Z*(L*b t+R) := by
      apply sum_le_sum
      rintro ⟨e,f,g,d⟩ ht
      obtain ⟨he,hf,hg,hd⟩ := tags_mem ht
      have hc := tagCost_bound (P := P) H hN hW hq he hf hg hd hGJ hH₀ (hH e he g hg)
      simpa only [Z,L,R,b,mul_assoc] using hc
    _ = Z*(L*(∑ t ∈ tags U,b t)+R*(U:ℝ)^4) := by
      rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_tags,Nat.cast_pow,mul_comm ((U:ℝ)^4)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (weighted_label_mass N U q W J G hN) hL) le_rfl) hZ

theorem qWindow_budget {N q lo hi U G P W J : ℕ} (H : ℝ)
    (hN : 0 < N) (hP : 0 < P) (hq : q.Prime) (hqU : U < q) (hqN : q.Coprime N)
    (hlo : lo ≤ N/P) (hW : 0 < W) (hGJ : G^6 ≤ J) (hH₀ : 0 ≤ H)
    (hH : ∀ e ∈ Icc 1 U, ∀ g ∈ Icc 1 U,
      let c := q*(e.lcm g); (3+2*Real.log c)*(c.divisors.card:ℝ)^2 ≤ H) :
    ‖qWindow N q lo hi U G P W J‖ ≤ qCost N q U G P W J H :=
  (qWindow_bound hN hP hq hqU hqN hlo hW).trans (sum_tagCost H hN hW hq.pos hGJ hH₀ hH)

theorem candidate_block_budget {N lo hi U G P J : ℕ} (Q : Finset ℕ) (W : ℕ → ℕ) (H : ℝ)
    (hN : 0 < N) (hP : 0 < P) (hlo : lo ≤ N/P) (hGJ : G^6 ≤ J) (hH₀ : 0 ≤ H)
    (hQ : ∀ q ∈ Q,q.Prime ∧ U < q ∧ q.Coprime N ∧ 0 < W q)
    (hH : ∀ q ∈ Q, ∀ e ∈ Icc 1 U, ∀ g ∈ Icc 1 U,
      let c := q*(e.lcm g); (3+2*Real.log c)*(c.divisors.card:ℝ)^2 ≤ H) :
    ‖B33ZeroWindow.weightedWindow (markerPairs N P Q) J (fun j k =>
      B33ZeroAssembly.signedNonzero N j.1 j.2 U G k (B33ZeroWindow.rowBox N lo hi j) (W j.2) 3)‖ ≤
        ∑ q ∈ Q,vonMangoldt q * qCost N q U G P (W q) J H := by
  apply (candidate_block_bound Q W hN hP hlo hQ).trans
  apply sum_le_sum
  intro q hq
  obtain ⟨hp,_,_,hW⟩ := hQ q hq
  exact mul_le_mul_of_nonneg_left (sum_tagCost H hN hW hp.pos hGJ hH₀ (hH q hq)) vonMangoldt_nonneg

open B33RHKernelMain in
theorem smoothed_block_budget (hRH : RiemannHypothesis) (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (P Q₀ lo hi J : ℕ) (Q : Finset ℕ) (W : ℕ → ℕ) (H : ℝ),
      0 < P → 0 < Q₀ → P ≤ N → lo ≤ N/P → Q ⊆ Ico Q₀ (Q₀+Q₀) →
      (B33ZeroWindow.cutoff N)^6 ≤ J → 0 ≤ H →
      (∀ q ∈ Q,q.Prime ∧ U N < q ∧ q.Coprime N ∧ 0 < W q ∧ q ≤ N) →
      (∀ q ∈ Q, ∀ e ∈ Icc 1 (U N), ∀ g ∈ Icc 1 (U N),
        let c := q*(e.lcm g); (3+2*Real.log c)*(c.divisors.card:ℝ)^2 ≤ H) →
      ‖B33ZeroWindow.smoothedWindow N lo hi J 3 (markerPairs N P Q) (fun j => W j.2)‖ ≤
        ((2*3^16:ℝ)*(J:ℝ)^2*N)/(L N)^A +
          ∑ q ∈ Q,vonMangoldt q*qCost N q (U N) (B33ZeroWindow.cutoff N) P (W q) J H := by
  filter_upwards [B33ZeroWindow.smoothedWindow_sub_nonzero hRH A,eventually_ge_atTop (1:ℕ)] with N hN hN₀
  intro P Q₀ lo hi J Q W H hP hQ₀ hPN hlo hsub hGJ hH₀ hQ hH
  let S := markerPairs N P Q
  have hS' (j) (hj : j ∈ S) : j.2 ∈ Q ∧ j.1.Coprime N ∧ j.1.Coprime j.2 :=
    ⟨(Finset.mem_product.mp (mem_filter.mp hj).1).2,(mem_filter.mp hj).2⟩
  have hS : S ⊆ (Ico P (P+P)).product (Ico Q₀ (Q₀+Q₀)) := by
    intro j hj
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp (mem_filter.mp hj).1
    exact Finset.mem_product.mpr ⟨hp,hsub hq⟩
  have hprime (j) (hj : j ∈ S) : j.2.Prime ∧ U N < j.2 ∧ j.1.Coprime j.2 ∧ j.1.Coprime N := by
    obtain ⟨hq,hpN,hpq⟩ := hS' j hj
    exact ⟨(hQ j.2 hq).1,(hQ j.2 hq).2.1,hpq,hpN⟩
  have hbound (j) (hj : j ∈ S) : j.2 ≤ N := (hQ _ (hS' j hj).1).2.2.2.2
  have hW (j) (hj : j ∈ S) : 0 < W j.2 := (hQ _ (hS' j hj).1).2.2.2.1
  have hzero := hN P Q₀ lo hi J 3 S (fun j => W j.2) hP hQ₀ hPN hS hprime hbound hW
  have hnon := candidate_block_budget (N := N) (lo := lo) (hi := hi) (U := U N)
    (G := B33ZeroWindow.cutoff N) (P := P) (J := J) Q W H
    (Nat.zero_lt_of_lt hN₀) hP hlo hGJ hH₀
    (fun q hq => ⟨(hQ q hq).1,(hQ q hq).2.1,(hQ q hq).2.2.1,(hQ q hq).2.2.2.1⟩) hH
  let x := B33ZeroWindow.smoothedWindow N lo hi J 3 S (fun j => W j.2)
  let y := B33ZeroWindow.nonzeroWindow N lo hi J 3 S (fun j => W j.2)
  change ‖x‖ ≤ _
  calc
    _ ≤ ‖x-y‖+‖y‖ := by simpa only [sub_add_cancel] using norm_add_le (x-y) y
    _ ≤ _ := add_le_add hzero hnon

end
end B33TagBudget

end

section

namespace B33LowMarkerBudget

open Finset ArithmeticFunction B33NonzeroAggregation B33NonzeroDyadic B33TagBudget B33TagMass

noncomputable def lowCost (N q U P W J : ℕ) (H : ℝ) : ℝ :=
  prefactor N P W J H *
    ((Real.sqrt q*(U:ℝ)^5)*(N.divisors.card:ℝ)^2 + (P:ℝ)/Real.sqrt q*(U:ℝ)^4)

theorem qWindow_low_budget {N q lo hi U G P W J : ℕ} (H : ℝ)
    (hN : 0 < N) (hP : 0 < P) (hq : q.Prime) (hqU : U < q) (hqN : q.Coprime N)
    (hlo : lo ≤ N/P) (hW : 0 < W) (hH₀ : 0 ≤ H)
    (hH : ∀ e ∈ Icc 1 U, ∀ g ∈ Icc 1 U,
      let c := q*(e.lcm g); (3+2*Real.log c)*(c.divisors.card:ℝ)^2 ≤ H) :
    ‖qWindow N q lo hi U G P W J‖ ≤ lowCost N q U P W J H := by
  let Z := prefactor N P W J H
  let L := Real.sqrt q*U
  let R := (P:ℝ)/Real.sqrt q
  have hZ : 0 ≤ Z := by dsimp only [Z,prefactor]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hcard : (tags U).card = U^4 := by
    let D := Icc 1 U
    have hD : D.card = U := by change (Icc 1 U).card=U; rw [Nat.card_Icc]; omega
    have h₂ : (D.product D).card = U*U := (Finset.card_product D D).trans (by rw [hD])
    have h₃ : (D.product (D.product D)).card = U*(U*U) :=
      (Finset.card_product D (D.product D)).trans (by rw [hD,h₂])
    exact (Finset.card_product D (D.product (D.product D))).trans (by rw [hD,h₃]; ring)
  apply (qWindow_of_tag_bounds N q lo hi U G P W J (fun t => Z*(L*gcdWeight N t+R)) ?_).trans
  · calc
      _ = Z*(L*(∑ t ∈ tags U,gcdWeight N t)+R*(U:ℝ)^4) := by
        rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,hcard,Nat.cast_pow,mul_comm ((U:ℝ)^4)]
      _ ≤ Z*(L*((U:ℝ)^4*(N.divisors.card:ℝ)^2)+R*(U:ℝ)^4) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (four_label_mass N U hN) hL) le_rfl) hZ
      _ = _ := by dsimp [Z,L,R,lowCost]; ring
  · rintro ⟨e,f,g,d⟩ ht
    obtain ⟨he,hf,hg,hd⟩ := tags_mem ht
    have hle (a : ℕ) (ha : a ∈ Icc 1 U) : q.Coprime a := by
      apply hq.coprime_iff_not_dvd.mpr
      intro hdiv
      exact (not_le_of_gt hqU) ((Nat.le_of_dvd (mem_Icc.mp ha).1 hdiv).trans (mem_Icc.mp ha).2)
    let τ := ((q*(e.lcm g)).divisors.card:ℝ)
    let M := B33DyadicBase.mass N q e g P
    let Y := (N.divisors.card:ℝ)*(3*((N/P:ℕ):ℝ)+3)*H
    have hMτ : M*τ ≤ Y*(L*gcdWeight N (e,f,g,d)+R) :=
      mass_times_divisors hN hq.pos (mem_Icc.mp he).1 (mem_Icc.mp hg).1
        (mem_Icc.mp he).2 (mem_Icc.mp hg).2 H (hH e he g hg)
    have hM : 0 ≤ M := B33DyadicBase.mass_nonneg N q e g P
    calc
      _ ≤ (J:ℝ)^2*crudeBaseCost N q e g P W :=
        crude_window_bound hN hP hq.pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1
          (mem_Icc.mp hf).1 (mem_Icc.mp hg).1 hqN (hle d hd) (hle f hf) hlo hW
      _ = (10*(J:ℝ)^2/W)*(M*τ) := by dsimp only [crudeBaseCost,M,τ]; ring
      _ ≤ (20*(J:ℝ)^2/W)*(M*τ) := by
        gcongr
        norm_num
      _ ≤ _ := by
        change _ ≤ (20*(J:ℝ)^2/W)*Y*(L*gcdWeight N (e,f,g,d)+R)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hMτ (by positivity)

end B33LowMarkerBudget

end

section

namespace B33MarkerSumBudget

open Finset ArithmeticFunction B33RHKernelMain B33NonzeroAggregation B33TagBudget B33LowMarkerBudget
noncomputable section

def lossFactor (N U : ℕ) (H : ℝ) : ℝ :=
  (N.divisors.card:ℝ)^3*H*(1+(harmonic U:ℝ))*L N

def blockFactor (N U P W J : ℕ) (H : ℝ) : ℝ :=
  (40*(J:ℝ)^2)*((3*((N/P:ℕ):ℝ)+3)/W)*lossFactor N U H

private def weight (N U : ℕ) : ℝ := (N.divisors.card:ℝ)^2*(1+(harmonic U:ℝ))

private theorem weight_ge_one {N U : ℕ} (hN : 0 < N) : 1 ≤ weight N U := by
  have hcard : 0 < N.divisors.card :=
    card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hN.ne'⟩⟩
  have hd : (1:ℝ) ≤ N.divisors.card := by exact_mod_cast hcard
  have hh := B33DivisorMoment.real_harmonic_nonneg U
  have hh₁ : (1:ℝ) ≤ 1+(harmonic U:ℝ) := by linarith
  change 1 ≤ (N.divisors.card:ℝ)^2*(1+(harmonic U:ℝ))
  simpa only [one_pow,one_mul] using
    (mul_le_mul (pow_le_pow_left₀ zero_le_one hd 2) hh₁ zero_le_one (by positivity))

private theorem root_interval {q Q₀ : ℕ} (hq : q ∈ Ico Q₀ (Q₀+Q₀)) :
    √(q:ℝ) ≤ 2*√(Q₀:ℝ) := by
  have h : (q:ℝ) ≤ 4*(Q₀:ℝ) := by exact_mod_cast (show q ≤ 4*Q₀ by
    have hh := (mem_Ico.mp hq).2
    omega)
  apply (Real.sqrt_le_sqrt h).trans_eq
  rw [Real.sqrt_mul (by norm_num),show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]

private theorem inverse_root_interval {P q Q₀ : ℕ} (hQ₀ : 0 < Q₀)
    (hq : q ∈ Ico Q₀ (Q₀+Q₀)) : (P:ℝ)/√(q:ℝ) ≤ (P:ℝ)/√(Q₀:ℝ) := by
  exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by exact_mod_cast hQ₀))
    (Real.sqrt_le_sqrt (by exact_mod_cast (mem_Ico.mp hq).1))

private theorem weighted_q_sum {N lo hi U G P Q₀ W J : ℕ} (Q : Finset ℕ) (B : ℝ)
    (hQ : Q ⊆ Ico Q₀ (Q₀+Q₀)) (hNq : ∀ q ∈ Q,q ≤ N) (hQ₀ : 0 < Q₀)
    (hB : 0 ≤ B) (h : ∀ q ∈ Q, ‖qWindow N q lo hi U G P W J‖ ≤ B) :
    ‖B33ZeroWindow.weightedWindow (markerPairs N P Q) J (fun j k =>
      B33ZeroAssembly.signedNonzero N j.1 j.2 U G k (B33ZeroWindow.rowBox N lo hi j) W 3)‖ ≤
      (Q₀:ℝ)*((L N)*B) := by
  unfold B33ZeroWindow.weightedWindow
  rw [sum_markerPairs]
  simp_rw [← mul_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _q ∈ Q,(L N)*B := by
      apply sum_le_sum
      intro q hq
      have hq₀ : 0 < q := hQ₀.trans_le (mem_Ico.mp (hQ hq)).1
      have hqR : (0:ℝ) < q := by exact_mod_cast hq₀
      have hqnR : (q:ℝ) ≤ N := by exact_mod_cast hNq q hq
      have hlog : vonMangoldt q ≤ L N :=
        (vonMangoldt_le_log.trans (Real.log_le_log hqR hqnR)).trans (by unfold L; linarith)
      change ‖(vonMangoldt q:ℂ)*qWindow N q lo hi U G P W J‖ ≤ _
      rw [norm_mul,Complex.norm_of_nonneg (vonMangoldt_nonneg (n := q))]
      exact mul_le_mul hlog (h q hq) (norm_nonneg _) (vonMangoldt_nonneg.trans hlog)
    _ = (Q.card:ℝ)*((L N)*B) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      have hcard : (Q.card:ℝ) ≤ Q₀ := by
        exact_mod_cast (card_le_card hQ).trans_eq (by rw [Nat.card_Ico,Nat.add_sub_cancel_left])
      have : 0 ≤ L N := by unfold L; linarith [Real.log_natCast_nonneg N]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

theorem low_block_bound {N lo hi U G P Q₀ W J : ℕ} (Q : Finset ℕ) (H : ℝ)
    (hN : 0 < N) (hP : 0 < P) (hQ₀ : 0 < Q₀) (hlo : lo ≤ N/P) (hW : 0 < W)
    (hH₀ : 0 ≤ H) (hbox : Q ⊆ Ico Q₀ (Q₀+Q₀))
    (hQ : ∀ q ∈ Q,q.Prime ∧ U < q ∧ q.Coprime N ∧ q ≤ N)
    (hH : ∀ q ∈ Q, ∀ e ∈ Icc 1 U, ∀ g ∈ Icc 1 U,
      let c := q*(e.lcm g); (3+2*Real.log c)*(c.divisors.card:ℝ)^2 ≤ H) :
    ‖B33ZeroWindow.weightedWindow (markerPairs N P Q) J (fun j k =>
      B33ZeroAssembly.signedNonzero N j.1 j.2 U G k (B33ZeroWindow.rowBox N lo hi j) W 3)‖ ≤
        blockFactor N U P W J H * ((Q₀:ℝ)*√(Q₀:ℝ)*(U:ℝ)^5+P*√(Q₀:ℝ)*(U:ℝ)^4) := by
  let Z := prefactor N P W J H
  let D := weight N U
  let B := 2*Z*D*(√(Q₀:ℝ)*(U:ℝ)^5+(P:ℝ)/√(Q₀:ℝ)*(U:ℝ)^4)
  have hZ : 0 ≤ Z := by dsimp [Z,prefactor]; positivity
  have hD : 0 ≤ D := (zero_le_one : (0:ℝ) ≤ 1).trans (weight_ge_one hN)
  have hq₀ : (0:ℝ) < Q₀ := by exact_mod_cast hQ₀
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hh (q) (hq : q ∈ Q) : ‖qWindow N q lo hi U G P W J‖ ≤ B := by
    obtain ⟨hqP,hqU,hqN,_⟩ := hQ q hq
    have hcost := qWindow_low_budget (hi := hi) (G := G) (J := J) H hN hP hqP hqU hqN hlo hW hH₀ (hH q hq)
    apply hcost.trans
    have ht : (N.divisors.card:ℝ)^2 ≤ D := by
      dsimp [D,weight]
      have := B33DivisorMoment.real_harmonic_nonneg U
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left
        (by linarith : (1:ℝ) ≤ 1+harmonic U) (by positivity : 0 ≤ (N.divisors.card:ℝ)^2))
    have hfull : (P:ℝ)/√(Q₀:ℝ)*(U:ℝ)^4 ≤ (P:ℝ)/√(Q₀:ℝ)*(U:ℝ)^4*D :=
      (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left (weight_ge_one (U := U) hN) (by positivity))
    calc
      _ ≤ Z*((2*√(Q₀:ℝ)*(U:ℝ)^5)*D+
          (P:ℝ)/√(Q₀:ℝ)*(U:ℝ)^4*D) := by
        change Z*((√(q:ℝ)*(U:ℝ)^5)*(N.divisors.card:ℝ)^2+(P:ℝ)/√(q:ℝ)*(U:ℝ)^4) ≤ _
        apply mul_le_mul_of_nonneg_left _ hZ
        apply add_le_add
        · exact mul_le_mul (mul_le_mul_of_nonneg_right (root_interval (hbox hq)) (by positivity))
            ht (by positivity) (by positivity)
        · exact (mul_le_mul_of_nonneg_right (inverse_root_interval (P := P) hQ₀ (hbox hq))
            (by positivity)).trans hfull
      _ ≤ B := by
        have h₁ : 0 ≤ (P:ℝ)/√(Q₀:ℝ)*(U:ℝ)^4*D := by positivity
        dsimp only [B]
        nlinarith only [mul_nonneg hZ h₁]
  apply (weighted_q_sum Q B hbox (fun q hq => (hQ q hq).2.2.2) hQ₀ hB hh).trans_eq
  have hroot : (Q₀:ℝ)/√(Q₀:ℝ)=√(Q₀:ℝ) := by
    apply (div_eq_iff (Real.sqrt_pos.mpr hq₀).ne').mpr
    rw [← pow_two,Real.sq_sqrt hq₀.le]
  dsimp only [B,D,Z,blockFactor,prefactor,lossFactor,weight]
  calc
    _ = (40*(J:ℝ)^2)*((3*((N/P:ℕ):ℝ)+3)/W)*lossFactor N U H *
        ((Q₀:ℝ)*√(Q₀:ℝ)*(U:ℝ)^5+P*((Q₀:ℝ)/√(Q₀:ℝ))*(U:ℝ)^4) := by
      unfold lossFactor
      ring
    _ = _ := by rw [hroot]; rfl

def highMain (q U W J G : ℕ) : ℝ :=
  (U:ℝ)^5*Real.sqrt ((G:ℝ)^6/J)+(U:ℝ)^3*(2*(W:ℝ)*G/q+G*J)

theorem high_block_bound {N lo hi U G P Q₀ W J : ℕ} (Q : Finset ℕ) (H : ℝ)
    (hN : 0 < N) (hP : 0 < P) (hQ₀ : 0 < Q₀) (hlo : lo ≤ N/P) (hW : 0 < W)
    (hGJ : G^6 ≤ J) (hH₀ : 0 ≤ H) (hbox : Q ⊆ Ico Q₀ (Q₀+Q₀))
    (hQ : ∀ q ∈ Q,q.Prime ∧ U < q ∧ q.Coprime N ∧ q ≤ N)
    (hH : ∀ q ∈ Q, ∀ e ∈ Icc 1 U, ∀ g ∈ Icc 1 U,
      let c := q*(e.lcm g); (3+2*Real.log c)*(c.divisors.card:ℝ)^2 ≤ H) :
    ‖B33ZeroWindow.weightedWindow (markerPairs N P Q) J (fun j k =>
      B33ZeroAssembly.signedNonzero N j.1 j.2 U G k (B33ZeroWindow.rowBox N lo hi j) W 3)‖ ≤
        blockFactor N U P W J H * ((Q₀:ℝ)*√(Q₀:ℝ)*highMain Q₀ U W J G+P*√(Q₀:ℝ)*(U:ℝ)^4) := by
  let Z := prefactor N P W J H
  let D := weight N U
  let Y := (2*(W:ℝ)*G)/Q₀+G*J
  let a := Real.sqrt ((G:ℝ)^6/J)
  let M := highMain Q₀ U W J G
  let B := 2*Z*D*(√(Q₀:ℝ)*M+(P:ℝ)/√(Q₀:ℝ)*(U:ℝ)^4)
  have hZ : 0 ≤ Z := by dsimp only [Z,prefactor]; positivity
  have hD : 0 ≤ D := (zero_le_one : (0:ℝ) ≤ 1).trans (weight_ge_one hN)
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hM : 0 ≤ M := by dsimp only [M,highMain]; positivity
  have hq₀ : (0:ℝ) < Q₀ := by exact_mod_cast hQ₀
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hh (q) (hq : q ∈ Q) : ‖qWindow N q lo hi U G P W J‖ ≤ B := by
    obtain ⟨hqP,hqU,hqN,_⟩ := hQ q hq
    have hcost := qWindow_budget (hi := hi) H hN hP hqP hqU hqN hlo hW hGJ hH₀ (hH q hq)
    apply hcost.trans
    have hq₁ : (Q₀:ℝ) ≤ q := by exact_mod_cast (mem_Ico.mp (hbox hq)).1
    have hY' : ((((2*W*G)/q+G*J:ℕ):ℝ)) ≤ Y := by
      rw [Nat.cast_add,Nat.cast_mul]
      apply add_le_add _ le_rfl
      calc
        _ ≤ (((2*W*G:ℕ):ℝ))/(q:ℝ) := Nat.cast_div_le
        _ = (2*(W:ℝ)*G)/q := by push_cast; rfl
        _ ≤ _ := div_le_div_of_nonneg_left (show 0 ≤ (2*(W:ℝ)*G) by positivity) hq₀ hq₁
    have hhU := B33DivisorMoment.real_harmonic_nonneg U
    have ht : (N.divisors.card:ℝ)^2 ≤ D := by
      dsimp [D,weight]
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left
        (by linarith : (1:ℝ) ≤ 1+harmonic U) (by positivity : 0 ≤ (N.divisors.card:ℝ)^2))
    have hfull : (P:ℝ)/√(Q₀:ℝ)*(U:ℝ)^4 ≤ (P:ℝ)/√(Q₀:ℝ)*(U:ℝ)^4*D :=
      (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left (weight_ge_one (U := U) hN) (by positivity))
    have hloss : labelLoss N U q W J G ≤ D*(a*(U:ℝ)^4+Y*(U:ℝ)^2) := by
      let A := a*(U:ℝ)^4
      let E := Y*(U:ℝ)^2
      have hA : 0 ≤ A := by dsimp only [A,a]; positivity
      have hE : 0 ≤ E := by dsimp only [E]; positivity
      calc
        _ ≤ A*(N.divisors.card:ℝ)^2+E*(N.divisors.card:ℝ)^2*(harmonic U:ℝ) := by
          change a*((U:ℝ)^4*(N.divisors.card:ℝ)^2)+
            ((((2*W*G)/q+G*J:ℕ):ℝ)*(U:ℝ)^2*(N.divisors.card:ℝ)^2*(harmonic U:ℝ)) ≤ _
          dsimp only [A,E]
          rw [mul_assoc a]
          gcongr
        _ ≤ D*A+D*E := by
          apply add_le_add
          · rw [mul_comm D A]
            exact mul_le_mul_of_nonneg_left ht hA
          · rw [mul_assoc,mul_comm D E]
            apply mul_le_mul_of_nonneg_left _ hE
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by rw [mul_add]
    have hmain : (√(q:ℝ)*U)*labelLoss N U q W J G ≤ 2*√(Q₀:ℝ)*D*M := by
      calc
        _ ≤ (2*√(Q₀:ℝ)*U)*(D*(a*(U:ℝ)^4+Y*(U:ℝ)^2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (root_interval (hbox hq)) (by positivity))
            hloss (by unfold labelLoss; positivity) (by positivity)
        _ = _ := by dsimp only [M,highMain]; ring
    calc
      _ ≤ Z*(2*√(Q₀:ℝ)*D*M+(P:ℝ)/√(Q₀:ℝ)*(U:ℝ)^4*D) := by
        apply mul_le_mul_of_nonneg_left _ hZ
        apply add_le_add hmain
        exact (mul_le_mul_of_nonneg_right (inverse_root_interval (P := P) hQ₀ (hbox hq))
          (by positivity)).trans hfull
      _ ≤ B := by
        have h₁ : 0 ≤ (P:ℝ)/√(Q₀:ℝ)*(U:ℝ)^4*D := by positivity
        dsimp only [B]
        nlinarith only [mul_nonneg hZ h₁]
  apply (weighted_q_sum Q B hbox (fun q hq => (hQ q hq).2.2.2) hQ₀ hB hh).trans_eq
  have hroot : (Q₀:ℝ)/√(Q₀:ℝ)=√(Q₀:ℝ) := by
    apply (div_eq_iff (Real.sqrt_pos.mpr hq₀).ne').mpr
    rw [← pow_two,Real.sq_sqrt hq₀.le]
  dsimp only [B,D,Z,blockFactor,prefactor,lossFactor,weight]
  calc
    _ = (40*(J:ℝ)^2)*((3*((N/P:ℕ):ℝ)+3)/W)*lossFactor N U H *
        ((Q₀:ℝ)*√(Q₀:ℝ)*M+P*((Q₀:ℝ)/√(Q₀:ℝ))*(U:ℝ)^4) := by
      unfold lossFactor
      ring
    _ = _ := by rw [hroot]; rfl

end
end B33MarkerSumBudget

end

section

namespace B33NonzeroPowers

open Real

private theorem root_bound {x y a : ℝ} (hx : 0 < x) (hy : y ≤ x^a) :
    √y ≤ x^(a/2) := by
  apply (Real.sqrt_le_sqrt hy).trans_eq
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hx.le]
  congr 1
  ring

private theorem power_bound {x y a : ℝ} (hx : 0 < x) (hy₀ : 0 ≤ y) (hy : y ≤ x^a) (k : ℕ) :
    y^k ≤ x^(a*k) := by
  rw [Real.rpow_mul_natCast hx.le]
  exact pow_le_pow_left₀ hy₀ hy k

private theorem three_halves_bound {x q a : ℝ} (hx : 0 < x) (hq : q ≤ x^a) :
    q*√q ≤ x^(3*a/2) := by
  calc
    _ ≤ x^a*x^(a/2) := mul_le_mul hq (root_bound hx hq) (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring

theorem full_period_power {x P Q U : ℝ} (hx : 1 ≤ x)
    (hP : P ≤ x^(59/128:ℝ)) (hQ : Q ≤ x^(59/128:ℝ))
    (hU₀ : 0 ≤ U) (hU : U ≤ x^(1/16:ℝ)) :
    x^(1/256:ℝ)*(P*√Q*U^4) ≤ x^(121/128:ℝ) := by
  have hx₀ : 0 < x := by linarith
  have h := power_bound hx₀ hU₀ hU 4
  have hq := root_bound hx₀ hQ
  calc
    _ ≤ x^(1/256:ℝ)*(x^(59/128:ℝ)*x^((59/128:ℝ)/2)*x^((1/16:ℝ)*4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul hP hq (Real.sqrt_nonneg _) (by positivity)) h (by positivity) (by positivity))
        (by positivity)
    _ = _ := by simp_rw [← Real.rpow_add hx₀]; norm_num

theorem low_power {x Q U : ℝ} (hx : 1 ≤ x)
    (hQ : Q ≤ x^(29/64:ℝ)) (hU₀ : 0 ≤ U) (hU : U ≤ x^(1/16:ℝ)) :
    x^(1/256:ℝ)*(Q*√Q*U^5) ≤ x^(255/256:ℝ) := by
  have hx₀ : 0 < x := by linarith
  calc
    _ ≤ x^(1/256:ℝ)*(x^(3*(29/64:ℝ)/2)*x^((1/16:ℝ)*5)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (three_halves_bound hx₀ hQ) (power_bound hx₀ hU₀ hU 5)
          (by positivity) (by positivity)) (by positivity)
    _ = _ := by simp_rw [← Real.rpow_add hx₀]; norm_num

theorem good_power {x Q U a : ℝ} (hx : 1 ≤ x) (hQ : Q ≤ x^(59/128:ℝ))
    (hU₀ : 0 ≤ U) (hU : U ≤ x^(1/16:ℝ))
    (ha₀ : 0 ≤ a) (ha : a ≤ 12*x^((3/8192:ℝ)-1/64)) :
    x^(1/256:ℝ)*(Q*√Q*(U^5*a)) ≤ 12*x^(8131/8192:ℝ) := by
  have hx₀ : 0 < x := by linarith
  calc
    _ ≤ x^(1/256:ℝ)*(x^(3*(59/128:ℝ)/2)*(x^((1/16:ℝ)*5)*(12*x^((3/8192:ℝ)-1/64)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (three_halves_bound hx₀ hQ)
          (mul_le_mul (power_bound hx₀ hU₀ hU 5) ha ha₀ (by positivity))
          (by positivity) (by positivity)) (by positivity)
    _ = 12*(x^(1/256:ℝ)*x^(3*(59/128:ℝ)/2)*x^((1/16:ℝ)*5)*x^((3/8192:ℝ)-1/64)) := by ring
    _ = _ := by simp_rw [← Real.rpow_add hx₀]; norm_num

theorem bad_power {x Q U Y : ℝ} (hx : 1 ≤ x) (hQ : Q ≤ x^(59/128:ℝ))
    (hU₀ : 0 ≤ U) (hU : U ≤ x^(1/16:ℝ))
    (hY₀ : 0 ≤ Y) (hY : Y ≤ 6*x^((23/256:ℝ)+1/8192)) :
    x^(1/256:ℝ)*(Q*√Q*(U^3*Y)) ≤ 6*x^(7969/8192:ℝ) := by
  have hx₀ : 0 < x := by linarith
  calc
    _ ≤ x^(1/256:ℝ)*(x^(3*(59/128:ℝ)/2)*(x^((1/16:ℝ)*3)*(6*x^((23/256:ℝ)+1/8192)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (three_halves_bound hx₀ hQ)
          (mul_le_mul (power_bound hx₀ hU₀ hU 3) hY hY₀ (by positivity))
          (by positivity) (by positivity)) (by positivity)
    _ = 6*(x^(1/256:ℝ)*x^(3*(59/128:ℝ)/2)*x^((1/16:ℝ)*3)*x^((23/256:ℝ)+1/8192)) := by ring
    _ = _ := by simp_rw [← Real.rpow_add hx₀]; norm_num

theorem high_power {x P Q U a Y : ℝ} (hx : 1 ≤ x)
    (hP : P ≤ x^(59/128:ℝ)) (hQ : Q ≤ x^(59/128:ℝ)) (hU₀ : 0 ≤ U) (hU : U ≤ x^(1/16:ℝ))
    (ha₀ : 0 ≤ a) (ha : a ≤ 12*x^((3/8192:ℝ)-1/64))
    (hY₀ : 0 ≤ Y) (hY : Y ≤ 6*x^((23/256:ℝ)+1/8192)) :
    x^(1/256:ℝ)*(Q*√Q*(U^5*a+U^3*Y)+P*√Q*U^4) ≤ 19*x^(255/256:ℝ) := by
  have hg := good_power hx hQ hU₀ hU ha₀ ha
  have hb := bad_power hx hQ hU₀ hU hY₀ hY
  have hf := full_period_power hx hP hQ hU₀ hU
  have hgL := Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (8131/8192:ℝ) ≤ 255/256)
  have hbL := Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (7969/8192:ℝ) ≤ 255/256)
  have hfL := Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (121/128:ℝ) ≤ 255/256)
  calc
    _ = x^(1/256:ℝ)*(Q*√Q*(U^5*a))+x^(1/256:ℝ)*(Q*√Q*(U^3*Y))+
      x^(1/256:ℝ)*(P*√Q*U^4) := by ring
    _ ≤ 12*x^(255/256:ℝ)+6*x^(255/256:ℝ)+x^(255/256:ℝ) := add_le_add (add_le_add (hg.trans (mul_le_mul_of_nonneg_left hgL (by norm_num)))
        (hb.trans (mul_le_mul_of_nonneg_left hbL (by norm_num)))) (hf.trans hfL)
    _ = _ := by ring

end B33NonzeroPowers

end

section

namespace B33WindowScales

open Filter Real
noncomputable section

def width (n P : ℕ) : ℕ := ⌊(n:ℝ)^(255/256:ℝ)/P⌋₊

def shifts (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/32:ℝ)⌋₊

theorem width_bounds {n P : ℕ} (hn : 1 ≤ n) (hP : 0 < P) (hP₁ : (P:ℝ) ≤ (n:ℝ)^(59/128:ℝ))
    (hn₂ : 2 ≤ (n:ℝ)^(137/256:ℝ)) :
    0 < width n P ∧ ((n:ℝ)^(255/256:ℝ)/P)/2 ≤ (width n P:ℝ) ∧
      (width n P:ℝ) ≤ (n:ℝ)^(255/256:ℝ)/P := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hP₀ : (0:ℝ) < P := by exact_mod_cast hP
  let R := (n:ℝ)^(255/256:ℝ)/P
  have hR₂ : 2 ≤ R := hn₂.trans (by
    apply (le_div_iff₀ hP₀).mpr
    calc
      _ ≤ (n:ℝ)^(137/256:ℝ)*(n:ℝ)^(59/128:ℝ) := mul_le_mul_of_nonneg_left hP₁ (by positivity)
      _ = _ := by rw [← Real.rpow_add hn₀]; norm_num)
  have hf : R < (width n P:ℝ)+1 := Nat.lt_floor_add_one R
  have hw : R/2 ≤ (width n P:ℝ) := by linarith
  exact ⟨by exact_mod_cast (show (0:ℝ) < width n P by linarith),hw,Nat.floor_le (by linarith)⟩

theorem ratio_bound {n P W : ℕ} (hn : 1 ≤ n) (hP : 0 < P) (hPn : P ≤ n)
    (hW : 0 < W) (hw : ((n:ℝ)^(255/256:ℝ)/P)/2 ≤ (W:ℝ)) :
    (3*((n/P:ℕ):ℝ)+3)/W ≤ 12*(n:ℝ)^(1/256:ℝ) := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hP₀ : (0:ℝ) < P := by exact_mod_cast hP
  have hW₀ : (0:ℝ) < W := by exact_mod_cast hW
  have hnp : (1:ℝ) ≤ (n:ℝ)/P := (le_div_iff₀ hP₀).mpr (by rw [one_mul]; exact_mod_cast hPn)
  have hdiv : ((n/P:ℕ):ℝ) ≤ (n:ℝ)/P := Nat.cast_div_le
  apply (div_le_iff₀ hW₀).mpr
  calc
    _ ≤ 6*((n:ℝ)/P) := by linarith
    _ = (12*(n:ℝ)^(1/256:ℝ))*(((n:ℝ)^(255/256:ℝ)/P)/2) := by
      rw [show (12*(n:ℝ)^(1/256:ℝ))*(((n:ℝ)^(255/256:ℝ)/P)/2) =
        6*((n:ℝ)^(1/256:ℝ)*(n:ℝ)^(255/256:ℝ))/P by ring,
        ← Real.rpow_add hn₀]
      norm_num
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)

theorem sharing_upper {n : ℕ} (hn : 1 ≤ n) :
    (B33ZeroWindow.cutoff n:ℝ) ≤ 2*(n:ℝ)^(1/8192:ℝ) := by
  have hx : 1 ≤ (n:ℝ)^(1/8192:ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have h := Nat.ceil_lt_add_one (a := (n:ℝ)^(1/8192:ℝ)) (by positivity)
  change (B33ZeroWindow.cutoff n:ℝ) < _ at h
  linarith

theorem shift_bounds {n : ℕ} (hn : 2 ≤ (n:ℝ)^(1/32:ℝ)) :
    0 < shifts n ∧ (n:ℝ)^(1/32:ℝ)/2 ≤ (shifts n:ℝ) ∧ (shifts n:ℝ) ≤ (n:ℝ)^(1/32:ℝ) := by
  have h := Nat.lt_floor_add_one ((n:ℝ)^(1/32:ℝ))
  change _ < (shifts n:ℝ)+1 at h
  have hs : (n:ℝ)^(1/32:ℝ)/2 ≤ (shifts n:ℝ) := by linarith
  exact ⟨by exact_mod_cast (show (0:ℝ) < shifts n by linarith),hs,
    Nat.floor_le (by positivity)⟩

theorem shift_budget {n : ℕ} (hn : 1 ≤ n) (hn₂ : 2 ≤ (n:ℝ)^(1/32:ℝ))
    (hgap : 128 ≤ (n:ℝ)^((1/32:ℝ)-6/8192)) :
    (B33ZeroWindow.cutoff n)^6 ≤ shifts n ∧
      √(((B33ZeroWindow.cutoff n:ℝ)^6)/(shifts n:ℝ)) ≤ 12*(n:ℝ)^((3/8192:ℝ)-1/64) := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hG := sharing_upper hn
  obtain ⟨hj,hJ,hJ'⟩ := shift_bounds hn₂
  have hj₀ : (0:ℝ) < shifts n := by exact_mod_cast hj
  have hG6 : (B33ZeroWindow.cutoff n:ℝ)^6 ≤ 64*(n:ℝ)^(6/8192:ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) hG 6).trans_eq ?_
    rw [mul_pow,← Real.rpow_mul_natCast hn₀.le]
    norm_num
  have h₁ : 64*(n:ℝ)^(6/8192:ℝ) ≤ (n:ℝ)^(1/32:ℝ)/2 := by
    have h := mul_le_mul_of_nonneg_right hgap (show (0:ℝ) ≤ (n:ℝ)^(6/8192:ℝ) by positivity)
    rw [← Real.rpow_add hn₀,show (1/32:ℝ)-6/8192+6/8192=1/32 by ring] at h
    linarith only [h]
  constructor
  · exact_mod_cast (hG6.trans (h₁.trans hJ))
  · have hr : (B33ZeroWindow.cutoff n:ℝ)^6/(shifts n:ℝ) ≤
        128*(n:ℝ)^((6/8192:ℝ)-1/32) := by
      calc
        _ ≤ (64*(n:ℝ)^(6/8192:ℝ))/((n:ℝ)^(1/32:ℝ)/2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hJ |>.trans'
            (div_le_div_of_nonneg_right hG6 hj₀.le)
        _ = _ := by rw [Real.rpow_sub hn₀]; ring
    calc
      _ ≤ √(128*(n:ℝ)^((6/8192:ℝ)-1/32)) := Real.sqrt_le_sqrt hr
      _ = √(128:ℝ)*(n:ℝ)^((3/8192:ℝ)-1/64) := by
        rw [Real.sqrt_mul (by norm_num),
          Real.sqrt_eq_rpow ((n:ℝ)^((6/8192:ℝ)-1/32)),← Real.rpow_mul hn₀.le]
        congr 2
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (Real.sqrt_le_sqrt (by norm_num : (128:ℝ) ≤ 12^2)).trans_eq
          (Real.sqrt_sq (by norm_num))

theorem high_label_scale {n P Q W : ℕ} (hn : 1 ≤ n) (hP : Q ≤ P)
    (hQ : (n:ℝ)^(29/64:ℝ) ≤ (Q:ℝ)) (hwidth : (W:ℝ) ≤ (n:ℝ)^(255/256:ℝ)/P) :
    2*(W:ℝ)*(B33ZeroWindow.cutoff n:ℝ)/Q+(B33ZeroWindow.cutoff n:ℝ)*(shifts n:ℝ) ≤
      6*(n:ℝ)^((23/256:ℝ)+1/8192) := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hQr : (0:ℝ) < Q := (by positivity : (0:ℝ) < (n:ℝ)^(29/64:ℝ)).trans_le hQ
  have hPrQ : (Q:ℝ) ≤ (P:ℝ) := by exact_mod_cast hP
  have hPr : (0:ℝ) < P := hQr.trans_le hPrQ
  have hPQ : (n:ℝ)^(58/64:ℝ) ≤ (P:ℝ)*Q := by
    rw [show (58/64:ℝ)=(29/64:ℝ)+(29/64:ℝ) by norm_num, Real.rpow_add hn₀]
    exact mul_le_mul (hQ.trans hPrQ) hQ (by positivity) hPr.le
  have hWQ : (W:ℝ)/Q ≤ (n:ℝ)^(23/256:ℝ) := by
    calc
      _ ≤ ((n:ℝ)^(255/256:ℝ)/P)/Q := div_le_div_of_nonneg_right hwidth hQr.le
      _ = (n:ℝ)^(255/256:ℝ)/((P:ℝ)*Q) := div_div _ _ _
      _ ≤ (n:ℝ)^(255/256:ℝ)/(n:ℝ)^(58/64:ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hPQ
      _ = _ := by rw [← Real.rpow_sub hn₀]; norm_num
  have hG := sharing_upper hn
  have hJ : (shifts n:ℝ) ≤ (n:ℝ)^(1/32:ℝ) := Nat.floor_le (by positivity)
  have h₁ : 2*(W:ℝ)*(B33ZeroWindow.cutoff n:ℝ)/Q ≤ 4*(n:ℝ)^((23/256:ℝ)+1/8192) := by
    calc
      _ = 2*((W:ℝ)/Q)*(B33ZeroWindow.cutoff n:ℝ) := by ring
      _ ≤ 2*(n:ℝ)^(23/256:ℝ)*(2*(n:ℝ)^(1/8192:ℝ)) := by gcongr
      _ = _ := by rw [Real.rpow_add hn₀]; ring
  have h₂ : (B33ZeroWindow.cutoff n:ℝ)*(shifts n:ℝ) ≤ 2*(n:ℝ)^((23/256:ℝ)+1/8192) := by
    calc
      _ ≤ (2*(n:ℝ)^(1/8192:ℝ))*(n:ℝ)^(1/32:ℝ) := mul_le_mul hG hJ (by positivity) (by positivity)
      _ = 2*(n:ℝ)^((1/8192:ℝ)+1/32) := by rw [Real.rpow_add hn₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)) (by norm_num)
  linarith only [h₁,h₂]

theorem eventual_sizes :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 2 ≤ (n:ℝ)^(137/256:ℝ) ∧
      2 ≤ (n:ℝ)^(1/32:ℝ) ∧ 128 ≤ (n:ℝ)^((1/32:ℝ)-6/8192) := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have h₁ : ∀ᶠ x : ℝ in atTop, 2 ≤ x^(137/256:ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 137/256)).eventually_ge_atTop 2
  have h₂ : ∀ᶠ x : ℝ in atTop, 2 ≤ x^(1/32:ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/32)).eventually_ge_atTop 2
  have h₃ : ∀ᶠ x : ℝ in atTop, 128 ≤ x^((1/32:ℝ)-6/8192) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/32-6/8192)).eventually_ge_atTop 128
  filter_upwards [eventually_ge_atTop (1:ℕ),hcast.eventually h₁,hcast.eventually h₂,hcast.eventually h₃]
    with n hn h₁ h₂ h₃
  exact ⟨hn,h₁,h₂,h₃⟩

end
end B33WindowScales

end

section

namespace B33SmoothedDecay

open Finset Filter Real B33RHKernelMain B33WindowScales B33MarkerSumBudget B33ScaleLoss
open B33NonzeroAggregation
noncomputable section

private theorem low_size {x P Q u : ℝ} (hx : 1 ≤ x)
    (hP : P ≤ x^(59/128:ℝ)) (hQ : Q ≤ x^(29/64:ℝ)) (hu₀ : 0 ≤ u) (hu : u ≤ x^(1/16:ℝ)) :
    x^(1/256:ℝ)*(Q*√Q*u^5+P*√Q*u^4) ≤ 19*x^(255/256:ℝ) := by
  have hQ' := hQ.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (29/64:ℝ) ≤ 59/128))
  have h₁ := B33NonzeroPowers.low_power hx hQ hu₀ hu
  have h₂ := (B33NonzeroPowers.full_period_power hx hP hQ' hu₀ hu).trans
    (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (121/128:ℝ) ≤ 255/256))
  rw [mul_add]
  have h₃ : 0 ≤ x^(255/256:ℝ) := by positivity
  linarith only [h₁,h₂,h₃]

private theorem numerical_decay {n U P W J : ℕ} {H D B : ℝ}
    (hn : 0 < n) (hB : 0 ≤ B) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hr : (3*((n/P:ℕ):ℝ)+3)/W ≤ 12*(n:ℝ)^(1/256:ℝ))
    (hl : lossFactor n U H ≤ D*(n:ℝ)^(1/1024:ℝ))
    (hb : (n:ℝ)^(1/256:ℝ)*B ≤ 19*(n:ℝ)^(255/256:ℝ)) :
    blockFactor n U P W J H * B ≤ (9120*D)*(J:ℝ)^2*(n:ℝ)^(1021/1024:ℝ) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hl₀ : 0 ≤ lossFactor n U H := by
    unfold lossFactor L
    have := B33DivisorMoment.real_harmonic_nonneg U
    have := Real.log_natCast_nonneg n
    positivity
  calc
    _ ≤ (40*(J:ℝ)^2)*(12*(n:ℝ)^(1/256:ℝ))*(D*(n:ℝ)^(1/1024:ℝ))*B := by
      unfold blockFactor
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hr (by positivity)) hl hl₀ (by positivity)) hB
    _ = (480*(J:ℝ)^2)*(D*(n:ℝ)^(1/1024:ℝ))*((n:ℝ)^(1/256:ℝ)*B) := by ring
    _ ≤ (480*(J:ℝ)^2)*(D*(n:ℝ)^(1/1024:ℝ))*(19*(n:ℝ)^(255/256:ℝ)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
      rw [show (1021/1024:ℝ)=1/1024+255/256 by norm_num,Real.rpow_add hnR]
      ring

set_option maxHeartbeats 800000 in
open B33ZeroWindow in
theorem smoothed_dyadic_decay (hRH : RiemannHypothesis) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (P Q₀ lo hi : ℕ) (Q : Finset ℕ),
      0 < Q₀ → Q₀ ≤ P → (P:ℝ) ≤ (n:ℝ)^(59/128:ℝ) → lo ≤ n/P →
      Q ⊆ Ico Q₀ (Q₀+Q₀) → (∀ q ∈ Q,q.Prime ∧ U n < q ∧ q.Coprime n ∧ q ≤ n) →
      ‖smoothedWindow n lo hi (shifts n) 3 (markerPairs n P Q) (fun _ => width n P)‖ ≤
        ((2*3^16:ℝ)*(shifts n:ℝ)^2*n)/(L n)^A +
          C*(shifts n:ℝ)^2*(n:ℝ)^(1021/1024:ℝ) := by
  obtain ⟨D,hD,hτ⟩ := divisor_power_constant
  have hD₀ : 0 < D := by linarith
  refine ⟨9120*lossConstant D,by unfold lossConstant; positivity,?_⟩
  filter_upwards [smoothedWindow_sub_nonzero hRH A,eventual_sizes] with n hzero hn
  intro P Q₀ lo hi Q hQ₀ hQP hPmax hlo hbox hQ
  obtain ⟨hn₁,hnW,hnJ,hnG⟩ := hn
  have hP := hQ₀.trans_le hQP
  have hn₁R : (1:ℝ) ≤ n := by exact_mod_cast hn₁
  have hPNR : (P:ℝ) ≤ n := hPmax.trans
    (Real.rpow_le_self_of_one_le hn₁R (by norm_num))
  have hPN : P ≤ n := by exact_mod_cast hPNR
  have hn₀ : 0 < n := by omega
  let W := width n P
  let J := shifts n
  let G := cutoff n
  let H := divisorFactor D n
  let S := markerPairs n P Q
  obtain ⟨hW,hW₁,hW₂⟩ := width_bounds hn₁ hP hPmax hnW
  obtain ⟨hGJ,ha⟩ := shift_budget hn₁ hnJ hnG
  have hH : 0 ≤ H := factor_nonneg D n
  have hQmax : (Q₀:ℝ) ≤ (n:ℝ)^(59/128:ℝ) := (by exact_mod_cast hQP : (Q₀:ℝ) ≤ P).trans hPmax
  have hdiv (q : ℕ) (hq : q ∈ Q) (e : ℕ) (he : e ∈ Icc 1 (U n))
      (g : ℕ) (hg : g ∈ Icc 1 (U n)) :=
    factor_bound hD hτ hn₁ (hQ q hq).1.pos (hQ q hq).2.2.2 he hg
  have hR := ratio_bound hn₁ hP hPN hW hW₁
  have hloss : lossFactor n (U n) H ≤ lossConstant D*(n:ℝ)^(1/1024:ℝ) := total_loss hD hτ hn₁
  let f := fun (j : ℕ × ℕ) (k : ℕ) =>
    B33ZeroAssembly.signedNonzero n j.1 j.2 (U n) G k (rowBox n lo hi j) W 3
  have hnz : ‖weightedWindow S J f‖ ≤ (9120*lossConstant D)*(J:ℝ)^2*(n:ℝ)^(1021/1024:ℝ) := by
    by_cases hlow : (Q₀:ℝ) ≤ (n:ℝ)^(29/64:ℝ)
    · apply (low_block_bound (hi := hi) (G := G) (J := J) Q H hn₀ hP hQ₀ hlo hW hH hbox hQ hdiv).trans
      exact numerical_decay hn₀ (by positivity) hH (by unfold lossConstant; positivity) hR hloss
        (low_size hn₁R hPmax hlow (by positivity) U_bound)
    · apply (high_block_bound (hi := hi) Q H hn₀ hP hQ₀ hlo hW hGJ hH hbox hQ hdiv).trans
      have hY := high_label_scale hn₁ hQP (le_of_not_ge hlow) hW₂
      have hhigh := B33NonzeroPowers.high_power hn₁R hPmax hQmax
        (by positivity : 0 ≤ (U n:ℝ)) U_bound (Real.sqrt_nonneg _) ha (by positivity) hY
      exact numerical_decay hn₀ (by unfold highMain; positivity) hH (by unfold lossConstant; positivity)
        hR hloss hhigh
  have hS' (j) (hj : j ∈ S) : j.2 ∈ Q ∧ j.1.Coprime n ∧ j.1.Coprime j.2 :=
    ⟨(Finset.mem_product.mp (mem_filter.mp hj).1).2,(mem_filter.mp hj).2⟩
  have hS : S ⊆ (Ico P (P+P)).product (Ico Q₀ (Q₀+Q₀)) := by
    intro j hj
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp (mem_filter.mp hj).1
    exact Finset.mem_product.mpr ⟨hp,hbox hq⟩
  have hprime (j) (hj : j ∈ S) : j.2.Prime ∧ U n < j.2 ∧ j.1.Coprime j.2 ∧ j.1.Coprime n :=
    ⟨(hQ _ (hS' j hj).1).1,(hQ _ (hS' j hj).1).2.1,(hS' j hj).2.2,(hS' j hj).2.1⟩
  have hbound (j) (hj : j ∈ S) : j.2 ≤ n := (hQ _ (hS' j hj).1).2.2.2
  have hz := hzero P Q₀ lo hi J 3 S (fun _ => W) hP hQ₀ hPN hS hprime hbound (fun _ _ => hW)
  let x := smoothedWindow n lo hi J 3 S (fun _ => W)
  let y := nonzeroWindow n lo hi J 3 S (fun _ => W)
  change ‖x‖ ≤ _
  calc
    _ ≤ ‖x-y‖+‖y‖ := by simpa only [sub_add_cancel] using norm_add_le (x-y) y
    _ ≤ _ := add_le_add hz hnz

open B33ZeroWindow in
theorem smoothed_dyadic_o_NJ2 (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (P Q₀ lo hi : ℕ) (Q : Finset ℕ),
      0 < Q₀ → Q₀ ≤ P → (P:ℝ) ≤ (n:ℝ)^(59/128:ℝ) → lo ≤ n/P →
      Q ⊆ Ico Q₀ (Q₀+Q₀) → (∀ q ∈ Q,q.Prime ∧ U n < q ∧ q.Coprime n ∧ q ≤ n) →
      ‖smoothedWindow n lo hi (shifts n) 3 (markerPairs n P Q) (fun _ => width n P)‖ ≤
        ε*(shifts n:ℝ)^2*n := by
  obtain ⟨C,hC,hbound⟩ := smoothed_dyadic_decay hRH 1
  have cast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp cast).eventually_ge_atTop ((4*3^16:ℝ)/ε)
  have hpow := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/1024)).comp cast).eventually_ge_atTop
    (2*C/ε)
  filter_upwards [hbound,hlog,hpow,eventually_ge_atTop (1:ℕ)] with n hn hlog hpow hn₁
  intro P Q₀ lo hi Q hQ₀ hQP hP hlo hbox hQ
  have hx : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hlog' : (4*3^16:ℝ)/ε ≤ L n := by
    change (4*3^16:ℝ)/ε ≤ Real.log (n:ℝ) at hlog
    unfold L
    linarith
  have hz : (2*3^16:ℝ)/L n ≤ ε/2 := by
    apply (div_le_iff₀ hL).2
    have h := (div_le_iff₀ hε).1 hlog'
    nlinarith only [h]
  have hp : C ≤ (ε/2)*(n:ℝ)^(3/1024:ℝ) := by
    change 2*C/ε ≤ (n:ℝ)^(3/1024:ℝ) at hpow
    have h := (div_le_iff₀ hε).1 hpow
    nlinarith only [h]
  let j := (shifts n:ℝ)
  have h₁ : (2*3^16:ℝ)*j^2*n/L n^1 ≤ (ε/2)*j^2*n := by
    rw [pow_one]
    calc
      _ = ((2*3^16:ℝ)/L n)*(j^2*n) := by ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hz (by positivity)
  have h₂ : C*j^2*(n:ℝ)^(1021/1024:ℝ) ≤ (ε/2)*j^2*n := by
    calc
      _ ≤ ((ε/2)*(n:ℝ)^(3/1024:ℝ))*j^2*(n:ℝ)^(1021/1024:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity)
      _ = ((ε/2)*j^2)*((n:ℝ)^(3/1024:ℝ)*(n:ℝ)^(1021/1024:ℝ)) := by ring
      _ = _ := by rw [←Real.rpow_add hx,show (3/1024:ℝ)+1021/1024=1 by norm_num,Real.rpow_one]
  exact (hn P Q₀ lo hi Q hQ₀ hQP hP hlo hbox hQ).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

end
end B33SmoothedDecay

end

section

namespace B33RawWindowBudget

open Finset Filter Real B33ActualSmoothingEdge B33ZeroWindow B33WindowScales B33ScaleLoss
open B33NonzeroAggregation B33RHKernelMain B33ZeroAssembly ArithmeticFunction
open scoped Classical
noncomputable section

def rawWindow (n lo hi J : ℕ) (S : Finset (ℕ × ℕ)) : ℂ :=
  weightedWindow S J (fun j k => rawRow n lo hi j.1 j.2 (U n) (cutoff n) k)

theorem triangle_le (J : ℕ) :
    (∑ k ∈ Ico 1 J, ((J-k:ℕ):ℝ)) ≤ (J:ℝ)^2 := by
  calc
    _ ≤ ∑ _k ∈ Ico 1 J, (J:ℝ) := sum_le_sum (fun k _ => by exact_mod_cast Nat.sub_le J k)
    _ = (((Ico 1 J).card:ℕ):ℝ)*J := by simp
    _ ≤ _ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le J 1)
        (by positivity)

set_option maxHeartbeats 800000 in
theorem rawWindow_edge_bound {n lo hi P Q₀ W J : ℕ} (S : Finset (ℕ × ℕ))
    (hn : 8 ≤ n) (hQ₀ : 0 < Q₀) (hhi : hi ≤ n) (hW : 0 < W) (hWn : W ≤ n) (hJn : J ≤ n)
    (hbox : S ⊆ (Ico P (P+P)).product (Ico Q₀ (Q₀+Q₀)))
    (hmarks : ∀ j ∈ S, 1 < j.1 ∧ 1 < j.2 ∧ j.1.Coprime n ∧ j.2.Coprime n ∧
      j.1.Coprime j.2 ∧ j.1 ≤ n ∧ j.2 ≤ n)
    {D : ℝ} (hD : 1 ≤ D)
    (hτ : ∀ t : ℕ,0 < t → (t.divisors.card:ℝ) ≤ D*(t:ℝ)^(1/65536:ℝ)) :
    ‖smoothedWindow n lo hi J 3 S (fun _ => W)-rawWindow n lo hi J S‖ ≤
      2*(P:ℝ)*(3*(W:ℝ)+Q₀)*(J:ℝ)^2*L n*pointCap D n := by
  let B := 2*(3*(W:ℝ)/Q₀+1)*pointCap D n
  let err := fun (j : ℕ × ℕ) (k : ℕ) =>
      signedSmoothed n j.1 j.2 (U n) (cutoff n) k (rowBox n lo hi j) W 3 -
        rawRow n lo hi j.1 j.2 (U n) (cutoff n) k
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hcap : 0 ≤ pointCap D n := pointCap_nonneg D n
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hQ₀R : (0:ℝ) < Q₀ := by exact_mod_cast hQ₀
  have hjk (j : ℕ × ℕ) (hj : j ∈ S) (k : ℕ) (hk : k ∈ Ico 1 J) : ‖err j k‖ ≤ B := by
    obtain ⟨hp,hq,hpN,hqN,hpq,hpn,hqn⟩ := hmarks j hj
    have hkn := (mem_Ico.mp hk).2.le.trans hJn
    have hqR : (Q₀:ℝ) ≤ j.2 := by
      exact_mod_cast (mem_Ico.mp (mem_product.mp (hbox hj)).2).1
    apply (rawRow_error (lo := lo) (U := U n) (G := cutoff n) hn hp hq hpN hqN hpq
      hpn hqn hkn hhi hW hWn hD hτ).trans
    dsimp only [B]
    gcongr
  have hcard : (S.card:ℝ) ≤ (P:ℝ)*Q₀ := by
    exact_mod_cast (card_le_card hbox).trans_eq (by simp [Nat.card_Ico])
  unfold smoothedWindow rawWindow weightedWindow
  simp_rw [←sum_sub_distrib,←mul_sub]
  simp_rw [←sum_sub_distrib,←mul_sub]
  change ‖∑ j ∈ S, (vonMangoldt j.2:ℂ) * ∑ k ∈ Ico 1 J, ((J-k:ℕ):ℂ)*err j k‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ S, L n*((J:ℝ)^2*B) := by
      apply sum_le_sum
      intro j hj
      have hq := (hmarks j hj).2.1
      have hqR : (0:ℝ) < j.2 := by exact_mod_cast (show 0 < j.2 by omega)
      have hqnR : (j.2:ℝ) ≤ n := by exact_mod_cast (hmarks j hj).2.2.2.2.2.2
      have hlog : vonMangoldt j.2 ≤ L n :=
        (vonMangoldt_le_log.trans (Real.log_le_log hqR hqnR)).trans (by unfold L; linarith)
      rw [norm_mul,Complex.norm_of_nonneg vonMangoldt_nonneg]
      apply mul_le_mul hlog _ (norm_nonneg _) hL
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ k ∈ Ico 1 J, ((J-k:ℕ):ℝ)*B := by
          apply sum_le_sum
          intro k hk
          rw [norm_mul,Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (hjk j hj k hk) (by positivity)
        _ ≤ _ := by
          rw [←sum_mul]
          exact mul_le_mul_of_nonneg_right (triangle_le J) hB
    _ ≤ (P:ℝ)*Q₀*(L n*((J:ℝ)^2*B)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      dsimp only [B]
      field_simp

end
end B33RawWindowBudget

end

section

namespace B33LargeTagWindow

open Finset Real ArithmeticFunction B33ZeroWindow B33ZeroAssembly B33ZeroCompatibility
open B33RawWindowBudget B33ActualSmoothingEdge B33LargeTagRow B33RHKernelMain
open scoped Classical
noncomputable section

def largeWindow (n lo hi J : ℕ) (S : Finset (ℕ × ℕ)) : ℂ :=
  weightedWindow S J (fun j k => largeRow n lo hi j.1 j.2 (U n) (cutoff n) k)

def fullWindow (n lo hi J : ℕ) (S : Finset (ℕ × ℕ)) : ℂ :=
  weightedWindow S J (fun j k => ∑ a ∈ rowBox n lo hi j,
    pointWith (fun _ _ _ _ => True) n j.1 j.2 (U n) k a)

theorem fullWindow_split (n lo hi J : ℕ) (S : Finset (ℕ × ℕ)) :
    fullWindow n lo hi J S = rawWindow n lo hi J S + largeWindow n lo hi J S := by
  unfold fullWindow rawWindow largeWindow weightedWindow rawRow largeRow
  simp_rw [←sum_add_distrib,←mul_add]
  simp_rw [←sum_add_distrib,←mul_add]
  simp_rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  congr 1
  apply sum_congr rfl
  intro k hk
  congr 1
  apply sum_congr rfl
  intro a ha
  unfold signedPoint largePoint pointWith
  simp_rw [←sum_add_distrib]
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro f hf
  apply sum_congr rfl
  intro g hg
  apply sum_congr rfl
  intro d hd
  by_cases h : closeTags (cutoff n) d e f g
  · simp [h]
  · simp [h]

set_option maxHeartbeats 800000 in
theorem largeWindow_bound {n lo hi P Q₀ J : ℕ} (S : Finset (ℕ × ℕ))
    (hn : 8 ≤ n) (hP : 0 < P) (hQ₀ : 0 < Q₀) (hhi : hi ≤ n) (hJn : J ≤ n)
    (hG : 0 < cutoff n) (hbox : S ⊆ (Ico P (P+P)).product (Ico Q₀ (Q₀+Q₀)))
    (hmarks : ∀ j ∈ S, 1 < j.1 ∧ j.2.Prime ∧ U n < j.2 ∧ j.1.Coprime n ∧
      j.2.Coprime n ∧ j.1.Coprime j.2 ∧ j.1 ≤ n ∧ j.2 ≤ n)
    {D δ : ℝ} (hD : 1 ≤ D) (hδ : 0 ≤ δ)
    (hτ : ∀ t : ℕ,0 < t → (t.divisors.card:ℝ) ≤ D*(t:ℝ)^δ) :
    ‖largeWindow n lo hi J S‖ ≤ (16*D^5)*(n:ℝ)^(16*δ)*(J:ℝ)^2*L n*
      ((P:ℝ)*((n/P+1:ℕ):ℝ)/(cutoff n:ℝ)+(P:ℝ)*Q₀) := by
  let T := n/P+1
  let G := cutoff n
  let A := (16*D^5)*(n:ℝ)^(16*δ)
  let B := A*((T:ℝ)/((Q₀:ℝ)*G)+1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hQ₀R : (0:ℝ) < Q₀ := by exact_mod_cast hQ₀
  have hGR : (0:ℝ) < G := by exact_mod_cast hG
  have hjk (j : ℕ × ℕ) (hj : j ∈ S) (k : ℕ) (hk : k ∈ Ico 1 J) :
      ‖largeRow n lo hi j.1 j.2 (U n) G k‖ ≤ B := by
    obtain ⟨hp,hq,hqU,hpN,hqN,hpq,hpn,hqn⟩ := hmarks j hj
    obtain ⟨hp₁,hq₁⟩ := mem_product.mp (hbox hj)
    have hqR : (Q₀:ℝ) ≤ j.2 := by exact_mod_cast (mem_Ico.mp hq₁).1
    have hkn := (mem_Ico.mp hk).2.le.trans hJn
    apply (largeRow_bound hn hp hq hpN hqN hpq hqU hpn hqn hkn (mem_Ico.mp hk).1 hhi hG hP
      (mem_Ico.mp hp₁).1 hD hδ hτ).trans
    change A*((T:ℝ)/((j.2:ℝ)*G)+1) ≤ B
    exact mul_le_mul_of_nonneg_left
      (add_le_add (div_le_div_of_nonneg_left (show (0:ℝ) ≤ T by positivity)
        (mul_pos hQ₀R hGR) (mul_le_mul_of_nonneg_right hqR hGR.le)) le_rfl) hA
  have hcard : (S.card:ℝ) ≤ (P:ℝ)*Q₀ := by
    exact_mod_cast (card_le_card hbox).trans_eq (by simp [Nat.card_Ico])
  unfold largeWindow weightedWindow
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ S, L n*((J:ℝ)^2*B) := by
      apply sum_le_sum
      intro j hj
      have hqR : (0:ℝ) < j.2 := by exact_mod_cast (hmarks j hj).2.1.pos
      have hqnR : (j.2:ℝ) ≤ n := by exact_mod_cast (hmarks j hj).2.2.2.2.2.2.2
      have hlog : vonMangoldt j.2 ≤ L n :=
        (vonMangoldt_le_log.trans (Real.log_le_log hqR hqnR)).trans (by unfold L; linarith)
      rw [norm_mul,Complex.norm_of_nonneg vonMangoldt_nonneg]
      apply mul_le_mul hlog _ (norm_nonneg _) hL
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ k ∈ Ico 1 J, ((J-k:ℕ):ℝ)*B := by
          apply sum_le_sum
          intro k hk
          rw [norm_mul,Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (hjk j hj k hk) (by positivity)
        _ ≤ _ := by
          rw [←sum_mul]
          exact mul_le_mul_of_nonneg_right (triangle_le J) hB
    _ ≤ (P:ℝ)*Q₀*(L n*((J:ℝ)^2*B)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      dsimp only [A,B,T,G] at *
      field_simp

end
end B33LargeTagWindow

end
