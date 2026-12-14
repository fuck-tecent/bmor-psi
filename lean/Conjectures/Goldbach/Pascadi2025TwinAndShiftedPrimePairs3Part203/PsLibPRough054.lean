import Mathlib
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part005
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibWTwoFactorBridge
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.ExceptionalModuli
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPLow066

section PsLibPRough053Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Rough053
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of RoughKernel, RoughRankin, RoughTail.
section SourceRoughKernel

open Finset Filter Real Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Rough

noncomputable section

def tau (n : ℕ) : ℝ := n.divisors.card

theorem tau_nonneg (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

def scaleLog (H : ℕ) : ℝ := 1 + log H

theorem scaleLog_ge_one (H : ℕ) : 1 ≤ scaleLog H := by
  exact le_add_of_nonneg_right (Real.log_natCast_nonneg _)

theorem tauMoment (J H : ℕ) (hH : 1 ≤ H) :
    ∑ n ∈ Icc 1 H, tau n^J ≤ (H:ℝ)*(scaleLog H)^(2^J) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (ExceptionalModuli.sum_divisors_pow_div_le J H hH) (Nat.cast_nonneg H))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have h := mem_Icc.mp hn
  have hnpos : (0:ℝ) < n := Nat.cast_pos.mpr h.1
  rw [← mul_div_assoc,le_div_iff₀ hnpos]
  rw [mul_comm (tau n^J)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.2) (pow_nonneg (tau_nonneg n) J)

private def delta (a n : ℕ) : ℕ := n-a+(a-n)

private theorem delta_moment (a H J : ℕ) (hH : 1 ≤ H) (ha : a ≤ H) :
    ∑ n ∈ (Icc 1 H).filter (fun n => n ≠ a), tau (delta a n)^J ≤
      2*(H:ℝ)*scaleLog H^(2^J) := by
  let I := Icc 1 H
  let U := I.filter (fun n => n < a)
  let V := I.filter (fun n => a < n)
  have hsplit : I.filter (fun n => n ≠ a) = U ∪ V := by
    ext n
    simp only [U,V,mem_filter,mem_union]
    constructor
    · rintro ⟨hn,hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hn,h⟩
      · exact Or.inr ⟨hn,h⟩
    · rintro (⟨hn,h⟩ | ⟨hn,h⟩)
      · exact ⟨hn,h.ne⟩
      · exact ⟨hn,h.ne'⟩
  have hDis : Disjoint U V := by
    exact disjoint_left.mpr fun n hn hn' => Nat.lt_asymm (mem_filter.mp hn).2 (mem_filter.mp hn').2
  rw [hsplit,sum_union hDis]
  have hbound (S : Finset ℕ) (hS : S ⊆ I) (h : Set.InjOn (delta a) S)
      (ha' : ∀ n ∈ S, n ≠ a) :
      ∑ n ∈ S, tau (delta a n)^J ≤ H*scaleLog H^(2^J) := by
    rw [← sum_image (f := fun n => tau n^J) h]
    refine le_trans (sum_le_sum_of_subset_of_nonneg (t := I) ?_ (fun n _ _ => pow_nonneg (tau_nonneg n) _)) (tauMoment J H hH)
    intro d hd
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hd
    have hn' := mem_Icc.mp (hS hn)
    have hnA := ha' n hn
    exact mem_Icc.mpr ⟨by unfold delta; omega,by unfold delta; omega⟩
  have hu := hbound U (filter_subset _ _) (by
    intro n hn m hm he
    have hn' := (mem_filter.mp hn).2
    have hm' := (mem_filter.mp hm).2
    unfold delta at he
    omega) (fun n hn => (mem_filter.mp hn).2.ne)
  have hv := hbound V (filter_subset _ _) (by
    intro n hn m hm he
    have hn' := (mem_filter.mp hn).2
    have hm' := (mem_filter.mp hm).2
    unfold delta at he
    omega) (fun n hn => (mem_filter.mp hn).2.ne')
  linarith

def offDiagonal (a H : ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ (Icc 1 H).filter (fun n => n ≠ a)).filter
    (fun p => p.2 % p.1 = a % p.1)

theorem offDiagonal_card (a H : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 H) :
    ((offDiagonal a H S).card:ℝ) ≤ 2*(H:ℝ)*(∑ d ∈ S, (d:ℝ)⁻¹) := by
  have hf : offDiagonal a H S =
      S.biUnion (fun d => ({d} : Finset ℕ) ×ˢ ((Icc 1 H).filter (fun n => n ≠ a ∧ n % d = a % d))) := by
    ext ⟨d,n⟩
    simp only [offDiagonal,mem_filter,mem_product,mem_biUnion,mem_singleton]
    constructor
    · rintro ⟨⟨hd,hn,hne⟩,hm⟩
      exact ⟨d,hd,rfl,hn,hne,hm⟩
    · rintro ⟨v,hv,rfl,hn,hne,hm⟩
      exact ⟨⟨hv,hn,hne⟩,hm⟩
  rw [hf]
  have hc := Finset.card_biUnion_le (s := S) (t := fun d =>
    ({d} : Finset ℕ) ×ˢ (Icc 1 H).filter (fun n => n ≠ a ∧ n % d = a % d))
  simp only [card_product,card_singleton,one_mul] at hc
  calc
    _ ≤ ((∑ d ∈ S, ((Icc 1 H).filter (fun n => n ≠ a ∧ n % d = a % d)).card : ℕ):ℝ) :=
      Nat.cast_le.mpr hc
    _ ≤ ∑ d ∈ S, 2*(H:ℝ)*(d:ℝ)⁻¹ := by
      push_cast
      refine sum_le_sum fun d hd => ?_
      have hh := mem_Icc.mp (hS hd)
      have hdp : (0:ℝ) < d := Nat.cast_pos.mpr hh.1
      have hn := (card_le_card (show (Icc 1 H).filter (fun n => n ≠ a ∧ n % d = a % d) ⊆
          (Icc 1 H).filter (fun n => n % d = a % d) from fun n hn =>
        mem_filter.mpr ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2.2⟩)).trans
        (WeakChen17693.card_Icc_mod_eq_le H d (a % d))
      refine (Nat.cast_le.mpr hn).trans ?_
      push_cast
      have hdiv : ((H / d : ℕ):ℝ) ≤ H/(d:ℝ) :=
        (le_div_iff₀ hdp).mpr (by exact_mod_cast Nat.div_mul_le_self H d)
      have hone : 1 ≤ (H:ℝ)/(d:ℝ) :=
        (le_div_iff₀ hdp).mpr (by simpa only [one_mul] using (Nat.cast_le.mpr hh.2 : (d:ℝ) ≤ H))
      rw [← div_eq_mul_inv, mul_div_assoc]
      linarith
    _ = _ := (mul_sum ..).symm

private theorem kernel_pair_square (a H J B : ℕ) (S : Finset ℕ)
    (hH : 1 ≤ H) (ha : a ≤ H) :
    ∑ p ∈ offDiagonal a H S, (tau p.1^J * tau p.2^B)^2 ≤
      3*(H:ℝ)*scaleLog H^(max (2^(4*B)) (2^(4*J+2))) := by
  let I := (Icc 1 H).filter (fun n => n ≠ a)
  let D (n : ℕ) := S.filter (fun d => n % d = a % d)
  have he : offDiagonal a H S = ((I ×ˢ S).filter (fun p => p.1 % p.2 = a % p.2)).image Prod.swap := by
    ext p
    constructor
    · intro hp
      obtain ⟨⟨hd,hn⟩,hm⟩ := (mem_filter.mp hp).imp_left mem_product.mp
      exact mem_image.mpr ⟨(p.2,p.1),mem_filter.mpr ⟨mem_product.mpr ⟨hn,hd⟩,hm⟩,Prod.swap_prod_mk ..⟩
    · intro hp
      obtain ⟨x,hx,he⟩ := mem_image.mp hp
      obtain ⟨⟨hn,hd⟩,hm⟩ := (mem_filter.mp hx).imp_left mem_product.mp
      rw [← he]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hd,hn⟩,hm⟩
  rw [he,sum_image (fun _ _ _ _ hh => Prod.swap_injective hh),sum_filter,sum_product]
  simp only [Prod.fst_swap, Prod.snd_swap, ← sum_filter]
  change (∑ n ∈ I, ∑ d ∈ D n, (tau d^J*tau n^B)^2) ≤ _
  have hpoint (n : ℕ) (hn : n ∈ I) :
      ∑ d ∈ D n, (tau d^J*tau n^B)^2 ≤ tau n^(4*B)+tau (delta a n)^(4*J+2) := by
    have hna := (mem_filter.mp hn).2
    have hnΔ : delta a n ≠ 0 := by unfold delta; omega
    have hsub : D n ⊆ (delta a n).divisors := by
      intro d hd
      have hm : n ≡ a [MOD d] := (mem_filter.mp hd).2
      refine Nat.mem_divisors.mpr ⟨?_,hnΔ⟩
      rcases le_total n a with h | h
      · simpa [delta,Nat.sub_eq_zero_of_le h] using (Nat.modEq_iff_dvd' h).mp hm
      · simpa [delta,Nat.sub_eq_zero_of_le h] using (Nat.modEq_iff_dvd' h).mp hm.symm
    have hcard : ((D n).card:ℝ) ≤ tau (delta a n) := Nat.cast_le.mpr (card_le_card hsub)
    have hτ (m : ℕ) : 0 ≤ tau m := Nat.cast_nonneg _
    calc
      _ ≤ ∑ _d ∈ D n, (tau (delta a n)^J*tau n^B)^2 := by
        refine sum_le_sum fun d hd => ?_
        have hτ' : tau d ≤ tau (delta a n) := Nat.cast_le.mpr
          (ExceptionalModuli.divisors_card_le_of_dvd (Nat.mem_divisors.mp (hsub hd)).1 hnΔ)
        exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg (hτ _) _) (pow_nonneg (hτ _) _))
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hτ _) hτ' _) (pow_nonneg (hτ _) _)) _
      _ ≤ tau (delta a n)*(tau (delta a n)^J*tau n^B)^2 := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = (tau n^(2*B))*(tau (delta a n)^(2*J+1)) := by
        rw [mul_pow,← pow_mul,← pow_mul,show 2*B = B*2 by omega,
          show 2*J+1 = J*2+1 by omega,pow_succ]
        ring
      _ ≤ _ := by
        rw [show 4*B = (2*B)*2 by omega, show 4*J+2 = (2*J+1)*2 by omega,
          pow_mul (tau n) (2*B) 2,pow_mul (tau (delta a n)) (2*J+1) 2]
        nlinarith only [sq_nonneg (tau n^(2*B)-tau (delta a n)^(2*J+1)),
          sq_nonneg (tau n^(2*B)),sq_nonneg (tau (delta a n)^(2*J+1))]
  have ht := delta_moment a H (4*J+2) hH ha
  have hh : (∑ n ∈ I, tau n^(4*B)) ≤ (H:ℝ)*scaleLog H^(2^(4*B)) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun n _ _ => pow_nonneg (tau_nonneg n) _)).trans
      (tauMoment (4*B) H hH)
  have hL := scaleLog_ge_one H
  calc
    _ ≤ ∑ n ∈ I, (tau n^(4*B)+tau (delta a n)^(4*J+2)) := sum_le_sum hpoint
    _ ≤ (H:ℝ)*scaleLog H^(2^(4*B))+2*(H:ℝ)*scaleLog H^(2^(4*J+2)) := by
      rw [sum_add_distrib]
      exact add_le_add hh ht
    _ ≤ _ := by
      have h₁ := pow_le_pow_right₀ hL (le_max_left (2^(4*B)) (2^(4*J+2)))
      have h₂ := pow_le_pow_right₀ hL (le_max_right (2^(4*B)) (2^(4*J+2)))
      nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg H),
        mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg H)]

private theorem power_payment {L m : ℝ} {D j S : ℕ}
    (hL : 1 ≤ L) (hm : m ≤ 1/L^D) (hD : j + S ≤ D) :
    L^j*m ≤ 1/L^S := by
  have hL0 := zero_lt_one.trans_le hL
  apply (le_div_iff₀ (pow_pos hL0 _)).mpr
  calc
    _ = L^(j+S)*m := by rw [pow_add]; ring
    _ ≤ L^(j+S)*(1/L^D) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ L^D*(1/L^D) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hD) (by positivity)
    _ = 1 := by field_simp

private theorem finite_off_le (a H J B C A D : ℕ) (S : Finset ℕ)
    (hH : 1 ≤ H) (ha : a ≤ H) (hS : S ⊆ Icc 1 H)
    (hm : ∑ d ∈ S, (d:ℝ)⁻¹ ≤ 1/scaleLog H^D)
    (hD : 2*C+max (2^(4*B)) (2^(4*J+2))+2*(A+1) ≤ D) :
    ∑ p ∈ offDiagonal a H S, (scaleLog H^C * (tau p.1^J*tau p.2^B)) ≤
      3*(H:ℝ)/scaleLog H^(A+1) := by
  let T := offDiagonal a H S
  let f (p : ℕ×ℕ) := tau p.1^J*tau p.2^B
  let L := scaleLog H
  let m := ∑ d ∈ S, (d:ℝ)⁻¹
  let b := max (2^(4*B)) (2^(4*J+2))
  have hL := scaleLog_ge_one H
  have hLp := zero_lt_one.trans_le hL
  have hm₀ : 0 ≤ m := sum_nonneg fun _ _ => by positivity
  have hf (p : ℕ×ℕ) : 0 ≤ f p :=
    mul_nonneg (pow_nonneg (tau_nonneg _) _) (pow_nonneg (tau_nonneg _) _)
  have hsquare : (∑ p ∈ T, f p)^2 ≤ (T.card:ℝ)*∑ p ∈ T, (f p)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) f
  have hnorm : (∑ p ∈ T, (f p)^2) ≤ 3*(H:ℝ)*L^b := kernel_pair_square a H J B S hH ha
  have hcard : (T.card:ℝ) ≤ 2*(H:ℝ)*m := offDiagonal_card a H S hS
  rw [← mul_sum]
  apply (sq_le_sq₀ (mul_nonneg (pow_nonneg hLp.le _) (sum_nonneg fun p _ => hf p))
    (by positivity)).mp
  rw [mul_pow,← pow_mul]
  calc
    _ ≤ L^(C*2)*((2*(H:ℝ)*m)*(3*(H:ℝ)*L^b)) := by
      refine mul_le_mul_of_nonneg_left (hsquare.trans ?_) (by positivity)
      exact mul_le_mul hcard hnorm (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = 6*(H:ℝ)^2*(L^(2*C+b)*m) := by rw [pow_add,show 2*C = C*2 by omega]; ring
    _ ≤ 6*(H:ℝ)^2*(1/L^(2*(A+1))) :=
      mul_le_mul_of_nonneg_left (power_payment hL hm hD) (by positivity)
    _ ≤ (3*(H:ℝ)/L^(A+1))^2 := by
      rw [show 2*(A+1) = (A+1)*2 by omega,pow_mul,div_pow,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (H:ℝ)])
        (sq_nonneg (L^(A+1)))

private theorem finite_center_le (H J B C A D : ℕ) (S : Finset ℕ)
    (hH : 1 ≤ H) (hS : S ⊆ Icc 1 H)
    (hm : ∑ d ∈ S, (d:ℝ)⁻¹ ≤ 1/scaleLog H^D)
    (hD : 2*(C+2^B+1)+2^(2*J)+2*(A+1) ≤ D) :
    (∑ n ∈ Icc 1 H, scaleLog H^C*tau n^B) *
      (∑ d ∈ S, tau d^J/(d.totient:ℝ)) ≤ 2*(H:ℝ)/scaleLog H^(A+1) := by
  let L := scaleLog H
  let m := ∑ d ∈ S, (d:ℝ)⁻¹
  let g (d : ℕ) : ℝ := tau d^J/(d:ℝ)
  have hL := scaleLog_ge_one H
  have hLp := zero_lt_one.trans_le hL
  have hM : (∑ n ∈ Icc 1 H, L^C*tau n^B) ≤ (H:ℝ)*L^(C+2^B) := by
    rw [← mul_sum,pow_add]
    exact (mul_le_mul_of_nonneg_left (tauMoment B H hH) (by positivity)).trans_eq (by ring)
  have hG : (∑ d ∈ S, tau d^J/(d.totient:ℝ)) ≤ 2*L*(∑ d ∈ S, g d) := by
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    have hd' := mem_Icc.mp (hS hd)
    have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr hd'.1
    have h := ExceptionalModuli.div_totient_le_two_mul_one_add_log d hd'.1
    have hle := Real.log_le_log hd0 (Nat.cast_le.mpr hd'.2)
    have h' : (d:ℝ)/(d.totient:ℝ) ≤ 2*L := h.trans (by dsimp [L,scaleLog]; linarith)
    calc
      _ = g d * ((d:ℝ)/(d.totient:ℝ)) := by dsimp [g]; field_simp
      _ ≤ g d * (2*L) := mul_le_mul_of_nonneg_left h'
        (div_nonneg (pow_nonneg (tau_nonneg _) _) hd0.le)
      _ = _ := mul_comm _ _
  have hG₀ : 0 ≤ ∑ d ∈ S, g d := sum_nonneg fun d _ =>
    div_nonneg (pow_nonneg (tau_nonneg d) _) (Nat.cast_nonneg d)
  have hSqr : (∑ d ∈ S, g d)^2 ≤ m*L^(2^(2*J)) := by
    have hs := sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (f := fun d : ℕ => (d:ℝ)⁻¹) (g := fun d : ℕ => tau d^(2*J)/(d:ℝ))
      (r := g) (fun d _ => by positivity)
      (fun d _ => div_nonneg (pow_nonneg (tau_nonneg d) _) (Nat.cast_nonneg d))
      (fun d hd => by
        have hd0 : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (mem_Icc.mp (hS hd)).1)
        dsimp [g]
        rw [div_pow,← pow_mul,show 2*J = J*2 by omega]
        field_simp
        exact le_rfl)
    refine hs.trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => by positivity))
    refine (sum_le_sum_of_subset_of_nonneg hS (fun d _ _ =>
      div_nonneg (pow_nonneg (tau_nonneg d) _) (Nat.cast_nonneg d))).trans ?_
    exact ExceptionalModuli.sum_divisors_pow_div_le _ H hH
  have hB : (H:ℝ)*L^(C+2^B)*(2*L*(∑ d ∈ S, g d)) ≤ 2*(H:ℝ)/L^(A+1) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have hEq : (↑H * L^(C+2^B)*(2*L*(∑ d ∈ S, g d)))^2 =
        4*(H:ℝ)^2*L^(2*(C+2^B+1))*(∑ d ∈ S, g d)^2 := by
      rw [show 2*(C+2^B+1) = (C+2^B)*2+2 by omega,
        pow_add L ((C+2^B)*2) 2,pow_mul L (C+2^B) 2]
      ring
    rw [hEq]
    calc
      _ ≤ 4*(H:ℝ)^2*L^(2*(C+2^B+1))*(m*L^(2^(2*J))) :=
        mul_le_mul_of_nonneg_left hSqr (by positivity)
      _ = 4*(H:ℝ)^2*(L^(2*(C+2^B+1)+2^(2*J))*m) := by rw [pow_add]; ring
      _ ≤ 4*(H:ℝ)^2*(1/L^(2*(A+1))) :=
        mul_le_mul_of_nonneg_left (power_payment hL hm hD) (by positivity)
      _ = _ := by rw [show 2*(A+1) = (A+1)*2 by omega,pow_mul,div_pow]; ring
  exact (mul_le_mul hM hG (sum_nonneg fun d _ => div_nonneg (pow_nonneg (tau_nonneg d) _) (by positivity))
    (by positivity)).trans hB

def reciprocalBudget (J B C A : ℕ) : ℕ :=
  max (2*C+max (2^(4*B)) (2^(4*J+2))) (2*(C+2^B+1)+2^(2*J))+2*(A+1)

theorem finite_centered_kernel (a H J B C A : ℕ) (S : Finset ℕ)
    (hH : 1 ≤ H) (ha : a ≤ H) (hL : 6 ≤ scaleLog H)
    (hS : S ⊆ Icc 1 H)
    (hm : ∑ d ∈ S, (d:ℝ)⁻¹ ≤ 1/scaleLog H^(reciprocalBudget J B C A))
    (hspecial : (scaleLog H^C*tau a^B)*(∑ d ∈ S, tau d^J) ≤
      (H:ℝ)/scaleLog H^(A+1))
    (c w : ℕ → ℝ)
    (hc : ∀ d ∈ S, |c d| ≤ tau d^J)
    (hw : ∀ n ∈ Icc 1 H, |w n| ≤ scaleLog H^C*tau n^B) :
    ∑ d ∈ S, |c d| * |∑ n ∈ Icc 1 H, w n*hbKernel a d n| ≤
      (H:ℝ)/(log H)^A := by
  let I := Icc 1 H
  let L := scaleLog H
  let W (n : ℕ) := L^C*tau n^B
  let Z (d n : ℕ) : ℝ := if n % d = a % d then 1 else 0
  have hL0 : (0:ℝ) < L := zero_lt_one.trans_le (scaleLog_ge_one H)
  have hW (n : ℕ) : 0 ≤ W n := mul_nonneg (pow_nonneg hL0.le _) (pow_nonneg (tau_nonneg _) _)
  have hpoint (d : ℕ) (hd : d ∈ S) :
      |c d| * |∑ n ∈ I, w n*hbKernel a d n| ≤
        (∑ n ∈ I, tau d^J* (W n*Z d n)) +
        (∑ n ∈ I, W n)*(tau d^J/(d.totient:ℝ)) := by
    have hc₀ := pow_nonneg (tau_nonneg d) J
    have ha (n : ℕ) (hn : n ∈ I) :
        |w n*hbKernel a d n| ≤ W n * (Z d n + (d.totient:ℝ)⁻¹) := by
      rw [abs_mul,hbKernel]
      refine mul_le_mul (hw n hn) ?_ (abs_nonneg _) (hW _)
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (show 0 ≤ Z d n by unfold Z; split <;> norm_num)]
      apply add_le_add_right
      split
      · rw [abs_of_nonneg (by positivity)]
      · rw [abs_zero]
        positivity
    calc
      _ ≤ tau d^J * ∑ n ∈ I, W n*(Z d n+(d.totient:ℝ)⁻¹) :=
        mul_le_mul (hc d hd) ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ha))
          (abs_nonneg _) hc₀
      _ = _ := by simp only [mul_add,sum_add_distrib,mul_sum,← sum_mul,div_eq_mul_inv]; ring
  have hsplit : (∑ d ∈ S, ∑ n ∈ I, tau d^J*(W n*Z d n)) ≤
      (∑ p ∈ offDiagonal a H S, L^C*(tau p.1^J*tau p.2^B)) +
      W a*(∑ d ∈ S, tau d^J) := by
    have he (d n : ℕ) :
        tau d^J*(W n*Z d n) =
          (if n ≠ a ∧ n % d = a % d then L^C*(tau d^J*tau n^B) else 0) +
          (if n = a then W a*tau d^J else 0) := by
      by_cases hn : n = a
      · subst n
        simp [Z]
        ring
      · by_cases hm : n % d = a % d
        · simp [hn,hm,W,Z]
          ring
        · simp [hn,hm,Z]
    simp_rw [he,sum_add_distrib]
    refine add_le_add ?_ ?_
    · unfold offDiagonal
      rw [← filter_product_right]
      simp only [sum_filter,Finset.sum_product]
      apply le_of_eq
      apply sum_congr rfl
      intro d _
      refine sum_congr rfl fun n _ => ?_
      by_cases h : n = a <;> by_cases h' : n % d = a % d <;> simp [h,h']
    · rw [mul_sum]
      refine sum_le_sum fun d _ => ?_
      rw [← sum_filter]
      have hsub : I.filter (fun n => n = a) ⊆ {a} := by
        intro n hn
        exact mem_singleton.mpr (mem_filter.mp hn).2
      exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
        mul_nonneg (hW _) (pow_nonneg (tau_nonneg _) _))).trans_eq (sum_singleton ..)
  have hOff := finite_off_le a H J B C A _ S hH ha hS hm
    (Nat.add_le_add_right (le_max_left _ _) _)
  have hCenter := finite_center_le H J B C A _ S hH hS hm
    (Nat.add_le_add_right (le_max_right _ _) _)
  have hAs : (3*(H:ℝ)/L^(A+1)) + H/L^(A+1) + (2*(H:ℝ)/L^(A+1)) ≤ H/(log H)^A := by
    calc
      _ = (H:ℝ)/(L^A)*(6/L) := by rw [pow_succ]; field_simp; ring
      _ ≤ (H:ℝ)/(L^A) := mul_le_of_le_one_right (by positivity)
        ((div_le_iff₀ hL0).mpr (by simpa only [one_mul] using hL))
      _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (pow_pos (show 0 < log H by dsimp [L,scaleLog] at hL; linarith) _)
        (pow_le_pow_left₀ (Real.log_natCast_nonneg _) (by dsimp [L,scaleLog]; linarith) _)
  calc
    _ ≤ ∑ d ∈ S, ((∑ n ∈ I, tau d^J * (W n*Z d n)) +
        (∑ n ∈ I, W n)*(tau d^J/(d.totient:ℝ))) := sum_le_sum hpoint
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      exact ((add_le_add hsplit hCenter).trans
        (add_le_add (add_le_add hOff hspecial) le_rfl)).trans hAs

end
end Pascal.Rough

end SourceRoughKernel

section SourceRoughRankin

/-
SPDX-License-Identifier: Apache-2.0
From Goldbach-Proofs contributors, the B33SmoothRankin section of
Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared14.
The section is isolated and moved to Pascal.Rough.
-/

namespace Pascal.Rough
open Finset Real
open scoped Classical
noncomputable section

private def rankinWeight (β : ℝ) (d : ℕ) : ℝ := (d : ℝ)^(-1+β)

private theorem prime_rankin_small {p : ℕ} (hp : p.Prime) {β : ℝ} (hβ : β ≤ 1/2) :
    rankinWeight β p ≤ 3/4 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hs : 4/3 ≤ Real.sqrt (p : ℝ) := by
    nlinarith [Real.sq_sqrt hp0, Real.sqrt_nonneg (p : ℝ)]
  calc
    _ ≤ (p : ℝ)^(-(1/2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (Real.sqrt (p : ℝ))⁻¹ := by rw [Real.rpow_neg hp0, ← Real.sqrt_eq_rpow]
    _ ≤ _ := (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)

private theorem prime_rankin_pow (β : ℝ) (p j : ℕ) :
    rankinWeight β (p^j) = (rankinWeight β p)^j := by
  unfold rankinWeight
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg p),mul_comm,
    Real.rpow_mul_natCast (Nat.cast_nonneg p)]

theorem rankin_support_euler {β : ℝ} (hβ : β ≤ 1/2) (S T : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hT : ∀ d ∈ T, d ∈ Nat.factoredNumbers S) :
    (∑ d ∈ T, (d : ℝ)^(-1+β)) ≤
      Real.exp (4 * ∑ p ∈ S, (p : ℝ)^(-1+β)) := by
  let f := rankinWeight β
  have hf (d : ℕ) : 0 ≤ f d := Real.rpow_nonneg (Nat.cast_nonneg d) _
  have hf1 : f 1 = 1 := by simp [f,rankinWeight]
  have hmul {a b : ℕ} (_ : a.Coprime b) : f (a*b) = f a * f b := by
    dsimp [f,rankinWeight]
    rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
  have hgeom {p : ℕ} (hp : p.Prime) : Summable (fun j : ℕ => ‖f (p^j)‖) := by
    have hlt : f p < 1 := (prime_rankin_small hp hβ).trans_lt (by norm_num)
    simpa only [f,Real.norm_eq_abs,prime_rankin_pow,abs_of_nonneg (pow_nonneg (hf p) _)] using
      summable_geometric_of_lt_one (hf p) hlt
  obtain ⟨_,hprod⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hf1 (fun h => hmul h) (fun hp => hgeom hp) S
  have hpure : S.filter Nat.Prime = S := filter_eq_self.mpr hS
  calc
    (∑ d ∈ T, f d) =
        ∑ d ∈ T.subtype (fun d => d ∈ Nat.factoredNumbers S), f d :=
      (sum_subtype_of_mem f hT).symm
    _ ≤ ∑' d : Nat.factoredNumbers S, f d := hprod.summable.sum_le_tsum _ (fun d _ => hf d)
    _ = ∏ p ∈ S, ∑' j : ℕ, f (p^j) := by rw [hprod.tsum_eq,hpure]
    _ ≤ ∏ p ∈ S, Real.exp (4 * f p) := by
      refine prod_le_prod₀ (fun p _ => tsum_nonneg fun j => hf (p^j)) fun p hp => ?_
      have hu := prime_rankin_small (hS p hp) hβ
      have hlt : f p < 1 := hu.trans_lt (by norm_num)
      simp only [f,prime_rankin_pow]
      rw [tsum_geometric_of_lt_one (hf p) hlt]
      calc
        (1 - f p)⁻¹ ≤ 1+4*f p := (inv_le_iff_one_le_mul₀ (sub_pos.mpr hlt)).mpr
          (by nlinarith [mul_nonneg (hf p) (show 0 ≤ 3-4*f p by linarith)])
        _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (4*f p)
    _ = _ := by rw [← Real.exp_sum, mul_sum]; rfl

def generatorPrimes (D : ℕ) : Finset ℕ := (Icc 2 D).filter Nat.Prime

def smoothTail (U N D : ℕ) : ℝ :=
  ∑ s ∈ (Ioc U N).filter (fun s => s ∈ Nat.factoredNumbers (generatorPrimes D)), 1/(s : ℝ)

theorem generator_mass (D : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (hcut : β*Real.log D ≤ 1) :
    (∑ p ∈ generatorPrimes D, (p : ℝ)^(-1+β)) ≤
      Real.exp 1*(1+Real.log D) := by
  have hpoint (p : ℕ) (hp : p ∈ generatorPrimes D) :
      (p : ℝ)^(-1+β) ≤ Real.exp 1/(p : ℝ) := by
    obtain ⟨hpD,hprime⟩ := mem_filter.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hpD' : (p : ℝ) ≤ D := by exact_mod_cast (mem_Icc.mp hpD).2
    have hl := Real.log_le_log hp0 hpD'
    have hexp : Real.exp (Real.log p*β) ≤ Real.exp 1 := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hl hβ]
    rw [Real.rpow_add hp0,Real.rpow_neg_one,Real.rpow_def_of_pos hp0]
    simpa only [div_eq_mul_inv,mul_comm] using
      mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hp0.le)
  calc
    _ ≤ ∑ p ∈ generatorPrimes D, Real.exp 1/(p : ℝ) := sum_le_sum hpoint
    _ ≤ ∑ p ∈ Icc 1 D, Real.exp 1/(p : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro p hp
      have hh := mem_Icc.mp (mem_filter.mp hp).1
      exact mem_Icc.mpr ⟨by omega,hh.2⟩
    _ = Real.exp 1*(harmonic D : ℝ) := by
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
        div_eq_mul_inv,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log D) (Real.exp_pos 1).le

theorem finite_smooth_rankin (U N D : ℕ) (hU : 0 < U) {β : ℝ}
    (hβ : 0 ≤ β) (hβhalf : β ≤ 1/2) :
    smoothTail U N D ≤ (U : ℝ)^(-β)*
      Real.exp (4*∑ p ∈ generatorPrimes D,(p : ℝ)^(-1+β)) := by
  let T := (Ioc U N).filter (fun s => s ∈ Nat.factoredNumbers (generatorPrimes D))
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hU
  have hmass := rankin_support_euler hβhalf (generatorPrimes D) T
    (fun p hp => (mem_filter.mp hp).2) (fun s hs => (mem_filter.mp hs).2)
  calc
    _ ≤ (U : ℝ)^(-β)*(∑ s ∈ T,(s : ℝ)^(-1+β)) := by
      rw [mul_sum]
      apply sum_le_sum
      intro s hs
      have hUs : (U : ℝ) ≤ s := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hs).1).1.le
      have hs0 : (0 : ℝ) < s := hU0.trans_le hUs
      have hpay : 1 ≤ (U : ℝ)^(-β)*(s : ℝ)^β := by
        rw [Real.rpow_neg hU0.le,←div_eq_inv_mul,
          le_div_iff₀ (Real.rpow_pos_of_pos hU0 _),one_mul]
        exact Real.rpow_le_rpow hU0.le hUs hβ
      calc
        _ ≤ (1/(s : ℝ))*((U : ℝ)^(-β)*(s : ℝ)^β) :=
          le_mul_of_one_le_right (by positivity) hpay
        _ = _ := by rw [Real.rpow_add hs0,Real.rpow_neg_one]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (Real.rpow_nonneg hU0.le _)

theorem smooth_tail_bound (U N D : ℕ) (hU : 0 < U) (hD : 2 ≤ Real.log D) :
    smoothTail U N D ≤
      Real.exp (-Real.log U/Real.log D+4*Real.exp 1*(1+Real.log D)) := by
  have hlog : 0 < Real.log (D : ℝ) := by linarith
  let β : ℝ := 1/Real.log D
  have hβ0 : 0 ≤ β := by dsimp [β]; positivity
  have hβhalf : β ≤ 1/2 := by
    dsimp [β]
    apply (div_le_iff₀ hlog).mpr
    linarith
  have hβcut : β*Real.log D ≤ 1 := by dsimp [β]; rw [div_mul_cancel₀ _ hlog.ne']
  have hm := generator_mass D hβ0 hβcut
  calc
    _ ≤ (U : ℝ)^(-β)*Real.exp (4*∑ p ∈ generatorPrimes D,(p : ℝ)^(-1+β)) :=
      finite_smooth_rankin U N D hU hβ0 hβhalf
    _ ≤ (U : ℝ)^(-β)*Real.exp (4*(Real.exp 1*(1+Real.log D))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm (by norm_num))
    _ = _ := by
      rw [Real.rpow_def_of_pos (by exact_mod_cast hU : (0 : ℝ) < U),←Real.exp_add]
      congr 1
      dsimp [β]
      ring

end
end Pascal.Rough

end SourceRoughRankin

section SourceRoughTail

open Finset Filter Real
open scoped Classical

namespace Pascal.Rough

noncomputable section

def modulusCap (H : ℕ) : ℕ := ⌊(H:ℝ)^(63/100:ℝ)⌋₊

def badDivisor (H Z : ℕ) (δ : ℝ) (v : ℕ) : Prop :=
  ⌊(H:ℝ)^δ⌋₊ < v ∧ v ∈ Nat.factoredNumbers (generatorPrimes Z)

def badModuli (H Z : ℕ) (δ : ℝ) : Finset ℕ :=
  (Icc 1 (modulusCap H)).filter (fun d => ∃ v, v ∣ d ∧ badDivisor H Z δ v)

theorem modulusCap_le {H : ℕ} (hH : 1 ≤ H) : modulusCap H ≤ H := by
  apply Nat.floor_le_of_le
  have h : (1:ℝ) ≤ H := by exact_mod_cast hH
  exact (Real.rpow_le_rpow_of_exponent_le h (by norm_num : (63:ℝ)/100 ≤ 1)).trans_eq (Real.rpow_one _)

private theorem smoothTail_mono {U B Z D : ℕ} (hZD : Z ≤ D) :
    smoothTail U B Z ≤ smoothTail U B D := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro s hs
  obtain ⟨hsI,hsZ⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨hsI,Nat.mem_factoredNumbers'.mpr ?_⟩
  intro p hp hd
  have h := Nat.mem_factoredNumbers'.mp hsZ p hp hd
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp h).1).1,
    (mem_Icc.mp (mem_filter.mp h).1).2.trans hZD⟩,hp⟩

theorem eventually_smoothTail (A K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ Z B : ℕ,
      (Z:ℝ) ≤ (log H)^K →
      smoothTail ⌊(H:ℝ)^δ⌋₊ B Z ≤ (log H)^(-(A:ℝ)) := by
  let J : ℝ := K+1
  have hJ : 0 < J := by dsimp [J]; positivity
  let poly (v : ℝ) := J*v*(4*Real.exp 1*(1+J*v)+(A:ℝ)*v)
  have hp : poly =o[atTop] Real.exp := by
    apply (((Real.isLittleO_pow_exp_atTop (n := 1)).const_mul_left (4*Real.exp 1*J)).add
      ((Real.isLittleO_pow_exp_atTop (n := 2)).const_mul_left (J*(4*Real.exp 1*J+A)))).congr_left
    intro v
    dsimp [poly]
    ring
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll := Real.tendsto_log_atTop.comp hl
  have hh := (tendsto_rpow_atTop (show 0 < δ/2 by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hl.eventually_ge_atTop (Real.exp 2+1),
    hll.eventually_ge_atTop 1, hll.eventually (hp.bound (half_pos hδ)),
    hh.eventually_ge_atTop (2:ℝ)] with H hH hlarge hl₂ hbudget hhalf
  intro Z B hZ
  let L := log (H:ℝ)
  let D : ℕ := ⌊L^(K+1)⌋₊
  let U : ℕ := ⌊(H:ℝ)^δ⌋₊
  change Real.exp 2 + 1 ≤ L at hlarge
  change 1 ≤ log L at hl₂
  change ‖poly (log L)‖ ≤ δ/2*‖Real.exp (log L)‖ at hbudget
  change 2 ≤ (H:ℝ)^(δ/2) at hhalf
  have hx : (1:ℝ) < H := by exact_mod_cast (show 1 < H by omega)
  have hx0 : (0:ℝ) < H := zero_lt_one.trans hx
  have hL : 1 ≤ L := by
    have he := Real.one_le_exp (show (0:ℝ) ≤ 2 by norm_num)
    linarith
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hLpow : L ≤ L^(K+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ K+1 by omega)
  have hDlower : Real.exp 2 ≤ D := by
    have h := Nat.lt_floor_add_one (L^(K+1))
    change L^(K+1) < (D:ℝ)+1 at h
    linarith
  have hD0 : (0:ℝ) < D := (Real.exp_pos _).trans_le hDlower
  have hDlo : 2 ≤ log (D:ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hDlower
  have hDhi : log (D:ℝ) ≤ J*log L := by
    have ht := Real.log_le_log hD0 (Nat.floor_le (by positivity : 0 ≤ L^(K+1)))
    rw [Real.log_pow] at ht
    simpa [J,Nat.cast_add] using ht
  have hZD : Z ≤ D := Nat.le_floor (hZ.trans (pow_le_pow_right₀ hL (Nat.le_succ K)))
  have hUlo : (H:ℝ)^(δ/2) ≤ U := by
    have h := Nat.lt_floor_add_one ((H:ℝ)^δ)
    change (H:ℝ)^δ < (U:ℝ)+1 at h
    have he : (H:ℝ)^δ = ((H:ℝ)^(δ/2))^2 := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hx0.le]
      congr 1
      norm_num
    rw [he] at h
    nlinarith [sq_nonneg ((H:ℝ)^(δ/2)-1)]
  have hU0 : (0:ℝ) < U := (zero_lt_two.trans_le hhalf).trans_le hUlo
  have hlogU : δ/2*L ≤ log (U:ℝ) := by
    have he := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hUlo
    rw [Real.log_rpow hx0] at he
    linarith
  have hpoly : poly (log L) ≤ δ/2*L := by
    have h := le_abs_self (poly (log L))
    refine h.trans ?_
    simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _), Real.exp_log hLp,abs_of_pos hLp] using hbudget
  have hv : 0 ≤ log L := (show 1 ≤ log L from hl₂).trans' zero_le_one
  have hterm : log (D:ℝ)*(4*Real.exp 1*(1+log D)+(A:ℝ)*log L) ≤ log U := by
    refine le_trans ?_ (hpoly.trans hlogU)
    dsimp [poly]
    refine mul_le_mul hDhi ?_ ?_ (mul_nonneg hJ.le hv)
    · nlinarith [Real.exp_pos (1:ℝ)]
    · exact add_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by positivity) hv)
  have hquot : 4*Real.exp 1*(1+log D)+(A:ℝ)*log L ≤ log U/log D :=
    (le_div_iff₀ (by linarith : (0:ℝ) < log D)).mpr (by simpa only [mul_comm] using hterm)
  refine (smoothTail_mono hZD).trans ((smooth_tail_bound U B D (by exact_mod_cast hU0) hDlo).trans ?_)
  rw [Real.rpow_def_of_pos hLp]
  apply Real.exp_le_exp.mpr
  rw [neg_div]
  linarith

private theorem sum_reciprocal_multiples {H v : ℕ} (hH : 1 ≤ H) (hv : 0 < v) :
    ∑ d ∈ (Icc 1 H).filter (fun d => v ∣ d), 1/(d:ℝ) ≤ (1+log H)/(v:ℝ) := by
  have hsub : (Icc 1 H).filter (fun d => v ∣ d) ⊆ (Icc 1 H).image (fun k => v*k) := by
    intro d hd
    obtain ⟨hd,hvd⟩ := mem_filter.mp hd
    obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
    refine mem_image.mpr ⟨d/v,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd₁ hvd) hv,
      (Nat.div_le_self _ _).trans hd₂⟩,Nat.mul_div_cancel' hvd⟩
  calc
    _ ≤ ∑ d ∈ (Icc 1 H).image (fun k => v*k), 1/(d:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (∑ k ∈ Icc 1 H, 1/(k:ℝ))/(v:ℝ) := by
      rw [sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hv he), sum_div]
      refine sum_congr rfl fun k _ => ?_
      push_cast
      rw [div_mul_eq_div_div]
      simp only [div_eq_mul_inv]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (ExceptionalModuli.sum_inv_nat_le_one_add_log H hH) (Nat.cast_nonneg _)

theorem sum_bad_reciprocal {H Z : ℕ} {δ : ℝ} (hH : 1 ≤ H) :
    ∑ d ∈ badModuli H Z δ, 1/(d:ℝ) ≤
      (1+log H)*smoothTail ⌊(H:ℝ)^δ⌋₊ H Z := by
  let T := (Ioc ⌊(H:ℝ)^δ⌋₊ H).filter (fun s => s ∈ Nat.factoredNumbers (generatorPrimes Z))
  let D (v : ℕ) := (Icc 1 H).filter (fun d => v ∣ d)
  have hsub : badModuli H Z δ ⊆ T.biUnion D := by
    intro d hd
    obtain ⟨hd, v, hvd, hv₁, hv₂⟩ := mem_filter.mp hd
    obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
    have hdH := hd₂.trans (modulusCap_le hH)
    exact mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hv₁,(Nat.le_of_dvd hd₁ hvd).trans hdH⟩,hv₂⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hd₁,hdH⟩,hvd⟩⟩
  change _ ≤ (1+log H)*∑ s ∈ T, 1/(s:ℝ)
  calc
    _ ≤ ∑ d ∈ T.biUnion D, 1/(d:ℝ) := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ v ∈ T, ∑ d ∈ D v, 1/(d:ℝ) :=
      WeakChen17693.sum_biUnion_le_sum_of_nonneg _ _ _ (fun _ => by positivity)
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun v hv => ?_
      exact (sum_reciprocal_multiples hH ((Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hv).1).1)).trans_eq
        (by rw [div_eq_mul_inv,one_div])

end
end Pascal.Rough

end SourceRoughTail

end PsLibPRough053Scope

section PsLibPRough054Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Rough054
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of RoughFinish, RoughSplit, RoughTuples, RoughRows, RoughLayout, RoughDyadic, RoughFactorable.
section SourceRoughFinish

open Finset Filter Real Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Rough

theorem eventually_bad_modulus_saving (a J B C A K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℕ, (Z:ℝ) ≤ (log H)^K →
      ∀ S : Finset ℕ, S ⊆ badModuli H Z δ →
      ∀ c w : ℕ → ℝ,
      (∀ d ∈ S, |c d| ≤ tau d^J) →
      (∀ n ∈ Icc 1 H, |w n| ≤ scaleLog H^C*tau n^B) →
      ∑ d ∈ S, |c d| * |∑ n ∈ Icc 1 H, w n * hbKernel a d n| ≤
        (H:ℝ)/(log H)^A := by
  let D := reciprocalBudget J B C A
  let E := A+1+C+2^J
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ H : ℕ in atTop, tau a^B * scaleLog H^E ≤ (H:ℝ)^(37/100:ℝ) := by
    have hb := ((isLittleO_log_rpow_rpow_atTop (E:ℝ) (by norm_num : (0:ℝ) < 37/100)).const_mul_left
      (tau a^B*2^E)).eventuallyLE
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hb,hl.eventually_ge_atTop 1] with H hh hH
    change 1 ≤ log (H:ℝ) at hH
    have hlog : 0 ≤ log (H:ℝ) := zero_le_one.trans hH
    have hconst : 0 ≤ tau a^B*(2:ℝ)^E := mul_nonneg (pow_nonneg (tau_nonneg _) _) (by positivity)
    have hh' : tau a^B*2^E*log (H:ℝ)^E ≤ (H:ℝ)^(37/100:ℝ) := by
      simpa only [Real.rpow_natCast,Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hconst (pow_nonneg hlog _)),
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg H) _)] using hh
    calc
      _ ≤ tau a^B*(2*log (H:ℝ))^E := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (scaleLog_ge_one H))
          (by dsimp [scaleLog]; linarith) _) (pow_nonneg (tau_nonneg _) _)
      _ ≤ _ := by rw [mul_pow,← mul_assoc]; exact hh'
  filter_upwards [eventually_smoothTail (2*(D+1)) K hδ,eventually_ge_atTop (max a 1),
    hsmall,hl.eventually_ge_atTop 5] with H ht hH hsmall hlog
  change 5 ≤ log (H:ℝ) at hlog
  intro Z hZ S hS c w hc hw
  have hH1 := (le_max_right a 1).trans hH
  have ha := (le_max_left a 1).trans hH
  have hcap : S ⊆ Icc 1 (modulusCap H) := hS.trans (filter_subset _ _)
  have hS' : S ⊆ Icc 1 H := hcap.trans (Icc_subset_Icc_right (modulusCap_le hH1))
  have hL : 6 ≤ scaleLog H := by dsimp [scaleLog]; linarith
  have hL0 : 0 < scaleLog H := by linarith
  have hlog0 : 0 < log (H:ℝ) := by linarith
  have htail : smoothTail ⌊(H:ℝ)^δ⌋₊ H Z ≤ 1/(log H)^(2*(D+1)) := by
    simpa only [Real.rpow_neg hlog0.le,Real.rpow_natCast,Nat.cast_add,Nat.cast_ofNat,one_div]
      using ht Z H hZ
  have hR : (∑ d ∈ S, (d:ℝ)⁻¹) ≤ 1/scaleLog H^D := by
    have ht' := (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity : _)).trans
      (sum_bad_reciprocal (Z := Z) (δ := δ) hH1)
    have hh : scaleLog H^(D+1) ≤ log (H:ℝ)^(2*(D+1)) := by
      rw [pow_mul]
      have hn : scaleLog H ≤ log (H:ℝ)^2 := by
        dsimp [scaleLog]
        nlinarith only [hlog,sq_nonneg (log (H:ℝ)-1)]
      exact pow_le_pow_left₀ (by positivity) hn _
    simp only [one_div] at ht'
    refine ht'.trans ((mul_le_mul_of_nonneg_left htail hL0.le).trans ?_)
    rw [mul_one_div]
    apply (div_le_div_iff₀ (pow_pos hlog0 _) (pow_pos hL0 _)).mpr
    simpa only [← pow_succ',one_mul] using hh
  have hpoint : scaleLog H^C*tau a^B*(∑ d ∈ S, tau d^J) ≤ (H:ℝ)/scaleLog H^(A+1) := by
    have hsum : (∑ d ∈ S, tau d^J) ≤ (H:ℝ)^(63/100:ℝ)*scaleLog H^(2^J) := by
      calc
        _ ≤ ∑ d ∈ S, (H:ℝ)^(63/100:ℝ)*(tau d^J/(d:ℝ)) := by
          refine sum_le_sum fun d hd => ?_
          have hd' := mem_Icc.mp (hcap hd)
          have hdx : (d:ℝ) ≤ (H:ℝ)^(63/100:ℝ) :=
            (Nat.cast_le.mpr hd'.2).trans (Nat.floor_le (by positivity))
          rw [← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr hd'.1),mul_comm (tau d^J)]
          exact mul_le_mul_of_nonneg_right hdx (pow_nonneg (tau_nonneg _) _)
        _ ≤ _ := by
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (sum_le_sum_of_subset_of_nonneg hS' (fun d _ _ =>
            div_nonneg (pow_nonneg (tau_nonneg d) _) (Nat.cast_nonneg d))).trans ?_
          exact ExceptionalModuli.sum_divisors_pow_div_le J H hH1
    apply (le_div_iff₀ (pow_pos hL0 _)).mpr
    calc
      _ ≤ (scaleLog H^C*tau a^B*((H:ℝ)^(63/100:ℝ)*scaleLog H^(2^J)))*scaleLog H^(A+1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum
          (mul_nonneg (pow_nonneg hL0.le _) (pow_nonneg (tau_nonneg _) _))) (by positivity)
      _ = (H:ℝ)^(63/100:ℝ)*(tau a^B*scaleLog H^E) := by
        dsimp [E]
        simp only [pow_add]
        ring
      _ ≤ (H:ℝ)^(63/100:ℝ)*(H:ℝ)^(37/100:ℝ) := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = H := by rw [← Real.rpow_add (Nat.cast_pos.mpr hH1),show (63:ℝ)/100+37/100=1 by norm_num,
        Real.rpow_one]
  exact finite_centered_kernel a H J B C A S hH1 ha hL hS' hR hpoint c w hc hw

end Pascal.Rough

end SourceRoughFinish

section SourceRoughSplit

open Finset Filter Real Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Rough

noncomputable section

def smoothPart (Z n : ℕ) : ℕ :=
  (((n.primeFactorsList : List ℕ) : Multiset ℕ).filter (fun p => p ∈ generatorPrimes Z)).prod

def roughPart (Z n : ℕ) : ℕ :=
  (((n.primeFactorsList : List ℕ) : Multiset ℕ).filter (fun p => p ∉ generatorPrimes Z)).prod

theorem parts_mul (Z : ℕ) {n : ℕ} (hn : n ≠ 0) :
    smoothPart Z n * roughPart Z n = n := by
  rw [smoothPart,roughPart,Multiset.prod_filter_mul_prod_filter_not,
    Multiset.prod_coe,Nat.prod_primeFactorsList hn]

theorem smoothPart_factored (Z n : ℕ) :
    smoothPart Z n ∈ Nat.factoredNumbers (generatorPrimes Z) := by
  change (n.primeFactorsList.filter (fun p => p ∈ generatorPrimes Z)).prod ∈ _
  exact Nat.prod_mem_factoredNumbers _ _

private theorem prime_dvd_list_prod {p : ℕ} (hp : p.Prime)
    (l : List ℕ) (hd : p ∣ l.prod) : p ∈ l ∨ ∃ q ∈ l, p ∣ q := by
  induction l with
  | nil => exact (hp.not_dvd_one (by simpa using hd)).elim
  | cons q l ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact Or.inr ⟨q,List.mem_cons_self,hd⟩
    · rcases ih hd with h | ⟨v,hv,hvd⟩
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr ⟨v,List.mem_cons_of_mem _ hv,hvd⟩

theorem roughPart_rough {Z n p : ℕ} (hp : p.Prime) (hd : p ∣ roughPart Z n) : Z < p := by
  change p ∣ (n.primeFactorsList.filter (fun q => decide (q ∉ generatorPrimes Z))).prod at hd
  have hm : p ∈ n.primeFactorsList.filter (fun q => decide (q ∉ generatorPrimes Z)) := by
    rcases prime_dvd_list_prod hp _ hd with h | ⟨q,hq,hpq⟩
    · exact h
    · have hq' := (List.mem_filter.mp hq).1
      have he := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactorsList hq')).mp hpq
      simpa only [he] using hq
  have hnot : p ∉ generatorPrimes Z := by simpa using (List.mem_filter.mp hm).2
  exact lt_of_not_ge (fun h => hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,h⟩,hp⟩))

theorem mem_bad_of_smoothPart {H Z d v : ℕ} {δ : ℝ}
    (hd : d ∈ Icc 1 (modulusCap H)) (hv : v ∣ d)
    (h : ⌊(H:ℝ)^δ⌋₊ < smoothPart Z v) :
    d ∈ badModuli H Z δ := by
  have hv0 : v ≠ 0 := fun hz => (Nat.ne_of_gt (mem_Icc.mp hd).1) (Nat.zero_dvd.mp (hz ▸ hv))
  exact mem_filter.mpr ⟨hd, smoothPart Z v, (show smoothPart Z v ∣ v from
    ⟨roughPart Z v,(parts_mul Z hv0).symm⟩).trans hv,h,smoothPart_factored Z v⟩

theorem eventually_bad_weighted_sum (a J B C A K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℕ, (Z:ℝ) ≤ (log H)^K →
      ∀ S : Finset ℕ, S ⊆ badModuli H Z δ →
      ∀ c w : ℕ → ℝ,
      (∀ d ∈ S, |c d| ≤ tau d^J) →
      (∀ n ∈ Icc 1 H, |w n| ≤ scaleLog H^C*tau n^B) →
      |∑ d ∈ S, c d * ∑ n ∈ Icc 1 H, w n * hbKernel a d n| ≤
        (H:ℝ)/(log H)^A := by
  filter_upwards [eventually_bad_modulus_saving a J B C A K hδ] with H hH Z hZ S hS c w hc hw
  exact (abs_sum_le_sum_abs _ _).trans (by simpa only [abs_mul] using hH Z hZ S hS c w hc hw)

end
end Pascal.Rough

end SourceRoughSplit

section SourceRoughTuples

open Finset Filter Real Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Rough

noncomputable section

def tripleModulus (p : ℕ×ℕ×ℕ) : ℕ := p.1*p.2.1*p.2.2

def tripleWeight (T : Finset (ℕ×ℕ×ℕ)) (f : (ℕ×ℕ×ℕ) → ℝ) (d : ℕ) : ℝ :=
  ∑ p ∈ T.filter (fun p => tripleModulus p = d), f p

theorem tripleWeight_bound {T : Finset (ℕ×ℕ×ℕ)} {f : (ℕ×ℕ×ℕ) → ℝ}
    {d J : ℕ} (hd : d ≠ 0) (hf : ∀ p ∈ T, |f p| ≤ tau (tripleModulus p)^J) :
    |tripleWeight T f d| ≤ tau d^(J+2) := by
  let S := T.filter (fun p => tripleModulus p = d)
  have hcard : (S.card:ℝ) ≤ (tau d)^2 := by
    unfold tau
    rw [← Nat.cast_pow,pow_two,← card_product]
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun p : ℕ×ℕ×ℕ => (p.1,p.2.1))
    · intro p hp
      have he := (mem_filter.mp hp).2
      unfold tripleModulus at he
      refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hd⟩,Nat.mem_divisors.mpr ⟨?_,hd⟩⟩
      · exact ⟨p.2.1*p.2.2,he.symm.trans (by ring)⟩
      · exact ⟨p.1*p.2.2,he.symm.trans (by ring)⟩
    · rintro ⟨v,w,s⟩ hp ⟨v',w',s'⟩ hp' he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      have h := (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
      change v*w*s = v*w*s' at h
      have hp0 : v*w ≠ 0 := fun hz => hd (by simpa [tripleModulus,hz] using (mem_filter.mp hp).2.symm)
      rw [Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp0) h]
  calc
    _ ≤ ∑ p ∈ S, |f p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ S, tau d^J :=
      sum_le_sum fun p hp => by simpa [(mem_filter.mp hp).2] using hf p (mem_filter.mp hp).1
    _ = (S.card:ℝ)*tau d^J := by simp [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      rw [pow_add, mul_comm (tau d^J)]
      exact mul_le_mul_of_nonneg_right hcard (pow_nonneg (tau_nonneg _) _)

theorem eventually_bad_triples (a J B C A K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℕ, (Z:ℝ) ≤ (log H)^K →
      ∀ T : Finset (ℕ×ℕ×ℕ), (∀ p ∈ T, tripleModulus p ∈ badModuli H Z δ) →
      ∀ (f : (ℕ×ℕ×ℕ) → ℝ) (w : ℕ → ℝ),
      (∀ p ∈ T, |f p| ≤ tau (tripleModulus p)^J) →
      (∀ n ∈ Icc 1 H, |w n| ≤ scaleLog H^C*tau n^B) →
      |∑ p ∈ T, f p * ∑ n ∈ Icc 1 H, w n * hbKernel a (tripleModulus p) n| ≤
        (H:ℝ)/(log H)^A := by
  filter_upwards [eventually_bad_weighted_sum a (J+2) B C A K hδ] with H hH Z hZ T hT f w hf hw
  let D := T.image tripleModulus
  let E (d : ℕ) := ∑ n ∈ Icc 1 H, w n * hbKernel a d n
  have hD : D ⊆ badModuli H Z δ := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    exact hT p hp
  have hregroup : (∑ p ∈ T, f p * E (tripleModulus p)) =
      ∑ d ∈ D, tripleWeight T f d * E d := by
    rw [← sum_fiberwise_of_maps_to (t := D) (g := tripleModulus)
      (fun p hp => mem_image_of_mem tripleModulus hp) (fun p => f p * E (tripleModulus p))]
    refine sum_congr rfl fun d _ => ?_
    rw [tripleWeight,sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [(mem_filter.mp hp).2]
  change |∑ p ∈ T, f p * E (tripleModulus p)| ≤ _
  rw [hregroup]
  exact hH Z hZ D hD (tripleWeight T f) w (fun d hd =>
    tripleWeight_bound (Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp (hD hd)).1).1) hf) hw

end
end Pascal.Rough

end SourceRoughTuples

section SourceRoughRows

open Finset Filter Real Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Rough

noncomputable section

def rowWeight (P : Finset (ℕ×ℕ)) (B F : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ p ∈ P.filter (fun p => p.1*p.2 = d), B p.1 * F p.2

theorem rowWeight_bound {P : Finset (ℕ×ℕ)} {H C D J K d : ℕ} {B F : ℕ → ℝ}
    (hd : d ≠ 0)
    (hB : ∀ p ∈ P, |B p.1| ≤ scaleLog H^C * tau p.1^J)
    (hF : ∀ p ∈ P, |F p.2| ≤ scaleLog H^D * tau p.2^K) :
    |rowWeight P B F d| ≤ scaleLog H^(C+D) * tau d^(J+K+1) := by
  let S := P.filter (fun p => p.1*p.2 = d)
  let L := scaleLog H
  have hL : 0 ≤ L := zero_le_one.trans (scaleLog_ge_one H)
  have hcard : (S.card:ℝ) ≤ tau d := by
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact Nat.mem_divisors.mpr ⟨⟨p.2,(mem_filter.mp hp).2.symm⟩,hd⟩
    · rintro ⟨x,y⟩ hp ⟨x',y'⟩ hp' he
      have h : x = x' := he
      subst x'
      have hp0 : x ≠ 0 := fun hz => hd (by simpa [hz] using (mem_filter.mp hp).2.symm)
      have h : x*y = x*y' := (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
      rw [Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp0) h]
  have hterm (p : ℕ×ℕ) (hp : p ∈ S) : |B p.1 * F p.2| ≤ L^(C+D)*tau d^(J+K) := by
    rw [abs_mul,pow_add,pow_add]
    have hpp := (mem_filter.mp hp).1
    have hdp {n : ℕ} (hn : n ∣ d) : tau n ≤ tau d :=
      Nat.cast_le.mpr (ExceptionalModuli.divisors_card_le_of_dvd hn hd)
    have h₁ := hdp (show p.1 ∣ d from ⟨p.2,(mem_filter.mp hp).2.symm⟩)
    have h₂ := hdp (show p.2 ∣ d from ⟨p.1,(mem_filter.mp hp).2.symm.trans (mul_comm _ _)⟩)
    calc
      _ ≤ (L^C*tau d^J)*(L^D*tau d^K) := by
        exact mul_le_mul ((hB p hpp).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (tau_nonneg _) h₁ _) (pow_nonneg hL _)))
          ((hF p hpp).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (tau_nonneg _) h₂ _) (pow_nonneg hL _)))
          (abs_nonneg _) (mul_nonneg (pow_nonneg hL _) (pow_nonneg (tau_nonneg _) _))
      _ = _ := by ring
  calc
    _ ≤ ∑ p ∈ S, |B p.1 * F p.2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ S, L^(C+D)*tau d^(J+K) := sum_le_sum hterm
    _ = (S.card:ℝ)*(L^(C+D)*tau d^(J+K)) := by simp [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (pow_nonneg hL _) (pow_nonneg (tau_nonneg _) _))).trans_eq ?_
      rw [pow_succ]
      ring

theorem rowWeight_sum {P : Finset (ℕ×ℕ)} {H : ℕ} {B F : ℕ → ℝ}
    (hP : ∀ p ∈ P, p.1*p.2 ∈ Icc 1 H) (G : ℕ → ℝ) :
    (∑ p ∈ P, B p.1*F p.2*G (p.1*p.2)) =
      ∑ n ∈ Icc 1 H, rowWeight P B F n * G n := by
  rw [← sum_fiberwise_of_maps_to hP (fun p => B p.1*F p.2*G (p.1*p.2))]
  apply sum_congr rfl
  intro n _
  rw [rowWeight,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [(mem_filter.mp hp).2]

theorem rowWeight_rect (I J : Finset ℕ) {H : ℕ} (B F : ℕ → ℝ)
    (hi : ∀ m ∈ I, ∀ n ∈ J, B m*F n ≠ 0 → 1 ≤ m*n ∧ m*n ≤ H) (G : ℕ → ℝ) :
    (∑ m ∈ I, ∑ n ∈ J, B m*F n*G (m*n)) =
      ∑ n ∈ Icc 1 H, rowWeight ((I ×ˢ J).filter (fun p => p.1*p.2 ∈ Icc 1 H)) B F n * G n := by
  rw [← sum_product', ← rowWeight_sum (fun p hp => (mem_filter.mp hp).2) G]
  symm
  refine sum_subset (filter_subset _ _) fun p hp hn => ?_
  have hb : B p.1*F p.2 = 0 := by
    by_contra! hh
    obtain ⟨hm,hn'⟩ := mem_product.mp hp
    exact hn (mem_filter.mpr ⟨hp,mem_Icc.mpr (hi _ hm _ hn' hh)⟩)
  simp [hb]

theorem eventually_bad_rectangles (a B J K C D A Zpow : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℕ, (Z:ℝ) ≤ (log H)^Zpow →
      ∀ T : Finset (ℕ×ℕ×ℕ), (∀ p ∈ T, tripleModulus p ∈ badModuli H Z δ) →
      ∀ f : (ℕ×ℕ×ℕ) → ℝ, (∀ p ∈ T, |f p| ≤ tau (tripleModulus p)^B) →
      ∀ I V : Finset ℕ, ∀ F G : ℕ → ℝ,
        (∀ m ∈ I, |F m| ≤ scaleLog H^C*tau m^J) →
        (∀ n ∈ V, |G n| ≤ scaleLog H^D*tau n^K) →
        (∀ m ∈ I, ∀ n ∈ V, F m*G n ≠ 0 → 1 ≤ m*n ∧ m*n ≤ H) →
        |∑ p ∈ T, f p * ∑ m ∈ I, ∑ n ∈ V, F m*G n*hbKernel a (tripleModulus p) (m*n)| ≤
          (H:ℝ)/(log H)^A := by
  filter_upwards [eventually_bad_triples a B (J+K+1) (C+D) A Zpow hδ] with
    H hH Z hZ T hT f hf I V F G hF hG hs
  simp_rw [rowWeight_rect I V F G hs]
  exact hH Z hZ T hT f _ hf (fun n hn =>
    rowWeight_bound (Nat.ne_of_gt (mem_Icc.mp hn).1)
      (fun p hp => hF _ (mem_product.mp (mem_filter.mp hp).1).1)
      (fun p hp => hG _ (mem_product.mp (mem_filter.mp hp).1).2))

end
end Pascal.Rough

end SourceRoughRows

section SourceRoughLayout

open Finset Filter Real Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Rough

noncomputable section

def smoothCap (H : ℕ) (δ : ℝ) : ℕ := ⌊(H:ℝ)^(δ/2)⌋₊

def smoothPairs (H : ℕ) (δ : ℝ) : Finset (ℕ×ℕ) :=
  Icc 1 (smoothCap H δ) ×ˢ Icc 1 (smoothCap H δ)

def smoothKey (Z : ℕ) (p : ℕ×ℕ×ℕ) : ℕ×ℕ :=
  (smoothPart Z p.2.1, smoothPart Z p.2.2)

def retained (H Z : ℕ) (δ : ℝ) (T : Finset (ℕ×ℕ×ℕ)) :=
  T.filter (fun p => smoothKey Z p ∈ smoothPairs H δ)

def roughColumn (Z u : ℕ) (R : Finset ℕ) : Finset ℕ :=
  (R.filter (fun r => smoothPart Z r = u)).image (roughPart Z)

def outerColumn (u v : ℕ) (Q : Finset ℕ) : Finset ℕ :=
  Q.image (fun q => q*u*v)

theorem small_pairs_card {H : ℕ} (hH : 1 ≤ H) (δ : ℝ) :
    ((smoothPairs H δ).card:ℝ) ≤ (H:ℝ)^δ := by
  have hp : (0:ℝ) < H := Nat.cast_pos.mpr hH
  have hcap : (smoothCap H δ:ℝ) ≤ (H:ℝ)^(δ/2) :=
    Nat.floor_le (Real.rpow_nonneg hp.le _)
  rw [smoothPairs,card_product,Nat.card_Icc]
  simp only [Nat.cast_mul]
  calc
    (smoothCap H δ:ℝ)*(smoothCap H δ:ℝ) ≤ (H:ℝ)^(δ/2)*(H:ℝ)^(δ/2) :=
      mul_le_mul hcap hcap (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [← Real.rpow_add hp]; congr 1; ring

theorem small_parts_product_le {H : ℕ} (hH : 1 ≤ H) {δ : ℝ} {uv : ℕ×ℕ}
    (huv : uv ∈ smoothPairs H δ) :
    (uv.1:ℝ)*uv.2 ≤ (H:ℝ)^δ := by
  have hx : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  have hU : (smoothCap H δ:ℝ) ≤ (H:ℝ)^(δ/2) := Nat.floor_le (by positivity)
  calc
    _ ≤ (H:ℝ)^(δ/2)*(H:ℝ)^(δ/2) := mul_le_mul
      ((Nat.cast_le.mpr (mem_Icc.mp hu).2).trans hU) ((Nat.cast_le.mpr (mem_Icc.mp hv).2).trans hU)
      (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring

theorem fixed_outer_multiplicity (H : ℕ) (δ : ℝ) {q : ℕ} (hq : q ≠ 0) :
    ((smoothPairs H δ).filter (fun uv => uv.1*uv.2 ∣ q)).card ≤ q.divisors.card^2 := by
  rw [pow_two,← card_product]
  apply card_le_card
  intro uv huv
  have hd := (mem_filter.mp huv).2
  exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans hd,hq⟩,
    Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hd,hq⟩⟩

theorem smoothPart_pos {Z n : ℕ} (hn : 0 < n) : 0 < smoothPart Z n := by
  have h := parts_mul Z hn.ne'
  by_contra! hh
  have hz : smoothPart Z n = 0 := Nat.eq_zero_of_le_zero hh
  simp [hz] at h
  omega

theorem roughPart_pos {Z n : ℕ} (hn : 0 < n) : 0 < roughPart Z n := by
  have h := parts_mul Z hn.ne'
  by_contra! hh
  have hz : roughPart Z n = 0 := Nat.eq_zero_of_le_zero hh
  simp [hz] at h
  omega

theorem roughColumn_mem {Z u : ℕ} {R : Finset ℕ} (hR : ∀ r ∈ R, 0 < r)
    {r : ℕ} (hr : r ∈ roughColumn Z u R) :
    u*r ∈ R ∧ 0 < r ∧ ∀ p : ℕ, p.Prime → p ∣ r → Z < p := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
  obtain ⟨hs',he⟩ := mem_filter.mp hs
  exact ⟨by rwa [← he,parts_mul Z (hR _ hs').ne'],roughPart_pos (hR _ hs'),
    fun p hp hd => roughPart_rough hp hd⟩

theorem outerColumn_mem {u v q : ℕ} {Q : Finset ℕ} (hu : 0 < u) (hv : 0 < v)
    (hq : q ∈ outerColumn u v Q) :
    q/(u*v) ∈ Q ∧ u*v ∣ q := by
  obtain ⟨q₀,hq₀,rfl⟩ := mem_image.mp hq
  have he : q₀*u*v = q₀*(u*v) := by ring
  rw [he, Nat.mul_div_cancel _ (Nat.mul_pos hu hv)]
  exact ⟨hq₀,dvd_mul_left _ _⟩

private theorem roughColumn_sum (Z u : ℕ) (R : Finset ℕ) (g : ℕ → ℝ)
    (hR : ∀ r ∈ R, 0 < r) :
    (∑ r ∈ R.filter (fun r => smoothPart Z r = u), g r) =
      ∑ r ∈ roughColumn Z u R, g (u*r) := by
  unfold roughColumn
  have hinj : Set.InjOn (roughPart Z) (R.filter (fun r => smoothPart Z r = u)) := by
    intro r hr s hs he
    obtain ⟨hr',hur⟩ := mem_filter.mp hr
    obtain ⟨hs',hus⟩ := mem_filter.mp hs
    rw [← parts_mul Z (hR _ hr').ne',← parts_mul Z (hR _ hs').ne',hur,hus,he]
  rw [sum_image hinj]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨hr,hu⟩ := mem_filter.mp hr
  rw [← hu,parts_mul Z (hR _ hr).ne']

private theorem outerColumn_sum (Q : Finset ℕ) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (g : ℕ → ℕ → ℝ) :
    (∑ q ∈ Q, g q (q*u*v)) = ∑ q ∈ outerColumn u v Q, g (q/(u*v)) q := by
  unfold outerColumn
  have hInj : Set.InjOn (fun q : ℕ => q*u*v) Q := by
    intro q _ q' _ he
    exact mul_right_cancel₀ hu.ne' (mul_right_cancel₀ hv.ne' he)
  rw [sum_image hInj]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_assoc q u v,Nat.mul_div_cancel _ (Nat.mul_pos hu hv)]

theorem retained_sum (H Z : ℕ) (δ : ℝ) (Q R S : Finset ℕ)
    (hR : ∀ r ∈ R, 0 < r) (hS : ∀ s ∈ S, 0 < s)
    (α β γ G : ℕ → ℝ) :
    (∑ p ∈ retained H Z δ (Q ×ˢ (R ×ˢ S)),
      α p.1 * β p.2.1 * γ p.2.2 * G (tripleModulus p)) =
      ∑ uv ∈ smoothPairs H δ, ∑ q ∈ outerColumn uv.1 uv.2 Q,
        ∑ r ∈ roughColumn Z uv.1 R, ∑ s ∈ roughColumn Z uv.2 S,
          α (q/(uv.1*uv.2))*β (uv.1*r)*γ (uv.2*s)*G (q*r*s) := by
  let T := Q ×ˢ (R ×ˢ S)
  let W (p : ℕ×ℕ×ℕ) := α p.1*β p.2.1*γ p.2.2*G (tripleModulus p)
  unfold retained
  rw [← sum_fiberwise_eq_sum_filter T (smoothPairs H δ) (smoothKey Z) W]
  refine sum_congr rfl fun uv huv => ?_
  have hv := mem_product.mp huv
  have huvP : 0 < uv.1 ∧ 0 < uv.2 := ⟨(mem_Icc.mp hv.1).1,(mem_Icc.mp hv.2).1⟩
  have he : T.filter (fun p => smoothKey Z p = uv) =
      Q ×ˢ ((R.filter (fun r => smoothPart Z r = uv.1)) ×ˢ
        (S.filter (fun s => smoothPart Z s = uv.2))) := by
    ext ⟨q,r,s⟩
    simp [T,smoothKey,Prod.ext_iff,and_assoc,and_left_comm]
  rw [he]
  simp only [sum_product,W,tripleModulus]
  simp_rw [roughColumn_sum Z uv.2 S _ hS,roughColumn_sum Z uv.1 R _ hR]
  let g (q₀ q : ℕ) : ℝ := ∑ r ∈ roughColumn Z uv.1 R, ∑ s ∈ roughColumn Z uv.2 S,
    α q₀ * β (uv.1*r) * γ (uv.2*s) * G (q*r*s)
  calc
    _ = ∑ q ∈ Q, g q (q*uv.1*uv.2) := by
      apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro s _
      congr 2
      ring
    _ = _ := outerColumn_sum Q huvP.1 huvP.2 g

end
end Pascal.Rough

end SourceRoughLayout

section SourceRoughDyadic

open Finset Real
open scoped Classical

namespace Pascal.Rough

noncomputable section

def dyadicIndices (S : Finset ℕ) : Finset ℕ := S.image (Nat.log 2)

def dyadicPiece (S : Finset ℕ) (j : ℕ) : Finset ℕ :=
  S.filter (fun n => Nat.log 2 n = j)

theorem dyadic_indices_card {S : Finset ℕ} {H : ℕ} (hS : ∀ n ∈ S, n ≤ H) :
    (dyadicIndices S).card ≤ Nat.log 2 H + 1 := by
  refine (card_le_card (t := range (Nat.log 2 H+1)) ?_).trans_eq (card_range _)
  intro j hj
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hS n hn)))

theorem dyadicPiece_mem {S : Finset ℕ} {j n : ℕ} (hn : n ∈ dyadicPiece S j)
    (hS : ∀ n ∈ S, 0 < n) :
    n ∈ S ∧ n ∈ Ico (2^j) (2*2^j) := by
  obtain ⟨hSn,hj⟩ := mem_filter.mp hn
  refine ⟨hSn,mem_Ico.mpr ⟨?_,?_⟩⟩
  · rw [← hj]
    exact Nat.pow_log_le_self _ (hS _ hSn).ne'
  · rw [← hj, mul_comm 2, ← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) n

theorem dyadic_partition (S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ S, f n) = ∑ j ∈ dyadicIndices S, ∑ n ∈ dyadicPiece S j, f n :=
  (sum_fiberwise_of_maps_to (fun _ hn => mem_image_of_mem (Nat.log 2) hn) f).symm

def columnBlock (H Z : ℕ) (δ : ℝ) (Q R S : Finset ℕ) :
    Finset ((ℕ×ℕ)×(ℕ×ℕ×ℕ)) :=
  (smoothPairs H δ).biUnion fun uv =>
    ({uv} : Finset (ℕ×ℕ)) ×ˢ
      (dyadicIndices (outerColumn uv.1 uv.2 Q) ×ˢ
        (dyadicIndices (roughColumn Z uv.1 R) ×ˢ dyadicIndices (roughColumn Z uv.2 S)))

theorem columnBlock_mem {H Z : ℕ} {δ : ℝ} {Q R S : Finset ℕ}
    {uv : ℕ×ℕ} {i j k : ℕ} (h : (uv,i,j,k) ∈ columnBlock H Z δ Q R S) :
    uv ∈ smoothPairs H δ ∧ i ∈ dyadicIndices (outerColumn uv.1 uv.2 Q) ∧
      j ∈ dyadicIndices (roughColumn Z uv.1 R) ∧ k ∈ dyadicIndices (roughColumn Z uv.2 S) := by
  obtain ⟨uv',huv',hp⟩ := mem_biUnion.mp h
  obtain ⟨he,h⟩ := mem_product.mp hp
  have he' : uv = uv' := mem_singleton.mp he
  subst uv'
  obtain ⟨hi,hjk⟩ := mem_product.mp h
  exact ⟨huv',hi,mem_product.mp hjk⟩

theorem retained_dyadic_sum (H Z : ℕ) (δ : ℝ) (Q R S : Finset ℕ)
    (hR : ∀ r ∈ R, 0 < r) (hS : ∀ s ∈ S, 0 < s) (α β γ G : ℕ → ℝ) :
    (∑ p ∈ retained H Z δ (Q ×ˢ (R ×ˢ S)),
      α p.1 * β p.2.1 * γ p.2.2 * G (tripleModulus p)) =
      ∑ uv ∈ smoothPairs H δ,
        ∑ i ∈ dyadicIndices (outerColumn uv.1 uv.2 Q),
        ∑ j ∈ dyadicIndices (roughColumn Z uv.1 R),
        ∑ k ∈ dyadicIndices (roughColumn Z uv.2 S),
        ∑ q ∈ dyadicPiece (outerColumn uv.1 uv.2 Q) i,
        ∑ r ∈ dyadicPiece (roughColumn Z uv.1 R) j,
        ∑ s ∈ dyadicPiece (roughColumn Z uv.2 S) k,
          α (q/(uv.1*uv.2))*β (uv.1*r)*γ (uv.2*s)*G (q*r*s) := by
  rw [retained_sum H Z δ Q R S hR hS α β γ G]
  refine sum_congr rfl fun uv _ => ?_
  let A := outerColumn uv.1 uv.2 Q
  let B := roughColumn Z uv.1 R
  let C := roughColumn Z uv.2 S
  let f (q r s : ℕ) := α (q/(uv.1*uv.2))*β (uv.1*r)*γ (uv.2*s)*G (q*r*s)
  change (∑ q ∈ A, ∑ r ∈ B, ∑ s ∈ C, f q r s) =
      ∑ i ∈ dyadicIndices A, ∑ j ∈ dyadicIndices B, ∑ k ∈ dyadicIndices C,
        ∑ q ∈ dyadicPiece A i, ∑ r ∈ dyadicPiece B j, ∑ s ∈ dyadicPiece C k, f q r s
  rw [dyadic_partition A (fun q => ∑ r ∈ B, ∑ s ∈ C, f q r s)]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [dyadic_partition B (fun r => ∑ s ∈ C, f _ r s)]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [dyadic_partition C (fun s => f _ _ s)]
  simp_rw [sum_comm (s := dyadicPiece B j) (t := dyadicIndices C)]
  rw [sum_comm (s := dyadicPiece A i) (t := dyadicIndices C)]

end
end Pascal.Rough

end SourceRoughDyadic

section SourceRoughFactorable

open Finset Filter Real Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Rough

noncomputable section

theorem column_product_mem {a : ℕ} {Q R S X : ℝ} (he : R*S*X = Q)
    {p : ℕ×ℕ×ℕ}
    (hp : p ∈ Pascal.Prime.sourceModuli a R ×ˢ (Pascal.Prime.sourceModuli a S ×ˢ Pascal.Prime.sourceModuli a X)) :
    tripleModulus p ∈ Pascal.Prime.sourceModuli a Q := by
  obtain ⟨hq,h⟩ := mem_product.mp hp
  obtain ⟨hr,hs⟩ := mem_product.mp h
  obtain ⟨⟨hq₁,hq₂⟩,hq₃⟩ := (mem_filter.mp hq).imp_left mem_Icc.mp
  obtain ⟨⟨hr₁,hr₂⟩,hr₃⟩ := (mem_filter.mp hr).imp_left mem_Icc.mp
  obtain ⟨⟨hs₁,hs₂⟩,hs₃⟩ := (mem_filter.mp hs).imp_left mem_Icc.mp
  have cast_le {n : ℕ} {x : ℝ} (hn : 1 ≤ n) (hx : n ≤ ⌊x⌋₊) : (n:ℝ) ≤ x := by
    have hxx : 0 ≤ x := Nat.floor_pos.mp (hn.trans hx) |>.trans' (by norm_num)
    exact (Nat.cast_le.mpr hx).trans (Nat.floor_le hxx)
  have hqR := cast_le hq₁ hq₂
  have hrS := cast_le hr₁ hr₂
  have hsX := cast_le hs₁ hs₂
  have hle : (tripleModulus p:ℝ) ≤ Q := by
    unfold tripleModulus
    push_cast
    rw [← he]
    exact mul_le_mul
      (mul_le_mul hqR hrS (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hqR))
      hsX (Nat.cast_nonneg _)
      (mul_nonneg ((Nat.cast_nonneg _).trans hqR) ((Nat.cast_nonneg _).trans hrS))
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos hq₁ hr₁) hs₁,Nat.le_floor hle⟩,
    (hq₃.mul_left hr₃).mul_left hs₃⟩

private def divisorsPair (d : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  d.divisors.sigma (fun q => (d/q).divisors)

private def divisorTriple (d : ℕ) (z : Σ _ : ℕ, ℕ) : ℕ×ℕ×ℕ :=
  (z.1,z.2,d/z.1/z.2)

private theorem divisorTriple_prod {d : ℕ} {z : Σ _ : ℕ, ℕ} (hz : z ∈ divisorsPair d) :
    tripleModulus (divisorTriple d z) = d := by
  obtain ⟨hq,hr⟩ := mem_sigma.mp hz
  have hq' := (Nat.mem_divisors.mp hq).1
  have hr' := (Nat.mem_divisors.mp hr).1
  change z.1*z.2*(d/z.1/z.2) = d
  rw [mul_assoc,Nat.mul_div_cancel' hr',Nat.mul_div_cancel' hq']

private theorem divisorTriple_pos {d : ℕ} {z : Σ _ : ℕ, ℕ} (hz : z ∈ divisorsPair d) :
    0 < z.1 ∧ 0 < z.2 ∧ 0 < d/z.1/z.2 := by
  obtain ⟨hq,hr⟩ := mem_sigma.mp hz
  have hh := divisorTriple_prod hz
  have hd := (Nat.mem_divisors.mp hq).2
  change z.1*z.2*(d/z.1/z.2) = d at hh
  have h' : z.1*z.2*(d/z.1/z.2) ≠ 0 := fun h => hd (hh.symm.trans h)
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (mul_ne_zero_iff.mp h').imp_left mul_ne_zero_iff.mp
  exact ⟨Nat.pos_of_ne_zero h₁,Nat.pos_of_ne_zero h₂,Nat.pos_of_ne_zero h₃⟩

theorem triply_factorable_regroup (a : ℕ) {Q R S X : ℝ} (hQ : R*S*X = Q)
    {lam α β γ : ℕ → ℝ}
    (hα : ∀ n : ℕ, R < (n:ℝ) → α n = 0)
    (hβ : ∀ n : ℕ, S < (n:ℝ) → β n = 0)
    (hγ : ∀ n : ℕ, X < (n:ℝ) → γ n = 0)
    (hLam : ∀ d : ℕ, 1 ≤ d → lam d =
      ∑ q ∈ d.divisors, ∑ r ∈ (d/q).divisors, α q*β r*γ (d/q/r))
    (G : ℕ → ℝ) :
    (∑ d ∈ Pascal.Prime.sourceModuli a Q, lam d*G d) =
      ∑ p ∈ Pascal.Prime.sourceModuli a R ×ˢ (Pascal.Prime.sourceModuli a S ×ˢ Pascal.Prime.sourceModuli a X),
        α p.1*β p.2.1*γ p.2.2*G (tripleModulus p) := by
  let A := Pascal.Prime.sourceModuli a R
  let B := Pascal.Prime.sourceModuli a S
  let C := Pascal.Prime.sourceModuli a X
  let T := A ×ˢ (B ×ˢ C)
  let g (p : ℕ×ℕ×ℕ) := α p.1*β p.2.1*γ p.2.2
  rw [← sum_fiberwise_of_maps_to (fun _ hp => column_product_mem hQ hp)
    (fun p => g p*G (tripleModulus p))]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨⟨hd₁,_⟩,hda⟩ := (mem_filter.mp hd).imp_left mem_Icc.mp
  let E := divisorsPair d
  let U := E.image (divisorTriple d)
  let V := T.filter (fun p => tripleModulus p = d)
  have himage : Set.InjOn (divisorTriple d) E := by
    intro v _ w _ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have h₃ := (Prod.mk.inj h₂).1
    rcases v with ⟨v₁,v₂⟩
    rcases w with ⟨w₁,w₂⟩
    change v₁ = w₁ at h₁
    change v₂ = w₂ at h₃
    subst w₁
    subst w₂
    rfl
  have hsub : V ⊆ U := by
    intro p hp
    obtain ⟨hpT,hprod⟩ := mem_filter.mp hp
    obtain ⟨hq,h⟩ := mem_product.mp hpT
    obtain ⟨hr,hs⟩ := mem_product.mp h
    have hq₁ : 0 < p.1 := (mem_Icc.mp (mem_filter.mp hq).1).1
    have hr₁ : 0 < p.2.1 := (mem_Icc.mp (mem_filter.mp hr).1).1
    have hs₁ : 0 < p.2.2 := (mem_Icc.mp (mem_filter.mp hs).1).1
    have hqr : d / p.1 = p.2.1*p.2.2 := by
      rw [← hprod, tripleModulus,mul_assoc,Nat.mul_div_cancel_left _ hq₁]
    have hquot : d / p.1 / p.2.1 = p.2.2 := by
      rw [hqr,Nat.mul_div_cancel_left _ hr₁]
    exact mem_image.mpr ⟨⟨p.1,p.2.1⟩,mem_sigma.mpr
      ⟨Nat.mem_divisors.mpr ⟨⟨p.2.1*p.2.2,hprod.symm.trans (by unfold tripleModulus; ring)⟩,Nat.ne_of_gt hd₁⟩,
        Nat.mem_divisors.mpr ⟨⟨p.2.2,hqr⟩,by rw [hqr]; exact (Nat.mul_pos hr₁ hs₁).ne'⟩⟩,
        by simp [divisorTriple,hquot]⟩
  have hz (p : ℕ×ℕ×ℕ) (hp : p ∈ U) (hn : p ∉ V) : g p = 0 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    obtain ⟨hq,hr,hs⟩ := divisorTriple_pos hz
    have he := divisorTriple_prod hz
    have hdvdq : z.1 ∣ d := ⟨z.2*(d/z.1/z.2),he.symm.trans (by unfold tripleModulus divisorTriple; ring)⟩
    have hdvdr : z.2 ∣ d := ⟨z.1*(d/z.1/z.2),he.symm.trans (by unfold tripleModulus divisorTriple; ring)⟩
    have hdvds : d/z.1/z.2 ∣ d :=
      ⟨z.1*z.2,he.symm.trans (by unfold tripleModulus divisorTriple; ring)⟩
    unfold g divisorTriple
    by_cases hq' : (z.1:ℝ) ≤ R
    · by_cases hr' : (z.2:ℝ) ≤ S
      · by_cases hs' : ((d/z.1/z.2:ℕ):ℝ) ≤ X
        · exact (hn (mem_filter.mpr ⟨mem_product.mpr ⟨
            mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,Nat.le_floor hq'⟩,hda.coprime_dvd_left hdvdq⟩,
            mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hr,Nat.le_floor hr'⟩,hda.coprime_dvd_left hdvdr⟩,
              mem_filter.mpr ⟨mem_Icc.mpr ⟨hs,Nat.le_floor hs'⟩,hda.coprime_dvd_left hdvds⟩⟩⟩,he⟩)).elim
        · simp [hγ _ (lt_of_not_ge hs')]
      · simp [hβ _ (lt_of_not_ge hr')]
    · simp [hα _ (lt_of_not_ge hq')]
  have hsum : lam d = ∑ p ∈ V, g p := by
    rw [hLam _ hd₁,sum_subset hsub hz]
    rw [sum_image himage]
    simp only [E,divisorsPair,sum_sigma',g,divisorTriple]
  change lam d*G d = ∑ p ∈ V, g p*G (tripleModulus p)
  rw [hsum,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [(mem_filter.mp hp).2]

end
end Pascal.Rough

end SourceRoughFactorable

end PsLibPRough054Scope
