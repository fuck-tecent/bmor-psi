import Conjectures.Cuts.Refute56e81445306cc24d186fccad.PrimeGap186.StepDot2
import Conjectures.Cuts.Refute56e81445306cc24d186fccad.PrimeGap186.StepDot3

import Mathlib
import Main
import Conjectures.Goldbach.ZetaZeroCountExplicit
import Conjectures.EmberEdisonNumberTheory.OeisErdos291KroneckerApproximation

namespace TriangleZeroN05c
open Real

theorem short_zeros (rh : RiemannHypothesis) {T : ℝ} (ht : Real.exp 20 ≤ T) :
    ∃ t : ℝ, T ≤ t ∧ t ≤ T+100 ∧ riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) = 0 := by
  have hT : 21 ≤ T := by linarith [add_one_le_exp 20]
  have hp : 0 < T := by linarith
  have hlog : 20 ≤ log T := by simpa using log_le_log (exp_pos _) ht
  have hl' : log (T+100) ≤ log T + 5 := by
    have h := log_le_log (by positivity : 0 < T + 100) (show T + 100 ≤ T*6 by linarith)
    rw [log_mul hp.ne' (by norm_num)] at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]
  have hπ : log (2*π) ≤ 3 := by
    have h := log_le_log (show 0 < 2*π by positivity)
      (show 2*π ≤ (2:ℝ)^3 by linarith [pi_lt_four])
    rw [log_pow] at h
    norm_num at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : 0 < 2*π*exp 1 := by positivity
  have h1 : log T - 4 ≤ log (T/(2*π*exp 1)) := by
    rw [log_div hp.ne' he.ne',log_mul (by positivity) (by positivity),log_exp]
    linarith
  have h2 := log_le_log (div_pos hp he)
    (div_le_div_of_nonneg_right (by linarith : T ≤ T+100) he.le)
  have h3 := mul_le_mul_of_nonneg_left h2
    (by positivity : 0 ≤ (T+100)/(2*π))
  have h4 := mul_le_mul (show (12:ℝ) ≤ 100/(2*π) from
    (le_div_iff₀ (by positivity)).mpr (by linarith [pi_lt_four])) h1 (by linarith)
    (by positivity)
  rw [add_div,add_mul] at h3
  obtain ⟨A,hA,ha⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T (by linarith)
  obtain ⟨B,hB,hb⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit (T+100) (by linarith)
  by_contra! h
  have hsub : B ⊆ A := by
    intro ρ hρ
    obtain ⟨hpos,hlt,hi,hi',hz⟩ := (hB ρ).mp hρ
    refine (hA ρ).mpr ⟨hpos,hlt,hi,?_,hz⟩
    have hρ' := rh ρ hz (by
      rintro ⟨n, hn⟩
      rw [hn] at hi
      simp at hi) (by rintro rfl; simp at hi)
    have hc : (1 / 2 : ℂ) + Complex.I * (ρ.im : ℂ) = ρ := by
      simpa only [hρ', Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, mul_comm]
        using Complex.re_add_im ρ
    by_contra! hle
    exact h ρ.im hle.le hi' (hc.symm ▸ hz)
  have hba : ((∑ ρ ∈ B, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤
      ((∑ ρ ∈ A, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
  rw [add_div,add_mul] at hb
  linarith only [h3,h4,(abs_le.mp ha).2,(abs_le.mp hb).1,hba,hl',hlog]

end TriangleZeroN05c

namespace TriangleN05c

noncomputable section

def E (n : ℕ) : ℝ := ∑ b ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt b - 1)

def main (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧
    (N:ℝ)*3/4 ≤ (p:ℝ) ∧ (p:ℝ) ≤ (N:ℝ)*751/1000)

def start (N : ℕ) : ℝ := ((N:ℝ)/2) * (1 - Real.rpow (N:ℝ) (-1 / 10 : ℝ))

def window (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun a : ℕ => start N ≤ (a : ℝ))

def support (N : ℕ) : Finset ℕ :=
  (window N).filter (fun a => IsPrimePow a ∧ 2 < a.minFac)

def phase (t : ℝ) (a : ℕ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * (Real.log (a:ℝ) : ℂ))

def angle (N : ℕ) (x : ℝ) : ℝ :=
  2 * Real.pi / Real.log ((N:ℝ)/2) * Real.log x

def aM (N : ℕ) (x : ℝ) (r : ℤ) : ℝ :=
  if angle N x + 2 * Real.pi * (r : ℝ) = 0 then 1
  else Real.sin ((angle N x + 2 * Real.pi * (r : ℝ)) / 2) /
    ((angle N x + 2 * Real.pi * (r : ℝ)) / 2)

def ratio (N : ℕ) (x : ℝ) : ℝ :=
  (angle N x - 4 * Real.pi)/(angle N x + 4 * Real.pi)

def amp (N a : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt a * E (N-a) *
    (Real.sqrt (N:ℝ) / Real.sqrt (a:ℝ)) * aM N a (-2)

def kernel (N : ℕ) (t : ℝ) (a : ℕ) : ℂ :=
  phase t a + (ratio N a : ℂ) * star (phase t a)

def total (N : ℕ) (t : ℝ) : ℂ :=
  ∑ a ∈ window N, (amp N a : ℂ) * kernel N t a

end
end TriangleN05c

namespace TriangleN05c

theorem pp_prime {a p : ℕ} (ha : IsPrimePow a) (hp : Nat.Prime p) (hd : p ∣ a) :
    p = a.minFac := by
  have hm := Nat.minFac_prime ha.ne_one
  obtain ⟨q,k,hq,_,eq⟩ := (isPrimePow_nat_iff a).mp ha
  have hq' : p = q :=
    (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow (eq.symm ▸ hd))
  have hd' : a.minFac ∣ q^k := by rw [eq]; exact Nat.minFac_dvd a
  exact hq'.trans ((Nat.prime_dvd_prime_iff_eq hm hq).mp (hm.dvd_of_dvd_pow hd')).symm

theorem pp_power {a : ℕ} (ha : IsPrimePow a) : ∃ k : ℕ, 0 < k ∧ a.minFac ^ k = a := by
  obtain ⟨p,k,hp,hk,eq⟩ := (isPrimePow_nat_iff a).mp ha
  have hd : p ∣ a := eq ▸ dvd_pow_self p hk.ne'
  exact ⟨k,hk,(pp_prime ha hp hd) ▸ eq⟩

theorem logs_li {ι : Type} [Fintype ι] (u : ι → ℕ) (hp : ∀ i, IsPrimePow (u i))
    (hinj : Function.Injective (fun i => (u i).minFac)) :
    LinearIndependent ℤ (fun i => Real.log (u i : ℝ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g h i
  let a := fun j => (g j).toNat
  let b := fun j => (-g j).toNat
  have level (f : ι → ℕ) :
      Real.log ((∏ j, u j ^ f j : ℕ) : ℝ) = ∑ j, (f j:ℝ) * Real.log (u j : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    · simp only [Nat.cast_pow, Real.log_pow]
    · exact fun j _ => Nat.cast_ne_zero.mpr (pow_ne_zero _ (hp j).ne_zero)
  have hprod : (∏ j, u j ^ a j) = ∏ j, u j ^ b j := by
    apply (Nat.cast_injective (R := ℝ))
    apply Real.log_injOn_pos
    · rw [Set.mem_Ioi, Nat.cast_pos]
      exact Finset.prod_pos (fun j _ =>
        pow_pos (Nat.pos_of_ne_zero (hp j).ne_zero) _)
    · rw [Set.mem_Ioi, Nat.cast_pos]
      exact Finset.prod_pos (fun j _ =>
        pow_pos (Nat.pos_of_ne_zero (hp j).ne_zero) _)
    rw [level, level, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← sub_mul, zsmul_eq_mul]
    have he := congrArg (Int.cast (R := ℝ)) (Int.toNat_sub_toNat_neg (g j))
    simpa only [a, b, Int.cast_sub, Int.cast_natCast] using
      congrArg (fun x : ℝ => x * Real.log (u j : ℝ)) he
  let p := (u i).minFac
  have hprime : Nat.Prime p := Nat.minFac_prime (hp i).ne_one
  have test (f : ι → ℕ) : p ∣ (∏ j, u j ^ f j) ↔ f i ≠ 0 := by
    rw [hprime.prime.dvd_finsetProd_iff]
    constructor
    · rintro ⟨j, _, hj⟩
      have hij := hinj (show (u i).minFac = (u j).minFac from
        pp_prime (hp j) hprime (hprime.dvd_of_dvd_pow hj))
      subst j
      intro he
      rw [he, pow_zero] at hj
      exact hprime.not_dvd_one hj
    · intro hf
      exact ⟨i, Finset.mem_univ _, dvd_trans (Nat.minFac_dvd _) (dvd_pow_self _ hf)⟩
  have hiff : a i ≠ 0 ↔ b i ≠ 0 := (test a).symm.trans (hprod ▸ test b)
  unfold a b at hiff
  omega

theorem logs_option (S : Finset ℕ)
    (hs : ∀ a ∈ S, IsPrimePow a ∧ 2 < a.minFac)
    (hinj : Set.InjOn Nat.minFac (S : Set ℕ)) :
    LinearIndependent ℚ (fun j : Option ↥S =>
      match j with
      | none => (1 : ℝ)
      | some i => Real.log (i.val : ℝ) / Real.log 2) := by
  classical
  let u : Option ↥S → ℕ := fun j => match j with
    | none => 2
    | some i => i.val
  have hp (j) : IsPrimePow (u j) := by
    cases j with
    | none => exact (isPrimePow_nat_iff 2).mpr ⟨2,1,Nat.prime_two,by decide,pow_one _⟩
    | some a => exact (hs a.val a.property).1
  have hi : Function.Injective (fun i => (u i).minFac) := by
    rintro (_|a) (_|b) he
    · rfl
    · exact False.elim ((hs b b.property).2.ne
        ((show (2:ℕ) = Nat.minFac 2 by decide).trans he))
    · exact False.elim ((hs a a.property).2.ne
        ((show (2:ℕ) = Nat.minFac 2 by decide).trans he.symm))
    · exact congrArg some (Subtype.ext (hinj a.property b.property he))
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  rw [Fintype.linearIndependent_iff]
  intro f hf
  refine Fintype.linearIndependent_iff.mp (logs_li u hp hi) f ?_
  have hm := congrArg (fun y : ℝ => y * Real.log 2) hf
  rw [zero_mul, Finset.sum_mul] at hm
  refine Eq.trans ?_ hm
  apply Finset.sum_congr rfl
  intro i _
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_assoc]
  cases i with
  | none => simp [u]
  | some a =>
    exact congrArg (_ * ·) (div_mul_cancel₀ (Real.log (a.val:ℝ))
      (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne').symm

end TriangleN05c

namespace TriangleN05c

theorem start_strong {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) :
    16 ≤ N ∧ (N:ℝ)/3 < start N ∧ start N ≤ (N:ℝ)/2 := by
  have hn : 0 < (N:ℝ) := (Real.exp_pos 1000).trans_le hN
  have hlog := (Real.le_log_iff_exp_le hn).mpr hN
  have hsmall : Real.rpow (N:ℝ) (-1/10 : ℝ) < 1/3 := by
    change (N:ℝ) ^ (-1/10 : ℝ) < 1/3
    rw [Real.rpow_def_of_pos hn, ← Real.log_lt_log_iff (Real.exp_pos _) (by norm_num)]
    rw [Real.log_exp, Real.log_div (by norm_num) (by norm_num), Real.log_one]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  refine ⟨by exact_mod_cast (show (16:ℝ) ≤ N by linarith [Real.add_one_le_exp 1000]), ?_, ?_⟩
  · unfold start
    nlinarith
  · unfold start
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show 1 - Real.rpow (N:ℝ) (-1/10 : ℝ) ≤ 1 from sub_le_self _ (Real.rpow_nonneg hn.le _))
      (show 0 ≤ (N:ℝ)/2 by positivity)

theorem start_bounds {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) :
    16 ≤ N ∧ (N:ℝ)/3 ≤ start N ∧ start N ≤ (N:ℝ)/2 :=
  ⟨(start_strong hN).1,(start_strong hN).2.1.le,(start_strong hN).2.2⟩

theorem win_range {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ))
    {a : ℕ} (ha : a ∈ window N) : (N:ℝ)/3 ≤ a ∧ (a:ℝ) ≤ N := by
  obtain ⟨hi, hs⟩ := Finset.mem_filter.mp ha
  exact ⟨(start_bounds hN).2.1.trans hs, by exact_mod_cast (Finset.mem_Icc.mp hi).2⟩

theorem win_lt {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ))
    {a b : ℕ} (ha : a ∈ window N) (hb : b ∈ window N) : b < 3*a := by
  have hx := (start_strong hN).2.1.trans_le (Finset.mem_filter.mp ha).2
  have hy := (win_range hN hb).2
  exact_mod_cast (show (b:ℝ) < 3*a by linarith)

theorem main_subset {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) : main N ⊆ support N := by
  intro a ha
  obtain ⟨hi,hp,hx,_⟩ := Finset.mem_filter.mp ha
  have hh := start_bounds hN
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨hi, by linarith [hh.2.2]⟩, ?_, ?_⟩
  · exact (isPrimePow_nat_iff a).mpr ⟨a,1,hp,by decide,pow_one _⟩
  · rw [hp.minFac_eq]
    have hn : (16:ℝ) ≤ N := by exact_mod_cast hh.1
    exact_mod_cast (show (2:ℝ) < a by linarith)

theorem support_good {N a : ℕ} (ha : a ∈ support N) : IsPrimePow a ∧ 2 < a.minFac :=
  (Finset.mem_filter.mp ha).2

theorem support_inj {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) :
    Set.InjOn Nat.minFac (support N : Set ℕ) := by
  have lower {a b : ℕ} (ha : a ∈ support N) (hb : b ∈ support N)
      (he : a.minFac = b.minFac) : b ≤ a := by
    obtain ⟨k, _, ea⟩ := pp_power (support_good ha).1
    obtain ⟨l, _, eb⟩ := pp_power (support_good hb).1
    rw [← he] at eb
    have hp := (support_good ha).2
    by_cases h : l ≤ k
    · have hh := Nat.pow_le_pow_right (by omega : 0 < a.minFac) h
      rwa [eb,ea] at hh
    have hh : 3*a ≤ b := calc
      _ ≤ a.minFac * a := Nat.mul_le_mul_right a hp
      _ = a.minFac ^ (k+1) := by rw [pow_succ', ea]
      _ ≤ a.minFac ^ l := Nat.pow_le_pow_right (by omega) (by omega)
      _ = b := eb
    exact False.elim ((win_lt hN (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1).not_ge hh)
  intro a ha b hb he
  exact le_antisymm (lower hb ha he.symm) (lower ha hb he)

noncomputable def bad (N : ℕ) := (window N).filter (fun a => IsPrimePow a ∧ a.minFac = 2)

theorem bad_small {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) :
    (bad N).card ≤ 2 := by
  classical
  rcases (bad N).eq_empty_or_nonempty with he | he
  · simp [he]
  let a := (bad N).min' he
  have ha : a ∈ bad N := Finset.min'_mem _ he
  obtain ⟨ha', hp, hf⟩ := Finset.mem_filter.mp ha
  obtain ⟨k, _, ea⟩ := pp_power hp
  rw [hf] at ea
  have hsub : bad N ⊆ {a, 2*a} := by
    intro b hb
    have hab : a ≤ b := Finset.min'_le _ _ hb
    obtain ⟨hb', hpb, hfb⟩ := Finset.mem_filter.mp hb
    obtain ⟨l, _, eb⟩ := pp_power hpb
    rw [hfb] at eb
    have lt := win_lt hN ha' hb'
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hl : l ≤ k
    · left
      exact le_antisymm (eb ▸ ea ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hl) hab
    by_cases hl' : l = k+1
    · right
      rw [← eb, hl', pow_succ', ea]
    have hh : 4*a ≤ b := calc
      _ = 2^(k+2) := by rw [pow_add, ea]; ring
      _ ≤ 2^l := Nat.pow_le_pow_right (by decide) (by omega)
      _ = b := eb
    omega
  exact (Finset.card_le_card hsub).trans (by apply Finset.card_le_two)

end TriangleN05c

namespace TriangleN05c

def chi (i : Fin 4) (a : ℕ) : ℝ :=
  (-1 : ℝ) ^ ((i.val % 2) * a.factorization 3 + (i.val / 2) * a.factorization 5)

def tagged (a : ℕ) : Prop := a.factorization 3 % 2 = 1 ∧ a.factorization 5 % 2 = 1

instance (a : ℕ) : Decidable (tagged a) := by unfold tagged; infer_instance

theorem chi_abs (a : ℕ) (i : Fin 4) : |chi i a| = 1 := by
  simp [chi, abs_pow]

private theorem chi_expand (a : ℕ) (i : Fin 4) :
    chi i a = ((-1 : ℝ) ^ (a.factorization 3 % 2)) ^ (i.val % 2) *
      ((-1 : ℝ) ^ (a.factorization 5 % 2)) ^ (i.val / 2) := by
  rw [chi,pow_add, Nat.mul_comm (i.val % 2), Nat.mul_comm (i.val / 2),pow_mul,pow_mul,
    neg_one_pow_eq_pow_mod_two (a.factorization 3),neg_one_pow_eq_pow_mod_two (a.factorization 5)]

private theorem at15 : Nat.factorization 15 3 = 1 ∧ Nat.factorization 15 5 = 1 := by
  rw [show (15:ℕ) = 3 * 5 by norm_num, Nat.factorization_mul (by decide) (by decide),
    (show Nat.Prime 3 by decide).factorization,(show Nat.Prime 5 by decide).factorization]
  simp

theorem chi_eq {a : ℕ} (ha : tagged a) (i : Fin 4) : chi i a = chi i 15 := by
  rw [chi_expand,chi_expand,ha.1,ha.2, at15.1, at15.2]

theorem chi_avg (a : ℕ) : ∑ i : Fin 4, chi i a * chi i 15 = if tagged a then 4 else 0 := by
  have h₃ : a.factorization 3 % 2 = 0 ∨ a.factorization 3 % 2 = 1 := by omega
  have h₅ : a.factorization 5 % 2 = 0 ∨ a.factorization 5 % 2 = 1 := by omega
  simp only [chi_expand, at15.1, at15.2]
  rcases h₃ with h₃ | h₃ <;> rcases h₅ with h₅ | h₅ <;>
    simp only [tagged,h₃,h₅] <;> norm_num [Fin.sum_univ_succ]

end TriangleN05c

namespace TriangleN05c

theorem wave_size (t : ℝ) (a : ℕ) : ‖phase t a‖ = 1 := by
  rw [phase, mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal]

private theorem approximate_odd (S : Finset ℕ)
    (hs : ∀ a ∈ S, IsPrimePow a ∧ 2 < a.minFac)
    (hinj : Set.InjOn Nat.minFac (S : Set ℕ)) (s : ℕ → ℝ)
    (hsign : ∀ a ∈ S, |s a| = 1) (L ε : ℝ) (he : 0 < ε) :
    ∃ T : ℝ, L ≤ T ∧ phase T 2 = 1 ∧ ∀ a ∈ S, ‖phase T a - (s a:ℂ)‖ ≤ ε := by
  classical
  let α := fun i : ↥S => Real.log (i.val : ℝ) / Real.log 2
  let θ := fun i : ↥S => if s i.val = 1 then (0:ℝ) else 1/2
  have hp : 0 < Real.pi := Real.pi_pos
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨q,z,hq,hz⟩ :=
    Conjectures.EmberEdisonNumberTheory.OeisErdos291KroneckerApproximation
      α θ (by convert logs_option S hs hinj using 1; funext j; cases j <;> rfl) (ε/(2*Real.pi)) (by positivity)
      ⌈L * Real.log 2 / (2*Real.pi)⌉₊
  let T := q * (2*Real.pi) / Real.log 2
  refine ⟨T, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hl).mpr
    apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mp
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hq.le)
  · have e : Complex.I * (T : ℂ) * (Real.log (2:ℝ) : ℂ) = (q:ℂ) * (2*Real.pi*Complex.I) := by
      have hnl : ((Real.log 2:ℝ):ℂ) ≠ 0 := by exact_mod_cast hl.ne'
      dsimp only [T]
      push_cast
      field_simp
    rw [phase, Nat.cast_ofNat, e, Complex.exp_nat_mul_two_pi_mul_I]
  intro a ha
  let i : ↥S := ⟨a,ha⟩
  let x := (q * α i - z i - θ i) * (2*Real.pi)
  have hx : |x| ≤ ε := by
    dsimp only [x]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact ((lt_div_iff₀ (by positivity)).mp (hz i)).le
  have hθ : Complex.exp (Complex.I * (θ i : ℂ) * (2*Real.pi)) = (s a:ℂ) := by
    by_cases h : s a = 1
    · simp [θ,i,h]
    have ha' : s a = -1 := by
      have h' := hsign a ha
      rw [abs_eq (by norm_num)] at h'
      exact h'.resolve_left h
    have he' : θ i = 1/2 := ite_eq_right h
    rw [he', ha']
    push_cast
    rw [show Complex.I * (1/2) * (2*Real.pi) = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have heq : phase T a = Complex.exp (Complex.I * (x : ℂ)) * (s a:ℂ) := by
    rw [phase, ← hθ, ← Complex.exp_add]
    conv => rhs; rw [← mul_one (Complex.exp _), ← Complex.exp_int_mul_two_pi_mul_I (z i),
      ← Complex.exp_add]
    congr 1
    dsimp only [x,T,α,i]
    push_cast
    ring
  rw [heq, ← sub_one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hsign a ha, mul_one]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)).trans (by simpa using hx)

private theorem sign_mul (i : Fin 4) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    chi i (a*b) = chi i a * chi i b := by
  unfold chi
  rw [Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply,Finsupp.add_apply,←pow_add]
  congr 1
  ring

private theorem sign_extend (i : Fin 4) (N : ℕ) (ε T : ℝ) (he : 0 < ε)
    (h : ∀ p : ℕ, p.Prime → p ≤ N → ‖phase T p - (chi i p:ℂ)‖ ≤ ε)
    (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ N) :
    ‖phase T a - (chi i a:ℂ)‖ ≤ a * ε := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases ho : a = 1
    · subst a
      simpa [phase,chi] using he.le
    by_cases hp : a.Prime
    · exact (h a hp ha').trans (le_mul_of_one_le_left he.le (by exact_mod_cast ha))
    obtain ⟨b,c,hb,hc,e⟩ := (Nat.not_prime_iff_exists_mul_eq (show 2 ≤ a by omega)).mp hp
    have hb1 : 2 ≤ b := by
      by_contra! hlt
      interval_cases b <;> simp at e <;> omega
    have hc1 : 2 ≤ c := by
      by_contra! hlt
      interval_cases c <;> simp at e <;> omega
    have hi := ih b hb (by omega) (by omega)
    have hj := ih c hc (by omega) (by omega)
    have hbc : b + c ≤ a := by nlinarith only [e,hb1,hc1]
    have hb0 : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hc0 : 0 < (c:ℝ) := by exact_mod_cast (by omega : 0 < c)
    have pe : phase T a = phase T b * phase T c := by
      rw [← e, phase, Nat.cast_mul, Real.log_mul hb0.ne' hc0.ne', Complex.ofReal_add,
        mul_add,Complex.exp_add]
      rfl
    have se : chi i a = chi i b * chi i c := e ▸ sign_mul i b c (by omega) (by omega)
    rw [pe, se, Complex.ofReal_mul]
    calc
      _ = ‖(phase T b - (chi i b:ℂ)) * phase T c +
          (chi i b:ℂ) * (phase T c - (chi i c:ℂ))‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ (b:ℝ) * ε + c * ε := by
        rw [norm_mul,norm_mul,wave_size,Complex.norm_real,Real.norm_eq_abs,chi_abs,mul_one,one_mul]
        exact add_le_add hi hj
      _ ≤ _ := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbc) he.le

theorem sign_times (rh : RiemannHypothesis) (N : ℕ) (L ε : ℝ) (he : 0 < ε) :
    ∃ T γ : Fin 4 → ℝ, (∀ i, L ≤ T i ∧ T i ≤ γ i ∧ γ i ≤ T i + 100 ∧
      riemannZeta ((1/2:ℂ)+Complex.I*(γ i:ℂ))=0) ∧
    ∀ i (a : ℕ), 1 ≤ a → a ≤ N → ‖phase (T i) a - (chi i a : ℂ)‖ ≤ ε := by
  let S := (Finset.range (N+1)).filter (fun p : ℕ => p.Prime ∧ 2 < p)
  have hm {p : ℕ} (hp : p ∈ S) : p.Prime ∧ 2 < p := (Finset.mem_filter.mp hp).2
  have hs (p : ℕ) (hp : p ∈ S) : IsPrimePow p ∧ 2 < p.minFac := by
    refine ⟨(isPrimePow_nat_iff p).mpr ⟨p,1,(hm hp).1,by decide,pow_one _⟩,?_⟩
    rw [(hm hp).1.minFac_eq]
    exact (hm hp).2
  have hinj : Set.InjOn Nat.minFac (S : Set ℕ) := by
    intro a ha b hb hab
    rwa [(hm ha).1.minFac_eq,(hm hb).1.minFac_eq] at hab
  let δ := ε / ((N:ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  choose T ht h₂ hm' using fun i : Fin 4 =>
    approximate_odd S hs hinj (chi i) (fun p _ => chi_abs p i) (max L (Real.exp 20)) δ hd
  choose γ hl hu hz using fun i => TriangleZeroN05c.short_zeros rh ((le_max_right _ _).trans (ht i))
  refine ⟨T,γ,(fun i => ⟨(le_max_left _ _).trans (ht i), hl i, hu i, hz i⟩),?_⟩
  intro i a ha ha'
  have base (p : ℕ) (hp : p.Prime) (hpn : p ≤ N) : ‖phase (T i) p - (chi i p:ℂ)‖ ≤ δ := by
    rcases hp.two_le.eq_or_lt with e|hlt
    · subst p
      have hz : chi i 2 = 1 := by
        rw [chi, Nat.prime_two.factorization]
        simp
      rw [h₂,hz,Complex.ofReal_one,sub_self,norm_zero]
      exact hd.le
    exact hm' i p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp,hlt⟩)
  refine (sign_extend i N δ (T i) hd base a ha ha').trans ?_
  unfold δ
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith only [he, Nat.cast_le (α:=ℝ) |>.mpr ha']

end TriangleN05c

namespace TriangleN05c
open Finset

theorem tag_zero {a : ℕ} (ha : tagged a) : ArithmeticFunction.vonMangoldt a = 0 := by
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
  intro h
  obtain ⟨p,k,hp,_,rfl⟩ := (isPrimePow_nat_iff a).mp h
  unfold tagged at ha
  rw [hp.factorization_pow] at ha
  by_cases hp3 : p = 3
  · subst p
    simpa using ha.2
  · simpa [Finsupp.single_eq_of_ne (Ne.symm hp3)] using ha.1

theorem tag_ap (k : ℕ) : tagged (225*k+15) := by
  have h3 : ¬3 ∣ 15*k+1 := by omega
  have h5 : ¬5 ∣ 15*k+1 := by omega
  rw [tagged,show 225*k+15=15*(15*k+1) by ring,
    Nat.factorization_mul (by decide) (by omega),Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h3,Nat.factorization_eq_zero_of_not_dvd h5,
    show (15:ℕ)=3*5 by decide,Nat.factorization_mul (by decide) (by decide),
    (show Nat.Prime 3 by decide).factorization,(show Nat.Prime 5 by decide).factorization]
  simp

theorem tag_many {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) :
    ∃ S : Finset ℕ, (∀ a ∈ S, a ∈ window N ∧ 2*a ≤ N ∧ tagged a) ∧
      (N:ℝ)^(9/10:ℝ)/1000 ≤ (S.card:ℝ) := by
  let x : ℝ := N
  let R : ℝ := x^(9/10:ℝ)
  have hx : 1001 ≤ x := by
    change Real.exp 1000 ≤ x at hN
    linarith [Real.add_one_le_exp (1000:ℝ)]
  have xp : 0 < x := by linarith
  have hlog : 1000 ≤ Real.log x := by
    rw [← Real.log_exp 1000]
    exact Real.log_le_log (Real.exp_pos _) hN
  have hR : 3600 ≤ R := by
    have h450 : (451:ℝ) ≤ Real.exp 450 := by linarith [Real.add_one_le_exp (450:ℝ)]
    have h900 : (3600:ℝ) ≤ Real.exp 900 := by
      rw [show (900:ℝ)=450+450 by norm_num,Real.exp_add]
      exact (by norm_num : (3600:ℝ) ≤ 451*451).trans
        (mul_le_mul h450 h450 (by norm_num) (Real.exp_pos _).le)
    change 3600 ≤ x^(9/10:ℝ)
    rw [Real.rpow_def_of_pos xp]
    exact h900.trans (Real.exp_le_exp.mpr (by linarith))
  have hstart : 0 ≤ start N := by
    unfold start
    apply mul_nonneg (by positivity)
    exact sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ x by linarith) (by norm_num))
  have hlen : x/2 - start N = R/2 := by
    have hfactor : R = x * x^(-1/10:ℝ) := by
      change x^(9/10:ℝ) = _
      calc
        _ = x^(1+(-1/10:ℝ)) := by norm_num
        _ = _ := by rw [Real.rpow_add xp,Real.rpow_one]
    rw [hfactor]
    change x/2 - x/2*(1-x^(-1/10:ℝ)) = _
    ring
  let l := start N / 225
  let u := x / 450 - 1
  have hl : 0 ≤ l := by unfold l; positivity
  have hu : 0 ≤ u := by dsimp [u]; linarith
  let lo := ⌈l⌉₊
  let hi := ⌊u⌋₊
  have hlo : l ≤ (lo:ℝ) := Nat.le_ceil l
  have hlo' : (lo:ℝ) < l+1 := Nat.ceil_lt_add_one hl
  have hhi : (hi:ℝ) ≤ u := Nat.floor_le hu
  have hhi' : u < (hi:ℝ)+1 := Nat.lt_floor_add_one u
  have hwidth : u-l = R/450-1 := by dsimp [u,l]; linarith
  have hcount : R/1000 ≤ (hi:ℝ)+1-(lo:ℝ) := by linarith
  have hlhi : lo ≤ hi+1 := by
    exact_mod_cast (show (lo:ℝ) ≤ (hi:ℝ)+1 by linarith)
  let f : ℕ ↪ ℕ := ⟨fun k => 225*k+15,by intro a b h; change 225*a+15=225*b+15 at h; omega⟩
  let S := (Ico lo (hi+1)).map f
  refine ⟨S,?_,?_⟩
  · intro a ha
    obtain ⟨k,hk,rfl⟩ := mem_map.mp ha
    have hklo : (lo:ℝ) ≤ (k:ℝ) := by exact_mod_cast (mem_Ico.mp hk).1
    have hkhi : (k:ℝ) ≤ (hi:ℝ) := by
      exact_mod_cast (Nat.lt_succ_iff.mp (mem_Ico.mp hk).2)
    have hk1 : start N ≤ ((f k:ℕ):ℝ) := by
      change start N ≤ ((225*k+15:ℕ):ℝ)
      push_cast
      dsimp [l] at hlo
      linarith
    have hk2 : 2*f k ≤ N := by
      have hh : (2:ℝ)*((f k:ℕ):ℝ) ≤ (N:ℝ) := by
        change (2:ℝ)*((225*k+15:ℕ):ℝ) ≤ x
        push_cast
        dsimp [u] at hhi
        linarith
      exact_mod_cast hh
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,by omega⟩,hk1⟩,hk2,tag_ap k⟩
    change 1 ≤ 225*k+15
    omega
  · change R/1000 ≤ ((Finset.card ((Ico lo (hi+1)).map f):ℕ):ℝ)
    rw [card_map,Nat.card_Ico,Nat.cast_sub hlhi,Nat.cast_add,Nat.cast_one]
    exact hcount

end TriangleN05c

namespace TriangleN05c

noncomputable def cf (N a : ℕ) : ℝ :=
  let θ := 2 * Real.pi / Real.log ((N:ℝ)/2) * Real.log (a:ℝ)
  if θ-2*Real.pi = 0 then 1 else Real.sin ((θ-2*Real.pi)/2) / ((θ-2*Real.pi)/2)

private theorem cf_eq_sinc (N a : ℕ) :
    cf N a = Real.sinc ((angle N a - 2 * Real.pi) / 2) := by
  simp only [cf,angle,Real.sinc_apply,div_eq_zero_iff,OfNat.ofNat_ne_zero,or_false]

private theorem window_log_ratio {N a : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ))
    (ha : a ∈ window N) :
    |Real.log (a:ℝ) / Real.log ((N:ℝ)/2) - 1| ≤ 2/990 := by
  obtain ⟨haL,haU⟩ := win_range hN ha
  have hNpos := (Real.exp_pos 1000).trans_le hN
  have ha0 : 0 < (a:ℝ) := (show (0:ℝ) < (N:ℝ)/3 by positivity).trans_le haL
  have hlogN : 1000 ≤ Real.log (N:ℝ) := (Real.le_log_iff_exp_le hNpos).mpr hN
  have h2l : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h2u : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have h3u : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]
  let L := Real.log ((N:ℝ)/2)
  have hL : L = Real.log (N:ℝ) - Real.log 2 := Real.log_div hNpos.ne' (by norm_num)
  have hLmin : 999 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hL_a : Real.log (N:ℝ) - Real.log 3 ≤ Real.log (a:ℝ) := by
    rw [← Real.log_div hNpos.ne' (by norm_num)]
    exact Real.log_le_log (by positivity) haL
  have hU_a := Real.log_le_log ha0 haU
  have hdiff : |Real.log (a:ℝ) - L| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  change |Real.log (a:ℝ) / L - 1| ≤ 2/990
  rw [show Real.log (a:ℝ) / L - 1 = (Real.log (a:ℝ)-L)/L by field_simp,
    abs_div,abs_of_pos hL0]
  exact (div_le_iff₀ hL0).mpr (by linarith)

private theorem sinc_ge_half {t : ℝ} (ht : |t| ≤ Real.pi/2) :
    (1/2:ℝ) ≤ Real.sinc t := by
  wlog h : 0 ≤ t generalizing t
  · simpa only [Real.sinc_neg] using
      this (t:=-t) (by simpa only [abs_neg] using ht) (by linarith)
  rcases h.eq_or_lt with rfl | h
  · norm_num
  have ht' : t ≤ Real.pi/2 := by simpa only [abs_of_pos h] using ht
  have hj : 2/Real.pi ≤ Real.sin t / t :=
    (le_div_iff₀ h).mpr (Real.mul_le_sin h.le ht')
  have hh : (1/2:ℝ) ≤ 2/Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  rw [Real.sinc_of_ne_zero h.ne']
  exact hh.trans hj

theorem cf_bounds {N a : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) (ha : a ∈ window N) :
    1/2 ≤ cf N a ∧ cf N a ≤ 1 := by
  rw [cf_eq_sinc]
  refine ⟨sinc_ge_half ?_,Real.sinc_le_one _⟩
  rw [show (angle N a - 2*Real.pi)/2 =
      Real.pi * (Real.log (a:ℝ) / Real.log ((N:ℝ)/2) - 1) by unfold angle; ring,
    abs_mul,abs_of_pos Real.pi_pos]
  calc
    _ ≤ Real.pi * (1/2) :=
      mul_le_mul_of_nonneg_left ((window_log_ratio hN ha).trans (by norm_num)) Real.pi_pos.le
    _ = Real.pi / 2 := by ring

theorem pref_bounds {N a : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) (ha : a ∈ window N) :
    1/2 ≤ Real.sqrt (N:ℝ) / Real.sqrt (a:ℝ) * cf N a ∧
      Real.sqrt (N:ℝ) / Real.sqrt (a:ℝ) * cf N a ≤ 2 := by
  obtain ⟨haL,haU⟩ := win_range hN ha
  have hNpos := (Real.exp_pos 1000).trans_le hN
  have ha0 : 0 < (a:ℝ) := (show (0:ℝ) < (N:ℝ)/3 by positivity).trans_le haL
  have hs : 0 < Real.sqrt (a:ℝ) := Real.sqrt_pos.2 ha0
  have hL : 1 ≤ Real.sqrt (N:ℝ) / Real.sqrt (a:ℝ) := by
    rw [le_div_iff₀ hs,one_mul]
    exact Real.sqrt_le_sqrt haU
  have hU : Real.sqrt (N:ℝ) / Real.sqrt (a:ℝ) ≤ 2 := by
    rw [div_le_iff₀ hs, Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt ha0.le]
    linarith
  obtain ⟨hcL,hcU⟩ := cf_bounds hN ha
  refine ⟨?_,?_⟩
  · simpa only [one_mul] using mul_le_mul hL hcL (by norm_num) (by linarith)
  · simpa only [mul_one] using mul_le_mul hU hcU (by linarith) (by norm_num)

end TriangleN05c

namespace TriangleN05c
open Real

theorem large_data {N : ℕ} (hN : exp 1000 ≤ (N:ℝ)) :
    1000 ≤ log (N:ℝ) ∧
    log (N:ℝ) * (1000 * (N:ℝ)^(-1/10:ℝ)) ≤ 1/10^16 ∧
    (N:ℝ) * log (N:ℝ)^3 ≤ ((N:ℝ)^(9/10:ℝ)/100000)^2 := by
  have hn : 0 < (N:ℝ) := (exp_pos 1000).trans_le hN
  have hl := (le_log_iff_exp_le hn).mpr hN
  let s := exp (log (N:ℝ)/20)
  have hs : 0 < s := exp_pos _
  have hs' : 10^21 ≤ s := by
    calc
      (10:ℝ)^21 ≤ (27/10:ℝ)^50 := by norm_num
      _ ≤ (exp 1)^50 := by gcongr; linarith [exp_one_gt_d9]
      _ = exp (50:ℝ) := by rw [← exp_nat_mul]; norm_num
      _ ≤ s := exp_le_exp.mpr (by linarith)
  have hlog : log (N:ℝ) ≤ 20 * s := by
    unfold s
    linarith [add_one_le_exp (log (N:ℝ)/20)]
  have hi : (N:ℝ)^(-1/10:ℝ) = 1 / s^2 := by
    rw [rpow_def_of_pos hn, show log (N:ℝ) * (-1/10) = -(2 * (log (N:ℝ)/20)) by ring,
      exp_neg, one_div]
    unfold s
    rw [← exp_nat_mul]
    norm_num
  have hx : (N:ℝ) = s^20 := by
    unfold s
    rw [← exp_nat_mul, show ((20:ℕ):ℝ) * (log (N:ℝ)/20) = log (N:ℝ) by push_cast; ring, exp_log hn]
  have hy : (N:ℝ)^(9/10:ℝ) = s^18 := by
    unfold s
    rw [rpow_def_of_pos hn, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  refine ⟨hl, ?_, ?_⟩
  · rw [hi]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hs' hs.le]
  · have h0 : 0 ≤ log (N:ℝ) := by linarith
    calc
      _ ≤ (N:ℝ) * (20*s)^3 := by gcongr
      _ = s^23 * 8000 := by rw [hx]; ring
      _ ≤ s^23 * (s^13/100000^2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h := pow_le_pow_right₀ (by linarith : 1 ≤ s) (by decide : 1 ≤ (13:ℕ))
        rw [pow_one] at h
        linarith
      _ = _ := by rw [hy]; ring

theorem weight_bound {N a : ℕ} (hN : exp 1000 ≤ (N:ℝ)) (ha : a ∈ window N) :
    |1 - ArithmeticFunction.vonMangoldt a| ≤ log (N:ℝ) := by
  have h1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  have hp : 0 < (a:ℝ) := by exact_mod_cast (by omega : 0 < a)
  have h2 := (ArithmeticFunction.vonMangoldt_le_log (n:=a)).trans (log_le_log hp (win_range hN ha).2)
  exact abs_le.mpr ⟨by linarith, by linarith [(large_data hN).1, ArithmeticFunction.vonMangoldt_nonneg (n:=a)]⟩

end TriangleN05c

namespace TriangleN05c

private theorem log_ratio {a x ε : ℝ} (hx : 0 < x) (hε : 0 < ε)
    (hε' : ε ≤ 1/2) (ha : x/2 * (1-ε) ≤ a) (hb : x/2 * (1-ε) ≤ x-a) :
    |Real.log (2*a/x)| ≤ 2*ε := by
  have hlo : 1-ε ≤ 2*a/x := (le_div_iff₀ hx).mpr (by linarith only [ha])
  have hhi : 2*a/x ≤ 1+ε := (div_le_iff₀ hx).mpr (by linarith only [hb])
  have hp : 0 < 2*a/x := by linarith
  have h : (2*a/x)⁻¹ ≤ 1+2*ε := by
    apply (inv_le_iff_one_le_mul₀ hp).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlo (show 0 ≤ 1+2*ε by positivity)]
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  exact abs_le.mpr ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos hp]⟩

private theorem move (u ε γ T : ℝ) (h1 : T ≤ γ) (h2 : γ ≤ T+100)
    (hu : |u| ≤ 2*ε) :
    ‖Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ)) -
      Complex.exp (Complex.I * (T : ℂ) * (u : ℂ))‖ ≤ 200*ε := by
  let Y := Complex.exp (Complex.I * (T:ℂ) * (u:ℂ))
  have hn : ‖Y‖ = 1 := by
    dsimp [Y]
    rw [mul_assoc,← Complex.ofReal_mul,Complex.norm_exp_I_mul_ofReal]
  have h : Complex.exp (Complex.I * (γ : ℂ) * (u : ℂ)) =
      Complex.exp (Complex.I * (((γ-T)*u : ℝ):ℂ)) * Y := by
    unfold Y
    rw [← Complex.exp_add,Complex.ofReal_mul,Complex.ofReal_sub]
    congr 1
    ring
  rw [h,← sub_one_mul,norm_mul,hn,mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith only [mul_le_mul (show γ-T ≤ 100 by linarith) hu (abs_nonneg _) (by norm_num)]

private theorem phase_quotient {a D : ℕ} (ha : 0 < (a:ℝ)) (hD : 0 < (D:ℝ))
    (i : Fin 4) (T ε : ℝ)
    (h₁ : ‖phase T a - (chi i a:ℂ)‖ ≤ ε) (h₂ : ‖phase T D - (chi i D:ℂ)‖ ≤ ε) :
    ‖Complex.exp (Complex.I * (T:ℂ) * (Real.log ((a:ℝ)/D):ℂ)) -
      (chi i a:ℂ) * (chi i D:ℂ)‖ ≤ 2*ε := by
  let z := (chi i a:ℂ) * (chi i D:ℂ)
  let E := Complex.exp (Complex.I * (T:ℂ) * (Real.log ((a:ℝ)/D):ℂ))
  have hz : ‖z‖ = 1 := by
    simp only [z,norm_mul,Complex.norm_real,Real.norm_eq_abs,chi_abs,one_mul]
  have hχ : z * (chi i D:ℂ) = chi i a := by
    have ht : chi i D * chi i D = 1 := by
      rw [←sq,←sq_abs,chi_abs,one_pow]
    unfold z
    rw [mul_assoc,←Complex.ofReal_mul,ht,Complex.ofReal_one,mul_one]
  have hE : E * phase T D = phase T a := by
    unfold E
    rw [phase,phase,←Complex.exp_add,Real.log_div ha.ne' hD.ne',
      Complex.ofReal_sub]
    congr 1
    ring
  change ‖E-z‖ ≤ _
  calc
    _ = ‖(E-z) * phase T D‖ := by rw [norm_mul,wave_size,mul_one]
    _ = ‖phase T a - z*phase T D‖ := by rw [sub_mul,hE]
    _ ≤ ‖phase T a - (chi i a:ℂ)‖ + ‖(chi i a:ℂ) - z*phase T D‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε + ε := by
      refine add_le_add h₁ ?_
      rw [← hχ,← mul_sub,norm_mul,hz,one_mul,norm_sub_rev]
      exact h₂
    _ = _ := by ring

theorem align (rh : RiemannHypothesis) {N D : ℕ} (hD : tagged D) (hne : N = 2*D)
    (hN : Real.exp 1000 ≤ (N:ℝ)) :
    ∃ γ : Fin 4 → ℝ,
      (∀ i, (N:ℝ)^(1/4:ℝ) < γ i ∧ riemannZeta ((1/2:ℂ)+Complex.I*(γ i:ℂ))=0) ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ N → start N ≤ a → start N ≤ (N:ℝ)-a →
        ‖(∑ i : Fin 4, Complex.exp (Complex.I * (γ i:ℂ) * (Real.log (2*(a:ℝ)/N):ℂ))) -
          (if tagged a then 4 else 0)‖ ≤ 1000 * (N:ℝ)^(-1/10:ℝ) := by
  let ε := (N:ℝ)^(-1/10:ℝ)
  have hnp := (Real.exp_pos _).trans_le hN
  have hdp : 0 < (D:ℝ) := by
    rw [hne,Nat.cast_mul,Nat.cast_ofNat] at hnp
    linarith
  have hd' : 1 ≤ D := Nat.cast_pos.mp hdp
  have he : 0 < ε := Real.rpow_pos_of_pos hnp _
  have he' : ε ≤ 1/2 := by
    have hl : 1000 ≤ Real.log N := by simpa using Real.log_le_log (Real.exp_pos _) hN
    unfold ε
    rw [Real.rpow_def_of_pos hnp,show Real.log N * (-1/10) = -(Real.log N/10) by ring,
      Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith [Real.add_one_le_exp (Real.log N/10)])
  obtain ⟨T,γ,hγ,ht⟩ := sign_times rh N ((N:ℝ)^(1/4:ℝ)+1) ε he
  refine ⟨γ, fun i => ⟨by linarith only [(hγ i).1,(hγ i).2.1],(hγ i).2.2.2⟩,?_⟩
  intro a ha ha' hlo hhi
  have hpa : 0 < (a:ℝ) := Nat.cast_pos.mpr ha
  have hu := log_ratio hnp he he' hlo hhi
  have hf : 2*(a:ℝ)/N = (a:ℝ)/D := by
    rw [hne,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  have havg : (∑ i : Fin 4, (chi i a:ℂ)*(chi i D:ℂ)) =
      if tagged a then 4 else 0 := by
    have h := congrArg Complex.ofReal (chi_avg a)
    simpa only [chi_eq hD, Complex.ofReal_sum,Complex.ofReal_mul,apply_ite Complex.ofReal,
      Complex.ofReal_ofNat,Complex.ofReal_zero] using h
  rw [← havg,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _i : Fin 4, 202*ε) (Finset.sum_le_sum (fun i _ => ?_)) ?_
  · refine (norm_sub_le_norm_sub_add_norm_sub _
      (Complex.exp (Complex.I * (T i:ℂ) * (Real.log (2*(a:ℝ)/N):ℂ))) _).trans ?_
    have hm := move _ _ _ _ (hγ i).2.1 (hγ i).2.2.1 hu
    have hp := phase_quotient hpa hdp i (T i) ε (ht i a ha ha') (ht i D hd' (by omega))
    rw [←hf] at hp
    linarith only [hm,hp]
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    change 4*(202*ε) ≤ 1000*ε
    linarith only [he]

end TriangleN05c

namespace TriangleN05c
open Real
noncomputable section

def xw (N a : ℕ) (γ : Fin 4 → ℝ) : ℂ :=
  ∑ i : Fin 4, Complex.exp (Complex.I * (γ i:ℂ) * (Real.log (2*(a:ℝ)/N):ℂ))

def phi (N : ℕ) (γ : Fin 4 → ℝ) (a : ℕ) : ℂ :=
  -(1 / (Real.sqrt (a:ℝ) : ℂ)) * (cf N a : ℂ) *
    (∑ i : Fin 4, ((Real.sqrt (N:ℝ)/32:ℝ):ℂ) *
      Complex.exp (Complex.I * (γ i:ℂ) * (Real.log (2*(a:ℝ)/N):ℂ)))

def mu (a : ℕ) : ℝ := ArithmeticFunction.vonMangoldt a - 1

def target (N a : ℕ) : ℝ :=
  if tagged a then (Real.sqrt (N:ℝ) / Real.sqrt (a:ℝ) * cf N a)/8 else 0

def aligned (N : ℕ) (γ : Fin 4 → ℝ) : Prop :=
  ∀ a : ℕ, 1 ≤ a → a ≤ N → start N ≤ a → start N ≤ (N:ℝ)-a →
    ‖xw N a γ - (if tagged a then 4 else 0)‖ ≤ 1000 * (N:ℝ)^(-1/10:ℝ)

theorem phi_eq (N : ℕ) (γ : Fin 4 → ℝ) (a : ℕ) :
    phi N γ a = -((Real.sqrt (N:ℝ) / Real.sqrt (a:ℝ) * cf N a /32 : ℝ):ℂ) * xw N a γ := by
  rw [phi, ← Finset.mul_sum, xw]
  push_cast
  ring

theorem one_point {N a : ℕ} {γ : Fin 4 → ℝ} (hN : Real.exp 1000 ≤ (N:ℝ))
    (hc : aligned N γ) (ha : a ∈ window N) (hu : start N ≤ (N:ℝ)-a)
    (w : ℝ) (hw : w = mu a ∨ w = -1) :
    ‖(w:ℂ) * phi N γ a - (target N a:ℂ)‖ ≤ 1/10^16 := by
  obtain ⟨hx,hy⟩ := Finset.mem_filter.mp ha
  obtain ⟨hla,hha⟩ := Finset.mem_Icc.mp hx
  have hg := hc a hla hha hy hu
  let r := Real.sqrt (N:ℝ) / Real.sqrt (a:ℝ) * cf N a / 32
  have hr : |r| ≤ 1 := by
    unfold r
    rw [abs_le]
    constructor <;> linarith [(pref_bounds hN ha).1,(pref_bounds hN ha).2]
  have hb : |w| ≤ log (N:ℝ) := by
    rcases hw with rfl|rfl
    · rw [mu,abs_sub_comm]
      exact weight_bound hN ha
    · rw [abs_neg,abs_one]
      linarith [(large_data hN).1]
  have heq : (target N a:ℂ) = (w:ℂ) * -(r:ℂ) * (if tagged a then 4 else 0) := by
    by_cases ht : tagged a
    · have : w = -1 := hw.elim (fun h => by rw [h,mu,tag_zero ht]; ring) id
      rw [this, target, ite_eq_left ht, ite_eq_left ht]
      unfold r
      push_cast
      ring
    · simp [target, ht]
  rw [heq,phi_eq,← mul_assoc,← mul_sub,norm_mul,norm_mul,norm_neg,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact le_trans (mul_le_mul (show |w| * |r| ≤ log (N:ℝ) from
    (mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans (by rwa [mul_one]))
    hg (norm_nonneg _) (by linarith [(large_data hN).1])) (large_data hN).2.1

end
end TriangleN05c

namespace TriangleN05c

open Finset

private theorem triangle_card {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) :
    ((Icc ⌈start N⌉₊ ⌊(N:ℝ) - start N⌋₊).card : ℝ) ≤ 2 * (N:ℝ)^(9/10:ℝ) := by
  have h1 : 1 ≤ (N:ℝ) := by linarith [Real.add_one_le_exp 1000]
  have hp : 0 < (N:ℝ) := by linarith
  have ht : 1 ≤ (N:ℝ)^(9/10:ℝ) := Real.one_le_rpow h1 (by norm_num)
  have hex : (N:ℝ) - 2 * start N = (N:ℝ)^(9/10:ℝ) := by
    rw [show (9/10:ℝ) = 1 + (-1 / 10 : ℝ) by norm_num, Real.rpow_add hp, Real.rpow_one]
    unfold start
    change (N:ℝ) - 2 * ((N:ℝ)/2 * (1 - (N:ℝ)^(-1 / 10:ℝ))) = _
    ring
  rw [Nat.card_Icc]
  by_cases hle : ⌈start N⌉₊ ≤ ⌊(N:ℝ) - start N⌋₊ + 1
  · rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
    have hf := Nat.floor_le (show 0 ≤ (N:ℝ) - start N by linarith)
    linarith [Nat.le_ceil (start N)]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero]
    linarith

theorem triangle_lower {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) (F : ℕ → ℕ → ℂ)
    (S : Finset ℕ) (hS : ∀ a ∈ S, a ∈ window N ∧ 2*a ≤ N)
    (hc : (N:ℝ)^(9/10:ℝ)/1000 ≤ (S.card:ℝ))
    (hl : ∀ a ∈ window N, ∀ b ∈ window N, a + b ≤ N → -(1/10^13:ℝ) ≤ (F a b).re)
    (hg : ∀ a ∈ S, ∀ b ∈ S, (1/2048:ℝ) ≤ (F a b).re) :
    ((N:ℝ)^(9/10:ℝ)/100000)^2 ≤
      ‖∑ a ∈ window N, ∑ b ∈ ((Finset.Icc 1 (N - a)).filter
        (fun b : ℕ => start N ≤ (b : ℝ))), F a b‖ := by
  let W (a : ℕ) := (Icc 1 (N - a)).filter (fun b : ℕ => start N ≤ (b:ℝ))
  let R := Icc ⌈start N⌉₊ ⌊(N:ℝ) - start N⌋₊
  let T : Finset (Σ _ : ℕ, ℕ) := (window N).sigma W
  let U : Finset (Σ _ : ℕ, ℕ) := S.sigma (fun _ => S)
  have hT : ∀ t ∈ T, t.1 ∈ window N ∧ t.2 ∈ window N ∧ t.1 + t.2 ≤ N := by
    intro t ht
    obtain ⟨ha, hb⟩ := mem_sigma.mp ht
    have haU := (mem_Icc.mp (mem_filter.mp ha).1).2
    obtain ⟨hbI,hbL⟩ := mem_filter.mp hb
    obtain ⟨hb',hbU⟩ := mem_Icc.mp hbI
    exact ⟨ha, mem_filter.mpr ⟨mem_Icc.mpr ⟨hb', by omega⟩, hbL⟩, by omega⟩
  have hsub : U ⊆ T := by
    intro t ht
    obtain ⟨ha,hb⟩ := mem_sigma.mp ht
    obtain ⟨ha', haU⟩ := hS _ ha
    obtain ⟨hb', hbU⟩ := hS _ hb
    exact mem_sigma.mpr ⟨ha', mem_filter.mpr ⟨mem_Icc.mpr
      ⟨(mem_Icc.mp (mem_filter.mp hb').1).1, by omega⟩, (mem_filter.mp hb').2⟩⟩
  have hsup : T ⊆ R.sigma (fun _ : ℕ => R) := by
    intro t ht
    obtain ⟨ha,hb,hab⟩ := hT t ht
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    have hab' : (t.1:ℝ) + t.2 ≤ N := by exact_mod_cast hab
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr ha', Nat.le_floor (by linarith)⟩,
      mem_Icc.mpr ⟨Nat.ceil_le.mpr hb', Nat.le_floor (by linarith)⟩⟩
  have hct : (T.card:ℝ) ≤ (2 * (N:ℝ)^(9/10:ℝ))^2 := by
    have h := card_le_card hsup
    rw [card_sigma R, sum_const, smul_eq_mul, ← sq] at h
    exact (show (T.card:ℝ) ≤ (R.card:ℝ)^2 by exact_mod_cast h).trans
      (pow_le_pow_left₀ (by positivity) (triangle_card hN) 2)
  have hcs := pow_le_pow_left₀ (by positivity) hc 2
  let f (t : Σ _ : ℕ, ℕ) := (F t.1 t.2).re
  have hmain : (S.card:ℝ)^2 * (1/2048:ℝ) ≤
      ∑ t ∈ T, (f t + 1/10^13) := by
    calc
      _ = ∑ _t ∈ U, (1/2048:ℝ) := by
        rw [sum_const, nsmul_eq_mul]
        unfold U
        rw [card_sigma, sum_const, smul_eq_mul]
        push_cast
        ring
      _ ≤ ∑ t ∈ U, (f t + 1/10^13) := by
        refine sum_le_sum fun t ht => ?_
        obtain ⟨ha,hb⟩ := mem_sigma.mp ht
        exact (hg _ ha _ hb).trans (le_add_of_nonneg_right (by positivity))
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg hsub ?_
        intro t ht _
        obtain ⟨ha,hb,hab⟩ := hT t ht
        exact neg_le_iff_add_nonneg.mp (hl _ ha _ hb hab)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hmain
  apply le_trans _ (Complex.re_le_norm _)
  simp_rw [Complex.re_sum]
  change _ ≤ ∑ a ∈ window N, ∑ b ∈ W a, (F a b).re
  rw [sum_sigma']
  change _ ≤ ∑ t ∈ T, f t
  linarith only [hmain, hcs, hct, sq_nonneg ((N:ℝ)^(9/10:ℝ))]

end TriangleN05c

namespace TriangleN05c
open Real
noncomputable section

theorem target_bounds {N a : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) (ha : a ∈ window N) :
    0 ≤ target N a ∧ target N a ≤ 1 ∧ (tagged a → 1/16 ≤ target N a) := by
  obtain ⟨h1,h2⟩ := pref_bounds hN ha
  unfold target
  split
  · exact ⟨by linarith,by linarith,fun _ => by linarith⟩
  · simp_all only [zero_le_one, le_refl, IsEmpty.forall_iff, and_self]

theorem product_lower {x y : ℂ} {u v : ℝ} (hp : 0 ≤ u) (hq : 0 ≤ v)
    (hu : u ≤ 1) (hv : v ≤ 1) (hx : ‖x - (u:ℂ)‖ ≤ 1/10^16)
    (hy : ‖y - (v:ℂ)‖ ≤ 1/10^16) :
    u*v - (1/10^13:ℝ) ≤ (x*y).re := by
  have hu' : ‖(u:ℂ)‖ ≤ 1 := by simpa [abs_of_nonneg hp] using hu
  have hv' : ‖(v:ℂ)‖ ≤ 1 := by simpa [abs_of_nonneg hq] using hv
  have hy2 : ‖y‖ ≤ 2 := by linarith [norm_le_norm_sub_add y (v:ℂ)]
  have he : ‖x*y - (u:ℂ)*(v:ℂ)‖ ≤ 1 / 10^13 := by
    have hx' := mul_le_mul hx hy2 (norm_nonneg _) (by norm_num)
    have hy' := mul_le_mul hu' hy (norm_nonneg _) (by norm_num)
    rw [show x*y - (u:ℂ)*(v:ℂ) = (x-u)*y + u*(y-v) by ring]
    exact (norm_add_le _ _).trans (by rw [norm_mul,norm_mul]; linarith)
  have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).1
  rw [Complex.sub_re,← Complex.ofReal_mul,Complex.ofReal_re] at hre
  linarith

def expr (w : ℕ → ℝ) (N : ℕ) (γ : Fin 4 → ℝ) (a b : ℕ) : ℂ :=
  ((mu a:ℂ) * phi N γ a) * ((w b:ℂ) * phi N γ b)

def full (w : ℕ → ℝ) (N : ℕ) (γ : Fin 4 → ℝ) : ℂ :=
  ∑ a ∈ window N, ∑ b ∈ ((Finset.Icc 1 (N - a)).filter
      (fun b : ℕ => start N ≤ (b : ℝ))), expr w N γ a b

end
end TriangleN05c

namespace TriangleN05c
open Real

theorem expr_lower {N a b : ℕ} {γ : Fin 4 → ℝ} {w : ℕ → ℝ}
    (hw : ∀ c, w c = mu c ∨ w c = -1) (hN : exp 1000 ≤ (N:ℝ)) (hc : aligned N γ)
    (ha : a ∈ window N) (hb : b ∈ window N) (hab : a+b ≤ N) :
    target N a * target N b - (1/10^13:ℝ) ≤ (expr w N γ a b).re := by
  have he : (a:ℝ)+(b:ℝ) ≤ N := by exact_mod_cast hab
  have hu : start N ≤ (N:ℝ)-a := by linarith [(Finset.mem_filter.mp hb).2]
  have hv : start N ≤ (N:ℝ)-b := by linarith [(Finset.mem_filter.mp ha).2]
  obtain ⟨hl,hr,_⟩ := target_bounds hN ha
  obtain ⟨hl',hr',_⟩ := target_bounds hN hb
  exact product_lower hl hl' hr hr' (one_point hN hc ha hu (mu a) (Or.inl rfl))
    (one_point hN hc hb hv (w b) (hw b))

theorem big (rh : RiemannHypothesis) (w : ℕ → ℝ) (hw : ∀ c, w c = mu c ∨ w c = -1)
    (N D : ℕ) (hD : tagged D) (hne : N = 2*D) (hN : Real.exp 1000 ≤ (N:ℝ)) :
    ∃ γ : Fin 4 → ℝ, (∀ i, (N:ℝ)^(1/4:ℝ) < γ i ∧
        riemannZeta ((1/2:ℂ)+Complex.I*(γ i:ℂ))=0) ∧
      (N:ℝ) * (Real.log (N:ℝ))^3 ≤ ‖full w N γ‖ := by
  obtain ⟨γ,hγ,ha⟩ := align rh hD hne hN
  obtain ⟨S,hS,hc⟩ := tag_many hN
  refine ⟨γ,hγ,(large_data hN).2.2.trans (triangle_lower hN (expr w N γ) S
    (fun a h => ⟨(hS a h).1,(hS a h).2.1⟩) hc ?_ ?_)⟩
  · intro a ha' b hb' hab
    exact le_trans (by linarith [mul_nonneg (target_bounds hN ha').1 (target_bounds hN hb').1]) (expr_lower hw hN ha ha' hb' hab)
  · intro a ha' b hb'
    obtain ⟨hwa, hla, hta⟩ := hS a ha'
    obtain ⟨hwb, hlb, htb⟩ := hS b hb'
    have hl := mul_le_mul ((target_bounds hN hwa).2.2 hta) ((target_bounds hN hwb).2.2 htb)
      (by norm_num) (target_bounds hN hwa).1
    exact le_trans (by linarith only [hl]) (expr_lower hw hN ha hwa hwb (by omega))

end TriangleN05c

namespace TriangleN05c

open Filter

theorem impossible (F : ℕ → (Fin 4 → ℝ) → ℂ)
    (hbig : ∀ (N D : ℕ), tagged D → N = 2*D → Real.exp 1000 ≤ (N:ℝ) →
      ∃ γ : Fin 4 → ℝ, (∀ i, (N:ℝ)^(1/4:ℝ) < γ i ∧
        riemannZeta ((1/2:ℂ)+Complex.I*(γ i:ℂ))=0) ∧
      (N:ℝ) * (Real.log (N:ℝ))^3 ≤ ‖F N γ‖)
    (hlim : ∀ (N : ℕ → ℕ) (γ : ℕ → Fin 4 → ℝ),
      Filter.Tendsto N Filter.atTop Filter.atTop → (∀ j, 16 ≤ N j) →
      (∀ j i, (N j:ℝ)^(1/4:ℝ) < γ j i ∧ riemannZeta ((1/2:ℂ)+Complex.I*(γ j i:ℂ))=0) →
      (∀ j, (∑ _i : Fin 4, Real.sqrt (N j:ℝ)/32) ≤ Real.sqrt (start (N j))/4) →
      Filter.Tendsto (fun j => ‖F (N j) (γ j)‖ / ((N j:ℝ)*(Real.log (N j:ℝ))^3))
        Filter.atTop (nhds 0)) : False := by
  let D (j : ℕ) := 225*(j+⌈Real.exp 1000⌉₊)+15
  let N (j : ℕ) := 2*D j
  have hN (j : ℕ) : Real.exp 1000 ≤ (N j:ℝ) := by
    refine (Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)
    unfold N D
    omega
  choose γ hz hu using fun j => hbig (N j) (D j) (tag_ap _) rfl (hN j)
  have ht : Tendsto N atTop atTop := tendsto_atTop.2 fun j =>
    (eventually_ge_atTop j).mono fun k hk => by unfold N D; omega
  have hmass (j : ℕ) :
      (∑ _i : Fin 4, Real.sqrt (N j:ℝ)/32) ≤ Real.sqrt (start (N j))/4 := by
    have hle : (N j:ℝ) ≤ 4*start (N j) := by
      linarith [(start_bounds (hN j)).2.1,Nat.cast_nonneg (α:=ℝ) (N j)]
    have h := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4 = 2 by norm_num] at h
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    linarith
  have h := hlim N γ ht (fun j => (start_bounds (hN j)).1) hz hmass
  obtain ⟨j,hj⟩ := ((tendsto_order.1 h).2 1 zero_lt_one).exists
  have hn : 0 < (N j:ℝ) := (Real.exp_pos _).trans_le (hN j)
  have hl : 0 < Real.log (N j:ℝ) :=
    (show (0:ℝ) < 1000 by norm_num).trans_le ((Real.le_log_iff_exp_le hn).mpr (hN j))
  have hd : 0 < (N j:ℝ)*(Real.log (N j:ℝ))^3 := by positivity
  exact (hu j).not_gt (by simpa only [one_mul] using (div_lt_iff₀ hd).mp hj)

end TriangleN05c

namespace TriangleN05c
noncomputable def fluctuation (N : ℕ) (γ : Fin 4 → ℝ) : ℂ :=
  2 * ∑ a ∈ window N, ∑ b ∈ ((Finset.Icc 1 (N - a)).filter
    (fun b : ℕ => start N ≤ (b : ℝ))),
      (mu a:ℂ) * phi N γ a * phi N γ b

theorem fluctuation_big (rh : RiemannHypothesis)
    (N D : ℕ) (hD : tagged D) (hne : N = 2*D) (hN : Real.exp 1000 ≤ (N:ℝ)) :
    ∃ γ : Fin 4 → ℝ, (∀ i, (N:ℝ)^(1/4:ℝ) < γ i ∧
        riemannZeta ((1/2:ℂ)+Complex.I*(γ i:ℂ))=0) ∧
      (N:ℝ) * (Real.log (N:ℝ))^3 ≤ ‖fluctuation N γ‖ := by

  obtain ⟨γ,hγ,hg⟩ := big rh (fun _ => -1) (fun _ => Or.inr rfl) N D hD hne hN
  have he : fluctuation N γ = 2 * -(full (fun _ => -1) N γ) := by
    unfold fluctuation full
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp [expr, mul_assoc]
  refine ⟨γ,hγ,?_⟩
  rw [he,norm_mul,norm_neg,Complex.norm_ofNat]
  exact hg.trans (by linarith [norm_nonneg (full (fun _ => -1) N γ)])

end TriangleN05c

theorem Conjectures.Cuts.Refute56e81445306cc24d186fccad : ¬ (RiemannHypothesis →
  ∀ (Nseq : ℕ → ℕ) (nseq : ℕ → ℕ) (γseq mseq : ∀ j : ℕ, Fin (nseq j) → ℝ),
    Filter.Tendsto Nseq Filter.atTop Filter.atTop →
    (∀ j : ℕ, 16 ≤ Nseq j) →
    (∀ j : ℕ, ∀ idx : Fin (nseq j), 0 ≤ mseq j idx ∧
      Real.rpow (Nseq j : ℝ) (1 / 4 : ℝ) < γseq j idx ∧
      riemannZeta ((1 / 2 : ℂ) + Complex.I * (γseq j idx : ℂ)) = 0) →
    (∀ j : ℕ,
      let x0 : ℝ := ((Nseq j : ℝ) / 2) * (1 - Real.rpow (Nseq j : ℝ) (-1 / 10 : ℝ))
      (∑ idx : Fin (nseq j), mseq j idx) ≤ Real.sqrt x0 / 4) →
    let z : ℕ → ℝ := fun a => ArithmeticFunction.vonMangoldt a - 1
    let linFluct : ℕ → ℂ := fun j =>
      let N : ℕ := Nseq j
      let Nr : ℝ := (N : ℝ)
      let x0 : ℝ := (Nr / 2) * (1 - Real.rpow Nr (-1 / 10 : ℝ))
      let δgrid : ℝ := 2 * Real.pi / Real.log (Nr / 2)
      let Z : ℝ → ℂ := fun y =>
        ∑ idx : Fin (nseq j), (mseq j idx : ℂ) *
          Complex.exp (Complex.I * (γseq j idx : ℂ) * (Real.log y : ℂ))
      let aM1 : ℝ → ℝ := fun a =>
        let θ : ℝ := δgrid * Real.log a
        if θ - 2 * Real.pi = 0 then 1
        else Real.sin ((θ - 2 * Real.pi) / 2) / ((θ - 2 * Real.pi) / 2)
      let φ : ℕ → ℂ := fun a => -(1 / (Real.sqrt (a : ℝ) : ℂ)) * (aM1 (a : ℝ) : ℂ) * Z (2 * (a : ℝ) / Nr)
      2 * ∑ a ∈ (Finset.Icc 1 N).filter (fun a : ℕ => x0 ≤ (a : ℝ)),
        ∑ b ∈ (Finset.Icc 1 (N - a)).filter (fun b : ℕ => x0 ≤ (b : ℝ)),
          (z a : ℂ) * φ a * φ b
    Filter.Tendsto
      (fun j : ℕ => ‖linFluct j‖ / ((Nseq j : ℝ) * (Real.log (Nseq j : ℝ)) ^ 3))
      Filter.atTop (nhds 0)) := by
  intro h
  refine TriangleN05c.impossible TriangleN05c.fluctuation (TriangleN05c.fluctuation_big riemannHypothesis) ?_
  intro N γ hN h16 hz hm
  exact h riemannHypothesis N (fun _ => 4) γ (fun j _ => Real.sqrt (N j:ℝ) / 32)
    hN h16 (fun j i => ⟨by positivity, hz j i⟩) hm
