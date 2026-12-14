import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.AreaMoment

/-!
# Joint short-frequency analysis for the circle and divisor errors
Use AreaMoment as a prerequisite.  This module proves simultaneous_sparse:
for any epsilon > 0, the two exact inequalities hold outside at most
480 X^(77/104) (1 + log X)^2 arguments up to X.  The theorem frozen_of_sparse_control
is conditional; no claim is made here that its residual hypothesis is proved.
-/

/- LowTwist -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

/- Derivative test adapted from the staged TopBandReduction.lean, now
valid for every real amplitude A>0 and every linear twist w. -/
private lemma inv_sq_twisted {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ => -1 / x ^ 2) (2 / t ^ 3) t := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    have h := (hasDerivAt_id t).mul (hasDerivAt_id t)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
    · simp [sq]
    · simp [id]; ring
  have h2 : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * t) / (t ^ 2) ^ 2) t :=
    h1.inv (pow_ne_zero 2 ht)
  have h3 := h2.neg
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
  · simp [neg_div]
  · field_simp [ht]

/-- Second-derivative van der Corput bound on a dyadic block of the hyperbola. -/
theorem vdc2_twisted {a b : ℕ} {A : ℝ} (w : ℝ) (hA : 0 < A) (ha : 2 ≤ a) (hab : a ≤ b)
    (hb2a : b ≤ 2 * a) :
    ‖∑ m ∈ Finset.Icc a b, e (A / (m:ℝ) + w*m)‖ ≤
      2600 * (Real.sqrt (A / (a : ℝ)) +
        (a : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt (A)) := by
  have ha0 : (0 : ℝ) < a := by positivity
  let f : ℝ → ℝ := fun t => A / t + w*t
  let d : ℝ → ℝ := fun t => A * (-1 / t ^ 2) + w
  let j : ℝ → ℝ := fun t => A * (2 / t ^ 3)
  have ht_bounds (t : ℝ) (ht : t ∈ Set.Icc (((a - 1 : ℕ) : ℝ)) (b : ℝ)) :
      (a : ℝ) / 2 ≤ t ∧ t ≤ 2 * (a : ℝ) := by
    have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have hlo : (a : ℝ) / 2 ≤ ((a - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ a)]
      push_cast
      linarith
    have hhi : (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hb2a
    exact ⟨hlo.trans ht.1, ht.2.trans hhi⟩
  have ht_pos (t : ℝ) (ht : t ∈ Set.Icc (((a - 1 : ℕ) : ℝ)) (b : ℝ)) : 0 < t := by
    linarith [(ht_bounds t ht).1]
  have hf : ∀ t ∈ Set.Icc (((a - 1 : ℕ) : ℝ)) (b : ℝ), HasDerivAt f (d t) t := fun t ht => by
    have h := ((hasDerivAt_id t).inv (ht_pos t ht).ne').const_mul (A)
    have hw := (hasDerivAt_id t).const_mul w
    have hh := h.add hw
    simp only [mul_one] at hh
    exact hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [f, div_eq_mul_inv])
  have hd : ∀ t ∈ Set.Icc (((a - 1 : ℕ) : ℝ)) (b : ℝ), HasDerivAt d (j t) t := fun t ht =>
    ((inv_sq_twisted (ht_pos t ht).ne').const_mul A).add_const w
  have hj : ContinuousOn j (Set.Icc (((a - 1 : ℕ) : ℝ)) (b : ℝ)) := by
    refine ContinuousOn.mul continuousOn_const ?_
    refine continuousOn_const.div (continuous_id.pow 3).continuousOn ?_
    intro t ht
    exact pow_ne_zero 3 (ht_pos t ht).ne'
  let lam₂ : ℝ := (1 / 4 : ℝ) * A / (a : ℝ) ^ 3
  have hlam : 0 < lam₂ := by dsimp [lam₂]; positivity
  have bounds : ∀ t ∈ Set.Icc (((a - 1 : ℕ) : ℝ)) (b : ℝ),
      lam₂ ≤ |j t| ∧ |j t| ≤ 64 * lam₂ := fun t ht => by
    obtain ⟨ht1, ht2⟩ := ht_bounds t ht
    have htp := ht_pos t ht
    have ht3_lo : (a : ℝ) ^ 3 / 8 ≤ t ^ 3 := by
      have h := pow_le_pow_left₀ (by positivity) ht1 3
      linarith [show ((a : ℝ) / 2) ^ 3 = (a : ℝ) ^ 3 / 8 by ring]
    have ht3_hi : t ^ 3 ≤ 8 * (a : ℝ) ^ 3 := by
      have h := pow_le_pow_left₀ htp.le ht2 3
      linarith [show (2 * (a : ℝ)) ^ 3 = 8 * (a : ℝ) ^ 3 by ring]
    have hj_pos : 0 < j t := by dsimp [j]; positivity
    rw [abs_of_pos hj_pos]
    have hj_eq : j t = 2 * A / t ^ 3 := by dsimp [j]; ring
    rw [hj_eq]
    constructor
    · dsimp [lam₂]
      rw [div_le_div_iff₀ (pow_pos ha0 3) (pow_pos htp 3)]
      nlinarith
    · have hrw : 64 * lam₂ = 16 * A / (a : ℝ) ^ 3 := by dsimp [lam₂]; ring
      rw [hrw, div_le_div_iff₀ (pow_pos htp 3) (pow_pos ha0 3)]
      nlinarith
  have hab' : (a - 1) + 1 ≤ b := by omega
  have H := vanDerCorput_second_deriv (a := a - 1) (b := b) hab' hlam
    (by norm_num : (1 : ℝ) ≤ 64) hf hd hj bounds
  have hIoc : Finset.Ioc (a - 1) b = Finset.Icc a b := by
    rw [← Finset.Icc_add_one_left_eq_Ioc, Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have he_eq : ∑ m ∈ Finset.Ioc (a - 1) b, Complex.exp (2 * Real.pi * (f (m : ℝ) : ℂ) * Complex.I) =
      ∑ m ∈ Finset.Icc a b, e (A / (m:ℝ) + w*m) := by
    rw [hIoc]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold e
    dsimp [f]
  rw [← he_eq]
  refine H.trans ?_
  rw [show (20 : ℝ) * 64 + 20 = 1300 by norm_num]
  have hba : (b : ℝ) - ((a - 1 : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ a)]
    push_cast
    have hba' : (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hb2a
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
    linarith
  have hlam1 : lam₂ ^ (1 / 2 : ℝ) =
      (1 / 2 : ℝ) * Real.sqrt (A) / ((a : ℝ) * Real.sqrt (a : ℝ)) := by
    rw [← Real.sqrt_eq_rpow]
    dsimp [lam₂]
    have hrw : (1 / 4 : ℝ) * A / (a : ℝ) ^ 3 =
        (A) / (4 * (a : ℝ) ^ 3) := by ring
    rw [hrw, Real.sqrt_div (by positivity)]
    have hden : Real.sqrt (4 * (a : ℝ) ^ 3) = 2 * ((a : ℝ) * Real.sqrt (a : ℝ)) := by
      have h4 : (4 : ℝ) * (a : ℝ) ^ 3 = (2 * (a : ℝ)) ^ 2 * (a : ℝ) := by ring
      rw [h4, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      ring
    rw [hden]
    ring
  have hlam2 : lam₂ ^ (-(1 / 2 : ℝ)) =
      2 * ((a : ℝ) * Real.sqrt (a : ℝ)) / Real.sqrt (A) := by
    rw [Real.rpow_neg hlam.le, hlam1, one_div, inv_div]
    ring
  have hterm1 : ((b : ℝ) - ((a - 1 : ℕ) : ℝ)) * lam₂ ^ (1 / 2 : ℝ) ≤
      Real.sqrt (A / (a : ℝ)) := by
    calc ((b : ℝ) - ((a - 1 : ℕ) : ℝ)) * lam₂ ^ (1 / 2 : ℝ)
        ≤ (2 * (a : ℝ)) * lam₂ ^ (1 / 2 : ℝ) := by gcongr
      _ = Real.sqrt (A) / Real.sqrt (a : ℝ) := by
          rw [hlam1]
          field_simp [ha0.ne']
      _ = Real.sqrt (A / (a : ℝ)) := (Real.sqrt_div (by positivity) (a : ℝ)).symm
  have hterm2 : lam₂ ^ (-(1 / 2 : ℝ)) =
      2 * ((a : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt (A)) := by
    rw [hlam2]
    have ha32 : (a : ℝ) ^ ((3 : ℝ) / 2) = (a : ℝ) * Real.sqrt (a : ℝ) := by
      calc (a : ℝ) ^ ((3 : ℝ) / 2) = (a : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 2) := by norm_num
        _ = (a : ℝ) ^ (1 : ℝ) * (a : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_add ha0 _ _
        _ = (a : ℝ) * Real.sqrt (a : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
    rw [ha32]
    ring
  have hnn1 : 0 ≤ Real.sqrt (A / (a : ℝ)) := Real.sqrt_nonneg _
  have hnn2 : 0 ≤ (a : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt (A) := by positivity
  linarith


theorem low_twist {N R a b n : ℕ} (s : Sector) (w : ℝ)
    (hN : 2 ≤ N) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt)
    (hn : 1 ≤ n) (hR : (N:ℝ)^((77:ℝ)/208) ≤ R) (hla : n*R ≤ a) :
    ‖∑ m ∈ Icc a b, e (((n:ℝ)*N/den s)/m + w*m)‖ ≤ 7800 * U N := by
  let A := (n:ℝ)*N/den s
  have hx : (0:ℝ)<N := by positivity
  have ha0 : (0:ℝ)<a := by positivity
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hd1,hd4⟩ := den_bounds s
  have hd : 0 < den s := by linarith
  have hu : 0 < U N := by unfold U;positivity
  have hA : 0 < A := by dsimp [A];positivity
  have hlead : Real.sqrt (A/a) ≤ U N := by
    have hm : (n:ℝ)*(N:ℝ)^((77:ℝ)/208) ≤ a :=
      (mul_le_mul_of_nonneg_left hR (by positivity : (0:ℝ) ≤ n)).trans (by exact_mod_cast hla)
    have hg : (n:ℝ) ≤ (a:ℝ)/(N:ℝ)^((77:ℝ)/208) :=
      (le_div_iff₀ (by positivity)).mpr hm
    calc
      _ ≤ Real.sqrt (((n:ℝ)*N)/a) := Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right (div_le_self (by positivity) hd1) ha0.le)
      _ ≤ Real.sqrt (((a:ℝ)/(N:ℝ)^((77:ℝ)/208))*N/a) := by gcongr
      _ = Real.sqrt ((N:ℝ)/(N:ℝ)^((77:ℝ)/208)) := by congr 1; field_simp
      _ = U N := by
        unfold U
        rw [Real.sqrt_eq_rpow]
        conv_lhs => lhs; lhs; rw [← Real.rpow_one (N:ℝ)]
        rw [← Real.rpow_sub hx, ← Real.rpow_mul hx.le]
        norm_num
  have ha' : (a:ℝ) ≤ (N:ℝ)^((1:ℝ)/2) := by
    rw [← Real.sqrt_eq_rpow]
    have haux := (Nat.pow_le_pow_left (hab.trans hcap) 2).trans (Nat.sqrt_le' N)
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast haux)
  have htail : (a:ℝ)^((3:ℝ)/2) / Real.sqrt A ≤ 2*U N := by
    have hden : (N:ℝ)^((1:ℝ)/2)/2 ≤ Real.sqrt A := by
      rw [← Real.sqrt_eq_rpow]
      have hh : (N:ℝ)/4 ≤ A := div_le_div₀ (by positivity)
        (le_mul_of_one_le_left hx.le hn1) hd hd4
      simpa only [Real.sqrt_div hx.le,show Real.sqrt 4 = 2 by norm_num] using Real.sqrt_le_sqrt hh
    calc
      _ ≤ ((N:ℝ)^((1:ℝ)/2))^((3:ℝ)/2) / ((N:ℝ)^((1:ℝ)/2)/2) :=
        div_le_div₀ (by positivity) (Real.rpow_le_rpow (by positivity) ha' (by norm_num))
          (by positivity) hden
      _ = 2*((N:ℝ)^((3:ℝ)/4)/(N:ℝ)^((1:ℝ)/2)) := by
        rw [← Real.rpow_mul hx.le,show ((1:ℝ)/2)*(3/2)=3/4 by norm_num]
        ring
      _ ≤ 2*U N := by
        rw [← Real.rpow_sub hx]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
          (by norm_num)
  exact (vdc2_twisted w hA ha hab hb).trans (by linarith only [hlead,htail])

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LowSectors -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

theorem ph4 (m j : ℕ) : ph 4 m j = ph 4 (m % 4) j := by
  let z := Complex.exp (2 * (Real.pi:ℂ) * Complex.I / (↑(4:ℕ):ℂ))
  have hz : IsPrimitiveRoot z 4 := Complex.isPrimitiveRoot_exp 4 (by norm_num)
  have hp : z^m = z^(m % 4) := by
    calc
      _ = z^(m % 4+4*(m/4)) := by rw [Nat.mod_add_div]
      _ = z^(m % 4) := by rw [pow_add,pow_mul,hz.pow_eq_one,one_pow,mul_one]
  rw [ph_power,ph_power]
  exact congrArg (fun a:ℂ => a^j) hp

theorem mod_four_le (S : Finset ℕ) (f : ℕ → ℂ) {B : ℝ}
    (hf : ∀ w : ℝ, ‖∑ m ∈ S, f m * e (w*m)‖ ≤ B) {r : ℕ} (hr : r<4) :
    ‖∑ m ∈ S with m % 4 = r, f m‖ ≤ B := by
  have hfour (m : ℕ) : (∑ j ∈ range 4, ph 4 m j * star (ph 4 r j)) =
      if m % 4=r then (4:ℂ) else 0 := by
    simp_rw [ph4 m]
    simpa using ph_pair 4 (m % 4) r (Nat.mod_lt m (by norm_num)) hr
  have he : (4:ℂ) * (∑ m ∈ S with m % 4 = r, f m) =
      ∑ j ∈ range 4, (∑ m ∈ S, f m * ph 4 m j) * star (ph 4 r j) := by
    rw [sum_filter,mul_sum]
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    simp_rw [mul_assoc]
    rw [← mul_sum,hfour]
    split_ifs <;> ring
  have hh : ‖(4:ℂ) * (∑ m ∈ S with m % 4 = r, f m)‖ ≤ 4*B := by
    rw [he]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range 4, B := by
        refine sum_le_sum fun j hj => ?_
        rw [norm_mul,norm_star,show ‖ph 4 r j‖ = 1 from norm_e _,mul_one]
        have hp (m : ℕ) : ph 4 m j = e (grid 4 j * m) := by unfold ph;rw [mul_comm]
        simp_rw [hp]
        exact hf _
      _ = _ := by simp [nsmul_eq_mul]
  rw [norm_mul,show ‖(4:ℂ)‖ = (4:ℝ) by norm_num] at hh
  linarith only [hh]

theorem low_sector {N R a b n : ℕ} (s : Sector)
    (hN : 2 ≤ N) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt)
    (hn : 1 ≤ n) (hR : (N:ℝ)^((77:ℝ)/208) ≤ R) (hla : n*R ≤ a) :
    ‖∑ m ∈ Icc a b with owns s m, e (n * arg s N m)‖ ≤ 7800 * U N := by
  let f := fun m:ℕ => e (n * arg s N m)
  have ht (w : ℝ) : ‖∑ m ∈ Icc a b, f m * e (w*m)‖ ≤ 7800 * U N := by
    have he : (∑ m ∈ Icc a b, f m * e (w*m)) =
        e (n*shift s) * (∑ m ∈ Icc a b, e (((n:ℝ)*N/den s)/m + w*m)) := by
      rw [mul_sum]
      refine sum_congr rfl fun m _ => ?_
      unfold f
      rw [← e_add,← e_add]
      congr 1
      unfold arg hyperbolaPhase
      ring
    rw [he,norm_mul,norm_e,one_mul]
    exact low_twist s w hN ha hab hb hcap hn hR hla
  by_cases h1 : s=1
  · simpa only [owns,ite_eq_left h1,beq_iff_eq,f] using
      mod_four_le (Icc a b) f ht (by norm_num : 1<4)
  by_cases h3 : s=3
  · simpa only [owns,ite_eq_right h1,ite_eq_left h3,beq_iff_eq,f] using
      mod_four_le (Icc a b) f ht (by norm_num : 3<4)
  have he0 : e 0 = 1 := by simp [e]
  simpa [owns,h1,h3,f,he0] using ht 0

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- LowTail -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

/- Complex form of the staged dyadic splitting lemma. -/
theorem complex_sum_blocks (f : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B) :
    ∀ M : ℕ, (∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ 2 * a → b ≤ M →
        ‖∑ m ∈ Finset.Icc a b, f m‖ ≤ B) →
      ‖∑ m ∈ Finset.Icc 1 M, f m‖ ≤ B * ((Nat.log 2 M : ℝ) + 1) := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro h
    rcases Nat.lt_or_ge M 2 with hM | hM
    · have hlog : Nat.log 2 M = 0 := Nat.log_of_lt hM
      rw [hlog]
      rcases Nat.eq_zero_or_pos M with h0 | h0
      · subst h0
        simpa using hB
      · have h1 : M = 1 := by omega
        subst h1
        simpa using h 1 1 le_rfl le_rfl (by norm_num) le_rfl
    · obtain ⟨a, ha⟩ : ∃ a : ℕ, a = (M + 1) / 2 := ⟨_, rfl⟩
      have ha1 : 1 ≤ a := by omega
      have haM : a ≤ M := by omega
      have hM2a : M ≤ 2 * a := by omega
      have hlt : a - 1 < M := by omega
      have hU : Finset.Icc 1 M = Finset.Icc 1 (a - 1) ∪ Finset.Icc a M := by
        ext m
        simp only [Finset.mem_union, Finset.mem_Icc]
        omega
      have hD : Disjoint (Finset.Icc 1 (a - 1)) (Finset.Icc a M) := by
        rw [Finset.disjoint_left]
        intro m h1 h2
        simp only [Finset.mem_Icc] at h1 h2
        omega
      have h1 := ih (a - 1) hlt (fun a' b' h1 h2 h3 h4 => h a' b' h1 h2 h3 (by omega))
      have h2 := h a M ha1 haM hM2a le_rfl
      have hlog : (Nat.log 2 (a - 1) : ℝ) + 1 ≤ (Nat.log 2 M : ℝ) := by
        have h3 : Nat.log 2 (a - 1) ≤ Nat.log 2 (M / 2) := Nat.log_mono_right (by omega)
        rw [Nat.log_div_base] at h3
        have h4 : 0 < Nat.log 2 M := Nat.log_pos (by norm_num) hM
        have h5 : Nat.log 2 (a - 1) + 1 ≤ Nat.log 2 M := by omega
        exact_mod_cast h5
      rw [hU, Finset.sum_union hD]
      have h6 := mul_le_mul_of_nonneg_left hlog hB
      calc ‖∑ m ∈ Finset.Icc 1 (a - 1), f m + ∑ m ∈ Finset.Icc a M, f m‖
          ≤ ‖∑ m ∈ Finset.Icc 1 (a - 1), f m‖ + ‖∑ m ∈ Finset.Icc a M, f m‖ := norm_add_le _ _
        _ ≤ B * ((Nat.log 2 (a - 1) : ℝ) + 1) + B := add_le_add h1 h2
        _ ≤ B * ((Nat.log 2 M : ℝ) + 1) := by linarith

def scale (X : ℕ) : ℕ := ⌈(X:ℝ)^((77:ℝ)/208)⌉₊

theorem scale_bounds {N X : ℕ} (hN : 2 ≤ N) (hNX : N ≤ X) :
    2 ≤ scale X ∧ (N:ℝ)^((77:ℝ)/208) ≤ scale X ∧
    (scale X:ℝ) ≤ 2*(X:ℝ)^((77:ℝ)/208) := by
  have hx : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hh : 1 < (X:ℝ)^((77:ℝ)/208) := Real.one_lt_rpow hx (by norm_num)
  have hl : (X:ℝ)^((77:ℝ)/208) ≤ scale X := Nat.le_ceil _
  have hu : (scale X:ℝ) < (X:ℝ)^((77:ℝ)/208)+1 := Nat.ceil_lt_add_one (by positivity)
  exact ⟨by exact_mod_cast hh.trans_le hl,
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hNX) (by norm_num)).trans hl,
    by linarith⟩

theorem low_sector_tail {N X n : ℕ} (s : Sector) (hN : 2 ≤ N) (hNX : N ≤ X) (hn : 1 ≤ n) :
    ‖∑ m ∈ row s N with n*scale X < m, e (n*arg s N m)‖ ≤
      7800*U N*(2 / Real.log 2 * Real.log N) := by
  let f := fun m:ℕ => if owns s m ∧ n*scale X< m then e (n*arg s N m) else 0
  obtain ⟨hR,hpow,-⟩ := scale_bounds hN hNX
  have hsc : 2 ≤ n*scale X := by nlinarith
  have he : (∑ m ∈ row s N with n*scale X < m, e (n*arg s N m)) =
      ∑ m ∈ Icc 1 N.sqrt, f m := by
    rw [row,filter_filter,sum_filter]
  have hu : 0 < U N := by unfold U; positivity
  rw [he]
  refine (complex_sum_blocks f (7800*U N) (by positivity) N.sqrt ?_).trans
    (mul_le_mul_of_nonneg_left (natLog_add_one_le N N.sqrt hN (Nat.sqrt_le_self N))
      (by positivity))
  intro a b ha hab hb hc
  let A := max a (n*scale X + 1)
  have he' : (∑ m ∈ Icc a b, f m) =
      ∑ m ∈ Icc A b with owns s m, e (n*arg s N m) := by
    unfold f
    rw [← sum_filter]
    have hset : (Icc a b).filter (fun m => owns s m ∧ n*scale X < m) =
        (Icc A b).filter (fun m => owns s m) := by
      ext m
      simp only [mem_filter,mem_Icc,A, max_le_iff]
      constructor <;> intro h <;> exact (by grind)
    rw [hset]
  rw [he']
  by_cases hA : A ≤ b
  · apply low_sector s hN _ hA _ hc hn hpow <;> dsimp [A] <;> omega
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hA),filter_empty,sum_empty,norm_zero]
    positivity

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- FareyFibers -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

def active (s : Sector) (n X : ℕ) : Finset ℕ :=
  (menu s n X).filter (fun m => m ≤ n*scale X)

def reduced (n l : ℕ) : ℕ := n / (n.gcd l)

def gap (n l m r : ℕ) : ℕ := reduced n l * r - reduced l n * m

def directed (s : Sector) (n l X : ℕ) : Finset (ℕ × ℕ) :=
  ((active s n X) ×ˢ (active s l X)).filter
    (fun p => reduced l n * p.1 ≤ reduced n l * p.2)

theorem mem_active {s : Sector} {n X m : ℕ} (hm : m ∈ active s n X) :
    1 ≤ m ∧ m ≤ X.sqrt ∧ 2*n < m ∧ m ≤ n*scale X := by
  simp only [active,mem_filter,menu,mem_Icc] at hm
  exact ⟨hm.1.1.1,hm.1.1.2,hm.1.2.2,hm.2⟩

theorem reduced_mul (n l : ℕ) : reduced n l * n.gcd l = n := by
  exact Nat.div_mul_cancel (Nat.gcd_dvd_left n l)

theorem reduced_pos {n l : ℕ} (hn : 1 ≤ n) : 1 ≤ reduced n l := by
  by_contra! hh
  have h := reduced_mul n l
  rw [show reduced n l = 0 by omega,zero_mul] at h
  omega

theorem reduced_coprime {n l : ℕ} (hn : 1 ≤ n) : (reduced n l).Coprime (reduced l n) := by
  unfold reduced
  rw [Nat.gcd_comm l n]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left l hn)

theorem locked_quotient {m r m' r' u v k : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m')
    (hu : 1 ≤ u) (hc : u.Coprime v) (he : u*r = v*m + k) (he' : u*r' = v*m' + k)
    (hq : (m-1)/u = (m'-1)/u) : m=m' ∧ r=r' := by
  have hd : u ∣ m - m' := by
    apply hc.dvd_of_dvd_mul_left
    rw [Nat.mul_sub]
    have hh : v*m - v*m' = u*r - u*r' := by omega
    rw [hh]
    exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  have hd' : u ∣ m' - m := by
    apply hc.dvd_of_dvd_mul_left
    rw [Nat.mul_sub]
    have hh : v*m' - v*m = u*r' - u*r := by omega
    rw [hh]
    exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  have h1 := Nat.div_add_mod (m-1) u
  have h2 := Nat.div_add_mod (m'-1) u
  rw [hq] at h1
  have h3 := Nat.mod_lt (m-1) hu
  have h4 := Nat.mod_lt (m'-1) hu
  have hme : m = m' := by
    rcases lt_trichotomy m m' with h | h | h
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd'
      omega
    · exact h
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd
      omega
  exact ⟨hme, Nat.eq_of_mul_eq_mul_left hu (by rw [he,he',hme])⟩

theorem gap_multiplicity {s : Sector} {n l X : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ((directed s n l X).filter (fun p => gap n l p.1 p.2 = k)).card ≤
      n.gcd l * scale X := by
  let u := reduced n l
  have hu : 1 ≤ u := reduced_pos hn
  rw [← card_range (n.gcd l * scale X)]
  apply card_le_card_of_injOn (fun p:ℕ×ℕ => (p.1-1)/u)
  · rintro ⟨m,r⟩ hp
    have hm := mem_active (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    change (m-1)/u ∈ range (n.gcd l * scale X)
    rw [mem_range]
    apply Nat.div_lt_of_lt_mul
    have he : u * (n.gcd l * scale X) = n*scale X := by
      rw [← mul_assoc]
      exact congrArg (fun t:ℕ => t*scale X) (reduced_mul n l)
    rw [he]
    change 1 ≤ m ∧ m ≤ X.sqrt ∧ 2*n < m ∧ m ≤ n*scale X at hm
    omega
  · rintro ⟨m,r⟩ hp ⟨m',r'⟩ hp' he
    change (m-1)/u = (m'-1)/u at he
    have hmem (i j : ℕ)
        (h : (i,j) ∈ (directed s n l X).filter (fun p => gap n l p.1 p.2 = k)) :
        1 ≤ i ∧ reduced n l*j = reduced l n*i + k := by
      have h0 := Finset.mem_filter.mp h
      have h1 := Finset.mem_filter.mp h0.1
      have h2 := (Finset.mem_product.mp h1.1).1
      have hi : reduced l n*i ≤ reduced n l*j := h1.2
      have hj : reduced n l*j - reduced l n*i = k := h0.2
      exact ⟨(mem_active h2).1,by omega⟩
    obtain ⟨hi,hq⟩ := hmem m r hp
    obtain ⟨hi',hq'⟩ := hmem m' r' hp'
    exact Prod.ext_iff.mpr (locked_quotient hi hi' hu (reduced_coprime hn) hq hq' he)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- GcdMass -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

def multiples (L k : ℕ) : Finset ℕ :=
  (Icc 1 L).filter (fun i => k ∣ i)

theorem multiples_le (L : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (multiples L k).card ≤ L/k := by
  have hbound : (multiples L k).card ≤ (Icc 1 (L/k)).card := by
    refine card_le_card_of_injOn (fun i => i/k) ?_ ?_
    · intro i hi
      obtain ⟨hi',hd⟩ := Finset.mem_filter.mp hi
      obtain ⟨h1,hL⟩ := Finset.mem_Icc.mp hi'
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hd) hk,Nat.div_le_div_right hL⟩
    · intro i hi j hj he
      have hi' := Nat.mul_div_cancel' (Finset.mem_filter.mp hi).2
      have hj' := Nat.mul_div_cancel' (Finset.mem_filter.mp hj).2
      change i/k = j/k at he
      exact hi'.symm.trans ((congrArg (fun a => k*a) he).trans hj')
  simpa [Nat.card_Icc] using hbound

theorem common_count (L : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ n ∈ Icc 1 L, ∑ l ∈ Icc 1 L, if k ∣ n ∧ k ∣ l then (k:ℝ) else 0) ≤
      (L:ℝ)^2 * (1/(k:ℝ)) := by
  let M := multiples L k
  have he : (∑ n ∈ Icc 1 L, ∑ l ∈ Icc 1 L, if k ∣ n ∧ k ∣ l then (k:ℝ) else 0) =
      ∑ _n ∈ M, ∑ _l ∈ M, (k:ℝ) := by
    unfold M multiples
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hkn : k ∣ n
    · simp only [hkn,true_and,ite_true,sum_filter]
    · simp [hkn]
  have hh : (M.card:ℝ) ≤ (L:ℝ)/k :=
    (by exact_mod_cast multiples_le L hk : (M.card:ℝ) ≤ (L/k:ℕ)).trans Nat.cast_div_le
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  rw [he,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  calc
    _ ≤ ((L:ℝ)/k) * (((L:ℝ)/k) * k) := by gcongr
    _ = _ := by field_simp

theorem gcd_mass {L : ℕ} (hL : 1 ≤ L) :
    (∑ n ∈ Icc 1 L, ∑ l ∈ Icc 1 L, (n.gcd l:ℝ)) ≤
      (L:ℝ)^2 * (1+Real.log L) := by
  let f := fun n l k : ℕ => if k ∣ n ∧ k ∣ l then (k:ℝ) else 0
  calc
    _ ≤ ∑ n ∈ Icc 1 L, ∑ l ∈ Icc 1 L, ∑ k ∈ Icc 1 L, f n l k := by
      refine sum_le_sum fun n hn => sum_le_sum fun l hl => ?_
      obtain ⟨hn1,hnL⟩ := mem_Icc.mp hn
      have hg : n.gcd l ∈ Icc 1 L := mem_Icc.mpr
        ⟨Nat.gcd_pos_of_pos_left l hn1,(Nat.gcd_le_left l hn1).trans hnL⟩
      have h := single_le_sum (f:=f n l) (fun i _ => by dsimp [f]; split_ifs <;> positivity) hg
      simpa only [f,Nat.gcd_dvd_left,Nat.gcd_dvd_right,true_and,ite_true] using h
    _ = ∑ k ∈ Icc 1 L, ∑ n ∈ Icc 1 L, ∑ l ∈ Icc 1 L, f n l k := by
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      rw [sum_comm]
    _ ≤ ∑ k ∈ Icc 1 L, (L:ℝ)^2 * (1/(k:ℝ)) :=
      sum_le_sum fun k hk => common_count L (mem_Icc.mp hk).1
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_Icc_inv_le L hL) (by positivity)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- FareyGap -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

def cross (s : Sector) (n l X m r : ℕ) : ℝ :=
  ‖∑ N ∈ Icc 1 X, coeff s n m N * star (coeff s l r N)‖

theorem cross_swap (s : Sector) (n l X m r : ℕ) :
    cross s n l X m r = cross s l n X r m := by
  unfold cross
  rw [← norm_star (∑ N ∈ Icc 1 X, coeff s n m N * star (coeff s l r N)),star_sum]
  simp_rw [star_mul,star_star]

theorem cross_trivial (s : Sector) (n l X m r : ℕ) :
    cross s n l X m r ≤ X := by
  unfold cross
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _N ∈ Icc 1 X, (1:ℝ) := by
      refine sum_le_sum fun N hN => ?_
      rw [norm_mul,norm_star]
      unfold coeff
      split_ifs <;> simp [norm_e]
    _ = _ := by simp [Nat.card_Icc]

theorem cross_geom (s : Sector) (n l X m r : ℕ) :
    cross s n l X m r =
      ‖∑ N ∈ Icc (max 1 (max (m*m) (r*r))) X,
         e (N*(slope s n m - slope s l r))‖ := by
  have hset : (Icc 1 X).filter (fun N => m*m ≤ N ∧ r*r ≤ N) =
      Icc (max 1 (max (m*m) (r*r))) X := by
    ext N
    simp only [mem_filter,mem_Icc,max_le_iff]
    tauto
  unfold cross
  rw [← hset,sum_filter]
  congr 1
  refine sum_congr rfl fun N _ => ?_
  by_cases h : m*m ≤ N
  · by_cases h' : r*r ≤ N
    · rw [coeff,coeff,ite_eq_left h,ite_eq_left h',ite_eq_left (And.intro h h'),
        e_neg,← e_add,mul_sub,sub_eq_add_neg]
    · simp [coeff,h']
  · simp [coeff,h]

theorem gap_le_X {s : Sector} {n l X m r : ℕ} (h : (m,r) ∈ directed s n l X) :
    gap n l m r ≤ X := by
  obtain ⟨hm,hr⟩ := mem_product.mp (mem_filter.mp h).1
  obtain ⟨_,hmx,hnm,_⟩ := mem_active hm
  have hrx := (mem_active hr).2.1
  have hu : reduced n l ≤ X.sqrt :=
    (Nat.div_le_self n _).trans (by omega)
  exact (Nat.sub_le _ _).trans ((Nat.mul_le_mul hu hrx).trans (Nat.sqrt_le _))

theorem gap_cross {s : Sector} {n l X m r : ℕ} (hn : 1 ≤ n)
    (h : (m,r) ∈ directed s n l X) (hk : 1 ≤ gap n l m r) :
    cross s n l X m r ≤
      (2*(X:ℝ)/(n.gcd l:ℝ))*(1/(gap n l m r:ℝ)) := by
  obtain ⟨hm,hr⟩ := mem_product.mp (mem_filter.mp h).1
  obtain ⟨hm1,hmx,hnm,_⟩ := mem_active hm
  obtain ⟨hr1,hrx,_,_⟩ := mem_active hr
  have hd := Nat.gcd_pos_of_pos_left l hn
  have hd' : (0:ℝ) < n.gcd l := by exact_mod_cast hd
  have hk' : (0:ℝ) < gap n l m r := by exact_mod_cast hk
  have hm' : (0:ℝ) < m := by exact_mod_cast hm1
  have hr' : (0:ℝ) < r := by exact_mod_cast hr1
  obtain ⟨hD1,hD4⟩ := den_bounds s
  have hD : 0 < den s := by linarith
  have hg : reduced l n * m ≤ reduced n l * r := (mem_filter.mp h).2
  have hprod : (n:ℝ)*r - (l:ℝ)*m = (n.gcd l:ℝ)*gap n l m r := by
    rw [gap,Nat.cast_sub hg]
    push_cast
    have h1 : (reduced n l:ℝ) * (n.gcd l:ℝ) = n := by exact_mod_cast reduced_mul n l
    have h2 : (reduced l n:ℝ) * (n.gcd l:ℝ) = l := by
      rw [Nat.gcd_comm n l]
      exact_mod_cast reduced_mul l n
    linarith only [congrArg (fun t:ℝ => t*r) h1,congrArg (fun t:ℝ => t*m) h2]
  have hs : slope s n m - slope s l r =
      (n.gcd l:ℝ) * gap n l m r / (den s * m * r) := by
    rw [← hprod]
    unfold slope
    field_simp
  have h1 : 0 < slope s n m - slope s l r := by rw [hs]; positivity
  have h2 : slope s n m - slope s l r ≤ 1/2 := by
    have hm2 : 2*(n:ℝ) < m := by exact_mod_cast hnm
    refine (sub_le_self _ (by unfold slope;positivity)).trans ?_
    rw [slope,div_le_iff₀ (by positivity)]
    nlinarith
  rw [cross_geom]
  refine (geom_wave _ h1 h2).trans ?_
  rw [hs]
  have hx : (m:ℝ)*r ≤ X := by
    exact_mod_cast (Nat.mul_le_mul hmx hrx).trans (Nat.sqrt_le X)
  have hdX : den s * m * r ≤ 4*(X:ℝ) := by
    rw [mul_assoc]
    exact mul_le_mul hD4 hx (by positivity) (by norm_num)
  field_simp
  <;> linarith only [hdX]

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- FareyCostBound -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

theorem directed_cost (s : Sector) {n l X : ℕ} (hn : 1 ≤ n) (hX : 1 ≤ X) :
    (∑ p ∈ directed s n l X, cross s n l X p.1 p.2) ≤
      X * (scale X:ℝ) * ((n.gcd l:ℝ) + 2*(1+Real.log X)) := by
  let f := fun p:ℕ×ℕ => gap n l p.1 p.2
  have hmap : ∀ p ∈ directed s n l X, f p ∈ insert 0 (Icc 1 X) := by
    rintro ⟨m,r⟩ hp
    have hh : f (m,r) ≤ X := gap_le_X hp
    rw [mem_insert,mem_Icc]
    omega
  have hm (k : ℕ) :
      (((directed s n l X).filter (fun p => f p=k)).card:ℝ) ≤
        (n.gcd l:ℝ)*scale X := by
    exact_mod_cast (gap_multiplicity (s:=s) (l:=l) (X:=X) hn k)
  have hzero : (∑ p ∈ directed s n l X with f p=0, cross s n l X p.1 p.2) ≤
      (n.gcd l:ℝ)*scale X*X := by
    calc
      _ ≤ ∑ _p ∈ directed s n l X with f _p=0, (X:ℝ) :=
        sum_le_sum fun p _ => cross_trivial s n l X p.1 p.2
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hm 0) (by positivity)
  have hpos (k : ℕ) (hk : 1 ≤ k) :
      (∑ p ∈ directed s n l X with f p=k, cross s n l X p.1 p.2) ≤
      2*X*(scale X:ℝ)*(1/(k:ℝ)) := by
    let B := 2*(X:ℝ)/(n.gcd l:ℝ)*(1/(k:ℝ))
    have hd : (0:ℝ) < n.gcd l := by exact_mod_cast Nat.gcd_pos_of_pos_left l hn
    have hb : 0 ≤ B := by unfold B;positivity
    calc
      _ ≤ ∑ _p ∈ directed s n l X with f _p=k, B := by
        refine sum_le_sum ?_
        rintro ⟨m,r⟩ hp
        obtain ⟨hp',he⟩ := Finset.mem_filter.mp hp
        change gap n l m r = k at he
        unfold B
        rw [← he]
        have hh : 1 ≤ gap n l m r := he.symm ▸ hk
        exact gap_cross (m:=m) (r:=r) hn hp' hh
      _ ≤ (n.gcd l:ℝ)*scale X*B := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hm k) hb
      _ = _ := by unfold B;field_simp
  rw [← sum_fiberwise_of_maps_to (g:=f) hmap,sum_insert (by simp)]
  refine (add_le_add hzero (sum_le_sum (s:=Icc 1 X)
    (fun k hk => hpos k (mem_Icc.mp hk).1))).trans ?_
  rw [← mul_sum]
  have hlg := mul_le_mul_of_nonneg_left (sum_Icc_inv_le X hX)
    (by positivity : 0 ≤ 2*X*(scale X:ℝ))
  linarith only [hlg]

theorem full_cost (s : Sector) {n l X : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) (hX : 1 ≤ X) :
    (∑ m ∈ active s n X, ∑ r ∈ active s l X, cross s n l X m r) ≤
      2*X*(scale X:ℝ)*((n.gcd l:ℝ) + 2*(1+Real.log X)) := by
  have hA := directed_cost s (l:=l) hn hX
  have hB := directed_cost s (l:=n) hl hX
  rw [Nat.gcd_comm l n] at hB
  unfold directed at hA hB
  rw [sum_filter,sum_product] at hA hB
  rw [sum_comm] at hB
  refine le_trans ?_ ((add_le_add hA hB).trans_eq (by ring))
  rw [← sum_add_distrib]
  refine sum_le_sum fun m hm => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  dsimp only
  rw [cross_swap s l n X r m]
  have h0 : 0 ≤ cross s n l X m r := norm_nonneg _
  split_ifs <;> first | omega | linarith

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- JointMean -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

def slice (s : Sector) (n X N : ℕ) : ℂ :=
  e (n*shift s) * ∑ m ∈ active s n X, coeff s n m N

def joint (s : Sector) (L X N : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 L, slice s n X N

theorem expand_cross (S T : Finset ℕ) (X : ℕ) (z w : ℕ → ℕ → ℂ) :
    ‖∑ N ∈ Icc 1 X, (∑ n ∈ S, z n N) * star (∑ l ∈ T, w l N)‖ ≤
      ∑ n ∈ S, ∑ l ∈ T, ‖∑ N ∈ Icc 1 X, z n N * star (w l N)‖ := by
  calc
    _ = ‖∑ n ∈ S, ∑ l ∈ T, ∑ N ∈ Icc 1 X, z n N * star (w l N)‖ := by
      congr 1
      simp only [star_sum,sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      rw [sum_comm]
    _ ≤ _ := (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)

theorem slice_cross (s : Sector) {n l X : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) (hX : 1 ≤ X) :
    ‖∑ N ∈ Icc 1 X, slice s n X N * star (slice s l X N)‖ ≤
      2*X*(scale X:ℝ)*((n.gcd l:ℝ) + 2*(1+Real.log X)) := by
  let a := e (n*shift s)
  let b := e (l*shift s)
  let f := fun n N => ∑ m ∈ active s n X, coeff s n m N
  have he (N : ℕ) :
      slice s n X N * star (slice s l X N) = (a*star b)*(f n N * star (f l N)) := by
    unfold slice
    rw [star_mul]
    dsimp [a,b,f]
    ring
  simp_rw [he]
  rw [← mul_sum,norm_mul,norm_mul,norm_star,show ‖a‖=1 from norm_e _,
    show ‖b‖=1 from norm_e _,one_mul,one_mul]
  exact (expand_cross _ _ X (coeff s n) (coeff s l)).trans (full_cost s hn hl hX)

theorem joint_mean (s : Sector) {L X : ℕ} (hL : 1 ≤ L) (hLX : L ≤ X) :
    (∑ N ∈ Icc 1 X, ‖joint s L X N‖^2) ≤
      6 * X * (scale X:ℝ) * (L:ℝ)^2 * (1+Real.log X) := by
  have hX := hL.trans hLX
  let z := fun N => joint s L X N
  have he (N : ℕ) : z N * star (z N) = ((‖z N‖^2:ℝ):ℂ) := by
    change z N * starRingEnd ℂ (z N) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hg : (∑ n ∈ Icc 1 L, ∑ l ∈ Icc 1 L, (n.gcd l:ℝ)) ≤
      (L:ℝ)^2 * (1+Real.log X) := by
    refine (gcd_mass hL).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.log_le_log
      (by exact_mod_cast hL) (by exact_mod_cast hLX))) (by positivity)
  let B := 2 * X * (scale X:ℝ)
  calc
    _ = ‖∑ N ∈ Icc 1 X, z N * star (z N)‖ := by
      simp_rw [he]
      rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    _ ≤ ∑ n ∈ Icc 1 L, ∑ l ∈ Icc 1 L,
        ‖∑ N ∈ Icc 1 X, slice s n X N * star (slice s l X N)‖ :=
      expand_cross _ _ X (fun n => slice s n X) (fun l => slice s l X)
    _ ≤ ∑ n ∈ Icc 1 L, ∑ l ∈ Icc 1 L, B*((n.gcd l:ℝ) + 2*(1+Real.log X)) :=
      sum_le_sum fun n hn => sum_le_sum fun l hl =>
        slice_cross s (mem_Icc.mp hn).1 (mem_Icc.mp hl).1 hX
    _ ≤ _ := by
      simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,
        Nat.add_sub_cancel]
      unfold B
      have hh := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2 * X * (scale X:ℝ))
      linarith only [hh]

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- JointEnergy -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

def cost (s : Sector) (L X N : ℕ) : ℝ :=
  ‖joint s L X N‖^2 / (L:ℝ)^3

def jointEnergy (X N : ℕ) : ℝ :=
  ∑ s : Sector, ∑ L ∈ Icc 1 X, cost s L X N

theorem cost_nonneg (s : Sector) (L X N : ℕ) : 0 ≤ cost s L X N := by
  unfold cost; positivity

theorem jointEnergy_nonneg (X N : ℕ) : 0 ≤ jointEnergy X N :=
  sum_nonneg fun s _ => sum_nonneg fun L _ => cost_nonneg s L X N

theorem jointEnergy_mean {X : ℕ} (hX : 1 ≤ X) :
    (∑ N ∈ Icc 1 X, jointEnergy X N) ≤
      30 * X * (scale X:ℝ) * (1+Real.log X)^2 := by
  let B := 6*X*(scale X:ℝ)*(1+Real.log X)
  have hlog := Real.log_nonneg (by exact_mod_cast hX : (1:ℝ) ≤ X)
  have hb : 0 ≤ B := by dsimp [B]; positivity
  unfold jointEnergy
  rw [sum_comm]
  calc
    _ ≤ ∑ _s : Sector, B*(1+Real.log X) := by
      refine sum_le_sum fun s _ => ?_
      rw [sum_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_Icc_inv_le X hX) hb)
      rw [mul_sum]
      refine sum_le_sum fun L hL => ?_
      obtain ⟨hl,hLX⟩ := mem_Icc.mp hL
      have hl' : (0:ℝ) < L := by exact_mod_cast hl
      unfold cost
      rw [← sum_div]
      refine (div_le_div_of_nonneg_right (joint_mean s hl hLX) (by positivity)).trans_eq ?_
      unfold B
      field_simp
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
      unfold B
      push_cast
      ring

theorem cost_part {X N K : ℕ} (s : Sector) (hK : K ≤ X) :
    (∑ L ∈ Icc 1 K, cost s L X N) ≤ jointEnergy X N := by
  refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hK)
    (fun i _ _ => cost_nonneg s i X N)).trans ?_
  exact single_le_sum (f:=fun t:Sector => ∑ i ∈ Icc 1 X, cost t i X N)
    (fun t _ => sum_nonneg fun i _ => cost_nonneg t i X N) (mem_univ s)

theorem weighted_joint {X N K : ℕ} (s : Sector) (hN : 2 ≤ N) (hK : 1 ≤ K) (hKX : K ≤ X)
    (hgood : jointEnergy X N ≤ (U N)^2) :
    (∑ L ∈ Icc 1 K, ‖joint s L X N‖ / (L:ℝ)^2) ≤ U N * (1+Real.log K) + U N := by
  have hu : 0 < U N := by unfold U;positivity
  calc
    _ ≤ ∑ L ∈ Icc 1 K, (U N * (1/(L:ℝ)) + cost s L X N / U N) := by
      refine sum_le_sum fun L hL => ?_
      have hl : (0:ℝ) < L := by exact_mod_cast (mem_Icc.mp hL).1
      unfold cost
      field_simp
      nlinarith only [sq_nonneg (‖joint s L X N‖ - U N * L),
        mul_nonneg (norm_nonneg (joint s L X N)) (mul_pos hu hl).le]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← sum_div]
      refine add_le_add (mul_le_mul_of_nonneg_left (sum_Icc_inv_le K hK) hu.le) ?_
      rw [div_le_iff₀ hu,← sq]
      exact (cost_part s hKX).trans hgood

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SoftEnergy -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

def prefixSize (s : Finset ℕ) (t : ℕ → ℝ) (L : ℕ) : ℝ :=
  ‖∑ n ∈ Icc 1 L, freq s t n‖

def SoftPrefix (s : Finset ℕ) (t : ℕ → ℝ) (K : ℕ) (Y : ℝ) : Prop :=
  2*(∑ L ∈ Icc 1 K, prefixSize s t L / (L:ℝ)^2) ≤ Y

theorem packet_energy (s : Finset ℕ) (t : ℕ → ℝ) (L : ℕ) :
    ∑ i ∈ s, ‖packet L (t i)‖^2 ≤
      (L:ℝ)*s.card + 2 * ∑ j ∈ range L, prefixSize s t j := by
  induction L with
  | zero => simp [packet]
  | succ l ih =>
    have hr : (∑ j ∈ Icc 1 l, freq s t j).re ≤ prefixSize s t l := Complex.re_le_norm _
    have hz : ∑ i ∈ s, (∑ j ∈ Icc 1 l, e (j*t i)).re = (∑ j ∈ Icc 1 l, freq s t j).re := by
      unfold freq
      rw [sum_comm, Complex.re_sum]
    simp_rw [packet_succ]
    rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,hz,sum_const,nsmul_eq_mul,sum_range_succ]
    push_cast
    linarith only [ih,hr]

theorem soft_energy_le (s : Finset ℕ) (t : ℕ → ℝ) {K L : ℕ} {Y : ℝ}
    (_hY : 0 ≤ Y) (hp : SoftPrefix s t K Y) (hL : L ≤ K) :
    ∑ i ∈ s, ‖packet L (t i)‖^2 ≤ (L:ℝ)*s.card + (L:ℝ)^2 * Y := by
  have hpos (i : ℕ) : 0 ≤ prefixSize s t i := norm_nonneg _
  have hz : prefixSize s t 0 = 0 := by simp [prefixSize]
  have hs : (∑ j ∈ range L, prefixSize s t j) ≤
      (L:ℝ)^2 * ∑ j ∈ Icc 1 K, prefixSize s t j/(j:ℝ)^2 := by
    calc
      _ ≤ ∑ j ∈ insert 0 (Icc 1 L), prefixSize s t j := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hpos j)
        intro i hi
        simp only [mem_range] at hi
        simp only [mem_insert,mem_Icc]
        omega
      _ = ∑ j ∈ Icc 1 L, prefixSize s t j := by rw [sum_insert (by simp),hz,zero_add]
      _ ≤ ∑ j ∈ Icc 1 L, (L:ℝ)^2 * (prefixSize s t j/(j:ℝ)^2) := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨hj1,hjl⟩ := mem_Icc.mp hj
        have hj0 : (0:ℝ) < j := by exact_mod_cast hj1
        rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast hjl) _) (hpos j)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hL)
            (fun j _ _ => div_nonneg (hpos j) (sq_nonneg _))) (by positivity)
  refine (packet_energy s t L).trans (add_le_add le_rfl ?_)
  unfold SoftPrefix at hp
  linarith only [hs,mul_le_mul_of_nonneg_left hp (sq_nonneg (L:ℝ))]

theorem soft_multiplier_sum (s : Finset ℕ) (t : ℕ → ℝ) {K : ℕ} {Y h : ℝ}
    (hK : 2 ≤ K) (hY : 0 ≤ Y) (hp : SoftPrefix s t K Y) (hh : |h| = 1/(K:ℝ)) :
    ‖∑ n ∈ Icc 1 K, multiplier K h n * freq s t n‖ ≤ 32 * Y * (1 + Real.log K) := by
  have h0 : multiplier K h K = 0 := by simp [multiplier,weight]
  rw [sum_abel _ _ (by omega),h0, zero_mul, zero_sub,norm_neg]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Icc 1 (K-1), 32 * (prefixSize s t n/(n:ℝ)^2) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn1,hnk⟩ := mem_Icc.mp hn
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right (multiplier_diff hn1 (by omega : n<K) hh)
        (norm_nonneg _)).trans_eq ?_
      unfold prefixSize
      ring
    _ ≤ ∑ n ∈ Icc 1 K, 32 * (prefixSize s t n/(n:ℝ)^2) := by
      exact sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (by omega))
        (by intros; unfold prefixSize; positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      unfold SoftPrefix at hp
      have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega) : (1:ℝ) ≤ K)
      linarith only [hp,hY,mul_nonneg hY hl]

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SoftSaw -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

open Sierpinski1906GaussCircleOneThirdBoundAux.AnalyticTools.Summation

theorem soft_near_bound_at (s : Finset ℕ) (t : ℕ → ℝ) {K L : ℕ} {Y δ : ℝ}
    (hY : 0 ≤ Y) (hp : SoftPrefix s t K Y) (hL : L ≤ K) (hL0 : 0 < L)
    (hδ : (L:ℝ) * δ ≤ 1/16) :
    ((near s t δ).card:ℝ) ≤ 4 * (s.card/(L:ℝ)) + 4*Y := by
  have hl : (0:ℝ) < L := by positivity
  have he : ((near s t δ).card:ℝ) * ((L:ℝ)/2)^2 ≤
      (L:ℝ)*s.card + (L:ℝ)^2 * Y := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum (g:=fun i => ‖packet L (t i)‖^2) ?_).trans ?_
    · intro i hi
      have hd := (mem_filter.mp hi).2
      exact pow_le_pow_left₀ (by positivity) (packet_lower
        ((mul_le_mul_of_nonneg_left hd hl.le).trans hδ)) 2
    · exact (sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i hi hn => sq_nonneg _)).trans (soft_energy_le s t hY hp hL)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((L:ℝ)/2)^2)
  refine he.trans_eq ?_
  field_simp
  ring

theorem soft_near_bound (s : Finset ℕ) (t : ℕ → ℝ) {K : ℕ} {Y δ : ℝ}
    (hK : 1 ≤ K) (hY : 0 ≤ Y) (hp : SoftPrefix s t K Y) (hδ : 0 ≤ δ) :
    ((near s t δ).card:ℝ) ≤ 4 * (s.card/(K:ℝ)) + 4*Y + 128*s.card*δ := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hs : (0:ℝ) ≤ s.card := by positivity
  by_cases hk : (K:ℝ)*δ ≤ 1/16
  · exact (soft_near_bound_at s t hY hp le_rfl hK hk).trans (le_add_of_nonneg_right (by positivity))
  by_cases hd : 1/16 ≤ δ
  · have hle : ((near s t δ).card:ℝ) ≤ s.card :=
      by exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ s))
    have hor : (0:ℝ) ≤ s.card/(K:ℝ) := by positivity
    nlinarith
  have hd0 : 0 < δ := by
    by_contra! hh
    have hx : δ = 0 := by linarith
    rw [hx,mul_zero] at hk
    norm_num at hk
  let r : ℝ := (1/16)/δ
  let L := ⌊r⌋₊
  have hr : 1 ≤ r := (one_le_div hd0).mpr (by linarith)
  have hL0 : 1 ≤ L := Nat.le_floor (by exact_mod_cast hr)
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL0
  have hL : (L:ℝ) ≤ r := Nat.floor_le (by linarith)
  have hLk : L ≤ K := by
    have hrk : r ≤ (K:ℝ) := (div_le_iff₀ hd0).mpr (by linarith)
    exact_mod_cast hL.trans hrk
  have hLδ : (L:ℝ) * δ ≤ 1/16 := (le_div_iff₀ hd0).mp hL
  have hlow : 1/16 ≤ 2 * L * δ := by
    apply (div_le_iff₀ hd0).mp
    have hr' : r < (L:ℝ)+1 := Nat.lt_floor_add_one r
    change r ≤ _
    linarith
  have hh : 4 * (s.card/(L:ℝ)) ≤ 128*s.card*δ := by
    rw [← mul_div_assoc,div_le_iff₀ (by linarith : (0:ℝ) < L)]
    linarith [mul_le_mul_of_nonneg_left hlow hs]
  have hor : (0:ℝ) ≤ s.card/(K:ℝ) := by positivity
  refine (soft_near_bound_at s t hY hp hLk hL0 hLδ).trans ?_
  linarith

theorem soft_discrep_edge (s : Finset ℕ) (t : ℕ → ℝ) {K : ℕ} {Y : ℝ}
    (hK : 1 ≤ K) (hY : 0 ≤ Y) (hp : SoftPrefix s t K Y) (u : ℝ) (hu : 0 ≤ u) (hu1 : u < 1) :
    |discrepancy s t u - discrepancy s t 0| ≤
      4 * (s.card/(K:ℝ)) + 4 * Y + 129*s.card * min u (1-u) := by
  let δ := min u (1-u)
  have hδ : 0 ≤ δ := le_min hu (by linarith)
  unfold discrepancy
  simp only [add_zero,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun i _ => saw_edge (t i) u hu hu1)).trans ?_
  rw [sum_add_distrib,← Finset.sum_filter, sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  change (s.card:ℝ) * δ + (near s t δ).card ≤ _ + _ * δ
  linarith [soft_near_bound s t hK hY hp hδ]

theorem soft_kernel_discrepancy (s : Finset ℕ) (t : ℕ → ℝ) {K q : ℕ} {Y : ℝ}
    (hK : 1 ≤ K) (hKq : K ≤ q) (hY : 0 ≤ Y) (hp : SoftPrefix s t K Y) :
    |(K:ℝ)*q * discrepancy s t 0 - ∑ j ∈ range q, kernel K q j * discrepancy s t (grid q j)| ≤
      (K:ℝ)*q * (4 * (s.card/(K:ℝ)) + 4 * Y) +
      129 * s.card * ((q:ℝ)/2 * (1 + Real.log q)) := by
  have hq : (0:ℝ) < q := by exact_mod_cast hK.trans hKq
  rw [← kernel_mass hKq, Finset.sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range q, (kernel K q j * (4 * (s.card/(K:ℝ)) + 4 * Y) +
          (129*s.card) * (kernel K q j * offset q j)) := by
      refine sum_le_sum fun j hj => ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (kernel_nonneg K q j),abs_sub_comm]
      have hu : (0:ℝ) ≤ grid q j := by unfold grid;positivity
      have hu1 : grid q j < 1 := (div_lt_one hq).mpr (by exact_mod_cast (mem_range.mp hj))
      refine (mul_le_mul_of_nonneg_left (soft_discrep_edge s t hK hY hp (grid q j) hu hu1)
        (kernel_nonneg K q j)).trans_eq ?_
      unfold offset
      ring
    _ ≤ _ := by
      rw [sum_add_distrib,← Finset.sum_mul, ← Finset.mul_sum]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (kernel_first_moment K q (hK.trans hKq)) (by positivity))

theorem soft_signed_convolution (s : Finset ℕ) (t : ℕ → ℝ) {K q : ℕ} {Y : ℝ}
    (hK : 2 ≤ K) (hKq : K + K^2 ≤ q) (hY : 0 ≤ Y) (hp : SoftPrefix s t K Y) :
    |∑ j ∈ range q, kernel K q j * discrepancy s t (grid q j)| ≤
      (K:ℝ) * q * (s.card / (K:ℝ) * (1 / Real.pi ^ 2 + 1 / 2) +
        32 * Y * (1 + Real.log K) / (2 * Real.pi ^ 2)) := by
  have hK' : (1:ℝ) < K := by exact_mod_cast hK
  have hK0 : (0:ℝ) < K := by linarith
  have hm := kernel_mass (K:=K) (q:=q) (by omega)
  have hraw := projection_saw ((range q) ×ˢ s) (fun ji => kernel K q ji.1)
    (fun ji => t ji.2 + (0 + grid q ji.1)) (fun ji => kernel_nonneg K q ji.1)
    (H:=K^2) (by nlinarith) (one_div_pos.mpr hK0) ((div_lt_one hK0).mpr hK')
    (Z:=(q:ℝ) * (32 * Y * (1 + Real.log K)))
    (fun h hh => by
      rw [projection_kernel s t hK hKq, norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (soft_multiplier_sum s t hK hY hp hh) (Nat.cast_nonneg _))
  have hw : ∑ ji ∈ (range q) ×ˢ s, kernel K q ji.1 = (s.card:ℝ) * ((K:ℝ)*q) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hm]
  have hd : ∑ ji ∈ (range q) ×ˢ s,
      kernel K q ji.1 * saw (t ji.2 + (0 + grid q ji.1)) =
      ∑ j ∈ range q, kernel K q j * discrepancy s t (grid q j) := by
    rw [Finset.sum_product]
    simp only [discrepancy,Finset.mul_sum,zero_add]
  rw [hd,hw,one_div,inv_mul_le_iff₀ hK0] at hraw
  refine hraw.trans_eq ?_
  push_cast
  field_simp

theorem soft_signed_saw (s : Finset ℕ) (t : ℕ → ℝ) {K : ℕ} {Y : ℝ}
    (hK : 2 ≤ K) (hY : 0 ≤ Y) (hp : SoftPrefix s t K Y) :
    |∑ i ∈ s, saw (t i)| ≤
      (200 * (s.card / (K:ℝ)) + 36 * Y) * (1 + Real.log K) := by
  let q := 2*K^2
  have hq : K + K^2 ≤ q := by dsimp [q];nlinarith
  have h2 : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hK' : (0:ℝ) < K := by linarith
  have hq' : (0:ℝ) < q := by dsimp [q];positivity
  have hm : 0 < (K:ℝ)*q := by positivity
  have he := soft_kernel_discrepancy s t (by omega : 1 ≤ K) (by omega : K ≤ q) hY hp
  have ha := soft_signed_convolution s t hK hq hY hp
  have hz : discrepancy s t 0 = ∑ i ∈ s, saw (t i) := by simp [discrepancy]
  let Z := ∑ j ∈ range q, kernel K q j * discrepancy s t (grid q j)
  have hsum : (K:ℝ)*q * |∑ i ∈ s, saw (t i)| ≤
      (K:ℝ)*q * (4 * (s.card/(K:ℝ)) + 4 * Y) +
      129 * s.card * ((q:ℝ)/2 * (1 + Real.log q)) +
      (K:ℝ) * q * (s.card / (K:ℝ) * (1 / Real.pi ^ 2 + 1 / 2) +
        32 * Y * (1 + Real.log K) / (2 * Real.pi ^ 2)) := by
    rw [← hz, ← abs_of_pos hm, ← abs_mul, abs_of_pos hm]
    refine le_trans ?_ (add_le_add he ha)
    simpa only [sub_add_cancel] using abs_add_le ((K:ℝ)*q * discrepancy s t 0 - Z) Z
  have hlog : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  have hqlog : 1+Real.log q ≤ 3*(1+Real.log K) := by
    dsimp [q]
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat]
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) h2]
  have hconst : 1/Real.pi^2 + 1/2 ≤ 2 := by
    have hh : 1 / Real.pi^2 ≤ 1 := (div_le_one (by positivity)).mpr
      (by nlinarith [Real.two_le_pi])
    linarith
  have hfrac : 32 * Y * (1 + Real.log K) / (2 * Real.pi ^ 2) ≤ 32 * Y * (1+Real.log K) :=
    div_le_self (by positivity) (by nlinarith [Real.two_le_pi])
  let M := s.card / (K:ℝ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have htail : 129 * s.card * ((q:ℝ) / 2 * (1 + Real.log q)) =
      (K:ℝ) * q * (129/2*M*(1+Real.log q)) := by
    unfold M
    field_simp
  rw [htail,← mul_add,← mul_add] at hsum
  refine (le_of_mul_le_mul_left hsum hm).trans ?_
  change 4*M + 4*Y + 129/2*M*(1 + Real.log q) +
    (M * (1/Real.pi^2 + 1/2) + 32*Y*(1+Real.log K)/(2*Real.pi^2)) ≤
    (200*M + 36*Y)*(1+Real.log K)
  have htail' := mul_le_mul_of_nonneg_left hqlog (by positivity : 0 ≤ 129/2*M)
  have hcon := mul_le_mul_of_nonneg_left hconst hM
  linarith only [htail',hcon,hfrac,mul_nonneg hM hlog,mul_nonneg hY hlog,hM]

theorem soft_oscillations_le {N K : ℕ} {Y : ℝ} (hK : 2 ≤ K) (hY : 0 ≤ Y)
    (hp : ∀ s : Sector, SoftPrefix (row s N) (arg s N) K Y) (s : Sector) :
    |oscillation s N| ≤ safeBound N K Y := by
  have hcard : ((row s N).card:ℝ) ≤ N.sqrt := by
    exact_mod_cast (show (row s N).card ≤ N.sqrt by
      refine (card_filter_le _ _).trans ?_
      simp [Nat.card_Icc])
  have hlog := Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega) : (1:ℝ) ≤ K)
  refine (soft_signed_saw _ _ hK hY (hp s)).trans ?_
  unfold safeBound
  gcongr

theorem soft_reciprocal_envelope {N K : ℕ} {Y : ℝ}
    (hN : 1 ≤ N) (hK : 2 ≤ K) (hY : 0 ≤ Y)
    (hp : ∀ s : Sector, SoftPrefix (row s N) (arg s N) K Y) :
    |circleError N| ≤ 20 + 16 * safeBound N K Y ∧
    |divisorError Real.eulerMascheroniConstant N| ≤ 20 + 16 * safeBound N K Y := by
  have h := soft_oscillations_le hK hY hp
  obtain ⟨h0,h0'⟩ := abs_le.mp (h 0)
  obtain ⟨h1,h1'⟩ := abs_le.mp (h 1)
  obtain ⟨h2,h2'⟩ := abs_le.mp (h 2)
  obtain ⟨h3,h3'⟩ := abs_le.mp (h 3)
  obtain ⟨h4,h4'⟩ := abs_le.mp (h 4)
  have hc := circle_polar hN
  have hd := abs_divisorError_add_sawSum_le N hN
  rw [plain_eq] at hd
  rw [polar_eq] at hc
  obtain ⟨ha,hb⟩ := abs_le.mp hc
  obtain ⟨he,hf⟩ := abs_le.mp hd
  constructor <;> rw [abs_le] <;> constructor <;> linarith

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- ActivePrefix -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

theorem slice_eq {N X : ℕ} (hNX : N ≤ X) (s : Sector) (n : ℕ) :
    slice s n X N =
      ∑ m ∈ row s N with 2*n < m ∧ m ≤ n*scale X, e (n * arg s N m) := by
  have hs : (row s N).filter (fun m => 2*n < m ∧ m ≤ n*scale X) =
      (active s n X).filter (fun m => m*m ≤ N) := by
    ext m
    have hh : m ≤ N.sqrt → m ≤ X.sqrt := fun h => h.trans (Nat.sqrt_le_sqrt hNX)
    simp only [row,active,menu,mem_filter,mem_Icc,← Nat.le_sqrt]
    tauto
  rw [hs,slice]
  unfold coeff
  rw [← sum_filter,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [← e_add]
  congr 1
  unfold arg hyperbolaPhase slope
  ring

theorem active_complement {N X n : ℕ} (s : Sector) (hN : 2 ≤ N) (hNX : N ≤ X)
    (hn : 1 ≤ n) :
    ‖freq (row s N) (arg s N) n - slice s n X N‖ ≤
      2*n + 7800*U N*(2/Real.log 2 * Real.log N) := by
  let f := fun m => e (n*arg s N m)
  have hR : 2*n ≤ n*scale X := by
    have := (scale_bounds hN hNX).1
    nlinarith
  have hh : ‖∑ m ∈ row s N with ¬2*n< m, f m‖ ≤ 2*(n:ℝ) := by
    have hcard : ((row s N).filter (fun m => ¬2*n< m)).card ≤ 2*n := by
      have hsub : (row s N).filter (fun m => ¬2*n< m) ⊆ Icc 1 (2*n) := by
        intro i hi
        simp only [mem_filter,row,mem_Icc] at hi
        exact mem_Icc.mpr ⟨hi.1.1.1,by omega⟩
      simpa [Nat.card_Icc] using card_le_card hsub
    refine (norm_sum_le _ _).trans ?_
    simp only [f,norm_e,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hcard
  have he : freq (row s N) (arg s N) n - slice s n X N =
      (∑ m ∈ row s N with ¬2*n< m, f m) +
      ∑ m ∈ row s N with n*scale X < m, f m := by
    have h1 := sum_filter_add_sum_filter_not (row s N) (fun m => 2*n< m) f
    have h2 := sum_filter_add_sum_filter_not ((row s N).filter (fun m => 2*n< m))
      (fun m => m ≤ n*scale X) f
    rw [filter_filter,filter_filter] at h2
    have hset : (row s N).filter (fun m => 2*n< m ∧ ¬m≤n*scale X) =
        (row s N).filter (fun m => n*scale X< m) := by
      ext m
      simp only [mem_filter]
      constructor
      · exact fun h => ⟨h.1,by omega⟩
      · exact fun h => ⟨h.1,by omega⟩
    rw [hset] at h2
    rw [slice_eq hNX]
    change (∑ m ∈ row s N, f m) - (∑ m ∈ row s N with 2*n< m ∧ m≤n*scale X, f m) = _
    rw [← h1,← h2]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hh (low_sector_tail s hN hNX hn))

theorem height_small {N : ℕ} (hN : 2 ≤ N) : (height N:ℝ) ≤ 2*U N := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hx : (0:ℝ) < N := by linarith
  have hu : 1 ≤ U N := Real.one_le_rpow h1 (by norm_num)
  have hu' : 0 < U N := by linarith
  have hsm : (N.sqrt:ℝ) ≤ U N * U N := by
    refine (Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' N :
      (N.sqrt:ℝ)^2 ≤ N)).trans ?_
    unfold U
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hx]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hk : (cut N N.sqrt:ℝ) ≤ U N :=
    (Nat.floor_le (by positivity : 0 ≤ (N.sqrt:ℝ)/U N)).trans ((div_le_iff₀ hu').mpr hsm)
  unfold height
  rw [Nat.cast_max,Nat.cast_ofNat]
  exact max_le (by linarith) (by linarith)

def F₀ : ℝ := 4+7800*(2/Real.log 2)

theorem F₀_pos : 0 < F₀ := by
  have := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold F₀
  positivity

theorem prefix_slice {N X L : ℕ} (s : Sector) (hN : 2 ≤ N) (hNX : N ≤ X)
    (hL : L ≤ height N) :
    prefixSize (row s N) (arg s N) L ≤
      L*(F₀*U N*(1+Real.log N)) + ‖joint s L X N‖ := by
  let B := F₀*U N*(1+Real.log N)
  let z := ∑ n ∈ Icc 1 L, freq (row s N) (arg s N) n
  have hh : ‖z - joint s L X N‖ ≤ (L:ℝ)*B := by
    unfold z joint
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ Icc 1 L, B := by
        refine sum_le_sum fun n hn => (active_complement s hN hNX (mem_Icc.mp hn).1).trans ?_
        have hn' : (n:ℝ) ≤ 2*U N :=
          (by exact_mod_cast (mem_Icc.mp hn).2.trans hL : (n:ℝ) ≤ height N).trans
            (height_small hN)
        have hu : 0 < U N := by unfold U;positivity
        have hl2 := Real.log_pos (by norm_num : (1:ℝ)<2)
        have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
        dsimp [B,F₀]
        linarith only [hn',mul_nonneg hu.le hl,show 0 ≤ 2/Real.log 2 * U N by positivity]
      _ = _ := by simp [Nat.card_Icc,nsmul_eq_mul]
  refine (le_trans ?_ (add_le_add hh (le_refl ‖joint s L X N‖)))
  change ‖z‖ ≤ _
  simpa only [sub_add_cancel] using norm_add_le (z - joint s L X N) (joint s L X N)

def F₁ : ℝ := 2*(F₀+2)
def softY (N : ℕ) := F₁*U N*(1+Real.log N)^2

theorem F₁_pos : 0 < F₁ := by unfold F₁; have := F₀_pos; positivity

theorem soft_active {N X : ℕ} (hN : 2 ≤ N) (hNX : N ≤ X)
    (hgood : jointEnergy X N ≤ (U N)^2) (s : Sector) :
    SoftPrefix (row s N) (arg s N) (height N) (softY N) := by
  let K := height N
  let D := F₀*U N*(1+Real.log N)
  have hu : 0 < U N := by unfold U; positivity
  have hlg : 0 ≤ Real.log N := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ N by omega))
  obtain ⟨hK,hKN,-⟩ := height_bounds hN
  have hk1 : 1 ≤ K := by dsimp [K];omega
  have hl : Real.log K ≤ Real.log N :=
    Real.log_le_log (by exact_mod_cast hk1) (by exact_mod_cast hKN)
  have hD : 0 ≤ D := by dsimp [D]; have := F₀_pos; positivity
  have ha : (∑ L ∈ Icc 1 K, prefixSize (row s N) (arg s N) L / (L:ℝ)^2) ≤
      D*(1+Real.log N) + (U N*(1+Real.log N) + U N) := by
    calc
      _ ≤ ∑ L ∈ Icc 1 K, (D*(1/(L:ℝ)) + ‖joint s L X N‖/(L:ℝ)^2) := by
        refine sum_le_sum fun L hL => ?_
        have h0 : (0:ℝ) < L := by exact_mod_cast (mem_Icc.mp hL).1
        refine (div_le_div_of_nonneg_right (prefix_slice s hN hNX (mem_Icc.mp hL).2)
          (sq_nonneg _)).trans_eq ?_
        unfold D
        field_simp
      _ ≤ _ := by
        rw [sum_add_distrib,← mul_sum]
        refine add_le_add (mul_le_mul_of_nonneg_left ((sum_Icc_inv_le K hk1).trans
          (add_le_add le_rfl hl)) hD) ?_
        exact (weighted_joint s hN hk1 (hKN.trans hNX) hgood).trans
          (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hl) hu.le) le_rfl)
  unfold SoftPrefix
  refine (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  dsimp [D,softY,F₁]
  linarith only [mul_nonneg hu.le hlg,mul_nonneg hu.le (sq_nonneg (Real.log N))]

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SparseCount -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

def F₂ : ℝ := 20+16*(400+36*F₁)

theorem F₂_pos : 0 < F₂ := by unfold F₂; have := F₁_pos; positivity

def threshold (N : ℕ) : ℝ := F₂ * U N * (1+Real.log N)^3

theorem joint_safe {N X : ℕ} (hN : 2 ≤ N) (hNX : N ≤ X)
    (hgood : jointEnergy X N ≤ (U N)^2) : bothErrors N ≤ threshold N := by
  obtain ⟨hk,hkn,hdiv⟩ := height_bounds hN
  have hf := F₁_pos
  have hu : 1 ≤ U N := Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
  have hu0 : 0 < U N := by linarith
  have hln : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hk1 : (1:ℝ) ≤ height N := by exact_mod_cast (show 1 ≤ height N by omega)
  have hlk := Real.log_nonneg hk1
  have hl := Real.log_le_log (by linarith : (0:ℝ) < height N)
    (by exact_mod_cast hkn : (height N:ℝ) ≤ N)
  have hY : 0 ≤ softY N := by unfold softY; positivity
  have henv : bothErrors N ≤ 20 + 16*safeBound N (height N) (softY N) :=
    max_le_iff.mpr (soft_reciprocal_envelope (by omega : 1 ≤ N) hk hY
      (soft_active hN hNX hgood))
  have hsafe : safeBound N (height N) (softY N) ≤
      (400+36*F₁)*U N*(1+Real.log N)^3 := by
    have hh : U N ≤ U N*(1+Real.log N)^2 :=
      le_mul_of_one_le_right hu0.le (one_le_pow₀ (by linarith))
    unfold safeBound softY
    conv_rhs => rw [pow_succ _ 2,← mul_assoc]
    refine mul_le_mul ?_ (add_le_add le_rfl hl) (by positivity) (by positivity)
    linarith only [hdiv,hh]
  have h1 : 1 ≤ U N*(1+Real.log N)^3 :=
    one_le_mul_of_one_le_of_one_le hu (one_le_pow₀ (by linarith))
  unfold threshold F₂
  linarith only [henv,hsafe,h1]

def difficult (N : ℕ) : Prop := threshold N < bothErrors N

noncomputable def sparse (X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 2 X).filter difficult

theorem mem_sparse {N X : ℕ} :
    N ∈ sparse X ↔ 2 ≤ N ∧ N ≤ X ∧ threshold N < bothErrors N := by
  classical
  simp only [sparse,mem_filter,mem_Icc,difficult,and_assoc]

def topSparse (X : ℕ) : Finset ℕ := (sparse X).filter (fun N => X < 2*N)

theorem topSparse_point {N X : ℕ} (h : N ∈ topSparse X) :
    (X:ℝ)^((131:ℝ)/208) ≤ 2 * jointEnergy X N := by
  obtain ⟨he,h2⟩ := mem_filter.mp h
  obtain ⟨hN,hNX,hbad⟩ := mem_sparse.mp he
  have hW : (U N)^2 ≤ jointEnergy X N := le_of_not_gt (fun hw =>
    hbad.not_ge (joint_safe hN hNX hw.le))
  have hX : (X:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast h2.le
  have hp : (2:ℝ)^((131:ℝ)/208) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (131:ℝ)/208 ≤ 1)
  have hu : (N:ℝ)^((131:ℝ)/208) = (U N)^2 := by
    unfold U
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul (by positivity)]
    norm_num
  calc
    _ ≤ (2*(N:ℝ))^((131:ℝ)/208) := Real.rpow_le_rpow (by positivity) hX (by norm_num)
    _ = (2:ℝ)^((131:ℝ)/208) * (U N)^2 := by
      rw [Real.mul_rpow (by norm_num) (by positivity),hu]
    _ ≤ _ := mul_le_mul hp hW (sq_nonneg _) (by norm_num)

theorem topSparse_bound {X : ℕ} (hX : 2 ≤ X) :
    ((topSparse X).card:ℝ) ≤ 120*(X:ℝ)^((77:ℝ)/104)*(1+Real.log X)^2 := by
  have hx0 : (0:ℝ) < X := by positivity
  have hsub : topSparse X ⊆ Icc 1 X := by
    intro N hN
    obtain ⟨h1,h2,-⟩ := mem_sparse.mp (mem_filter.mp hN).1
    exact mem_Icc.mpr ⟨by omega,h2⟩
  have he : (X:ℝ)^((77:ℝ)/104) * (X:ℝ)^((131:ℝ)/208) =
      (X:ℝ) * (X:ℝ)^((77:ℝ)/208) := by
    conv_rhs => lhs; rw [← Real.rpow_one (X:ℝ)]
    rw [← Real.rpow_add hx0,← Real.rpow_add hx0]
    norm_num
  have hscale := (scale_bounds hX le_rfl).2.2
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (X:ℝ)^((131:ℝ)/208))
  calc
    _ = ∑ _N ∈ topSparse X, (X:ℝ)^((131:ℝ)/208) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ N ∈ topSparse X, 2*jointEnergy X N := sum_le_sum fun _ h => topSparse_point h
    _ ≤ ∑ N ∈ Icc 1 X, 2*jointEnergy X N :=
      sum_le_sum_of_subset_of_nonneg hsub (fun N _ _ =>
        mul_nonneg (by norm_num) (jointEnergy_nonneg X N))
    _ ≤ 2*(30*X*(scale X:ℝ)*(1+Real.log X)^2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (jointEnergy_mean (by omega)) (by norm_num)
    _ ≤ 2*(30*X*(2 * (X:ℝ)^((77:ℝ)/208))*(1+Real.log X)^2) := by gcongr
    _ = 120*((X:ℝ)*(X:ℝ)^((77:ℝ)/208))*(1+Real.log X)^2 := by ring
    _ = _ := by rw [← he];ring

theorem sparse_split (X : ℕ) :
    (sparse X).card = (sparse (X/2)).card + (topSparse X).card := by
  have hu : sparse X = sparse (X/2) ∪ topSparse X := by
    ext i
    simp only [mem_union,topSparse,mem_filter,mem_sparse]
    constructor
    · rintro ⟨h2,hX,hb⟩
      by_cases h : X < 2*i
      · exact Or.inr ⟨⟨h2,hX,hb⟩,h⟩
      · exact Or.inl ⟨h2,by omega,hb⟩
    · rintro (⟨h2,hX,hb⟩|⟨h,-⟩)
      · exact ⟨h2,by omega,hb⟩
      · exact h
  have hd : Disjoint (sparse (X/2)) (topSparse X) := by
    rw [disjoint_left]
    intro N hN h'
    have h1 := (mem_sparse.mp hN).2.1
    have h2 := (mem_filter.mp h').2
    omega
  rw [hu,card_union_of_disjoint hd]

theorem halve_power_sparse (X : ℕ) :
    ((X/2:ℕ):ℝ)^((77:ℝ)/104) ≤ 3/4*(X:ℝ)^((77:ℝ)/104) := by
  have hl : (4:ℝ)/3 ≤ (2:ℝ)^((77:ℝ)/104) := by
    have h : (4:ℝ)/3 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    rw [Real.sqrt_eq_rpow] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  have h2 : (2:ℝ)*((X/2:ℕ):ℝ) ≤ X := by
    exact_mod_cast (show 2*(X/2) ≤ X by omega)
  have hh := Real.rpow_le_rpow (by positivity) h2 (by norm_num : 0 ≤ (77:ℝ)/104)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hh
  have hh' := (mul_le_mul_of_nonneg_right hl
    (by positivity : 0 ≤ ((X/2:ℕ):ℝ)^((77:ℝ)/104))).trans hh
  linarith only [hh']

theorem sparse_count (X : ℕ) :
    ((sparse X).card:ℝ) ≤
      480*(X:ℝ)^((77:ℝ)/104)*(1+Real.log X)^2 := by
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    by_cases hX : 2 ≤ X
    · have h1 : 1 ≤ X/2 := by omega
      have h2 : X/2 < X := by omega
      have h3 : (1:ℝ) ≤ ((X/2:ℕ):ℝ) := by exact_mod_cast h1
      have h4 : (0:ℝ) < ((X/2:ℕ):ℝ) := by linarith
      have hl := Real.log_le_log h4 (by exact_mod_cast h2.le : ((X/2:ℕ):ℝ) ≤ X)
      have hl0 := Real.log_nonneg h3
      have hh : ((sparse (X/2)).card:ℝ) ≤
          480*(3/4*(X:ℝ)^((77:ℝ)/104))*(1+Real.log X)^2 := by
        refine (ih (X/2) h2).trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left (halve_power_sparse X) (by norm_num))
          (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hl) 2)
          (by positivity) (by positivity)
      rw [sparse_split,Nat.cast_add]
      linarith only [hh,topSparse_bound hX]
    · have he : sparse X = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro N hN
        obtain ⟨h1,h2,-⟩ := mem_sparse.mp hN
        omega
      rw [he,card_empty,Nat.cast_zero]
      positivity

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- SimultaneousSparse -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

theorem threshold_le_eps {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      threshold N ≤ C*(N:ℝ)^(((131:ℝ)/416)+ε) := by
  let δ := ε/3
  have hd : 0 < δ := by unfold δ; linarith
  have hf := F₂_pos
  refine ⟨F₂*(1+1/δ)^3, by positivity,fun N hN => ?_⟩
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hx : (0:ℝ) < N := by linarith
  have hl := Real.log_nonneg h1
  have hlg : 1+Real.log N ≤ (1+1/δ)*(N:ℝ)^δ := by
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    exact add_le_add (Real.one_le_rpow h1 hd.le) (Real.log_le_rpow_div hx.le hd)
  have hu : 0 < U N := by unfold U;positivity
  unfold threshold
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlg 3)
    (by positivity : 0 ≤ F₂*U N)).trans_eq ?_
  rw [mul_pow,← Real.rpow_natCast ((N:ℝ)^δ) 3,← Real.rpow_mul hx.le,
    show δ*((3:ℕ):ℝ) = ε by unfold δ; push_cast;ring,Real.rpow_add hx,U]
  ring

/-- Both exact target inequalities, with a quantitatively controlled exceptional set. -/
theorem simultaneous_sparse :
    (letI := Classical.propDecidable;
∃ γ : ℝ,
  Filter.Tendsto
    (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (M : ℝ))
    Filter.atTop (nhds γ) ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ X : ℕ, ∃ E : Finset ℕ, E ⊆ Icc 2 X ∧
        (E.card:ℝ) ≤ 480*(X:ℝ)^((77:ℝ)/104)*(1+Real.log X)^2 ∧
        ∀ N : ℕ, 2 ≤ N → N ≤ X → N ∉ E →
        |(Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 ≤ (N : ℤ)} : ℝ) -
          Real.pi * (N : ℝ)| ≤
          C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε) ∧
        |(Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ((Nat.divisors n).card : ℝ))) -
          ((N : ℝ) * Real.log (N : ℝ) + (2 * γ - 1) * (N : ℝ))| ≤
          C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε)) := by
  refine ⟨Real.eulerMascheroniConstant,harmonic_sub_log_tendsto,fun ε he => ?_⟩
  obtain ⟨C,hC,hb⟩ := threshold_le_eps he
  refine ⟨C,hC,fun X => ⟨sparse X,?_,sparse_count X,?_⟩⟩
  · intro N hmem
    obtain ⟨hN,hX,-⟩ := mem_sparse.mp hmem
    exact mem_Icc.mpr ⟨hN,hX⟩
  · intro N hN hNX hg
    have hh : bothErrors N ≤ threshold N :=
      le_of_not_gt (fun h => hg (mem_sparse.mpr ⟨hN,hNX,h⟩))
    exact max_le_iff.mp (hh.trans (hb N hN))

/-- The sole residual pointwise issue after the estimates above. -/
def SparseControl : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 23/1248 →
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, N ∈ sparse N →
      bothErrors N ≤ C*(N:ℝ)^(((131:ℝ)/416)+ε)

/-- This is a conditional implication, not a proof of SparseControl. -/
theorem frozen_of_sparse_control (h : SparseControl) :
    (letI := Classical.propDecidable;
∃ γ : ℝ,
  Filter.Tendsto
    (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (M : ℝ))
    Filter.atTop (nhds γ) ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 2 ≤ N →
        |(Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 ≤ (N : ℤ)} : ℝ) -
          Real.pi * (N : ℝ)| ≤
          C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε) ∧
        |(Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ((Nat.divisors n).card : ℝ))) -
          ((N : ℝ) * Real.log (N : ℝ) + (2 * γ - 1) * (N : ℝ))| ≤
          C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε)) := by
  refine ⟨Real.eulerMascheroniConstant,harmonic_sub_log_tendsto,fun ε he => ?_⟩
  by_cases hwide : 23/1248 < ε
  · obtain ⟨C,hC,hbed⟩ := total_of_wide_epsilon hwide
    exact ⟨C,hC,fun N hN => max_le_iff.mp (hbed N hN)⟩
  obtain ⟨B,hB,hgood⟩ := threshold_le_eps he
  obtain ⟨C,hC,hbad⟩ := h ε he (le_of_not_gt hwide)
  refine ⟨max B C,lt_of_lt_of_le hB (le_max_left _ _),fun N hN => ?_⟩
  have hh : bothErrors N ≤ max B C*(N:ℝ)^(((131:ℝ)/416)+ε) := by
    by_cases hmem : N ∈ sparse N
    · exact (hbad N hmem).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · have hq : bothErrors N ≤ threshold N :=
        le_of_not_gt (fun hv => hmem (mem_sparse.mpr ⟨hN,le_rfl,hv⟩))
      exact (hq.trans (hgood N hN)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact max_le_iff.mp hh

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
