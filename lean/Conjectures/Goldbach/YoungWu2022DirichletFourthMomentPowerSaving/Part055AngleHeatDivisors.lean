import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part053AspectGainBox
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part010PowerWindow
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part003SwitchedDivisorRectangle
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part016RSGaussian
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part023HeckeParameterProfile
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part017RAEndpoint
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part004AngleHeatExtend

-- AngleHeatDivisors
section
open Finset Real

namespace YoungWu.Angle.Heat.Hecke

variable {w m n d p K N : ℕ}

abbrev PairIndex := Σ _ : ℕ, ℕ × ℕ
abbrev Quad := ℕ × ℕ × ℕ × ℕ

def pairSet (N : ℕ) : Finset PairIndex :=
  (Icc 1 N).sigma fun n => n.divisors ×ˢ n.divisors

def quadSet (N : ℕ) : Finset Quad :=
  Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N

def encodePair (x : PairIndex) : Quad :=
  let a := x.2.1
  let b := x.2.2
  (a.gcd b, a/(a.gcd b), b/(a.gcd b), x.1/(a.lcm b))

def quadProduct (q : Quad) : ℕ := q.1 * q.2.1 * q.2.2.1 * q.2.2.2

def decodeQuad (q : Quad) : PairIndex :=
  ⟨quadProduct q, q.1 * q.2.1, q.1 * q.2.2.1⟩

theorem pair_valid {z : PairIndex} (hz : z ∈ pairSet N) :
    encodePair z ∈ quadSet N ∧ decodeQuad (encodePair z) = z := by
  rcases z with ⟨n, a, b⟩
  simp only [pairSet, mem_sigma, mem_Icc, mem_product] at hz
  obtain ⟨⟨np, nu⟩, ha, hb⟩ := hz
  have ap := Nat.pos_of_mem_divisors ha
  have bp := Nat.pos_of_mem_divisors hb
  have an := Nat.dvd_of_mem_divisors ha
  have bn := Nat.dvd_of_mem_divisors hb
  have au := (Nat.le_of_dvd np an).trans nu
  have bu := (Nat.le_of_dvd np bn).trans nu
  have dp := Nat.gcd_pos_of_pos_left b ap
  have da := Nat.gcd_dvd_left a b
  have db := Nat.gcd_dvd_right a b
  have ka := Nat.le_of_dvd ap da
  have kb := Nat.le_of_dvd bp db
  have dv := Nat.lcm_dvd an bn
  have lp := Nat.lcm_pos ap bp
  have e : a.gcd b * (a / a.gcd b) * (b / a.gcd b) = a.lcm b := by
    rw [Nat.mul_div_cancel' da]
    apply Nat.eq_of_mul_eq_mul_left dp
    rw [Nat.gcd_mul_lcm, mul_left_comm, Nat.mul_div_cancel' db]
  constructor
  · simp only [quadSet, mem_product, mem_Icc, encodePair]
    exact ⟨⟨dp, ka.trans au⟩, ⟨Nat.div_pos ka dp, (Nat.div_le_self ..).trans au⟩,
      ⟨Nat.div_pos kb dp, (Nat.div_le_self ..).trans bu⟩,
      Nat.div_pos (Nat.le_of_dvd np dv) lp, (Nat.div_le_self ..).trans nu⟩
  · rw [Nat.mul_div_cancel' da] at e
    simp only [decodeQuad, quadProduct, encodePair, e, Nat.mul_div_cancel' da,
      Nat.mul_div_cancel' db, Nat.mul_div_cancel' dv]

theorem pair_le_quad (N : ℕ) :
    (∑ z ∈ pairSet N, (z.1 : ℝ)⁻¹) ≤ ∑ q ∈ quadSet N, (quadProduct q : ℝ)⁻¹ := by
  refine sum_le_sum_of_injOn encodePair ?_ ?_ ?_ fun _ _ _ => by positivity
  · intro x hx y hy he
    exact (pair_valid hx).2.symm.trans ((congrArg decodeQuad he).trans (pair_valid hy).2)
  · intro q hq
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hq
    exact (pair_valid hz).1
  · intro x hx
    have e : quadProduct (encodePair x) = x.1 := congrArg Sigma.fst (pair_valid hx).2
    rw [e]

theorem divisor_square (N : ℕ) :
    (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ)^2 / n) ≤ (1 + log N)^4 := by
  have u := pair_le_quad N
  have a : (∑ z ∈ pairSet N, (z.1 : ℝ)⁻¹) =
      ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ)^2 / n := by
    simp [pairSet, sum_sigma, card_product, pow_two, div_eq_mul_inv]
  have b : (∑ q ∈ quadSet N, (quadProduct q : ℝ)⁻¹) =
      (∑ n ∈ Icc 1 N, (n : ℝ)⁻¹)^4 := by
    rw [show (4:ℕ) = 2 + 2 by decide, pow_add, pow_two]
    simp only [quadSet, sum_product, quadProduct, Nat.cast_mul, mul_inv, sum_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    exact sum_congr rfl fun l _ => by ring
  rw [a, b] at u
  exact u.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (harmonic_sum N) 4)

end YoungWu.Angle.Heat.Hecke
end

-- AngleHeatFourth
section
open Finset Real

namespace YoungWu.Angle.Heat.Hecke

variable {w m n d p K N : ℕ}

theorem dyad_choice (kp : 0 < K) :
    ∃ s : ℕ, 4*K ≤ 2^s ∧ 2^s ≤ 8*K ∧ (s:ℝ)+1 ≤ 16*(1+log K) := by
  let s := Nat.log 2 (4*K) + 1
  have hi : 2^s ≤ 8*K := by
    rw [show s = Nat.log 2 (4*K) + 1 from rfl, pow_succ]
    have h := Nat.pow_log_le_self 2 (show 4*K ≠ 0 by positivity)
    omega
  refine ⟨s, (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le, hi, ?_⟩
  have h := log_le_log (show 0 < (2:ℝ)^s by positivity)
    (show (2:ℝ)^s ≤ 8*K by exact_mod_cast hi)
  rw [log_pow, log_mul (by norm_num) (by positivity)] at h
  have b := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at b
  have lk := log_nonneg (show 1 ≤ (K:ℝ) by exact_mod_cast kp)
  nlinarith only [h, b, lk, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8),
    Nat.cast_nonneg (α := ℝ) s]

theorem polylog_cost {ε : ℝ} (ep : 0 < ε) (d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {x : ℝ}, 1 ≤ x → (1+log x)^d ≤ B * x^ε := by
  rcases d.eq_zero_or_pos with rfl | dp
  · exact ⟨1, one_pos, fun hx => by
      rw [pow_zero, one_mul]; exact one_le_rpow hx ep.le⟩
  let t := ε / (d:ℝ)
  have tp : 0 < t := by unfold t; positivity
  refine ⟨(1+t⁻¹)^d, by positivity, ?_⟩
  intro x hx
  have xp : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (show 0 < x^t by positivity)
  rw [log_rpow xp] at h
  have hl : log x ≤ t⁻¹ * x^t := (le_inv_mul_iff₀ tp).mpr (by linarith)
  have h' : 1+log x ≤ (1+t⁻¹)*x^t := by
    rw [add_mul, one_mul]
    exact add_le_add (one_le_rpow hx tp.le) hl
  have id : t*(d:ℝ) = ε := div_mul_cancel₀ _ (by positivity)
  have l := log_nonneg hx
  convert pow_le_pow_left₀ (by positivity) h' d using 1
  rw [mul_pow, ← rpow_mul_natCast xp.le, id]

end YoungWu.Angle.Heat.Hecke
end

-- RSMixed
section
open Finset Real
namespace YoungWu.Angle.Heat.Hecke

variable {w K p s : ℕ} {I : Finset ℕ}

noncomputable def rsBody (I : Finset ℕ) (p w : ℕ) (x y : Vector) : ℂ :=
  ∑ m ∈ I, ∑ n ∈ I, ((x m * y n : ℝ) : ℂ) * pet w (p*m) n

theorem rsBody_eq (hw : 2 ≤ w) (hp : p.Prime)
    (hi : ∀ n ∈ I, 0 < n ∧ n < p) (x y : Vector) :
    2 * (w:ℂ) * rsBody I p w x y =
      ((spec w (fun l => l p * dot I y l * dot I x l):ℝ):ℂ) := by
  let H := family hw
  rw [spec_eq hw,rsBody]
  simp only [dot,sum_mul,mul_sum,Complex.ofReal_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨mp,ml⟩ := hi m hm
  have cm := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt mp ml)
  rw [H.trace (Nat.mul_pos hp.pos mp) (hi n hn).1,Complex.ofReal_sum,mul_sum,mul_sum]
  have l := lam_coprime H (a:=p) (b:=m)
  unfold H at l ⊢
  refine sum_congr rfl fun i _ => ?_
  rw [l i hp.pos mp cm]
  push_cast
  ring

theorem rsBody_le (hw : 2 ≤ w) (hp : p.Prime)
    (rp : ∀ (H : Family w) i, |H.lam i p| ≤ 2)
    (hi : ∀ n ∈ I, 0 < n ∧ n < p) (x y : Vector) :
    2 * (w:ℝ) * ‖rsBody I p w x y‖ ≤ cost I w x + cost I w y := by
  have e := congrArg norm (rsBody_eq hw hp hi x y)
  rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs] at e
  rw [e,cost,cost,← spec_add,spec_eq hw,spec_eq hw]
  refine (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  let H := family hw
  have u : 0 ≤ 2 * (w:ℝ) * H.omega i := mul_nonneg (by positivity) (H.positive _).le
  rw [abs_mul, abs_of_nonneg u]
  apply mul_le_mul_of_nonneg_left _ u
  rw [abs_mul,abs_mul]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (rp H i) (abs_nonneg _)) (abs_nonneg _)).trans
  have t := sq_nonneg (|dot I x (H.lam i)| - |dot I y (H.lam i)|)
  rw [sub_sq,sq_abs,sq_abs] at t
  linarith only [t]

theorem rsVarying :
    ∃ C : ℝ, 0 < C ∧ ∀ {K s p : ℕ}, 6 ≤ K → 4*K ≤ 2^s → 2^s ≤ 8*K →
      p.Prime → (2^s)^2 < p →
      (∀ w ∈ weights K, ∀ (H : Family w) i, |H.lam i p| ≤ 2) →
      ∀ (x y : ℕ → Vector), Monotone x → x 0 = 0 → Monotone y → y 0 = 0 →
      ∀ b : ℕ → ℂ, (∀ w ∈ weights K, ‖b w‖ ≤ 4) →
      ‖∑ w ∈ weights K, b w * rsBody (Icc 1 ((2^s)^2)) p w (x w) (y w)‖ ≤
      C * (K:ℝ) * ((s:ℝ)+1)^4 *
        (norm2 (Icc 1 ((2^s)^2)) (x (2^s)) + norm2 (Icc 1 ((2^s)^2)) (y (2^s))) := by
  obtain ⟨C,cp,c⟩ := varying_sieve
  refine ⟨C,cp,?_⟩
  intro K s p hk lo hi hp small rp x y mx zx my zy b bd
  let R := Icc 1 ((2^s)^2)
  have pos : 0 < K := by omega
  have i : ∀ n ∈ R, 0 < n ∧ n < p :=
    fun _ h => ⟨(mem_Icc.mp h).1,lt_of_le_of_lt (mem_Icc.mp h).2 small⟩
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < K by positivity)
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg K)).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ w ∈ weights K, (cost R w (x w) + cost R w (y w)) := by
      refine sum_le_sum fun w hw => ?_
      rw [norm_mul,← mul_assoc]
      apply le_trans _ (rsBody_le (on_weights pos hw) hp (rp w hw) i _ _)
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have k : (2:ℝ)*K ≤ (w:ℝ) := by exact_mod_cast (mem_Icc.mp hw).1
      linarith only [k,mul_le_mul_of_nonneg_left (bd w hw) (Nat.cast_nonneg K)]
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact (add_le_add (c hk lo hi x mx zx) (c hk lo hi y my zy)).trans_eq (by ring)

end YoungWu.Angle.Heat.Hecke
end

-- RAVectors
section
open Real Finset

namespace YoungWu.Angle.RA
open Heat.Hecke

noncomputable def height (w : ℕ) : ℝ := degree w / (4*π)

theorem height_pos {w : ℕ} (hw : 0 < w) : 0 < height w := by
  unfold height degree
  have h : 0 < 2*w-1 := by omega
  positivity

theorem height_mono : Monotone height := by
  intro i j hij
  unfold height degree
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)

noncomputable def rVec (K : ℕ) (s t : ℝ) (w r : ℕ) : ℝ :=
  if 0 < w ∧ r ≤ K^2 ∧ (r:ℝ) ≤ height w * exp (-(s+t)/2) then 1/√(r:ℝ) else 0

noncomputable def lVec (K h w l : ℕ) : ℝ :=
  if 0 < w ∧ l ≤ K^2 then
    (l.divisors.card:ℝ)/√(l:ℝ) * Wreal (2*log h + log l - 2*log (height w))
  else 0

theorem rVec_zero (K : ℕ) (s t : ℝ) : rVec K s t 0 = 0 := by
  ext r
  simp [rVec]

theorem lVec_zero (K h : ℕ) : lVec K h 0 = 0 := by
  ext r
  simp [lVec]

theorem rVec_mono (K : ℕ) (s t : ℝ) : Monotone (rVec K s t) := by
  intro i j hij r
  unfold rVec
  split_ifs with a b b
  · exact le_rfl
  · exact (b ⟨a.1.trans_le hij, a.2.1, a.2.2.trans
      (mul_le_mul_of_nonneg_right (height_mono hij) (exp_pos _).le)⟩).elim
  · positivity
  · exact le_rfl

theorem lVec_mono (K h : ℕ) : Monotone (lVec K h) := by
  intro i j hij l
  unfold lVec
  split_ifs with a b b
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Wreal_antitone (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (log_le_log (height_pos a.1) (height_mono hij)) (by norm_num)) _)
  · exact (b ⟨a.1.trans_le hij, a.2⟩).elim
  · exact mul_nonneg (by positivity) (Wreal_range _).1
  · exact le_rfl

theorem rVec_norm (K w N : ℕ) (s t : ℝ) :
    norm2 (Icc 1 N) (rVec K s t w) ≤ 1 + log N := by
  apply le_trans _ (harmonic_sum N)
  refine sum_le_sum fun i _ => ?_
  unfold rVec
  split_ifs
  · rw [div_pow, one_pow, sq_sqrt (Nat.cast_nonneg i), one_div]
  · rw [zero_pow (by decide : 2 ≠ 0)]
    positivity

theorem lVec_norm (K h w N : ℕ) :
    norm2 (Icc 1 N) (lVec K h w) ≤ (1 + log N)^4 := by
  apply le_trans _ (divisor_square N)
  refine sum_le_sum fun i _ => ?_
  unfold lVec
  split_ifs
  · have cmp := pow_le_pow_left₀ (Wreal_range (2*log h + log i - 2*log (height w))).1
      (Wreal_range _).2 2
    rw [mul_pow, div_pow, sq_sqrt (Nat.cast_nonneg i)]
    exact mul_le_of_le_one_right (by positivity) (cmp.trans (by norm_num))
  · rw [zero_pow (by decide : 2 ≠ 0)]
    positivity

theorem both_norm (K h w d : ℕ) (s t : ℝ) :
    norm2 (Icc 1 ((2^d)^2)) (rVec K s t w) +
    norm2 (Icc 1 ((2^d)^2)) (lVec K h w) ≤
    18 * ((d:ℝ)+1)^4 := by
  let N : ℕ := (2^d)^2
  have np : 0 < N := by unfold N; positivity
  have l := log_dyadic (s := d) np le_rfl
  have lx : 0 ≤ 1 + log N := add_nonneg zero_le_one
    (log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast np))
  refine (add_le_add (rVec_norm K w N s t) (lVec_norm K h w N)).trans ?_
  apply (add_le_add l (pow_le_pow_left₀ lx l 4)).trans
  have a : 1 ≤ (d:ℝ)+1 := by simp
  have b : (d:ℝ)+1 ≤ ((d:ℝ)+1)^4 := le_self_pow₀ a (by decide)
  linarith only [b]

noncomputable def hardWeight (b : ℝ → ℂ) (K : ℕ) (T₀ T₁ s t : ℝ) (w : ℕ) : ℂ :=
  if T₀ * exp ((s-t)/2) < height w ∧ height w ≤ T₁ * exp ((s-t)/2)
    then 2 * coef b K w else 0

theorem hardWeight_norm {b : ℝ → ℂ} (hb : ∀ x, ‖b x‖ ≤ 1)
    (K : ℕ) (T₀ T₁ s t : ℝ) (w : ℕ) :
    ‖hardWeight b K T₀ T₁ s t w‖ ≤ 4 := by
  unfold hardWeight
  split_ifs
  · simp only [coef, norm_mul, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_ofNat]
    linarith only [hb (degree w / K)]
  · simp

end YoungWu.Angle.RA

open Real Finset

namespace YoungWu.Angle.RA
open Heat.Hecke

variable {K p h w r l N : ℕ} {T₀ T₁ s t : ℝ} {b : ℝ → ℂ}

noncomputable def hardCore (b : ℝ → ℂ) (p K h r l : ℕ) (T₀ T₁ s t : ℝ) (w : ℕ) : ℂ :=
  hardWeight b K T₀ T₁ s t w *
    (if (r:ℝ) ≤ height w * exp (-(s+t)/2) then W (2*log h + log l - 2*log (height w))
     else 0) * pet w (p*r) l

noncomputable def hardSlice (b : ℝ → ℂ) (p K h : ℕ) (T₀ T₁ s t : ℝ) : ℂ :=
  ∑ r ∈ Icc 1 (K^2), ∑ l ∈ Icc 1 (K^2),
    (charge p h r l : ℂ) * ∑ w ∈ weights K, hardCore b p K h r l T₀ T₁ s t w

noncomputable def hardBlock (b : ℝ → ℂ) (p K : ℕ) (T₀ T₁ s t : ℝ) : ℂ :=
  ∑ h ∈ Icc 1 K, hardSlice b p K h T₀ T₁ s t

theorem factor_hardCore (wp : 0 < w) (rk : r ≤ K^2) (lk : l ≤ K^2) :
    (charge p h r l : ℂ) * hardCore b p K h r l T₀ T₁ s t w =
      ((1 / ((h:ℝ)*√p) : ℝ) : ℂ) *
        (hardWeight b K T₀ T₁ s t w *
          (((rVec K s t w r * lVec K h w l : ℝ) : ℂ) * pet w (p*r) l)) := by
  simp only [hardCore, rVec, lVec, wp, rk, lk, true_and, if_true]
  split_ifs
  · rw [charge, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    unfold W
    push_cast
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · simp

theorem pad_vectors (kn : K^2 ≤ N) :
    rsBody (Icc 1 N) p w (rVec K s t w) (lVec K h w) =
    rsBody (Icc 1 (K^2)) p w (rVec K s t w) (lVec K h w) := by
  have sub : Icc 1 (K^2) ⊆ Icc 1 N := Icc_subset_Icc le_rfl kn
  have gap {i : ℕ} (hi : i ∈ Icc 1 N) (no : i ∉ Icc 1 (K^2)) : ¬ i ≤ K^2 :=
    fun e => no (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, e⟩)
  unfold rsBody
  calc
    _ = ∑ r ∈ Icc 1 (K^2), ∑ l ∈ Icc 1 N,
        ((rVec K s t w r * lVec K h w l : ℝ) : ℂ) * pet w (p*r) l := by
      symm
      refine sum_subset sub fun r hr no => ?_
      simp [rVec, gap hr no]
    _ = _ := by
      refine sum_congr rfl fun r _ => ?_
      symm
      refine sum_subset sub fun l hl no => ?_
      simp [lVec, gap hl no]

theorem roll_triple (I J : Finset ℕ) (F : ℕ → ℕ → ℕ → ℂ) :
    (∑ r ∈ I, ∑ l ∈ I, ∑ w ∈ J, F r l w) =
      ∑ w ∈ J, ∑ r ∈ I, ∑ l ∈ I, F r l w := by
  calc
    _ = ∑ r ∈ I, ∑ w ∈ J, ∑ l ∈ I, F r l w :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

theorem hardSlice_eq (kp : 0 < K) (kn : K^2 ≤ N) :
    hardSlice b p K h T₀ T₁ s t =
    ((1 / ((h:ℝ)*√p) : ℝ) : ℂ) * ∑ w ∈ weights K,
      hardWeight b K T₀ T₁ s t w *
        rsBody (Icc 1 N) p w (rVec K s t w) (lVec K h w) := by
  unfold hardSlice
  simp_rw [mul_sum]
  rw [roll_triple]
  refine sum_congr rfl fun w hw => ?_
  rw [pad_vectors kn, rsBody]
  simp_rw [mul_sum]
  refine sum_congr rfl fun r hr => sum_congr rfl fun l hl => ?_
  exact factor_hardCore (lt_of_lt_of_le (by decide : 0 < 2) (on_weights kp hw))
    (mem_Icc.mp hr).2 (mem_Icc.mp hl).2

theorem hardSlice_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {K d p : ℕ}, 6 ≤ K → 4*K ≤ 2^d → 2^d ≤ 8*K →
      p.Prime → (2^d)^2 < p →
      (∀ w ∈ weights K, ∀ (H : Family w) i, |H.lam i p| ≤ 2) →
      ∀ b : ℝ → ℂ, (∀ x, ‖b x‖ ≤ 1) → ∀ (h : ℕ) (T₀ T₁ s t : ℝ),
      ‖hardSlice b p K h T₀ T₁ s t‖ ≤
        (C * K * ((d:ℝ)+1)^8 / √p) * (h:ℝ)⁻¹ := by
  obtain ⟨C, cp, c⟩ := rsVarying
  refine ⟨18*C, by positivity, ?_⟩
  intro K d p hk lo hi hp small rp b hb h T₀ T₁ s t
  have kn : K^2 ≤ (2^d)^2 := Nat.pow_le_pow_left (by omega : K ≤ 2^d) _
  have est := c hk lo hi hp small rp (rVec K s t) (lVec K h)
    (rVec_mono ..) (rVec_zero ..) (lVec_mono ..) (lVec_zero ..)
    (hardWeight b K T₀ T₁ s t) (fun w _ => hardWeight_norm hb K T₀ T₁ s t w)
  have est' := est.trans (mul_le_mul_of_nonneg_left (both_norm K h (2^d) d s t)
    (by positivity))
  rw [hardSlice_eq (by omega : 0 < K) kn, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left est' (by positivity : 0 ≤ 1/((h:ℝ)*√p))).trans_eq
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem hardBlock_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {K p : ℕ}, 6 ≤ K → p.Prime → (8*K)^2 < p →
      (∀ w ∈ weights K, ∀ (H : Family w) i, |H.lam i p| ≤ 2) →
      ∀ b : ℝ → ℂ, (∀ x, ‖b x‖ ≤ 1) → ∀ T₀ T₁ s t : ℝ,
      ‖hardBlock b p K T₀ T₁ s t‖ ≤ C * K * (1 + log K)^9 / √p := by
  obtain ⟨C,cp,c⟩ := hardSlice_bound
  refine ⟨C*16^8, by positivity, ?_⟩
  intro K p hk hp small rp b hb T₀ T₁ s t
  obtain ⟨d,lo,hi,sl⟩ := dyad_choice (K := K) (by omega)
  have little := (Nat.pow_le_pow_left hi 2).trans_lt small
  have est := c hk lo hi hp little rp b hb
  have lk := log_nonneg (show 1 ≤ (K:ℝ) by exact_mod_cast (by omega : 1 ≤ K))
  unfold hardBlock
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (fun h _ => est h T₀ T₁ s t)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (harmonic_sum K) (by positivity)).trans
  have a := pow_le_pow_left₀ (by positivity) sl 8
  apply (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left a
      (by positivity : 0 ≤ C*(K:ℝ))) (by positivity : 0 ≤ √p))
    (by positivity : 0 ≤ 1 + log K)).trans_eq
  ring

end YoungWu.Angle.RA
end

-- RARaw
section
open Real MeasureTheory Finset Filter YoungWu.Divided YoungWu.Band.Split

namespace YoungWu.Angle.RA

variable {T T₀ T₁ t s u a C : ℝ} {p h r l d : ℕ} {z z' : ℂ} {f g : ℝ → ℂ}

def Represents (f : ℝ → ℂ) (z : ℂ) : Prop :=
  Integrable (fun s => density (-s) * f s) ∧ z = ∫ s : ℝ, density (-s) * f s

theorem Represents.congr (hf : Represents f z) (hab : ∀ s, f s = g s) :
    Represents g z := funext hab ▸ hf

theorem Represents.sub (hf : Represents f z) (hg : Represents g z') :
    Represents (fun s => f s - g s) (z - z') := by
  unfold Represents
  simp_rw [mul_sub]
  exact ⟨hf.1.sub hg.1, by rw [hf.2, hg.2, integral_sub hf.1 hg.1]⟩

theorem Represents.const_mul (hf : Represents f z) (c : ℂ) :
    Represents (fun s => c*f s) (c*z) := by
  unfold Represents
  simp_rw [mul_left_comm _ c]
  exact ⟨hf.1.const_mul c, by rw [hf.2, integral_const_mul]⟩

theorem Represents.sum {ι : Type*} {F : ι → ℝ → ℂ} {Z : ι → ℂ} {I : Finset ι}
    (hv : ∀ i ∈ I, Represents (F i) (Z i)) :
    Represents (fun s => ∑ i ∈ I, F i s) (∑ i ∈ I, Z i) := by
  unfold Represents
  simp_rw [mul_sum]
  have he (i : ι) (hi : i ∈ I) := (hv i hi).1
  refine ⟨integrable_finsetSum I he, ?_⟩
  rw [integral_finsetSum _ he]
  exact sum_congr rfl fun i hi => (hv i hi).2

noncomputable def negCost (a : ℝ) : ℝ := ∫ s, ‖density (-s)‖ * exp (a*|s|)

theorem negCost_nn (a : ℝ) : 0 ≤ negCost a :=
  integral_nonneg fun _ => by positivity

theorem Represents.bound (hf : Represents f z)
    (h : ∀ s, ‖f s‖ ≤ C * exp (a*|s|)) :
    ‖z‖ ≤ C * negCost a := by
  have i : Integrable (fun s => ‖density (-s)‖ * exp (a*|s|)) := by
    simpa only [abs_neg] using (density_weight a).comp_neg
  rw [hf.2, negCost, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (i.const_mul C)
  filter_upwards with s
  rw [norm_mul, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h s) (norm_nonneg _)

noncomputable def threshold (r T u t s : ℝ) : ℂ :=
  if r ≤ u * exp (-(s+t)/2) ∧ u ≤ T * exp ((s-t)/2) then 2 else 0

theorem threshold_rep {m : ℝ} (mp : 0 < m) (tp : 0 < T) (up : 0 < u) (t : ℝ) :
    Represents (threshold m T u t) (released m T u t) := by
  let A := {s : ℝ | m ≤ u * exp (-(s+t)/2) ∧ u ≤ T * exp ((s-t)/2)}
  have ma : MeasurableSet A := by
    have e : A = Set.Icc (shiftT T u t) (shiftR m u t) :=
      Set.ext fun s => (cutoff_iff mp tp up s t).symm
    rw [e]
    exact measurableSet_Icc
  let v (s : ℝ) := if m ≤ u * exp (-(s+t)/2) ∧ u ≤ T * exp ((s-t)/2)
    then density (-s) else 0
  have vi : Integrable v := by
    have hv : v = A.indicator (fun s : ℝ => density (-s)) := by
      funext s
      by_cases h : s ∈ A
      · rw [Set.indicator_of_mem h]
        have q : m ≤ u * exp (-(s+t)/2) ∧ u ≤ T * exp ((s-t)/2) := h
        exact if_pos q
      · rw [Set.indicator_of_notMem h]
        have q : ¬(m ≤ u * exp (-(s+t)/2) ∧ u ≤ T * exp ((s-t)/2)) := h
        exact if_neg q
    rw [hv]
    exact Band.Split.density_integrable.comp_neg.indicator ma
  have e : (fun s : ℝ => density (-s) * threshold m T u t s) = fun s => 2 * v s := by
    funext s
    unfold threshold v
    split_ifs <;> simp [mul_comm]
  unfold Represents
  rw [e]
  exact ⟨vi.const_mul _, by rw [integral_const_mul]; exact release mp tp up t⟩

theorem threshold_sub {m : ℝ} (ord : T₀ ≤ T₁) :
    threshold m T₁ u t s - threshold m T₀ u t s =
      if m ≤ u * exp (-(s+t)/2) ∧ T₀ * exp ((s-t)/2) < u ∧ u ≤ T₁ * exp ((s-t)/2)
      then 2 else 0 := by
  have c := mul_le_mul_of_nonneg_right ord (exp_pos ((s-t)/2)).le
  by_cases a : m ≤ u * exp (-(s+t)/2)
  · by_cases b : u ≤ T₀ * exp ((s-t)/2)
    · simp only [threshold,a,b,b.trans c,not_lt.mpr b,true_and,false_and,ite_true,ite_false,sub_self]
    · simp only [threshold,a,true_and,b,lt_of_not_ge b,and_false,ite_false,sub_zero]
  · simp only [threshold,a,false_and,ite_false,sub_zero]

noncomputable def den (i : Cell) : ℝ :=
  (i.1:ℝ)^2 * ((i.2.1:ℝ)^2 * ((i.2.2.1:ℝ)^2 * (i.2.2.2:ℝ)^2))

noncomputable def cellMass (i : Cell) : ℝ := 1 / den i

theorem cellMass_nn (i : Cell) : 0 ≤ cellMass i := by
  unfold cellMass den
  positivity

theorem cellMass_summable : Summable cellMass := by
  let f (i : ℕ) := 1 / (i:ℝ)^2
  have sf : Summable f := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  have nf : 0 ≤ f := by intro i; change 0 ≤ 1 / (i:ℝ)^2; positivity
  have g := sf.mul_of_nonneg sf nf nf
  have ng : 0 ≤ fun i : ℕ × ℕ => f i.1 * f i.2 := fun i => mul_nonneg (nf _) (nf _)
  have h := sf.mul_of_nonneg g nf ng
  have nh : 0 ≤ fun i : ℕ × ℕ × ℕ => f i.1 * (f i.2.1 * f i.2.2) :=
    fun i => mul_nonneg (nf _) (ng i.2)
  unfold cellMass den
  simpa only [f, one_div, mul_inv] using sf.mul_of_nonneg h nf nh

theorem short_active (hp : 0 < h) (lp : 0 < l) (up : 0 < u)
    (nz : W (2*log h + log l - 2*log u) ≠ 0) :
    (h:ℝ)^2*l ≤ 2*u^2 := by
  have a := lt_of_not_ge (fun e => nz (W_zero_log e))
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity),
    log_pow, log_pow]
  norm_num
  linarith

theorem ray_square (p r l : ℕ) (dp : 0 < d) :
    (ray (p*r) l d / (4*π))^2 * (d:ℝ)^2 = (p:ℝ)*r*l := by
  rw [ray, Nat.cast_mul]
  have a := Real.sq_sqrt (by positivity : 0 ≤ (p:ℝ)*r*l)
  field_simp
  exact a

theorem short_product (pp : 0 < p) (hp : 0 < h) (rp : 0 < r) (lp : 0 < l) (dp : 0 < d)
    (nz : W (2*log h + log l - 2*log (ray (p*r) l d / (4*π))) ≠ 0) :
    (h:ℝ)^2*(d:ℝ)^2 ≤ 2*p*r ∧ (l:ℝ) ≤ 2*(ray (p*r) l d / (4*π))^2 := by
  have a := short_active hp lp (by unfold ray; positivity) nz
  constructor
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < (l:ℝ))
    have e := mul_le_mul_of_nonneg_right a (sq_nonneg (d:ℝ))
    rw [mul_assoc (2:ℝ), ray_square p r l dp] at e
    linarith only [e]
  · have hh : 1 ≤ (h:ℝ) := by exact_mod_cast hp
    exact (le_mul_of_one_le_left (Nat.cast_nonneg l) (one_le_pow₀ hh)).trans a

noncomputable def base (p h r l d : ℕ) : ℂ :=
  (charge p h r l : ℂ) * (kl d (p*r) l * ((2*π/(d:ℝ):ℝ):ℂ)) *
    W (2*log h + log l - 2*log (ray (p*r) l d / (4*π)))

theorem charge_plain (pp : 0 < p) (hp : 0 < h) (rp : 0 < r) (lp : 0 < l) :
    charge p h r l ≤ l := by
  have a : 1 ≤ (p:ℝ) := by exact_mod_cast pp
  have b : 1 ≤ (h:ℝ) := by exact_mod_cast hp
  have c : 1 ≤ (r:ℝ) := by exact_mod_cast rp
  have e : 1 ≤ (l:ℝ) := by exact_mod_cast lp
  have z : 1 ≤ √((p:ℝ)*r*l) := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le a c) e)
  unfold charge
  exact (div_le_self (Nat.cast_nonneg l.divisors.card) (one_le_mul_of_one_le_of_one_le b z)).trans
    (by exact_mod_cast Nat.card_divisors_le_self l)

theorem base_plain (pp : 0 < p) (hp : 0 < h) (rp : 0 < r) (lp : 0 < l) (dp : 0 < d) :
    ‖base p h r l d‖ ≤ (l:ℝ)*(2*π) := by
  have k : ‖kl d (p*r) l‖ * (2*π/(d:ℝ)) ≤ 2*π := by
    apply (mul_le_mul_of_nonneg_right (kl_plain dp _ _) (by positivity : 0 ≤ 2*π/(d:ℝ))).trans_eq
    field_simp
  rw [base, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by unfold charge; positivity : 0 ≤ charge p h r l),
    Real.norm_of_nonneg (by positivity : 0 ≤ 2*π/(d:ℝ))]
  apply (mul_le_of_le_one_right (by unfold charge; positivity) (W_norm _)).trans
  exact mul_le_mul (charge_plain pp hp rp lp) k (by positivity) (by positivity)

theorem base_weighted (pp : 0 < p) (hp : 0 < h) (rp : 0 < r) (lp : 0 < l) (dp : 0 < d) :
    ‖base p h r l d * 2‖ ≤
      64*π*p * (r:ℝ)^3 * (ray (p*r) l d / (4*π))^6 * cellMass (h,r,l,d) := by
  let U := ray (p*r) l d / (4*π)
  by_cases nz : W (2*log h + log l - 2*log U) ≠ 0
  · obtain ⟨a,b⟩ := short_product pp hp rp lp dp nz
    change (l:ℝ) ≤ 2*U^2 at b
    rw [cellMass, ← div_eq_mul_one_div]
    apply (le_div_iff₀ (by unfold den; dsimp; positivity)).mpr
    rw [norm_mul, Complex.norm_ofNat]
    calc
      _ ≤ (l:ℝ)*(2*π)*2*den (h,r,l,d) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (base_plain pp hp rp lp dp) (by norm_num))
          (by unfold den; dsimp; positivity)
      _ = (4*π)*((h:ℝ)^2*(d:ℝ)^2)*(r:ℝ)^2*(l:ℝ)^3 := by
        simp only [den]
        ring
      _ ≤ (4*π)*(2*p*r)*(r:ℝ)^2*(2*U^2)^3 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left a (by positivity)) (by positivity))
          (pow_le_pow_left₀ (by positivity) b 3) (by positivity) (by positivity)
      _ = _ := by unfold U; ring
  · have zero : base p h r l d = 0 := mul_eq_zero_of_right _ (not_ne_iff.mp nz)
    rw [zero, zero_mul, norm_zero]
    exact mul_nonneg (by positivity) (cellMass_nn _)

theorem threshold_cost (tp : 0 < T) (up : 0 < u) (e : (r:ℝ) ≤ u * exp (-(s+t)/2))
    (e' : u ≤ T * exp ((s-t)/2)) :
    (r:ℝ)^3 * u^6 ≤ T^9 * exp (6*|t|) * exp (3*|s|) := by
  have rr : (r:ℝ) ≤ T * exp (-t) := by
    apply (e.trans (mul_le_mul_of_nonneg_right e' (exp_pos _).le)).trans_eq
    rw [mul_assoc, ← exp_add, show (s-t)/2 + -(s+t)/2 = -t by ring]
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) rr 3)
    (pow_le_pow_left₀ up.le e' 6) (by positivity) (by positivity)).trans
  rw [mul_pow, mul_pow, ← exp_nat_mul, ← exp_nat_mul, mul_mul_mul_comm, ← exp_add,
    ← pow_add, mul_assoc (T^9), ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  norm_num
  linarith [neg_le_abs t, le_abs_self s]

noncomputable def gate (p h r l d : ℕ) (T t s : ℝ) : ℂ :=
  base p h r l d * threshold r T (ray (p*r) l d / (4*π)) t s

theorem gate_rep (pp : 0 < p) (rp : 0 < r) (lp : 0 < l) (dp : 0 < d) (tp : 0 < T)
    (h : ℕ) (t : ℝ) : Represents (gate p h r l d T t) (raw p T t (h,r,l,d)) :=
  (threshold_rep (by positivity : 0 < (r:ℝ)) tp
    (by unfold ray; positivity : 0 < ray (p*r) l d / (4*π)) t).const_mul (base p h r l d)

theorem gate_bound (pp : 0 < p) (hp : 0 < h) (rp : 0 < r) (lp : 0 < l) (dp : 0 < d)
    (tp : 0 < T) (t s : ℝ) :
    ‖gate p h r l d T t s‖ ≤
      64*π*p*T^9*exp (6*|t|)*cellMass (h,r,l,d)*exp (3*|s|) := by
  rw [gate, threshold]
  split
  next e =>
    have q := threshold_cost tp (by unfold ray; positivity) e.1 e.2
    apply (base_weighted pp hp rp lp dp).trans
    rw [mul_assoc (64*π*(p:ℝ)) _ (_^6)]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q
      (by positivity : 0 ≤ 64*π*(p:ℝ))) (cellMass_nn (h,r,l,d))).trans_eq
    ring
  next =>
    rw [mul_zero, norm_zero]
    have n := cellMass_nn (h,r,l,d)
    positivity

theorem raw_major (pp : 0 < p) (tp : 0 < T) (t : ℝ) (i : Cell) :
    ‖raw p T t i‖ ≤ 64*π*p*T^9*negCost 3 * exp (6*|t|) * cellMass i := by
  obtain ⟨h,r,l,d⟩ := i
  by_cases a : h = 0 ∨ r = 0 ∨ l = 0 ∨ d = 0
  · rw [raw_zero p T t a, norm_zero]
    have n := negCost_nn 3
    exact mul_nonneg (by positivity) (cellMass_nn _)
  push Not at a
  obtain ⟨hp,rp,lp,dp⟩ := a
  have v := gate_bound pp (Nat.pos_of_ne_zero hp) (Nat.pos_of_ne_zero rp)
      (Nat.pos_of_ne_zero lp) (Nat.pos_of_ne_zero dp) tp t
  apply ((gate_rep pp (Nat.pos_of_ne_zero rp) (Nat.pos_of_ne_zero lp)
    (Nat.pos_of_ne_zero dp) tp h t).bound v).trans_eq
  ring

theorem raw_summable (pp : 0 < p) (tp : 0 < T) (t : ℝ) :
    Summable (raw p T t) :=
  Summable.of_norm_bounded (cellMass_summable.mul_left _) (raw_major pp tp t)

theorem released_measurable (r T u : ℝ) : Measurable (released r T u) := by
  unfold released shiftT shiftR
  have jc := J_smooth.continuous
  apply Measurable.ite measurableSet_Iic _ measurable_const
  exact Continuous.measurable (by fun_prop)

theorem raw_measurable (p : ℕ) (T : ℝ) (i : Cell) :
    Measurable (fun t => raw p T t i) := by
  obtain ⟨h,r,l,d⟩ := i
  exact measurable_const.mul (released_measurable _ _ _)

theorem raw_integrable (pp : 0 < p) (tp : 0 < T) :
    Integrable (fun t => ‖density t‖ * ∑' i, ‖raw p T t i‖) := by
  let A := 64*π*p*T^9*negCost 3
  have m : Measurable (fun t => ∑' i, ‖raw p T t i‖) :=
    Measurable.tsum fun i => (raw_measurable p T i).norm
  refine ((density_weight 6).mul_const (A * ∑' i, cellMass i)).mono'
    ((density_smooth.continuous.measurable.norm.mul m).aestronglyMeasurable) ?_
  filter_upwards with t
  have e := (raw_summable pp tp t).norm.tsum_le_tsum (raw_major pp tp t)
    (cellMass_summable.mul_left (A * exp (6*|t|)))
  rw [tsum_mul_left] at e
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (tsum_nonneg fun i => norm_nonneg _))]
  apply (mul_le_mul_of_nonneg_left e (norm_nonneg (density t))).trans_eq
  ring

end YoungWu.Angle.RA

open Real MeasureTheory Finset YoungWu.Divided YoungWu.Band.Split
open scoped SchwartzMap

namespace YoungWu.Angle.RA
open Heat.Hecke

variable {K p h r l w : ℕ} {T T₀ T₁ t : ℝ} {b : ℝ → ℂ}

noncomputable def softCore (b : ℝ → ℂ) (p K h r l : ℕ) (T t : ℝ) (w : ℕ) : ℂ :=
  coef b K w * W (2*log h + log l - 2*log (height w)) * pet w (p*r) l *
    released r T (height w) t

noncomputable def softBlock (b : ℝ → ℂ) (p K : ℕ) (T t : ℝ) : ℂ :=
  ∑ h ∈ Icc 1 K, ∑ r ∈ Icc 1 (K^2), ∑ l ∈ Icc 1 (K^2),
    (charge p h r l : ℂ) * ∑ w ∈ weights K, softCore b p K h r l T t w

theorem softCore_rep (rp : 0 < r) (wp : 0 < w) (tp : 0 < T₀) (ord : T₀ ≤ T₁) :
    Represents (fun s => hardCore b p K h r l T₀ T₁ s t w)
      (softCore b p K h r l T₁ t w - softCore b p K h r l T₀ t w) := by
  have rr : 0 < (r:ℝ) := by positivity
  have a := threshold_rep rr (tp.trans_le ord) (height_pos wp) t
  have d := threshold_rep rr tp (height_pos wp) t
  rw [softCore, softCore, ← mul_sub]
  apply ((a.sub d).const_mul _).congr
  intro s
  rw [threshold_sub ord, hardCore, hardWeight]
  by_cases i : (r:ℝ) ≤ height w * exp (-(s+t)/2) <;>
    by_cases j : T₀ * exp ((s-t)/2) < height w ∧ height w ≤ T₁ * exp ((s-t)/2) <;>
      simp only [i,j,true_and,false_and,ite_true,ite_false] <;> ring

theorem softBlock_rep (kp : 0 < K) (tp : 0 < T₀) (ord : T₀ ≤ T₁) :
    Represents (fun s => hardBlock b p K T₀ T₁ s t)
      (softBlock b p K T₁ t - softBlock b p K T₀ t) := by
  unfold softBlock hardBlock hardSlice
  rw [← sum_sub_distrib]
  refine Represents.sum fun h _ => ?_
  rw [← sum_sub_distrib]
  refine Represents.sum fun r hr => ?_
  rw [← sum_sub_distrib]
  refine Represents.sum fun l _ => ?_
  rw [← mul_sub, ← sum_sub_distrib]
  refine Represents.const_mul (Represents.sum fun w hw => ?_) _
  exact softCore_rep (mem_Icc.mp hr).1 ((by decide : 0 < 2).trans_le
    (on_weights kp hw)) tp ord

theorem softBlock_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {K p : ℕ}, 6 ≤ K → p.Prime → (8*K)^2 < p →
      (∀ w ∈ weights K, ∀ (H : Family w) i, |H.lam i p| ≤ 2) →
      ∀ b : ℝ → ℂ, (∀ x, ‖b x‖ ≤ 1) → ∀ {T₀ T₁ : ℝ}, 0 < T₀ → T₀ ≤ T₁ → ∀ t : ℝ,
      ‖softBlock b p K T₁ t - softBlock b p K T₀ t‖ ≤
        C * K * (1 + log K)^9 / √p := by
  obtain ⟨C, cp, h⟩ := hardBlock_bound
  have n := negCost_nn 0
  refine ⟨C*(1+negCost 0), by positivity, ?_⟩
  intro K p hk hp small rp b hb T₀ T₁ tp ord t
  have z : 0 ≤ 1+log K := add_nonneg zero_le_one
    (log_nonneg (show 1 ≤ (K:ℝ) by exact_mod_cast (by omega : 1 ≤ K)))
  have bound (s : ℝ) : ‖hardBlock b p K T₀ T₁ s t‖ ≤
      C * K * (1+log K)^9 / √p * exp (0*|s|) := by
    simpa using h hk hp small rp b hb T₀ T₁ s t
  apply ((softBlock_rep (by omega : 0 < K) tp ord).bound bound).trans
  apply (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one : negCost 0 ≤ 1+negCost 0)
    (by positivity : 0 ≤ C * K * (1+log K)^9 / √p)).trans_eq
  ring

end YoungWu.Angle.RA
end

-- RSModel
section
open Real Finset
namespace YoungWu.Band.Split
noncomputable section

def core (N X : ℝ) (a : ℕ) (b : Bool) (m : ℕ) : ℂ :=
  freeze N a (residue b a m) * branch b X m

def model (N X : ℝ) (a : ℕ) : ℂ :=
  2 * ∑ d ∈ cut a, shaped N a d * reciprocityFourthPhysical d a X

theorem add_mod (a m d : ℕ) :
    d ∣ residue false a m ↔ (m:ZMod d) = ((-(a:ℤ)):ZMod d) := by
  simp only [residue,Bool.false_eq_true,ite_false,Int.cast_neg,Int.cast_natCast,
    ← ZMod.natCast_eq_zero_iff,Nat.cast_add]
  rw [add_comm]
  exact add_eq_zero_iff_eq_neg

theorem sub_mod (a m d : ℕ) :
    d ∣ residue true a m ↔ (m:ZMod d) = ((a:ℤ):ZMod d) := by
  simp only [residue,ite_true,Int.cast_natCast,Nat.dist]
  rcases le_total m a with h|h
  · rw [Nat.sub_eq_zero_of_le h,add_zero,ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd' h]
  · rw [Nat.sub_eq_zero_of_le h,zero_add,eq_comm,ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd' h]

theorem combined_sum (a d : ℕ) {X : ℝ} (hx : 0 < X) :
    HasSum (fun m =>
      (if d ∣ residue false a m then branch false X m else 0) +
      (if d ∣ residue true a m then branch true X m else 0)) (reciprocityFourthPhysical d a X) := by
  have h := ((class_series 0 d (-(a:ℤ)) hx).add (class_series 0 d a hx)).add
    ((class_series 1 d (-(a:ℤ)) hx).sub (class_series 1 d a hx))
  apply h.congr_fun
  intro m
  simp only [add_mod,sub_mod,Int.cast_neg,Int.cast_natCast,branch,Bool.false_eq_true,ite_false,ite_true]
  split_ifs <;> ring

theorem model_sum (N : ℝ) {X : ℝ} (hx : 0<X) (a : ℕ) :
    HasSum (fun m => core N X a false m + core N X a true m) (model N X a) := by
  have h (d : ℕ) (_ : d ∈ cut a) := (combined_sum a d hx).mul_left (shaped N a d)
  apply ((hasSum_sum h).mul_left (2:ℂ)).congr_fun
  intro m
  simp only [core,freeze,mul_assoc,sum_mul]
  rw [← mul_add,← sum_add_distrib]
  apply congrArg (fun z : ℂ => 2 * z)
  apply sum_congr rfl
  intro d _
  split_ifs <;> ring

theorem core_sum (N : ℝ) {X : ℝ} (hx : 0<X) {a : ℕ} (ap : 0<a) (b : Bool) :
    Summable (core N X a b) := by
  obtain ⟨B,_,h⟩ := freeze_all
  apply ((branch_sum b hx).norm.mul_left (B * exp (2 * log N) * ep (-2) a)).of_norm_bounded
  intro m
  rw [core,norm_mul]
  exact mul_le_mul_of_nonneg_right (h N a (residue b a m) ap) (norm_nonneg _)

theorem model_eq (N : ℝ) {X : ℝ} (hx : 0<X) {a : ℕ} (ap : 0<a) :
    model N X a = (∑' m, core N X a false m) + ∑' m, core N X a true m := by
  rw [← (model_sum N hx a).tsum_eq,(core_sum N hx ap false).tsum_add (core_sum N hx ap true)]

theorem core_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N X : ℝ, 0<X → ∀ a : ℕ, 0<a → ∀ b : Bool,
      (∑' m, ‖core N X a b m‖) ≤ C * X * exp (2*log N) * ep (-2) a := by
  obtain ⟨B,hb,h⟩ := freeze_all
  have j := majorD_nonneg 0
  have k := majorD_nonneg 1
  have u : 0 ≤ ∑' n, damp n := tsum_nonneg damp_nonneg
  refine ⟨B*(majorD 0+majorD 1)*(∑' n, damp n),by positivity,fun N X hx a ap b => ?_⟩
  let M := B*exp (2*log N)*ep (-2) a
  let V := (majorD 0+majorD 1)*X
  have hm : 0 ≤ M := mul_nonneg (by positivity) (ep_pos ..).le
  have q (m : ℕ) : ‖core N X a b m‖ ≤ M * (V * damp m) := by
    rw [core,norm_mul]
    apply mul_le_mul (h N a _ ap) _ (norm_nonneg _) hm
    apply ((branch_le b X m).trans (add_le_add (row_bound 0 hx m) (row_bound 1 hx m))).trans_eq
    unfold V
    ring
  apply ((core_sum N hx ap b).norm.tsum_le_tsum q
    ((damp_summable.mul_left V).mul_left M)).trans_eq
  rw [tsum_mul_left,tsum_mul_left]
  unfold M V
  ring

theorem model_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N X : ℝ, 0<X → ∀ a : ℕ, 0<a →
      ‖model N X a‖ ≤ C * X * exp (2*log N) * ep (-2) a := by
  obtain ⟨B,hb,h⟩ := core_estimate
  refine ⟨2*B,by positivity,fun N X hx a ap => ?_⟩
  rw [model_eq N hx ap]
  apply (norm_add_le ..).trans
  apply (add_le_add
    ((norm_tsum_le_tsum_norm (core_sum N hx ap false).norm).trans (h N X hx a ap false))
    ((norm_tsum_le_tsum_norm (core_sum N hx ap true).norm).trans (h N X hx a ap true))).trans_eq
  ring

theorem model_reflect (a : ℕ) (N : ℝ) {X Y : ℝ} (hx : 0<X) (hy : 0<Y) :
    model N X a - model N Y a =
      2 * ∑ d ∈ cut a, shaped N a d *
        (reciprocityPositiveSum d a Y - reciprocityPositiveSum d a X) := by
  rw [model,model,← mul_sub,← sum_sub_distrib]
  apply congrArg (fun z : ℂ => 2 * z)
  apply sum_congr rfl
  intro d hd
  letI : NeZero d := ⟨Nat.ne_of_gt (mem_Icc.mp hd).1⟩
  rw [← mul_sub,reciprocity_fourth_positive_difference a hx hy]

end
end YoungWu.Band.Split

open Real Finset
namespace YoungWu.Band.Split
open YoungWu.Angle
noncomputable section

abbrev Fibre := (ℕ × ℕ) × ℕ
def reshuffle : (ℕ × Fibre) ≃ RA.Cell where
  toFun x := (x.2.1.1,x.1,x.2.2,x.2.1.2)
  invFun x := (x.2.1,(x.1,x.2.2.2),x.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def fibre (p : ℕ) (T t : ℝ) (r : ℕ) (v : Fibre) :=
  RA.raw p T t (reshuffle (r,v))

def atRow (p r : ℕ) (x y : ℝ) := model (p*exp y) (p*exp x) (p*r)
def boundary (p r : ℕ) (T y : ℝ) :=
  if y ≤ log T then atRow p r (-y) y - atRow p r (y-2*log T) y else 0

variable {p r : ℕ} {T t : ℝ}

theorem fibre_zero (p : ℕ) (T t : ℝ) (v : Fibre) : fibre p T t 0 v = 0 :=
  RA.raw_zero p T t (Or.inr (Or.inl rfl))

theorem fibre_sum (hs : Summable (RA.raw p T t)) (r : ℕ) :
    Summable (fibre p T t r) := (hs.comp_injective reshuffle.injective).prod_factor r

theorem fibre_support (pp : 0<p) (rp : 0<r) (le : t ≤ log T - log r)
    (h d : ℕ) (hd : h*d ∉ cut (p*r)) (l : ℕ) :
    density t * fibre p T t r ((h,d),l) = 0 := by
  change density t * RA.raw p T t (h,r,l,d) = 0
  rcases eq_zero_or_pos h with rfl|hp
  · rw [RA.raw_zero p T t (Or.inl rfl),mul_zero]
  rcases eq_zero_or_pos d with rfl|dp
  · rw [RA.raw_zero p T t (Or.inr (Or.inr (Or.inr rfl))),mul_zero]
  rw [← differencePrice_eq pp rp hp dp le,differencePrice,
    shaped_zero (Nat.mul_pos pp rp) (Nat.mul_pos hp dp) hd,mul_zero,zero_mul]

theorem fibre_divisor (pp : 0<p) (rp : 0<r) (le : t ≤ log T - log r)
    {D d : ℕ} (hd : d ∈ D.divisors) :
    (∑' l, density t * fibre p T t r ((D/d,d),l)) =
    (π:ℂ)*2 * shaped (p*exp (t+log r)) (p*r) D *
      ((D:ℂ)⁻¹ * (reciprocityPositiveClass d (p*r:ℕ) (xLast p T (t+log r)) -
        reciprocityPositiveClass d (p*r:ℕ) (xFirst p (t+log r)))) := by
  have dp := Nat.pos_of_mem_divisors hd
  have dv := Nat.dvd_of_mem_divisors hd
  have hp : 0<D/d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) dv) dp
  rw [← (differencePrice_sum pp rp T t D d dp).tsum_eq]
  apply tsum_congr
  intro l
  exact ((congrArg (fun k => differencePrice p r T t k d l) (Nat.div_mul_cancel dv)).symm.trans
    (differencePrice_eq pp rp hp dp le l)).symm

set_option maxHeartbeats 500000 in
theorem fibre_on (pp : 0<p) (rp : 0<r) (le : t ≤ log T - log r)
    (hs : Summable (RA.raw p T t)) :
    density t * (∑' v, fibre p T t r v) =
      (π:ℂ) * boundary p r T (t+log r) := by
  let G := fun v : ℕ × ℕ => ∑' l, density t * fibre p T t r (v,l)
  have go : ∀ h d, h*d ∉ cut (p*r) → G (h,d) = 0 := by
    intro h d u
    simp only [G,fibre_support pp rp le h d u,tsum_zero]
  have hx : 0<xFirst p (t+log r) := by unfold xFirst;positivity
  have hy : 0<xLast p T (t+log r) := by unfold xLast;positivity
  rw [← tsum_mul_left,((fibre_sum hs r).mul_left (density t)).tsum_prod]
  change (∑' v, G v) = _
  rw [arrange G go,boundary,ite_eq_left (by linarith : t+log r ≤ log T)]
  change _ = (π:ℂ) * (model (p*exp (t+log r)) (xFirst p (t+log r)) (p*r) -
    model (p*exp (t+log r)) (xLast p T (t+log r)) (p*r))
  rw [model_reflect _ _ hx hy,← mul_assoc,mul_sum]
  apply sum_congr rfl
  intro D _
  unfold reciprocityPositiveSum
  rw [← mul_sub,← sum_sub_distrib,← mul_assoc]
  simp only [mul_sum]
  apply sum_congr rfl
  intro d hd
  exact fibre_divisor pp rp le hd

theorem fibre_formula (pp : 0<p) (rp : 0<r) (T t : ℝ)
    (hs : Summable (RA.raw p T t)) :
    density t * (∑' v, fibre p T t r v) =
      (π:ℂ) * boundary p r T (t+log r) := by
  by_cases le : t ≤ log T-log r
  · exact fibre_on pp rp le hs
  have h (v : Fibre) : fibre p T t r v = 0 := by
    rcases v with ⟨⟨h,d⟩,l⟩
    change RA.raw p T t (h,r,l,d) = 0
    simp [RA.raw,released,le]
  simp only [h,tsum_zero,boundary,ite_eq_right (by linarith : ¬t+log r≤log T),mul_zero]

end
end YoungWu.Band.Split

open Real MeasureTheory Set
namespace YoungWu.Band.Split
noncomputable section

def reduced (p : ℕ) (x y : ℝ) := ∑' j : ℕ, atRow p (j+1) x y

theorem branch_cont {p : ℕ} (hp : 0<p) {f : ℝ → ℝ} (hf : Continuous f)
    (b : Bool) (m : ℕ) : Continuous (fun y => branch b (p*exp (f y)) m) := by
  have h (κ : ℕ) (hk : κ ≤ 1) : Continuous (fun y => row κ (p*exp (f y)) m) := by
    rcases eq_zero_or_pos m with rfl|hm
    · simp only [row_zero];exact continuous_const
    simp only [row,← transform_short (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hm)]
    exact continuous_const.mul ((transform_cont (short_integrable hk p m)).comp hf)
  cases b
  · exact (h 0 (by decide)).add (h 1 le_rfl)
  · exact (h 0 (by decide)).sub (h 1 le_rfl)

theorem core_cont {p : ℕ} (hp : 0<p) {f : ℝ → ℝ} (hf : Continuous f)
    (a : ℕ) (b : Bool) (m : ℕ) :
    Continuous (fun y => core (p*exp y) (p*exp (f y)) a b m) := by
  refine Continuous.mul ?_ (branch_cont hp hf b m)
  refine continuous_const.mul (continuous_finsetSum _ fun d hd => ?_)
  by_cases h : d ∣ residue b a m
  · simp only [ite_eq_left h,shaped,shape]
    have e : Continuous (fun y : ℝ => (p:ℝ)*exp y) := continuous_const.mul Real.continuous_exp
    have q : Continuous (fun y : ℝ => log ((p:ℝ)*exp y) - log a) :=
      (e.log (fun y => (mul_pos (Nat.cast_pos.mpr hp) (exp_pos y)).ne')).sub continuous_const
    exact (continuous_const.mul (density_smooth.continuous.comp q)).mul continuous_const
  · simp only [ite_eq_right h];exact continuous_const

theorem atRow_meas {p : ℕ} (hp : 0<p) {f : ℝ → ℝ} (hf : Continuous f)
    (r : ℕ) {μ : Measure ℝ} :
    AEStronglyMeasurable (fun y => atRow p r (f y) y) μ := by
  let g := fun (s : Finset ℕ) (y : ℝ) =>
    ∑ m ∈ s, (core (p*exp y) (p*exp (f y)) (p*r) false m +
      core (p*exp y) (p*exp (f y)) (p*r) true m)
  apply aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter (Finset ℕ)) (f:=g)
  · intro s
    exact (continuous_finsetSum _ fun m _ =>
      (core_cont hp hf _ false m).add (core_cont hp hf _ true m)).aestronglyMeasurable
  · exact .of_forall fun y => model_sum (p*exp y) (by positivity : 0<(p:ℝ)*exp (f y)) (p*r)

def decor (j : ℕ) := ep (-2) (j+1)

theorem decor_sum : Summable decor :=
  (summable_nat_add_iff 1).mpr (ep_sum (by norm_num : (-2:ℝ)< -1))

theorem row_price {p : ℕ} (hp : 0<p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, ∀ j : ℕ,
      ‖atRow p (j+1) x y‖ ≤ C * exp (x+2*y) * decor j := by
  obtain ⟨A,ha,h⟩ := model_estimate
  refine ⟨A*p,by positivity,fun x y j => ?_⟩
  apply (h (p*exp y) (p*exp x) (by positivity) _ (Nat.mul_pos hp (Nat.succ_pos j))).trans_eq
  rw [ep_mul _ hp (Nat.succ_pos j),log_mul (by positivity) (by positivity),log_exp,ep,
    ← mul_assoc _ _ (ep (-2) (j+1)),mul_assoc (A*(p*exp x)),← Real.exp_add,
    show 2*(log p+y)+ -2*log p=2*y by ring,Real.exp_add,decor]
  ring

theorem reduced_sum {p : ℕ} (hp : 0<p) (x y : ℝ) :
    Summable (fun j : ℕ => atRow p (j+1) x y) := by
  obtain ⟨C,_,h⟩ := row_price hp
  exact (decor_sum.mul_left _).of_norm_bounded (h x y)

structure Half (f : ℝ → ℝ) (b : ℝ) : Prop where
  cont : Continuous f
  int : IntegrableOn (fun y => exp (f y+2*y)) (Iic b)

theorem first_half (b : ℝ) : Half (fun y => -y) b := by
  refine ⟨continuous_neg,?_⟩
  apply (integrableOn_exp_mul_Iic zero_lt_one b).congr
  exact .of_forall fun y => by dsimp only;congr 1;ring

theorem last_half (b : ℝ) : Half (fun y => y-2*b) b := by
  refine ⟨by fun_prop,?_⟩
  apply ((integrableOn_exp_mul_Iic (by norm_num : (0:ℝ)<3) b).mul_const (exp (-(2*b)))).congr
  exact .of_forall fun y => by dsimp only;rw [← Real.exp_add];congr 1;ring

variable {p : ℕ} {f : ℝ → ℝ} {b : ℝ}

theorem row_integrable (hp : 0<p) (hs : Half f b) (j : ℕ) :
    IntegrableOn (fun y => atRow p (j+1) (f y) y) (Iic b) := by
  obtain ⟨C,_,h⟩ := row_price hp
  exact ((hs.int.const_mul C).mul_const (decor j)).mono' (atRow_meas hp hs.cont _)
    (.of_forall fun y => h _ _ _)

theorem reduced_integrable (hp : 0<p) (hs : Half f b) :
    IntegrableOn (fun y => reduced p (f y) y) (Iic b) := by
  obtain ⟨C,_,h⟩ := row_price hp
  have hm : AEStronglyMeasurable (fun y => reduced p (f y) y) (volume.restrict (Iic b)) := by
    apply aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter (Finset ℕ))
      (f:=fun s y => ∑ j ∈ s, atRow p (j+1) (f y) y)
    · exact fun s => Finset.aestronglyMeasurable_fun_sum _ (fun j _ => atRow_meas hp hs.cont (j+1))
    · exact .of_forall fun y => (reduced_sum hp (f y) y).hasSum
  apply ((hs.int.const_mul C).mul_const (∑' j, decor j)).mono' hm
  filter_upwards with y
  rw [reduced,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm (reduced_sum hp (f y) y).norm).trans
    ((reduced_sum hp (f y) y).norm.tsum_le_tsum (h _ _) (decor_sum.mul_left _))

theorem integrate_reduced (hp : 0<p) (hs : Half f b) :
    HasSum (fun j : ℕ => ∫ y in Iic b, atRow p (j+1) (f y) y)
      (∫ y in Iic b, reduced p (f y) y) := by
  obtain ⟨C,_,h⟩ := row_price hp
  apply hasSum_integral_of_dominated_convergence
    (fun j y => C * exp (f y+2*y) * decor j)
  · exact fun j => atRow_meas hp hs.cont (j+1)
  · exact fun j => .of_forall fun y => h _ _ j
  · exact .of_forall fun _ => decor_sum.mul_left _
  · simpa only [tsum_mul_left] using (hs.int.const_mul C).mul_const (∑' j, decor j)
  · exact .of_forall fun y => (reduced_sum hp (f y) y).hasSum

end
end YoungWu.Band.Split

open Real MeasureTheory
namespace YoungWu.Band.Split
open YoungWu.Angle
noncomputable section

def geometric (p : ℕ) (T t : ℝ) := density t * ∑' i, RA.raw p T t i

def modelEnd (p : ℕ) (T : ℝ) :=
  (∫ y in Set.Iic (log T), reduced p (-y) y) -
  ∫ y in Set.Iic (log T), reduced p (y-2*log T) y

theorem reshuffle_sum {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    {F : RA.Cell → E} (h : Summable F) (z : ∀ v : Fibre, F (reshuffle (0,v)) = 0) :
    HasSum (fun j : ℕ => ∑' v, F (reshuffle (j+1,v))) (∑' i, F i) := by
  have q := h.comp_injective reshuffle.injective
  have e : ∑' i, F i = ∑' r, ∑' v, F (reshuffle (r,v)) :=
    (reshuffle.tsum_eq F).symm.trans q.tsum_prod
  have s : Summable (fun r => ∑' v, F (reshuffle (r,v))) := q.prod
  have t := (hasSum_nat_add_iff' 1).mpr s.hasSum
  rw [e]
  simpa only [Finset.sum_range_one,z,tsum_zero,sub_zero] using t

variable {p : ℕ} {T U : ℝ}

theorem geometric_int (hp : 0<p) (ht : 0<T) : Integrable (geometric p T) := by
  apply (RA.raw_integrable hp ht).mono'
  · exact (density_smooth.continuous.measurable.mul (Measurable.tsum
      (fun i => RA.raw_measurable p T i))).aestronglyMeasurable
  · exact .of_forall fun t => by
      rw [geometric,norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_tsum_le_tsum_norm (RA.raw_summable hp ht t).norm) (norm_nonneg _)

theorem geometric_series (hp : 0<p) (ht : 0<T) :
    HasSum (fun j : ℕ => ∫ t : ℝ, density t * ∑' v, fibre p T t (j+1) v)
      (∫ t : ℝ, geometric p T t) := by
  let W := fun (j : ℕ) (t : ℝ) => ‖density t‖ * ∑' v, ‖fibre p T t (j+1) v‖
  have s (t : ℝ) : HasSum (fun j => W j t)
      (‖density t‖ * ∑' i, ‖RA.raw p T t i‖) := by
    have q : ∀ v : Fibre, ‖RA.raw p T t (reshuffle (0,v))‖ = 0 :=
      fun v => by change ‖fibre p T t 0 v‖=0;rw [fibre_zero,norm_zero]
    exact (reshuffle_sum (RA.raw_summable hp ht t).norm q).mul_left _
  apply hasSum_integral_of_dominated_convergence W
  · intro j
    exact (density_smooth.continuous.measurable.mul
      (Measurable.tsum (fun v => RA.raw_measurable p T (reshuffle (j+1,v))))).aestronglyMeasurable
  · intro j
    exact .of_forall fun t => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_tsum_le_tsum_norm (fibre_sum (RA.raw_summable hp ht t) (j+1)).norm) (norm_nonneg _)
  · exact .of_forall fun t => (s t).summable
  · simp_rw [(s _).tsum_eq]
    exact RA.raw_integrable hp ht
  · exact .of_forall fun t =>
      (reshuffle_sum (RA.raw_summable hp ht t) (fibre_zero p T t)).mul_left _

theorem boundary_integral (hp : 0<p) (T : ℝ) (j : ℕ) :
    (∫ y : ℝ, boundary p (j+1) T y) =
      (∫ y in Set.Iic (log T), atRow p (j+1) (-y) y) -
      ∫ y in Set.Iic (log T), atRow p (j+1) (y-2*log T) y := by
  rw [← integral_sub (row_integrable hp (first_half (log T)) j)
    (row_integrable hp (last_half (log T)) j),← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [boundary,Set.indicator,Set.mem_Iic]

theorem end_eq (hp : 0<p) (ht : 0<T) :
    (π:ℂ) * modelEnd p T = ∫ t : ℝ, geometric p T t := by
  have q := ((integrate_reduced hp (first_half (log T))).sub
    (integrate_reduced hp (last_half (log T)))).mul_left (π:ℂ)
  apply HasSum.unique q
  apply (geometric_series hp ht).congr_fun
  intro j
  simp only [fibre_formula hp (Nat.succ_pos j) T _ (RA.raw_summable hp ht _),
    integral_const_mul]
  rw [← boundary_integral hp T j]
  exact congrArg (fun z => (π:ℂ)*z)
    (integral_add_right_eq_self (boundary p (j+1) T) (log (j+1:ℕ))).symm

theorem endpoints (hp : 0<p) (ht : 0<T) (htU : T ≤ U) :
    integralBand (reduced p) (log T) (log U) = modelEnd p U - modelEnd p T := by
  have h := intervalIntegral.integral_Iic_sub_Iic
    (reduced_integrable hp (first_half (log T))) (reduced_integrable hp (first_half (log U)))
  rw [intervalIntegral.integral_of_le (log_le_log ht htU)] at h
  rw [integralBand,← h,modelEnd,modelEnd]
  ring

theorem reflected (hp : 0<p) (ht : 0<T) (htU : T ≤ U) :
    (π:ℂ) * integralBand (reduced p) (log T) (log U) =
      ∫ t : ℝ, density t * ∑' i, (RA.raw p U t i - RA.raw p T t i) := by
  have hu := ht.trans_le htU
  rw [endpoints hp ht htU,mul_sub,end_eq hp hu,end_eq hp ht,
    ← integral_sub (geometric_int hp hu) (geometric_int hp ht)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [geometric,(RA.raw_summable hp hu t).tsum_sub (RA.raw_summable hp ht t),mul_sub]

end
end YoungWu.Band.Split
end

-- RACharge
section
open Real MeasureTheory Finset YoungWu.Divided YoungWu.Band.Split
open scoped SchwartzMap

namespace YoungWu.Angle.RA
open Heat.Hecke

variable {K p h r l : ℕ} {T T₀ T₁ t : ℝ} {b : 𝓢(ℝ, ℂ)}

noncomputable def geoBlock (b : ℝ → ℂ) (p K : ℕ) (T t : ℝ) : ℂ :=
  ∑ h ∈ Icc 1 K, ∑ r ∈ Icc 1 (K^2), ∑ l ∈ Icc 1 (K^2),
    ∑' d, b (ray (p*r) l d / K) * raw p T t (h,r,l,d)

theorem endpoint_at (ib : Inside b) (kp : 0 < K) (rp : 0 < r) (h l : ℕ)
    (tp : 0 < T) (cut : t ≤ log (T/r)) {x : ℝ} (xp : 0 < x) :
    endpoint ib J_smooth K h r l T t (x/K) =
      b (x/K) * W (2*log h + log l - 2*log (x/(4*π))) *
        released r T (x/(4*π)) t := by
  rw [endpoint_value ib J_smooth kp rp h l tp t xp, released,
    ← log_div tp.ne' (by positivity : (r:ℝ) ≠ 0), if_pos cut, shiftT, shiftR]
  simp (disch := positivity) only [log_div, log_mul]
  ring_nf

theorem box_gap_row (ib : Inside b) (pp : 0 < p) (kp : 0 < K) (hp : 0 < h)
    (rp : 0 < r) (lp : 0 < l) (neq : p*r ≠ l) (tp : 0 < T) (t : ℝ) :
    (∑' d, b (ray (p*r) l d / K) * raw p T t (h,r,l,d)) -
      (charge p h r l : ℂ) * (∑ w ∈ weights K, softCore b p K h r l T t w) =
    endpointError ib J_smooth p K T t (h,r,l) := by
  by_cases cut : t ≤ log (T/r)
  · let B := endpoint ib J_smooth K h r l T t
    have geom : (∑' d, b (ray (p*r) l d / K) * raw p T t (h,r,l,d)) =
        (charge p h r l : ℂ) * ∑' d, geometric (p*r) l K B d := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro d
      rcases d.eq_zero_or_pos with rfl|dp
      · simp [raw, geometric]
      · unfold B geometric
        rw [endpoint_at ib kp rp h l tp cut (by unfold ray; positivity)]
        simp only [raw]
        ring
    have spec : (∑ w ∈ weights K, softCore b p K h r l T t w) =
        spectral (p*r) l K B := by
      unfold spectral
      refine sum_congr rfl fun w hw => ?_
      have wp := (show 0 < 2 by decide).trans_le (on_weights kp hw)
      have a : 0 < degree w := by
        unfold degree
        exact Nat.cast_pos.mpr (by omega)
      unfold softCore height coef B
      rw [endpoint_at ib kp rp h l tp cut a]
      ring
    have ok : allowed p T t (h,r,l) := ⟨hp,rp,lp,neq,cut⟩
    rw [geom, spec, endpointError, if_pos ok, rowDiff, mul_sub]
  · have off (u : ℝ) : released r T u t = 0 := by
      rw [released, ← log_div tp.ne' (by positivity : (r:ℝ) ≠ 0), if_neg cut]
    simp [endpointError, allowed, cut, raw, softCore, off]

noncomputable def box (K : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Icc 1 K ×ˢ (Icc 1 (K^2) ×ˢ Icc 1 (K^2))

theorem box_gap (ib : Inside b) (kp : 0 < K) (small : K^2 < p) (tp : 0 < T) (t : ℝ) :
    geoBlock b p K T t - softBlock b p K T t =
      ∑ i ∈ box K, endpointError ib J_smooth p K T t i := by
  have pp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) small
  rw [geoBlock, softBlock, box, sum_product, ← sum_sub_distrib]
  refine sum_congr rfl fun h hh => ?_
  rw [sum_product, ← sum_sub_distrib]
  refine sum_congr rfl fun r hr => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun l hl => ?_
  have rp : 0 < r := (mem_Icc.mp hr).1
  have neq : p*r ≠ l := ne_of_gt (((mem_Icc.mp hl).2.trans_lt small).trans_le
    (Nat.le_mul_of_pos_right p rp))
  exact box_gap_row ib pp kp (mem_Icc.mp hh).1 rp (mem_Icc.mp hl).1 neq tp t

theorem box_gap_bound (ib : Inside b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K p : ℕ} {T : ℝ}, 0 < K → K^2 < p → 0 < T → ∀ t : ℝ,
    ‖geoBlock b p K T t - softBlock b p K T t‖ ≤
      C * scale p K * exp (-(17/40)*t) := by
  obtain ⟨A,ap,a⟩ := endpointError_total ib
  obtain ⟨V,vp,v⟩ := J_left 5 (by norm_num : (0:ℝ) < 17/40)
  refine ⟨A*V, by positivity, ?_⟩
  intro K p T kp small tp t
  have pp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) small
  obtain ⟨sf,sb⟩ := a J_smooth (t := t) v vp.le pp kp tp
  rw [box_gap ib kp small tp t]
  apply (norm_sum_le ..).trans
  apply (sf.norm.sum_le_tsum _ (fun _ _ => norm_nonneg _)).trans
  exact sb.trans_eq (by ring)

theorem geoBlock_measurable (b : ℝ → ℂ) (p K : ℕ) (T : ℝ) :
    Measurable (geoBlock b p K T) := by
  unfold geoBlock
  refine Finset.measurable_fun_sum _ fun h _ => ?_
  refine Finset.measurable_fun_sum _ fun r _ => ?_
  refine Finset.measurable_fun_sum _ fun l _ => ?_
  exact Measurable.tsum fun d => measurable_const.mul (raw_measurable p T (h,r,l,d))

end YoungWu.Angle.RA

open Real MeasureTheory Finset Filter YoungWu.Band.Split
open scoped SchwartzMap

namespace YoungWu.Angle.RA
open Heat.Hecke

variable {K p : ℕ} {b : 𝓢(ℝ, ℂ)}

noncomputable def blockScale (p K : ℕ) : ℝ :=
  (K:ℝ)*(1+log K)^9 / √p + scale p K

theorem firstScale_nn (p : ℕ) (kp : 0 < K) :
    0 ≤ (K:ℝ)*(1+log K)^9 / √p := by
  have lk := log_nonneg (show 1 ≤ (K:ℝ) by exact_mod_cast kp)
  positivity

theorem blockScale_nn (p : ℕ) (kp : 0 < K) : 0 ≤ blockScale p K := add_nonneg (firstScale_nn p kp) (scale_nonneg ..)

theorem geoBlock_bound (ib : Inside b) (hb : ∀ x, ‖b x‖ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K p : ℕ}, 6 ≤ K → p.Prime → (8*K)^2 < p →
      (∀ w ∈ weights K, ∀ (H : Family w) i, |H.lam i p| ≤ 2) →
      ∀ {T₀ T₁ : ℝ}, 0 < T₀ → T₀ ≤ T₁ → ∀ t : ℝ,
      ‖geoBlock b p K T₁ t - geoBlock b p K T₀ t‖ ≤
        C * blockScale p K * exp |t| := by
  obtain ⟨A,ap,a⟩ := box_gap_bound ib
  obtain ⟨D,dp,d⟩ := softBlock_bound
  refine ⟨2*A+D, by positivity, ?_⟩
  intro K p hk hp small rp T₀ T₁ tp ord t
  have kp : 0 < K := by omega
  have sp := (Nat.pow_le_pow_left (show K ≤ 8*K by omega) 2).trans_lt small
  have asub : scale p K ≤ blockScale p K :=
    le_add_of_nonneg_left (firstScale_nn p kp)
  have dsub : (K:ℝ)*(1+log K)^9/√p ≤ blockScale p K :=
    le_add_of_nonneg_right (scale_nonneg ..)
  have bn := blockScale_nn p kp
  have x : exp (-(17/40)*t) ≤ exp |t| := exp_le_exp.mpr
    (by linarith [neg_le_abs t, abs_nonneg t])
  have e (T : ℝ) (hT : 0 < T) :
      ‖geoBlock b p K T t - softBlock b p K T t‖ ≤ A * blockScale p K * exp |t| :=
    (a kp sp hT t).trans (mul_le_mul (mul_le_mul_of_nonneg_left asub ap.le) x
      (exp_pos _).le (by positivity))
  have f : ‖softBlock b p K T₁ t - softBlock b p K T₀ t‖ ≤
      D * blockScale p K * exp |t| := by
    apply (d hk hp small rp b hb tp ord t).trans
    rw [show D*K*(1+log K)^9/√p = D*((K:ℝ)*(1+log K)^9/√p) by ring]
    apply (mul_le_mul_of_nonneg_left dsub dp.le).trans
    exact le_mul_of_one_le_right (by positivity) (one_le_exp (abs_nonneg _))
  have eq : geoBlock b p K T₁ t - geoBlock b p K T₀ t =
      (geoBlock b p K T₁ t - softBlock b p K T₁ t) +
      ((softBlock b p K T₁ t - softBlock b p K T₀ t) -
        (geoBlock b p K T₀ t - softBlock b p K T₀ t)) := by abel
  rw [eq]
  apply (norm_add_le ..).trans
  apply (add_le_add (e _ (tp.trans_le ord))
    ((norm_sub_le ..).trans (add_le_add f (e _ tp)))).trans_eq
  ring

noncomputable def boxIntegrand (b : ℝ → ℂ) (p K : ℕ) (T₀ T₁ t : ℝ) : ℂ :=
  density t * (geoBlock b p K T₁ t - geoBlock b p K T₀ t)

theorem boxIntegrand_bound (ib : Inside b) (hb : ∀ x, ‖b x‖ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K p : ℕ}, 6 ≤ K → p.Prime → (8*K)^2 < p →
      (∀ w ∈ weights K, ∀ (H : Family w) i, |H.lam i p| ≤ 2) →
      ∀ {T₀ T₁ : ℝ}, 0 < T₀ → T₀ ≤ T₁ →
      Integrable (boxIntegrand b p K T₀ T₁) ∧
      (∫ t, ‖boxIntegrand b p K T₀ T₁ t‖) ≤ C * blockScale p K ∧
      ‖∫ t, boxIntegrand b p K T₀ T₁ t‖ ≤ C * blockScale p K := by
  obtain ⟨C,cp,c⟩ := geoBlock_bound ib hb
  let A := ∫ t, ‖density t‖ * exp (1*|t|)
  have an : 0 ≤ A := integral_nonneg fun _ => by positivity
  refine ⟨(1+A)*C, by positivity, ?_⟩
  intro K p hk hp small rp T₀ T₁ tp ord
  have bn := blockScale_nn p (show 0 < K by omega)
  have m := (density_weight 1).const_mul (C * blockScale p K)
  have z (t : ℝ) : ‖boxIntegrand b p K T₀ T₁ t‖ ≤
      (C * blockScale p K) * (‖density t‖ * exp (1*|t|)) := by
    rw [boxIntegrand, norm_mul, one_mul, mul_left_comm (C * blockScale p K)]
    exact mul_le_mul_of_nonneg_left (c hk hp small rp tp ord t) (norm_nonneg _)
  have i : Integrable (boxIntegrand b p K T₀ T₁) :=
    m.mono' (density_smooth.continuous.measurable.mul
      ((geoBlock_measurable b p K T₁).sub (geoBlock_measurable b p K T₀))).aestronglyMeasurable
      (Eventually.of_forall z)
  have j : (∫ t, ‖boxIntegrand b p K T₀ T₁ t‖) ≤ (1+A)*C*blockScale p K := by
    apply (integral_mono i.norm m z).trans
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one : A ≤ 1+A)
      (by positivity : 0 ≤ C * blockScale p K)).trans_eq
    ring
  exact ⟨i,j,(norm_integral_le_integral_norm _).trans j⟩

end YoungWu.Angle.RA

open Real MeasureTheory Finset Filter YoungWu.Band.Split
open scoped SchwartzMap Classical

namespace YoungWu.Angle.RA
open Heat.Hecke

variable {η T₀ T₁ t : ℝ} {p K : ℕ}

theorem level_count (pp : 0 < p) : ((levels (depth p)).card : ℝ) ≤ 4*(1+log p) := by
  have le : (2:ℝ)^(Nat.log 2 p) ≤ (p:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 pp.ne'
  have a := log_le_log (by positivity) le
  rw [log_pow] at a
  have q := mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 p))
  simp [levels, depth]
  linarith

noncomputable def envelope (η : ℝ) (p : ℕ) : ℝ :=
  (1+log p)^9 * (p:ℝ)^(-1/14+η : ℝ)

theorem envelope_nn (η : ℝ) (pp : 0 < p) : 0 ≤ envelope η p := by
  have lp := log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast pp)
  unfold envelope
  positivity

theorem scale_bound (ep : 0 ≤ η) (pp : 0 < p) (ok : usable η p K) :
    blockScale p K ≤ 2 * envelope η p := by
  obtain ⟨hk,small,lim⟩ := ok
  have kp : 0 < K := by omega
  have pk : (K:ℝ) ≤ p := by
    have s : K ≤ 8*K := by omega
    have n : 1 ≤ 8*K := by omega
    exact_mod_cast s.trans ((le_self_pow₀ n (by decide : 2 ≠ 0)).trans small.le)
  have k1 : 1 ≤ (K:ℝ) := by exact_mod_cast kp
  have p1 : 1 ≤ (p:ℝ) := by exact_mod_cast pp
  have lk := log_nonneg k1
  have lp := log_nonneg p1
  have a : (K:ℝ)*(1+log K)^9/√p ≤ envelope η p := by
    have m := pow_le_pow_left₀ (by positivity : 0 ≤ 1+log K)
      (add_le_add_right (log_le_log (by positivity) pk) 1) 9
    apply (div_le_div_of_nonneg_right
      (mul_le_mul lim m (by positivity) (by positivity))
      (by positivity : 0 ≤ √p)).trans_eq
    rw [mul_comm, mul_div_assoc, sqrt_eq_rpow, ← rpow_sub (by positivity), envelope]
    ring_nf
  have z : 1/(K:ℝ)^(1/20:ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact one_le_rpow k1 (by norm_num)
  have b : scale p K ≤ envelope η p := by
    unfold scale
    apply (mul_le_of_le_one_right (by positivity) z).trans
    rw [one_div, ← rpow_neg (Nat.cast_nonneg p)]
    apply (rpow_le_rpow_of_exponent_le p1
      (by linarith : -(1/5:ℝ) ≤ -1/14+η)).trans
    exact le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right lp))
  rw [blockScale,two_mul]
  exact add_le_add a b

def LocalRP (η : ℝ) (p : ℕ) : Prop :=
  ∀ K, usable η p K → ∀ w ∈ weights K, ∀ (H : Family w) i, |H.lam i p| ≤ 2

noncomputable def nodeTerm (η : ℝ) (p : ℕ) (T₀ T₁ : ℝ) (z : Node) (t : ℝ) : ℂ :=
  if usable η p (level z) then boxIntegrand (bump z.2) p (level z) T₀ T₁ t else 0

noncomputable def gridSum (η : ℝ) (p : ℕ) (T₀ T₁ t : ℝ) : ℂ :=
  ∑ z ∈ levels (depth p), nodeTerm η p T₀ T₁ z t

theorem node_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {η T₀ T₁ : ℝ} {p : ℕ}, 0 ≤ η → p.Prime → LocalRP η p →
      0 < T₀ → T₀ ≤ T₁ → ∀ z ∈ levels (depth p),
      Integrable (nodeTerm η p T₀ T₁ z) ∧
      (∫ t, ‖nodeTerm η p T₀ T₁ z t‖) ≤ C * envelope η p := by
  obtain ⟨A,ap,a⟩ := boxIntegrand_bound (bump_inside 2) (bump_bound 2)
  obtain ⟨B,bp,b⟩ := boxIntegrand_bound (bump_inside 3) (bump_bound 3)
  refine ⟨(A+B)*2,by positivity,?_⟩
  intro η T₀ T₁ p ep hp rp tp ord z hz
  have n := envelope_nn η hp.pos
  by_cases ok : usable η p (level z)
  · have q : nodeTerm η p T₀ T₁ z = boxIntegrand (bump z.2) p (level z) T₀ T₁ := by
      funext t
      simp [nodeTerm,ok]
    rw [q]
    have k := scale_bound ep hp.pos ok
    have l := ok.1
    have o := ok.2.1
    have h := rp _ ok
    have m := (mem_product.mp hz).2
    simp only [mem_insert,mem_singleton] at m
    rcases m with m|m
    · rw [m]
      have v := a l hp o h tp ord
      refine ⟨v.1,v.2.1.trans ?_⟩
      rw [mul_assoc (A+B)]
      exact mul_le_mul (le_add_of_nonneg_right bp.le) k
        (blockScale_nn p (lt_of_lt_of_le (by decide) l)) (by positivity)
    · rw [m]
      have v := b l hp o h tp ord
      refine ⟨v.1,v.2.1.trans ?_⟩
      rw [mul_assoc (A+B)]
      exact mul_le_mul (le_add_of_nonneg_left ap.le) k
        (blockScale_nn p (lt_of_lt_of_le (by decide) l)) (by positivity)
  · have q : nodeTerm η p T₀ T₁ z = fun _ => 0 := by
      funext t
      simp [nodeTerm,ok]
    rw [q]
    refine ⟨integrable_zero _ _ _,?_⟩
    simpa using (show 0 ≤ (A+B)*2*envelope η p by positivity)

theorem grid_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {η T₀ T₁ : ℝ} {p : ℕ}, 0 ≤ η → p.Prime → LocalRP η p →
      0 < T₀ → T₀ ≤ T₁ →
      Integrable (gridSum η p T₀ T₁) ∧
      (∫ t, ‖gridSum η p T₀ T₁ t‖) ≤ C*(1+log p)^10*(p:ℝ)^(-1/14+η : ℝ) := by
  obtain ⟨C,cp,c⟩ := node_bound
  refine ⟨4*C,by positivity,?_⟩
  intro η T₀ T₁ p ep hp rp tp ord
  have h := c ep hp rp tp ord
  have s (z : Node) (hz : z ∈ levels (depth p)) := (h z hz).1
  have y (z : Node) (hz : z ∈ levels (depth p)) := (s z hz).norm
  have g : Integrable (gridSum η p T₀ T₁) := integrable_finsetSum _ s
  refine ⟨g,?_⟩
  apply (integral_mono g.norm (integrable_finsetSum _ y) (fun t => norm_sum_le ..)).trans
  rw [integral_finsetSum _ y]
  apply (sum_le_sum (fun z hz => (h z hz).2)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (level_count hp.pos)
    (mul_nonneg cp.le (envelope_nn η hp.pos))).trans_eq
  unfold envelope
  ring

end YoungWu.Angle.RA

open Real MeasureTheory Finset Filter YoungWu.Divided YoungWu.Band.Split

namespace YoungWu.Angle.RA

variable {η T₀ T₁ s t : ℝ} {p h r l d : ℕ}

noncomputable def spare (η : ℝ) : ℝ := 11/η

theorem tail_pay (ep : 0 < η) (pp : 0 < p) (big : 500 ≤ log p)
    (tp : 0 < T₁) (high : T₁ ≤ (p:ℝ)^(3/7:ℝ))
    (tail : η * log p ≤ 8 + |s| + |t|) :
    (p:ℝ)*T₁^9 ≤ exp (8*spare η)/p * exp (spare η*|t|) * exp (spare η*|s|) := by
  have a := mul_le_mul_of_nonneg_left tail (by unfold spare; positivity : 0 ≤ spare η)
  have e : spare η * (η*log p) = 11*log p := by unfold spare; field_simp
  rw [e] at a
  have b := log_le_log tp high
  rw [log_rpow (by positivity)] at b
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  simp (disch := positivity) only [log_mul, log_div, log_pow, log_exp]
  norm_num
  linarith only [a,b,big]

noncomputable def outside (η : ℝ) (p h r l d : ℕ) : ℝ :=
  1 - mask η p h r l (ray (p*r) l d)

theorem outside_range (η : ℝ) (p h r l d : ℕ) :
    0 ≤ outside η p h r l d ∧ outside η p h r l d ≤ 1 :=
  ⟨sub_nonneg.mpr (mask_range ..).2, sub_le_self _ (mask_range ..).1⟩

noncomputable def discarded (η : ℝ) (p : ℕ) (T₀ T₁ t : ℝ) (i : Cell) : ℂ :=
  (outside η p i.1 i.2.1 i.2.2.1 i.2.2.2 : ℂ) * (raw p T₁ t i - raw p T₀ t i)

noncomputable def discardedGate (η : ℝ) (p h r l d : ℕ) (T₀ T₁ t s : ℝ) : ℂ :=
  (outside η p h r l d : ℂ) * (gate p h r l d T₁ t s - gate p h r l d T₀ t s)

theorem discard_cost (ep : 0 < η) (eta : η ≤ 1/100) (pp : 0 < p) (big : 500 ≤ log p)
    (low : (p:ℝ)^(5/14:ℝ) ≤ T₀) (ord : T₀ ≤ T₁) (high : T₁ ≤ (p:ℝ)^(3/7:ℝ))
    (hp : 0 < h) (rp : 0 < r) (lp : 0 < l) (dp : 0 < d) (t s : ℝ) :
    ‖discardedGate η p h r l d T₀ T₁ t s‖ ≤
      64*π*exp (8*spare η)/p * exp ((6+spare η)*|t|) * cellMass (h,r,l,d) *
        exp ((3+spare η)*|s|) := by
  let x := ray (p*r) l d
  let u := x/(4*π)
  have up : 0 < u := by unfold u x ray; positivity
  have tp : 0 < T₁ := lt_of_lt_of_le (by positivity) (low.trans ord)
  have m := cellMass_nn (h,r,l,d)
  rw [discardedGate, gate, gate, ← mul_sub, threshold_sub ord]
  split
  next c =>
    by_cases nw : W (2*log h + log l - 2*log u) = 0
    · have z : base p h r l d = 0 := mul_eq_zero_of_right _ nw
      rw [z, zero_mul, mul_zero, norm_zero]
      positivity
    by_cases small : 8 + |s| + |t| ≤ η * log p
    · have z := inner_mask pp big eta low high tp hp rp lp up (short_active hp lp up nw)
        c.1 c.2.1 c.2.2 small
      have xu : 4*π*u = ray (p*r) l d := by unfold u x; field_simp
      rw [xu] at z
      rw [outside, z, sub_self, Complex.ofReal_zero, zero_mul, norm_zero]
      positivity
    have v := tail_pay ep pp big tp high (le_of_not_ge small)
    have q := gate_bound pp hp rp lp dp tp t s
    have qc : (r:ℝ) ≤ u*exp (-(s+t)/2) ∧ u ≤ T₁*exp ((s-t)/2) := ⟨c.1,c.2.2⟩
    rw [gate, threshold, if_pos qc] at q
    have o := outside_range η p h r l d
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg o.1]
    apply ((mul_le_of_le_one_left (norm_nonneg _) o.2).trans q).trans
    calc
      _ = (p*T₁^9) * (64*π * exp (6*|t|) * cellMass (h,r,l,d)*exp (3*|s|)) := by ring
      _ ≤ (exp (8*spare η)/p * exp (spare η*|t|) * exp (spare η*|s|)) *
          (64*π * exp (6*|t|) * cellMass (h,r,l,d)*exp (3*|s|)) :=
        mul_le_mul_of_nonneg_right v (by positivity)
      _ = _ := by
        rw [add_mul, add_mul, exp_add, exp_add]
        ring
  next =>
    rw [mul_zero, mul_zero, norm_zero]
    positivity

noncomputable def dropPrice (η : ℝ) : ℝ :=
  64*π*exp (8*spare η)*negCost (3+spare η)

theorem dropPrice_nn (η : ℝ) : 0 ≤ dropPrice η :=
  mul_nonneg (by positivity) (negCost_nn _)

theorem discarded_major (ep : 0 < η) (eta : η ≤ 1/100) (pp : 0 < p) (big : 500 ≤ log p)
    (low : (p:ℝ)^(5/14:ℝ) ≤ T₀) (ord : T₀ ≤ T₁) (high : T₁ ≤ (p:ℝ)^(3/7:ℝ))
    (t : ℝ) (i : Cell) :
    ‖discarded η p T₀ T₁ t i‖ ≤
      dropPrice η / p * exp ((6+spare η)*|t|) * cellMass i := by
  obtain ⟨h,r,l,d⟩ := i
  by_cases a : h = 0 ∨ r = 0 ∨ l = 0 ∨ d = 0
  · rw [discarded, raw_zero p T₁ t a, raw_zero p T₀ t a, sub_zero, mul_zero, norm_zero]
    have n := dropPrice_nn η
    exact mul_nonneg (by positivity) (cellMass_nn _)
  push Not at a
  obtain ⟨hh,rr,ll,dd⟩ := a
  have hp := Nat.pos_of_ne_zero hh
  have rp := Nat.pos_of_ne_zero rr
  have lp := Nat.pos_of_ne_zero ll
  have dp := Nat.pos_of_ne_zero dd
  have tp : 0 < T₀ := lt_of_lt_of_le (by positivity) low
  have rep : Represents (discardedGate η p h r l d T₀ T₁ t)
      (discarded η p T₀ T₁ t (h,r,l,d)) :=
    ((gate_rep pp rp lp dp (tp.trans_le ord) h t).sub
      (gate_rep pp rp lp dp tp h t)).const_mul (outside η p h r l d)
  apply (rep.bound (discard_cost ep eta pp big low ord high hp rp lp dp t)).trans_eq
  unfold dropPrice
  ring

theorem discarded_summable (ep : 0 < η) (eta : η ≤ 1/100) (pp : 0 < p) (big : 500 ≤ log p)
    (low : (p:ℝ)^(5/14:ℝ) ≤ T₀) (ord : T₀ ≤ T₁) (high : T₁ ≤ (p:ℝ)^(3/7:ℝ))
    (t : ℝ) : Summable (discarded η p T₀ T₁ t) :=
  Summable.of_norm_bounded (cellMass_summable.mul_left _)
    (discarded_major ep eta pp big low ord high t)

noncomputable def discardedIntegrand (η : ℝ) (p : ℕ) (T₀ T₁ t : ℝ) : ℂ :=
  density t * ∑' i, discarded η p T₀ T₁ t i

theorem discarded_total (ep : 0 < η) (eta : η ≤ 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ} {T₀ T₁ : ℝ}, 0 < p → 500 ≤ log p →
      (p:ℝ)^(5/14:ℝ) ≤ T₀ → T₀ ≤ T₁ → T₁ ≤ (p:ℝ)^(3/7:ℝ) →
      Integrable (discardedIntegrand η p T₀ T₁) ∧
      (∫ t, ‖discardedIntegrand η p T₀ T₁ t‖) ≤ C / p := by
  let D := dropPrice η
  let Z := ∑' i, cellMass i
  let H := fun t : ℝ => ‖density t‖ * exp ((6+spare η)*|t|)
  have hn : 0 ≤ ∫ t, H t := integral_nonneg fun t => by unfold H; positivity
  have dn : 0 ≤ D := dropPrice_nn _
  have zn : 0 ≤ Z := tsum_nonneg cellMass_nn
  refine ⟨1+D*Z*(∫ t, H t), by positivity, ?_⟩
  intro p T₀ T₁ pp big low ord high
  have u (t : ℝ) : ‖discardedIntegrand η p T₀ T₁ t‖ ≤ (D*Z/p) * H t := by
    have sa := discarded_summable ep eta pp big low ord high t
    have r := (norm_tsum_le_tsum_norm sa.norm).trans
      (sa.norm.tsum_le_tsum (discarded_major ep eta pp big low ord high t)
        (cellMass_summable.mul_left (D / p * exp ((6+spare η)*|t|))))
    rw [tsum_mul_left] at r
    rw [discardedIntegrand, norm_mul]
    apply (mul_le_mul_of_nonneg_left r (norm_nonneg (density t))).trans_eq
    unfold H Z D
    ring
  have m : Measurable (discardedIntegrand η p T₀ T₁) := by
    apply density_smooth.continuous.measurable.mul
    refine Measurable.tsum fun i => ?_
    exact measurable_const.mul ((raw_measurable p T₁ i).sub (raw_measurable p T₀ i))
  have v : Integrable (fun t => D*Z/p * H t) :=
    (density_weight (6+spare η)).const_mul _
  have j := v.mono' m.aestronglyMeasurable (Eventually.of_forall u)
  refine ⟨j, (integral_mono j.norm v u).trans ?_⟩
  rw [integral_const_mul]
  apply le_trans (le_of_eq (by ring : D*Z/p * (∫ t, H t) = D*Z*(∫ t, H t)/p))
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end YoungWu.Angle.RA

open Real MeasureTheory Finset Filter YoungWu.Band.Split
open scoped SchwartzMap Classical

namespace YoungWu.Angle.RA

variable {η T T₀ T₁ t : ℝ} {p : ℕ}

noncomputable def nodeWeight (η : ℝ) (p : ℕ) (z : Node) (i : Cell) : ℝ :=
  if kept η p (level z) i.1 i.2.1 i.2.2.1 then
    share z (ray (p*i.2.1) i.2.2.1 i.2.2.2) else 0

noncomputable def panel (η : ℝ) (p : ℕ) (T t : ℝ) (z : Node) (i : Cell) : ℂ :=
  (nodeWeight η p z i : ℂ) * raw p T t i

theorem panel_summable (η : ℝ) (pp : 0 < p) (tp : 0 < T) (t : ℝ) (z : Node) :
    Summable (panel η p T t z) := by
  refine Summable.of_norm_bounded (raw_summable pp tp t).norm fun i => ?_
  rw [panel, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_of_le_one_left (norm_nonneg _)
  unfold nodeWeight
  split
  · rw [abs_of_nonneg (share_nn ..)]
    exact (pane_range ..).2
  · simp

theorem panel_total (η : ℝ) (pp : 0 < p) (tp : 0 < T) (t : ℝ) (z : Node) :
    (∑' i, panel η p T t z i) =
      if usable η p (level z) then geoBlock (bump z.2) p (level z) T t else 0 := by
  by_cases ok : usable η p (level z)
  · have f := panel_summable η pp tp t z
    rw [if_pos ok,geoBlock,f.tsum_prod]
    rw [tsum_eq_sum (s:=Icc 1 (level z))]
    · refine sum_congr rfl fun h hh => ?_
      have g := f.prod_factor h
      rw [g.tsum_prod, tsum_eq_sum (s:=Icc 1 ((level z)^2))]
      · refine sum_congr rfl fun r hr => ?_
        have q := g.prod_factor r
        rw [q.tsum_prod, tsum_eq_sum (s:=Icc 1 ((level z)^2))]
        · refine sum_congr rfl fun l hl => ?_
          apply tsum_congr
          intro d
          simp [panel,nodeWeight,kept,ok,hh,hr,hl,share,bump_apply]
        · intro l hl
          simp [panel,nodeWeight,kept,hl]
      · intro r hr
        simp [panel,nodeWeight,kept,hr]
    · intro h hh
      simp [panel,nodeWeight,kept,hh]
  · simp [panel,nodeWeight,kept,ok]

theorem panel_sub (η : ℝ) (pp : 0 < p) (ta : 0 < T₀) (tb : 0 < T₁)
    (t : ℝ) (z : Node) :
    density t * (∑' i, (panel η p T₁ t z i - panel η p T₀ t z i)) =
      nodeTerm η p T₀ T₁ z t := by
  rw [(panel_summable η pp tb t z).tsum_sub (panel_summable η pp ta t z),
    panel_total η pp tb, panel_total η pp ta,nodeTerm]
  by_cases ok : usable η p (level z) <;> simp [boxIntegrand,ok]

theorem partition_cell (η : ℝ) (p : ℕ) (T₀ T₁ t : ℝ) (i : Cell) :
    raw p T₁ t i - raw p T₀ t i = discarded η p T₀ T₁ t i +
      ∑ z ∈ levels (depth p), (panel η p T₁ t z i - panel η p T₀ t z i) := by
  have eq : (∑ z ∈ levels (depth p), (panel η p T₁ t z i - panel η p T₀ t z i)) =
      (∑ z ∈ levels (depth p), (nodeWeight η p z i : ℂ)) * (raw p T₁ t i - raw p T₀ t i) := by
    rw [sum_mul]
    exact sum_congr rfl fun z _ => by rw [panel,panel,mul_sub]
  have w : (∑ z ∈ levels (depth p), (nodeWeight η p z i : ℂ)) =
      (mask η p i.1 i.2.1 i.2.2.1 (ray (p*i.2.1) i.2.2.1 i.2.2.2) : ℂ) := by
    simp only [mask,nodeWeight,Complex.ofReal_sum]
  rw [eq,w,discarded,outside,Complex.ofReal_sub,Complex.ofReal_one]
  ring

noncomputable def rawDifference (p : ℕ) (T₀ T₁ t : ℝ) : ℂ :=
  density t * ∑' i, (raw p T₁ t i - raw p T₀ t i)

theorem partition_full (ep : 0 < η) (eta : η ≤ 1/100) (pp : 0 < p) (big : 500 ≤ log p)
    (low : (p:ℝ)^(5/14:ℝ) ≤ T₀) (ord : T₀ ≤ T₁) (high : T₁ ≤ (p:ℝ)^(3/7:ℝ)) (t : ℝ) :
    rawDifference p T₀ T₁ t = discardedIntegrand η p T₀ T₁ t + gridSum η p T₀ T₁ t := by
  have ta : 0 < T₀ := lt_of_lt_of_le (by positivity) low
  have tb := ta.trans_le ord
  have sd := discarded_summable ep eta pp big low ord high t
  have sf (z : Node) (_ : z ∈ levels (depth p)) :=
    (panel_summable η pp tb t z).sub (panel_summable η pp ta t z)
  have sf' (z : Node) (hz : z ∈ levels (depth p)) :
      Summable (fun i => panel η p T₁ t z i - panel η p T₀ t z i) := sf z hz
  have part : (fun i => raw p T₁ t i - raw p T₀ t i) = fun i =>
      discarded η p T₀ T₁ t i + ∑ z ∈ levels (depth p),
        (panel η p T₁ t z i - panel η p T₀ t z i) :=
    funext (partition_cell η p T₀ T₁ t)
  rw [rawDifference, part, sd.tsum_add (summable_sum sf'),
    Summable.tsum_finsetSum sf', mul_add, mul_sum, discardedIntegrand, gridSum]
  exact congrArg (fun x : ℂ => discardedIntegrand η p T₀ T₁ t + x)
    (sum_congr rfl fun z _ => panel_sub η pp ta tb t z)

theorem tiny_tail (ep : 0 < η) (pp : 0 < p) {C : ℝ} (cp : 0 ≤ C) :
    C / p ≤ C * (1+log p)^10 * (p:ℝ)^(-1/14+η : ℝ) := by
  have a : 1 ≤ (p:ℝ) := by exact_mod_cast pp
  have b := log_nonneg a
  rw [div_eq_mul_inv, ← rpow_neg_one]
  exact mul_le_mul (le_mul_of_one_le_right cp (one_le_pow₀ (le_add_of_nonneg_right b)))
    (rpow_le_rpow_of_exponent_le a (by linarith)) (by positivity) (by positivity)

theorem raw_difference_bound (ep : 0 < η) (eta : η ≤ 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ} {T₀ T₁ : ℝ}, p.Prime → 500 ≤ log p → LocalRP η p →
      (p:ℝ)^(5/14:ℝ) ≤ T₀ → T₀ ≤ T₁ → T₁ ≤ (p:ℝ)^(3/7:ℝ) →
      Integrable (rawDifference p T₀ T₁) ∧
      (∫ t, ‖rawDifference p T₀ T₁ t‖) ≤ C*(1+log p)^10*(p:ℝ)^(-1/14+η : ℝ) := by
  obtain ⟨D,dp,d⟩ := discarded_total ep eta
  obtain ⟨A,ap,a⟩ := grid_bound
  refine ⟨D+A,by positivity,?_⟩
  intro p T₀ T₁ hp big rp low ord high
  have pp := hp.pos
  have ta : 0 < T₀ := lt_of_lt_of_le (by positivity) low
  obtain ⟨di,dc⟩ := d pp big low ord high
  obtain ⟨ai,ac⟩ := a ep.le hp rp ta ord
  have eq : rawDifference p T₀ T₁ =
      fun t => discardedIntegrand η p T₀ T₁ t + gridSum η p T₀ T₁ t :=
    funext (partition_full ep eta pp big low ord high)
  rw [eq]
  refine ⟨di.add ai,?_⟩
  apply (integral_mono (di.add ai).norm (di.norm.add ai.norm)
    (fun t => norm_add_le _ _)).trans
  change (∫ t, ‖discardedIntegrand η p T₀ T₁ t‖ + ‖gridSum η p T₀ T₁ t‖) ≤ _
  rw [integral_add di.norm ai.norm]
  apply (add_le_add (dc.trans (tiny_tail ep pp dp.le)) ac).trans_eq
  ring

end YoungWu.Angle.RA

open Real MeasureTheory
namespace YoungWu.Angle.RA
open Heat.Hecke

theorem raw_difference_eps {ε : ℝ} (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ} {T₀ T₁ : ℝ}, p.Prime → 500 ≤ log p →
      LocalRP (min (ε/2) (1/100)) p →
      (p:ℝ)^(5/14:ℝ) ≤ T₀ → T₀ ≤ T₁ → T₁ ≤ (p:ℝ)^(3/7:ℝ) →
      Integrable (rawDifference p T₀ T₁) ∧
      (∫ t, ‖rawDifference p T₀ T₁ t‖) ≤ C*(p:ℝ)^(-(1/14:ℝ)+ε) := by
  let η := min (ε/2) (1/100)
  have ha : 0 < η := lt_min (by positivity) (by norm_num)
  have hb : η ≤ 1/100 := min_le_right _ _
  have he : η ≤ ε/2 := min_le_left _ _
  obtain ⟨C,cp,c⟩ := raw_difference_bound ha hb
  obtain ⟨B,bp,b⟩ := polylog_cost (half_pos ep) 10
  refine ⟨C*B,by positivity,?_⟩
  intro p T₀ T₁ hp big rp low ord high
  have pp : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have po := zero_lt_one.trans_le pp
  obtain ⟨i,v⟩ := c hp big rp low ord high
  refine ⟨i,v.trans ?_⟩
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b pp) cp.le)
    (by positivity : 0 ≤ (p:ℝ)^(-1/14+η:ℝ))).trans
  rw [← mul_assoc C B, mul_assoc (C*B), ← rpow_add po]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le pp (by linarith)) (by positivity)

end YoungWu.Angle.RA
end

-- RSCharged
section
open Real Finset
namespace YoungWu.Band.Split
noncomputable section

def budget := ∑' n, bill n
theorem budget_nonneg : 0 ≤ budget := tsum_nonneg fun n => (bill_pos _).le

theorem reflect_sum (a : ℕ) : Summable (reflectBill a) ∧ ∑' m, reflectBill a m ≤ budget := by
  have e : ∀ m ∉ range (a+1), reflectBill a m = 0 := by
    intro m hn
    exact ite_eq_right (by simp only [mem_range] at hn;omega : ¬m ≤ a)
  refine ⟨summable_of_ne_finset_zero e,?_⟩
  rw [tsum_eq_sum e]
  calc
    _ = ∑ m ∈ range (a+1), bill (a+1-1-m) := by
      apply sum_congr rfl
      intro m hm
      simp [reflectBill,Nat.le_of_lt_succ (mem_range.mp hm)]
    _ = ∑ m ∈ range (a+1), bill m := sum_range_reflect bill _
    _ ≤ budget := bill_sum.sum_le_tsum _ (fun m _ => (bill_pos _).le)

theorem local_norm_bound {C : ℝ} (hc : LocalCost C)
    {p a : ℕ} (ha : p ∣ a) (ap : 0<a) {X : ℝ} (hx : 0<X)
    (N : ℝ) (b : Bool) :
    Summable (localDiff p N X b a) ∧
      ∑' m, ‖localDiff p N X b a m‖ ≤
        (4*C*budget) * (X*exp (log N/8)*off a) := by
  let M := 2*C*(X*exp (log N/8)*off a)
  have mp : 0 ≤ M := by
    have u := hc.pos
    have h := off_pos a
    unfold M
    positivity
  obtain ⟨h,g⟩ := reflect_sum a
  have v := (bill_sum.add h).mul_left M
  have u := v.of_norm_bounded (hc.diff_bound ha ap hx N b)
  refine ⟨u,(u.norm.tsum_le_tsum (hc.diff_bound ha ap hx N b) v).trans ?_⟩
  rw [tsum_mul_left,bill_sum.tsum_add h]
  apply (mul_le_mul_of_nonneg_left (add_le_add_right g budget) mp).trans_eq
  unfold M budget
  ring

def maskCost := residueCost 0 + residueCost 1
theorem maskCost_nonneg : 0 ≤ maskCost := add_nonneg (residueCost_nonneg _) (residueCost_nonneg _)

theorem branch_blocked {p : ℕ} (hp : 0 < p) (b : Bool) {X : ℝ} (hx : 0 < X) :
    ∑' m, ‖blocked p (branch b X) m‖ ≤ maskCost * X * damp p := by
  have h := (blocked_sum p (row_summable 0 hx)).norm
  have j := (blocked_sum p (row_summable 1 hx)).norm
  apply le_trans _ (show (∑' m, (‖blocked p (row 0 X) m‖ + ‖blocked p (row 1 X) m‖))
      ≤ maskCost * X * damp p by
    rw [h.tsum_add j,maskCost,add_mul,add_mul]
    exact add_le_add (blocked_norm hp 0 hx) (blocked_norm hp 1 hx))
  apply (blocked_sum p (branch_sum b hx)).norm.tsum_le_tsum _ (h.add j)
  intro m
  by_cases hm : p ∣ m
  · simpa only [blocked,ite_eq_left hm] using branch_le b X m
  · simp [blocked,hm]

def nonunitRow (p : ℕ) (N X : ℝ) (b : Bool) (a m : ℕ) :=
  freeze N a (residue b a m) * blocked p (branch b X) m

theorem nonunitRow_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p a : ℕ, 0<p → 0<a → ∀ N X : ℝ, 0<X → ∀ b : Bool,
      Summable (nonunitRow p N X b a) ∧
      ∑' m, ‖nonunitRow p N X b a m‖ ≤ C * (X*exp (2*log N)*damp p*ep (-2) a) := by
  obtain ⟨B,hb,h⟩ := freeze_all
  have hn := maskCost_nonneg
  refine ⟨B*maskCost,by positivity,fun p a hp ap N X hx b => ?_⟩
  let M := B * exp (2*log N) * ep (-2) a
  have hm : 0 ≤ M := mul_nonneg (by positivity) (ep_pos ..).le
  have u (m : ℕ) : ‖nonunitRow p N X b a m‖ ≤ M * ‖blocked p (branch b X) m‖ := by
    rw [nonunitRow,norm_mul]
    exact mul_le_mul_of_nonneg_right (h N a (residue b a m) ap) (norm_nonneg _)
  have t := (blocked_sum p (branch_sum b hx)).norm.mul_left M
  have j := t.of_norm_bounded u
  refine ⟨j,(j.norm.tsum_le_tsum u t).trans ?_⟩
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left (branch_blocked hp b hx) hm).trans_eq
  unfold M
  ring

def baseError (p : ℕ) (N X : ℝ) :=
  X * exp (log N/8) * off p + X * exp (2*log N) * damp p * ep (-2) p

theorem split_off {p r : ℕ} (hp : 0<p) (hr : 0<r) :
    off (p*r) ≤ off p * bill r ∧ ep (-2) (p*r) ≤ ep (-2) p * bill r := by
  have j := log_nonneg (by exact_mod_cast hr : (1:ℝ)≤r)
  unfold off
  rw [ep_mul _ hp hr,ep_mul (-2) hp hr]
  constructor <;> apply mul_le_mul_of_nonneg_left _ (ep_pos _ _).le <;>
    rw [bill,ep,ep,Real.exp_le_exp] <;> linarith

def gap (p : ℕ) (N X : ℝ) (b : Bool) (a m : ℕ) :=
  localDiff p N X b a m - nonunitRow p N X b a m

set_option maxHeartbeats 450000 in
theorem gap_norm :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, 0<p → ∀ N X : ℝ, 0<X → ∀ b : Bool, ∀ r : ℕ,
      Summable (gap p N X b (p*(r+1))) ∧
      ∑' m, ‖gap p N X b (p*(r+1)) m‖ ≤ C * baseError p N X * bill (r+1) := by
  obtain ⟨A,ha⟩ := local_cost
  obtain ⟨B,hb,h⟩ := nonunitRow_bound
  have a0 := ha.pos
  have bl := budget_nonneg
  let R := 4*A*budget
  have hpR : 0 ≤ R := by unfold R;positivity
  refine ⟨R+B,by positivity,fun p hp N X hx b r => ?_⟩
  have ap := Nat.mul_pos hp (Nat.succ_pos r)
  obtain ⟨hs,hl⟩ := local_norm_bound ha (dvd_mul_right p (r+1)) ap hx N b
  obtain ⟨ht,hk⟩ := h p _ hp ap N X hx b
  have hj : Summable (gap p N X b (p*(r+1))) := hs.sub ht
  refine ⟨hj,(hj.norm.tsum_le_tsum (fun m => norm_sub_le ..) (hs.norm.add ht.norm)).trans ?_⟩
  rw [hs.norm.tsum_add ht.norm]
  apply (add_le_add hl hk).trans
  obtain ⟨fo,fe⟩ := split_off hp (Nat.succ_pos r)
  have d := damp_nonneg p
  have u := bill_pos (r+1)
  have v := ep_pos (-2) p
  have w := off_pos p
  apply (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left fo (by positivity)) hpR)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left fe (by positivity)) hb)).trans
  unfold baseError
  change R * _ + B * _ ≤ _
  linarith only [show 0 ≤ B*(X*exp (log N/8)*off p)*bill (r+1) by positivity,
    show 0 ≤ R*(X*exp (2*log N)*damp p*ep (-2) p)*bill (r+1) by positivity]

end
end YoungWu.Band.Split

open Real
namespace YoungWu.Band.Split
noncomputable section

def billTail := ∑' j : ℕ, bill (j+1)

theorem billTail_nonneg : 0 ≤ billTail := tsum_nonneg fun _ => (bill_pos _).le

theorem bill_pay {f : ℕ → ℂ} {g : ℕ → ℝ} (hg : Summable g) {C : ℝ}
    (h : ∀ j : ℕ, ‖f j‖ ≤ C * g j) :
    Summable f ∧ ‖∑' j, f j‖ ≤ C * ∑' j, g j := by
  have s := hg.mul_left C
  have t := s.of_norm_bounded h
  refine ⟨t,(norm_tsum_le_tsum_norm t.norm).trans ?_⟩
  exact (t.norm.tsum_le_tsum h s).trans_eq (tsum_mul_left ..)

theorem tail_pay {f : ℕ → ℂ} {C : ℝ} (h : ∀ j : ℕ, ‖f j‖ ≤ C * bill (j+1)) :
    Summable f ∧ ‖∑' j, f j‖ ≤ C * billTail :=
  bill_pay ((summable_nat_add_iff 1).mpr bill_sum) h

theorem gap_eq (p : ℕ) (N X : ℝ) (b : Bool) (r m : ℕ) :
    gap p N X b (p*(r+1)) m =
      forward p N X b (r,m) - core N X (p*(r+1)) b m := by
  cases b <;> by_cases h : p ∣ m <;>
    simp [gap,localDiff,nonunitRow,forward,admitted,opposite,above,core,
      signal,onUnit,blocked,h,sub_mul]

def slice (p : ℕ) (N X : ℝ) (b : Bool) (r : ℕ) :=
  ∑' m, gap p N X b (p*(r+1)) m

variable {p : ℕ} {N X : ℝ}

theorem slice_eq (hp : 0 < p) (hx : 0 < X) (N : ℝ) (b : Bool) (r : ℕ) :
    slice p N X b r =
      (∑' m, forward p N X b (r,m)) - ∑' m, core N X (p*(r+1)) b m := by
  rw [← ((forward_sum hp N hx b).prod_factor r).tsum_sub
    (core_sum N hx (Nat.mul_pos hp (Nat.succ_pos r)) b)]
  exact tsum_congr (gap_eq p N X b r)

theorem forward_decomp (hp : 0 < p) (hx : 0 < X) (N : ℝ)
    (f : Summable (slice p N X false)) (g : Summable (slice p N X true)) :
    (∑' v, forward p N X false v) + (∑' v, forward p N X true v) -
      (∑' r : ℕ, model N X (p*(r+1))) =
    (∑' r, slice p N X false r) + ∑' r, slice p N X true r := by
  have hf := forward_sum hp N hx false
  have hg := forward_sum hp N hx true
  have h : (∑' r : ℕ, model N X (p*(r+1))) =
      ((∑' v, forward p N X false v) + (∑' v, forward p N X true v)) -
      ((∑' r, slice p N X false r) + (∑' r, slice p N X true r)) := by
    rw [hf.tsum_prod,hg.tsum_prod,← hf.prod.tsum_add hg.prod,← f.tsum_add g,
      ← (hf.prod.add hg.prod).tsum_sub (f.add g)]
    apply tsum_congr
    intro r
    rw [model_eq N hx (Nat.mul_pos hp (Nat.succ_pos r)),slice_eq hp hx,slice_eq hp hx]
    ring
  rw [h,sub_sub_cancel]

theorem forward_total :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, 0 < p → ∀ N X : ℝ, 0 < X →
      ‖(∑' v, forward p N X false v) + (∑' v, forward p N X true v) -
        (∑' r : ℕ, model N X (p*(r+1)))‖ ≤ C * baseError p N X := by
  obtain ⟨A,ha,h⟩ := gap_norm
  have hb := billTail_nonneg
  refine ⟨2*A*billTail,by positivity,fun p hp N X hx => ?_⟩
  have l (b : Bool) : Summable (slice p N X b) ∧
      ‖∑' r, slice p N X b r‖ ≤ A * baseError p N X * billTail := by
    apply tail_pay
    intro r
    obtain ⟨s,e⟩ := h p hp N X hx b r
    exact (norm_tsum_le_tsum_norm s.norm).trans e
  rw [forward_decomp hp hx N (l false).1 (l true).1]
  apply (norm_add_le ..).trans
  exact (add_le_add (l false).2 (l true).2).trans_eq (by ring)

theorem drop_unit (p m : ℕ) (a : ℂ) (f : ℕ → ℂ) :
    ‖a * onUnit p f m‖ ≤ ‖a * f m‖ := by
  rw [onUnit]
  split
  · rw [mul_zero,norm_zero];exact norm_nonneg _
  · exact le_rfl

theorem row_zero_cost {C : ℝ} (hc : LocalCost C) (p : ℕ) (N : ℝ) (hx : 0 < X) :
    ‖∑' n, backRow p N X (0,n)‖ ≤ C * (X*exp (-(7/8)*log N)) * budget := by
  refine (bill_pay bill_sum ?_).2
  intro n
  simp only [backRow,admitted,below,mul_zero,add_zero]
  exact (drop_unit ..).trans (hc.diag X N false n hx)

theorem row_succ_cost {C : ℝ} (hc : LocalCost C) (hp : 0 < p) (N : ℝ)
    (hx : 0 < X) (r : ℕ) :
    ‖∑' n, backRow p N X (r+1,n)‖ ≤ C * budget * baseError p N X * bill (r+1) := by
  have cp := hc.pos
  have u := budget_nonneg
  have ap := Nat.mul_pos hp (Nat.succ_pos r)
  let a := p*(r+1)
  have h (n : ℕ) : ‖backRow p N X (r+1,n)‖ ≤ C * (X*exp (log N/8)*off a) * bill n := by
    rw [backRow,admitted,below]
    apply (drop_unit ..).trans
    rw [mul_assoc C]
    change ‖home N n * branch false X (n+a)‖ ≤ C * atScale X N a n
    rcases eq_zero_or_pos n with rfl|hn
    · rw [home_zero,zero_mul,norm_zero]
      exact mul_nonneg cp (atScale_nonneg hx ..)
    · exact hc.rev X N false a n (n+a) hx ap (by omega) hn (by omega) (by omega)
  apply (bill_pay bill_sum h).2.trans
  have s := (split_off hp (Nat.succ_pos r)).1
  have d := damp_nonneg p
  have e := ep_pos (-2) p
  have b := bill_pos (r+1)
  calc
    _ = C * budget * (X*exp (log N/8)*off (p*(r+1))) := by unfold a budget;ring
    _ ≤ C * budget * (X*exp (log N/8)*(off p * bill (r+1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s (by positivity)) (by positivity)
    _ ≤ _ := by
      unfold baseError
      linarith only [show 0 ≤ C*budget*(X*exp (2*log N)*damp p*ep (-2) p)*bill (r+1)
        by positivity]

theorem reverse_total :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ p : ℕ, 0 < p → ∀ N X : ℝ, 0 < X →
      ‖∑' v, backRow p N X v‖ ≤
        A * (X*exp (-(7/8)*log N)) + B * baseError p N X := by
  obtain ⟨C,hc⟩ := local_cost
  have cp := hc.pos
  have u := budget_nonneg
  have v := billTail_nonneg
  refine ⟨C*budget,C*budget*billTail,by positivity,by positivity,fun p hp N X hx => ?_⟩
  have s := backRow_sum hp N hx
  rw [s.tsum_prod,s.prod.tsum_eq_zero_add]
  apply (norm_add_le ..).trans
  apply (add_le_add (row_zero_cost hc p N hx)
    (tail_pay (row_succ_cost hc hp N hx)).2).trans_eq
  ring

theorem small_ratio (hp : p.Prime) : ‖2*((p-1:ℕ):ℂ)⁻¹‖ ≤ 4/(p:ℝ) := by
  have u : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  rw [norm_mul,norm_inv,Complex.norm_natCast,Nat.cast_sub hp.one_lt.le,Nat.cast_one,
    Complex.norm_ofNat,← div_eq_mul_inv]
  exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)

theorem principal_total {η : ℝ} (he : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, p.Prime → ∀ N X : ℝ, 0 < X → X ≤ p →
      ‖principal p N X‖ ≤ C * (exp ((1/2+η)*log N)/p) := by
  obtain ⟨A,ha,f⟩ := unit_home he
  obtain ⟨B,hb,g⟩ := unit_principal
  refine ⟨4*A*B,by positivity,fun p hp N X hx hxq => ?_⟩
  rw [principal,norm_mul,norm_mul (∑' n, onUnit p (home N) n)]
  have h := mul_le_mul (f p N) (g p hp X hx hxq) (norm_nonneg _) (by positivity)
  apply (mul_le_mul (small_ratio hp) h (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).trans_eq
  ring

end
end YoungWu.Band.Split

open Real MeasureTheory
namespace YoungWu.Band.Split
noncomputable section

variable {p : ℕ} {η : ℝ}

theorem damp_ep (hp : p.Prime) :
    damp p = 2 * exp (-(3/2)*log p) := by
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  rw [damp_prime hp,sqrt_ep hp.pos,ep,show -(3/2)*log p = -(1/2*log p)-log p by ring,
    Real.exp_sub,exp_log pp,Real.exp_neg]
  ring

theorem base_error_eq (hp : p.Prime) (x y : ℝ) :
    baseError p (p*exp y) (p*exp x) =
      exp (3*log p/64+x+y/8) + 2 * exp (-(log p)/2+x+2*y) := by
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  rw [baseError,damp_ep hp,log_mul pp.ne' (exp_pos y).ne',log_exp,
    show (p:ℝ)*exp x=exp (log p+x) by rw [Real.exp_add,exp_log pp]]
  unfold off ep
  congr 1
  · rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  · rw [mul_left_comm _ (2:ℝ),mul_assoc (2:ℝ),
      ← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 2
    ring

theorem diagonal_eq (hp : p.Prime) (x y : ℝ) :
    (p*exp x) * exp (-(7/8)*log (p*exp y)) =
      exp (log p/8+x-7*y/8) := by
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  rw [log_mul pp.ne' (exp_pos y).ne',log_exp,
    show (p:ℝ)*exp x=exp (log p+x) by rw [Real.exp_add,exp_log pp],← Real.exp_add]
  congr 1
  ring

theorem principal_eq (hp : p.Prime) (η y : ℝ) :
    exp ((1/2+η)*log (p*exp y))/p = exp ((1/2+η)*(log p+y)-log p) := by
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  rw [Real.exp_sub,exp_log pp,log_mul pp.ne' (exp_pos y).ne',log_exp]

theorem gross_combine {A B C D x y z w : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hd : 0 ≤ D) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    A*(y+2*w)+(B*z+C*(y+2*w))+D*x ≤ (2*A+B+2*C+D)*(x+y+z+w) := by
  have h1 : y+2*w ≤ 2*(x+y+z+w) := by linarith
  have h2 : z ≤ x+y+z+w := by linarith
  have h3 : x ≤ x+y+z+w := by linarith
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 ha)
    (add_le_add (mul_le_mul_of_nonneg_left h2 hb) (mul_le_mul_of_nonneg_left h1 hc)))
      (mul_le_mul_of_nonneg_left h3 hd)).trans_eq
  ring

def error (p : ℕ) [Fact p.Prime] (x y : ℝ) : ℂ := full p x y - reduced p x y

theorem error_rows (p : ℕ) [Fact p.Prime] (x y : ℝ) :
    error p x y =
      ((∑' v, forward p (p*exp y) (p*exp x) false v) +
        (∑' v, forward p (p*exp y) (p*exp x) true v) -
        ∑' r : ℕ, model (p*exp y) (p*exp x) (p*(r+1))) +
      (∑' v, backRow p (p*exp y) (p*exp x) v) - principal p (p*exp y) (p*exp x) := by
  simp only [error,full_rows,reduced,atRow]
  ring

theorem gross_bound (he : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, ∀ [Fact p.Prime], ∀ x y : ℝ, x ≤ 0 →
      ‖error p x y‖ ≤ C * gross η (log p) x y := by
  obtain ⟨A,ha,f⟩ := forward_total
  obtain ⟨B,C,hb,hc,g⟩ := reverse_total
  obtain ⟨D,hd,k⟩ := principal_total he
  refine ⟨2*A+B+2*C+D,by positivity,?_⟩
  intro p inst x y hx
  have hp := (Fact.out : p.Prime)
  have pp := prime_pos p
  have hX := mul_pos pp (exp_pos x)
  have hl : p * exp x ≤ (p:ℝ) := mul_le_of_le_one_right pp.le (Real.exp_le_one_iff.mpr hx)
  rw [error_rows]
  apply (norm_sub_le ..).trans
  apply (add_le_add ((norm_add_le ..).trans
    (add_le_add (f p hp.pos (p*exp y) _ hX) (g p hp.pos (p*exp y) _ hX)))
    (k p hp (p*exp y) _ hX hl)).trans
  rw [base_error_eq hp,diagonal_eq hp,principal_eq hp,gross]
  exact gross_combine ha hb hc hd (exp_pos _).le (exp_pos _).le (exp_pos _).le (exp_pos _).le

theorem band_sub (p : ℕ) [Fact p.Prime] (a b : ℝ) :
    integralBand (full p) a b - integralBand (reduced p) a b =
      integralBand (error p) a b := by
  have hp := (Fact.out : p.Prime).pos
  have i := (reduced_integrable hp (first_half b)).mono_set
    (show Set.Ioc a b ⊆ Set.Iic b from fun _ h => h.2)
  simp only [integralBand,error]
  rw [integral_sub (full_integrable (front_strip a b) p) i,
    integral_sub (full_integrable (back_strip b) p) (reduced_integrable hp (last_half b)),
    integral_sub (full_integrable (back_strip a) p) (reduced_integrable hp (last_half a))]
  ring

theorem band_cost (he : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, ∀ [Fact p.Prime], ∀ a b : ℝ,
      5*log p/14 ≤ a → a ≤ b → b ≤ 3*log p/7 →
      ‖integralBand (full p) a b - integralBand (reduced p) a b‖ ≤ C*goalSize η (log p) := by
  obtain ⟨C,hc,h⟩ := gross_bound he
  refine ⟨96*C,by positivity,?_⟩
  intro p inst a b ha hab hb
  have hp := log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [band_sub,integralBand]
  apply (norm_add_le ..).trans
  apply (add_le_add ((norm_sub_le ..).trans
      (add_le_add (first_sweep hc hp he.le ha hb (h p))
        (last_sweep hc hp he.le (ha.trans hab) hb (h p))))
    (last_sweep hc hp he.le ha (hab.trans hb) (h p))).trans_eq
  ring

end
end YoungWu.Band.Split

open Real MeasureTheory
namespace YoungWu.Band
open YoungWu.Angle Split
noncomputable section

theorem average_bound_rp {ε : ℝ} (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], 500 ≤ log p →
      RA.LocalRP (min (ε/2) (1/100)) p →
      ∀ {T U : ℝ}, (p:ℝ)^(5/14:ℝ) ≤ T → T ≤ U → U ≤ (p:ℝ)^(3/7:ℝ) →
        ‖average T U p‖ ≤ C * (p:ℝ)^(-(1/14:ℝ)+ε) := by
  obtain ⟨A,ha,h⟩ := band_cost (half_pos ep)
  obtain ⟨B,hb,k⟩ := RA.raw_difference_eps ep
  refine ⟨A+B,by positivity,?_⟩
  intro p inst big rp T U low ord high
  have hp := (Fact.out : p.Prime)
  have pp := prime_pos p
  have tp : 0 < T := lt_of_lt_of_le (by positivity) low
  have up := tp.trans_le ord
  have l : 5*log p/14 ≤ log T := by
    have x := log_le_log (by positivity) low
    rw [log_rpow pp] at x
    linarith
  have r : log U ≤ 3*log p/7 := by
    have x := log_le_log up high
    rw [log_rpow pp] at x
    linarith
  have q := h p _ _ l (log_le_log tp ord) r
  have g : goalSize (ε/2) (log p) = (p:ℝ)^(-(1/14:ℝ)+ε) := by
    rw [goalSize,rpow_def_of_pos pp]
    congr 1
    ring
  rw [g] at q
  have z : ‖∫ t : ℝ, density t * ∑' i, (RA.raw p U t i - RA.raw p T t i)‖ ≤
      B*(p:ℝ)^(-(1/14:ℝ)+ε) :=
    (norm_integral_le_integral_norm (RA.rawDifference p T U)).trans
      (k hp big rp low ord high).2
  rw [← reflected hp.pos tp ord,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos] at z
  have po : 1 ≤ π := by linarith [Real.pi_gt_three]
  rw [average_integral tp ord p,add_mul]
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add q ((le_mul_of_one_le_left (norm_nonneg _) po).trans z))

end
end YoungWu.Band
end
