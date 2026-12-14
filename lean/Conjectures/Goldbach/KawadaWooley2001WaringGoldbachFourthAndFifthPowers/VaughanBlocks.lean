import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.LogPhase
import Conjectures.Goldbach.VaughanCutoffIdentity

section
namespace KawadaWooley
open Finset ArithmeticFunction
noncomputable section

private theorem oscillation_unit (k : ℕ) (α : ℝ) (n : ℕ) : ‖oscillation k α n‖ = 1 := by
  have hh (y : ℝ) : ‖KawadaGauss.phase y‖ = 1 := by simp [KawadaGauss.phase,Complex.norm_exp]
  exact hh _

/-- On every subinterval the complex error from proper prime powers is bounded by their total mass. -/
theorem weighted_prime_power_error (k a b B : ℕ) (hB : 1 ≤ B) (hb : b ≤ B) (α : ℝ) :
    ‖(∑ n ∈ (Ioc a b).filter Nat.Prime, (Real.log n : ℂ) * oscillation k α n) -
      (∑ n ∈ Ioc a b, (vonMangoldt n : ℂ) * oscillation k α n)‖ ≤
      2*Real.sqrt B*Real.log B := by
  have h' : (∑ n ∈ (Ioc a b).filter Nat.Prime, (Real.log n : ℂ) * oscillation k α n) =
      ∑ n ∈ (Ioc a b).filter Nat.Prime, (vonMangoldt n : ℂ) * oscillation k α n := by
    apply sum_congr rfl
    intro n hn
    rw [vonMangoldt_apply_prime (mem_filter.mp hn).2]
  rw [h',← sum_filter_add_sum_filter_not (Ioc a b) Nat.Prime
    (fun n => (vonMangoldt n : ℂ) * oscillation k α n)]
  rw [sub_add_cancel_left, norm_neg]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ = ∑ n ∈ (Ioc a b).filter (fun n => ¬n.Prime), vonMangoldt n := by
      simp only [norm_mul,oscillation_unit,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg vonMangoldt_nonneg]
    _ ≤ ∑ n ∈ (Ioc 0 B).filter (fun n => ¬n.Prime), vonMangoldt n := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact filter_subset_filter _ (Ioc_subset_Ioc (Nat.zero_le _) hb)
      · exact fun _ _ _ => vonMangoldt_nonneg
    _ = Chebyshev.psi B - Chebyshev.theta B := by
      simp only [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hB)

/-- Monotone summation by parts with the sharp first-weight factor. -/
theorem abel_nonincreasing {a b : ℕ} (hab : a ≤ b) (w : ℕ → ℝ) (z : ℕ → ℂ) {E : ℝ}
    (hw : ∀ t, a ≤ t → 0 ≤ w t)
    (ha : ∀ t, a ≤ t → w (t+1) ≤ w t)
    (h : ∀ t, a ≤ t → t ≤ b → ‖∑ j ∈ Ioc a t, z j‖ ≤ E) :
    ‖∑ j ∈ Ioc a b, (w j : ℂ)*z j‖ ≤ w a * E := by
  let S (t : ℕ) := ∑ j ∈ Ioc a t, z j
  let W (t : ℕ) := ∑ j ∈ Ioc a t, (w j : ℂ)*z j
  have hrec : ∀ t, a ≤ t → t ≤ b →
      ‖W t - (w t : ℂ)*S t‖ ≤ (w a-w t)*E := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => simp [W,S]
    | succ t ht ih =>
      intro hb
      have hStep : W (t+1) - (w (t+1):ℂ)*S (t+1) =
          (W t - (w t:ℂ)*S t) + ((w t-w (t+1):ℝ):ℂ)*S t := by
        dsimp only [W,S]
        rw [sum_Ioc_succ_top ht,sum_Ioc_succ_top ht]
        push_cast
        ring
      rw [hStep]
      apply (norm_add_le _ _).trans
      rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (ha t ht))]
      calc
        _ ≤ (w a-w t)*E + (w t-w (t+1))*E := by
          exact add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_left (h t ht (by omega)) (sub_nonneg.mpr (ha t ht)))
        _ = _ := by ring
  change ‖W b‖ ≤ _
  calc
    _ = ‖(W b - (w b:ℂ)*S b) + (w b:ℂ)*S b‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ (w a-w b)*E + w b*E := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw b hab)]
      exact add_le_add (hrec b hab le_rfl) (mul_le_mul_of_nonneg_left (h b hab le_rfl) (hw b hab))
    _ = _ := by ring

/-- Quantitative passage in (3.32) from Mangoldt sums to the actual unweighted prime sum. -/
theorem prime_weyl_of_mangoldt (k a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (α E : ℝ)
    (h : ∀ t, a ≤ t → t ≤ b → ‖∑ n ∈ Ioc a t, (vonMangoldt n : ℂ) * oscillation k α n‖ ≤ E) :
    ‖∑ n ∈ (Ioc a b).filter Nat.Prime, oscillation k α n‖ ≤
      (E+2*Real.sqrt b*Real.log b)/Real.log a := by
  let z (n : ℕ) := if n.Prime then (Real.log n : ℂ)*oscillation k α n else 0
  let w (n : ℕ) := (Real.log n)⁻¹
  have hl {t : ℕ} (ht : a ≤ t) : 0 < Real.log (t:ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  have heq (t : ℕ) : (∑ n ∈ Ioc a t, z n) =
      ∑ n ∈ (Ioc a t).filter Nat.Prime, (Real.log n : ℂ)*oscillation k α n := by
    rw [sum_filter]
  have hpartial (t : ℕ) (ht : a ≤ t) (htb : t ≤ b) : ‖∑ n ∈ Ioc a t, z n‖ ≤ E+2*Real.sqrt b*Real.log b := by
    rw [heq]
    have hdiff := weighted_prime_power_error k a t b (by omega) htb α
    let Z := ∑ n ∈ (Ioc a t).filter Nat.Prime, (Real.log n : ℂ)*oscillation k α n
    let W := ∑ n ∈ Ioc a t, (vonMangoldt n : ℂ)*oscillation k α n
    have he := norm_add_le (Z-W) W
    rw [sub_add_cancel] at he
    change ‖Z-W‖ ≤ _ at hdiff
    change ‖Z‖ ≤ _
    have hw : ‖W‖ ≤ E := h t ht htb
    linarith only [he,hdiff,hw]
  have hcomp := abel_nonincreasing hab w z
    (fun t ht => inv_nonneg.mpr (hl ht).le)
    (fun t ht => inv_anti₀ (hl ht) (Real.log_le_log (by exact_mod_cast (show 0 < t by omega))
      (by exact_mod_cast Nat.le_succ t))) hpartial
  have hcollapse : (∑ n ∈ Ioc a b, (w n:ℂ)*z n) =
      ∑ n ∈ (Ioc a b).filter Nat.Prime, oscillation k α n := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n hn
    have hn' : Real.log (n:ℝ) ≠ 0 := (hl (mem_Ioc.mp hn).1.le).ne'
    by_cases hp : n.Prime
    · simp only [w,z,ite_eq_left hp,Complex.ofReal_inv,← mul_assoc]
      rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hn'),one_mul]
    · simp [z,hp]
  rw [hcollapse] at hcomp
  simpa only [w,div_eq_inv_mul] using hcomp

end
end KawadaWooley
end

section
namespace KawadaWooley.Vaughan
open Finset ArithmeticFunction
noncomputable section

def truncation (D : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun r => if r ≤ D then f r else 0, by simp⟩

abbrev smallMu (V : ℕ) := truncation V (moebius : ArithmeticFunction ℝ)
abbrev smallLambda (U : ℕ) := truncation U vonMangoldt
def lambdaZero (U V : ℕ) := smallMu V * smallLambda U
def lambdaOne (V : ℕ) : ArithmeticFunction ℝ := smallMu V * zeta

theorem smallMu_eq (V d : ℕ) : smallMu V d = if d ≤ V then (moebius d : ℝ) else 0 := rfl
private theorem smallLambda_eq (U d : ℕ) : smallLambda U d = if d ≤ U then vonMangoldt d else 0 := rfl

theorem lambdaOne_formula (V u : ℕ) :
    lambdaOne V u = ∑ d ∈ u.divisors, if d ≤ V then (moebius d : ℝ) else 0 := by
  rw [lambdaOne,coe_mul_zeta_apply]
  rfl

theorem lambdaOne_abs_le (V u : ℕ) : |lambdaOne V u| ≤ (u.divisors.card : ℝ) := by
  rw [lambdaOne_formula]
  calc
    _ ≤ ∑ d ∈ u.divisors, |if d ≤ V then (moebius d : ℝ) else 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ u.divisors, (1:ℝ) := by
      apply sum_le_sum
      intro d _
      split_ifs
      · exact_mod_cast abs_moebius_le_one
      · norm_num
    _ = _ := by simp

theorem lambdaZero_abs_le (U V v : ℕ) : |lambdaZero U V v| ≤ Real.log v := by
  rw [lambdaZero,ArithmeticFunction.mul_apply]
  calc
    _ ≤ ∑ d ∈ v.divisorsAntidiagonal, |smallMu V d.1 * smallLambda U d.2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ v.divisorsAntidiagonal, vonMangoldt d.2 := by
      apply sum_le_sum
      intro d hd
      rw [smallMu_eq,smallLambda_eq]
      split_ifs <;> simp only [mul_zero,zero_mul,abs_zero,abs_mul,abs_of_nonneg vonMangoldt_nonneg]
      · exact mul_le_of_le_one_left vonMangoldt_nonneg (by exact_mod_cast abs_moebius_le_one (n := d.1))
      all_goals exact vonMangoldt_nonneg
    _ = Real.log v := by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ d => vonMangoldt d)]
      exact vonMangoldt_sum

private theorem delta_minus_lambdaOne (V u : ℕ) (hV : 1 ≤ V) :
    ((1 : ArithmeticFunction ℝ) - lambdaOne V) u = if V < u then -lambdaOne V u else 0 := by
  rw [sub_apply]
  split_ifs with h
  · have hu : u ≠ 1 := by omega
    simp [hu]
  · have hu : u ≤ V := by omega
    have he : lambdaOne V u = ((moebius : ArithmeticFunction ℝ) * zeta) u := by
      rw [lambdaOne_formula,coe_mul_zeta_apply]
      refine sum_congr rfl fun d hd => ?_
      rw [ite_eq_left ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1).trans hu)]
      rfl
    rw [he,coe_moebius_mul_coe_zeta,sub_self]

private theorem identity (U V : ℕ) :
    vonMangoldt = smallLambda U + smallMu V * ArithmeticFunction.log -
      lambdaZero U V * zeta + (1-lambdaOne V)*(vonMangoldt-smallLambda U) := by
  have h := Conjectures.Goldbach.VaughanCutoffIdentity V U
  change vonMangoldt = smallLambda U + smallMu V * ArithmeticFunction.log -
    lambdaZero U V * zeta + ((moebius : ArithmeticFunction ℝ)-smallMu V)*((vonMangoldt-smallLambda U)*zeta) at h
  refine h.trans ?_
  rw [show (1:ArithmeticFunction ℝ)-lambdaOne V =
    ((moebius:ArithmeticFunction ℝ)-smallMu V)*zeta by rw [sub_mul,coe_moebius_mul_coe_zeta]; rfl]
  ring

def typeOne (V n : ℕ) : ℝ := ∑ d ∈ n.divisorsAntidiagonal,
  (if d.1 ≤ V then (moebius d.1 : ℝ) else 0) * Real.log d.2

def typeTwo (U V n : ℕ) : ℝ := ∑ d ∈ n.divisors, lambdaZero U V d

def typeThree (U V n : ℕ) : ℝ := ∑ d ∈ n.divisorsAntidiagonal,
  if V < d.1 ∧ U < d.2 then lambdaOne V d.1 * vonMangoldt d.2 else 0

/-- The three terms in (3.35) through (3.37) at a single integer. -/
theorem decomposition (U V n : ℕ) (hn : U < n) (hV : 1 ≤ V) :
    vonMangoldt n = typeOne V n - typeTwo U V n - typeThree U V n := by
  have h := DFunLike.congr_fun (identity U V) n
  simp only [add_apply,sub_apply,smallLambda_eq,ite_eq_right (not_le_of_gt hn),zero_add] at h
  rw [coe_mul_zeta_apply] at h
  change vonMangoldt n = typeOne V n - typeTwo U V n +
    ((1 - lambdaOne V)*(vonMangoldt-smallLambda U)) n at h
  rw [h,ArithmeticFunction.mul_apply,typeThree]
  rw [sub_eq_add_neg (typeOne V n - typeTwo U V n) _,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  rw [delta_minus_lambdaOne V d.1 hV,sub_apply,smallLambda_eq]
  by_cases h₁ : V < d.1 <;> by_cases h₂ : U < d.2 <;>
    simp [h₁,h₂,show (d.2 ≤ U) ↔ ¬ U < d.2 by omega]

/-- Exact version of (3.34) before removal of prime powers. -/
theorem oscillatory_decomposition (k U V N N' : ℕ) (hU : U ≤ N) (hV : 1 ≤ V) (α : ℝ) :
    (∑ n ∈ Finset.Ioc N N', (vonMangoldt n : ℂ) * KawadaWooley.oscillation k α n) =
    (∑ n ∈ Finset.Ioc N N', (typeOne V n : ℂ) * KawadaWooley.oscillation k α n) -
    (∑ n ∈ Finset.Ioc N N', (typeTwo U V n : ℂ) * KawadaWooley.oscillation k α n) -
    (∑ n ∈ Finset.Ioc N N', (typeThree U V n : ℂ) * KawadaWooley.oscillation k α n) := by
  simp only [← sum_sub_distrib,← sub_mul,← Complex.ofReal_sub]
  refine sum_congr rfl fun n hn => ?_
  rw [decomposition U V n (hU.trans_lt (mem_Ioc.mp hn).1) hV]

end
end KawadaWooley.Vaughan
end

section
namespace KawadaWooley.Vaughan
open Finset ArithmeticFunction
noncomputable section

/-- Exact rearrangement into the moving inner intervals of the bilinear estimates. -/
theorem hyperbola_slices (N B : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ n ∈ Ioc N B, ∑ d ∈ n.divisorsAntidiagonal, f d.1 d.2) =
      ∑ m ∈ Ioc 0 B, ∑ d ∈ Ioc (N/m) (B/m), f m d := by
  let D := Ioc 0 B ×ˢ Ioc 0 B
  have he (n : ℕ) (hn : n ∈ Ioc N B) :
      (∑ d ∈ n.divisorsAntidiagonal, f d.1 d.2) =
        ∑ d ∈ D, if d.1*d.2=n then f d.1 d.2 else 0 := by
    rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le (by have := (mem_Ioc.mp hn).1; omega) (mem_Ioc.mp hn).2,
      sum_filter]
  rw [sum_congr rfl he,sum_comm]
  have hcollapse (d : ℕ × ℕ) :
      (∑ n ∈ Ioc N B, if d.1*d.2=n then f d.1 d.2 else 0) =
        if d.1*d.2 ∈ Ioc N B then f d.1 d.2 else 0 := by classical simp
  simp only [hcollapse,D,sum_product]
  apply sum_congr rfl
  intro m hm
  have hm' := (mem_Ioc.mp hm).1
  rw [← sum_filter]
  congr 1
  ext d
  simp only [mem_filter,mem_Ioc,Nat.div_lt_iff_lt_mul hm',Nat.le_div_iff_mul_le hm',Nat.mul_comm d m]
  constructor
  · exact fun h => h.2
  · rintro ⟨h1,h2⟩
    have hd : 0 < d := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at h1
    have hdm : d ≤ m*d := Nat.le_mul_of_pos_left d hm'
    exact ⟨⟨hd,hdm.trans h2⟩,h1,h2⟩

def block (N B : ℕ) (a b : ℕ → ℝ) (k : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Ioc 0 B, ∑ d ∈ Ioc (N/m) (B/m),
    (a m : ℂ) * (b d : ℂ) * KawadaWooley.oscillation k α (m*d : ℕ)

private theorem lift_box (N B : ℕ) (f : ℕ → ℕ → ℝ) (k : ℕ) (α : ℝ) :
    (∑ n ∈ Ioc N B, ((∑ d ∈ n.divisorsAntidiagonal, f d.1 d.2 : ℝ):ℂ) * KawadaWooley.oscillation k α n) =
      ∑ m ∈ Ioc 0 B, ∑ d ∈ Ioc (N/m) (B/m), (f m d:ℂ)*KawadaWooley.oscillation k α (m*d:ℕ) := by
  rw [← hyperbola_slices N B (fun m d => (f m d:ℂ)*KawadaWooley.oscillation k α (m*d:ℕ))]
  refine sum_congr rfl fun n hn => ?_
  push_cast
  rw [sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [← Nat.cast_mul,(Nat.mem_divisorsAntidiagonal.mp hd).1]

theorem three_block_identity (U V N B k : ℕ) (hU : U ≤ N) (hV : 1 ≤ V) (α : ℝ) :
    (∑ n ∈ Ioc N B, (vonMangoldt n : ℂ) * KawadaWooley.oscillation k α n) =
      block N B (smallMu V) (fun d => Real.log d) k α -
      block N B (lambdaZero U V) (fun _ => 1) k α -
      block N B (fun m => if V < m then lambdaOne V m else 0)
        (fun d => if U < d then vonMangoldt d else 0) k α := by
  rw [oscillatory_decomposition k U V N B hU hV]
  have h₁ := lift_box N B (fun m d => smallMu V m * Real.log d) k α
  have h₂ := lift_box N B (fun m _ => lambdaZero U V m) k α
  have h₃ := lift_box N B (fun m d =>
    (if V < m then lambdaOne V m else 0) * (if U < d then vonMangoldt d else 0)) k α
  have he₃ (n : ℕ) : typeThree U V n = ∑ d ∈ n.divisorsAntidiagonal,
      (if V < d.1 then lambdaOne V d.1 else 0) * (if U < d.2 then vonMangoldt d.2 else 0) := by
    apply sum_congr rfl
    intro d hd
    split_ifs <;> simp_all
  have he₂ (n : ℕ) : typeTwo U V n = ∑ d ∈ n.divisorsAntidiagonal, lambdaZero U V d.1 := by
    rw [Nat.sum_divisorsAntidiagonal (fun m _ => lambdaZero U V m)]
    rfl
  simp only [typeOne,← smallMu_eq,he₂,he₃,block,Complex.ofReal_one,mul_one,
    ← Complex.ofReal_mul,h₁,h₂,h₃]

/-- A uniform bound on the three exact blocks gives the unweighted prime Weyl bound. -/
theorem prime_bound_of_blocks (U V N B k : ℕ) (hV : 1 ≤ V) (hU : U ≤ N)
    (hN : 2 ≤ N) (hB : N ≤ B) (α A D T : ℝ)
    (h₁ : ∀ b ∈ Icc N B, ‖block N b (smallMu V) (fun r => Real.log r) k α‖ ≤ A)
    (h₂ : ∀ b ∈ Icc N B, ‖block N b (lambdaZero U V) (fun _ => 1) k α‖ ≤ D)
    (h₃ : ∀ b ∈ Icc N B, ‖block N b (fun m => if V < m then lambdaOne V m else 0)
        (fun d => if U < d then vonMangoldt d else 0) k α‖ ≤ T) :
    ‖∑ n ∈ (Ioc N B).filter Nat.Prime, KawadaWooley.oscillation k α n‖ ≤
      (A + D + T + 2*Real.sqrt B*Real.log B)/Real.log N := by
  apply KawadaWooley.prime_weyl_of_mangoldt k N B hN hB α (A+D+T)
  intro b hl hu
  have hb := mem_Icc.mpr ⟨hl,hu⟩
  rw [three_block_identity U V N b k hU hV]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (h₁ b hb) (h₂ b hb))) (h₃ b hb))

end
end KawadaWooley.Vaughan
end
