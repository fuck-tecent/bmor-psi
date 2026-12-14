import Mathlib
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Library.CircleMethod
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Library.HuaMoment

section
noncomputable section
open Finset MeasureTheory
open AnalyticNumberTheory.AdditiveNumberTheory
open AnalyticNumberTheory.ExponentialSums

namespace KawadaWooley

/-- The equal-sums count for two ordered tuples from the same domain. -/
def phaseCollisions {ι : Type*} (φ : ι → ℤ) (A : Finset ι) (s : ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin s => A ×ˢ A)).filter
    (fun u => ∑ i, (φ (u i).1 - φ (u i).2) = 0)).card

theorem evenMoment_eq_collisions {ι : Type*} (φ : ι → ℤ) (A : Finset ι) (s : ℕ) :
    (∫ α in (0 : ℝ)..1, ‖genExpSum (fun _ => 1) φ A α‖ ^ (2*s)) =
    (phaseCollisions φ A s : ℝ) := by
  classical
  let δ := fun b : ι × ι => φ b.1 - φ b.2
  have hsq (α : ℝ) :
      ((‖genExpSum (fun _ => 1) φ A α‖ ^ 2 : ℝ) : ℂ) =
        genExpSum (fun _ => 1) δ (A ×ˢ A) α := by
    rw [hlWaring_vmv_norm_sq_eq_mul_star]
    simp only [genExpSum, one_mul, star_sum, star_e, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← e_add]
    congr 1
    simp only [δ, Int.cast_sub]
    ring
  have hpow (α : ℝ) :
      ((‖genExpSum (fun _ => 1) φ A α‖ ^ (2*s) : ℝ) : ℂ) =
        genExpSum (fun _ => 1) δ (A ×ˢ A) α ^ s := by
    rw [pow_mul, Complex.ofReal_pow, hsq]
  have h := integral_genExpSum_pow_mul_e_neg s (fun _ => 1) δ (A ×ˢ A) 0
  simp only [Int.cast_zero, mul_zero, e_zero, mul_one] at h
  simp_rw [← hpow] at h
  rw [intervalIntegral.integral_ofReal] at h
  simpa [phaseCollisions, repCountGen, δ] using congrArg Complex.re h

/-- Orthogonality transfers all even integral moments to a larger domain. -/
theorem evenMoment_mono {ι : Type*} (φ : ι → ℤ) {A B : Finset ι} (hAB : A ⊆ B) (s : ℕ) :
    (∫ α in (0 : ℝ)..1, ‖genExpSum (fun _ => 1) φ A α‖ ^ (2*s)) ≤
    (∫ α in (0 : ℝ)..1, ‖genExpSum (fun _ => 1) φ B α‖ ^ (2*s)) := by
  classical
  rw [evenMoment_eq_collisions, evenMoment_eq_collisions]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  intro u hu
  refine Fintype.mem_piFinset.mpr fun i => ?_
  exact Finset.product_subset_product hAB hAB (Fintype.mem_piFinset.mp hu i)

/-- Schwarz interpolation between the fourth and eighth moments on one period. -/
theorem sixthMoment_interpolate (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ α in (0 : ℝ)..1, ‖f α‖ ^ 6) ≤
    (∫ α in (0 : ℝ)..1, ‖f α‖ ^ 4) ^ (1/2 : ℝ) *
    (∫ α in (0 : ℝ)..1, ‖f α‖ ^ 8) ^ (1/2 : ℝ) := by
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  have hLp (n : ℕ) : MemLp (fun x => ‖f x‖ ^ n) 2 μ :=
    (memLp_two_iff_integrable_sq (hf.norm.pow n).aestronglyMeasurable).2
      ((((hf.norm.pow n).pow 2).intervalIntegrable 0 1).1)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (p := 2) (q := 2)
    (show Real.HolderConjugate 2 2 by norm_num [Real.holderConjugate_iff])
    (f := fun x => ‖f x‖ ^ 2) (g := fun x => ‖f x‖ ^ 4)
    (Filter.Eventually.of_forall fun _ => by positivity)
    (Filter.Eventually.of_forall fun _ => by positivity)
    (by simpa using hLp 2) (by simpa using hLp 4)
  simp only [Real.rpow_two, ← pow_add, ← pow_mul] at h
  simpa only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), μ] using h

private def weylPhaseSum (k : ℕ) (A : Finset ℕ) (α : ℝ) : ℂ :=
  genExpSum (fun _ => 1) (fun n : ℕ => (n : ℤ)^k) A α

private theorem weylPhaseSum_eq (k : ℕ) (A : Finset ℕ) (α : ℝ) :
    weylPhaseSum k A α =
      ∑ n ∈ A, Complex.exp (2 * Real.pi * (α * (n : ℝ)^k) * Complex.I) := by
  simp only [weylPhaseSum, genExpSum, one_mul, Int.cast_pow, Int.cast_natCast, e,
    Complex.ofReal_mul, Complex.ofReal_pow]

private theorem weylHua {k j : ℕ} (hj : 0 < j) (hjk : j ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, (∫ α in (0:ℝ)..1,
      ‖weylPhaseSum k (Icc 1 N) α‖ ^ (2^j)) ≤ C*(N:ℝ)^((2:ℝ)^j-j+ε) := by
  simp_rw [weylPhaseSum_eq]
  exact hua_lemma_step (by omega) hj hjk hε

private theorem combineHuaConstants {a b x ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x) :
    (a*x^(2+ε))^(1/2:ℝ) * (b*x^(5+ε))^(1/2:ℝ) =
    (a^(1/2:ℝ)*b^(1/2:ℝ))*x^(7/2+ε) := by
  rw [Real.mul_rpow ha (Real.rpow_nonneg hx.le _), Real.mul_rpow hb (Real.rpow_nonneg hx.le _),
      ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, mul_mul_mul_comm, ← Real.rpow_add hx]
  congr 2
  ring

private theorem interpolateHuaBounds (f : ℝ → ℂ) (hf : Continuous f) {a b x ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x)
    (h4 : (∫ α in (0:ℝ)..1, ‖f α‖ ^ 4) ≤ a*x^(2+ε))
    (h8 : (∫ α in (0:ℝ)..1, ‖f α‖ ^ 8) ≤ b*x^(5+ε)) :
    (∫ α in (0:ℝ)..1, ‖f α‖ ^ 6) ≤ (a^(1/2:ℝ)*b^(1/2:ℝ))*x^(7/2+ε) := by
  have hn (r : ℕ) : 0 ≤ ∫ α in (0:ℝ)..1, ‖f α‖ ^ r :=
    intervalIntegral.integral_nonneg (by norm_num) (fun α _ => pow_nonneg (norm_nonneg _) r)
  rw [← combineHuaConstants ha hb hx]
  apply (sixthMoment_interpolate f hf).trans
  exact mul_le_mul (Real.rpow_le_rpow (hn 4) h4 (by norm_num))
    (Real.rpow_le_rpow (hn 8) h8 (by norm_num))
    (Real.rpow_nonneg (hn 8) _) (Real.rpow_nonneg (mul_nonneg ha (Real.rpow_nonneg hx.le _)) _)

/-- Uniform sixth moment for every subrange of the integer Weyl sum,
including prime-only dyadic ranges. The constant depends on the degree and ε. -/
theorem sixthMoment_subrange {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
      (∫ α in (0 : ℝ)..1, ‖genExpSum (fun _ => 1) (fun n : ℕ => (n : ℤ)^k) A α‖ ^ 6) ≤
      C * (N : ℝ) ^ (7/2 + ε) := by
  obtain ⟨C₄, hC₄, h₄⟩ := weylHua (k := k) (j := 2) (by decide) (by omega) hε
  obtain ⟨C₈, hC₈, h₈⟩ := weylHua (k := k) (j := 3) (by decide) hk hε
  refine ⟨C₄^(1/2:ℝ) * C₈^(1/2:ℝ), by positivity, ?_⟩
  intro N A hN hA
  have h4 := h₄ N
  have h8 := h₈ N
  norm_num only [Nat.cast_ofNat, Nat.reducePow, Nat.cast_one,
    show (2:ℝ)^2 - 2 = 2 by norm_num, show (2:ℝ)^3 - 3 = 5 by norm_num] at h4 h8
  apply (evenMoment_mono (fun n : ℕ => (n : ℤ)^k) hA 3).trans
  exact interpolateHuaBounds (weylPhaseSum k (Icc 1 N)) (continuous_genExpSum _ _ _)
    hC₄.le hC₈.le (Nat.cast_pos.mpr hN) h4 h8

/-- Dyadic form for real scales, with a constant independent of the scale
and of the subset. Choosing the whole interval gives the integer estimate
used after (4.11) of Kawada–Wooley. -/
theorem quartic_dyadic_sixth_moment {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ℝ) (A : Finset ℕ), 1 ≤ P → A ⊆ Ioc ⌊P⌋₊ ⌊2*P⌋₊ →
      (∫ α in (0 : ℝ)..1, ‖genExpSum (fun _ => 1) (fun n : ℕ => (n : ℤ)^4) A α‖ ^ 6) ≤
      C * P ^ (7/2 + ε) := by
  obtain ⟨C, hC, h⟩ := sixthMoment_subrange (k := 4) (by decide) hε
  refine ⟨C * 2^(7/2+ε), by positivity, ?_⟩
  intro P A hP hA
  have h₂ : 0 ≤ 2*P := by linarith
  have hN : 1 ≤ ⌊2*P⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hincl : A ⊆ Icc 1 ⌊2*P⌋₊ := by
    intro n hn
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (hA hn)
    exact mem_Icc.mpr ⟨by omega,hhi⟩
  calc _ ≤ C * (⌊2*P⌋₊:ℝ)^(7/2+ε) := h _ A hN hincl
       _ ≤ C * (2*P)^(7/2+ε) :=
         mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
           (Nat.floor_le h₂) (by positivity)) hC.le
       _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by linarith : 0 ≤ P), mul_assoc]

/-- The dyadic quartic estimate specialized to primes. -/
theorem quartic_prime_sixth_moment {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 1 ≤ P →
      (∫ α in (0 : ℝ)..1, ‖genExpSum (fun _ => 1) (fun n : ℕ => (n : ℤ)^4)
        ((Ioc ⌊P⌋₊ ⌊2*P⌋₊).filter Nat.Prime) α‖ ^ 6) ≤ C * P ^ (7/2 + ε) := by
  obtain ⟨C, hC, h⟩ := quartic_dyadic_sixth_moment hε
  exact ⟨C, hC, fun P hP => h P _ hP (filter_subset _ _)⟩

end KawadaWooley
end
end

section
noncomputable section
open Finset Filter
open scoped Topology
open AnalyticNumberTheory.AdditiveNumberTheory

namespace KawadaWooley.QuarticRanges

/-- Entries 0 to 4 are the five exponents in (4.5). -/
def rangeExponent : Fin 5 → ℝ := ![1, 13/16, (13/16)^2, (13/16)^2 * (91/111), (13/16)^2 * (78/111)]

def size (P : ℝ) (j : Fin 5) : ℝ := P ^ rangeExponent j

def dyadic (x : ℝ) : Finset ℕ := Ioc ⌊x⌋₊ ⌊2*x⌋₊

def cardinality (x : ℝ) : ℝ := (dyadic x).card

def mass (P : ℝ) : ℝ := cardinality (size P 0) * cardinality (size P 1) *
  cardinality (size P 2) * cardinality (size P 3) * cardinality (size P 4)^2

def fj (P : ℝ) (j : Fin 5) := genExpSum (fun _ => 1) (fun n : ℕ => (n:ℤ)^4) (dyadic (size P j))

theorem Fj_zero (P : ℝ) :
    fj P 0 0 * fj P 1 0 * fj P 2 0 * fj P 3 0 * fj P 4 0 ^ 2 = (mass P : ℂ) := by
  simp [fj, genExpSum, cardinality, mass]

theorem size_ge_one {P : ℝ} (hP : 1 ≤ P) (j : Fin 5) : 1 ≤ size P j := by
  apply Real.one_le_rpow hP
  fin_cases j <;> norm_num [rangeExponent]

theorem dyadic_card_bounds {x : ℝ} (hx : 1 ≤ x) :
    x/2 ≤ cardinality x ∧ cardinality x ≤ 2*x := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have h2 : 2*⌊x⌋₊ ≤ ⌊2*x⌋₊ := Nat.le_floor (by
    push_cast
    linarith [Nat.floor_le hx0])
  have hs : ⌊x⌋₊ ≤ ⌊2*x⌋₊ := by omega
  have hf : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h1
  have hf₂ : (2:ℝ)*(⌊x⌋₊:ℝ) ≤ (⌊2*x⌋₊:ℝ) := by exact_mod_cast h2
  have hfx := Nat.lt_floor_add_one x
  unfold cardinality dyadic
  rw [Nat.card_Ioc, Nat.cast_sub hs]
  constructor
  · linarith
  · linarith [Nat.floor_le (by linarith : 0 ≤ 2*x), show (0:ℝ) ≤ (⌊x⌋₊:ℝ) by positivity]

theorem mass_model {P : ℝ} (hP : 0 < P) :
    size P 0 * size P 1 * size P 2 * size P 3 * size P 4 ^ 2 = P ^ (56003/14208 : ℝ) := by
  simp only [size, ← Real.rpow_two (P ^ rangeExponent 4), ← Real.rpow_mul hP.le, ← Real.rpow_add hP]
  norm_num [rangeExponent]

private theorem five_product_le (a b : Fin 5 → ℝ) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) :
    a 0*a 1*a 2*a 3*(a 4)^2 ≤ b 0*b 1*b 2*b 3*(b 4)^2 := by
  have hb (i) := (ha i).trans (hab i)
  have h01 := mul_le_mul (hab 0) (hab 1) (ha 1) (hb 0)
  have h012 := mul_le_mul h01 (hab 2) (ha 2) (mul_nonneg (hb 0) (hb 1))
  have h0123 := mul_le_mul h012 (hab 3) (ha 3) (mul_nonneg (mul_nonneg (hb 0) (hb 1)) (hb 2))
  exact mul_le_mul h0123 (pow_le_pow_left₀ (ha 4) (hab 4) 2) (sq_nonneg _) (by
    exact mul_nonneg (mul_nonneg (mul_nonneg (hb 0) (hb 1)) (hb 2)) (hb 3))

/-- Both sides of (4.8), with explicit constants for every real P ≥ 1. -/
theorem mass_bounds {P : ℝ} (hP : 1 ≤ P) :
    P^(56003/14208:ℝ) ≤ 64*mass P ∧ mass P ≤ 64*P^(56003/14208:ℝ) := by
  have h (j : Fin 5) := dyadic_card_bounds (size_ge_one hP j)
  have h0 (j : Fin 5) : 0 ≤ size P j := le_trans zero_le_one (size_ge_one hP j)
  rw [← mass_model (by linarith : 0 < P)]
  unfold mass
  constructor
  · have hh := five_product_le (fun i => size P i / 2) (fun i => cardinality (size P i))
      (fun i => div_nonneg (h0 i) (by norm_num)) (fun i => (h i).1)
    linarith only [hh]
  · have hh := five_product_le (fun i => cardinality (size P i)) (fun i => 2*size P i)
      (fun i => (h i).1.trans' (div_nonneg (h0 i) (by norm_num))) (fun i => (h i).2)
    linarith only [hh]

/-- The five quantities X in (4.9). -/
def X (P : ℝ) : Fin 5 → ℝ := ![
  (size P 0)^(-(1/4):ℝ), (size P 1)^(-(1/4):ℝ), (size P 2)^(-(1/4):ℝ),
  (size P 2)^(31/111-1/4:ℝ) * (size P 3)^(-(1/4):ℝ),
  (size P 2)^(31/111-1/4:ℝ) * (size P 3)^(3/7-1/4:ℝ) * (size P 4)^(-(1/2):ℝ)]

def xExp : Fin 5 → ℝ := ![-(1/4), -(13/64), -(169/1024), -(2197/18944), -(2197/18944)]

theorem X_eq {P : ℝ} (hP : 0 < P) (j : Fin 5) : X P j = P^(xExp j) := by
  fin_cases j <;> dsimp [X, xExp, size] <;>
    simp only [← Real.rpow_mul hP.le, ← Real.rpow_add hP] <;> congr 1 <;> norm_num [rangeExponent]

/-- An explicit uniform saving before absorbing the P^ε factor in (4.9). -/
theorem X_over_mass {P ε : ℝ} (hP : 1 ≤ P) (j : Fin 5) :
    P^(4+ε) * X P j / mass P ≤ 64 * P^(ε-3275/56832) := by
  have hP0 : 0 < P := by linarith
  have hm := (mass_bounds hP).1
  have hpos : 0 < mass P := by linarith [Real.rpow_pos_of_pos hP0 (56003/14208:ℝ)]
  apply (div_le_iff₀ hpos).mpr
  calc P^(4+ε)*X P j ≤ P^(4+ε)*P^(-(2197/18944):ℝ) := by
         rw [X_eq hP0]
         gcongr
         fin_cases j <;> norm_num [xExp]
       _ = P^(ε-3275/56832) * P^(56003/14208:ℝ) := by
         rw [← Real.rpow_add hP0, ← Real.rpow_add hP0]
         congr 1
         ring
       _ ≤ P^(ε-3275/56832) * (64*mass P) := by gcongr
       _ = _ := by ring

theorem X_eventually {ε : ℝ} (hε : ε < 3275/56832) :
    ∀ᶠ P : ℝ in atTop, ∀ j, P^(4+ε) * X P j / mass P < 1 := by
  have ht := tendsto_rpow_neg_atTop (sub_pos.mpr hε)
  have hev := ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/64))
  filter_upwards [eventually_ge_atTop (1:ℝ), hev] with P hP hp j
  have hp' : P ^ (ε-3275/56832) < 1/64 := by simpa [neg_sub] using hp
  linarith [X_over_mass (ε := ε) hP j]

/-- The three error terms Y₂,Y₃,Y₄ in (4.10). -/
def Y (P : ℝ) : Fin 3 → ℝ := ![
  P^3 * (size P 1)^(-4:ℝ),
  P^3 * (size P 1)^(-1:ℝ) * (size P 2)^(-4:ℝ),
  P^3 * (size P 1)^(-1:ℝ) * (size P 2)^(31/111-5/4:ℝ) * (size P 3)^(-4:ℝ)]

def yExp : Fin 3 → ℝ := ![-(1/4), -(29/64), -(633/1024)]

theorem Y_eq {P : ℝ} (hP : 0 < P) (j : Fin 3) : Y P j = P^(yExp j) := by
  have h3 : P^(3:ℕ) = P^(3:ℝ) := by norm_num
  fin_cases j <;> dsimp [Y, yExp, size] <;> rw [h3] <;>
    simp only [← Real.rpow_mul hP.le, ← Real.rpow_add hP] <;> congr 1 <;> norm_num [rangeExponent]

theorem Y_small {P ε : ℝ} (hP : 1 < P) (hε : ε < 1/4) (j : Fin 3) :
    Y P j * P^ε < 1 := by
  rw [Y_eq (by linarith : 0 < P), ← Real.rpow_add (by linarith : 0 < P)]
  apply Real.rpow_lt_one_of_one_lt_of_neg hP
  fin_cases j <;> norm_num [yExp] <;> linarith

/-- The multiplier of the sixth moment in the first term of (4.11). -/
def leadingFactor (P ε : ℝ) : ℝ := size P 0 * size P 1 *
  (size P 2)^(1+31/111-1/4:ℝ) * (size P 3)^(1+3/7-1/4+ε)

private theorem leading_model {P ε : ℝ} (hP : 1 ≤ P) (hε : ε ≤ 1/100) :
    leadingFactor P ε * (size P 4)^(7/2+ε) ≤
    (P^(56003/14208:ℝ))^2 * (size P 4)^2 * P^(-4:ℝ) * P^(-(1/25):ℝ) := by
  have hp : 0 < P := by linarith
  simp only [leadingFactor, size, ← Real.rpow_two (P^(56003/14208:ℝ)), ← Real.rpow_two (P^rangeExponent 4),
    ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hP
  norm_num [rangeExponent]
  linarith

/-- The entire leading term of (4.11) saves P^(1/25) against its target
scale F₁(0)² P₅² P^(-4), uniformly for every sufficiently small ε. -/
theorem leading_sixth_saving {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 1 ≤ P →
    leadingFactor P ε * (∫ α in (0:ℝ)..1, ‖fj P 4 α‖ ^ 6) ≤
    C * (mass P ^ 2 * (size P 4)^2 * P^(-4:ℝ)) * P^(-(1/25):ℝ) := by
  obtain ⟨C,hC,h⟩ := KawadaWooley.quartic_dyadic_sixth_moment hε0
  refine ⟨4096*C, by positivity, ?_⟩
  intro P hP
  have hp : 0 < P := by linarith
  have hs (j : Fin 5) : 0 ≤ size P j := le_trans zero_le_one (size_ge_one hP j)
  have hl : 0 ≤ leadingFactor P ε :=
    mul_nonneg (mul_nonneg (mul_nonneg (hs 0) (hs 1)) (Real.rpow_nonneg (hs 2) _))
      (Real.rpow_nonneg (hs 3) _)
  have hm := (mass_bounds hP).1
  have hh : 0 ≤ (P^(56003/14208:ℝ)) := Real.rpow_nonneg hp.le _
  have hh2 : (P^(56003/14208:ℝ))^2 ≤ (64*mass P)^2 := by gcongr
  have hmean := h (size P 4) (dyadic (size P 4)) (size_ge_one hP 4) (Subset.rfl)
  calc _ ≤ leadingFactor P ε * (C * (size P 4)^(7/2+ε)) := mul_le_mul_of_nonneg_left hmean hl
       _ = C * (leadingFactor P ε * (size P 4)^(7/2+ε)) := by ring
       _ ≤ C * ((P^(56003/14208:ℝ))^2 * (size P 4)^2 * P^(-4:ℝ) * P^(-(1/25):ℝ)) := by
          exact mul_le_mul_of_nonneg_left (leading_model hP hε) hC.le
       _ ≤ C * ((64*mass P)^2 * (size P 4)^2 * P^(-4:ℝ) * P^(-(1/25):ℝ)) := by gcongr
       _ = _ := by ring

/-- The whole right-hand side of (4.11) at the scale in Lemma 4.4 for j=5. -/
theorem quartic_411_rhs_bound {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, Real.exp 1 ≤ P →
      leadingFactor P ε * (∫ α in (0:ℝ)..1, ‖fj P 4 α‖ ^ 6) +
      (mass P ^ 2 * (size P 4)^2 * P^(-4:ℝ)) *
        ((Y P 2 + Y P 1 + Y P 0)*P^ε + (Real.log P)^2) ≤
      C * (mass P ^ 2 * (size P 4)^2 * P^(-4:ℝ)) * (Real.log P)^2 := by
  obtain ⟨C, hC, hm⟩ := leading_sixth_saving hε0 hε
  refine ⟨C+4, by linarith, ?_⟩
  intro P hP
  have hp1 : 1 < P := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) hP
  have hp0 : 0 ≤ P := le_trans zero_le_one hp1.le
  have hlog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le (by linarith)).mpr hP
  have hlog2 : 1 ≤ (Real.log P)^2 := by nlinarith [sq_nonneg (Real.log P-1)]
  have hy (j : Fin 3) := (Y_small hp1 (show ε < 1/4 by linarith) j).le
  have hys : (Y P 2+Y P 1+Y P 0)*P^ε + (Real.log P)^2 ≤ 4*(Real.log P)^2 := by
    linarith only [hy 0, hy 1, hy 2, hlog2]
  let B := mass P ^ 2 * (size P 4)^2 * P^(-4:ℝ)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.rpow_nonneg hp0 _)
  have hpow : P^(-(1/25):ℝ) ≤ 1 := (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)).le
  have hlead : leadingFactor P ε * (∫ α in (0:ℝ)..1, ‖fj P 4 α‖ ^ 6) ≤ C*B*(Real.log P)^2 :=
    (hm P hp1.le).trans (mul_le_mul_of_nonneg_left (hpow.trans hlog2) (mul_nonneg hC.le hB))
  have herr := mul_le_mul_of_nonneg_left hys hB
  change _ + B * _ ≤ (C+4)*B*(Real.log P)^2
  linarith only [hlead, herr]

end KawadaWooley.QuarticRanges
end
end
