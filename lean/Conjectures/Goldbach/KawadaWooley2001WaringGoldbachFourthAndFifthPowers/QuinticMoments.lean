import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticDifference

namespace KawadaQuinticMoments

open Finset MeasureTheory AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.ExponentialSums
noncomputable section
open scoped Classical

def fifth (A : Finset ℕ) : ℝ → ℂ :=
  genExpSum (fun _ => 1) (fun n : ℕ => (n : ℤ)^5) A

def box {s : ℕ} (A : Fin s → Finset ℕ) (α : ℝ) : ℂ :=
  ∏ i, fifth (A i) α

def moment (F : ℝ → ℂ) : ℝ := ∫ α in (0:ℝ)..1, ‖F α‖^2

private theorem continuous_fifth (A : Finset ℕ) : Continuous (fifth A) := continuous_genExpSum _ _ _

private theorem continuous_box {s : ℕ} (A : Fin s → Finset ℕ) : Continuous (box A) :=
  continuous_finsetProd _ (fun i _ => continuous_fifth (A i))

private theorem box_character {s : ℕ} (A : Fin s → Finset ℕ) (α : ℝ) :
    box A α = genExpSum (fun _ => 1) (fun x : Fin s → ℕ => ∑ i, (x i : ℤ)^5)
      (Fintype.piFinset A) α := by
  simp only [box, fifth, genExpSum, one_mul, prod_univ_sum]
  refine sum_congr rfl fun x _ => ?_
  have h (J : Finset (Fin s)) :
      (∏ i ∈ J, e (α * (((x i : ℤ)^5 : ℤ) : ℝ))) = e (α * ((∑ i ∈ J, (x i : ℤ)^5 : ℤ) : ℝ)) := by
    induction J using Finset.induction_on with
    | empty => simp [e_zero]
    | insert j J hj ih => rw [prod_insert hj, sum_insert hj, Int.cast_add, mul_add, e_add, ih]
  exact h univ

/-- Orthogonality on the product of its distinct shrinking ranges, before
applying the integer mean-value estimates in Lemmas 6.1 and 6.2. -/
theorem box_mono {s : ℕ} {A B : Fin s → Finset ℕ} (h : ∀ i, A i ⊆ B i) :
    moment (box A) ≤ moment (box B) := by
  unfold moment
  simp_rw [box_character]
  apply KawadaWooley.evenMoment_mono (s := 1)
  intro x hx
  exact Fintype.mem_piFinset.mpr fun i => h i (Fintype.mem_piFinset.mp hx i)

theorem box_cons {s : ℕ} (A : Finset ℕ) (B : Fin s → Finset ℕ) (α : ℝ) :
    box (Fin.cons A B) α = fifth A α * box B α := by
  unfold box
  rw [Fin.prod_univ_succ]
  rfl

/-- In (6.4) and (6.25), the tail after the first factor contains ranges
2,3,4,5,6,7,8,9,9. The input family uses the one-based indices of the paper. -/
def tailRanges (F : ℕ → Finset ℕ) (i : Fin 9) := F (min (i.val+2) 9)

def full (A : Finset ℕ) (F : ℕ → Finset ℕ) := box (Fin.cons A (tailRanges F))

private theorem tail_index (i : Fin 9) : 1 ≤ min (i.val+2) 9 ∧ min (i.val+2) 9 ≤ 9 := by omega

private theorem full_mono {A B : Finset ℕ} {G F : ℕ → Finset ℕ} (hAB : A ⊆ B)
    (hGF : ∀ j, 1 ≤ j → j ≤ 9 → G j ⊆ F j) : moment (full A G) ≤ moment (full B F) := by
  apply box_mono
  exact Fin.cases hAB (fun i => hGF _ (tail_index i).1 (tail_index i).2)

/-- The integral in (6.30) is bounded with constant 1 by the `j=1` integer
mean value in Lemma 6.1. The factor at range 1 can use any subcollection H. -/
theorem K1_integral_le {G F : ℕ → Finset ℕ} {H : Finset ℕ}
    (hH : H ⊆ F 1) (hGF : ∀ j, 1 ≤ j → j ≤ 9 → G j ⊆ F j) :
    (∫ α in (0:ℝ)..1, ‖fifth H α * fifth (G 1) α * (box (tailRanges G) α)^2‖) ≤
      moment (full (F 1) F) := by
  let a := full H G
  let b := full (G 1) G
  have ha : Continuous a := continuous_box _
  have hb : Continuous b := continuous_box _
  have hpt (α : ℝ) : fifth H α * fifth (G 1) α * (box (tailRanges G) α)^2 = a α*b α := by
    dsimp only [a,b,full]
    rw [box_cons,box_cons]; ring
  simp_rw [hpt,norm_mul]
  have hab (α : ℝ) : ‖a α‖*‖b α‖ ≤ (‖a α‖^2+‖b α‖^2)/2 := by nlinarith only [sq_nonneg (‖a α‖-‖b α‖)]
  have h : (∫ α in (0:ℝ)..1, ‖a α‖*‖b α‖) ≤ (moment a + moment b)/2 := by
    calc
      _ ≤ ∫ α in (0:ℝ)..1, (‖a α‖^2+‖b α‖^2)/2 :=
        intervalIntegral.integral_mono_on (by norm_num) ((ha.norm.mul hb.norm).intervalIntegrable _ _)
          (((ha.norm.pow 2).add (hb.norm.pow 2)).div_const 2 |>.intervalIntegrable _ _) (fun α _ => hab α)
      _ = _ := by rw [intervalIntegral.integral_div, intervalIntegral.integral_add (f := fun x => ‖a x‖^2) (g := fun x => ‖b x‖^2)
          ((ha.norm.pow 2).intervalIntegrable _ _) ((hb.norm.pow 2).intervalIntegrable _ _)]; rfl
  exact h.trans (by linarith only [full_mono hH hGF, full_mono (hGF 1 le_rfl (by decide)) hGF])

/-- For (6.34) the first factor is `h` for `1 ≤ j ≤ 5` and `g₁` for
`6 ≤ j ≤ 9`. Each of the nine resulting `J_j` is bounded by `I_j` of Lemma 6.2. -/
theorem J_le_I {G F : ℕ → Finset ℕ} {H : Finset ℕ} {j : ℕ}
    (hj : 1 ≤ j) (hj' : j ≤ 9) (hH : H ⊆ F 1) (hGF : ∀ k, 1 ≤ k → k ≤ 9 → G k ⊆ F k) :
    moment (fun α => fifth (G j) α * full (if j ≤ 5 then H else G 1) G α) ≤
      moment (fun α => fifth (F j) α * full (F 1) F α) := by
  let A : Fin 11 → Finset ℕ := Fin.cons (G j) (Fin.cons (if j ≤ 5 then H else G 1) (tailRanges G))
  let B : Fin 11 → Finset ℕ := Fin.cons (F j) (Fin.cons (F 1) (tailRanges F))
  have hfront : (if j ≤ 5 then H else G 1) ⊆ F 1 := by split_ifs; exact hH; exact hGF 1 le_rfl (by decide)
  have hm : moment (box A) ≤ moment (box B) := by
    apply box_mono
    exact Fin.cases (hGF _ hj hj') (Fin.cases hfront (fun i => hGF _ (tail_index i).1 (tail_index i).2))
  unfold moment at hm ⊢
  simpa only [A,B,box_cons,full] using hm

private theorem fifth_eq (A : Finset ℕ) (α : ℝ) :
    fifth A α = ∑ n ∈ A, Complex.exp (2*Real.pi*(α*(n:ℝ)^5)*Complex.I) := by
  simp only [fifth, genExpSum, one_mul, Int.cast_pow, Int.cast_natCast, e,
    Complex.ofReal_mul, Complex.ofReal_pow]

private theorem hua_subrange (a j : ℕ) (haj : 2*a = 2^j) (hj : 1 ≤ j) (hj5 : j ≤ 5)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Icc 1 N →
      (∫ α in (0:ℝ)..1, ‖fifth A α‖^(2*a)) ≤ C*(N : ℝ)^((2:ℝ)^j-j+ε) := by
  obtain ⟨C,hC,hh⟩ := AnalyticNumberTheory.ExponentialSums.hua_lemma_step (k := 5) (by decide) hj hj5 hε
  refine ⟨C,hC,?_⟩
  intro N A hA
  apply (KawadaWooley.evenMoment_mono (fun n : ℕ => (n : ℤ)^5) hA a).trans
  change (∫ α in (0:ℝ)..1, ‖fifth (Icc 1 N) α‖^(2*a)) ≤ _
  simp_rw [fifth_eq,haj]
  exact hh N

/-- The unconditional fourth moment of the repeated last range `f₉`.
This supplies the sharp diagonal input when range 8 agrees on the two sides
of the diophantine equation for `F₈ = f₈ f₉²` in (6.4). -/
theorem f9_fourth_moment {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℕ) (A : Finset ℕ), A ⊆ Icc 1 Y →
      (∫ α in (0:ℝ)..1, ‖fifth A α‖^4) ≤ C*(Y : ℝ)^(2+ε) := by
  simpa only [show 2*2=4 by decide,show (2:ℝ)^2-(2:ℕ)=2 by norm_num] using
    hua_subrange 2 2 (by decide) (by decide) (by decide) hε

/-- The eighth moment of the last range used for the short-shift correlation. -/
theorem f9_eighth_moment {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℕ) (A : Finset ℕ), A ⊆ Icc 1 Y →
      (∫ α in (0:ℝ)..1, ‖fifth A α‖^8) ≤ C*(Y : ℝ)^(5+ε) := by
  simpa only [Nat.reduceMul,show (2:ℝ)^3-(3:ℕ)=5 by norm_num] using
    hua_subrange 4 3 (by decide) (by decide) (by decide) hε

/-- The first shrinking-range product in Lemma 6.1 is `F₈ = f₈ f₉²`.
Hua's fourth and eighth moments give an unconditional bound for this product
with independent cutoffs X and Y; the admissible-range improvement in
Lemma 6.1 replaces the Y exponent 5/2 by 2, up to ε. -/
theorem F8_hua_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℕ) (A B : Finset ℕ),
      1 ≤ X → 1 ≤ Y → A ⊆ Icc 1 X → B ⊆ Icc 1 Y →
      moment (fun α => fifth A α * (fifth B α)^2) ≤ C*(X : ℝ)^(1+ε)*(Y : ℝ)^(5/2+ε) := by
  obtain ⟨D,hD,h4⟩ := f9_fourth_moment (ε := 2*ε) (by positivity)
  obtain ⟨E,hE,h8⟩ := hua_subrange 4 3 (by decide) (by decide) (by decide) (ε := 2*ε) (by positivity)
  refine ⟨D^(1/2:ℝ)*E^(1/2:ℝ), by positivity, ?_⟩
  intro X Y A B hX hY hA hB
  have ha := continuous_fifth A
  have hb := continuous_fifth B
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  have hLp (F : ℝ → ℂ) (hF : Continuous F) (n : ℕ) : MemLp (fun α => ‖F α‖^n) 2 μ :=
    (memLp_two_iff_integrable_sq (hF.norm.pow n).aestronglyMeasurable).2
      ((((hF.norm.pow n).pow 2).intervalIntegrable 0 1).1)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (p := 2) (q := 2)
    (show Real.HolderConjugate 2 2 by norm_num [Real.holderConjugate_iff])
    (f := fun α => ‖fifth A α‖^2) (g := fun α => ‖fifth B α‖^4)
    (Filter.Eventually.of_forall fun _ => by positivity)
    (Filter.Eventually.of_forall fun _ => by positivity)
    (by simpa using hLp _ ha 2) (by simpa using hLp _ hb 4)
  have hcs : moment (fun α => fifth A α * (fifth B α)^2) ≤
      (∫ α in (0:ℝ)..1, ‖fifth A α‖^4)^(1/2:ℝ) *
      (∫ α in (0:ℝ)..1, ‖fifth B α‖^8)^(1/2:ℝ) := by
    simpa only [moment, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), μ,
      Real.rpow_two, norm_mul, norm_pow, mul_pow, ← pow_mul, Nat.reduceMul] using h
  have ha0 (F : ℝ → ℂ) (n : ℕ) : 0 ≤ ∫ α in (0:ℝ)..1, ‖F α‖^n :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => by positivity)
  have h8' : (∫ α in (0:ℝ)..1, ‖fifth B α‖^8) ≤ E*(Y:ℝ)^(5+2*ε) := by
    simpa only [Nat.reduceMul,show (2:ℝ)^3-(3:ℕ)=5 by norm_num] using h8 Y B hB
  apply hcs.trans
  calc
    _ ≤ (D*(X:ℝ)^(2+2*ε))^(1/2:ℝ) * (E*(Y:ℝ)^(5+2*ε))^(1/2:ℝ) :=
      mul_le_mul (Real.rpow_le_rpow (ha0 _ _) (h4 X A hA) (by norm_num))
        (Real.rpow_le_rpow (ha0 _ _) h8' (by norm_num)) (Real.rpow_nonneg (ha0 _ _) _) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hD.le (by positivity), Real.mul_rpow hE.le (by positivity),
        ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _)]
      ring_nf

/-- The Fourier coefficient of the square norm of the repeated last-range pair. -/
def pairCoefficient (B : Finset ℕ) (d : ℤ) : ℂ :=
  ∫ α in (0:ℝ)..1, e (α*(d:ℝ)) * ((‖fifth B α‖^4:ℝ):ℂ)

private theorem coefficient_zero {Y : ℕ} {B : Finset ℕ} (hB : B ⊆ Icc 1 Y)
    {d : ℤ} (hd : 2*(Y:ℝ)^5 < |(d:ℝ)|) : pairCoefficient B d = 0 := by
  let S := Fintype.piFinset (fun _ : Fin 2 => B)
  let φ := fun x : Fin 2 → ℕ => ∑ i, (x i:ℤ)^5
  have hφ (x : Fin 2 → ℕ) (hx : x ∈ S) :
      0 ≤ (φ x:ℝ) ∧ (φ x:ℝ) ≤ 2*(Y:ℝ)^5 := by
    simp only [φ, Int.cast_sum, Int.cast_pow, Int.cast_natCast]
    constructor
    · positivity
    · calc _ ≤ ∑ _ : Fin 2, (Y:ℝ)^5 := by
             apply sum_le_sum
             intro i _
             exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (mem_Icc.mp (hB (Fintype.mem_piFinset.mp hx i))).2) _
           _ = _ := by simp
  have hspan (u : Fin 2 → ℕ) (hu : u ∈ S) (v : Fin 2 → ℕ) (hv : v ∈ S) :
      |((φ u-φ v:ℤ):ℝ)| ≤ 2*(Y:ℝ)^5 := by
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith [(hφ _ hu).1,(hφ _ hu).2,(hφ _ hv).1,(hφ _ hv).2]
  have hbox (α : ℝ) : fifth B α ^ 2 = genExpSum (fun _ => 1) φ S α := by
    simpa only [box,prod_const,card_univ,Fintype.card_fin] using
      box_character (s := 2) (fun _ => B) α
  have hnorm (α : ℝ) : ‖fifth B α‖^4 = ‖genExpSum (fun _ => 1) φ S α‖^2 := by
    rw [← hbox,norm_pow,← pow_mul]
  unfold pairCoefficient
  simp_rw [hnorm]
  exact KawadaWooley.QuarticDifference.correlation_zero S _ φ hspan hd

private theorem spacing_pos {X x y : ℝ} (hX : 0 ≤ X) (hx : X ≤ x) (hy : x ≤ y) :
    5*X^4*(y-x) ≤ y^5-x^5 := by
  have hx0 := hX.trans hx
  have hy0 := hx0.trans hy
  have h1 : X^4 ≤ x^4 := by gcongr
  have h2 : X^4 ≤ y*x^3 := by
    calc X^4 = X*X^3 := by ring
         _ ≤ _ := by gcongr; linarith
  have h3 : X^4 ≤ y^2*x^2 := by
    calc X^4 = X^2*X^2 := by ring
         _ ≤ _ := by gcongr; linarith
  have h4 : X^4 ≤ y^3*x := by
    calc X^4 = X^3*X := by ring
         _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hX (hx.trans hy) 3) hx hX (pow_nonneg hy0 _)
  have h5 : X^4 ≤ y^4 := by gcongr; linarith
  have h := mul_le_mul_of_nonneg_right (show 5*X^4 ≤ y^4+y^3*x+y^2*x^2+y*x^3+x^4 by linarith) (sub_nonneg.mpr hy)
  linarith only [show (y^4+y^3*x+y^2*x^2+y*x^3+x^4)*(y-x) = y^5-x^5 by ring,h]

private theorem spacing {X x y : ℝ} (hX : 0 ≤ X) (hx : X ≤ x) (hy : X ≤ y) :
    5*X^4*|x-y| ≤ |x^5-y^5| := by
  rcases le_total x y with h | h
  · rw [abs_sub_comm x y, abs_sub_comm (x^5), abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hX.trans hx) h 5))]
    exact spacing_pos hX hx h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hX.trans hy) h 5))]
    exact spacing_pos hX hy h

def fifthDifference (p : ℕ × ℕ) : ℤ := (p.1:ℤ)^5-(p.2:ℤ)^5

/-- In the first mixed range of (6.4), all shifts beyond
2 Y⁵/(5 X⁴) contribute exactly zero, where Y bounds the last two variables
and X bounds the first from below. -/
theorem F8_short_shifts {X : ℝ} {Y : ℕ} (hX : 0 < X)
    {A B : Finset ℕ} (hA : ∀ x ∈ A, X ≤ (x:ℝ)) (hB : B ⊆ Icc 1 Y) :
    moment (fun α => fifth A α * (fifth B α)^2) =
      A.card * (∫ α in (0:ℝ)..1, ‖fifth B α‖^4) +
      (∑ p ∈ (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧
        |(p.1:ℝ)-(p.2:ℝ)| ≤ 2*(Y:ℝ)^5/(5*X^4)), pairCoefficient B (fifthDifference p)).re := by
  classical
  let S := A ×ˢ A
  let T := fun α : ℝ => ((‖fifth B α‖^4:ℝ):ℂ)
  let c := fun (p : ℕ × ℕ) => pairCoefficient B (fifthDifference p)
  have hpoint (α : ℝ) : ((‖fifth A α * (fifth B α)^2‖^2:ℝ):ℂ) =
      ∑ p ∈ S, e (α*(fifthDifference p:ℝ)) * T α := by
    rw [norm_mul, norm_pow, mul_pow, ← pow_mul, Complex.ofReal_mul,
      hlWaring_vmv_norm_sq_eq_mul_star]
    simp only [fifth, genExpSum, one_mul, star_sum, star_e, Finset.sum_mul, Finset.mul_sum,
      S, Finset.sum_product, fifthDifference, Int.cast_sub, mul_sub, e_sub_eq_mul_neg, T, Nat.reduceMul]
    exact Finset.sum_comm
  have he : ((moment (fun α => fifth A α * (fifth B α)^2):ℝ):ℂ) = ∑ p ∈ S, c p := by
    unfold moment
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hpoint]
    exact intervalIntegral.integral_finsetSum fun p _ =>
      ((continuous_e.comp (continuous_id.mul continuous_const)).mul
        (Complex.continuous_ofReal.comp ((continuous_fifth B).norm.pow 4))).intervalIntegrable _ _
  let H := 2*(Y:ℝ)^5/(5*X^4)
  let Q := fun p : ℕ × ℕ => p.1 ≠ p.2 ∧ |(p.1:ℝ)-(p.2:ℝ)| ≤ H
  have hd : (∑ p ∈ S, if p.1=p.2 then (∫ α in (0:ℝ)..1, T α) else 0) =
      (A.card:ℂ) * ∫ α in (0:ℝ)..1, T α := by
    unfold S
    rw [sum_product]
    simp
  have hs : (∑ p ∈ S, c p) = (A.card:ℂ) * (∫ α in (0:ℝ)..1, T α) +
      ∑ p ∈ S.filter Q, c p := by
    rw [← hd, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    by_cases heq : p.1 = p.2
    · simp [heq, c, pairCoefficient, fifthDifference, T, e_zero]
    · by_cases hshort : |(p.1:ℝ)-(p.2:ℝ)| ≤ H
      · simp [heq,hshort]
      · have hz : c p = 0 := by
          apply coefficient_zero hB
          obtain ⟨hx,hy⟩ := mem_product.mp hp
          have := spacing hX.le (hA _ hx) (hA _ hy)
          unfold fifthDifference
          push_cast
          exact lt_of_lt_of_le (by linarith only [(div_lt_iff₀ (by positivity : 0 < 5*X^4)).mp (lt_of_not_ge hshort)]) this
        simp [heq,hshort,hz]
  have ht : (∫ α in (0:ℝ)..1, T α) = ((∫ α in (0:ℝ)..1, ‖fifth B α‖^4:ℝ):ℂ) :=
    intervalIntegral.integral_ofReal
  rw [ht] at hs
  simpa [Q,H,c,S] using congrArg Complex.re (he.trans hs)

/-- When the last range is short enough that the fifth-power gap at X exceeds
the total span of the last two variables, the j=8 moment is exactly diagonal. -/
theorem F8_diagonal {X : ℝ} {Y : ℕ} (hX : 0 < X) (hsmall : 2*(Y:ℝ)^5 < 5*X^4)
    {A B : Finset ℕ} (hA : ∀ x ∈ A, X ≤ (x:ℝ)) (hB : B ⊆ Icc 1 Y) :
    moment (fun α => fifth A α * (fifth B α)^2) =
      A.card * (∫ α in (0:ℝ)..1, ‖fifth B α‖^4) := by
  rw [F8_short_shifts hX hA hB]
  have hcut : 2*(Y:ℝ)^5/(5*X^4) < 1 := (div_lt_one (by positivity)).mpr hsmall
  have hempty : ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧
        |(p.1:ℝ)-(p.2:ℝ)| ≤ 2*(Y:ℝ)^5/(5*X^4))) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ hp
    obtain ⟨_,hxy,hgap⟩ := mem_filter.mp hp
    have hab : |(x:ℝ)-(y:ℝ)| < 1 := hgap.trans_lt hcut
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hab
    change x ≠ y at hxy
    have h₃ : (x:ℤ)-y < 1 := by exact_mod_cast h₂
    have h₄ : (-1:ℤ) < (x:ℤ)-y := by exact_mod_cast h₁
    omega
  rw [hempty]
  simp

/-- The (6.2)–(6.3) ratio P₉=P₈^(8/9), with P₈=X and Y≤2P₉, restricts the shift
length to (64/5) X^(4/9). -/
theorem F8_cutoff_power {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) (h : Y ≤ 2*X^(8/9:ℝ)) :
    2*Y^5/(5*X^4) ≤ (64/5)*X^(4/9:ℝ) := by
  apply (div_le_iff₀ (by positivity : 0 < 5*X^4)).mpr
  calc
    _ ≤ 2*(2*X^(8/9:ℝ))^5 := by gcongr
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hX.le, ← Real.rpow_natCast X 4]
      norm_num only [Nat.cast_ofNat]
      rw [show (64/5:ℝ)*X^(4/9:ℝ)*(5*X^(4:ℝ)) = 64*(X^(4/9:ℝ)*X^(4:ℝ)) by ring,
        ← Real.rpow_add hX]
      norm_num
      ring

end
end KawadaQuinticMoments
