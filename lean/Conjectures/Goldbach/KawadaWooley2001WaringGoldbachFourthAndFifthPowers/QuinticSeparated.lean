import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticShiftEnergy

section
noncomputable section
open scoped Classical
open Finset MeasureTheory AnalyticNumberTheory.AdditiveNumberTheory
open AnalyticNumberTheory.ExponentialSums (hlWaring_vmv_norm_sq_eq_mul_star card_divisors_le_rpow)
namespace KawadaQuinticMoments

private def signedPower (i : Fin 4) (x : ℕ) : ℤ := if i.val < 2 then (x:ℤ)^5 else -(x:ℤ)^5

/-- The exact multiplicity of a signed difference of two sums of two fifth powers. -/
def tailCount (B : Finset ℕ) (d : ℤ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin 4 => B)).filter (fun u => ∑ i, signedPower i (u i) = -d)).card

private theorem negativePhase (B : Finset ℕ) (α : ℝ) :
    genExpSum (fun _ => 1) (fun n : ℕ => -(n:ℤ)^5) B α = star (fifth B α) := by
  simp [fifth,genExpSum,star_sum,star_e]

/-- The Fourier coefficient associated with a large-range shift is precisely
its short-range representation count. -/
theorem pairCoefficient_eq_tailCount (B : Finset ℕ) (d : ℤ) :
    pairCoefficient B d = (tailCount B d : ℂ) := by
  have hprod (α : ℝ) : (∏ i : Fin 4, genExpSum (fun _ => 1) (signedPower i) B α) =
      ((‖fifth B α‖^4:ℝ):ℂ) := by
    have hsq := hlWaring_vmv_norm_sq_eq_mul_star (fifth B α)
    conv_rhs => change ((‖fifth B α‖^(2*2):ℝ):ℂ)
    rw [pow_mul,Complex.ofReal_pow,hsq]
    rw [Fin.prod_univ_four]
    have h₀ : signedPower 0 = (fun x : ℕ => (x:ℤ)^5) := rfl
    have h₁ : signedPower 1 = (fun x : ℕ => (x:ℤ)^5) := rfl
    have h₂ : signedPower 2 = (fun x : ℕ => -(x:ℤ)^5) := rfl
    have h₃ : signedPower 3 = (fun x : ℕ => -(x:ℤ)^5) := rfl
    rw [h₀,h₁,h₂,h₃,negativePhase]
    change fifth B α * fifth B α * star (fifth B α) * star (fifth B α) = _
    ring
  have h := integral_prod_genExpSum_mul_e_neg 4 (fun _ _ => 1) signedPower (fun _ => B) (-d)
  simp_rw [hprod] at h
  simpa [pairCoefficient,tailCount,repCountGen,mul_comm] using h

/-- Distinct positive outer differences whose four-variable multiplicity exceeds L. -/
def heavyDifferences (E : Finset (ℕ × ℕ)) (B : Finset ℕ) (L : ℝ) :=
  (E.image fifthDifference).filter (fun d => L < (tailCount B d:ℝ))

private def heavyPairs (E : Finset (ℕ × ℕ)) (B : Finset ℕ) (L : ℝ) :=
  E.filter (fun p => L < (tailCount B (fifthDifference p):ℝ))

theorem positive_difference_fiber_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Finset (ℕ × ℕ)) (D : ℕ),
      (∀ x ∈ E, x.2 < x.1 ∧ KawadaQuinticExceptions.difference x ≤ D) →
      ∀ d ∈ E.image fifthDifference, ((E.filter (fun p => fifthDifference p=d)).card:ℝ) ≤ C*(D:ℝ)^ε := by
  obtain ⟨C,hC,hdvd⟩ := card_divisors_le_rpow hε
  refine ⟨C,hC,?_⟩
  intro E D hE d hd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
  have hc (p : ℕ × ℕ) (hp : p ∈ E) : (KawadaQuinticExceptions.difference p:ℤ) = fifthDifference p := by
    simp only [KawadaQuinticExceptions.difference,fifthDifference,
      Nat.cast_sub (Nat.pow_le_pow_left (hE _ hp).1.le _),Nat.cast_pow]
  let t := KawadaQuinticExceptions.difference x
  have ht : 0 < t := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (hE _ hx).1 (by decide : 5 ≠ 0))
  have hsub : E.filter (fun p => fifthDifference p=fifthDifference x) ⊆
      E.filter (fun p => KawadaQuinticExceptions.difference p=t) := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hp,?_⟩
    exact_mod_cast (hc p hp).trans (h.trans (hc x hx).symm)
  calc
    _ ≤ (t.divisors.card:ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (KawadaQuinticExceptions.difference_fiber_le E t ht (fun p hp => (hE p hp).1))
    _ ≤ C*(t:ℝ)^ε := hdvd t ht
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (hE _ hx).2) hε.le) hC.le

private theorem high_card {E : Finset (ℕ × ℕ)} (B : Finset ℕ) (L D : ℝ)
    (hf : ∀ d ∈ E.image fifthDifference, ((E.filter (fun p => fifthDifference p=d)).card:ℝ) ≤ D) :
    ((heavyPairs E B L).card:ℝ) ≤ (heavyDifferences E B L).card*D := by
  let F := heavyPairs E B L
  let H := heavyDifferences E B L
  have hm (p : ℕ × ℕ) (hp : p ∈ F) : fifthDifference p ∈ H := by
    obtain ⟨hp, h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_image_of_mem _ hp,h⟩
  have hc : F.card = ∑ d ∈ H, (F.filter (fun p => fifthDifference p = d)).card :=
    card_eq_sum_card_fiberwise hm
  change (F.card:ℝ) ≤ H.card*D
  rw [hc,Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ H, D := by
      apply sum_le_sum
      intro d hd
      have hsub : F.filter (fun p => fifthDifference p=d) ⊆ E.filter (fun p => fifthDifference p=d) :=
        filter_subset_filter _ (filter_subset _ _)
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hf d (mem_filter.mp hd).1)
    _ = _ := by simp

/-- Only shifts of high four-variable multiplicity need the eighth moment.
The common divisor-fiber bound applies once to the number of heavy pairs and
once to their Parseval energy. -/
theorem high_shift_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C V : ℝ, 0 < C ∧ 0 < V ∧ ∀ (E : Finset (ℕ × ℕ)) (D : ℕ) (B : Finset ℕ) (L : ℝ),
      0 ≤ L → (∀ x ∈ E, x.2 < x.1 ∧ KawadaQuinticExceptions.difference x ≤ D) →
      (∑ p ∈ E, pairCoefficient B (fifthDifference p)).re ≤
        E.card*L + (((heavyDifferences E B L).card*(C*(D:ℝ)^ε))*(V*(D:ℝ)^ε))^(1/2:ℝ) *
          (∫ α in (0:ℝ)..1, ‖fifth B α‖^8)^(1/2:ℝ) := by
  obtain ⟨C,hC,hfib⟩ := positive_difference_fiber_bound hε
  obtain ⟨V,hV,hpair⟩ := positive_shift_pairing hε
  refine ⟨C,V,hC,hV,?_⟩
  intro E D B L hL hE
  let F := heavyPairs E B L
  have hsub : F ⊆ E := filter_subset _ _
  have hlow : (∑ p ∈ E \ F, pairCoefficient B (fifthDifference p)).re ≤ E.card*L := by
    rw [Complex.re_sum]
    calc
      _ ≤ ∑ _ ∈ E \ F, L := by
        apply sum_le_sum
        intro p hp
        rw [pairCoefficient_eq_tailCount,Complex.natCast_re]
        obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
        exact le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hp,h⟩))
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) hL
  have hhigh := hpair F D B (fun p hp => hE p (hsub hp))
  have hn : 0 ≤ ∫ α in (0:ℝ)..1, ‖fifth B α‖^8 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun α _ => pow_nonneg (norm_nonneg _) _)
  have hK := Real.rpow_le_rpow (show 0 ≤ (F.card:ℝ)*(V*(D:ℝ)^ε) by positivity)
    (mul_le_mul_of_nonneg_right (high_card B L _ (hfib E D hE)) (by positivity : 0 ≤ V*(D:ℝ)^ε))
    (show 0 ≤ (1/2:ℝ) by norm_num)
  have hs := sum_sdiff hsub (f := fun p => pairCoefficient B (fifthDifference p))
  rw [← hs,Complex.add_re]
  exact add_le_add hlow (hhigh.trans (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hn _)))

/-- The selections in (6.3), at outer scale X=P₈. -/
def paperOuter (X : ℝ) := Ioc ⌊X⌋₊ ⌊2*X⌋₊
def paperInner (X : ℝ) := Ioc ⌊X^(8/9:ℝ)⌋₊ ⌊2*X^(8/9:ℝ)⌋₊
def paperShifts (X : ℝ) := posShifts (paperOuter X) (2*(⌊2*X^(8/9:ℝ)⌋₊:ℝ)^5/(5*X^4))

def highCount (X : ℝ) : ℕ :=
  (heavyDifferences (paperShifts X) (paperInner X) (X^(4/3:ℝ))).card

private theorem power_scale {x X a z C b : ℝ} (hx : 0 ≤ x) (hX : 0 < X) (hC : 0 ≤ C)
    (hb : 0 ≤ b) (h : x ≤ C*X^a) (hz : z=a*b) : x^b ≤ C^b*X^z := by
  rw [hz,Real.rpow_mul hX.le,← Real.mul_rpow hC (Real.rpow_nonneg hX.le _)]
  exact Real.rpow_le_rpow hx h hb

private theorem mul_scale {x y X a b z C D : ℝ} (hy : 0 ≤ y) (hX : 0 < X) (hC : 0 ≤ C)
    (h : x ≤ C*X^a) (h' : y ≤ D*X^b) (hz : z=a+b) :
    x*y ≤ (C*D)*X^z := by
  rw [hz,Real.rpow_add hX,mul_mul_mul_comm]
  exact mul_le_mul h h' hy (mul_nonneg hC (Real.rpow_nonneg hX.le _))

/-- A bound for the literal moment in (6.4) in terms of the number of distinct
outer fifth differences supporting *more* than X^(4/3) short-range quadruples.
All other nonzero outer shifts already satisfy the Lemma 6.1 exponent. -/
theorem F8_high_multiplicity {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      moment (fun α => fifth (paperOuter X) α*(fifth (paperInner X) α)^2) ≤
        C*(X^(25/9+ε)+(highCount X:ℝ)^(1/2:ℝ)*X^(20/9+ε)) := by
  let δ := ε/10
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨U,hU,h4⟩ := f9_fourth_moment hδ
  obtain ⟨W,hW,h8⟩ := f9_eighth_moment hδ
  obtain ⟨C,V,hC,hV,hsp⟩ := high_shift_bound hδ
  let C₀ := 2*(U*2^(2+δ))
  let C₁ := 2*(64/5:ℝ)
  let C₂ := ((C*32^δ)*(V*32^δ))^(1/2:ℝ)*(W*2^(5+δ))^(1/2:ℝ)
  refine ⟨C₀+2*C₁+2*C₂,by dsimp [C₀,C₁,C₂]; positivity,?_⟩
  intro X hX
  have hx : 0 < X := lt_of_lt_of_le zero_lt_one hX
  let A := paperOuter X
  let B := paperInner X
  let Y := ⌊2*X^(8/9:ℝ)⌋₊
  let D := ⌊2*X⌋₊^5
  let H := 2*(Y:ℝ)^5/(5*X^4)
  let E := posShifts A H
  have hHH : 0 ≤ H := by dsimp [H]; positivity
  have ha (x : ℕ) (hxA : x ∈ A) : X ≤ (x:ℝ) ∧ x^5 ≤ D := by
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hxA
    exact ⟨(Nat.lt_of_floor_lt hlo).le,Nat.pow_le_pow_left hhi _⟩
  have hB : B ⊆ Icc 1 Y := by
    intro y hy
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hy
    exact mem_Icc.mpr ⟨by omega,hhi⟩
  have hY : (Y:ℝ) ≤ 2*X^(8/9:ℝ) := Nat.floor_le (by positivity)
  have hD : (D:ℝ) ≤ 32*X^(5:ℝ) := by
    change ((⌊2*X⌋₊^5:ℕ):ℝ) ≤ _
    rw [Nat.cast_pow]
    calc _ ≤ (2*X)^5 := pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _
         _ = _ := by norm_num [mul_pow]
  have hcA : (A.card:ℝ) ≤ 2*X^(1:ℝ) := by
    dsimp [A,paperOuter]
    rw [Nat.card_Ioc,Real.rpow_one]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  have hH := F8_cutoff_power hx (Nat.cast_nonneg Y) hY
  have hcE : (E.card:ℝ) ≤ C₁*X^(13/9:ℝ) := by
    have hcard : (E.card:ℝ) ≤ A.card*H := calc
      _ ≤ (A.card:ℝ)*(⌊H⌋₊:ℝ) := by exact_mod_cast posShifts_card A H
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le hHH) (by positivity)
    exact hcard.trans (mul_scale hHH hx (by norm_num) hcA hH (by norm_num))
  have hord (p : ℕ × ℕ) (hp : p ∈ E) : p.2 < p.1 ∧ KawadaQuinticExceptions.difference p ≤ D := by
    obtain ⟨h,ho,_⟩ := mem_filter.mp hp
    exact ⟨ho,(Nat.sub_le _ _).trans (ha _ (mem_product.mp h).1).2⟩
  have hpY (b : ℝ) (hb : 0 ≤ b) : (Y:ℝ)^b ≤ 2^b*X^((8/9)*b) :=
    power_scale (by positivity) hx (by norm_num) hb hY rfl
  have hpD : (D:ℝ)^δ ≤ 32^δ*X^(5*δ) := power_scale (by positivity) hx (by norm_num) hδ.le hD rfl
  have cn (K : ℝ) : K ≤ K*X^(0:ℝ) := by simp
  have hDi := mul_scale (show 0 ≤ U*(Y:ℝ)^(2+δ) by positivity) hx (by norm_num) hcA
    (mul_scale (z := (8/9)*(2+δ)) (by positivity) hx hU.le (cn U) (hpY (2+δ) (by positivity)) (by ring))
    (z := 25/9+(8/9)*δ) (by ring)
  have hLo : (E.card:ℝ)*X^(4/3:ℝ) ≤ C₁*X^(25/9:ℝ) := by
    have h := mul_scale (Real.rpow_nonneg hx.le (4/3:ℝ)) hx (show 0 ≤ C₁ by norm_num [C₁])
      hcE (show X^(4/3:ℝ) ≤ 1*X^(4/3:ℝ) by simp) (z := 25/9) (by norm_num)
    simpa only [mul_one] using h
  have hfactor (K : ℝ) (hK : 0 ≤ K) : K*(D:ℝ)^δ ≤ (K*32^δ)*X^(5*δ) :=
    mul_scale (by positivity) hx hK (cn K) hpD (by ring)
  have hSq := power_scale (by positivity) hx (by positivity) (show 0 ≤ (1/2:ℝ) by norm_num)
    (mul_scale (by positivity) hx (by positivity) (hfactor C hC.le) (hfactor V hV.le) (z := 10*δ) (by ring))
    (z := 5*δ) (by ring)
  have hTail₀ : (∫ α in (0:ℝ)..1, ‖fifth B α‖^8) ≤ (W*2^(5+δ))*X^((8/9)*(5+δ)) :=
    (h8 Y B hB).trans (mul_scale (by positivity) hx hW.le (cn W) (hpY (5+δ) (by positivity)) (by ring))
  have hN : 0 ≤ ∫ α in (0:ℝ)..1, ‖fifth B α‖^8 := intervalIntegral.integral_nonneg
    (by norm_num) (fun α _ => pow_nonneg (norm_nonneg _) _)
  have hTail := power_scale hN hx (by positivity) (show 0 ≤ (1/2:ℝ) by norm_num)
    hTail₀ (z := (4/9)*(5+δ)) (by ring)
  have hHi := mul_scale (Real.rpow_nonneg hN _) hx (by positivity) hSq hTail
    (z := 20/9+(49/9)*δ) (by ring)
  have hp (a b : ℝ) (hab : a ≤ b) : X^a ≤ X^b := Real.rpow_le_rpow_of_exponent_le hX hab
  have hDi' := (mul_le_mul_of_nonneg_left (h4 Y B hB) (Nat.cast_nonneg A.card)).trans
    (hDi.trans (mul_le_mul_of_nonneg_left (hp _ (25/9+ε) (by dsimp [δ]; linarith)) (by positivity)))
  have hLo' := hLo.trans (mul_le_mul_of_nonneg_left (hp _ (25/9+ε) (by linarith)) (by norm_num [C₁]))
  have hHi' := hHi.trans (mul_le_mul_of_nonneg_left (hp _ (20/9+ε) (by dsimp [δ]; linarith)) (by positivity))
  let n : ℝ := highCount X
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hsplit := hsp E D B (X^(4/3:ℝ)) (by positivity) hord
  change _ ≤ _ + ((n*(C*(D:ℝ)^δ))*(V*(D:ℝ)^δ))^((1/2):ℝ)*_ at hsplit
  rw [mul_assoc n,Real.mul_rpow hn (by positivity),mul_assoc (n^(1/2:ℝ))] at hsplit
  have hrest := hsplit.trans (add_le_add hLo' (mul_le_mul_of_nonneg_left hHi' (Real.rpow_nonneg hn _)))
  rw [F8_short_shifts hx (fun x h => (ha _ h).1) hB,signed_shift_sum]
  change _ + 2*(∑ p ∈ E, pairCoefficient B (fifthDifference p)).re ≤ _
  let M := X^(25/9+ε)
  let R := n^(1/2:ℝ)*X^(20/9+ε)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  change _ ≤ (C₀+2*C₁+2*C₂)*(M+R)
  change _ ≤ C₀*M at hDi'
  change _ ≤ C₁*M + n^(1/2:ℝ)*(C₂*X^(20/9+ε)) at hrest
  rw [mul_left_comm (n^(1/2:ℝ))] at hrest
  change _ ≤ C₁*M + C₂*R at hrest
  have h₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have h₁ : 0 ≤ C₁ := by norm_num [C₁]
  have h₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  nlinarith only [hDi',hrest,mul_nonneg h₀ hR,mul_nonneg h₁ hR,mul_nonneg h₂ hM]

/-- For fixed positive step h, consecutive outer fifth differences separate
by at least 20 h X³. This is a second, mixed finite-difference estimate. -/
theorem sameStep_spacing {X x y h : ℝ} (hX : 0 ≤ X) (hx : X ≤ x)
    (hxy : x ≤ y) (hh : 0 ≤ h) :
    20*h*X^3*(y-x) ≤ ((y+h)^5-y^5)-((x+h)^5-x^5) := by
  have h₄ := KawadaWooley.QuarticDifference.quartic_spacing hX hx (hx.trans hxy)
  rw [abs_sub_comm x y,abs_sub_comm (x^4) (y^4),abs_of_nonneg (sub_nonneg.mpr hxy),
    abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hX.trans hx) hxy 4))] at h₄
  have h₃ := pow_le_pow_left₀ (hX.trans hx) hxy 3
  have h₂ := pow_le_pow_left₀ (hX.trans hx) hxy 2
  nlinarith only [mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 5*h by positivity),
    mul_nonneg (show 0 ≤ 10*h^2 by positivity) (sub_nonneg.mpr h₃),
    mul_nonneg (show 0 ≤ 10*h^3 by positivity) (sub_nonneg.mpr h₂),
    mul_nonneg (show 0 ≤ 5*h^4 by positivity) (sub_nonneg.mpr hxy)]

private theorem spacing_nat {X : ℝ} (hX : 0 < X) {h x y : ℕ} (hh : 0 < h)
    (hx : X ≤ (x:ℝ)) (hxy : x < y) :
    2*X^3 < (fifthDifference (y+h,y):ℝ) - (fifthDifference (x+h,x):ℝ) := by
  have hyx : (x:ℝ)+1 ≤ y := by exact_mod_cast hxy
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hs := sameStep_spacing hX.le hx (show (x:ℝ) ≤ y by linarith) (Nat.cast_nonneg h)
  have ht : X^3 ≤ (h:ℝ)*X^3*((y:ℝ)-x) :=
    calc _ = 1*X^3*1 := by ring
         _ ≤ _ := by gcongr; linarith
  simp only [fifthDifference,Int.cast_sub,Int.cast_pow,Int.cast_natCast,Nat.cast_add,Int.cast_add]
  linarith only [hs,ht,show 0 < X^3 by positivity]

/-- Each interval of diameter 2X³ contains at most one outer frequency per
fixed positive shift. The exceptional set may therefore be counted by a
cover on the real frequency axis even when its unweighted multiplicity is large. -/
theorem highCount_le_cover {X : ℝ} (hX : 0 < X) (centers : Finset ℝ)
    (hcover : ∀ d ∈ heavyDifferences (paperShifts X) (paperInner X) (X^(4/3:ℝ)),
      ∃ t ∈ centers, |(d:ℝ)-t| ≤ X^3) :
    highCount X ≤ centers.card * ⌊2*(⌊2*X^(8/9:ℝ)⌋₊:ℝ)^5/(5*X^4)⌋₊ := by
  let S := heavyDifferences (paperShifts X) (paperInner X) (X^(4/3:ℝ))
  let H := 2*(⌊2*X^(8/9:ℝ)⌋₊:ℝ)^5/(5*X^4)
  have hpre (d : ℤ) (hd : d ∈ S) : ∃ p ∈ paperShifts X, fifthDifference p=d :=
    mem_image.mp (mem_filter.mp hd).1
  choose! p hp hpd using hpre
  choose! t ht htd using hcover
  let s := fun d => (p d).1-(p d).2
  have hpos (d : ℤ) (hd : d ∈ S) : (p d).2 < (p d).1 := (mem_filter.mp (hp _ hd)).2.1
  have hstart (d : ℤ) (hd : d ∈ S) : X ≤ ((p d).2:ℝ) :=
    (Nat.lt_of_floor_lt (mem_Ioc.mp (mem_product.mp (mem_filter.mp (hp _ hd)).1).2).1).le
  have hform (d : ℤ) (hd : d ∈ S) : p d = ((p d).2+s d,(p d).2) := by
    apply Prod.ext
    · dsimp [s]
      have := hpos d hd
      omega
    · rfl
  have hsep (d e : ℤ) (hd : d ∈ S) (he : e ∈ S) (hs : s d=s e) (hb : (p d).2 < (p e).2) :
      2*X^3 < (e:ℝ)-d := by
    have h₁ := congrArg fifthDifference (hform d hd)
    have h₂ := congrArg fifthDifference (hform e he)
    rw [hpd _ hd] at h₁
    rw [hpd _ he,← hs] at h₂
    rw [h₁,h₂]
    apply spacing_nat hX (Nat.sub_pos_of_lt (hpos d hd)) (hstart d hd) hb
  have hf (d : ℤ) (hd : d ∈ S) : s d ∈ Icc 1 ⌊H⌋₊ := by
    refine mem_Icc.mpr ⟨Nat.sub_pos_of_lt (hpos _ hd),Nat.le_floor ?_⟩
    change (((p d).1-(p d).2:ℕ):ℝ) ≤ _
    rw [Nat.cast_sub (hpos _ hd).le]
    exact (le_abs_self _).trans (mem_filter.mp (hp _ hd)).2.2
  change S.card ≤ centers.card*⌊H⌋₊
  apply le_trans (card_le_card_of_injOn (s := S) (t := centers ×ˢ Icc 1 ⌊H⌋₊) (fun d => (t d,s d)) ?_ ?_) (by simp)
  · intro d hd
    exact mem_product.mpr ⟨ht _ hd,hf _ hd⟩
  · intro d hd e he h
    obtain ⟨ht',hs⟩ := Prod.mk.inj h
    obtain ⟨hd₁,hd₂⟩ := abs_le.mp (htd d hd)
    obtain ⟨he₁,he₂⟩ := abs_le.mp (htd e he)
    rw [ht'] at hd₁ hd₂
    rcases lt_trichotomy (p d).2 (p e).2 with h | h | h
    · linarith only [hsep d e hd he hs h,hd₁,he₂]
    · have hp' : p d = p e := (hform d hd).trans ((by rw [h,hs] : ((p d).2+s d,(p d).2)=((p e).2+s e,(p e).2)).trans (hform e he).symm)
      exact (hpd _ hd).symm.trans ((congrArg fifthDifference hp').trans (hpd _ he))
    · linarith only [hsep e d he hd hs.symm h,hd₂,he₁]

/-- A restricted spacing estimate on the heavy outer differences suffices
for the exact base case of Lemma 6.1, including its arbitrary ε. -/
theorem F8_sharp_of_heavy_count
    (hcount : ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 1 ≤ X →
      (highCount X:ℝ) ≤ K*X^(10/9+η)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      moment (fun α => fifth (paperOuter X) α*(fifth (paperInner X) α)^2) ≤ C*X^(25/9+ε) := by
  let η := ε/2
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨C,hC,hM⟩ := F8_high_multiplicity hη
  obtain ⟨K,hK,hS⟩ := hcount η hη
  refine ⟨C*(1+K^(1/2:ℝ)),by positivity,?_⟩
  intro X hX
  have hx : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hpow := power_scale (Nat.cast_nonneg _) hx hK.le (show 0 ≤ (1/2:ℝ) by norm_num)
    (hS X hX) (z := 5/9+η/2) (by ring)
  have hmul := mul_scale (Real.rpow_nonneg hx.le (20/9+η)) hx (Real.rpow_nonneg hK.le _) hpow
    (show X^(20/9+η) ≤ 1*X^(20/9+η) by simp) (z := 25/9+3*η/2) (by ring)
  rw [mul_one] at hmul
  have hmul' := hmul.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX
    (show 25/9+3*η/2 ≤ 25/9+ε by dsimp [η]; linarith)) (Real.rpow_nonneg hK.le _))
  have hfirst := Real.rpow_le_rpow_of_exponent_le hX (show 25/9+η ≤ 25/9+ε by dsimp [η]; linarith)
  rw [mul_assoc,add_mul,one_mul]
  exact (hM X hX).trans (mul_le_mul_of_nonneg_left (add_le_add hfirst hmul') hC.le)

/-- A frequency-window formulation of the residual spacing problem. Intervals
of radius X³ distinguish all outer frequencies with the same positive shift;
X^(2/3+η) such intervals suffice for all heavy differences. -/
theorem F8_sharp_of_window_cover
    (hcover : ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 1 ≤ X →
      ∃ T : Finset ℝ, (T.card:ℝ) ≤ K*X^(2/3+η) ∧
        ∀ d ∈ heavyDifferences (paperShifts X) (paperInner X) (X^(4/3:ℝ)),
          ∃ t ∈ T, |(d:ℝ)-t| ≤ X^3) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      moment (fun α => fifth (paperOuter X) α*(fifth (paperInner X) α)^2) ≤ C*X^(25/9+ε) := by
  apply F8_sharp_of_heavy_count _ hε
  intro η hη
  obtain ⟨K,hK,h⟩ := hcover η hη
  refine ⟨K*(64/5),by positivity,?_⟩
  intro X hX
  have hx : 0 < X := lt_of_lt_of_le zero_lt_one hX
  obtain ⟨T,hT,ht⟩ := h X hX
  let Y := ⌊2*X^(8/9:ℝ)⌋₊
  let H := 2*(Y:ℝ)^5/(5*X^4)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  calc
    _ ≤ (T.card:ℝ)*(⌊H⌋₊:ℝ) := by
      have hw : highCount X ≤ T.card*⌊H⌋₊ := highCount_le_cover hx T ht
      exact_mod_cast hw
    _ ≤ (T.card:ℝ)*H := mul_le_mul_of_nonneg_left (Nat.floor_le hH) (by positivity)
    _ ≤ _ := mul_scale hH hx hK.le hT (F8_cutoff_power hx (Nat.cast_nonneg Y) (Nat.floor_le (by positivity))) (by ring)

end KawadaQuinticMoments
end
end

section
open Finset MeasureTheory
namespace KawadaQuinticMoments
noncomputable section
open scoped Classical

def diffFiber (B : Finset ℕ) (d : ℤ) := (B ×ˢ B).filter (fun p => fifthDifference p=d)
def nearPairs (B : Finset ℕ) (H : ℕ) := (B ×ˢ B).filter (fun p => |(p.1:ℤ)-p.2| ≤ H)

/-- Separate the two fifth differences in the four-variable Fourier coefficient. -/
theorem tailCount_eq_convolution (B : Finset ℕ) (d : ℤ) :
    tailCount B d = ∑ p ∈ B ×ˢ B, (diffFiber B (d-fifthDifference p)).card := by
  let S := ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun w => fifthDifference w.1 + fifthDifference w.2 = d)
  have h : tailCount B d = S.card := by
    unfold tailCount
    refine card_bij (fun u _ => ((u 2,u 0),(u 3,u 1))) ?_ ?_ ?_
    · intro u hu
      obtain ⟨hu,hs⟩ := mem_filter.mp hu
      have hu' := Fintype.mem_piFinset.mp hu
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hu' 2,hu' 0⟩,
        mem_product.mpr ⟨hu' 3,hu' 1⟩⟩,?_⟩
      rw [Fin.sum_univ_four] at hs
      change (u 0:ℤ)^5+(u 1:ℤ)^5+(-(u 2:ℤ)^5)+(-(u 3:ℤ)^5) = -d at hs
      change ((u 2:ℤ)^5-(u 0:ℤ)^5)+((u 3:ℤ)^5-(u 1:ℤ)^5)=d
      omega
    · intro u hu v hv he
      simp only [Prod.mk.injEq] at he
      funext i
      fin_cases i <;> simpa using! show _ from by tauto
    · intro w hw
      obtain ⟨hw,hg⟩ := mem_filter.mp hw
      obtain ⟨ha,hb⟩ := mem_product.mp hw
      obtain ⟨ha,ha'⟩ := mem_product.mp ha
      obtain ⟨hb,hb'⟩ := mem_product.mp hb
      let u : Fin 4 → ℕ := ![w.1.2,w.2.2,w.1.1,w.2.1]
      refine ⟨u,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_),?_⟩,?_⟩
      · fin_cases i <;> assumption
      · rw [Fin.sum_univ_four]
        change (w.1.2:ℤ)^5+(w.2.2:ℤ)^5+(-(w.1.1:ℤ)^5)+(-(w.2.1:ℤ)^5) = -d
        change ((w.1.1:ℤ)^5-(w.1.2:ℤ)^5)+((w.2.1:ℤ)^5-(w.2.2:ℤ)^5)=d at hg
        omega
      · rfl
  rw [h]
  simp only [S,diffFiber,card_eq_sum_ones,sum_filter,sum_product]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp only [eq_sub_iff_add_eq']

private theorem diff_swap (p : ℕ × ℕ) : fifthDifference p.swap = -fifthDifference p := by simp [fifthDifference]

private theorem fiber_neg (B : Finset ℕ) (d : ℤ) : (diffFiber B (-d)).card = (diffFiber B d).card := by
  apply card_bij (fun p _ => p.swap)
  · intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h₂,h₁⟩,by simp [diff_swap,hd]⟩
  · intro p hp q hq he
    exact Prod.swap_injective he
  · intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    exact ⟨p.swap,mem_filter.mpr ⟨mem_product.mpr ⟨h₂,h₁⟩,by simp [diff_swap,hd]⟩,rfl⟩

private theorem diff_pos_iff (p : ℕ × ℕ) : 0 < fifthDifference p ↔ p.2 < p.1 := by
  rw [fifthDifference, sub_pos]
  exact_mod_cast (Nat.pow_lt_pow_iff_left (by decide : 5 ≠ 0))

private theorem fiber_zero (B : Finset ℕ) : (diffFiber B 0).card = B.card := by
  have hz (p : ℕ × ℕ) : fifthDifference p = 0 ↔ p.1=p.2 := by
    rw [fifthDifference,sub_eq_zero]
    exact_mod_cast (Nat.pow_left_inj (by decide : 5 ≠ 0))
  simpa only [diffFiber,hz] using KawadaQuinticExceptions.diagonal_card B

/-- Each nonzero signed fifth-difference fiber has the divisor bound, uniformly
over all subsets of the short range. -/
theorem signed_fiber_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℕ) (B : Finset ℕ), B ⊆ Icc 1 Y → ∀ d : ℤ, d ≠ 0 →
      ((diffFiber B d).card:ℝ) ≤ C*((Y^5:ℕ):ℝ)^ε := by
  obtain ⟨C,hC,hcap⟩ := positive_difference_fiber_bound hε
  refine ⟨C,hC,?_⟩
  intro Y B hB
  have hpos (d : ℤ) (hd : 0 < d) : ((diffFiber B d).card:ℝ) ≤ C*((Y^5:ℕ):ℝ)^ε := by
    let F := diffFiber B d
    by_cases hn : F.Nonempty
    · obtain ⟨p,hp⟩ := hn
      have hF (q : ℕ × ℕ) (hq : q ∈ F) : q.2 < q.1 ∧ KawadaQuinticExceptions.difference q ≤ Y^5 := by
        obtain ⟨hq,he⟩ := mem_filter.mp hq
        refine ⟨(diff_pos_iff q).mp (he ▸ hd),?_⟩
        exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (mem_Icc.mp (hB (mem_product.mp hq).1)).2 _)
      have h := hcap F (Y^5) hF d (mem_image.mpr ⟨p,hp,(mem_filter.mp hp).2⟩)
      have heq : F.filter (fun q => fifthDifference q=d) = F :=
        filter_eq_self.mpr fun _ hq => (mem_filter.mp hq).2
      rwa [heq] at h
    · change (F.card:ℝ) ≤ _
      rw [not_nonempty_iff_eq_empty.mp hn]
      simp only [card_empty,Nat.cast_zero]
      positivity
  intro d hd
  rcases lt_or_gt_of_ne hd with h | h
  · rw [← fiber_neg]
    exact hpos _ (neg_pos.mpr h)
  · exact hpos _ h

theorem nearPairs_card (B : Finset ℕ) (H : ℕ) :
    (nearPairs B H).card ≤ B.card*(2*H+1) := by
  let I := Icc (-(H:ℤ)) (H:ℤ)
  have hi : I.card=2*H+1 := by
    simp only [I,Int.card_Icc,sub_neg_eq_add]
    omega
  rw [← hi,← card_product]
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => (p.2,(p.1:ℤ)-p.2))
  · intro p hp
    obtain ⟨hp,hH⟩ := mem_filter.mp hp
    exact mem_product.mpr ⟨(mem_product.mp hp).2,mem_Icc.mpr (abs_le.mp hH)⟩
  · intro p hp q hq he
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    exact Prod.ext (by omega) ha

/-- Multiplicity contributed by quadruples with their first short-range
difference of step at most H. The exceptional zero residual has its own
diagonal term. -/
def nearMultiplicity (B : Finset ℕ) (H : ℕ) (d : ℤ) : ℕ :=
  ∑ p ∈ nearPairs B H, (diffFiber B (d-fifthDifference p)).card

theorem nearMultiplicity_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y H : ℕ) (B : Finset ℕ), B ⊆ Icc 1 Y → ∀ d : ℤ, d ≠ 0 →
      (nearMultiplicity B H d:ℝ) ≤ (B.card*(2*(H:ℝ)+2))*(C*((Y^5:ℕ):ℝ)^ε) := by
  obtain ⟨C,hC,hm⟩ := signed_fiber_bound hε
  refine ⟨C,hC,?_⟩
  intro Y H B hB d hd
  let M := C*((Y^5:ℕ):ℝ)^ε
  let E := nearPairs B H
  let Z := E.filter (fun p => d=fifthDifference p)
  have hsub : Z ⊆ E := filter_subset _ _
  have hZ : (Z.card:ℝ) ≤ M := by
    have hz : Z ⊆ diffFiber B d := fun p hp => mem_filter.mpr
      ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2.symm⟩
    exact (Nat.cast_le.mpr (card_le_card hz)).trans (hm Y B hB d hd)
  have hzero : (∑ p ∈ Z, ((diffFiber B (d-fifthDifference p)).card:ℝ)) = Z.card*B.card := by
    calc
      _ = ∑ _p ∈ Z, (B.card:ℝ) := sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2,sub_self,fiber_zero]
      _ = _ := by simp
  have hnon : (∑ p ∈ E \ Z, ((diffFiber B (d-fifthDifference p)).card:ℝ)) ≤ E.card*M := by
    calc
      _ ≤ ∑ _p ∈ E \ Z, M := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
        exact hm Y B hB _ (fun he => hn (mem_filter.mpr ⟨hp,sub_eq_zero.mp he⟩))
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by dsimp [M]; positivity)
  unfold nearMultiplicity
  rw [Nat.cast_sum]
  change (∑ p ∈ E, _) ≤ _
  rw [← sum_sdiff hsub,hzero]
  have he : (E.card:ℝ) ≤ B.card*(2*(H:ℝ)+1) := by exact_mod_cast nearPairs_card B H
  have hM : 0 ≤ M := by dsimp [M]; positivity
  change _ ≤ (B.card*(2*(H:ℝ)+2))*M
  linarith only [hnon,mul_le_mul_of_nonneg_right he hM,mul_le_mul_of_nonneg_right hZ (Nat.cast_nonneg B.card)]

private def multiplicity (P Q : Finset (ℕ × ℕ)) (d : ℤ) :=
  ∑ p ∈ P, (Q.filter (fun q => fifthDifference q = d-fifthDifference p)).card

private theorem multiplicity_comm (P Q : Finset (ℕ × ℕ)) (d : ℤ) :
    multiplicity P Q d = multiplicity Q P d := by
  simp only [multiplicity,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro p _
  simp only [eq_sub_iff_add_eq',add_comm (fifthDifference p) (fifthDifference q)]

def farMultiplicity (B : Finset ℕ) (H : ℕ) (d : ℤ) : ℕ :=
  multiplicity ((B ×ˢ B) \ nearPairs B H) ((B ×ˢ B) \ nearPairs B H) d

/-- The near contribution from either of the two short-range pairs is
bounded by twice the same one-pair count. -/
theorem tailCount_le_far_add_near (B : Finset ℕ) (H : ℕ) (d : ℤ) :
    tailCount B d ≤ farMultiplicity B H d + 2*nearMultiplicity B H d := by
  let P := B ×ˢ B
  let N := nearPairs B H
  let F := P \ N
  have hn : N ⊆ P := filter_subset _ _
  have hs (Q : Finset (ℕ × ℕ)) : multiplicity F Q d + multiplicity N Q d = multiplicity P Q d :=
    sum_sdiff hn
  have hm : multiplicity N F d ≤ multiplicity N P d := by
    apply sum_le_sum
    intro p _
    exact card_le_card (filter_subset_filter _ sdiff_subset)
  rw [tailCount_eq_convolution]
  change multiplicity P P d ≤ multiplicity F F d + 2*multiplicity N P d
  rw [← hs P,multiplicity_comm F P,← hs F]
  omega

private theorem scaled {x y X a b C D z : ℝ} (hy : 0 ≤ y) (hX : 0 < X) (hC : 0 ≤ C)
    (h : x ≤ C*X^a) (h' : y ≤ D*X^b) (hz : z=a+b) :
    x*y ≤ C*D*X^z := by
  rw [hz,Real.rpow_add hX,mul_mul_mul_comm]
  exact mul_le_mul h h' hy (mul_nonneg hC (Real.rpow_nonneg hX.le _))

/-- Uniform sharp total for all positive outer shifts when one fixed tail
pair has gap at most X^(4/9). This uses the actual scales from (6.3). -/
theorem F8_near_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      (∑ p ∈ paperShifts X, (nearMultiplicity (paperInner X) ⌊X^(4/9:ℝ)⌋₊ (fifthDifference p):ℝ))
        ≤ C*X^(25/9+ε) := by
  let δ := ε/5
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,hm⟩ := nearMultiplicity_bound hδ
  refine ⟨(2*(64/5))*(2*4*(C*32^δ)),by positivity,?_⟩
  intro X hX
  have hx : 0 < X := lt_of_lt_of_le zero_lt_one hX
  let A := paperOuter X
  let B := paperInner X
  let Y := ⌊2*X^(8/9:ℝ)⌋₊
  let H := 2*(Y:ℝ)^5/(5*X^4)
  let Z := ⌊X^(4/9:ℝ)⌋₊
  let E := paperShifts X
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hY : (Y:ℝ) ≤ 2*X^(8/9:ℝ) := Nat.floor_le (by positivity)
  have hZ : (Z:ℝ) ≤ X^(4/9:ℝ) := Nat.floor_le (by positivity)
  have hA : (A.card:ℝ) ≤ 2*X^(1:ℝ) := by
    simp only [A,paperOuter,Nat.card_Ioc,Real.rpow_one]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  have hB : B ⊆ Icc 1 Y := by
    intro y hy
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hy
    exact mem_Icc.mpr ⟨by omega,hu⟩
  have hBc : (B.card:ℝ) ≤ 2*X^(8/9:ℝ) := by
    apply le_trans _ hY
    exact_mod_cast (show B.card ≤ Y by dsimp [B,paperInner,Y]; rw [Nat.card_Ioc]; omega)
  have hEc : (E.card:ℝ) ≤ (2*(64/5))*X^(13/9:ℝ) := by
    have hcard : (E.card:ℝ) ≤ A.card*H := calc
      _ ≤ (A.card:ℝ)*(⌊H⌋₊:ℝ) := by exact_mod_cast posShifts_card A H
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le hH) (by positivity)
    exact hcard.trans (scaled hH hx (by norm_num) hA (F8_cutoff_power hx (Nat.cast_nonneg Y) hY) (by norm_num))
  have hZ' : 2*(Z:ℝ)+2 ≤ 4*X^(4/9:ℝ) := by
    linarith only [hZ,Real.one_le_rpow hX (by norm_num : (0:ℝ) ≤ 4/9)]
  have hD : C*((Y^5:ℕ):ℝ)^δ ≤ (C*32^δ)*X^ε := by
    have hY₅ : ((Y^5:ℕ):ℝ) ≤ 32*X^(40/9:ℝ) := by
      rw [Nat.cast_pow]
      calc _ ≤ (2*X^(8/9:ℝ))^5 := pow_le_pow_left₀ (by positivity) hY 5
           _ = _ := by rw [mul_pow,← Real.rpow_mul_natCast hx.le]; norm_num
    calc
      _ ≤ C*(32*X^(40/9:ℝ))^δ := by gcongr
      _ = (C*32^δ)*X^((40/9)*δ) := by rw [Real.mul_rpow (by norm_num : 0 ≤ (32:ℝ)) (by positivity),← Real.rpow_mul hx.le,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by dsimp [δ]; linarith)) (by positivity)
  have hpt := scaled (by positivity : 0 ≤ C*((Y^5:ℕ):ℝ)^δ) hx (by norm_num)
    (scaled (by positivity) hx (by norm_num) hBc hZ' (z := 4/3) (by norm_num)) hD
    (z := 4/3+ε) rfl
  have hf (p : ℕ × ℕ) (hp : p ∈ E) :
      (nearMultiplicity B Z (fifthDifference p):ℝ) ≤ (2*4*(C*32^δ))*X^(4/3+ε) :=
    (hm Y Z B hB _ ((diff_pos_iff p).mpr (mem_filter.mp hp).2.1).ne').trans hpt
  calc
    _ ≤ ∑ _p ∈ E, (2*4*(C*32^δ))*X^(4/3+ε) := sum_le_sum hf
    _ = E.card*((2*4*(C*32^δ))*X^(4/3+ε)) := by simp
    _ ≤ _ := scaled (by positivity) hx (by norm_num) hEc (le_rfl) (by ring)

/-- Positive outer shifts contributing to the high multiplicity remainder. -/
def hardPairs (X : ℝ) := (paperShifts X).filter (fun p => X^(4/3:ℝ) < (tailCount (paperInner X) (fifthDifference p):ℝ))

/-- The residual counts only the outer frequencies with more than X^(4/3)
representations, and for those only solutions whose two inner steps both exceed X^(4/9). -/
def hardSolutions (X : ℝ) : ℕ :=
  ∑ p ∈ hardPairs X, farMultiplicity (paperInner X) ⌊X^(4/9:ℝ)⌋₊ (fifthDifference p)

theorem F8_hard_solutions {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      moment (fun α => fifth (paperOuter X) α*(fifth (paperInner X) α)^2) ≤
        C*X^(25/9+ε) + 2*(hardSolutions X:ℝ) := by
  obtain ⟨C,hC,hN⟩ := F8_near_tail hε
  obtain ⟨U,hU,h4⟩ := f9_fourth_moment hε
  let V := 2*(U*2^(2+ε))
  let W := 2*(64/5:ℝ)
  refine ⟨V+2*W+4*C,by dsimp [V,W]; positivity,?_⟩
  intro X hX
  have hx : 0 < X := lt_of_lt_of_le zero_lt_one hX
  let A := paperOuter X
  let B := paperInner X
  let Y := ⌊2*X^(8/9:ℝ)⌋₊
  let H := 2*(Y:ℝ)^5/(5*X^4)
  let Z := ⌊X^(4/9:ℝ)⌋₊
  let E := paperShifts X
  let S := hardPairs X
  have hS : S ⊆ E := filter_subset _ _
  have hB : B ⊆ Icc 1 Y := by
    intro y hy
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hy
    exact mem_Icc.mpr ⟨by omega,hu⟩
  have hA (x : ℕ) (ha : x ∈ A) : X ≤ (x:ℝ) := (Nat.lt_of_floor_lt (mem_Ioc.mp ha).1).le
  have hAc : (A.card:ℝ) ≤ 2*X^(1:ℝ) := by
    simp only [A,paperOuter,Nat.card_Ioc,Real.rpow_one]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  have hY : (Y:ℝ) ≤ 2*X^(8/9:ℝ) := Nat.floor_le (by positivity)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hE : (E.card:ℝ) ≤ W*X^(13/9:ℝ) := by
    have ht : (E.card:ℝ) ≤ A.card*H := calc
      _ ≤ (A.card:ℝ)*(⌊H⌋₊:ℝ) := by exact_mod_cast posShifts_card A H
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le hH) (by positivity)
    exact ht.trans (scaled hH hx (by norm_num) hAc (F8_cutoff_power hx (Nat.cast_nonneg Y) hY) (by norm_num))
  have hy₀ : (Y:ℝ)^(2+ε) ≤ 2^(2+ε)*X^((8/9)*(2+ε)) := by
    rw [Real.rpow_mul hx.le,← Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (by positivity)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hY (by positivity)
  have hdiag : (A.card:ℝ)*(∫ α in (0:ℝ)..1, ‖fifth B α‖^4) ≤ V*X^(25/9+ε) := by
    have ht : U*(Y:ℝ)^(2+ε) ≤ (U*2^(2+ε))*X^((8/9)*(2+ε)) :=
      (mul_le_mul_of_nonneg_left hy₀ hU.le).trans_eq (by ring)
    have hs := scaled (show 0 ≤ U*(Y:ℝ)^(2+ε) by positivity) hx (by norm_num) hAc ht (z := 25/9+(8/9)*ε) (by ring)
    exact (mul_le_mul_of_nonneg_left (h4 Y B hB) (Nat.cast_nonneg A.card)).trans
      (hs.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by positivity)))
  have hlow : (∑ p ∈ E \ S, (tailCount B (fifthDifference p):ℝ)) ≤ W*X^(25/9+ε) := by
    have hm := scaled (Real.rpow_nonneg hx.le (4/3:ℝ)) hx (show 0 ≤ W by norm_num [W]) hE
      (show X^(4/3:ℝ) ≤ 1*X^(4/3:ℝ) by simp) (z := 25/9) (by norm_num)
    rw [mul_one] at hm
    calc _ ≤ ∑ _p ∈ E \ S, X^(4/3:ℝ) := by
           apply sum_le_sum
           intro p hp
           obtain ⟨he,hn⟩ := mem_sdiff.mp hp
           exact le_of_not_gt (fun h => hn (mem_filter.mpr ⟨he,h⟩))
         _ ≤ E.card*X^(4/3:ℝ) := by
           simp only [sum_const,nsmul_eq_mul]
           exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity)
         _ ≤ _ := hm.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by norm_num [W]))
  have hnear := hN X hX
  have hsubnear : (∑ p ∈ S, (nearMultiplicity B Z (fifthDifference p):ℝ)) ≤
      ∑ p ∈ E, (nearMultiplicity B Z (fifthDifference p):ℝ) :=
    sum_le_sum_of_subset_of_nonneg hS (fun p _ _ => Nat.cast_nonneg _)
  have hhigh : (∑ p ∈ S, (tailCount B (fifthDifference p):ℝ)) ≤ (hardSolutions X:ℝ) +
      2*(∑ p ∈ E, (nearMultiplicity B Z (fifthDifference p):ℝ)) := by
    calc _ ≤ ∑ p ∈ S, ((farMultiplicity B Z (fifthDifference p):ℝ) + 2*(nearMultiplicity B Z (fifthDifference p):ℝ)) := by
           apply sum_le_sum
           intro p _
           exact_mod_cast tailCount_le_far_add_near B Z (fifthDifference p)
         _ = (hardSolutions X:ℝ) + 2*(∑ p ∈ S, (nearMultiplicity B Z (fifthDifference p):ℝ)) := by
           rw [sum_add_distrib,← mul_sum,hardSolutions,Nat.cast_sum]
         _ ≤ _ := by linarith only [hsubnear]
  rw [F8_short_shifts hx hA hB,signed_shift_sum,Complex.re_sum]
  simp only [pairCoefficient_eq_tailCount,Complex.natCast_re]
  change _ + 2*(∑ p ∈ E, (tailCount B (fifthDifference p):ℝ)) ≤ _
  rw [← sum_sdiff hS]
  change (∑ p ∈ E, (nearMultiplicity B Z (fifthDifference p):ℝ)) ≤ _ at hnear
  linarith only [hdiag,hlow,hhigh,hnear]

theorem farMultiplicity_le (B : Finset ℕ) (H : ℕ) (d : ℤ) :
    farMultiplicity B H d ≤ tailCount B d := by
  rw [tailCount_eq_convolution]
  let P := B ×ˢ B
  let F := P \ nearPairs B H
  calc
    _ ≤ ∑ p ∈ F, (diffFiber B (d-fifthDifference p)).card := by
      apply sum_le_sum
      intro p _
      exact card_le_card (filter_subset_filter _ sdiff_subset)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)

theorem hardSolutions_le_half_moment {X : ℝ} (hX : 1 ≤ X) :
    2*(hardSolutions X:ℝ) ≤
      moment (fun α => fifth (paperOuter X) α*(fifth (paperInner X) α)^2) := by
  have hx : 0 < X := lt_of_lt_of_le zero_lt_one hX
  let Y := ⌊2*X^(8/9:ℝ)⌋₊
  have hB : paperInner X ⊆ Icc 1 Y := by
    intro y hy
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hy
    exact mem_Icc.mpr ⟨by omega,hu⟩
  have hA (x : ℕ) (ha : x ∈ paperOuter X) : X ≤ (x:ℝ) := (Nat.lt_of_floor_lt (mem_Ioc.mp ha).1).le
  have hcard : hardSolutions X ≤ ∑ p ∈ paperShifts X, tailCount (paperInner X) (fifthDifference p) := calc
    _ ≤ ∑ p ∈ hardPairs X, tailCount (paperInner X) (fifthDifference p) :=
      sum_le_sum (fun p _ => farMultiplicity_le _ _ _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  rw [F8_short_shifts hx hA hB,signed_shift_sum,Complex.re_sum]
  simp only [pairCoefficient_eq_tailCount,Complex.natCast_re]
  change _ ≤ _ + 2*(∑ p ∈ paperShifts X, (tailCount (paperInner X) (fifthDifference p):ℝ))
  have hz : 0 ≤ ∫ α in (0:ℝ)..1, ‖fifth (paperInner X) α‖^4 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun α _ => pow_nonneg (norm_nonneg _) _)
  have h : (hardSolutions X:ℝ) ≤ ((∑ p ∈ paperShifts X, tailCount (paperInner X) (fifthDifference p):ℕ):ℝ) := Nat.cast_le.mpr hcard
  rw [Nat.cast_sum] at h
  linarith only [h,mul_nonneg (Nat.cast_nonneg (paperOuter X).card) hz]

/-- At fixed ε the lemma's sharp base estimate is equivalent to the same
bound for the explicit integer residual with two large inner steps. -/
theorem F8_sharp_iff_hard_solutions {ε : ℝ} (hε : 0 < ε) :
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      moment (fun α => fifth (paperOuter X) α*(fifth (paperInner X) α)^2) ≤ C*X^(25/9+ε)) ↔
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → (hardSolutions X:ℝ) ≤ C*X^(25/9+ε)) := by
  constructor
  · rintro ⟨C,hC,hm⟩
    refine ⟨C/2,by positivity,?_⟩
    intro X hX
    linarith only [(hardSolutions_le_half_moment hX).trans (hm X hX)]
  · rintro ⟨C,hC,hh⟩
    obtain ⟨D,hD,hm⟩ := F8_hard_solutions hε
    refine ⟨D+2*C,by positivity,?_⟩
    intro X hX
    linarith only [hm X hX,hh X hX]

end
end KawadaQuinticMoments
end

section
open Finset
open AnalyticNumberTheory.ExponentialSums (card_divisors_le_rpow)
noncomputable section
namespace KawadaQuinticMoments
open scoped Classical

def fifthPairSum (p : ℕ × ℕ) : ℕ := p.1^5+p.2^5

def sumFiber (B : Finset ℕ) (d : ℤ) :=
  (B ×ˢ B).filter (fun p => (fifthPairSum p : ℤ)=d)

private theorem pair_sum_unique {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (_hc : 0 < c) (_hd : 0 < d) (hs : a+b=c+d)
    (he : a^5+b^5=c^5+d^5) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  let s := a+b
  have h₁ : a^5+b^5 = s^5-5*(a*b)*s^3+5*(a*b)^2*s := by dsimp [s]; ring
  have h₂ : c^5+d^5 = s^5-5*(c*d)*s^3+5*(c*d)^2*s := by dsimp [s]; rw [hs]; ring
  have hid : 5*s*(a*b-c*d)*(a*b+c*d-s^2) = 0 := by nlinarith only [h₁,h₂,he]
  have hspos : 0 < s := add_pos ha hb
  have hcd : 4*(c*d) ≤ s^2 := by dsimp [s]; rw [hs]; nlinarith only [sq_nonneg (c-d)]
  have hab : 4*(a*b) ≤ s^2 := by dsimp [s]; nlinarith only [sq_nonneg (a-b)]
  have hneq : a*b+c*d-s^2 ≠ 0 := by nlinarith only [hcd,hab,sq_pos_of_pos hspos]
  have hp := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hid).resolve_right hneq)).resolve_left (by positivity))
  have hlin : (a-c)*(a-d)=0 := by nlinarith only [hp,congrArg (fun z : ℝ => a*z) hs]
  rcases mul_eq_zero.mp hlin with h|h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

/-- An ordered representation of t as the sum of two positive fifth powers is
determined by the divisor a+b of t and by which summand is larger. -/
theorem fifth_sum_fiber_le {B : Finset ℕ} (hB : ∀ n ∈ B, 0<n) {t : ℕ} (ht : 0<t) :
    (sumFiber B t).card ≤ 2*t.divisors.card := by
  let f := fun z : ℕ × ℕ => (decide (z.1≤z.2), z.1+z.2)
  have key (p : ℕ × ℕ) (hp : p ∈ sumFiber B (t:ℤ)) :
      0<p.1 ∧ 0<p.2 ∧ fifthPairSum p=t := by
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    exact ⟨hB _ (mem_product.mp hp).1,hB _ (mem_product.mp hp).2,by exact_mod_cast he⟩
  calc
    _ ≤ ((univ : Finset Bool) ×ˢ t.divisors).card := by
      apply card_le_card_of_injOn f
      · intro p hp
        obtain ⟨_,_,he⟩ := key _ hp
        refine mem_product.mpr ⟨mem_univ _,Nat.mem_divisors.mpr ⟨?_,ht.ne'⟩⟩
        rw [← he]
        have h := (show Odd 5 by decide).add_dvd_pow_add_pow (p.1:ℤ) (p.2:ℤ)
        exact_mod_cast h
      · intro p hp q hq h
        obtain ⟨ha,hb,he⟩ := key _ hp
        obtain ⟨hc,hd,he'⟩ := key _ hq
        obtain ⟨hb',hs⟩ := Prod.mk.inj h
        have hsum : (p.1:ℝ)^5+p.2^5=(q.1:ℝ)^5+q.2^5 := by exact_mod_cast he.trans he'.symm
        rcases pair_sum_unique (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hc)
            (by exact_mod_cast hd) (by exact_mod_cast hs) hsum with H|H
        · exact Prod.ext (by exact_mod_cast H.1) (by exact_mod_cast H.2)
        · have h₁ : p.1=q.2 := by exact_mod_cast H.1
          have h₂ : p.2=q.1 := by exact_mod_cast H.2
          have hiff : p.1 ≤ p.2 ↔ q.1 ≤ q.2 := by simpa using hb'
          apply Prod.ext <;> omega
    _ = _ := by simp

/-- This bound remains valid for a signed target, including the empty fibers
at nonpositive targets, and is uniform in the choice of support. -/
theorem fifth_sum_fiber_rpow {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (Y : ℕ) (B : Finset ℕ), B ⊆ Icc 1 Y → ∀ d : ℤ,
      ((sumFiber B d).card : ℝ) ≤ C*((Y^5:ℕ):ℝ)^ε := by
  obtain ⟨C,hC,hdiv⟩ := card_divisors_le_rpow hε
  refine ⟨2*C*2^ε,by positivity,?_⟩
  intro Y B hB d
  by_cases h : (sumFiber B d).Nonempty
  · obtain ⟨p,hp⟩ := h
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hp,hq⟩ := mem_product.mp hp
    have ha := mem_Icc.mp (hB hp)
    have hb := mem_Icc.mp (hB hq)
    let t := fifthPairSum p
    have ht : 0<t := by
      dsimp [t,fifthPairSum]
      exact Nat.add_pos_left (pow_pos ha.1 5) _
    have hY : t ≤ 2*Y^5 := by
      dsimp [t,fifthPairSum]
      have h₁ := Nat.pow_le_pow_left ha.2 5
      have h₂ := Nat.pow_le_pow_left hb.2 5
      omega
    rw [← he]
    calc
      _ ≤ 2*(t.divisors.card:ℝ) := by
        exact_mod_cast fifth_sum_fiber_le (fun n hn => (mem_Icc.mp (hB hn)).1) ht
      _ ≤ 2*(C*(t:ℝ)^ε) := by gcongr; exact hdiv t ht
      _ ≤ 2*(C*((2:ℝ)*(Y^5:ℕ))^ε) := by gcongr; exact_mod_cast hY
      _ = _ := by rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) (by positivity)]; ring
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp only [card_empty,Nat.cast_zero]
    positivity

/-- Count representations in which the two powers on the same side are close.
Both choices of side are covered by allowing either sign on d. -/
def sameSideNear (B : Finset ℕ) (H : ℕ) (d : ℤ) : ℕ :=
  ∑ p ∈ nearPairs B H, (sumFiber B ((fifthPairSum p:ℤ)-d)).card

theorem sameSideNear_bound {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (Y H : ℕ) (B : Finset ℕ), B ⊆ Icc 1 Y → ∀ d : ℤ,
      (sameSideNear B H d:ℝ) ≤ (B.card*(2*(H:ℝ)+2))*(C*((Y^5:ℕ):ℝ)^ε) := by
  obtain ⟨C,hC,hf⟩ := fifth_sum_fiber_rpow hε
  refine ⟨C,hC,?_⟩
  intro Y H B hB d
  unfold sameSideNear
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _p ∈ nearPairs B H, C*((Y^5:ℕ):ℝ)^ε :=
      sum_le_sum fun p _ => hf Y B hB _
    _ = ((nearPairs B H).card:ℝ)*(C*((Y^5:ℕ):ℝ)^ε) := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h : ((nearPairs B H).card:ℝ) ≤ B.card*(2*(H:ℝ)+1) := by exact_mod_cast nearPairs_card B H
      exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))


/-- Tail pairs whose two entries collide modulo m. -/
def residuePairs (B : Finset ℕ) (m : ℕ) :=
  (B ×ˢ B).filter (fun p => p.1 % m = p.2 % m)

theorem residuePairs_card {B : Finset ℕ} {Y m : ℕ} (hB : B ⊆ Icc 1 Y) :
    (residuePairs B m).card ≤ B.card*(Y/m+1) := by
  calc
    _ ≤ (B ×ˢ range (Y/m+1)).card := by
      apply card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1,p.2/m))
      · intro p hp
        obtain ⟨hp,_⟩ := mem_filter.mp hp
        exact mem_product.mpr ⟨(mem_product.mp hp).1,mem_range.mpr
          (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (hB (mem_product.mp hp).2)).2))⟩
      · intro p hp q hq he
        obtain ⟨ha,hb⟩ := Prod.mk.inj he
        have hmod := (mem_filter.mp hp).2.symm.trans
          ((congrArg (fun n : ℕ => n % m) ha).trans (mem_filter.mp hq).2)
        apply Prod.ext ha
        calc p.2 = p.2 % m + m*(p.2/m) := (Nat.mod_add_div ..).symm
             _ = q.2 % m + m*(q.2/m) := by rw [hmod,hb]
             _ = q.2 := Nat.mod_add_div ..
    _ = _ := by simp

/-- Fix a colliding residue pair on the same side of the quintic equation;
a+b is a divisor of the remaining, fixed positive sum of fifth powers. -/
def sameResidueCount (B : Finset ℕ) (m : ℕ) (d : ℤ) : ℕ :=
  ∑ p ∈ residuePairs B m, (sumFiber B ((fifthPairSum p:ℤ)-d)).card

/-- Fix a colliding pair on opposite sides of the equation. -/
def crossResidueCount (B : Finset ℕ) (m : ℕ) (d : ℤ) : ℕ :=
  ∑ p ∈ residuePairs B m, (diffFiber B (d-fifthDifference p)).card

theorem sameResidue_bound {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (Y m : ℕ) (B : Finset ℕ), B ⊆ Icc 1 Y → ∀ d : ℤ,
      (sameResidueCount B m d:ℝ) ≤ B.card*((Y/m:ℕ)+2:ℝ)*(C*((Y^5:ℕ):ℝ)^ε) := by
  obtain ⟨C,hC,hf⟩ := fifth_sum_fiber_rpow hε
  refine ⟨C,hC,?_⟩
  intro Y m B hB d
  unfold sameResidueCount
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _p ∈ residuePairs B m, C*((Y^5:ℕ):ℝ)^ε := sum_le_sum fun _ _ => hf _ _ hB _
    _ = ((residuePairs B m).card:ℝ)*(C*((Y^5:ℕ):ℝ)^ε) := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h : ((residuePairs B m).card:ℝ) ≤ B.card*((Y/m:ℕ)+1:ℝ) := by exact_mod_cast residuePairs_card (m:=m) hB
      exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

theorem crossResidue_bound {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (Y m : ℕ) (B : Finset ℕ), B ⊆ Icc 1 Y → ∀ d : ℤ, d ≠ 0 →
      (crossResidueCount B m d:ℝ) ≤ B.card*((Y/m:ℕ)+2:ℝ)*(C*((Y^5:ℕ):ℝ)^ε) := by
  obtain ⟨C,hC,hf⟩ := signed_fiber_bound hε
  refine ⟨C,hC,?_⟩
  intro Y m B hB d hd
  let D := C*((Y^5:ℕ):ℝ)^ε
  let E := residuePairs B m
  let Z := E.filter (fun p => d=fifthDifference p)
  have hsub : Z ⊆ E := filter_subset _ _
  have hD : 0≤D := by dsimp [D]; positivity
  have hZ : (Z.card:ℝ) ≤ D := by
    have hs : Z ⊆ diffFiber B d := fun p hp => mem_filter.mpr
      ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2.symm⟩
    exact (Nat.cast_le.mpr (card_le_card hs)).trans (hf _ _ hB _ hd)
  have hfzero : (diffFiber B 0).card = B.card := by
    have he (p : ℕ × ℕ) : fifthDifference p = 0 ↔ p.1=p.2 := by
      rw [fifthDifference,sub_eq_zero]
      exact_mod_cast (Nat.pow_left_inj (by decide : 5 ≠ 0))
    simpa only [diffFiber,he] using KawadaQuinticExceptions.diagonal_card B
  have hzero : (∑ p ∈ Z, ((diffFiber B (d-fifthDifference p)).card:ℝ)) = Z.card*B.card := by
    calc _ = ∑ _ ∈ Z, (B.card:ℝ) := sum_congr rfl fun _ hp => by rw [(mem_filter.mp hp).2,sub_self,hfzero]
         _ = _ := by simp
  have hn : (∑ p ∈ E \ Z, ((diffFiber B (d-fifthDifference p)).card:ℝ)) ≤ E.card*D := by
    calc
      _ ≤ ∑ _p ∈ E \ Z, D := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
        exact hf _ _ hB _ (fun he => hn (mem_filter.mpr ⟨hp,sub_eq_zero.mp he⟩))
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) hD
  unfold crossResidueCount
  rw [Nat.cast_sum]
  change (∑ p ∈ E, _) ≤ _
  rw [← sum_sdiff hsub,hzero]
  have he : (E.card:ℝ) ≤ B.card*((Y/m:ℕ)+1:ℝ) := by exact_mod_cast residuePairs_card (m:=m) hB
  change _ ≤ B.card*((Y/m:ℕ)+2:ℝ)*D
  linarith only [hn,mul_le_mul_of_nonneg_right he hD,mul_le_mul_of_nonneg_right hZ (Nat.cast_nonneg B.card)]

private theorem scale_product {x y X a b C D z : ℝ} (hy : 0 ≤ y) (hX : 0 < X) (hC : 0 ≤ C)
    (h : x ≤ C*X^a) (h' : y ≤ D*X^b) (hz : z=a+b) : x*y ≤ C*D*X^z := by
  rw [hz,Real.rpow_add hX,mul_mul_mul_comm]
  exact mul_le_mul h h' hy (mul_nonneg hC (Real.rpow_nonneg hX.le _))

/-- At the paper's scales, forcing two selected variables in the short block
to coincide modulo m costs no more than the diagonal, uniformly for m ≥ X^(4/9). -/
theorem F8_residue_bound (weight : Finset ℕ → ℕ → ℤ → ℕ)
    (cert : ∀ {δ : ℝ}, 0<δ → ∃ C : ℝ, 0<C ∧ ∀ (Y m : ℕ) (B : Finset ℕ), B ⊆ Icc 1 Y →
      ∀ d : ℤ, d ≠ 0 → (weight B m d:ℝ) ≤ B.card*((Y/m:ℕ)+2:ℝ)*(C*((Y^5:ℕ):ℝ)^δ))
    {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℝ, 1≤ X → ∀ m : ℕ, X^(4/9:ℝ) ≤ m →
      (∑ p ∈ paperShifts X, (weight (paperInner X) m (fifthDifference p):ℝ)) ≤ C*X^(25/9+ε) := by
  let δ := ε/5
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,hm⟩ := cert hδ
  refine ⟨(2*(64/5))*(2*4*(C*32^δ)),by positivity,?_⟩
  intro X hX m hmX
  have hx : 0 < X := lt_of_lt_of_le zero_lt_one hX
  let A := paperOuter X
  let B := paperInner X
  let Y := ⌊2*X^(8/9:ℝ)⌋₊
  let H := 2*(Y:ℝ)^5/(5*X^4)
  let E := paperShifts X
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hY : (Y:ℝ) ≤ 2*X^(8/9:ℝ) := Nat.floor_le (by positivity)
  have hmpos : 0<(m:ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hx _) hmX
  have hZ : ((Y/m:ℕ):ℝ) ≤ 2*X^(4/9:ℝ) := calc
    _ ≤ (Y:ℝ)/(m:ℝ) := Nat.cast_div_le
    _ ≤ _ := by
      rw [div_le_iff₀ hmpos]
      calc (Y:ℝ) ≤ 2*X^(8/9:ℝ) := hY
           _ = 2*X^(4/9:ℝ)*X^(4/9:ℝ) := by rw [mul_assoc,← Real.rpow_add hx]; norm_num
           _ ≤ _ := mul_le_mul_of_nonneg_left hmX (by positivity)
  have hA : (A.card:ℝ) ≤ 2*X^(1:ℝ) := by
    simp only [A,paperOuter,Nat.card_Ioc,Real.rpow_one]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  have hB : B ⊆ Icc 1 Y := by
    intro y hy
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hy
    exact mem_Icc.mpr ⟨by omega,hu⟩
  have hBc : (B.card:ℝ) ≤ 2*X^(8/9:ℝ) := by
    apply le_trans _ hY
    exact_mod_cast (show B.card ≤ Y by dsimp [B,paperInner,Y]; rw [Nat.card_Ioc]; omega)
  have hEc : (E.card:ℝ) ≤ (2*(64/5))*X^(13/9:ℝ) := by
    have hcard : (E.card:ℝ) ≤ A.card*H := calc
      _ ≤ (A.card:ℝ)*(⌊H⌋₊:ℝ) := by exact_mod_cast posShifts_card A H
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le hH) (by positivity)
    exact hcard.trans (scale_product hH hx (by norm_num) hA (F8_cutoff_power hx (Nat.cast_nonneg Y) hY) (by norm_num))
  have hZ' : ((Y/m:ℕ):ℝ)+2 ≤ 4*X^(4/9:ℝ) := by
    linarith only [hZ,Real.one_le_rpow hX (by norm_num : (0:ℝ) ≤ 4/9)]
  have hD : C*((Y^5:ℕ):ℝ)^δ ≤ (C*32^δ)*X^ε := by
    have hY₅ : ((Y^5:ℕ):ℝ) ≤ 32*X^(40/9:ℝ) := by
      rw [Nat.cast_pow]
      calc _ ≤ (2*X^(8/9:ℝ))^5 := pow_le_pow_left₀ (by positivity) hY 5
           _ = _ := by rw [mul_pow,← Real.rpow_mul_natCast hx.le]; norm_num
    calc
      _ ≤ C*(32*X^(40/9:ℝ))^δ := by gcongr
      _ = (C*32^δ)*X^((40/9)*δ) := by rw [Real.mul_rpow (by norm_num : 0 ≤ (32:ℝ)) (by positivity),← Real.rpow_mul hx.le,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by dsimp [δ]; linarith)) (by positivity)
  have hpt := scale_product (by positivity : 0 ≤ C*((Y^5:ℕ):ℝ)^δ) hx (by norm_num)
    (scale_product (by positivity) hx (by norm_num) hBc hZ' (z := 4/3) (by norm_num)) hD
    (z := 4/3+ε) rfl
  have hf (p : ℕ × ℕ) (hp : p ∈ E) :
      (weight B m (fifthDifference p):ℝ) ≤ (2*4*(C*32^δ))*X^(4/3+ε) :=
    (hm Y m B hB _ (by
      have h := (mem_filter.mp hp).2.1
      change (p.1:ℤ)^5-p.2^5 ≠ 0
      exact sub_ne_zero.mpr (by exact_mod_cast (Nat.pow_lt_pow_left h (by decide : 5 ≠ 0)).ne'))).trans hpt
  calc
    _ ≤ ∑ _p ∈ E, (2*4*(C*32^δ))*X^(4/3+ε) := sum_le_sum hf
    _ = E.card*((2*4*(C*32^δ))*X^(4/3+ε)) := by simp
    _ ≤ _ := scale_product (by positivity) hx (by norm_num) hEc (le_rfl) (by ring)

def tailSolutions (B : Finset ℕ) (d : ℤ) :=
  (Fintype.piFinset (fun _ : Fin 4 => B)).filter
    (fun u => (u 0:ℤ)^5+(u 1:ℤ)^5-(u 2:ℤ)^5-(u 3:ℤ)^5=d)

def congruenceSingular (B : Finset ℕ) (m : ℕ) (d : ℤ) :=
  (tailSolutions B d).filter (fun u => ¬ Function.Injective (fun i => u i % m))

private def collides (i j : Fin 4) (m : ℕ) (u : Fin 4 → ℕ) := u i % m = u j % m

private theorem count_collision {B : Finset ℕ} {m : ℕ} {d : ℤ}
    (i j k l : Fin 4) (hcover : ∀ a : Fin 4, a=i ∨ a=j ∨ a=k ∨ a=l)
    (F : (ℕ × ℕ) → Finset (ℕ × ℕ))
    (hf : ∀ u ∈ tailSolutions B d, (u k,u l) ∈ F (u i,u j)) :
    ((tailSolutions B d).filter (collides i j m)).card ≤
      ∑ p ∈ residuePairs B m, (F p).card := by
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun u : Fin 4 → ℕ => (⟨(u i,u j),(u k,u l)⟩ : Σ _ : ℕ × ℕ, ℕ × ℕ))
  · intro u hu
    obtain ⟨hs,hc⟩ := mem_filter.mp hu
    have hb := Fintype.mem_piFinset.mp (mem_filter.mp hs).1
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hb i,hb j⟩,hc⟩,hf _ hs⟩
  · intro u _ v _ he
    have hab := congrArg Sigma.fst he
    have hcd := congrArg (fun z : Σ _ : ℕ × ℕ, ℕ × ℕ => z.2) he
    obtain ⟨hi,hj⟩ := Prod.mk.inj hab
    obtain ⟨hk,hl⟩ := Prod.mk.inj hcd
    funext a
    rcases hcover a with h|h|h|h <;> subst a <;> assumption

private def leftIndex : Fin 6 → Fin 4 := ![0,2,0,0,1,1]
private def rightIndex : Fin 6 → Fin 4 := ![1,3,2,3,2,3]

/-- The six possible collisions among the four short entries separate into
two same-side choices and four cross-side choices. -/
theorem congruenceSingular_le (B : Finset ℕ) (m : ℕ) (d : ℤ) :
    (congruenceSingular B m d).card ≤ sameResidueCount B m d + sameResidueCount B m (-d) +
      4*crossResidueCount B m d := by
  let S := tailSolutions B d
  let E := fun a : Fin 6 => S.filter (collides (leftIndex a) (rightIndex a) m)
  let T : Fin 6 → ℕ := ![sameResidueCount B m d,sameResidueCount B m (-d),
    crossResidueCount B m d,crossResidueCount B m d,crossResidueCount B m d,crossResidueCount B m d]
  have hsub : congruenceSingular B m d ⊆ univ.biUnion E := by
    intro u hu
    obtain ⟨hs,hn⟩ := mem_filter.mp hu
    by_contra h
    apply hn
    have ha (i : Fin 6) : u (leftIndex i) % m ≠ u (rightIndex i) % m :=
      fun he => h (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hs,he⟩⟩)
    have h₀ := ha 0
    have h₁ := ha 1
    have h₂ := ha 2
    have h₃ := ha 3
    have h₄ := ha 4
    have h₅ := ha 5
    change u 0 % m ≠ u 1 % m at h₀
    change u 2 % m ≠ u 3 % m at h₁
    change u 0 % m ≠ u 2 % m at h₂
    change u 0 % m ≠ u 3 % m at h₃
    change u 1 % m ≠ u 2 % m at h₄
    change u 1 % m ≠ u 3 % m at h₅
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by solve_by_elim [Ne.symm])
  have hbound (i : Fin 6) : (E i).card ≤ T i := by
    fin_cases i <;> first
      | apply count_collision 0 1 2 3 (by decide) (fun p => sumFiber B ((fifthPairSum p:ℤ)-d))
      | apply count_collision 2 3 0 1 (by decide) (fun p => sumFiber B ((fifthPairSum p:ℤ)-(-d)))
      | apply count_collision 0 2 1 3 (by decide) (fun p => diffFiber B (d-fifthDifference p))
      | apply count_collision 0 3 1 2 (by decide) (fun p => diffFiber B (d-fifthDifference p))
      | apply count_collision 1 2 0 3 (by decide) (fun p => diffFiber B (d-fifthDifference p))
      | apply count_collision 1 3 0 2 (by decide) (fun p => diffFiber B (d-fifthDifference p))
    all_goals
      intro u hu
      obtain ⟨hu,he⟩ := mem_filter.mp hu
      have hB := Fintype.mem_piFinset.mp hu
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hB _,hB _⟩,?_⟩
      dsimp only [fifthPairSum,fifthDifference]
      try push_cast
      change (u 0:ℤ)^5+(u 1:ℤ)^5-(u 2:ℤ)^5-(u 3:ℤ)^5=d at he
      linarith only [he]
  calc
    _ ≤ (univ.biUnion E).card := card_le_card hsub
    _ ≤ ∑ i : Fin 6, (E i).card := card_biUnion_le
    _ ≤ ∑ i : Fin 6, T i := sum_le_sum fun i _ => hbound i
    _ = _ := by simp [T,Fin.sum_univ_succ]; omega

theorem F8_singular_residues {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℝ, 1≤X → ∀ m : ℕ, X^(4/9:ℝ) ≤ m →
      (∑ p ∈ paperShifts X, ((congruenceSingular (paperInner X) m (fifthDifference p)).card:ℝ)) ≤
        C*X^(25/9+ε) := by
  apply F8_residue_bound (fun B m d => (congruenceSingular B m d).card) _ hε
  intro δ hδ
  obtain ⟨C,hC,hs⟩ := sameResidue_bound hδ
  obtain ⟨K,hK,hc⟩ := crossResidue_bound hδ
  refine ⟨2*C+4*K,by positivity,?_⟩
  intro Y m B hB d hd
  have h := congruenceSingular_le B m d
  have h' : ((congruenceSingular B m d).card:ℝ) ≤
      (sameResidueCount B m d:ℝ)+sameResidueCount B m (-d)+4*(crossResidueCount B m d:ℝ) := by
    exact_mod_cast h
  linarith only [h',hs Y m B hB d,hs Y m B hB (-d),hc Y m B hB d hd]


/-- In odd characteristic the first two moment congruences for two positive
and two negative entries identify their unordered pairs modulo p. -/
theorem collision_of_two_moments {p : ℕ} (hp : p.Prime) (hodd : 2<p)
    (u : Fin 4 → ℕ)
    (h₁ : (u 0:ZMod p)+u 1=(u 2:ZMod p)+u 3)
    (h₂ : (u 0:ZMod p)^2+(u 1:ZMod p)^2=(u 2:ZMod p)^2+(u 3:ZMod p)^2) :
    ¬ Function.Injective (fun i => u i % p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have htwo : (2:ZMod p) ≠ 0 := by
    have h := (ZMod.natCast_eq_zero_iff (2:ℕ) p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hodd)
    simpa using h
  have hx : (2:ZMod p)*((u 0:ZMod p)*(u 1:ZMod p)-(u 2:ZMod p)*(u 3:ZMod p))=0 := by
    linear_combination (congrArg (fun z : ZMod p => z^2) h₁) - h₂
  have hprod := (mul_eq_zero.mp hx).resolve_left htwo
  have hfac : ((u 0:ZMod p)-u 2)*((u 0:ZMod p)-u 3)=0 := by
    linear_combination (u 0:ZMod p)*h₁ - hprod
  intro hinj
  rcases mul_eq_zero.mp hfac with a|a
  · exact (by decide : (0:Fin 4)≠2) (hinj ((ZMod.natCast_eq_natCast_iff' _ _ _).mp (sub_eq_zero.mp a)))
  · exact (by decide : (0:Fin 4)≠3) (hinj ((ZMod.natCast_eq_natCast_iff' _ _ _).mp (sub_eq_zero.mp a)))

theorem tailCount_eq_solutions (B : Finset ℕ) (d : ℤ) :
    tailCount B d = (tailSolutions B d).card := by
  let flip := fun u : Fin 4 → ℕ => (![u 2,u 3,u 0,u 1] : Fin 4 → ℕ)
  have he (u : Fin 4 → ℕ) : flip (flip u) = u := by funext i; fin_cases i <;> rfl
  have hf (u : Fin 4 → ℕ) : flip u ∈ tailSolutions B d ↔
      u ∈ ((Fintype.piFinset (fun _ : Fin 4 => B)).filter
        (fun u => (u 0:ℤ)^5+(u 1:ℤ)^5-(u 2:ℤ)^5-(u 3:ℤ)^5= -d)) := by
    simp only [tailSolutions,mem_filter,Fintype.mem_piFinset]
    change ((∀ i, flip u i ∈ B) ∧ (u 2:ℤ)^5+(u 3:ℤ)^5-(u 0:ℤ)^5-(u 1:ℤ)^5=d) ↔ _
    constructor
    · rintro ⟨h,hw⟩
      refine ⟨fun i => ?_,by omega⟩
      fin_cases i
      · exact h 2
      · exact h 3
      · exact h 0
      · exact h 1
    · rintro ⟨h,hw⟩
      refine ⟨fun i => ?_,by omega⟩
      fin_cases i <;> apply h
  unfold tailCount
  rw [show ((Fintype.piFinset (fun _ : Fin 4 => B)).filter _) =
      ((Fintype.piFinset (fun _ : Fin 4 => B)).filter
      (fun u => (u 0:ℤ)^5+(u 1:ℤ)^5-(u 2:ℤ)^5-(u 3:ℤ)^5= -d)) from by
        ext u
        simp only [mem_filter,Fin.sum_univ_four]
        change (_ ∧ (u 0:ℤ)^5+(u 1:ℤ)^5+(-(u 2:ℤ)^5)+(-(u 3:ℤ)^5)= -d) ↔ _
        simp only [sub_eq_add_neg]]
  apply card_bij (fun u _ => flip u)
  · intro u hu
    exact (hf u).mpr hu
  · intro u _ v _ h
    simpa only [he] using congrArg flip h
  · intro u hu
    exact ⟨flip u,(hf (flip u)).mp (by simpa only [he] using hu),he u⟩

/-- The residual is the count of tuples whose four coordinates are all
distinct modulo the chosen modulus. -/
def regularCount (B : Finset ℕ) (m : ℕ) (d : ℤ) :=
  ((tailSolutions B d).filter (fun u => Function.Injective (fun i => u i % m))).card

theorem tailCount_eq_regular_add_singular (B : Finset ℕ) (m : ℕ) (d : ℤ) :
    tailCount B d = regularCount B m d + (congruenceSingular B m d).card := by
  rw [tailCount_eq_solutions]
  exact (card_filter_add_card_filter_not (s:=tailSolutions B d) _).symm

/-- Peeling off all congruence collisions costs at most diagonal order in
the off-diagonal sum at the actual two scales in equation (6.3). -/
theorem F8_regular_remainder {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℝ, 1≤X → ∀ m : ℕ, X^(4/9:ℝ) ≤ m →
      (∑ p ∈ paperShifts X, (tailCount (paperInner X) (fifthDifference p):ℝ)) ≤
        C*X^(25/9+ε) +
          ∑ p ∈ paperShifts X, (regularCount (paperInner X) m (fifthDifference p):ℝ) := by
  obtain ⟨C,hC,H⟩ := F8_singular_residues hε
  refine ⟨C,hC,?_⟩
  intro X hX m hm
  simp_rw [tailCount_eq_regular_add_singular (m:=m),Nat.cast_add]
  rw [sum_add_distrib,add_comm]
  exact add_le_add_left (H X hX m hm) _

end KawadaQuinticMoments
end
end
