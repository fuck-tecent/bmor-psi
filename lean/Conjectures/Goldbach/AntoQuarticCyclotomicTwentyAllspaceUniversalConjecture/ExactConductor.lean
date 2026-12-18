import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.SelbergWalk
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.SelbergIncrements

/-!
# Shifted Selberg basis on the product of residue rings

The Selberg weights come from the conductor-20 adaptation of @zhengjieji's
conductor-seven argument (108bb05fa) and MaynardIdealAnalytic.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0

Each local centered atom is supported on one residue with its mean
subtracted. Distinct supports remain orthogonal after translation.
For equal supports the normalized inner product factors over the primes.
-/

open NumberField CMGold Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace Twenty

variable {A d e : Finset (Ideal O)}

/-- The set of primes for which the shifted local coordinate vanishes. -/
def residuePattern (A : Finset (Ideal O)) (v : O) (x : ∀ P : A, O ⧸ P.val) :
    Finset (Ideal O) :=
  A.filter fun P => ∃ h : P ∈ A, x ⟨P,h⟩ = -Ideal.Quotient.mk P v

lemma mem_residuePattern {P : A} (x : ∀ P : A, O ⧸ P.val) (v : O) :
    P.val ∈ residuePattern A v x ↔ x P = -Ideal.Quotient.mk P.val v := by
  rw [residuePattern,mem_filter]
  exact ⟨fun h => h.2.choose_spec, fun h => ⟨P.property,P.property,h⟩⟩

private def localSel (P : Ideal O) (v : O) (x : O ⧸ P) : ℝ :=
  if x = -Ideal.Quotient.mk P v then -1 else selCost P

private lemma localSel_eq (P : Ideal O) (v : O) (x : O ⧸ P) :
    localSel P v x = selCost P -
      (if x = -Ideal.Quotient.mk P v then 1 + selCost P else 0) := by
  unfold localSel
  split <;> ring

private lemma localSel_card {P : Ideal O} [Fintype (O ⧸ P)] (hp : Prime P) :
    (Fintype.card (O ⧸ P):ℝ) * selCost P = 1 + selCost P := by
  have hn : (2:ℝ) ≤ P.absNorm := by exact_mod_cast two_le_absNorm_of_prime hp
  have hh : (0:ℝ) < P.absNorm - 1 := by linarith
  rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  unfold selCost
  field_simp
  ring

private lemma localSel_sum {P : Ideal O} [Fintype (O ⧸ P)] (hp : Prime P) (v : O) :
    ∑ x, localSel P v x = 0 := by
  simp_rw [localSel_eq]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,sum_ite_eq',ite_eq_left (mem_univ _),
    localSel_card hp,sub_self]

private lemma localSel_cov {P : Ideal O} [Fintype (O ⧸ P)] (hp : Prime P) (v w : O) :
    (𝔼 x, localSel P v x * localSel P w x) =
      selCost P * (if v-w ∈ P then 1 else -selCost P) := by
  have hcard : (0:ℝ) < Fintype.card (O ⧸ P) := by positivity
  rw [Fintype.expect_eq_sum_div_card,div_eq_iff hcard.ne']
  simp_rw [localSel_eq P v,sub_mul,ite_mul,zero_mul]
  rw [sum_sub_distrib,← mul_sum,localSel_sum hp,sum_ite_eq',ite_eq_left (mem_univ _),
    mul_zero,zero_sub,localSel,neg_inj,Ideal.Quotient.eq]
  split
  · linear_combination -(localSel_card hp)
  · linear_combination selCost P * (localSel_card hp)

private lemma selBasis_as_product (hd : d ⊆ A) (v : O) (x : ∀ P : A, O ⧸ P.val) :
    selBasis d (residuePattern A v x) =
      ∏ P : A, if P.val ∈ d then localSel P.val v (x P) else 1 := by
  rw [selBasis, ← inter_eq_right.mpr hd, ← prod_ite_mem, ← prod_attach A _]
  refine prod_congr rfl fun P _ => ?_
  simp only [mem_inter, P.property, true_and, selAtom, mem_residuePattern, localSel]

/-- The normalized covariance on the support d. -/
def shiftFactor (d : Finset (Ideal O)) (u : O) : ℝ :=
  ∏ P ∈ d, if u ∈ P then 1 else -selCost P

theorem selBasis_shift_cov [fic : ∀ P : A, Fintype (O ⧸ P.val)]
    (hp : ∀ P ∈ A, Prime P) (hd : d ⊆ A) (he : e ⊆ A) (v w : O) :
    (𝔼 x : ∀ P : A, O ⧸ P.val,
      selBasis d (residuePattern A v x) * selBasis e (residuePattern A w x)) =
    if d = e then (∏ P ∈ d, selCost P) * shiftFactor d (v-w) else 0 := by
  let f (P : A) (y : O ⧸ P.val) : ℝ :=
    (if P.val ∈ d then localSel P.val v y else 1) *
    (if P.val ∈ e then localSel P.val w y else 1)
  have h :
      (𝔼 x : ∀ P : A, O ⧸ P.val,
        selBasis d (residuePattern A v x) * selBasis e (residuePattern A w x)) =
      ∏ P : A, 𝔼 y, f P y := by
    simp_rw [selBasis_as_product hd,selBasis_as_product he,← prod_mul_distrib,
      Fintype.expect_eq_sum_div_card]
    rw [← Fintype.prod_sum f,Fintype.card_pi,Nat.cast_prod,prod_div_distrib]
  rw [h]
  split
  · rename_i hde
    subst e
    rw [shiftFactor, ← prod_mul_distrib, ← inter_eq_right.mpr hd, ← prod_ite_mem, ← prod_attach A _]
    refine prod_congr rfl fun P _ => ?_
    by_cases hP : P.val ∈ d
    · simpa only [f,hP,ite_true] using localSel_cov (hp P.val P.property) v w
    · simp [f,hP]
  · rename_i hde
    have hx : ∃ P ∈ A, (P ∈ d ∧ P ∉ e) ∨ (P ∈ e ∧ P ∉ d) := by
      by_contra! hs
      apply hde
      ext P
      exact ⟨fun h => (hs P (hd h)).1 h,fun h => (hs P (he h)).2 h⟩
    obtain ⟨P,hP,h'⟩ := hx
    let _ : Fintype (O ⧸ P) := fic ⟨P,hP⟩
    apply prod_eq_zero (mem_univ (⟨P,hP⟩ : A))
    rcases h' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
      simp only [f,h₁,h₂,ite_true,ite_false,one_mul,mul_one,Fintype.expect_eq_sum_div_card,
        localSel_sum (hp P hP),zero_div]

theorem selBasis_shift_cov_normalized [∀ P : A, Fintype (O ⧸ P.val)]
    (hp : ∀ P ∈ A, Prime P) (hd : d ⊆ A) (v w : O) :
    (𝔼 x : ∀ P : A, O ⧸ P.val,
      selBasis d (residuePattern A v x) * selBasis d (residuePattern A w x)) /
        (∏ P ∈ d, selCost P) = shiftFactor d (v-w) := by
  have hpos : 0 < ∏ P ∈ d, selCost P := prod_pos fun P hP => selCost_pos (hp P (hd hP))
  rw [selBasis_shift_cov hp hd hd,ite_eq_left rfl,mul_div_cancel_left₀ _ hpos.ne']

lemma shiftFactor_zero (d : Finset (Ideal O)) : shiftFactor d 0 = 1 := by
  simp [shiftFactor]

private lemma factor_part_norm (hp : ∀ P ∈ d, Prime P) {u : O} (hu : u ≠ 0) :
    (∏ P ∈ d, if u ∈ P then (P.absNorm:ℝ) else 1) ≤ (nrm u:ℝ) := by
  let s := d.filter fun P => u ∈ P
  have hs (P : Ideal O) (h : P ∈ s) : Prime P := hp P (mem_filter.mp h).1
  have hc : (s : Set (Ideal O)).Pairwise IsCoprime := by
    intro P hP Q hQ h
    let _ := (Ideal.isPrime_of_prime (hs P hP)).isMaximal (hs P hP).ne_zero
    let _ := (Ideal.isPrime_of_prime (hs Q hQ)).isMaximal (hs Q hQ).ne_zero
    exact Ideal.isCoprime_of_isMaximal h
  have hd : (∏ P ∈ s, P) ∣ spanI u := by
    rw [Ideal.dvd_iff_le,Ideal.prod_eq_iInf_of_pairwise_isCoprime hc]
    exact le_iInf fun P => le_iInf fun hP =>
      (Ideal.span_singleton_le_iff_mem _).mpr (mem_filter.mp hP).2
  have hh := absNorm_le_of_dvd (spanI_eq_zero.not.mpr hu) hd
  rw [absNorm_spanI,map_prod] at hh
  rw [prod_ite,prod_const_one,mul_one]
  exact_mod_cast hh

/-- The product of norms of the common prime factors is at most N(u).
Each remaining factor costs at most 2 divided by its prime norm. -/
theorem shiftFactor_bound (hp : ∀ P ∈ d, Prime P) {u : O} (hu : u ≠ 0) :
    |shiftFactor d u| * (∏ P ∈ d, (P.absNorm:ℝ)) ≤ (2:ℝ)^d.card * nrm u := by
  have h := factor_part_norm hp hu
  apply le_trans _ (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2^d.card by positivity))
  rw [shiftFactor,abs_prod,← prod_const,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_le_prod₀ (fun P _ => by positivity) fun P hP => ?_
  split
  · simp only [abs_one,one_mul]
    linarith [Nat.cast_nonneg (α := ℝ) P.absNorm]
  · have hn : (2:ℝ) ≤ P.absNorm := by exact_mod_cast two_le_absNorm_of_prime (hp P hP)
    rw [abs_neg,abs_of_pos (selCost_pos (hp P hP)),mul_one,selCost,div_mul_eq_mul_div,
      div_le_iff₀ (by linarith)]
    linarith

lemma support_two_power {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Finset (Ideal O), (∀ P ∈ d, Prime P) →
      (2:ℝ)^d.card ≤ C * (∏ P ∈ d, (P.absNorm:ℝ)) ^ δ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 2))
  let s := idealBall K N
  refine ⟨2^s.card,by positivity,fun d hp => ?_⟩
  have h₂ : (∏ P ∈ d, if P ∈ s then (2:ℝ) else 1) ≤ 2^s.card := by
    rw [prod_ite_mem,prod_const]
    exact pow_le_pow_right₀ (by norm_num) (card_le_card inter_subset_right)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ (by positivity))
  rw [← Real.finsetProd_rpow d _ (fun _ _ => by positivity),← prod_mul_distrib,← prod_const]
  refine prod_le_prod₀ (fun _ _ => by norm_num) fun P hP => ?_
  split
  · have hn : (1:ℝ) ≤ P.absNorm := by exact_mod_cast absNorm_pos (hp P hP).ne_zero
    exact le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hn hδ.le)
  · rename_i h
    rw [one_mul]
    apply hN
    exact (lt_of_not_ge fun hn => h (mem_idealBall.mpr ⟨(hp P hP).ne_zero,hn⟩)).le

theorem shiftFactor_uniform {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Finset (Ideal O)) (u : O), (∀ P ∈ d, Prime P) → u ≠ 0 →
      |shiftFactor d u| * (∏ P ∈ d, (P.absNorm:ℝ)) ^ (1-δ) ≤ C * nrm u := by
  obtain ⟨C,hC,h⟩ := support_two_power hδ
  refine ⟨C,hC,fun d u hp hu => ?_⟩
  have hn : 0 < ∏ P ∈ d, (P.absNorm:ℝ) :=
    prod_pos fun P hP => Nat.cast_pos.mpr (absNorm_pos (hp P hP).ne_zero)
  rw [Real.rpow_sub hn,Real.rpow_one,← mul_div_assoc,
    div_le_iff₀ (Real.rpow_pos_of_pos hn _),mul_right_comm C]
  exact (shiftFactor_bound hp hu).trans (mul_le_mul_of_nonneg_right (h d hp) (Nat.cast_nonneg _))

/-- Distinct shifts of small relative norm have a power saving on every
support of sufficiently large norm, uniformly in the set of primes. -/
theorem shiftFactor_decay_general {r η : ℝ} (s : ℝ) (hr : 0 < r) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ (d : Finset (Ideal O)) (u : O),
      (∀ P ∈ d, Prime P) → u ≠ 0 → X^r ≤ (∏ P ∈ d, (P.absNorm:ℝ)) →
      (nrm u:ℝ) ≤ X^s → |shiftFactor d u| ≤ X^(s-r+η) := by
  let δ := min 1 (η/(2*r))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : 0 ≤ 1 - δ := sub_nonneg.mpr (min_le_left _ _)
  have hδr : δ * (2*r) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨C,hC,h⟩ := shiftFactor_uniform hδ
  filter_upwards [eventually_ge_atTop 1,(tendsto_rpow_atTop (half_pos hη)).eventually
    (eventually_ge_atTop C)] with X hX hC' d u hp hu hd hn
  have hX' := zero_lt_one.trans_le hX
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hX' r) (1-δ))
  have hmul := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Real.rpow_nonneg hX'.le _) hd hδ') (abs_nonneg (shiftFactor d u))
  refine (hmul.trans (h d u hp hu)).trans ((mul_le_mul hC' hn (Nat.cast_nonneg _) (by positivity)).trans ?_)
  rw [← Real.rpow_mul hX'.le,← Real.rpow_add hX',← Real.rpow_add hX']
  exact Real.rpow_le_rpow_of_exponent_le hX (by linarith only [hδr])

theorem shiftFactor_decay {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ (d : Finset (Ideal O)) (u : O),
      (∀ P ∈ d, Prime P) → u ≠ 0 → X^r ≤ (∏ P ∈ d, (P.absNorm:ℝ)) →
      (nrm u:ℝ) ≤ X^(r/2) → |shiftFactor d u| ≤ X^(-r/2+η) := by
  simpa only [show r/2-r+η = -r/2+η by ring] using shiftFactor_decay_general (r/2) hr hη

/-- A sum of basis vectors with specified conductors. -/
def selPiece (S : Finset (Finset (Ideal O))) (b : Finset (Ideal O) → ℝ)
    (B : Finset (Ideal O)) : ℝ :=
  ∑ d ∈ S, b d * selBasis d B

/-- The increment tested against a shorter Selberg weight. -/
def selMixed (A : Finset (Ideal O)) (D E I : ℕ) (B : Finset (Ideal O)) : ℝ :=
  selIncrement A D E B * selWeight A I B

/-- Fourier coefficient for the orthogonal Selberg basis. -/
def selCoef (A : Finset (Ideal O)) (f : Finset (Ideal O) → ℝ) (d : Finset (Ideal O)) : ℝ :=
  (selMean A fun B => f B * selBasis d B) / (∏ P ∈ d, selCost P)

variable {S : Finset (Finset (Ideal O))} {D E I : ℕ} {f b : Finset (Ideal O) → ℝ}

private lemma kernel_orthogonal (hp : ∀ P ∈ A, Prime P) {B C : Finset (Ideal O)}
    (hB : B ⊆ A) (hC : C ⊆ A) :
    selLaw A C * (∑ d ∈ A.powerset, selBasis d C * selBasis d B / ∏ P ∈ d, selCost P)
    = if C = B then 1 else 0 := by
  let hl (P : Ideal O) := if P ∈ C then 1/(P.absNorm:ℝ) else 1 - 1/(P.absNorm:ℝ)
  have law : selLaw A C = ∏ P ∈ A, hl P := by
    unfold hl
    rw [prod_ite,filter_mem_eq_inter,inter_eq_right.mpr hC,← sdiff_eq_filter]
    rfl
  let u (P : Ideal O) := selAtom P C * selAtom P B / selCost P
  have he : (∑ d ∈ A.powerset, selBasis d C * selBasis d B / ∏ P ∈ d, selCost P) =
      ∏ P ∈ A, (u P + 1) := by
    rw [prod_add_one]
    simp only [u,prod_div_distrib,prod_mul_distrib,selBasis]
  rw [he,law,← prod_mul_distrib]
  split
  · rename_i hc
    subst B
    refine prod_eq_one fun P hP => ?_
    have hn : (2:ℝ) ≤ P.absNorm := by exact_mod_cast two_le_absNorm_of_prime (hp P hP)
    have h₁ : (0:ℝ) < P.absNorm := by linarith
    have h₂ : (0:ℝ) < P.absNorm - 1 := by linarith
    by_cases h : P ∈ C <;> simp only [hl,u,selAtom,h,ite_true,ite_false,selCost] <;>
      field_simp <;> ring
  · rename_i hc
    have hx : ∃ P ∈ A, (P ∈ B ∧ P ∉ C) ∨ (P ∈ C ∧ P ∉ B) := by
      by_contra! hs
      apply hc
      ext P
      exact ⟨fun h => (hs P (hC h)).2 h,fun h => (hs P (hB h)).1 h⟩
    obtain ⟨P,hP,h⟩ := hx
    refine prod_eq_zero hP (mul_eq_zero_of_right _ ?_)
    have h₀ := (selCost_pos (hp P hP)).ne'
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [u,selAtom,h₁,h₂,h₀]

theorem selPiece_reconstruct (hp : ∀ P ∈ A, Prime P) (f : Finset (Ideal O) → ℝ)
    {B : Finset (Ideal O)} (hB : B ⊆ A) :
    selPiece A.powerset (selCoef A f) B = f B := by
  unfold selPiece selCoef selMean
  simp only [sum_div,sum_mul]
  rw [sum_comm]
  have hh (C : Finset (Ideal O)) (hC : C ∈ A.powerset) :
      (∑ d ∈ A.powerset, (selLaw A C * (f C * selBasis d C) / ∏ P ∈ d, selCost P) *
          selBasis d B) = if C = B then f C else 0 := by
    rw [show (if C = B then f C else 0) = f C * (if C = B then 1 else 0) by split <;> ring,← kernel_orthogonal hp hB (mem_powerset.mp hC),← mul_assoc,mul_sum]
    refine sum_congr rfl fun d _ => ?_
    ring
  rw [sum_congr rfl hh,sum_ite_eq',ite_eq_left (mem_powerset.mpr hB)]

theorem selPiece_shift_cov [∀ P : A, Fintype (O ⧸ P.val)]
    (hp : ∀ P ∈ A, Prime P) (hS : S ⊆ A.powerset) (b : Finset (Ideal O) → ℝ) (v w : O) :
    (𝔼 x : ∀ P : A, O ⧸ P.val,
      selPiece S b (residuePattern A v x) * selPiece S b (residuePattern A w x)) =
      ∑ d ∈ S, b d ^ 2 * (∏ P ∈ d, selCost P) * shiftFactor d (v-w) := by
  simp only [selPiece,sum_mul_sum,expect_sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_eq_single_of_mem d hd]
  · simp_rw [mul_mul_mul_comm (b d) _ (b d),← mul_expect]
    rw [selBasis_shift_cov hp (mem_powerset.mp (hS hd)) (mem_powerset.mp (hS hd)),
      ite_eq_left rfl]
    ring
  · intro e he hen
    simp_rw [mul_mul_mul_comm (b d) _ (b e),← mul_expect]
    rw [selBasis_shift_cov hp (mem_powerset.mp (hS hd)) (mem_powerset.mp (hS he)),
      ite_eq_right hen.symm,mul_zero]

theorem selPiece_mean_sq (hp : ∀ P ∈ A, Prime P) (hS : S ⊆ A.powerset)
    (b : Finset (Ideal O) → ℝ) :
    (selMean A fun B => selPiece S b B ^ 2) =
      ∑ d ∈ S, b d ^ 2 * ∏ P ∈ d, selCost P := by
  have h :
      (selMean A fun B => selPiece S b B ^ 2) =
      ∑ d ∈ S, ∑ e ∈ S, (b d * b e) * selMean A (fun B => selBasis d B * selBasis e B) := by
    simp only [selMean,selPiece,sq,sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun e _ => sum_congr rfl fun B _ => by ring
  rw [h]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_eq_single_of_mem d hd]
  · rw [selBasis_orthogonal hp (mem_powerset.mp (hS hd)) (mem_powerset.mp (hS hd)),
      ite_eq_left rfl,sq]
  · intro e he hen
    rw [selBasis_orthogonal hp (mem_powerset.mp (hS hd)) (mem_powerset.mp (hS he)),
      ite_eq_right hen.symm,mul_zero]

theorem selPiece_parseval_le (hp : ∀ P ∈ A, Prime P) (hS : S ⊆ A.powerset)
    (f : Finset (Ideal O) → ℝ) :
    (∑ d ∈ S, (selCoef A f d) ^ 2 * ∏ P ∈ d, selCost P) ≤ selMean A fun B => f B ^ 2 := by
  apply (sum_le_sum_of_subset_of_nonneg hS (fun d hd _ =>
    mul_nonneg (sq_nonneg _) (prod_nonneg fun P hP =>
      (selCost_pos (hp P (mem_powerset.mp hd hP))).le))).trans_eq
  rw [← selPiece_mean_sq hp Subset.rfl]
  exact sum_congr rfl fun B hB => by simp only [selPiece_reconstruct hp f (mem_powerset.mp hB)]

private lemma selBasis_triple_zero (hp : ∀ P ∈ A, Prime P) {t : Finset (Ideal O)}
    (hd : d ⊆ A) (he : e ⊆ A) (ht : t ⊆ A) (h : ¬ d ⊆ e ∪ t) :
    (selMean A fun B => selBasis d B * selBasis e B * selBasis t B) = 0 := by
  obtain ⟨P,hP,hP'⟩ := not_subset.mp h
  have h₁ : P ∉ e := fun h => hP' (mem_union_left _ h)
  have h₂ : P ∉ t := fun h => hP' (mem_union_right _ h)
  let g (Q : Ideal O) (x : ℝ) := (if Q ∈ d then x else 1) *
    (if Q ∈ e then x else 1) * (if Q ∈ t then x else 1)
  have hloc (B : Finset (Ideal O)) :
      selBasis d B * selBasis e B * selBasis t B =
        ∏ Q ∈ A, if Q ∈ B then g Q (-1) else g Q (selCost Q) := by
    rw [selBasis,selBasis,selBasis,← inter_eq_right.mpr hd,← inter_eq_right.mpr he,
      ← inter_eq_right.mpr ht,← prod_ite_mem,← prod_ite_mem,← prod_ite_mem,
      ← prod_mul_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun Q _ => ?_
    by_cases hQ : Q ∈ B <;> simp only [g,hQ,selAtom,ite_true,ite_false]
  simp_rw [hloc]
  rw [selMean_local]
  apply prod_eq_zero (hd hP)
  simp only [g,hP,h₁,h₂,ite_true,ite_false,mul_one,selCost_cancel (hp P (hd hP))]
  ring

private lemma selBasis_union_norm {t : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    (he : e ⊆ A) (ht : t ⊆ A) (h : d ⊆ e ∪ t) :
    (∏ P ∈ d, P.absNorm) ≤ (∏ P ∈ e, P.absNorm) * ∏ P ∈ t, P.absNorm := by
  have hi : 1 ≤ ∏ P ∈ e ∩ t, P.absNorm :=
    one_le_prod₀ fun P hP => absNorm_pos (hp P (he (mem_inter.mp hP).1)).ne_zero
  rw [← prod_union_inter]
  apply le_trans _ (le_mul_of_one_le_right (Nat.zero_le _) hi)
  exact prod_le_prod_of_subset_of_one_le₀ h (fun _ _ => Nat.zero_le _) fun P hP _ =>
    absNorm_pos (hp P (union_subset he ht hP)).ne_zero

/-- Every nonzero coefficient has norm strictly above D/I and at most E*I. -/
theorem selMixed_support (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) (h : D ≤ E)
    (hd : d ⊆ A) (hc : selCoef A (selMixed A D E I) d ≠ 0) :
    D < (∏ P ∈ d, P.absNorm) * I ∧ (∏ P ∈ d, P.absNorm) ≤ E * I := by
  have hx :
      selCoef A (selMixed A D E I) d =
      ((∑ t ∈ selPack A E \ selPack A D, ∑ e ∈ selPack A I,
        selMean A fun B => selBasis t B * selBasis e B * selBasis d B) / selG A I) /
          (∏ P ∈ d, selCost P) := by
    unfold selCoef selMean selMixed
    simp_rw [selIncrement_basis hp hD h,selWeight,← mul_div_assoc,div_mul_eq_mul_div,
      ← mul_div_assoc,← sum_div]
    congr 2
    simp only [sum_mul_sum]
    simp only [sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [hx] at hc
  obtain ⟨t,ht,hn⟩ := exists_ne_zero_of_sum_ne_zero
    (div_ne_zero_iff.mp (div_ne_zero_iff.mp hc).1).1
  obtain ⟨e,he,hc'⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨ht₁,ht₂⟩ := mem_sdiff.mp ht
  have ht' := mem_powerset.mp (mem_filter.mp ht₁).1
  have he' := mem_powerset.mp (mem_filter.mp he).1
  have hsmall : D < ∏ P ∈ t, P.absNorm :=
    lt_of_not_ge fun h₀ => ht₂ (mem_filter.mpr ⟨mem_powerset.mpr ht',h₀⟩)
  have hte : t ⊆ d ∪ e := by
    by_contra h₀
    apply hc'
    rw [union_comm] at h₀
    exact selBasis_triple_zero hp ht' he' hd h₀
  have hdt : d ⊆ t ∪ e := by
    by_contra h₀
    apply hc'
    refine Eq.trans ?_ (selBasis_triple_zero hp hd ht' he' h₀)
    exact sum_congr rfl fun B _ => by dsimp only; ring
  exact ⟨hsmall.trans_le ((selBasis_union_norm hp hd he' hte).trans
    (Nat.mul_le_mul_left _ (mem_filter.mp he).2)),
    (selBasis_union_norm hp ht' he' hdt).trans
      (Nat.mul_le_mul (mem_filter.mp ht₁).2 (mem_filter.mp he).2)⟩

theorem selMixed_reconstruct (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) (h : D ≤ E)
    (I : ℕ) {B : Finset (Ideal O)} (hB : B ⊆ A) :
    selPiece (selPack A (E*I)) (selCoef A (selMixed A D E I)) B = selMixed A D E I B := by
  refine Eq.trans ?_ (selPiece_reconstruct hp _ hB)
  unfold selPiece
  refine sum_subset (filter_subset _ _) fun d hd hne => mul_eq_zero_of_left ?_ _
  by_contra hc
  exact hne (mem_filter.mpr ⟨hd,(selMixed_support hp hD h (mem_powerset.mp hd) hc).2⟩)

private lemma abs_increment_le_envelope (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) (h : D ≤ E)
    (B : Finset (Ideal O)) : |selIncrement A D E B| ≤ selEnvelope A B := by
  rw [selIncrement_basis hp hD h]
  apply (abs_sum_le_sum_abs _ _).trans
  have hs : selPack A E \ selPack A D ⊆ A.powerset := sdiff_subset.trans (filter_subset _ _)
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans_eq
  unfold selEnvelope selBasis
  simp only [add_comm (1:ℝ),prod_add_one,abs_prod]

theorem selMixed_abs (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) (h : D ≤ E) (hI : 1 ≤ I)
    (B : Finset (Ideal O)) : |selMixed A D E I B| ≤ selEnvelope A B ^ 2 := by
  rw [selMixed,abs_mul,sq]
  exact mul_le_mul (abs_increment_le_envelope hp hD h B) (selWeight_abs hp hI B)
    (abs_nonneg _) (zero_le_one.trans (selEnvelope_ge_one _ _))

theorem selMixed_parseval_le (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) (h : D ≤ E)
    (hI : 1 ≤ I) (hS : S ⊆ A.powerset) :
    (∑ d ∈ S, (selCoef A (selMixed A D E I) d) ^ 2 * ∏ P ∈ d, selCost P) ≤
      selMean A fun B => selEnvelope A B ^ 4 := by
  apply (selPiece_parseval_le hp hS _).trans
  refine sum_le_sum fun B _ => mul_le_mul_of_nonneg_left ?_ (selLaw_nonneg hp _)
  change selMixed A D E I B ^ 2 ≤ selEnvelope A B ^ 4
  simpa only [sq_abs,← pow_mul] using
    pow_le_pow_left₀ (abs_nonneg _) (selMixed_abs hp hD h hI B) 2

private lemma envelope_local {P : Ideal O} (hp : Prime P) :
    1/(P.absNorm:ℝ)*4 + (1-1/(P.absNorm:ℝ))*((1+selCost P)^2*selCost P) ≤
      8*selCost P * (1/(P.absNorm:ℝ)*4 + (1-1/(P.absNorm:ℝ))*(1+selCost P)^2) := by
  have hn : (2:ℝ) ≤ P.absNorm := by exact_mod_cast two_le_absNorm_of_prime hp
  have h₁ : (0:ℝ) < P.absNorm := by linarith
  have h₂ : 0 ≤ 1 - 1/(P.absNorm:ℝ) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) h₁.le)
  have h₃ : (1:ℝ) / P.absNorm ≤ selCost P := by
    rw [← selCost_cancel hp]
    exact mul_le_of_le_one_left (selCost_pos hp).le (sub_le_self _ (by positivity))
  have h₄ := mul_le_mul_of_nonneg_left
    (show 1 ≤ (1+selCost P)^2 from one_le_pow₀ (by linarith [selCost_pos hp])) h₂
  have h₅ := mul_le_mul_of_nonneg_left
    (show (1:ℝ)/(P.absNorm:ℝ)*4 + (1-1/(P.absNorm:ℝ))*(1+selCost P)^2 ≥ 1 by
      linarith only [h₄,show 0 ≤ (1:ℝ)/(P.absNorm:ℝ) by positivity])
    (selCost_pos hp).le
  have h₆ := mul_le_mul_of_nonneg_left
    (show (1+selCost P)^2 ≤ 4 by nlinarith [selCost_le_one hp,selCost_pos hp])
    (show (0:ℝ) ≤ 1/(P.absNorm:ℝ) by positivity)
  rw [mul_left_comm (1-1/(P.absNorm:ℝ)) _ (selCost P),selCost_cancel hp]
  linarith only [h₃,h₅,h₆]

private lemma envelope_basis_mean (hp : ∀ P ∈ A, Prime P) (hd : d ⊆ A) :
    (selMean A fun B => selEnvelope A B ^ 2 * |selBasis d B|) ≤
      (∏ P ∈ d, 8 * selCost P) * selMean A (fun B => selEnvelope A B ^ 2) := by
  let c (P : Ideal O) := if P ∈ d then selCost P else 1
  let g (P : Ideal O) := (1+selCost P)^2
  have h₁ (B : Finset (Ideal O)) : selEnvelope A B ^ 2 =
      ∏ P ∈ A, if P ∈ B then 4 else g P := by
    rw [selEnvelope,← prod_pow]
    refine prod_congr rfl fun P hP => ?_
    by_cases h : P ∈ B
    · norm_num [h,selAtom]
    · simp [h,selAtom,g,abs_of_pos (selCost_pos (hp P hP))]
  have h₂ (B : Finset (Ideal O)) : selEnvelope A B ^ 2 * |selBasis d B| =
      ∏ P ∈ A, if P ∈ B then 4 else g P * c P := by
    rw [h₁,selBasis,abs_prod,← inter_eq_right.mpr hd,← prod_ite_mem,← prod_mul_distrib]
    refine prod_congr rfl fun P hP => ?_
    by_cases h : P ∈ B
    · simp [h,selAtom]
    · simp [h,selAtom,c,abs_of_pos (selCost_pos (hp P hP))]
  simp_rw [h₂,h₁]
  rw [selMean_local,selMean_local,← inter_eq_right.mpr hd,← prod_ite_mem,← prod_mul_distrib]
  refine prod_le_prod₀ (fun P hP => ?_) fun P hP => ?_
  · have hn : (2:ℝ) ≤ P.absNorm := by exact_mod_cast two_le_absNorm_of_prime (hp P hP)
    have hnon : 0 ≤ 1 - 1/(P.absNorm:ℝ) :=
      sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith))
    have hc : 0 < c P := by unfold c; split; exact selCost_pos (hp P hP); norm_num
    unfold g
    positivity
  · by_cases h : P ∈ d
    · simpa only [c,g,h,ite_true] using envelope_local (hp P hP)
    · simp [c,h]

theorem selMixed_coef_bound (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) (h : D ≤ E)
    (hI : 1 ≤ I) (hd : d ⊆ A) :
    |selCoef A (selMixed A D E I) d| ≤
      (selMean A fun B => selEnvelope A B ^ 2) * 8 ^ d.card := by
  have hpos : 0 < ∏ P ∈ d, selCost P := prod_pos fun P hP => selCost_pos (hp P (hd hP))
  rw [selCoef,abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
  have he := envelope_basis_mean hp hd
  rw [prod_mul_distrib,prod_const,mul_comm,← mul_assoc] at he
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ he)
  refine sum_le_sum fun B _ => ?_
  rw [abs_mul,abs_of_nonneg (selLaw_nonneg hp B),abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (selMixed_abs hp hD h hI B)
    (abs_nonneg _)) (selLaw_nonneg hp B)

theorem selMixed_split (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) (h : D ≤ E)
    (I H : ℕ) (hH : H ≤ E * I) {B : Finset (Ideal O)} (hB : B ⊆ A) :
    selMixed A D E I B =
      selPiece (selPack A H) (selCoef A (selMixed A D E I)) B +
      selPiece (selPack A (E*I) \ selPack A H) (selCoef A (selMixed A D E I)) B := by
  conv_lhs => rw [← selMixed_reconstruct hp hD h I hB]
  rw [add_comm]
  exact (sum_sdiff (selPack_mono _ hH)).symm

theorem selPiece_shift_bound [∀ P : A, Fintype (O ⧸ P.val)]
    (hp : ∀ P ∈ A, Prime P) (hS : S ⊆ A.powerset)
    (b : Finset (Ideal O) → ℝ) (v w : O) {C L : ℝ} (hC : 0 ≤ C)
    (hL : (∑ d ∈ S, b d ^ 2 * ∏ P ∈ d, selCost P) ≤ L)
    (hs : ∀ d ∈ S, b d ≠ 0 → |shiftFactor d (v-w)| ≤ C) :
    |𝔼 x : ∀ P : A, O ⧸ P.val,
      selPiece S b (residuePattern A v x) * selPiece S b (residuePattern A w x)| ≤ C * L := by
  rw [selPiece_shift_cov hp hS]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hL hC))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  by_cases h : b d = 0
  · simp [h]
  have hpos : 0 ≤ b d ^ 2 * ∏ P ∈ d, selCost P := mul_nonneg (sq_nonneg _)
    (prod_nonneg fun P hP => (selCost_pos (hp P (mem_powerset.mp (hS hd) hP))).le)
  rw [abs_mul,abs_of_nonneg hpos,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hs d hd h) hpos

theorem selMixed_shift_decay {r η : ℝ} (s : ℝ) (hr : 0 < r) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ {A : Finset (Ideal O)} [∀ P : A, Fintype (O ⧸ P.val)]
      {D E I : ℕ} {S : Finset (Finset (Ideal O))} (v w : O),
      (∀ P ∈ A, Prime P) → 1 ≤ D → D ≤ E → 1 ≤ I → S ⊆ A.powerset →
      (∀ d ∈ S, D < (∏ P ∈ d, P.absNorm) * I → X^r ≤ ∏ P ∈ d, (P.absNorm:ℝ)) →
      (nrm (v-w):ℝ) ≤ X^s →
      |𝔼 x : ∀ P : A, O ⧸ P.val,
        selPiece S (selCoef A (selMixed A D E I)) (residuePattern A v x) *
        selPiece S (selCoef A (selMixed A D E I)) (residuePattern A w x)| ≤
        (if v = w then 1 else X^(s-r+η)) * selMean A (fun B => selEnvelope A B ^ 4) := by
  filter_upwards [shiftFactor_decay_general s hr hη,eventually_gt_atTop 0]
    with X ht hX A inst D E I S v w hp hD h hI hS hf hn
  refine selPiece_shift_bound hp hS _ _ _ (by split <;> positivity)
    (selMixed_parseval_le hp hD h hI hS) ?_
  intro d hd hb
  split
  · rename_i he
    rw [he,sub_self,shiftFactor_zero,abs_one]
  · rename_i he
    have hd' := mem_powerset.mp (hS hd)
    exact ht d _ (fun P hP => hp P (hd' hP)) (sub_ne_zero.mpr he)
      (hf d hd (selMixed_support hp hD h hd' hb).1) hn

end Twenty
end
