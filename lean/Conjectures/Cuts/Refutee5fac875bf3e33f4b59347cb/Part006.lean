import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part005

section
open Finset

open scoped Classical BigOperators

variable {Ω ι W D : Type*} [Fintype Ω] [Nonempty Ω]

def SqAnSubgaussian (c : Ω → ℝ) : Prop :=
  ∀ t : ℝ, (𝔼 b : Ω, Real.exp (t*c b)) ≤ Real.exp (t^2/2)

theorem SqAnSubgaussian_symm {c : Ω → ℝ} (hc : ∀ b, |c b| ≤ 1) (e : Ω ≃ Ω)
    (he : ∀ b, c (e b) = -c b) : SqAnSubgaussian c := by
  intro t
  have hh : (𝔼 b, Real.exp (t*c b)) = 𝔼 b, Real.exp (-(t*c b)) := by
    refine Fintype.expect_equiv e _ _ (fun b => ?_)
    rw [he,mul_neg,neg_neg]
  have h (b : Ω) : Real.exp (t*c b) + Real.exp (-(t*c b)) ≤
      Real.exp (t^2/2) + Real.exp (t^2/2) := by
    have hu : (c b)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (hc b) 2
    have hz : (t*c b)^2 ≤ t^2 := by rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) hu
    have hv := (Real.cosh_le_exp_half_sq (t*c b)).trans
      (Real.exp_le_exp.mpr (by linarith : (t*c b)^2/2 ≤ t^2/2))
    rw [Real.cosh_eq] at hv
    linarith
  have hu := expect_le_expect (s:=univ) (fun b _ => h b)
  rw [expect_add_distrib,Fintype.expect_const,← hh] at hu
  linarith

theorem SqAnSubgaussian_digit (B : ℕ) [NeZero B] :
    SqAnSubgaussian (SqPrDifference (b:=B)) := by
  refine SqAnSubgaussian_symm SqPrDifference_bound (Equiv.prodComm _ _) (fun b => ?_)
  simp [SqPrDifference]

variable [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]

theorem SqAnSubgaussian_sum {c : Ω → ℝ} (hc : SqAnSubgaussian c)
    (S : Finset W) (x : W → ℝ) :
    (𝔼 g : W → Ω, Real.exp (∑ w ∈ S, x w * c (g w))) ≤
      Real.exp (∑ w ∈ S, (x w)^2 / 2) := by
  simp_rw [Real.exp_sum]
  rw [SqPrExpect_pi_sub S (fun w b => Real.exp (x w * c b))]
  exact prod_le_prod₀ (fun _ _ => expect_nonneg (fun _ _ => (Real.exp_pos _).le))
    (fun w _ => hc (x w))

theorem SqAnSubgaussian_array {c : Ω → ℝ} (hc : SqAnSubgaussian c)
    (S : Finset W) (x : W → D → ℝ) :
    (𝔼 g : W → D → Ω, Real.exp (∑ w ∈ S, ∑ j, x w j * c (g w j))) ≤
      Real.exp (∑ w ∈ S, ∑ j, (x w j)^2 / 2) := by
  let f (w : W) (b : D → Ω) := Real.exp (∑ j, x w j * c (b j))
  have he (g : W → D → Ω) : Real.exp (∑ w ∈ S, ∑ j, x w j * c (g w j)) =
      ∏ w ∈ S, f w (g w) := Real.exp_sum ..
  simp_rw [he]
  rw [SqPrExpect_pi_sub S f,Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => expect_nonneg (fun _ _ => (Real.exp_pos _).le))
    (fun w _ => SqAnSubgaussian_sum hc univ (x w))

theorem SqAnSubgaussian_eval {c : Ω → ℝ} (hc : SqAnSubgaussian c)
    (S : Finset W) (i : W → D → ι) (x : ι → ℝ) (t : ℝ) :
    (𝔼 g : W → D → Ω, Real.exp (t * ∑ w ∈ S, SqPrEval (i w) (c ∘ g w) x)) ≤
      Real.exp (t^2/2 * ∑ w ∈ S, ∑ j, x (i w j)^2) := by
  have he (g : W → D → Ω) : t * ∑ w ∈ S, SqPrEval (i w) (c ∘ g w) x =
      ∑ w ∈ S, ∑ j, (t*x (i w j))*c (g w j) := by
    simp only [SqPrEval,Function.comp_apply,mul_sum]
    exact sum_congr rfl fun w _ => sum_congr rfl fun j _ => by ring
  simp_rw [he]
  refine (SqAnSubgaussian_array hc S (fun w j => t*x (i w j))).trans (le_of_eq ?_)
  congr 1
  simp only [mul_sum]
  exact sum_congr rfl fun w _ => sum_congr rfl fun j _ => by ring


end





section
open Finset
open scoped Classical BigOperators

section

noncomputable def SqPrDigit (m x : ℝ) : Bool × ℕ := (decide (0 ≤ x), ⌊m * |x|⌋₊)

lemma SqPrDigit_coincide {m x y : ℝ} (hm : 0 ≤ m)
    (h : SqPrDigit m x = SqPrDigit m y) : m * |x-y| ≤ 1 := by
  obtain ⟨hb,he⟩ := Prod.mk.inj h
  have hx := Nat.floor_le (show 0 ≤ m * |x| by positivity)
  have hy := Nat.floor_le (show 0 ≤ m * |y| by positivity)
  have hx' := Nat.lt_floor_add_one (m * |x|)
  have hy' := Nat.lt_floor_add_one (m * |y|)
  have ht : (0 ≤ x) ↔ (0 ≤ y) := by simpa only [decide_eq_decide] using hb
  rw [he] at hx hx'
  rw [← abs_of_nonneg hm, ← abs_mul, abs_le]
  by_cases hp : 0 ≤ x
  · rw [abs_of_nonneg hp] at hx hx'
    rw [abs_of_nonneg (ht.mp hp)] at hx hx' hy hy'
    constructor <;> linarith
  · rw [abs_of_neg (lt_of_not_ge hp)] at hx hx'
    rw [abs_of_neg (lt_of_not_ge (mt ht.mpr hp))] at hx hx' hy hy'
    constructor <;> linarith

lemma SqPrGrid_scalar {R : ℝ} (hR : 0 < R) (n : ℕ) :
    (∑ j ∈ range n, Real.exp (-(j:ℝ)/R)) ≤ 1+R := by
  have he : Real.exp (-(1/R)) * (1+R) ≤ R := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1/R)) hR.le
    rwa [add_mul,div_mul_cancel₀ _ hR.ne',one_mul] at h
  have hi (j : ℕ) : Real.exp (-(j:ℝ)/R) ≤
      (1+R)*Real.exp (-(j:ℝ)/R) - (1+R)*Real.exp (-((j+1:ℕ):ℝ)/R) := by
    rw [Nat.cast_add,Nat.cast_one,show -((j:ℝ)+1)/R = -(j:ℝ)/R + -(1/R) by ring,Real.exp_add]
    linarith [mul_le_mul_of_nonneg_right he (Real.exp_pos (-(j:ℝ)/R)).le]
  refine (sum_le_sum (s := range n) fun j _ => hi j).trans ?_
  rw [sum_range_sub' (fun j => (1+R)*Real.exp (-(j:ℝ)/R))]
  simp only [Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
  exact sub_le_self _ (by positivity)

noncomputable def SqPrAlphabet (R : ℝ) (d : ℕ) : Finset (Bool × ℕ) :=
  univ ×ˢ range (⌊d * R⌋₊ + 1)

lemma SqPrAlphabet_bound {R : ℝ} (hR : 0 < R) (d : ℕ) :
    (∑ b ∈ SqPrAlphabet R d, Real.exp (-(b.2:ℝ)/R)) ≤ 2*(1+R) := by
  rw [SqPrAlphabet,sum_product]
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (SqPrGrid_scalar hR _) (by norm_num)

variable {A : Type*} [Fintype A] [DecidableEq A]

noncomputable def SqPrGrid (A : Type*) [Fintype A] [DecidableEq A] (R : ℝ) :
    Finset (A → Bool × ℕ) :=
  (Fintype.piFinset (fun _ : A => SqPrAlphabet R (Fintype.card A))).filter fun f =>
    (∑ a, ((f a).2:ℝ)) ≤ Fintype.card A * R

lemma SqPrGrid_count {R C : ℝ} (hR : 0 < R) (hc : 2*(1+R) ≤ Real.exp (C-1)) :
    ((SqPrGrid A R).card : ℝ) ≤ Real.exp (Fintype.card A * C) := by
  let d := Fintype.card A
  let s := SqPrAlphabet R d
  let w (a : A) (b : Bool × ℕ) := Real.exp (-(b.2:ℝ)/R)
  have hm : ∀ f ∈ SqPrGrid A R, Real.exp (-(d:ℝ)) ≤ ∏ a, w a (f a) := by
    intro f hf
    have h := (mem_filter.mp hf).2
    unfold w
    rw [← Real.exp_sum,← sum_div,sum_neg_distrib,Real.exp_le_exp,le_div_iff₀ hR]
    dsimp [d]
    linarith
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-(d:ℝ)))
  refine (SqPr_lower hm).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun f _ _ => prod_nonneg fun a _ => (Real.exp_pos _).le)).trans ?_
  rw [sum_prod_piFinset s w, ← Real.exp_add]
  have he : Fintype.card A * C + -(d:ℝ) = d * (C-1) := by dsimp [d]; ring
  rw [he, Real.exp_nat_mul,show d = #(univ : Finset A) from card_univ.symm, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le)
    fun _ _ => (SqPrAlphabet_bound hR _).trans hc

lemma SqPrGrid_member {m R : ℝ} (hm : 0 ≤ m) (hR : 0 ≤ R) {v : A → ℝ}
    (h : m^2 * SqPrSq v ≤ Fintype.card A * R^2) :
    (fun a => SqPrDigit m (v a)) ∈ SqPrGrid A R := by
  let f (a : A) := SqPrDigit m (v a)
  have he : (∑ a, m * |v a|)^2 ≤ (Fintype.card A * R)^2 := by
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    simp only [card_univ, mul_pow, sq_abs, ← mul_sum]
    rw [pow_two (Fintype.card A : ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  have ht : (∑ a, ((f a).2:ℝ)) ≤ Fintype.card A * R := by
    refine (sum_le_sum (fun a _ => Nat.floor_le (show 0 ≤ m * |v a| by positivity))).trans ?_
    exact le_of_sq_le_sq he (by positivity)
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,ht⟩
  intro a
  refine mem_product.mpr ⟨mem_univ _, mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
  exact Nat.le_floor ((single_le_sum (f := fun b => ((f b).2:ℝ))
    (fun _ _ => Nat.cast_nonneg _) (mem_univ a)).trans ht)

end
end


section
open Finset

open scoped Classical BigOperators

variable {ι : Type*} [Fintype ι]

def SqAnUnitNet (E : Finset (ι → ℝ)) : Prop :=
  (E.card:ℝ) ≤ Real.exp (Fintype.card ι * 10) ∧
  (∀ y ∈ E, SqPrSq y ≤ 1) ∧
  ∀ x : ι → ℝ, SqPrSq x ≤ 1 → ∃ y ∈ E, SqPrSq (fun a => x a - y a) ≤ 1/16

theorem SqAnUnitNet_exists (ι : Type*) [Fintype ι] [Nonempty ι] :
    ∃ E : Finset (ι → ℝ), SqAnUnitNet E := by
  let d : ℝ := Fintype.card ι
  let m := 4 * Real.sqrt d
  let code (x : ι → ℝ) (a : ι) := SqPrDigit m (x a)
  have hd : 0 < d := by unfold d; positivity
  have hm : 0 ≤ m := by unfold m; positivity
  have hm' : m^2 = d*4^2 := by rw [show m = _ from rfl, mul_pow,Real.sq_sqrt hd.le,mul_comm]
  have hrep (p : ι → Bool × ℕ) :
      ∃ x : ι → ℝ, SqPrSq x ≤ 1 ∧ ((∃ y, SqPrSq y ≤ 1 ∧ code y = p) → code x = p) := by
    by_cases h : ∃ y, SqPrSq y ≤ 1 ∧ code y = p
    · obtain ⟨y,hy,hp⟩ := h
      exact ⟨y,hy,fun _ => hp⟩
    exact ⟨fun _ => 0,by simp [SqPrSq],fun he => (h he).elim⟩
  choose v hv hcode using hrep
  refine ⟨(SqPrGrid ι 4).image v,?_,?_,?_⟩
  · exact (Nat.cast_le.mpr card_image_le).trans
      (SqPrGrid_count (by norm_num) (by linarith [Real.add_one_le_exp (10-1)]))
  · intro y hy
    obtain ⟨p,_,rfl⟩ := mem_image.mp hy
    exact hv p
  intro x hx
  have hg : code x ∈ SqPrGrid ι 4 :=
    SqPrGrid_member hm (by norm_num) ((mul_le_of_le_one_right (sq_nonneg _) hx).trans hm'.le)
  refine ⟨v (code x),mem_image_of_mem _ hg,?_⟩
  have hc := (hcode (code x) ⟨x,hx,rfl⟩).symm
  have hb (a : ι) : m^2*(x a - v (code x) a)^2 ≤ 1 := by
    have he := SqPrDigit_coincide hm (congrFun hc a)
    simpa only [mul_pow,sq_abs,one_pow] using pow_le_pow_left₀ (by positivity) he 2
  have hs := sum_le_sum (s:=univ) (fun a _ => hb a)
  rw [← mul_sum,hm',sum_const,nsmul_eq_mul,card_univ,mul_one] at hs
  unfold SqPrSq
  apply le_of_mul_le_mul_left _ hd
  change d * 4^2 * _ ≤ d at hs
  linarith

theorem SqAnUnitNet_dot {E : Finset (ι → ℝ)} (hE : SqAnUnitNet E) (x : ι → ℝ)
    (hx : 0 < SqPrSq x) :
    ∃ y ∈ E, Real.sqrt (SqPrSq x) ≤ 2 * SqPrDot x y := by
  let b := Real.sqrt (SqPrSq x)
  have hb : 0 < b := Real.sqrt_pos.mpr hx
  have hb' : b^2 = SqPrSq x := Real.sq_sqrt hx.le
  let v (a : ι) := b⁻¹ * x a
  have hv : SqPrSq v ≤ 1 := by
    rw [show v = _ from rfl,SqPrSq_scale,← hb',inv_pow,inv_mul_cancel₀ (by positivity)]
  obtain ⟨y,hy,he⟩ := hE.2.2 _ hv
  refine ⟨y,hy,?_⟩
  have hd : SqPrDot (fun a => v a-y a) x = b - SqPrDot x y := by
    rw [SqPrDot_comm x]
    have hu : SqPrDot v x = b := by
      unfold v
      rw [SqPrDot_scale,SqPrDot_self,← hb']
      field_simp
    simp only [SqPrDot,sub_mul,sum_sub_distrib] at hu ⊢
    rw [hu]
  have hcs := (SqPrDot_cs _ x).trans (mul_le_mul_of_nonneg_right he hx.le)
  rw [hd,← hb'] at hcs
  have hh : b - SqPrDot x y ≤ b/4 := le_of_sq_le_sq
    (by linarith) (by positivity)
  change b ≤ _
  linarith


end


section
open Finset

open scoped Classical BigOperators

variable {ι W D Ω : Type*} [Fintype ι] [Fintype D]
    {S : Finset W} {i : W → D → ι} {y : ι → ℝ}

theorem SqAnLow_variance (i : W → D → ι) (S : Finset W) (hy : SqPrSq y ≤ 1) :
    (∑ w ∈ S, ∑ j, (SqAnCut (SqAnLowLoad i S) y (i w j))^2) * Fintype.card ι ≤
      Real.exp 16 * Fintype.card D * S.card := by
  rw [SqAnLoad_weight i S (fun a => (SqAnCut (SqAnLowLoad i S) y a)^2),sum_mul]
  refine le_trans (sum_le_sum (g:=fun a =>
    Real.exp 16 * Fintype.card D * S.card * (y a)^2) ?_) ?_
  · intro a _
    by_cases ha : a ∈ SqAnLowLoad i S
    · rw [SqAnCut,ite_eq_left ha, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mem_filter.mp ha).2 (sq_nonneg _)
    · rw [SqAnCut,ite_eq_right ha,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul]
      positivity
  rw [← mul_sum]
  exact mul_le_of_le_one_right (by positivity) hy

theorem SqAnLow_tilt {d v Q : ℝ} (hd : 0 < d) (hQ : 0 < Q)
    (hv : v*d ≤ Real.exp 16 * Q) :
    (d / Real.sqrt Q)^2 / 2 * v ≤ Real.exp 16 * d := by
  rw [div_pow,Real.sq_sqrt hQ.le]
  have hu := mul_le_mul_of_nonneg_left hv hd.le
  field_simp
  nlinarith [mul_pos (Real.exp_pos 16) hQ]

variable [Fintype W] [DecidableEq W] [DecidableEq D] [Nonempty ι] [Nonempty D]
    [Fintype Ω] [Nonempty Ω] {c : Ω → ℝ}

theorem SqAnLow_tail (hc : SqAnSubgaussian c) (i : W → D → ι)
    (hs : 1 ≤ S.card) (hy : SqPrSq y ≤ 1) :
    SqPrProb (fun g : W → D → Ω =>
      (Real.exp 16 + 100) * Real.sqrt (Fintype.card D * (S.card:ℝ)) ≤
      SqPrDot (SqAnCut (SqAnLowLoad i S) (SqAnSigned i (fun w => c ∘ g w) S)) y) ≤
      Real.exp (-(100 * Fintype.card ι)) := by
  let Q : ℝ := Fintype.card D * (S.card:ℝ)
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by unfold d; positivity
  have hQ : 0 < Q := by unfold Q; positivity
  have hv := SqAnLow_variance i S hy
  rw [mul_assoc (Real.exp 16)] at hv
  have hm := (SqAnSubgaussian_eval hc S i (SqAnCut (SqAnLowLoad i S) y)
    (d / Real.sqrt Q)).trans (Real.exp_le_exp.mpr (SqAnLow_tilt hd hQ hv))
  apply SqPrProb_exp _ hm
  intro g hg
  rw [SqAnCut_dot,SqAnSigned_eval] at hg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg
    (by positivity : 0 ≤ d / Real.sqrt Q))
  change 100 * d + Real.exp 16 * d ≤ d / Real.sqrt Q * ((Real.exp 16 + 100) * Real.sqrt Q)
  field_simp
  linarith

noncomputable def SqAnFlatLowCost : ℝ := 4 * (Real.exp 16 + 100)^2

theorem SqAnFlatLowCost_pos : 0 < SqAnFlatLowCost := by
  unfold SqAnFlatLowCost
  positivity

theorem SqAnLow_row (hc : SqAnSubgaussian c) (i : W → D → ι)
    (hs : 1 ≤ S.card) :
    SqPrProb (fun g : W → D → Ω =>
      SqAnFlatLowCost * (Fintype.card D * (S.card:ℝ)) <
      SqPrSq (SqAnCut (SqAnLowLoad i S) (SqAnSigned i (fun w => c ∘ g w) S))) ≤
      Real.exp (-(90 * Fintype.card ι)) := by
  obtain ⟨E,hE⟩ := SqAnUnitNet_exists ι
  let z (g : W → D → Ω) := SqAnCut (SqAnLowLoad i S) (SqAnSigned i (fun w => c ∘ g w) S)
  let Q : ℝ := Fintype.card D * (S.card:ℝ)
  let P (y : ι → ℝ) (g : W → D → Ω) :=
    (Real.exp 16+100)*Real.sqrt Q ≤ SqPrDot (z g) y
  refine (SqPrProb_union_le E P (r := Real.exp (-(100 * Fintype.card ι))) ?_
    (fun _ hy => SqAnLow_tail hc i hs (hE.2.1 _ hy))).trans ?_
  · intro g hg
    have hQ : 0 < Q := by unfold Q; positivity
    have hZ : 0 < SqPrSq (z g) := lt_trans (mul_pos SqAnFlatLowCost_pos hQ) hg
    obtain ⟨y,hy,hd⟩ := SqAnUnitNet_dot hE _ hZ
    refine ⟨y,hy,?_⟩
    have hb : 2 * ((Real.exp 16+100)*Real.sqrt Q) ≤ Real.sqrt (SqPrSq (z g)) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,Real.sq_sqrt hQ.le,Real.sq_sqrt hZ.le]
      change SqAnFlatLowCost * Q < SqPrSq (z g) at hg
      unfold SqAnFlatLowCost at hg
      linarith
    unfold P
    linarith
  refine (mul_le_mul_of_nonneg_right hE.1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith


end





section
open Finset
open scoped Classical BigOperators

section

variable {A D Ω W : Type*}

def SqPrLetters (g : W → D → A × Ω) : W → D → A := fun w j => (g w j).1

def SqPrCoeffs (c : Ω → ℝ) (g : W → D → A × Ω) : W → D → ℝ := fun w j => c (g w j).2

noncomputable def SqPrWord [Fintype D] (c : Ω → ℝ) (g : D → A × Ω) (x : A → ℝ) : ℝ :=
  ∑ j, c (g j).2 * x (g j).1

lemma SqPrWord_eq [Fintype D] (c : Ω → ℝ) (g : W → D → A × Ω) (w : W) (x : A → ℝ) :
    SqPrWord c (g w) x = SqPrEval (SqPrLetters g w) (SqPrCoeffs c g w) x := rfl

variable [Fintype A] [Nonempty A] [Fintype Ω] [Nonempty Ω]

lemma SqPr_one_gap {c : Ω → ℝ} (hc : SqPrLaw c) (x : A → ℝ) (G : Finset A)
    (hx : ∀ a ∈ G, |x a| ≤ 1) :
    ‖𝔼 p : A × Ω, SqPrPhase (c p.2 * x p.1)‖ ≤
      Real.exp (-(∑ a ∈ G, x a ^ 2) / (64 * Fintype.card A)) := by
  rw [SqPrExpect_pair]
  have ha : 0 < (Fintype.card A : ℝ) := by positivity
  calc
    _ ≤ 𝔼 a : A, ‖𝔼 y, SqPrPhase (c y * x a)‖ := (RCLike.norm_expect_le (K := ℂ))
    _ ≤ 𝔼 a : A, (1 - (if a ∈ G then x a ^ 2 else 0) / 64) := by
      refine expect_le_expect fun a _ => ?_
      by_cases hg : a ∈ G
      · rw [ite_eq_left hg]
        exact hc.2 _ (hx a hg)
      · rw [ite_eq_right hg, zero_div, sub_zero]
        exact (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun _ _ => (SqPrPhase_norm _).le)
    _ = -(∑ a ∈ G, x a ^ 2) / (64 * Fintype.card A) + 1 := by
      rw [expect_sub_distrib,Fintype.expect_const,← expect_div,Fintype.expect_eq_sum_div_card,
        sum_ite_mem_eq]
      ring
    _ ≤ _ := Real.add_one_le_exp _

variable [Fintype D] [DecidableEq D]

theorem SqPr_character {c : Ω → ℝ} (hc : SqPrLaw c) (x : A → ℝ) (G : Finset A)
    {s : ℝ} (hs : Fintype.card D * s^2 = (Fintype.card A : ℝ))
    (hx : ∀ a ∈ G, |s * x a| ≤ 1) :
    ‖𝔼 g : D → A × Ω, SqPrPhase (s * SqPrWord c g x)‖ ≤
      Real.exp (-(∑ a ∈ G, x a ^ 2) / 64) := by
  let f (p : A × Ω) := SqPrPhase (c p.2 * (s * x p.1))
  have he (g : D → A × Ω) : SqPrPhase (s * SqPrWord c g x) = ∏ j, f (g j) := by
    rw [SqPrWord,mul_sum,SqPrPhase_sum]
    exact prod_congr rfl fun j _ => congrArg SqPrPhase (mul_left_comm _ _ _)
  simp_rw [he]
  rw [SqPrExpect_pi_pow univ f,card_univ,norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (SqPr_one_gap hc (fun a => s * x a) G hx) (Fintype.card D)).trans ?_
  rw [← Real.exp_nat_mul]
  apply le_of_eq
  congr 1
  simp only [mul_pow,← mul_sum]
  have ha : (Fintype.card A : ℝ) ≠ 0 := by positivity
  field_simp
  rw [← hs]
  ring

lemma SqPr_cos_character {c : Ω → ℝ} (hc : SqPrLaw c) (x : A → ℝ) (G : Finset A)
    {s : ℝ} (hs : Fintype.card D * s^2 = (Fintype.card A : ℝ))
    (hx : ∀ a ∈ G, |s * x a| ≤ 1) (offset : ℝ) :
    (𝔼 g : D → A × Ω, Real.cos (offset + s * SqPrWord c g x)) ≤
      Real.exp (-(∑ a ∈ G, x a ^ 2) / 64) := by
  simp_rw [← SqPrPhase_re]
  rw [← Complex.re_expect]
  refine (Complex.re_le_norm _).trans ?_
  simp_rw [SqPrPhase_add]
  rw [← mul_expect, norm_mul, SqPrPhase_norm, one_mul]
  exact SqPr_character hc x G hs hx

end
end


section
open Finset

open scoped Classical BigOperators

variable {ι W D Ω : Type*} [Fintype W] [DecidableEq W] [Fintype ι] [Nonempty ι]
    [Fintype D] [DecidableEq D] [Nonempty D] [Fintype Ω] [Nonempty Ω]
    {h n : ℕ} {c : Ω → ℝ}

def SqAnLowUniform (h : ℕ) (i : W → D → ι) (c : W → D → ℝ) : Prop :=
  ∀ S : Finset W, 1 ≤ S.card → S.card * h ≤ Fintype.card ι →
    SqPrSq (SqAnCut (SqAnLowLoad i S) (SqAnSigned i c S)) ≤
      SqAnFlatLowCost * (Fintype.card D * (S.card:ℝ))

theorem SqAnLow_n (hc : SqAnSubgaussian c) (i : W → D → ι)
    (hN : (Fintype.card W:ℝ) ≤ Real.exp h) (hn : 1 ≤ n) :
    SqPrProb (fun g : W → D → Ω => ∃ S : Finset W, S.card = n ∧
      S.card*h ≤ Fintype.card ι ∧
      SqAnFlatLowCost * (Fintype.card D * (S.card:ℝ)) <
      SqPrSq (SqAnCut (SqAnLowLoad i S) (SqAnSigned i (fun w => c ∘ g w) S))) ≤
      Real.exp (-(89 * Fintype.card ι)) := by
  by_cases hn' : n*h ≤ Fintype.card ι
  · let P (S : Finset W) (g : W → D → Ω) :=
      SqAnFlatLowCost * (Fintype.card D * (S.card:ℝ)) <
        SqPrSq (SqAnCut (SqAnLowLoad i S) (SqAnSigned i (fun w => c ∘ g w) S))
    refine (SqPrProb_union_le (powersetCard n univ) P
      (r:=Real.exp (-(90 * Fintype.card ι))) ?_ ?_).trans ?_
    · rintro g ⟨S,hs,_,hb⟩
      exact ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hs⟩,hb⟩
    · intro S hs
      exact SqAnLow_row hc i (by rw [(mem_powersetCard.mp hs).2]; exact hn)
    rw [card_powersetCard,card_univ]
    refine (mul_le_mul_of_nonneg_right (SqAnChoose hN) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [show (n:ℝ)*h ≤ Fintype.card ι by exact_mod_cast hn']
  · rw [SqPrProb_empty]
    · exact (Real.exp_pos _).le
    · rintro g ⟨S,rfl,hs,_⟩
      exact hn' hs

theorem SqAnLowUniform_bound (hc : SqAnSubgaussian c) (i : W → D → ι)
    (hN : (Fintype.card W:ℝ) ≤ Real.exp h) :
    SqPrProb (fun g : W → D → Ω => ¬ SqAnLowUniform h i (fun w => c ∘ g w)) ≤
      Fintype.card W * Real.exp (-(89 * Fintype.card ι)) := by
  let P (n : ℕ) (g : W → D → Ω) := ∃ S : Finset W, S.card = n ∧
    S.card*h ≤ Fintype.card ι ∧
    SqAnFlatLowCost * (Fintype.card D * (S.card:ℝ)) <
    SqPrSq (SqAnCut (SqAnLowLoad i S) (SqAnSigned i (fun w => c ∘ g w) S))
  refine (SqPrProb_union_le (Icc 1 (Fintype.card W)) P
    (r:=Real.exp (-(89 * Fintype.card ι))) ?_
    (fun n hn => SqAnLow_n hc i hN (mem_Icc.mp hn).1)).trans ?_
  · intro g hg
    unfold SqAnLowUniform at hg
    push Not at hg
    obtain ⟨S,hs,hh,hbad⟩ := hg
    exact ⟨S.card,mem_Icc.mpr ⟨hs,card_le_univ _⟩,S,rfl,hh,hbad⟩
  simp [Nat.card_Icc]

def SqAnArraySplit (W D ι Ω : Type*) :
    (W → D → ι × Ω) ≃ ((W → D → ι) × (W → D → Ω)) where
  toFun g := (fun w j => (g w j).1,fun w j => (g w j).2)
  invFun p w j := (p.1 w j,p.2 w j)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Nonempty D] in
theorem SqAnArray_bound (P : (W → D → ι) → Prop) (Q : (W → D → ι) → (W → D → Ω) → Prop)
    {b : ℝ} (hb : ∀ i, SqPrProb (fun g => ¬ Q i g) ≤ b) :
    SqPrProb (fun g : W → D → ι × Ω =>
      ¬ (P (SqPrLetters g) ∧ Q (SqPrLetters g) (fun w j => (g w j).2))) ≤
      SqPrProb (fun i => ¬ P i) + b := by
  let F (p : (W → D → ι) × (W → D → Ω)) : ℝ :=
    SqAnInd (¬(P p.1 ∧ Q p.1 p.2))
  have he : SqPrProb (fun g : W → D → ι × Ω =>
      ¬ (P (SqPrLetters g) ∧ Q (SqPrLetters g) (fun w j => (g w j).2))) = 𝔼 p, F p :=
    Fintype.expect_equiv (SqAnArraySplit W D ι Ω) _ _
      (fun _ => rfl)
  rw [he,SqPrExpect_pair,SqPrProb]
  have hpos : 0 ≤ b := (SqPrProb_nonneg _).trans (hb (Classical.arbitrary _))
  have hi (i : W → D → ι) :
      (𝔼 g, F (i,g)) ≤ SqAnInd (¬P i) + b := by
    by_cases hp : P i
    · rw [SqAnInd_false (not_not.mpr hp),zero_add]
      simp only [F,hp,true_and]
      exact hb i
    simp [F,hp,hpos,SqAnInd]
  refine (expect_le_expect (s:=univ) (fun i _ => hi i)).trans ?_
  rw [expect_add_distrib,Fintype.expect_const]
  exact le_rfl

def SqAnFlatEvent (h : ℕ) (i : W → D → ι) (c : W → D → ℝ) : Prop :=
  SqAnOccupancy h i ∧ SqAnLowUniform h i c

noncomputable def SqAnFlatError (d N h : ℕ) : ℝ :=
  (d:ℝ) * N * ((h:ℝ)+2) * Real.exp (-(5*h)) + N * Real.exp (-(89 * (d:ℝ)))

theorem SqAnFlatEvent_bound (hc : SqAnSubgaussian c)
    (hd : (Fintype.card ι:ℝ) ≤ Real.exp h) (hN : (Fintype.card W:ℝ) ≤ Real.exp h) :
    SqPrProb (fun g : W → D → ι × Ω =>
      ¬ SqAnFlatEvent h (SqPrLetters g) (SqPrCoeffs c g)) ≤
      SqAnFlatError (Fintype.card ι) (Fintype.card W) h :=
  (SqAnArray_bound (SqAnOccupancy h) (fun i g => SqAnLowUniform h i (fun w => c ∘ g w))
    (fun i => SqAnLowUniform_bound hc i hN)).trans
    (add_le_add_left (SqAnOccupancy_bound hd hN) _)


end


section
open Finset

open scoped Classical BigOperators

variable {ι W D : Type*} [Fintype ι] [Fintype D]
    {i : W → D → ι} {c : W → D → ℝ} {S : Finset W} {h : ℕ}
    {x : ι → ℝ} {u δ : ℝ}

noncomputable def SqAnLight (i : W → D → ι) (S : Finset W) (h : ℕ) : Finset ι :=
  univ.filter (fun a => a ∈ SqAnLowLoad i S ∨ SqAnLoad i S a ≤ h)

noncomputable def SqAnFlatEnergy : ℝ := SqAnFlatLowCost + 13

theorem SqAnFlatEnergy_pos : 0 < SqAnFlatEnergy := by
  unfold SqAnFlatEnergy
  linarith [SqAnFlatLowCost_pos]

theorem SqAnLight_mass (hf : SqAnFlatEvent h i c) (hc : ∀ w j, |c w j| ≤ 1)
    (hh : 1 ≤ h) (hq : 2*(h:ℝ)^4 ≤ Fintype.card D)
    (hs : 1 ≤ S.card) (hs' : S.card*h ≤ Fintype.card ι) :
    SqPrSq (SqAnCut (SqAnLight i S h) (SqAnSigned i c S)) ≤
      SqAnFlatEnergy * (Fintype.card D * (S.card:ℝ)) := by
  let I := SqAnLight i S h
  let J := I.filter (fun a => a ∉ SqAnLowLoad i S)
  have hj : ∀ a ∈ J, a ∉ SqAnLowLoad i S := fun _ ha => (mem_filter.mp ha).2
  have hm : ∀ a ∈ J, SqAnLoad i S a ≤ h := by
    intro a ha
    exact ((mem_filter.mp (mem_filter.mp ha).1).2).resolve_left (hj a ha)
  have hmed := SqAnOccupancy_medium hf.1 hs hh hq hj hm
  have hlow := hf.2 S hs hs'
  rw [SqAnCut_sq] at hlow ⊢
  rw [SqAnFlatEnergy,add_mul,← sum_filter_add_sum_filter_not I (fun a => a ∈ SqAnLowLoad i S)]
  apply add_le_add
  · exact (sum_le_sum_of_subset_of_nonneg (fun _ ha => (mem_filter.mp ha).2)
      (fun _ _ _ => sq_nonneg _)).trans hlow
  · refine (sum_le_sum ?_).trans hmed
    intro a _
    exact sq_le_sq.mpr ((SqAnSigned_load i hc S a).trans (le_abs_self _))

theorem SqAnHeavy_dot (hf : SqAnOccupancy h i) (hc : ∀ w j, |c w j| ≤ 1)
    (hs : 1 ≤ S.card) (hu : 0 ≤ u) (hx : ∀ a, |x a| ≤ u) :
    SqPrDot (SqAnSigned i c S) x ≤
      SqPrDot (SqAnCut (SqAnLight i S h) (SqAnSigned i c S)) x + h*S.card*u := by
  let I := SqAnLight i S h
  have hj (a : ι) (ha : a ∈ Iᶜ) : a ∉ SqAnLowLoad i S ∧ h ≤ SqAnLoad i S a := by
    have hu : ¬(a ∈ SqAnLowLoad i S ∨ SqAnLoad i S a ≤ h) :=
      fun hb => (mem_compl.mp ha) (mem_filter.mpr ⟨mem_univ _,hb⟩)
    exact ⟨fun hb => hu (Or.inl hb),le_of_not_ge (fun hb => hu (Or.inr hb))⟩
  have he := SqAnOccupancy_high hf hs (fun a ha => (hj a ha).1) (fun a ha => (hj a ha).2)
  have he' : ∑ a ∈ Iᶜ, SqAnSigned i c S a * x a ≤ (h:ℝ)*S.card*u := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he hu)
    rw [sum_mul]
    refine sum_le_sum (fun a _ => (le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul (SqAnSigned_load i hc S a) (hx a) (abs_nonneg _) (Nat.cast_nonneg _)
  simp only [SqPrDot,SqAnCut,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [← sum_add_sum_compl I]
  exact add_le_add_right he' _

theorem SqAnFlatMass (hf : SqAnFlatEvent h i c) (hc : ∀ w j, |c w j| ≤ 1)
    (hh : 1 ≤ h) (hq : 2*(h:ℝ)^4 ≤ Fintype.card D)
    (hs : 1 ≤ S.card) (hs' : S.card*h ≤ Fintype.card ι)
    (hu : 0 ≤ u) (hx : ∀ a, |x a| ≤ u) (hu' : h*u ≤ δ/2) (hd : 0 < δ)
    (hp : ∀ w ∈ S, δ ≤ SqPrEval (i w) (c w) x) :
    (S.card:ℝ) ≤ (4*SqAnFlatEnergy/δ^2) * Fintype.card D * SqPrSq x := by
  have hl := SqAnLight_mass hf hc hh hq hs hs'
  have hcs := (SqPrDot_cs _ x).trans (mul_le_mul_of_nonneg_right hl (SqPrSq_nonneg x))
  have he := SqAnHeavy_dot hf.1 hc hs hu hx
  rw [SqAnSigned_eval] at he
  have hp' := (sum_le_sum hp).trans he
  rw [sum_const,nsmul_eq_mul] at hp'
  have hb : (S.card:ℝ)*δ/2 ≤
      SqPrDot (SqAnCut (SqAnLight i S h) (SqAnSigned i c S)) x := by
    linarith [mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α:=ℝ) S.card)]
  have he' := (pow_le_pow_left₀ (by positivity) hb 2).trans hcs
  field_simp
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < S.card by positivity)
  linarith


end


section
open Finset

open scoped Classical

variable {ι κ : Type*} [Fintype ι]



def SqAnRobust (R : κ → ι → ℤ) (Z : ℕ) (C : ℝ) : Prop :=
  ∀ a : ι → UnitAddCircle, (∀ j, SqAnDot (R j) a = 0) →
    ∀ s : Finset ι, s.card ≤ Z → SqAnMass a ≤ C * ∑ i ∈ sᶜ, ‖a i‖^2

def SqAnRealRobust (R : κ → ι → ℤ) (Z : ℕ) (C : ℝ) : Prop :=
  ∀ a : ι → ℝ, (∀ j, SqAnDot (R j) a = 0) →
    ∀ s : Finset ι, s.card ≤ Z → ∑ i, (a i)^2 ≤ C * ∑ i ∈ sᶜ, (a i)^2



def SqAnGenuine (R : κ → ι → ℤ) (n : κ → ℤ) (Q : ℕ) (a : SqAnPhase ι) : Prop :=
  ∀ j, SqAnDot (R j) a.1 = n j • (Q • a.2.1)

variable {R : κ → ι → ℤ} {n : κ → ℤ} {Q Z : ℕ} {C δ : ℝ} {a b : SqAnPhase ι}
    {r : ι → ℝ}

theorem SqAnGenuine_sub (ha : SqAnGenuine R n Q a) (hb : SqAnGenuine R n Q b) :
    SqAnGenuine R n Q (a-b) := by
  intro j
  change SqAnDot (R j) (a.1-b.1) = n j • (Q • (a.2.1-b.2.1))
  rw [SqAnDot_sub, ha, hb, smul_sub, smul_sub]

theorem SqAnGenuine_adjust (ha : SqAnGenuine R n Q a)
    (hr : ∀ j, SqAnDot (R j) r = (n j : ℝ)) {e : ℝ}
    (he : SqAnMod e = Q • a.2.1) (j : κ) :
    SqAnDot (R j) (a.1 - SqAnMod ∘ (e • r)) = 0 := by
  rw [SqAnDot_sub, ha, ← SqAnDot_mod, SqAnDot_scale, hr,
    mul_comm, SqAnMod_zsmul, he, sub_self]

theorem SqAnRobust_real (h : SqAnRobust R Z C) : SqAnRealRobust R Z C := by
  intro x hx s hs
  let L : ℝ := ∑ i, |x i|
  have hL : 0 ≤ L := sum_nonneg (fun _ _ => abs_nonneg _)
  let c := (2*L+1)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hsmall (i : ι) : |c * x i| ≤ 1/2 := by
    have hl : |x i| ≤ L := single_le_sum (f:=fun i => |x i|)
      (fun _ _ => abs_nonneg _) (mem_univ i)
    rw [abs_mul, abs_of_pos hc]
    unfold c
    rw [inv_mul_le_iff₀ (by linarith : 0 < 2*L+1)]
    linarith
  let y := SqAnMod ∘ (c • x)
  have hy (j : κ) : SqAnDot (R j) y = 0 := by
    unfold y
    rw [← SqAnDot_mod, SqAnDot_scale, hx, mul_zero, map_zero]
  have he (i : ι) : ‖y i‖^2 = c^2 * (x i)^2 := by
    change ‖SqAnMod (c*x i)‖^2 = _
    rw [SqAnMod_short (hsmall i), sq_abs, mul_pow]
  have hh := h y hy s hs
  unfold SqAnMass at hh
  simp_rw [he] at hh
  rw [← mul_sum, ← mul_sum, mul_left_comm C] at hh
  exact le_of_mul_le_mul_left hh (sq_pos_of_pos hc)

theorem SqAnMass_compare (a b : ι → UnitAddCircle) (h : ∀ i, ‖a i - b i‖ ≤ δ)
    (s : Finset ι) :
    ∑ i ∈ s, ‖a i‖^2 ≤ 2*((∑ i ∈ s, ‖b i‖^2) + Fintype.card ι * δ^2) := by
  have hi (i : ι) : ‖a i‖^2 ≤ 2*(‖b i‖^2 + δ^2) := by
    have he := SqAnSq_sub (b i) (b i - a i)
    rw [sub_sub_cancel, norm_sub_rev] at he
    exact he.trans (by linarith [pow_le_pow_left₀ (norm_nonneg _) (h i) 2])
  refine (sum_le_sum (s:=s) (fun i _ => hi i)).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
  have hc : (s.card:ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ s
  gcongr

theorem SqAnRobust_near (h : SqAnRobust R Z C) (hC : 1 ≤ C)
    (ha : SqAnGenuine R n Q a)
    (hr : ∀ j, SqAnDot (R j) r = (n j : ℝ)) (hb : ∀ i, |r i| ≤ 1)
    (he : ‖Q • a.2.1‖ ≤ δ) (s : Finset ι) (hs : s.card ≤ Z) :
    SqAnMass a.1 ≤ 4*C*(∑ i ∈ sᶜ, ‖a.1 i‖^2) + 6*C*(Fintype.card ι * δ^2) := by
  let e := SqAnCenter (Q • a.2.1)
  let b := a.1 - SqAnMod ∘ (e • r)
  have hnear (i : ι) : ‖a.1 i - b i‖ ≤ δ := by
    change ‖a.1 i - (a.1 i - SqAnMod (e*r i))‖ ≤ _
    rw [sub_sub_cancel]
    refine (SqAnMod_norm _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb i)).trans
      ((SqAnCenter_abs _).trans_le he)
  have hnear' (i : ι) : ‖b i - a.1 i‖ ≤ δ := by rw [norm_sub_rev]; exact hnear i
  have he₁ := SqAnMass_compare _ _ hnear univ
  have he₂ := SqAnMass_compare _ _ hnear' sᶜ
  have he₃ := h b (SqAnGenuine_adjust ha hr (SqAnCenter_mod _)) s hs
  unfold SqAnMass at *
  have ht := mul_le_mul_of_nonneg_left he₂ (show 0 ≤ C by linarith)
  have hu := mul_le_mul_of_nonneg_right hC (show 0 ≤ Fintype.card ι * δ^2 by positivity)
  linarith

end


section
open Finset

open scoped Classical

variable {ι κ : Type*} [Fintype ι] {R : κ → ι → ℤ} {n : κ → ℤ}
    {Q : ℕ} {a : SqAnPhase ι} {b r x : ι → ℝ} {l t u G γ δ : ℝ}


def SqAnLift (R : κ → ι → ℤ) (b : ι → ℝ) (a : SqAnPhase ι)
    (x : ι → ℝ) (l t : ℝ) : Prop :=
  (∀ j, SqAnDot (R j) x = 0) ∧ (∀ i, SqAnMod (x i + l*b i) = a.1 i) ∧
  SqAnMod l = a.2.1 ∧ SqAnMod t = a.2.2

def SqAnShortLift (R : κ → ι → ℤ) (b : ι → ℝ) (u G γ δ : ℝ)
    (a : SqAnPhase ι) : Prop :=
  ∃ (x : ι → ℝ) (l t : ℝ), SqAnLift R b a x l t ∧
    (∀ i, |x i| ≤ u) ∧ ∑ i, (x i)^2 ≤ G ∧ |l| ≤ γ ∧ |t| ≤ δ


theorem SqAnLift_eval (h : SqAnLift R b a x l t) (w : ι → ℤ) (z g : ℤ) :
    SqAnMod (SqAnDot w x + ((z:ℝ) + SqAnDot w b)*l + g*t) =
      SqAnDot w a.1 + z • a.2.1 + g • a.2.2 := by
  have he : SqAnMod ∘ (x + l • b) = a.1 := funext h.2.1
  have hh : SqAnDot w x + ((z:ℝ) + SqAnDot w b)*l + g*t =
      SqAnDot w (x + l • b) + z*l + g*t := by
    rw [SqAnDot_add, SqAnDot_scale]
    ring
  rw [hh,map_add,map_add,SqAnDot_mod,he,SqAnMod_zsmul,SqAnMod_zsmul,h.2.2.1,h.2.2.2]

theorem SqAnLift_word (h : SqAnLift R b a x l t) (w : ι → ℤ) (z : ℤ) :
    SqAnMod (SqAnDot w x + ((z:ℝ) + SqAnDot w b)*l + t) = SqAnValue w z a := by
  simpa only [Int.cast_one, one_mul, one_smul, SqAnValue] using SqAnLift_eval h w z 1


theorem SqAnLength_sq (w : ι → ℤ) : SqAnLength w ≤ ∑ i, (w i:ℝ)^2 := by
  apply sum_le_sum
  intro i _
  rw [Int.norm_eq_abs]
  by_cases hw : w i = 0
  · simp [hw]
  have h : 1 ≤ |(w i:ℝ)| := by exact_mod_cast Int.one_le_abs hw
  nlinarith [sq_abs (w i:ℝ)]

theorem SqAnMod_integral_small {v : ℝ} (h : SqAnMod v = 0) (hv : |v| < 1) : v = 0 := by
  obtain ⟨z,rfl⟩ := SqAnMod_zero.mp h
  by_contra hn
  have hz : z ≠ 0 := fun h => hn (by rw [h,Int.cast_zero])
  have : 1 ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hz
  linarith

theorem SqAnLift_of_short (ha : SqAnGenuine R n Q a)
    (hr : ∀ j, SqAnDot (R j) r = (n j : ℝ)) (hb : ∀ i, |r i| ≤ 1)
    (hR : ∀ j, SqAnLength (R j) * (u + Q*γ) < 1)
    (hmain : ∀ i, ‖a.1 i‖ ≤ u) (hmass : SqAnMass a.1 ≤ G)
    (hθ : ‖a.2.1‖ ≤ γ) (hτ : ‖a.2.2‖ ≤ δ) :
    SqAnShortLift R ((Q:ℝ) • r) (u+Q*γ) (2*(G + Fintype.card ι * (Q*γ)^2)) γ δ a := by
  let l := SqAnCenter a.2.1
  let t := SqAnCenter a.2.2
  let e := (Q:ℝ)*l
  let y (i : ι) := SqAnCenter (a.1 i)
  let x := y - e • r
  have hl : |l| ≤ γ := (SqAnCenter_abs _).trans_le hθ
  have he : SqAnMod e = Q • a.2.1 := by
    unfold e l
    rw [SqAnMod_nsmul, SqAnCenter_mod]
  have her (i : ι) : |e * r i| ≤ Q*γ := by
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (hb i)).trans ?_
    unfold e
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  have hy (i : ι) : |y i| = ‖a.1 i‖ := SqAnCenter_abs _
  have hx (i : ι) : |x i| ≤ u + Q*γ :=
    (abs_sub (y i) (e*r i)).trans (add_le_add ((hy i).trans_le (hmain i)) (her i))
  have hmod : SqAnMod ∘ x = a.1 - SqAnMod ∘ (e • r) := by
    funext i
    change SqAnMod (SqAnCenter (a.1 i) - e*r i) = a.1 i - SqAnMod (e*r i)
    rw [map_sub, SqAnCenter_mod]
  refine ⟨x,l,t,⟨?_,?_,SqAnCenter_mod _,SqAnCenter_mod _⟩,hx,?_,hl,
    (SqAnCenter_abs _).trans_le hτ⟩
  · intro j
    apply SqAnMod_integral_small
    · rw [SqAnDot_mod,hmod]
      exact SqAnGenuine_adjust ha hr he j
    rw [← Real.norm_eq_abs]
    exact (SqAnDot_norm _ _ (fun i => (Real.norm_eq_abs _).trans_le (hx i))).trans_lt (hR j)
  · intro i
    change SqAnMod (y i - ((Q:ℝ)*l) * r i + l*((Q:ℝ)*r i)) = _
    rw [show y i - ((Q:ℝ)*l) * r i + l*((Q:ℝ)*r i) = y i by ring]
    exact SqAnCenter_mod _
  · have hh (i : ι) : (x i)^2 ≤ 2*(‖a.1 i‖^2 + (Q*γ)^2) := by
      change (y i - e*r i)^2 ≤ _
      have hh₁ := pow_le_pow_left₀ (abs_nonneg _) (her i) 2
      rw [sq_abs] at hh₁
      rw [← hy i, sq_abs]
      nlinarith [sq_nonneg (y i + e*r i)]
    refine (sum_le_sum (s:=univ) (fun i _ => hh i)).trans ?_
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add_left hmass _) (by norm_num)

end


section
open Finset

open scoped Classical

variable {ι κ I X : Type*} [Fintype ι] {R : κ → ι → ℤ}
    {w : I → ι → ℤ} {z : I → ℤ} {T : Finset I} {x b : ι → ℝ}
    {u G C E γ δ s : ℝ} {a : SqAnPhase ι}



def SqAnFlat (w : I → ι → ℤ) (T : Finset I) (u G δ C : ℝ) : Prop :=
  ∀ x : ι → ℝ, (∀ i, |x i| ≤ u) → ∑ i, (x i)^2 ≤ G →
    ∑ i ∈ T, SqAnInd (δ ≤ |SqAnDot (w i) x|) ≤ C * ∑ i, (x i)^2

theorem SqAnFlat_sub (h : SqAnFlat w T u G δ C) {S : Finset I} (hs : S ⊆ T) :
    SqAnFlat w S u G δ C := by
  intro x hx hh
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => SqAnInd_nonneg _)).trans (h x hx hh)

theorem SqAnFlat_mono (h : SqAnFlat w T u G δ C) {u' G' δ' C' : ℝ}
    (hu : u' ≤ u) (hg : G' ≤ G) (hd : δ ≤ δ') (hc : C ≤ C') :
    SqAnFlat w T u' G' δ' C' := by
  intro x hx hh
  refine le_trans ?_ ((h x (fun i => (hx i).trans hu) (hh.trans hg)).trans
    (mul_le_mul_of_nonneg_right hc (sum_nonneg (fun _ _ => sq_nonneg _))))
  exact sum_le_sum (fun _ _ => SqAnInd_mono (fun he => hd.trans he))

theorem SqAnStrip_one (t : ℝ) (b : UnitAddCircle) :
    SqAnInd (1/100 < ‖b‖) ≤ 40000 * ‖SqAnMod t + b‖^2 +
      SqAnInd (1/200 ≤ |t|) := by
  by_cases h : 1/100 < ‖b‖
  · rw [SqAnInd_true h]
    by_cases h' : 1/200 ≤ |t|
    · rw [SqAnInd_true h']; nlinarith [sq_nonneg ‖SqAnMod t + b‖]
    rw [SqAnInd_false h']
    have hh := norm_sub_le (SqAnMod t + b) (SqAnMod t)
    rw [add_sub_cancel_left] at hh
    have hu : 1/200 < ‖SqAnMod t + b‖ := by linarith [SqAnMod_norm t]
    nlinarith
  · rw [SqAnInd_false h]
    exact add_nonneg (by positivity) (SqAnInd_nonneg _)

theorem SqAnStrip_total (h : SqAnFlat w T u G (1/200) C)
    (hs : ∀ i, ‖a.1 i‖ ≤ u) (hg : SqAnMass a.1 ≤ G) :
    ∑ i ∈ T, SqAnInd (1/100 < ‖z i • a.2.1 + a.2.2‖) ≤
      40000 * SqAnLevel w z T a + C*SqAnMass a.1 := by
  let y (i : ι) := SqAnCenter (a.1 i)
  have hy : ∀ i, |y i| ≤ u := fun i => (SqAnCenter_abs _).trans_le (hs i)
  have he : ∑ i, (y i)^2 = SqAnMass a.1 := by
    unfold SqAnMass
    exact sum_congr rfl fun i _ => by rw [← sq_abs, show |y i| = _ from SqAnCenter_abs (a.1 i)]
  have he' : SqAnMod ∘ y = a.1 := funext (fun _ => SqAnCenter_mod _)
  have hi (i : I) := SqAnStrip_one (SqAnDot (w i) y) (z i • a.2.1 + a.2.2)
  simp_rw [SqAnDot_mod,he',← add_assoc] at hi
  have hm := sum_le_sum (s:=T) (fun i _ => hi i)
  rw [sum_add_distrib, ← mul_sum] at hm
  have hh := h y hy (he.trans_le hg)
  rw [he] at hh
  exact hm.trans (add_le_add_right hh _)



def SqAnStripBudget (w : I → ι → ℤ) (T : Finset I) (u G E s : ℝ) : Prop :=
  (T.card:ℝ) ≤ s ∨ ∃ C : ℝ, 0 ≤ C ∧ SqAnFlat w T u G (1/200) C ∧ 160000*E + C*G ≤ s

theorem SqAnStrip_diff {a b : SqAnPhase ι} (h : SqAnStripBudget w T u G E s)
    (ha : SqAnLevel w z T a ≤ E) (hb : SqAnLevel w z T b ≤ E)
    (hs : ∀ i, ‖a.1 i - b.1 i‖ ≤ u) (hg : SqAnMass (a.1 - b.1) ≤ G) :
    ∑ i ∈ T, SqAnInd (1/100 < ‖z i • (a.2.1-b.2.1) + (a.2.2-b.2.2)‖) ≤ s := by
  rcases h with h | ⟨C,hC,hf,hu⟩
  · refine le_trans (sum_le_sum (fun _ _ => SqAnInd_le _)) ?_
    simpa using h
  have hlev : SqAnLevel w z T (a-b) ≤ 4*E :=
    (SqAnLevel_sub _ _ _ _ _).trans (by linarith)
  refine (SqAnStrip_total (a:=a-b) (z:=z) hf hs hg).trans ?_
  have hmul := mul_le_mul_of_nonneg_left hg hC
  change C * SqAnMass (a-b).1 ≤ C * G at hmul
  linarith


theorem SqAnLift_spikes (h : SqAnFlat w T u G (1/200) C) (hC : 0 ≤ C)
    (hx : ∀ i, |x i| ≤ u) (he : ∑ i, (x i)^2 ≤ G)
    {l t : ℝ} (hl : |l| ≤ γ) (ht : |t| ≤ δ)
    (hz : ∀ i ∈ T, |(z i:ℝ)+SqAnDot (w i) b| *γ + δ ≤ 1/5) :
    ∑ i ∈ T, SqAnInd (1/4 ≤
      |SqAnDot (w i) x + ((z i:ℝ)+SqAnDot (w i) b)*l + t|) ≤ C*G := by
  refine le_trans ?_ ((h x hx he).trans (mul_le_mul_of_nonneg_left he hC))
  apply sum_le_sum
  intro i hi
  apply SqAnInd_mono
  intro he'
  let A := SqAnDot (w i) x
  let B := (z i:ℝ)+SqAnDot (w i) b
  change 1/4 ≤ |A+B*l+t| at he'
  change 1/200 ≤ |A|
  have hh : |B*l| ≤ |B| *γ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hl (abs_nonneg _)
  have hh' : |B| *γ+δ ≤ 1/5 := hz i hi
  linarith [abs_add_le A (B*l), abs_add_le (A+B*l) t]

end


section
open Finset

open scoped Classical

variable {ι X : Type*} [Fintype ι] {L S N : ℕ} {u G δ : ℝ}



theorem SqAnCover_sparse (s : X → Finset ι) (h : ∀ x, (s x).card ≤ S) :
    SqAnCover ((Fintype.card ι + 1)^S) (fun x y => s x = s y) := by
  have he (x : X) : Nonempty (↥(s x) ↪ Fin S) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h x)
  let e (x : X) := Classical.choice (he x)
  let f (x : X) (j : Fin S) : Option ι :=
    if h : ∃ i, e x i = j then some h.choose.val else none
  have hf (x : X) (i : ι) : i ∈ s x ↔ ∃ j, f x j = some i := by
    constructor
    · intro hi
      let v : s x := ⟨i,hi⟩
      have hh : ∃ b, e x b = e x v := ⟨v,rfl⟩
      refine ⟨e x v, ?_⟩
      dsimp only [f]
      rw [dite_eq_left hh, (e x).injective hh.choose_spec]
    · rintro ⟨j,hj⟩
      dsimp only [f] at hj
      split at hj
      next h' =>
        rw [← Option.some.inj hj]
        exact h'.choose.prop
      next => contradiction
  have hh : ∀ x y, f x = f y → s x = s y := by
    intro x y heq
    ext i
    rw [hf,hf,heq]
  simpa only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin] using
    (SqAnCover_codes f (R:= fun x y => s x = s y) hh)

noncomputable def SqAnHeavy (u : ℝ) (x : ι → UnitAddCircle) :=
  univ.filter (fun i => u < ‖x i‖)

theorem SqAnHeavy_card (x : ι → UnitAddCircle) (hu : 0 < u)
    (hx : SqAnMass x ≤ G) (hg : G < ((S:ℝ)+1) * u^2) :
    (SqAnHeavy u x).card ≤ S := by
  have h (i : ι) (hi : i ∈ SqAnHeavy u x) : u^2 ≤ ‖x i‖^2 :=
    pow_le_pow_left₀ hu.le (le_of_lt (mem_filter.mp hi).2) 2
  have he := sum_le_sum h
  rw [sum_const, nsmul_eq_mul] at he
  have h' := (sum_le_sum_of_subset_of_nonneg (f := fun i => ‖x i‖^2)
    (subset_univ (SqAnHeavy u x)) (fun _ _ _ => sq_nonneg _))
  have hs := lt_of_mul_lt_mul_right (he.trans_lt (h'.trans_lt (hx.trans_lt hg))) (sq_nonneg u)
  have hs' : (SqAnHeavy u x).card < S+1 := by exact_mod_cast hs
  omega

theorem SqAnHeavy_cover (x : X → ι → UnitAddCircle)
    (hu : 0 < u) (hL : 1 < L*u)
    (hh : ∀ t, (SqAnHeavy u (x t)).card ≤ S) :
    SqAnCover ((Fintype.card ι * L + 1)^S)
      (fun p q => ∀ i, ‖x p i - x q i‖ ≤ 2*u) := by
  obtain ⟨c,hc⟩ := SqAnCircleMesh id hu hL
  let a (p : X) := (SqAnHeavy u (x p)).image (fun i => (i,c (x p i)))
  have ha (p : X) : (a p).card ≤ S := card_image_le.trans (hh p)
  have he (p : X) (i : ι) (v : Fin L) :
      (i,v) ∈ a p ↔ u < ‖x p i‖ ∧ c (x p i) = v := by
    simp [a, SqAnHeavy]
  have hcov := SqAnCover_sparse a ha
  rw [Fintype.card_prod, Fintype.card_fin] at hcov
  refine SqAnCover_mono hcov le_rfl ?_
  intro p q hpq i
  have h₁ : ∀ v, u < ‖x p i‖ ∧ c (x p i) = v ↔ u < ‖x q i‖ ∧ c (x q i) = v :=
    fun v => by rw [← he, ← he, hpq]
  by_cases h : u < ‖x p i‖
  · have hh := ((h₁ _).mp ⟨h,rfl⟩).2
    exact (hc _ _ hh.symm).trans (by linarith)
  have h' : ¬u < ‖x q i‖ := fun hl => h ((h₁ _).mpr ⟨hl,rfl⟩).1
  exact (norm_sub_le _ _).trans (by linarith)



theorem SqAnHeavy_refine {a : X → SqAnPhase ι}
    (h : SqAnCover N (fun x y =>
      SqAnMass ((a x).1 - (a y).1) ≤ G ∧ ‖(a x).2.2 - (a y).2.2‖ ≤ δ))
    (hu : 0 < u) (hL : 1 < L*u) (hg : G < ((S:ℝ)+1)*u^2) :
    SqAnCover (N*((Fintype.card ι * L + 1)^S))
      (fun x y => SqAnMass ((a x).1 - (a y).1) ≤ G ∧
        (∀ i, ‖(a x).1 i - (a y).1 i‖ ≤ 2*u) ∧ ‖(a x).2.2 - (a y).2.2‖ ≤ δ) := by
  apply SqAnCover_refine h
  intro T hT
  by_cases ht : T.Nonempty
  · obtain ⟨p,hp⟩ := ht
    let x (t : T) := (a t).1 - (a p).1
    have hh (t : T) := SqAnHeavy_card (x t) hu (hT t t.prop p hp).1 hg
    refine SqAnCover_mono (SqAnHeavy_cover x hu hL hh) le_rfl ?_
    intro r s hrs
    refine ⟨(hT _ r.prop _ s.prop).1, fun i => ?_, (hT _ r.prop _ s.prop).2⟩
    simpa only [x, Pi.sub_apply, sub_sub_sub_cancel_right] using hrs i
  · have hn (x : T) : False := ht ⟨x,x.prop⟩
    exact ⟨fun x => (hn x).elim, fun x => (hn x).elim⟩

end


section
open Finset

open scoped Classical

variable {ι κ : Type*} [Fintype ι] {R : κ → ι → ℤ} {n : κ → ℤ} {Q Z k : ℕ}
    {B C H δ : ℝ} {a : SqAnPhase ι} {r : ι → ℝ}


noncomputable def SqAnDelete (u : ℝ) (x : ι → UnitAddCircle) :=
  univ.filter (fun i => 1/2 < u * ‖x i‖)

theorem SqAnDelete_mass (u : ℝ) (x : ι → UnitAddCircle) :
    ((SqAnDelete u x).card:ℝ) ≤ 4 * (u^2 * SqAnMass x) := by
  let s := SqAnDelete u x
  have hh (i : ι) (hi : i ∈ s) : (1:ℝ) ≤ 4 * (u^2 * ‖x i‖^2) := by
    have hu := (mem_filter.mp hi).2
    rw [← mul_pow]
    nlinarith
  have he := sum_le_sum hh
  rw [sum_const, nsmul_eq_mul, mul_one, ← mul_sum, ← mul_sum] at he
  refine he.trans ?_
  unfold SqAnMass
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
    (sq_nonneg _)) (by norm_num)

theorem SqAnDelete_cap (B : ℝ) (x : ι → UnitAddCircle) :
    ((SqAnDelete B x).card:ℝ) ≤ 4 * SqAnCap B x := by
  let s := SqAnDelete B x
  have hh (i : ι) (hi : i ∈ s) : (1:ℝ) ≤ 4 * min 1 ((B * ‖x i‖)^2) := by
    have hu := (mem_filter.mp hi).2
    have hm : 1/4 ≤ min 1 ((B * ‖x i‖)^2) :=
      le_min (by norm_num) (by nlinarith)
    linarith
  have he := sum_le_sum hh
  rw [sum_const, nsmul_eq_mul, mul_one, ← mul_sum] at he
  refine he.trans ?_
  unfold SqAnCap
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => le_min (by norm_num) (sq_nonneg _))) (by norm_num)

theorem SqAnOff_norm (hB : 1 ≤ B) (k : ℕ) (x : ι → UnitAddCircle) :
    ((k:ℝ)*B)^2 * (∑ i ∈ (SqAnDelete (k*B) x)ᶜ, ‖x i‖^2) ≤ SqAnCap B (k • x) := by
  let s := (SqAnDelete (k*B) x)ᶜ
  have he (i : ι) (hi : i ∈ s) :
      ((k:ℝ)*B)^2 * ‖x i‖^2 = min 1 ((B * ‖(k • x) i‖)^2) := by
    have hh : k*B*‖x i‖ ≤ 1/2 := le_of_not_gt (fun h => (mem_compl.mp hi)
      (mem_filter.mpr ⟨mem_univ _,h⟩))
    have hb : (k:ℝ)*‖x i‖ ≤ 1/2 := by
      linarith [mul_le_mul_of_nonneg_right hB (show 0 ≤ (k:ℝ)*‖x i‖ by positivity)]
    rw [Pi.smul_apply, SqAnNoWrap k _ hb, ← mul_pow,
      show (k:ℝ)*B*‖x i‖ = B*(k*‖x i‖) by ring, min_eq_right]
    have hn : 0 ≤ B * (k*‖x i‖) := mul_nonneg (by linarith) (by positivity)
    have hl : B * (k*‖x i‖) ≤ 1/2 := by linarith
    nlinarith
  rw [mul_sum, sum_congr rfl he]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => le_min (by norm_num) (sq_nonneg _))


theorem SqAnUnwrap (h : SqAnRobust R Z C) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (ha : SqAnGenuine R n Q a)
    (hr : ∀ j, SqAnDot (R j) r = (n j : ℝ)) (hb : ∀ i, |r i| ≤ 1)
    (he : ‖Q • a.2.1‖ ≤ δ)
    (hu : ((k:ℝ)*B)^2 * (Fintype.card ι * δ^2) ≤ H)
    (hc : SqAnCap B (k • a.1) ≤ H)
    (hz : (SqAnDelete (k*B) a.1).card ≤ Z) :
    ((k:ℝ)*B)^2 * SqAnMass a.1 ≤ 10*C*H := by
  have hb' := SqAnRobust_near h hC ha hr hb he _ hz
  have hl := (SqAnOff_norm hB k a.1).trans hc
  have hm := mul_le_mul_of_nonneg_left hb' (sq_nonneg ((k:ℝ)*B))
  have hcp : 0 ≤ C := by linarith
  linarith [mul_le_mul_of_nonneg_left hl hcp, mul_le_mul_of_nonneg_left hu hcp]



theorem SqAnUnwrap_chain (h : SqAnRobust R Z C) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (ha : SqAnGenuine R n Q a)
    (hr : ∀ j, SqAnDot (R j) r = (n j : ℝ)) (hb : ∀ i, |r i| ≤ 1)
    (he : ‖Q • a.2.1‖ ≤ δ)
    {K M l : ℕ} (hK : 1 ≤ K) (hdepth : K ≤ M^l)
    (hu : ((K:ℝ)*B)^2 * (Fintype.card ι * δ^2) ≤ H)
    (hc : ∀ j, j ≤ l → SqAnCap B (min K (M^j) • a.1) ≤ H)
    (hz₀ : 4*H ≤ Z) (hz : 4 * ((M:ℝ)^2 * (10*C*H)) ≤ Z) :
    ((K:ℝ)*B)^2 * SqAnMass a.1 ≤ 10*C*H := by
  have hB' : 0 ≤ B := by linarith
  have aux (j : ℕ) (hj : j ≤ l) :
      ((min K (M^j):ℕ) * B)^2 * SqAnMass a.1 ≤ 10*C*H := by
    induction j with
    | zero =>
      have hc₀ := hc 0 hj
      rw [pow_zero, min_eq_right hK, one_smul] at hc₀
      apply SqAnUnwrap h hC hB ha hr hb he _ (hc _ hj)
      · rw [pow_zero, min_eq_right hK, Nat.cast_one, one_mul]
        exact_mod_cast ((SqAnDelete_cap B a.1).trans
          ((mul_le_mul_of_nonneg_left hc₀ (by norm_num)).trans hz₀))
      · exact le_trans (by gcongr; exact min_le_left _ _) hu
    | succ j ih =>
      apply SqAnUnwrap h hC hB ha hr hb he _ (hc _ hj)
      · have hk : min K (M^(j+1)) ≤ M * min K (M^j) := by
          have hm : 1 ≤ M := by
            by_contra! h'
            have : M = 0 := by omega
            rw [this, zero_pow (by omega : l ≠ 0)] at hdepth
            omega
          rw [pow_succ', mul_min_of_nonneg _ _ (Nat.zero_le M)]
          exact min_le_min (Nat.le_mul_of_pos_left _ hm) le_rfl
        have hk' : (min K (M^(j+1)) : ℕ) * B ≤ (M:ℝ) * ((min K (M^j):ℕ)*B) := by
          rw [← mul_assoc, ← Nat.cast_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hB'
        have ht := SqAnDelete_mass ((min K (M^(j+1)):ℕ)*B) a.1
        have hp : 0 ≤ SqAnMass a.1 := sum_nonneg (fun _ _ => sq_nonneg _)
        have hh := pow_le_pow_left₀ (by positivity) hk' 2
        rw [mul_pow (M:ℝ)] at hh
        have hu₁ := mul_le_mul_of_nonneg_right hh hp
        rw [mul_assoc ((M:ℝ)^2)] at hu₁
        have hu₂ := mul_le_mul_of_nonneg_left (ih (by omega)) (sq_nonneg (M:ℝ))
        exact_mod_cast (ht.trans
          ((mul_le_mul_of_nonneg_left (hu₁.trans hu₂) (by norm_num)).trans hz))
      · exact le_trans (by gcongr; exact min_le_left _ _) hu
  simpa only [min_eq_left hdepth] using aux l le_rfl

end


section
open Finset

open scoped Classical

variable {ι κ I X : Type*} [Fintype ι] {R : κ → ι → ℤ} {n : κ → ℤ}
    {Q Z K M l P N : ℕ} {B C H δ E E₀ G : ℝ} {a : X → SqAnPhase ι}
    {r : ι → ℝ} {w : I → ι → ℤ} {z : I → ℤ} {T : Finset I}

theorem SqAnScaleCodes (hc : SqAnCoarse w z T B H E₀ P) (K M l : ℕ)
    (ha : ∀ x, SqAnLevel w z T (a x) ≤ E) (he : 0 ≤ E)
    (hK : (K:ℝ)^2*E ≤ E₀) :
    SqAnCover (P^(l+1)) (fun x y =>
      ∀ j, j ≤ l → SqAnCap B (min K (M^j) • ((a x).1-(a y).1)) ≤ H) := by
  let k (i : Fin (l+1)) := min K (M ^ i.val)
  have hu (i : Fin (l+1)) (x : X) : SqAnLevel w z T (k i • a x) ≤ E₀ := by
    refine (SqAnLevel_nsmul _ _ _ _ _).trans ?_
    have hi : k i ≤ K := min_le_left _ _
    exact (mul_le_mul_of_nonneg_left (ha x) (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr hi) 2) he).trans hK)
  let rel (i : Fin (l+1)) (x y : X) :=
    SqAnCap B ((k i • a x).1 - (k i • a y).1) ≤ H
  have hh (i : Fin (l+1)) := SqAnCoarse_use hc (fun x => k i • a x) (hu i)
  have hcov := SqAnCover_vector (r:=rel) (n:=P) hh
  rw [Fintype.card_fin] at hcov
  refine SqAnCover_mono hcov le_rfl ?_
  intro x y heq j hj
  rw [smul_sub]
  exact heq ⟨j,Nat.lt_succ_of_le hj⟩



theorem SqAnScaleCover (h : SqAnRobust R Z C) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hr : ∀ j, SqAnDot (R j) r = (n j : ℝ)) (hb : ∀ i, |r i| ≤ 1)
    (hg : ∀ x, SqAnGenuine R n Q (a x))
    (hc : SqAnCoarse w z T B H E₀ P)
    (ha : ∀ x, SqAnLevel w z T (a x) ≤ E) (he : 0 ≤ E)
    (hK : 1 ≤ K) (hdepth : K ≤ M^l) (hk : (K:ℝ)^2*E ≤ E₀)
    (hδ : 0 < δ) (hN : 1 < N*δ)
    (hu : ((K:ℝ)*B)^2 * (Fintype.card ι * δ^2) ≤ H)
    (hz₀ : 4*H ≤ Z) (hz : 4 * ((M:ℝ)^2 * (10*C*H)) ≤ Z)
    (hG : 10*C*H ≤ ((K:ℝ)*B)^2 * G) :
    SqAnCover ((P^(l+1))* (N*N)) (fun x y =>
      SqAnMass ((a x).1 - (a y).1) ≤ G ∧ ‖(a x).2.2 - (a y).2.2‖ ≤ δ) := by
  have hcodes := SqAnScaleCodes hc K M l ha he hk
  have hq := SqAnCircleMesh (fun x => Q • (a x).2.1) hδ hN
  have ht := SqAnCircleMesh (fun x => (a x).2.2) hδ hN
  refine SqAnCover_mono (SqAnCover_prod hcodes (SqAnCover_prod hq ht)) le_rfl ?_
  intro x y hxy
  have he' : ‖Q • (a x - a y).2.1‖ ≤ δ := by
    change ‖Q • ((a x).2.1 - (a y).2.1)‖ ≤ δ
    rw [smul_sub]
    exact hxy.2.1
  have hh := SqAnUnwrap_chain h hC hB (SqAnGenuine_sub (hg x) (hg y)) hr hb he'
    hK hdepth hu hxy.1 hz₀ hz
  have hp : 0 < ((K:ℝ)*B)^2 := by
    have := show 0 < B by linarith
    have := show 0 < K by omega
    positivity
  exact ⟨le_of_mul_le_mul_left (hh.trans hG) hp, hxy.2.2⟩



theorem SqAnLastScale (he : 0 < E) (he₀ : E ≤ E₀) :
    let k := ⌊Real.sqrt (E₀/E)⌋₊
    1 ≤ k ∧ (k:ℝ)^2 * E ≤ E₀ ∧ E₀ ≤ 4*((k:ℝ)^2*E) := by
  let k := ⌊Real.sqrt (E₀/E)⌋₊
  have h : 1 ≤ E₀/E := (le_div_iff₀ he).mpr (by linarith)
  have ht : 1 ≤ Real.sqrt (E₀/E) := by
    simpa using Real.sqrt_le_sqrt h
  have hk : 1 ≤ k := Nat.le_floor (by simpa using ht)
  have hn : 0 ≤ E₀/E := by linarith
  have ht' := Real.sq_sqrt hn
  have hlo : (k:ℝ) ≤ Real.sqrt (E₀/E) := Nat.floor_le (Real.sqrt_nonneg _)
  have hhi : Real.sqrt (E₀/E) < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hb : (k:ℝ)^2 ≤ E₀/E := (pow_le_pow_left₀ (by positivity) hlo 2).trans_eq ht'
  have hu : E₀/E ≤ 4*(k:ℝ)^2 := by
    rw [← ht']
    nlinarith
  exact ⟨hk, (le_div_iff₀ he).mp hb, by
    change E₀ ≤ 4 * ((k:ℝ)^2 * E)
    linarith [(div_le_iff₀ he).mp hu]⟩

end


section
open Finset

open scoped Classical

variable {ι κ I X : Type*} [Fintype ι] {R : κ → ι → ℤ} {n : κ → ℤ}
    {Q Z K M l P N L S A J : ℕ} {B C H δ γ E E₀ G u s : ℝ} {a : X → SqAnPhase ι}
    {r : ι → ℝ} {w : I → ι → ℤ} {z : I → ℤ} {T : Finset I}

abbrev SqAnLow (R : κ → ι → ℤ) (n : κ → ℤ) (Q : ℕ) (w : I → ι → ℤ)
    (z : I → ℤ) (T : Finset I) (E : ℝ) :=
  {a : SqAnPhase ι // SqAnGenuine R n Q a ∧ SqAnLevel w z T a ≤ E}




def SqAnAngular (R : κ → ι → ℤ) (n : κ → ℤ) (Q : ℕ) (r : ι → ℝ)
    (w : I → ι → ℤ) (z : I → ℤ) (T : Finset I) (E u G γ δ : ℝ) (N : ℕ) : Prop :=
  SqAnCover N (fun x y : SqAnLow R n Q w z T E =>
    SqAnShortLift R ((Q:ℝ) • r) u G γ δ (x.val-y.val))

theorem SqAnAngular_use (h : SqAnAngular R n Q r w z T E u G γ δ N)
    (hg : ∀ x, SqAnGenuine R n Q (a x))
    (ha : ∀ x, SqAnLevel w z T (a x) ≤ E) :
    SqAnCover N (fun x y => SqAnShortLift R ((Q:ℝ) • r) u G γ δ (a x-a y)) :=
  SqAnCover_pull h (fun x => ⟨a x,hg x,ha x⟩)

theorem SqAnAngular_refine (h : SqAnCover J (fun x y =>
        SqAnMass ((a x).1 - (a y).1) ≤ G ∧
        (∀ i, ‖(a x).1 i - (a y).1 i‖ ≤ u) ∧ ‖(a x).2.2 - (a y).2.2‖ ≤ δ))
    (hg : ∀ x, SqAnGenuine R n Q (a x))
    (ha : ∀ x, SqAnLevel w z T (a x) ≤ E)
    (hr : ∀ j, SqAnDot (R j) r = (n j : ℝ)) (hb : ∀ i, |r i| ≤ 1)
    (hR : ∀ j, SqAnLength (R j) * (u + Q*γ) < 1)
    (hstrip : SqAnStripBudget w T u G E s) (hsp : SqAnScalarCover z T s γ A) :
    SqAnCover (J*A) (fun x y => SqAnShortLift R ((Q:ℝ) • r)
      (u+Q*γ) (2*(G + Fintype.card ι * (Q*γ)^2)) γ δ (a x-a y)) := by
  apply SqAnCover_refine h
  intro S hS
  by_cases hs : S.Nonempty
  · obtain ⟨p,hp⟩ := hs
    let θ (x : S) := (a x).2.1 - (a p).2.1
    let τ (x : S) := (a x).2.2 - (a p).2.2
    have hh : SqAnGoodScalar z T θ τ s := by
      intro x
      exact SqAnStrip_diff hstrip (ha x) (ha p) (hS _ x.prop _ hp).2.1 (hS _ x.prop _ hp).1
    refine SqAnCover_mono (SqAnScalarCover_use hsp hh) le_rfl ?_
    intro x y he
    have hi := hS _ x.prop _ y.prop
    dsimp only [θ] at he
    rw [sub_sub_sub_cancel_right] at he
    exact SqAnLift_of_short (SqAnGenuine_sub (hg _) (hg _)) hr hb hR hi.2.1 hi.1 he hi.2.2
  · have hn (x : S) : False := hs ⟨x,x.prop⟩
    exact ⟨fun x => (hn x).elim, fun x => (hn x).elim⟩




theorem SqAnAngular_build (h : SqAnRobust R Z C) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hr : ∀ j, SqAnDot (R j) r = (n j : ℝ)) (hb : ∀ i, |r i| ≤ 1)
    (hc : SqAnCoarse w z T B H E₀ P) (he : 0 ≤ E)
    (hK : 1 ≤ K) (hdepth : K ≤ M^l) (hk : (K:ℝ)^2*E ≤ E₀)
    (hδ : 0 < δ) (hN : 1 < N*δ)
    (hu : ((K:ℝ)*B)^2 * (Fintype.card ι * δ^2) ≤ H)
    (hz₀ : 4*H ≤ Z) (hz : 4 * ((M:ℝ)^2 * (10*C*H)) ≤ Z)
    (hG : 10*C*H ≤ ((K:ℝ)*B)^2 * G)
    (hp : 0 < u) (hL : 1 < L*u) (hs : G < ((S:ℝ)+1)*u^2)
    (hR : ∀ j, SqAnLength (R j) * (2*u + Q*γ) < 1)
    (hstrip : SqAnStripBudget w T (2*u) G E s) (hsp : SqAnScalarCover z T s γ A) :
    SqAnAngular R n Q r w z T E (2*u+Q*γ) (2*(G + Fintype.card ι * (Q*γ)^2)) γ δ
      (P^(l+1) * (N*N) * (Fintype.card ι * L + 1)^S * A) := by
  let a := fun x : SqAnLow R n Q w z T E => x.val
  have hg (x) : SqAnGenuine R n Q (a x) := x.prop.1
  have ha (x) : SqAnLevel w z T (a x) ≤ E := x.prop.2
  have h₁ := SqAnScaleCover h hC hB hr hb hg hc ha he hK hdepth hk hδ hN hu hz₀ hz hG
  have h₂ := SqAnHeavy_refine h₁ hp hL hs
  exact SqAnAngular_refine h₂ hg ha hr hb hR hstrip hsp



theorem SqAnAngular_level (h : SqAnRobust R Z C) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hr : ∀ j, SqAnDot (R j) r = (n j : ℝ)) (hb : ∀ i, |r i| ≤ 1)
    (hc : SqAnCoarse w z T B H E₀ P) (he : 0 < E) (he₀ : E ≤ E₀)
    (hdepth : E₀ ≤ ((M^l:ℕ):ℝ)^2*E)
    (hδ : 0 < δ) (hN : 1 < N*δ)
    (hu : E₀*B^2 * (Fintype.card ι * δ^2) ≤ H*E)
    (hz₀ : 4*H ≤ Z) (hz : 4 * ((M:ℝ)^2 * (10*C*H)) ≤ Z)
    (hg : 0 ≤ G) (hG : 40*C*H*E ≤ B^2 * G * E₀)
    (hp : 0 < u) (hL : 1 < L*u) (hs : G < ((S:ℝ)+1)*u^2)
    (hR : ∀ j, SqAnLength (R j) * (2*u + Q*γ) < 1)
    (hstrip : SqAnStripBudget w T (2*u) G E s) (hsp : SqAnScalarCover z T s γ A) :
    SqAnAngular R n Q r w z T E (2*u+Q*γ) (2*(G + Fintype.card ι * (Q*γ)^2)) γ δ
      (P^(l+1) * (N*N) * (Fintype.card ι * L + 1)^S * A) := by
  let K := ⌊Real.sqrt (E₀/E)⌋₊
  obtain ⟨hK,hk,hl⟩ := SqAnLastScale he he₀
  have hk' : (K:ℝ)^2 ≤ ((M^l:ℕ):ℝ)^2 :=
    le_of_mul_le_mul_right (hk.trans hdepth) he
  have hk'' : K ≤ M^l := by
    exact_mod_cast (le_of_sq_le_sq hk' (Nat.cast_nonneg _))
  have h1 : ((K:ℝ)*B)^2 * (Fintype.card ι * δ^2) ≤ H := by
    apply le_of_mul_le_mul_right _ he
    apply le_trans _ hu
    rw [mul_pow]
    change (K:ℝ)^2 * E ≤ E₀ at hk
    have := mul_le_mul_of_nonneg_right hk
      (show 0 ≤ B^2*(Fintype.card ι * δ^2) by positivity)
    linarith
  have h2 : 10*C*H ≤ ((K:ℝ)*B)^2 * G := by
    apply le_of_mul_le_mul_right _ he
    change E₀ ≤ 4*((K:ℝ)^2*E) at hl
    have := mul_le_mul_of_nonneg_left hl (show 0 ≤ B^2*G by positivity)
    linarith
  exact SqAnAngular_build h hC hB hr hb hc he.le hK hk'' hk hδ hN h1 hz₀ hz h2
    hp hL hs hR hstrip hsp

end


section

open Finset
open scoped ComplexConjugate


noncomputable def SqTrExp : AddChar UnitAddCircle ℂ :=
  Circle.coeHom.compAddChar AddCircle.toCircle_addChar

lemma SqTrExp_zero : SqTrExp 0 = 1 := SqTrExp.map_zero_eq_one

lemma SqTrExp_add (x y : UnitAddCircle) :
    SqTrExp (x + y) = SqTrExp x * SqTrExp y := SqTrExp.map_add_eq_mul _ _

lemma SqTrExp_neg (x : UnitAddCircle) :
    SqTrExp (-x) = conj (SqTrExp x) := by
  change (AddCircle.toCircle (-x) : ℂ) = conj (AddCircle.toCircle x : ℂ)
  rw [AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

lemma SqTrExp_norm (x : UnitAddCircle) : ‖SqTrExp x‖ = 1 := Circle.norm_coe _

lemma SqTrExp_ne_one {x : UnitAddCircle} (hx : x ≠ 0) : SqTrExp x ≠ 1 := by
  rw [← SqTrExp_zero]
  intro h
  exact hx (AddCircle.injective_toCircle one_ne_zero (Subtype.ext h))

lemma SqTrExp_real (x : ℝ) :
    SqTrExp (x : UnitAddCircle) = Complex.exp (Complex.I * (↑(2 * (Real.pi * x)) : ℂ)) := by
  change (AddCircle.toCircle (x : UnitAddCircle) : ℂ) = _
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  push_cast
  ring_nf

lemma SqTr_center (x : UnitAddCircle) : ∃ y : ℝ, (y : UnitAddCircle) = x ∧ |y| = ‖x‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨x - round x, ?_, UnitAddCircle.norm_eq.symm⟩
  rw [AddCircle.coe_sub, sub_eq_self]
  exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨round x, zsmul_one _⟩

lemma SqTr_mod_le (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le (α := ℝ) x 0

lemma SqTr_mod_eq {x : ℝ} (hx : |x| ≤ 1 / 2) : ‖(x : UnitAddCircle)‖ = |x| :=
  (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using hx)

lemma SqTr_chord_bound (x : UnitAddCircle) : 4 * ‖x‖ ≤ ‖SqTrExp x - 1‖ := by
  obtain ⟨a, rfl, ha⟩ := SqTr_center x
  have ha' : |a| ≤ 1 / 2 := by
    rw [ha]
    simpa using (AddCircle.norm_le_half_period 1 (x := (a : UnitAddCircle)) one_ne_zero)
  have he : |Real.pi * a| = Real.pi * |a| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  have hs : |Real.pi * a| ≤ Real.pi / 2 := by
    rw [he, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left ha' Real.pi_pos.le
  rw [SqTrExp_real, Complex.norm_exp_I_mul_ofReal_sub_one,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), ← ha]
  have hh := Real.mul_abs_le_abs_sin hs
  rw [he, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at hh
  linarith only [hh]

lemma SqTr_chord_upper (x : UnitAddCircle) : ‖SqTrExp x - 1‖ ≤ 8 * ‖x‖ := by
  obtain ⟨a, rfl, ha⟩ := SqTr_center x
  rw [SqTrExp_real, ← ha]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)


noncomputable def SqTr_rat : AddCircle (1 : ℚ) →+ UnitAddCircle :=
  QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℚ)) (AddSubgroup.zmultiples (1 : ℝ))
    (Rat.castHom ℝ).toAddMonoidHom (by
      intro q hq
      obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by simp⟩)

lemma SqTr_rat_order {x : AddCircle (1 : ℚ)} (hx : x ≠ 0) :
    SqTr_rat x ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ n • SqTr_rat x = 0 := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  change (↑(q : ℝ) : UnitAddCircle) ≠ 0 ∧
    ∃ n : ℕ, 0 < n ∧ n • (↑(q : ℝ) : UnitAddCircle) = 0
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp h
    rw [zsmul_one] at hn
    apply hx
    refine (AddCircle.coe_eq_zero_iff 1).mpr ⟨n, ?_⟩
    rw [zsmul_one]
    exact_mod_cast hn
  · refine ⟨q.den, q.pos, ?_⟩
    have ho : addOrderOf (↑(q : ℝ) : UnitAddCircle) = q.den := by
      simpa using (AddCircle.addOrderOf_coe_rat (q := q) (p := (1 : ℝ)))
    rw [← ho]
    exact addOrderOf_nsmul_eq_zero _

variable {G : Type*} [AddCommGroup G]



lemma SqTr_cyclic_sample {x : G} (hx : x ≠ 0) :
    ∃ (χ : G →+ UnitAddCircle) (n : ℕ), 0 < n ∧ ∑ j ∈ range n, SqTrExp (j • χ x) = 0 := by
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hx
  let χ := SqTr_rat.comp (show G →+ AddCircle (1 : ℚ) from c)
  obtain ⟨hy, n, hn, hz⟩ := SqTr_rat_order hc
  change χ x ≠ 0 at hy
  change n • χ x = 0 at hz
  refine ⟨χ, n, hn, ?_⟩
  simp_rw [AddChar.map_nsmul_eq_pow]
  apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr (SqTrExp_ne_one hy))
  rw [geom_sum_mul, ← AddChar.map_nsmul_eq_pow, hz, SqTrExp_zero, sub_self]



theorem SqTr_orthogonal_sample (T : Finset G) :
    ∃ (Ω : Type) (A : Finset Ω), A.Nonempty ∧ ∃ χ : Ω → G →+ UnitAddCircle,
      ∀ x ∈ T, x ≠ 0 → ∑ a ∈ A, SqTrExp (χ a x) = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨Unit, {()}, by simp, fun _ => 0, by simp⟩
  | @insert x T _ ih =>
    obtain ⟨Ω, A, ha, χ, hχ⟩ := ih
    by_cases hx : x = 0
    · refine ⟨Ω, A, ha, χ, ?_⟩
      intro y hy hn
      exact hχ y ((mem_insert.mp hy).resolve_left (by simpa [hx])) hn
    obtain ⟨c, n, hn, hc⟩ := SqTr_cyclic_sample hx
    refine ⟨Ω × ℕ, A ×ˢ range n, ha.product (nonempty_range_iff.mpr hn.ne'),
      fun p => χ p.1 + p.2 • c, ?_⟩
    intro y hy hne
    rw [sum_product]
    simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, SqTrExp_add,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rcases mem_insert.mp hy with rfl | hy
    · exact mul_eq_zero_of_right _ hc
    · exact mul_eq_zero_of_left (hχ y hy hne) _

end



section
open Finset

variable {ι Γ : Type*} [AddCommGroup Γ] {u : ι → Γ}
  {R S T : Finset ι} {f k m N : ℕ}

def SqTgThin (S T : Finset ι) (f : ℕ) : Prop := T ⊆ S ∧ S.card ≤ T.card + f

lemma SqTgThin_refl (S : Finset ι) (f : ℕ) : SqTgThin S S f :=
  ⟨Subset.rfl, Nat.le_add_right _ _⟩

lemma SqTgThin_mono (h : SqTgThin S T f) (hf : f ≤ k) : SqTgThin S T k :=
  ⟨h.1, h.2.trans (Nat.add_le_add_left hf _)⟩

lemma SqTgThin_trans (h : SqTgThin R S f) (h' : SqTgThin S T k) :
    SqTgThin R T (f + k) :=
  ⟨h'.1.trans h.1, by have := h.2; have := h'.2; omega⟩

lemma SqTgThin_delete [DecidableEq ι] (S F : Finset ι) :
    SqTgThin S (S \ F) F.card :=
  ⟨sdiff_subset, by
    have := le_card_sdiff F S
    omega⟩

def SqTgSpan (u : ι → Γ) (S : Finset ι) : AddSubgroup Γ :=
  AddSubgroup.closure (u '' (S : Set ι))

lemma SqTgSpan_mem {i : ι} (hi : i ∈ S) : u i ∈ SqTgSpan u S :=
  AddSubgroup.subset_closure ⟨i, hi, rfl⟩

def SqTgStable (u : ι → Γ) (S : Finset ι) (f : ℕ) : Prop :=
  ∀ T, SqTgThin S T f → SqTgSpan u T = SqTgSpan u S

lemma SqTgStable_propagate (hs : SqTgStable u S f) (ht : SqTgThin S T f)
    (φ : Γ →+ UnitAddCircle) (h : ∀ i ∈ T, φ (u i) = 0) :
    ∀ i ∈ S, φ (u i) = 0 := by
  have hc : SqTgSpan u S ≤ φ.ker := by
    rw [← hs T ht]
    exact (AddSubgroup.closure_le _).mpr (by rintro _ ⟨i, hi, rfl⟩; exact h i hi)
  exact fun _ hi => hc (SqTgSpan_mem hi)

lemma SqTgCircle_large {z : UnitAddCircle} (hz : z ≠ 0) :
    ∃ n : ℕ, 1/4 ≤ ‖n • z‖ := by
  rcases le_or_gt (1/4 : ℝ) ‖z‖ with h|h
  · exact ⟨1, by simpa using h⟩
  have hp := norm_pos_iff.mpr hz
  let n := ⌊(1/2 : ℝ) / ‖z‖⌋₊
  have hu : (n : ℝ)*‖z‖ ≤ 1/2 := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hl : (1/2 : ℝ) < ((n : ℝ)+1)*‖z‖ :=
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  obtain ⟨x, hx, hx'⟩ := SqTr_center z
  have he : |n • x| = (n : ℝ)*‖z‖ := by
    rw [nsmul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hx']
  refine ⟨n, ?_⟩
  rw [← hx, ← AddCircle.coe_nsmul, SqTr_mod_eq (he.le.trans hu), he]
  linarith

theorem SqTgSpan_witness (hsub : T ⊆ S) (hne : SqTgSpan u T ≠ SqTgSpan u S) :
    ∃ χ : Γ →+ UnitAddCircle, (∀ i ∈ T, χ (u i) = 0) ∧ ∃ i ∈ S, 1/4 ≤ ‖χ (u i)‖ := by
  classical
  have hex : ∃ i ∈ S, u i ∉ SqTgSpan u T := by
    by_contra! h
    apply hne
    exact le_antisymm (AddSubgroup.closure_mono (Set.image_mono hsub))
      ((AddSubgroup.closure_le _).mpr (by rintro _ ⟨i, hi, rfl⟩; exact h i hi))
  obtain ⟨i, hi, hui⟩ := hex
  let π := QuotientAddGroup.mk' (SqTgSpan u T)
  have hz : π (u i) ≠ 0 := fun h => hui ((QuotientAddGroup.eq_zero_iff _).mp h)
  obtain ⟨ψ, l, hl, hsum⟩ := SqTr_cyclic_sample hz
  have hn : ψ (π (u i)) ≠ 0 := by
    intro h
    simp [h, hl.ne'] at hsum
  obtain ⟨n, hn'⟩ := SqTgCircle_large hn
  refine ⟨n • ψ.comp π, ?_, i, hi, hn'⟩
  intro j hj
  have hz' : π (u j) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (SqTgSpan_mem hj)
  simp [hz']


def SqTgPack (u : ι → Γ) (R S : Finset ι) (k : ℕ) : Prop :=
  ∃ g : (Fin k → Bool) → Γ →+ UnitAddCircle,
    (∀ a, ∀ i ∈ S, g a (u i) = 0) ∧
    ∀ a b, a ≠ b → ∃ i ∈ R, 1/4 ≤ ‖g a (u i) - g b (u i)‖

lemma SqTgPack_zero (u : ι → Γ) (S : Finset ι) : SqTgPack u S S 0 :=
  ⟨fun _ => 0, fun _ _ _ => rfl, fun a b h => (h (Subsingleton.elim a b)).elim⟩

lemma SqTgPack_subset (h : SqTgPack u R S k) (ht : T ⊆ S) :
    SqTgPack u R T k := by
  obtain ⟨g, hg, hp⟩ := h
  exact ⟨g, fun a i hi => hg a i (ht hi), hp⟩

theorem SqTgPack_step (h : SqTgPack u R S k) (hs : S ⊆ R)
    (ht : T ⊆ S) (hne : SqTgSpan u T ≠ SqTgSpan u S) : SqTgPack u R T (k+1) := by
  obtain ⟨g, hg, hp⟩ := h
  obtain ⟨χ, hχ, i, hi, hχi⟩ := SqTgSpan_witness ht hne
  let tail (a : Fin (k+1) → Bool) := fun j : Fin k => a j.succ
  refine ⟨fun a => g (tail a) + if a 0 then χ else 0, ?_, ?_⟩
  · intro a j hj
    cases ha : a 0 <;> simp [ha, hg _ _ (ht hj), hχ _ hj]
  intro a b hab
  by_cases h0 : a 0 = b 0
  · have htail : tail a ≠ tail b := by
      intro he
      apply hab
      funext j
      exact Fin.cases h0 (fun j => congrFun he j) j
    obtain ⟨j, hj, hj'⟩ := hp _ _ htail
    exact ⟨j, hj, by simpa [h0] using hj'⟩
  · refine ⟨i, hs hi, ?_⟩
    cases ha : a 0 <;> cases hb : b 0 <;>
      simp_all only [Bool.false_eq_true, not_true_eq_false, AddMonoidHom.add_apply,
        hg _ i hi, zero_add, ite_false, ite_true, AddMonoidHom.zero_apply, zero_sub, sub_zero, norm_neg]

theorem SqTgPack_bound (h : SqTgPack u R S k)
    (col : (Γ →+ UnitAddCircle) → Fin N)
    (hc : ∀ χ ψ, (∀ i ∈ S, χ (u i) = 0) → (∀ i ∈ S, ψ (u i) = 0) →
      col χ = col ψ → ∀ i ∈ R, ‖χ (u i) - ψ (u i)‖ < 1/4) : 2^k ≤ N := by
  obtain ⟨g, hg, hp⟩ := h
  have hinj : Function.Injective (fun a => col (g a)) := by
    intro a b hab
    by_contra hn
    obtain ⟨i, hi, hii⟩ := hp a b hn
    exact (hc _ _ (hg a) (hg b) hab i hi).not_ge hii
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ hinj

end



section
open Finset

variable {ι J : Type*} {S T : Finset ι} {x y : ι → ℝ} {a L : ℝ}

noncomputable def SqTgEnergy (S : Finset ι) (x : ι → ℝ) : ℝ := ∑ i ∈ S, (x i)^2

lemma SqTgEnergy_nonneg (S : Finset ι) (x : ι → ℝ) : 0 ≤ SqTgEnergy S x :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma SqTgEnergy_mono (h : T ⊆ S) (x : ι → ℝ) :
    SqTgEnergy T x ≤ SqTgEnergy S x :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

lemma SqTgEnergy_congr (h : ∀ i ∈ S, x i = y i) :
    SqTgEnergy S x = SqTgEnergy S y :=
  sum_congr rfl fun i hi => by rw [h i hi]

lemma SqTgEnergy_sq {i : ι} (hi : i ∈ S) (x : ι → ℝ) : (x i)^2 ≤ SqTgEnergy S x :=
  single_le_sum (f := fun i => (x i)^2) (fun _ _ => sq_nonneg _) hi

lemma SqTgEnergy_bound {i : ι} (hi : i ∈ S) (hL : 0 ≤ L)
    (hx : SqTgEnergy S x ≤ L^2) : |x i| ≤ L := by
  rw [← sq_le_sq₀ (abs_nonneg _) hL, sq_abs]
  exact (SqTgEnergy_sq hi x).trans hx

lemma SqTgEnergy_cut [DecidableEq ι] (h : T ⊆ S) (x : ι → ℝ) :
    SqTgEnergy S x = SqTgEnergy (S \ T) x + SqTgEnergy T x :=
  (sum_sdiff h).symm

lemma SqTgEnergy_scale (S : Finset ι) (a : ℝ) (x : ι → ℝ) :
    SqTgEnergy S (fun i => a*x i) = a^2 * SqTgEnergy S x := by
  simp [SqTgEnergy, mul_pow, mul_sum]

lemma SqTgEnergy_add (S : Finset ι) (x y : ι → ℝ) :
    SqTgEnergy S (fun i => x i + y i) ≤ 2 * SqTgEnergy S x + 2 * SqTgEnergy S y := by
  unfold SqTgEnergy
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - y i)]

lemma SqTgEnergy_sub (S : Finset ι) (x y : ι → ℝ) :
    SqTgEnergy S (fun i => x i - y i) ≤ 2 * SqTgEnergy S x + 2 * SqTgEnergy S y := by
  unfold SqTgEnergy
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i + y i)]

lemma SqTgEnergy_weighted (S : Finset ι) (x y : ι → ℝ) (ha : 0 < a) :
    SqTgEnergy S (fun i => x i + y i) ≤
      (1+a) * SqTgEnergy S x + (1+a⁻¹) * SqTgEnergy S y := by
  unfold SqTgEnergy
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  field_simp
  nlinarith [sq_nonneg (a*x i - y i)]

lemma SqTgEnergy_large (S : Finset ι) (x : ι → ℝ) (ha : 0 ≤ a) :
    ((S.filter fun i => a ≤ |x i|).card : ℝ) * a^2 ≤ SqTgEnergy S x := by
  have h : ((S.filter fun i => a ≤ |x i|).card : ℝ) * a^2 ≤
      SqTgEnergy (S.filter fun i => a ≤ |x i|) x := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i hi
    simpa using pow_le_pow_left₀ ha (mem_filter.mp hi).2 2
  exact h.trans (SqTgEnergy_mono (filter_subset _ _) x)

lemma SqTgEnergy_markov {f : ℕ} (ha : 0 < a)
    (h : SqTgEnergy S x ≤ (f : ℝ)*a^2) :
    (S.filter fun i => a ≤ |x i|).card ≤ f := by
  have hh := le_of_mul_le_mul_right ((SqTgEnergy_large S x ha.le).trans h) (pow_pos ha 2)
  exact_mod_cast hh

lemma SqTgEnergy_linear (S : Finset ι) (J₀ : Finset J) (c : J → ℝ) (d : J → ι → ℝ) :
    SqTgEnergy S (fun i => ∑ j ∈ J₀, c j*d j i) ≤
      (∑ j ∈ J₀, (c j)^2) * ∑ j ∈ J₀, SqTgEnergy S (d j) := by
  unfold SqTgEnergy
  rw [sum_comm (s := J₀) (t := S), mul_sum]
  exact sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq J₀ c (fun j => d j i)

lemma SqTgEnergy_box (S : Finset ι) (J₀ : Finset J) {c : J → ℝ} {d : J → ι → ℝ}
    (hc : ∀ j ∈ J₀, |c j| ≤ a) (hd : ∀ j ∈ J₀, SqTgEnergy S (d j) ≤ L) :
    SqTgEnergy S (fun i => ∑ j ∈ J₀, c j*d j i) ≤ (J₀.card : ℝ)^2 * a^2 * L := by
  have hc' : (∑ j ∈ J₀, (c j)^2) ≤ (J₀.card : ℝ)*a^2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro j hj
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hc j hj) 2
  have hd' : (∑ j ∈ J₀, SqTgEnergy S (d j)) ≤ (J₀.card : ℝ)*L := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hd
  refine (SqTgEnergy_linear S J₀ c d).trans ?_
  rw [show (J₀.card : ℝ)^2 * a^2 * L = ((J₀.card : ℝ)*a^2) * ((J₀.card : ℝ)*L) by ring]
  exact mul_le_mul hc' hd' (sum_nonneg fun _ _ => SqTgEnergy_nonneg _ _) (by positivity)

end



section
open Finset

variable {ι Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : ι → Γ} {A : E →ₗ[ℝ] (Γ →+ ℝ)} {S R : Finset ι}
  {N M f k : ℕ} {a U ε : ℝ}

noncomputable def SqTgEval (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ) :
    E →ₗ[ℝ] (ι → ℝ) where
  toFun x i := A x (u i)
  map_add' x y := by ext i; simp
  map_smul' t x := by ext i; simp

lemma SqTgEval_apply (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ) (x : E) (i : ι) :
    SqTgEval A u x i = A x (u i) := rfl

noncomputable def SqTgMod (φ : Γ →+ ℝ) : Γ →+ UnitAddCircle where
  toFun g := (φ g : UnitAddCircle)
  map_zero' := by simp
  map_add' x y := by rw [map_add, AddCircle.coe_add]

lemma SqTgMod_apply (φ : Γ →+ ℝ) (g : Γ) :
    SqTgMod φ g = (φ g : UnitAddCircle) := rfl

lemma SqTgInt_zero (z : ℤ) : ((z : ℝ) : UnitAddCircle) = 0 :=
  (AddCircle.coe_eq_zero_iff 1).mpr ⟨z, zsmul_one _⟩

lemma SqTgMod_zero {x : ℝ} (h : (x : UnitAddCircle) = 0) (hx : |x| ≤ 1/2) : x = 0 := by
  have hn := SqTr_mod_eq hx
  rw [h, norm_zero] at hn
  exact abs_eq_zero.mp hn.symm

noncomputable def SqTgLevel (u : ι → Γ) (S : Finset ι) (χ : Γ →+ UnitAddCircle) : ℝ :=
  SqTgEnergy S (fun i => ‖χ (u i)‖)

lemma SqTgLevel_eval (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ) (x : E) (S : Finset ι) :
    SqTgLevel u S (SqTgMod (A x)) ≤ SqTgEnergy S (SqTgEval A u x) := by
  apply sum_le_sum
  intro i _
  simp only [SqTgEval_apply, SqTgMod_apply]
  simpa using pow_le_pow_left₀ (norm_nonneg _) (SqTr_mod_le (A x (u i))) 2

lemma SqTgLevel_zero {χ : Γ →+ UnitAddCircle} (hz : ∀ i ∈ S, χ (u i) = 0) :
    SqTgLevel u S χ = 0 := sum_eq_zero fun i hi => by simp [hz i hi]


def SqTgTiny (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ) (S : Finset ι)
    (N : ℕ) (U ε : ℝ) : Prop :=
  ∃ col : (Γ →+ UnitAddCircle) → Fin N,
    ∀ χ ψ, SqTgLevel u S χ ≤ U → SqTgLevel u S ψ ≤ U → col χ = col ψ →
      ∃ x : E, ‖x‖ ≤ ε ∧ ∀ g, χ g - ψ g = (A x g : UnitAddCircle)


def SqTgLarge (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ) (S : Finset ι)
    (N : ℕ) (U : ℝ) (f : ℕ) : Prop :=
  ∃ col : (Γ →+ UnitAddCircle) → Fin N,
    ∀ χ ψ, SqTgLevel u S χ ≤ U → SqTgLevel u S ψ ≤ U → col χ = col ψ →
      ∃ x : E, (∀ i ∈ S, χ (u i) - ψ (u i) = (A x (u i) : UnitAddCircle)) ∧
        (S.filter fun i => 1/4 ≤ |A x (u i)|).card ≤ f


def SqTgShort (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ) (S : Finset ι) (ε : ℝ) : Prop :=
  ∀ x : E, ‖x‖ ≤ ε → ∀ i ∈ S, |A x (u i)| < 1/4

lemma SqTgTiny_bound (ht : SqTgTiny A u S N U ε) (hU : 0 ≤ U)
    (hp : SqTgPack u R S k) (hr : SqTgShort A u R ε) : 2^k ≤ N := by
  obtain ⟨col, hc⟩ := ht
  apply SqTgPack_bound hp col
  intro χ ψ hχ hψ he i hi
  obtain ⟨x, hx, hg⟩ := hc χ ψ ((SqTgLevel_zero hχ).le.trans hU)
    ((SqTgLevel_zero hψ).le.trans hU) he
  rw [hg]
  exact (SqTr_mod_le _).trans_lt (hr x hx i hi)


theorem SqTgTiny_packet (ht : SqTgTiny A u S N U ε) (hU : 0 ≤ U)
    (D : Set Γ) (hd : ∀ x : E, ‖x‖ ≤ ε → ∀ g ∈ D, |A x g| ≤ 1/16) :
    ∃ col : (Γ →+ UnitAddCircle) → Fin N, ∀ χ ψ,
      SqTgSpan u S ≤ χ.ker → SqTgSpan u S ≤ ψ.ker → col χ = col ψ →
      ∀ g ∈ D, ‖χ g - ψ g‖ ≤ 1/16 := by
  obtain ⟨col, hc⟩ := ht
  refine ⟨col, fun χ ψ hχ hψ he g hg => ?_⟩
  have hzero (φ : Γ →+ UnitAddCircle) (hφ : SqTgSpan u S ≤ φ.ker) :
      SqTgLevel u S φ ≤ U :=
    (SqTgLevel_zero (fun _ hi => hφ (SqTgSpan_mem hi))).le.trans hU
  obtain ⟨x, hx, hv⟩ := hc χ ψ (hzero χ hχ) (hzero ψ hψ) he
  rw [hv]
  exact (SqTr_mod_le _).trans (hd x hx g hg)

end


section
open Finset

open scoped Classical

variable {ι κ I Γ E : Type*} [Fintype ι] [AddCommGroup Γ]
    {R : κ → ι → ℤ} {n : κ → ℤ} {Q N : ℕ} {r b : ι → ℝ}
    {w : I → ι → ℤ} {z : I → ℤ} {T : Finset I}
    {v : ι → Γ} {e g : Γ} {U u G γ δ : ℝ}



def SqAnForm (v : ι → Γ) (e g : Γ) (w : ι → ℤ) (z k : ℤ) : Γ :=
  SqAnDot w v + z • e + k • g

def SqAnRows (v : ι → Γ) (e g : Γ) (w : I → ι → ℤ) (z : I → ℤ) (i : I) : Γ :=
  SqAnForm v e g (w i) (z i) 1

def SqAnGenerate (v : ι → Γ) (e g : Γ) : Prop :=
  ∀ y : Γ, ∃ w z k, SqAnForm v e g w z k = y

def SqAnRelations (R : κ → ι → ℤ) (n : κ → ℤ) (Q : ℕ) (v : ι → Γ) (e : Γ) : Prop :=
  ∀ j, SqAnDot (R j) v = n j • (Q • e)

def SqAnRead (v : ι → Γ) (e g : Γ) (χ : Γ →+ UnitAddCircle) : SqAnPhase ι :=
  (χ ∘ v, χ e, χ g)

omit [Fintype ι] in
theorem SqAnRead_sub (v : ι → Γ) (e g : Γ) (χ ψ : Γ →+ UnitAddCircle) :
    SqAnRead v e g (χ-ψ) = SqAnRead v e g χ - SqAnRead v e g ψ := rfl

theorem SqAnRead_genuine (h : SqAnRelations R n Q v e) (g : Γ) (χ : Γ →+ UnitAddCircle) :
    SqAnGenuine R n Q (SqAnRead v e g χ) := by
  intro j
  have he := congrArg χ (h j)
  simpa only [SqAnDot, map_sum, map_zsmul, map_nsmul, SqAnRead, Function.comp_apply] using he

theorem SqAnRead_value (v : ι → Γ) (e g : Γ) (w : I → ι → ℤ) (z : I → ℤ)
    (χ : Γ →+ UnitAddCircle) (i : I) :
    χ (SqAnRows v e g w z i) = SqAnValue (w i) (z i) (SqAnRead v e g χ) := by
  simp only [SqAnRows, SqAnForm, SqAnDot, map_add, map_sum, map_zsmul, one_smul,
    SqAnValue, SqAnRead, Function.comp_apply]

theorem SqAnRead_level (v : ι → Γ) (e g : Γ) (w : I → ι → ℤ) (z : I → ℤ)
    (T : Finset I) (χ : Γ →+ UnitAddCircle) :
    SqTgLevel (SqAnRows v e g w z) T χ = SqAnLevel w z T (SqAnRead v e g χ) := by
  simp only [SqTgLevel, SqTgEnergy, SqAnRead_value, SqAnLevel]


theorem SqAnAngular_colors (h : SqAnAngular R n Q r w z T U u G γ δ N)
    (hr : SqAnRelations R n Q v e) (g : Γ) (hU : 0 ≤ U) :
    ∃ c : (Γ →+ UnitAddCircle) → Fin N, ∀ χ ψ,
      SqTgLevel (SqAnRows v e g w z) T χ ≤ U →
      SqTgLevel (SqAnRows v e g w z) T ψ ≤ U → c χ = c ψ →
      SqAnShortLift R ((Q:ℝ) • r) u G γ δ (SqAnRead v e g (χ-ψ)) := by
  let L := fun χ => SqAnLevel w z T (SqAnRead v e g χ) ≤ U
  have h0 : L 0 := by
    unfold L
    rw [← SqAnRead_level]
    simpa [SqTgLevel, SqTgEnergy] using hU
  let f (χ : Γ →+ UnitAddCircle) := if L χ then χ else 0
  have hf (χ) : L (f χ) := by unfold f; split <;> assumption
  obtain ⟨c,hc⟩ := SqAnAngular_use (a:=fun χ => SqAnRead v e g (f χ)) h
    (fun χ => SqAnRead_genuine hr g (f χ)) hf
  refine ⟨c,fun χ ψ hχ hψ he => ?_⟩
  have hχ' : L χ := (SqAnRead_level _ _ _ _ _ _ _).symm.trans_le hχ
  have hψ' : L ψ := (SqAnRead_level _ _ _ _ _ _ _).symm.trans_le hψ
  simpa only [f,ite_eq_left hχ',ite_eq_left hψ',SqAnRead_sub] using hc χ ψ he

noncomputable def SqAnEval (b x : ι → ℝ) (l t : ℝ) (w : ι → ℤ) (z k : ℤ) : ℝ :=
  SqAnDot w x + ((z:ℝ)+SqAnDot w b)*l + k*t

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →ₗ[ℝ] (Γ →+ ℝ)} {σ L : ℝ}


def SqAnDual (R : κ → ι → ℤ) (b : ι → ℝ) (v : ι → Γ) (e g : Γ)
    (A : E →ₗ[ℝ] (Γ →+ ℝ)) (σ L : ℝ) : Prop :=
  ∀ (x : ι → ℝ) (l t : ℝ), (∀ j, SqAnDot (R j) x = 0) →
    ∃ y : E, ‖y‖^2 = σ*(∑ i, (x i)^2) + L*l^2 + t^2 ∧
      ∀ w z k, A y (SqAnForm v e g w z k) = SqAnEval b x l t w z k

theorem SqAnLift_all (hgen : SqAnGenerate v e g)
    {χ : Γ →+ UnitAddCircle} {x : ι → ℝ} {l t : ℝ} {y : E}
    (h : SqAnLift R b (SqAnRead v e g χ) x l t)
    (hy : ∀ w z k, A y (SqAnForm v e g w z k) = SqAnEval b x l t w z k) :
    ∀ a, χ a = (A y a : UnitAddCircle) := by
  intro a
  obtain ⟨w,z,k,rfl⟩ := hgen a
  rw [hy]
  change χ (SqAnForm v e g w z k) = SqAnMod (SqAnEval b x l t w z k)
  have hh := (SqAnLift_eval h w z k).symm
  simpa only [SqAnForm, SqAnEval, SqAnDot, map_add, map_sum, map_zsmul,
    SqAnRead, Function.comp_apply] using hh

theorem SqAnAngular_tiny (h : SqAnAngular R n Q r w z T U u G γ δ N)
    (hr : SqAnRelations R n Q v e) (hgen : SqAnGenerate v e g)
    (hd : SqAnDual R ((Q:ℝ) • r) v e g A σ L) (hU : 0 ≤ U)
    (hσ : 0 ≤ σ) (hL : 0 ≤ L)
    {ε : ℝ} (hε : 0 ≤ ε) (he : σ*G + L*γ^2 + δ^2 ≤ ε^2) :
    SqTgTiny A (SqAnRows v e g w z) T N U ε := by
  obtain ⟨c,hc⟩ := SqAnAngular_colors h hr g hU
  refine ⟨c, fun χ ψ hχ hψ hcol => ?_⟩
  obtain ⟨x,l,t,hlift,_,hG,hl,ht⟩ := hc χ ψ hχ hψ hcol
  obtain ⟨y,hy,hy'⟩ := hd x l t hlift.1
  refine ⟨y,le_of_sq_le_sq ?_ hε,SqAnLift_all hgen hlift hy'⟩
  rw [hy]
  refine le_trans ?_ he
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hG hσ)
    (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hl.trans (le_abs_self _))) hL))
    (sq_le_sq.mpr (ht.trans (le_abs_self _)))

theorem SqAnAngular_large (h : SqAnAngular R n Q r w z T U u G γ δ N)
    (hr : SqAnRelations R n Q v e) (hgen : SqAnGenerate v e g)
    (hd : SqAnDual R ((Q:ℝ) • r) v e g A σ L) (hU : 0 ≤ U)
    {C : ℝ} (hf : SqAnFlat w T u G (1/200) C) (hC : 0 ≤ C)
    (hz : ∀ i ∈ T, |(z i:ℝ)+SqAnDot (w i) ((Q:ℝ) • r)| * γ + δ ≤ 1/5)
    {f : ℕ} (he : C*G ≤ f) :
    SqTgLarge A (SqAnRows v e g w z) T N U f := by
  obtain ⟨c,hc⟩ := SqAnAngular_colors h hr g hU
  refine ⟨c, fun χ ψ hχ hψ hcol => ?_⟩
  obtain ⟨x,l,t,hlift,hx,hG,hl,ht⟩ := hc χ ψ hχ hψ hcol
  obtain ⟨y,_,hy'⟩ := hd x l t hlift.1
  refine ⟨y,fun i _ => SqAnLift_all hgen hlift hy' _, ?_⟩
  have hh := (SqAnLift_spikes hf hC hx hG hl ht hz).trans he
  rw [SqAnSum_ind] at hh
  simp only [SqAnRows,hy',SqAnEval, Int.cast_one, one_mul]
  exact_mod_cast hh

end



section
open Finset Module
open scoped RealInnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {B : E →ₗ[ℝ] (ι → ℝ)} {S : Finset ι}

noncomputable def SqTgRestrict (B : E →ₗ[ℝ] (ι → ℝ)) (S : Finset ι) :
    E →ₗ[ℝ] EuclideanSpace ℝ S where
  toFun x := WithLp.toLp 2 fun i : S => B x i
  map_add' x y := by ext i; simp
  map_smul' t x := by ext i; simp

omit [FiniteDimensional ℝ E] in
lemma SqTgRestrict_energy (B : E →ₗ[ℝ] (ι → ℝ)) (S : Finset ι) (x : E) :
    ‖SqTgRestrict B S x‖^2 = SqTgEnergy S (B x) := by
  rw [EuclideanSpace.real_norm_sq_eq, SqTgEnergy, ← sum_attach S]
  rfl

structure SqTgSpec (B : E →ₗ[ℝ] (ι → ℝ)) (S : Finset ι) where
  b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E
  d : Fin (finrank ℝ E) → ℝ
  quad : ∀ x : E, SqTgEnergy S (B x) = ∑ j, d j * ⟪b j, x⟫^2

set_option maxRecDepth 4096 in
noncomputable def SqTgSpectrum (B : E →ₗ[ℝ] (ι → ℝ)) (S : Finset ι) :
    SqTgSpec B S := by
  let T := SqTgRestrict B S
  let G := T.adjoint ∘ₗ T
  have hs : G.IsSymmetric := LinearMap.isSymmetric_adjoint_comp_self T
  let b := hs.eigenvectorBasis rfl
  let d := hs.eigenvalues rfl
  refine ⟨b, d, fun x => ?_⟩
  have h : ⟪G x,x⟫ = SqTgEnergy S (B x) := by
    change ⟪T.adjoint (T x), x⟫ = _
    rw [LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    exact SqTgRestrict_energy B S x
  rw [← h, ← b.sum_inner_mul_inner]
  apply sum_congr rfl
  intro j _
  rw [hs x (b j), show G (b j) = d j • b j from hs.apply_eigenvectorBasis rfl j,
    real_inner_smul_right, real_inner_comm x (b j)]
  ring

omit [FiniteDimensional ℝ E]
variable (s : SqTgSpec B S)

lemma SqTgDiag (j : Fin (finrank ℝ E)) :
    SqTgEnergy S (B (s.b j)) = s.d j := by
  rw [s.quad]
  simp [s.b.inner_eq_ite]

lemma SqTgDiag_nonneg (j : Fin (finrank ℝ E)) : 0 ≤ s.d j :=
  (SqTgDiag s j) ▸ SqTgEnergy_nonneg S (B (s.b j))

noncomputable def SqTgLow (c : ℝ) : Finset (Fin (finrank ℝ E)) :=
  univ.filter fun j => s.d j < c

lemma SqTgLow_mem {c : ℝ} {j : Fin (finrank ℝ E)} : j ∈ SqTgLow s c ↔ s.d j < c := by
  simp [SqTgLow]


noncomputable def SqTgPart (J : Finset (Fin (finrank ℝ E))) (x : E) : E :=
  ∑ j ∈ J, ⟪s.b j, x⟫ • s.b j

lemma SqTgPart_inner (J : Finset (Fin (finrank ℝ E))) (x : E) (i : Fin (finrank ℝ E)) :
    ⟪s.b i, SqTgPart s J x⟫ = if i ∈ J then ⟪s.b i, x⟫ else 0 := by
  simp [SqTgPart, inner_sum, real_inner_smul_right, s.b.inner_eq_ite]

lemma SqTgPart_quad (J : Finset (Fin (finrank ℝ E))) (x : E) :
    SqTgEnergy S (B (SqTgPart s J x)) = ∑ j ∈ J, s.d j * ⟪s.b j, x⟫^2 := by
  rw [s.quad]
  simp only [SqTgPart_inner, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]

lemma SqTgPart_norm (J : Finset (Fin (finrank ℝ E))) (x : E) :
    ‖SqTgPart s J x‖^2 = ∑ j ∈ J, ⟪s.b j,x⟫^2 := by
  rw [← s.b.sum_sq_inner_right]
  simp only [SqTgPart_inner, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, ← sum_filter, filter_mem_eq_inter, univ_inter]

lemma SqTgPart_decomp (J : Finset (Fin (finrank ℝ E))) (x : E) :
    SqTgPart s J x + SqTgPart s Jᶜ x = x := by
  unfold SqTgPart
  rw [sum_add_sum_compl, s.b.sum_repr']

lemma SqTgPart_energy (J : Finset (Fin (finrank ℝ E))) (x : E) :
    SqTgEnergy S (B (SqTgPart s J x)) + SqTgEnergy S (B (SqTgPart s Jᶜ x)) =
      SqTgEnergy S (B x) := by
  rw [SqTgPart_quad, SqTgPart_quad, sum_add_sum_compl, ← s.quad]

lemma SqTgPart_high (c : ℝ) (x : E) :
    c * ‖SqTgPart s (SqTgLow s c)ᶜ x‖^2 ≤
      SqTgEnergy S (B (SqTgPart s (SqTgLow s c)ᶜ x)) := by
  rw [SqTgPart_norm, SqTgPart_quad, mul_sum]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
    (not_lt.mp (fun h => (mem_compl.mp hj) ((SqTgLow_mem s).mpr h))) (sq_nonneg _)

lemma SqTgCoord_bound (x : E) (j : Fin (finrank ℝ E)) :
    s.d j * ⟪s.b j,x⟫^2 ≤ SqTgEnergy S (B x) := by
  rw [s.quad]
  exact single_le_sum (f := fun i => s.d i * ⟪s.b i,x⟫^2)
    (fun i _ => mul_nonneg (SqTgDiag_nonneg s i) (sq_nonneg _)) (mem_univ j)

end
