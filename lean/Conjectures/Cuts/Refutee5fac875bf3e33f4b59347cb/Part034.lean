import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part033

section
open Finset
open scoped Classical

section

open Filter

variable {A R j m t b k L : ℕ} {μ : ℝ}

set_option maxRecDepth 16384 in
lemma SqCgGraph_mesh (hR : 10^10 ≤ R) :
    1 < (((R^1000)^5:ℕ):ℝ) * (1/(R:ℝ)^4000) := by
  have hr : (10:ℝ)^10 ≤ R := by exact_mod_cast hR
  have hp : (0:ℝ) < R := by linarith
  rw [Nat.cast_pow,Nat.cast_pow,← pow_mul,
    show 1000*5 = 1000+4000 from rfl,pow_add,mul_assoc]
  rw [show (R:ℝ)^4000 * (1/(R:ℝ)^4000) = 1 by field_simp,mul_one]
  exact one_lt_pow₀ (by linarith) (by decide)

lemma SqCgGraph_accuracy (hR : 10^10 ≤ R) (hL : L ≤ R) (hj : j ≤ 1100) :
    (L:ℝ) * 2 * (1/(R:ℝ)^15000 + j*((R^900:ℕ)*(1/(R:ℝ)^4000)) +
      1/(R:ℝ)^15000) ≤ 1/40 := by
  have hr : (10:ℝ)^10 ≤ R := by exact_mod_cast hR
  have hp : (0:ℝ) < R := by linarith
  have h1 : (1:ℝ) ≤ R := by linarith
  have hu : 1/(R:ℝ)^15000 ≤ 1/(R:ℝ)^2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by decide))
  have hd : ((R^900:ℕ):ℝ)*(1/(R:ℝ)^4000) ≤ 1/(R:ℝ)^2 := by
    rw [Nat.cast_pow,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul,←pow_add]
    exact pow_le_pow_right₀ h1 (by decide)
  have hj' : (j:ℝ) ≤ 1100 := by exact_mod_cast hj
  calc
    _ ≤ (R:ℝ) * 2 * (1/(R:ℝ)^2 + 1100*(1/(R:ℝ)^2) + 1/(R:ℝ)^2) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) (by norm_num))
        (add_le_add (add_le_add hu (mul_le_mul hj' hd (by positivity) (by norm_num))) hu)
        (by positivity) (by positivity)
    _ = 2204/(R:ℝ) := by field_simp;ring
    _ ≤ _ := by rw [div_le_div_iff₀ hp (by norm_num)];linarith only [hr]

lemma SqCgGraph_length (ht : t = R^1000) (hR : 0 < R) (hμ : μ ≤ 1/1000) :
    ⌊(t:ℝ)^μ⌋₊ ≤ R := by
  subst t
  have hh : (1:ℝ) ≤ ((R^1000:ℕ):ℝ) := by exact_mod_cast one_le_pow₀ hR
  exact Nat.cast_le.mp ((Nat.floor_le (by positivity : 0 ≤ ((R^1000:ℕ):ℝ)^μ)).trans
    ((Real.rpow_le_rpow_of_exponent_le hh hμ).trans (SqMdThousand_small R).le))

lemma SqCgGraph_separation (ht : 0 < t) (hx : 2 ≤ (t:ℝ)^(μ/2))
    (hlog : 4*Real.log t ≤ (t:ℝ)^(μ/2)) :
    2*Real.log t ≤ (⌊(t:ℝ)^μ⌋₊:ℝ)*(1/(t:ℝ)^(μ/2)) := by
  let x := (t:ℝ)^(μ/2)
  have hx' : 0 < x := by unfold x;positivity
  have he : (t:ℝ)^μ = x*x := by
    unfold x
    rw [←Real.rpow_add (by positivity),add_halves]
  have hl := Nat.lt_floor_add_one ((t:ℝ)^μ)
  have hl' : x*x ≤ 2*(⌊(t:ℝ)^μ⌋₊:ℝ) := by
    have hu : 2 ≤ x := hx
    nlinarith only [hl,he,hu]
  rw [mul_one_div,le_div_iff₀ hx']
  linarith only [mul_le_mul_of_nonneg_right hlog hx'.le,hl']

lemma SqCgGraph_decay (ht : 0 < t) {z : ℝ} (hz : 2*Real.log t ≤ z) :
    Real.exp (-z) ≤ 1/(t:ℝ)^2 := by
  refine (Real.exp_le_exp.mpr (neg_le_neg hz)).trans_eq ?_
  rw [Real.exp_neg,two_mul,Real.exp_add,Real.exp_log (by positivity),one_div,pow_two]

structure SqCgGraphScale (μ : ℝ) (R t L : ℕ) : Prop where
  large : 10^10 ≤ R
  time : t = R^1000
  small : L ≤ R
  length : (L:ℝ) ≤ (t:ℝ)^μ
  test : Real.exp (-(L*(1/(t:ℝ)^(μ/2)))) ≤ 1/(R.sqrt:ℝ)
  column : ∀ A : ℕ, 1 ≤ A → Real.exp (-(A*L:ℝ)) ≤ 1/(t:ℝ)^2

lemma SqCgGraph_sqrt_time (R : ℕ) {n : ℕ} (hn : n ≠ 0) : R.sqrt ≤ R^n :=
  (Nat.sqrt_le_self R).trans (Nat.le_self_pow hn R)

lemma SqCgGraphScale_eventually (hμ : 0 < μ) (hμ' : μ ≤ 1/1000) :
    ∀ᶠ R : ℕ in atTop, SqCgGraphScale μ R (R^1000) ⌊((R^1000:ℕ):ℝ)^μ⌋₊ := by
  have hpow : Tendsto (fun R : ℕ => R^1000) atTop atTop := tendsto_pow_atTop (by decide)
  have hh : 0 < μ/2 := by positivity
  filter_upwards [eventually_ge_atTop (10^10:ℕ),hpow.eventually (SqMdPower_eventually hh 2),
    hpow.eventually (SqMdPolylog hh 4 1)] with R hR hx hlog
  have hp : 0 < R := lt_of_lt_of_le (by decide : 0 < 10^10) hR
  have ht := pow_pos hp 1000
  rw [pow_one] at hlog
  have hz := SqCgGraph_separation ht hx hlog
  refine ⟨hR,rfl,SqCgGraph_length rfl hp hμ',Nat.floor_le (by positivity),?_,?_⟩
  · have hb : R.sqrt ≤ R^1000 :=
      SqCgGraph_sqrt_time R (by decide)
    refine (SqCgGraph_decay ht hz).trans (one_div_le_one_div_of_le
      (Nat.cast_pos.mpr (Nat.sqrt_pos.mpr hp)) ?_)
    exact (Nat.cast_le.mpr hb).trans (le_self_pow₀ (by exact_mod_cast ht) (by decide))
  intro A hA
  apply SqCgGraph_decay ht
  have h₁ : (1:ℝ) ≤ ((R^1000:ℕ):ℝ)^(μ/2) := (by norm_num : (1:ℝ) ≤ 2).trans hx
  have h₂ : (1:ℝ) ≤ A := by exact_mod_cast hA
  exact hz.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _)
    (one_div_le_one_div_of_le zero_lt_one h₁ |>.trans (by norm_num))).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) h₂))

end
end




section
open Finset
open scoped Classical

section

variable {A R j m t b k L : ℕ} {μ : ℝ}

set_option maxRecDepth 65536 in
lemma SqCgGraph_rich (hs : SqCgGraphScale μ R t L) (hA : 10^10 ≤ A)
    (hb : R ≤ b) (hj : j ≤ 1100) :
    SqPrProb (fun C : Fin (A*b) → sqMRow (Fin b ⊕ Fin b) L =>
      ¬sqMRich j R.sqrt (R^900) (1/(R:ℝ)^15000) (1/(t:ℝ)^(μ/2)) C) ≤ 1/(R:ℝ) := by
  have hp := lt_of_lt_of_le (by decide : 0 < 10^10) hs.large
  have : NeZero b := ⟨(hp.trans_le hb).ne'⟩
  have : NeZero (A*b) := ⟨(Nat.mul_pos
    ((by decide : 0 < 10^10).trans_le hA) (hp.trans_le hb)).ne'⟩
  have : NeZero R.sqrt := ⟨(Nat.sqrt_pos.mpr hp).ne'⟩
  have he := sqMRichProb (I:=Fin (A*b)) (J:=Fin b ⊕ Fin b)
    (by positivity : 0 < 1/(R:ℝ)^4000) (SqCgGraph_mesh hs.large) (by positivity)
    (SqCgGraph_accuracy hs.large hs.small hj) hs.test
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at he
  exact he.trans (SqCgRows_cost hs.large hA hb hj)

lemma SqCgGraph_all (hs : SqCgGraphScale μ R t L) (hA : 10^10 ≤ A) (hb : R ≤ b) :
    SqPrProb (fun C : Fin (A*b) → sqMRow (Fin b ⊕ Fin b) L =>
      ¬ ∀ j : ℕ, j ≤ 1100 → sqMRich j R.sqrt (R^900)
      (1/(R:ℝ)^15000) (1/(t:ℝ)^(μ/2)) C) ≤ 1101*(1/(R:ℝ)) := by
  let bad (j : ℕ) (C : Fin (A*b) → sqMRow (Fin b ⊕ Fin b) L) :=
    ¬sqMRich j R.sqrt (R^900) (1/(R:ℝ)^15000) (1/(t:ℝ)^(μ/2)) C
  have hh : ((range 1101).card:ℝ) = 1101 := by rw [card_range];norm_num
  rw [← hh]
  refine SqPrProb_union_le (range 1101) bad ?_ (fun j hj =>
    SqCgGraph_rich hs hA hb (Nat.lt_succ_iff.mp (mem_range.mp hj)))
  intro C hC
  push Not at hC
  obtain ⟨j,hj,hbad⟩ := hC
  exact ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),hbad⟩

lemma SqCgGraph_time (hs : SqCgGraphScale μ R t L) : R ≤ t := by
  have he (n : ℕ) (hn : n ≠ 0) : R ≤ R^n := Nat.le_self_pow hn R
  exact (he 1000 (by decide)).trans_eq hs.time.symm

lemma SqCgGraph_columns (hs : SqCgGraphScale μ R t L) (hA : 10^10 ≤ A) (hb : R ≤ b)
    (ht : b ≤ t) :
    SqPrProb (fun C : Fin (A*b) → sqMRow (Fin b ⊕ Fin b) L =>
      ¬ ∀ x, ∑ i, |(SqAnWord (C i) x:ℝ)| ≤ 6*A*(L:ℝ)) ≤ 2/(R:ℝ) := by
  have hR := lt_of_lt_of_le (by decide : 0 < 10^10) hs.large
  have ht' := hR.trans_le (SqCgGraph_time hs)
  refine (SqCgColumn_prob (hR.trans_le hb) A L).trans ?_
  calc
    _ ≤ 2*(t:ℝ)*(1/(t:ℝ)^2) := mul_le_mul
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (by norm_num))
      (hs.column A ((by decide : 1 ≤ 10^10).trans hA)) (Real.exp_pos _).le (by positivity)
    _ = 2/(t:ℝ) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (Nat.cast_le.mpr (SqCgGraph_time hs))

theorem SqCgGraph_words (hs : SqCgGraphScale μ R t L) (hA : 10^10 ≤ A)
    (hb : R ≤ b) (ht : b ≤ t) :
    ∃ C : Fin (A*b) → sqMRow (Fin b ⊕ Fin b) L,
      (∀ j : ℕ, j ≤ 1100 → sqMRich j R.sqrt (R^900)
      (1/(R:ℝ)^15000) (1/(t:ℝ)^(μ/2)) C) ∧
      ∀ x, ∑ i, |(SqAnWord (C i) x:ℝ)| ≤ 6*A*(L:ℝ) := by
  have hR := lt_of_lt_of_le (by decide : 0 < 10^10) hs.large
  have : NeZero b := ⟨(hR.trans_le hb).ne'⟩
  have hh := (SqPrProb_or _ _).trans (add_le_add (SqCgGraph_all hs hA hb)
    (SqCgGraph_columns hs hA hb ht))
  have hr : (10:ℝ)^10 ≤ R := by exact_mod_cast hs.large
  have hcost : 1101*(1/(R:ℝ)) + 2/(R:ℝ) < 1 := by
    rw [mul_one_div,← add_div,div_lt_one (by positivity)]
    linarith
  obtain ⟨C,hC⟩ := SqPrProb_exists (hh.trans_lt hcost)
  exact ⟨C,of_not_not fun h => hC (Or.inl h),of_not_not fun h => hC (Or.inr h)⟩

end
end




section
open Finset
open scoped Classical

section

open Filter

variable {A R j m t b k L : ℕ} {μ : ℝ}

def SqCgGraphAt (μ : ℝ) (A R t b L : ℕ) : Prop :=
  ∃ C : Fin (A*b) → sqMRow (Fin b ⊕ Fin b) L, (∀ j : ℕ, j ≤ 1100 → sqMRich j R.sqrt (R^900)
      (1/(R:ℝ)^15000) (1/(t:ℝ)^(μ/2)) C) ∧
      SqAnOperator (Matrix.of fun i => SqAnWord (C i)) ((t:ℝ)^(3*μ))

theorem SqCgGraph_select (hs : SqCgGraphScale μ R t L) (hA : 10^10 ≤ A)
    (hb : R ≤ b) (ht : b ≤ t)
    (hschur : ∀ {C : SqTwGraph b (A*b)},
      (∀ j, ∑ x, |(C j x:ℝ)| ≤ 2*(t:ℝ)^μ) →
      (∀ x, ∑ j, |(C j x:ℝ)| ≤ 6*A*(t:ℝ)^μ) →
      SqAnOperator C ((t:ℝ)^(3*μ))) :
    SqCgGraphAt μ A R t b L := by
  obtain ⟨C,hr,hc⟩ := SqCgGraph_words hs hA hb ht
  refine ⟨C,hr,hschur ?_ ?_⟩
  · intro j
    exact (SqCgRow_norm (C j)).trans (mul_le_mul_of_nonneg_left hs.length (by norm_num))
  intro x
  exact (hc x).trans (mul_le_mul_of_nonneg_left hs.length (by positivity))

theorem SqCgGraph_uniform (hμ : 0 < μ) (hμ' : μ ≤ 1/1000) (hA : 10^10 ≤ A) :
    ∀ᶠ R : ℕ in atTop, ∀ b : ℕ, R ≤ b → b ≤ R^1000 →
      SqCgGraphAt μ A R (R^1000) b ⌊((R^1000:ℕ):ℝ)^μ⌋₊ := by
  have hp : Tendsto (fun R : ℕ => R^1000) atTop atTop := tendsto_pow_atTop (by decide)
  have he := SqTwSchur_eventually (μ:=fun _ => μ) (i:=0) hμ 2 (6*A) (by norm_num)
  filter_upwards [SqCgGraphScale_eventually hμ hμ',hp.eventually he] with R hs hschur
  intro b hb ht
  exact SqCgGraph_select hs hA hb ht hschur

lemma SqCgGraph_min (R : ℕ) {n : ℕ} (hn : n ≠ 0) : R ≤ R^n :=
  Nat.le_self_pow hn R

theorem SqCgGraph_eventually (hμ : 0 < μ) (hμ' : μ ≤ 1/1000) (hA : 10^10 ≤ A) :
    ∀ᶠ R : ℕ in atTop, ∀ b : ℕ, R^990 ≤ b → b ≤ R^1000 →
      ∃ C : Fin (A*b) → sqMRow (Fin b ⊕ Fin b) ⌊((R^1000:ℕ):ℝ)^μ⌋₊,
        (∀ j : ℕ, j ≤ 1100 → sqMRich j R.sqrt (R^900)
          (1/(R:ℝ)^15000) (1/((R^1000:ℕ):ℝ)^(μ/2)) C) ∧
        SqAnOperator (Matrix.of fun i => SqAnWord (C i)) (((R^1000:ℕ):ℝ)^(3*μ)) := by
  filter_upwards [SqCgGraph_uniform hμ hμ' hA] with R hr
  intro b hb ht
  exact hr b ((SqCgGraph_min R (by decide)).trans hb) ht

end
end




section
open Finset
open scoped Classical

section

open Filter

variable {J n D A i R t b k : ℕ} {B K : ℕ → ℕ} {μ : ℕ → ℝ} {α : ℝ}

theorem SqCgCount_upper (B : ℕ → ℕ) (i : ℕ) :
    ∀ᶠ t : ℕ in atTop, SqTwCount B t i ≤ t := by
  filter_upwards [SqMdLog_eventually (2*B i),eventually_gt_atTop (1:ℕ)] with t hlog ht
  have hp := Real.log_pos (by exact_mod_cast ht : (1:ℝ) < t)
  apply (Nat.cast_le (α:=ℝ)).mp
  apply le_of_mul_le_mul_right _ hp
  refine (SqTwCount_log ht B i).2.trans ?_
  rw [mul_comm (t:ℝ)]
  exact mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg _)

theorem SqCgCount_band (hb : 0 < B i) :
    ∀ᶠ R : ℕ in atTop, R^990 ≤ SqTwCount B (R^1000) i ∧ SqTwCount B (R^1000) i ≤ R^1000 := by
  have hp : Tendsto (fun R : ℕ => R^1000) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [hp.eventually (SqTwWidth_eventually
    (by norm_num : (990:ℝ)/1000 < 1) 1),hp.eventually (SqCgCount_upper B i)] with R hw ht
  rw [one_mul,SqMdThousand R (n:=990) (by norm_num),←Nat.cast_pow] at hw
  exact ⟨(Nat.cast_le.mp hw).trans (Nat.le_mul_of_pos_left _ hb),ht⟩

theorem SqCgGraphCount_eventually (h : SqTwConstants J n D A B K μ α) (hA : 10^10 ≤ A) :
    ∀ᶠ R : ℕ in atTop, ∀ i < J,
      ∃ C : Fin (SqTwCount K (R^1000) i) →
        sqMRow (Fin (SqTwCount B (R^1000) i) ⊕ Fin (SqTwCount B (R^1000) i))
          ⌊((R^1000:ℕ):ℝ)^(μ i)⌋₊,
        (∀ j : ℕ, j ≤ 1100 → sqMRich j R.sqrt (R^900)
          (1/(R:ℝ)^15000) (1/((R^1000:ℕ):ℝ)^(μ i/2)) C) ∧
        SqAnOperator (Matrix.of fun a => SqAnWord (C a)) (SqTwF μ (R^1000) i) := by
  apply SqTwEventually_lt
  intro i hi
  have hμ := h.exponents.pos.trans_le (h.exponents.low i hi)
  filter_upwards [SqCgCount_band (h.pos i hi),
    SqCgGraph_eventually hμ (h.exponents.high i hi) hA] with R hb hg
  have he : SqTwCount K (R^1000) i = A*SqTwCount B (R^1000) i := by
    rw [SqTwCount,SqTwCount,h.mix i hi,mul_assoc]
  rw [he]
  exact hg _ hb.1 hb.2

end
end




section
open Finset
open scoped Classical

section

open Filter

variable {J n D A i R t b k c : ℕ} {B K : ℕ → ℕ} {μ : ℕ → ℝ} {α : ℝ}

theorem SqCgGraph_mixer {a : ℝ} (hμ : 0 < a) (hμ' : a ≤ 1/1000) (hA : 10^10 ≤ A) :
    ∀ᶠ R : ℕ in atTop, ∀ b : ℕ, R ≤ b → b ≤ R^1000 →
      SqMxGraphAt R (R^1000) a b (A*b) := by
  filter_upwards [SqCgGraph_uniform hμ hμ' hA] with R hr
  intro b hb ht
  exact hr b hb ht

def SqCgGraphReady (J R t : ℕ) (B K : ℕ → ℕ) (μ : ℕ → ℝ) : Prop :=
  ∀ i < J, ∃ C : SqTwGraph (SqTwCount B t i) (SqTwCount K t i),
    SqAnOperator C (SqTwF μ t i) ∧ SqTwRichGraph R t (μ i) C

theorem SqCgGraphReady_eventually (h : SqTwConstants J n D A B K μ α) (hA : 10^10 ≤ A) :
    ∀ᶠ R : ℕ in atTop, SqCgGraphReady J R (R^1000) B K μ := by
  filter_upwards [SqCgGraphCount_eventually h hA] with R hg
  intro i hi
  exact SqTwRichGraph_exists.mpr (hg i hi)

theorem SqCgGraphInstalled (ht : SqTwInputs J n D A c t B K μ α)
    (hg : SqCgGraphReady J R t B K μ) :
    ∃ (X : SqTwLayers (SqTwCount B t) (SqTwCount K t)) (γ : Fin J → ℝ),
      SqTwRealized J D t (t^c) μ α
        (SqTwRichLevels R t c μ α (SqTwCount B t) (SqTwCount K t)) X ∧
      sqMLinks (SqTwG α D t) (fun j : Fin J => (X j.val).val) ∧
      (∀ j : Fin J, SqMdSpread (X j.val).val (SqTwG α D t ^ (J-j.val)) (t^c) (γ j)) ∧
      (∀ j, SqMdReady (SqMdQ α t) (SqMdB α t) (t^c) (γ j)) :=
  SqTwInstalled (Q:=fun j => SqTwRichGraph R t (μ j)) ht hg

theorem SqCgGraphInstalled_eventually (h : SqTwConstants J n D A B K μ α) (hA : 10^10 ≤ A)
    (hc : 991 ≤ c) :
    ∀ᶠ R : ℕ in atTop, let t := R^1000
      SqTwInputs J n D A c t B K μ α ∧
      ∃ (X : SqTwLayers (SqTwCount B t) (SqTwCount K t)) (γ : Fin J → ℝ),
      SqTwRealized J D t (t^c) μ α
        (SqTwRichLevels R t c μ α (SqTwCount B t) (SqTwCount K t)) X ∧
      sqMLinks (SqTwG α D t) (fun j : Fin J => (X j.val).val) ∧
      (∀ j : Fin J, SqMdSpread (X j.val).val (SqTwG α D t ^ (J-j.val)) (t^c) (γ j)) ∧
      (∀ j, SqMdReady (SqMdQ α t) (SqMdB α t) (t^c) (γ j)) := by
  filter_upwards [SqTwInputs_power h hc,SqCgGraphReady_eventually h hA] with R ht hg
  exact ⟨ht,SqCgGraphInstalled ht hg⟩

end
end




section
open Finset Filter Matrix
open scoped BigOperators Classical

variable {T : SqAnTower} {p : SqRdSetup}
    {J D F A L C R m l n : ℕ} {B K : ℕ → ℕ} {μ : ℕ → ℝ} {M H : ℝ}

variable {X : SqTwLayers (SqTwCount B (R^1000)) (SqTwCount K (R^1000))}
    {γ : Fin J → ℝ}

theorem sqMRealizedTower (h : SqTwCodeInputs J n (100*D) A C R B K μ p.α)
    (z : sqMPlan (SqAnTower.actual p.α (R^1000) J L) p (SqTwG p.α (100*D) (R^1000))
      R D F C m l (SqTwSizeConst J B K) 1 M)
    (hx : SqTwRealized J (100*D) (R^1000) ((R^1000)^C) μ p.α
      (SqTwRichLevels R (R^1000) C μ p.α (SqTwCount B (R^1000)) (SqTwCount K (R^1000))) X)
    (hl : sqMLinks (SqTwG p.α (100*D) (R^1000)) (fun j : Fin J => (X j.val).val))
    (hs : ∀ j : Fin J, SqMdSpread (X j.val).val (SqTwG p.α (100*D) (R^1000) ^ (J-j.val))
      ((R^1000)^C) (γ j))
    (hv : ∀ j, SqMdReady (SqMdQ p.α (R^1000)) (SqMdB p.α (R^1000)) ((R^1000)^C) (γ j)) :
    ∃ U : Fin J → Finset ℤ, sqMainTower J D F (R^1000) U := by
  let T := SqAnTower.actual p.α (R^1000) J L
  have ht : R ≤ T.t := SqCgTime z.root.time
  refine sqMLayers (T:=T) z.step ((by decide : 2 ≤ 40000).trans (z.minimum.trans ht))
    ((by decide : 3 ≤ 1000).trans z.gap) (z.tests.slots.trans ht) (z.tests.digit.trans ht) hl ?_
  intro i
  have hr := h.ranks i.val i.isLt
  have hb : 0 < SqTwCount B (R^1000) i.val :=
    (pow_pos z.root.positive _).trans_le hr.lower
  have : NeZero (SqTwCount B (R^1000) i.val) := ⟨hb.ne'⟩
  have : NeZero (SqTwCount K (R^1000) i.val) := ⟨(hb.trans_le hr.order).ne'⟩
  have hh := (hx i.val i.isLt).good
  have hc := SqTwInputs_card h.input i.isLt
  have hu := SqTwAll_small hh h.input.mx.tower.fixedBounds.exponents i.isLt z.root.positive
  have hd : sqMLayerData T p (SqTwG p.α (100*D) (R^1000)) R C i.val
      (SqTwSizeConst J B K) 1 (X i.val) :=
    ⟨i.isLt, SqTwRealized_local (T:=T) hx i, hu, (SqTwCodeInputs_size h i.isLt).letters,
      hc.1,hc.2,⟨_,hh.extra.base.sized⟩,⟨_,hh.extra.mix.sized⟩,⟨γ i,hs i,hv i⟩,
      SqTwCodeInputs_ready (T:=T) h hx i (z.code i.isLt)⟩
  exact hd.valid z

end




section
open Finset Filter Matrix
open scoped BigOperators Classical

variable {T : SqAnTower} {p : SqRdSetup}
    {J D F A L C R m l n : ℕ} {B K : ℕ → ℕ} {μ : ℕ → ℝ} {M H : ℝ}
open Erdos789

theorem sqMConstructionEventually (J : ℕ) (hf : 1 ≤ F)
    (hc : 10^10*(D:ℝ)*10000 ≤ (F:ℝ)^2) :
    ∀ᶠ R : ℕ in atTop, ∃ U : Fin J → Finset ℤ, sqMainTower J D F (R^1000) U := by
  obtain ⟨n,B,K,p,M,h,v⟩ :=
    sqMCalibration_exists J D F 20000 (A:=10^10) (by decide)
  obtain ⟨m,l,hp⟩ := v.plan J le_rfl (L:=10^7) (by decide) (by decide) hf hc
  have he := SqTwCodeInputs_eventually h v.rate (by decide : 991 ≤ 20000)
  have hg := SqCgGraphReady_eventually h le_rfl
  filter_upwards [hp,he,hg] with R z hr hw
  obtain ⟨X,γ,hx,hl,hs,hv⟩ := SqCgGraphInstalled hr.input hw
  exact sqMRealizedTower hr z hx hl hs hv

lemma sqMThresholdSub {A : Finset ℤ} {k : ℕ} (h : HasCapacityBound A k)
    (hn : n ≤ A.card) : subsetSumThreshold n ≤ k := by
  obtain ⟨B,hB,rfl⟩ := exists_subset_card_eq hn
  have hc : HasCapacityBound B k := fun S hs => h S (hs.trans hB)
  exact hc.threshold_le

lemma sqMPowerMesh {E a : ℕ} (ha : 1 ≤ a) (he : E ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∃ r : ℕ, R ≤ r ∧ n ≤ a*r^E ∧ a*r^E ≤ 2^E*n := by
  filter_upwards [eventually_gt_atTop (a*(R+1)^E)] with n hn
  have h : ∃ r : ℕ, n ≤ a*r^E :=
    ⟨n,(Nat.le_self_pow he _).trans (Nat.le_mul_of_pos_left _ ha)⟩
  let r := Nat.find h
  have hi : n ≤ a*r^E := Nat.find_spec h
  have hgt : R+1 < r := by
    by_contra! hle
    exact hn.not_ge (hi.trans (by gcongr))
  have hs : a*(r-1)^E < n := lt_of_not_ge (Nat.find_min h (show r-1 < r by omega))
  refine ⟨r,by omega,hi,?_⟩
  calc
    _ ≤ a*(2*(r-1))^E := by gcongr; omega
    _ = 2^E*(a*(r-1)^E) := by rw [mul_pow,mul_left_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hs.le

end



section
open Finset Filter Matrix
open scoped BigOperators Classical

variable {T : SqAnTower} {p : SqRdSetup}
    {J D F A L C R m l n : ℕ} {B K : ℕ → ℕ} {μ : ℕ → ℝ} {M H : ℝ}
open Erdos789 Asymptotics
open scoped Asymptotics

lemma sqMScaledGrowth (C s : ℕ) (hs : 4*C*2^2000 ≤ s)
    (hi : s^19 * R^2000 ≤ 2^2000 * n) :
    C * (s^9*R^1000 + s^9*R^1000)^2 ≤ n := by
  apply le_of_mul_le_mul_left _ (pow_pos (by decide : 0 < (2:ℕ)) 2000)
  calc
    _ = 4*C*2^2000 * (s^9*R^1000)^2 := by
      have hi' (b y : ℕ) : b*(C*(y+y)^2) = 4*C*b*y^2 := by ring
      exact hi' _ _
    _ ≤ s * (s^9*R^1000)^2 := Nat.mul_le_mul_right _ hs
    _ = s^19 * R^2000 := by ring
    _ ≤ _ := hi

theorem sqMThresholdSmall (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (subsetSumThreshold n)^2 ≤ n := by
  let s := max (10^14) (4*C*2^2000)
  have hs : 10^14 ≤ s := le_max_left _ _
  have hs' : 1 ≤ s := (by decide : 1 ≤ 10^14).trans hs
  have hc : 10^10*(↑(s^10):ℝ)*10000 ≤ (↑(s^9):ℝ)^2 := by
    have ha : (10:ℝ)^14 ≤ (s:ℝ)^8 := by
      exact_mod_cast hs.trans (Nat.le_self_pow (by decide : 8 ≠ 0) s)
    push_cast
    calc
      _ = (10:ℝ)^14 * (s:ℝ)^10 := by ring
      _ ≤ (s:ℝ)^8 * (s:ℝ)^10 := by gcongr
      _ = _ := by ring
  obtain ⟨R,hr⟩ := eventually_atTop.mp
    (sqMConstructionEventually (s^9) (F:=s^9) (one_le_pow₀ hs') hc)
  filter_upwards [sqMPowerMesh (R:=R) (one_le_pow₀ (n:=19) hs') (by decide : 2000 ≠ 0)]
    with n hn
  obtain ⟨r,hR,hlo,hhi⟩ := hn
  obtain ⟨U,hu⟩ := hr r hR
  have hv := sqMThresholdSub hu.bound (n:=n) (by rw [hu.card]; convert hlo using 1; ring)
  exact (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hv 2)).trans
    (sqMScaledGrowth C s (le_max_right _ _) hhi)

theorem sqMLittleO :
    (fun n : ℕ => (subsetSumThreshold n : ℝ)) =o[atTop] (fun n => Real.sqrt (n : ℝ)) := by
  apply IsLittleO.of_bound
  intro c hc
  obtain ⟨C,hC⟩ := exists_nat_gt (1/c^2)
  have hC' : 1 ≤ c^2*(C:ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity)).mp hC).le
  filter_upwards [sqMThresholdSmall C] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have he : (C:ℝ) * (subsetSumThreshold n:ℝ)^2 ≤ n := by exact_mod_cast hn
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ c^2*(C:ℝ)*(subsetSumThreshold n:ℝ)^2 :=
      le_mul_of_one_le_left (sq_nonneg _) hC'
    _ = c^2*((C:ℝ)*(subsetSumThreshold n:ℝ)^2) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left he (sq_nonneg _)

end



section
open Filter Erdos789 Asymptotics
open scoped Asymptotics



theorem sqMNegative :
    ¬ ((fun n : ℕ => (subsetSumThreshold n : ℝ)) =Θ[atTop]
      (fun n => Real.sqrt (n : ℝ))) := by
  intro ht
  have hh := ht.isBigO_symm.trans_isLittleO sqMLittleO
  have hn : ∃ᶠ n : ℕ in atTop, Real.sqrt (n:ℝ) ≠ 0 := by
    apply Eventually.frequently
    filter_upwards [eventually_gt_atTop 0] with n hn
    positivity
  exact hh.not_isBigO hn (isBigO_refl _ _)

end
