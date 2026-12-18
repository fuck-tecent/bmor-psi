import Conjectures.Erdos.P82.Part006

section SourceConditionChoice
namespace Bounty.Regular82.Condition
open Finset Selection
open scoped Classical
noncomputable section
variable {X W S : Type} [Fintype X] [Fintype W] [Fintype S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_div (μ : Law X) (f : X → ℝ) (a : ℝ) :
    μ.mean (fun x => f x / a) = μ.mean f / a := by
  simp only [div_eq_mul_inv, Law.mean_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem abs_quarter {x : ℝ} (h : 16 * x ^ 2 ≤ 1) : |x| ≤ 1 / 4 := by
  rw [abs_le]
  constructor <;> nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joint_choice [Nonempty S] (μ : Law X) (word : X → W) (total : X → S)
    (good : W → Prop) (plus minus : S → ℝ) (D E : X → ℝ)
    (hD : ∀ x, 0 ≤ D x) (hE : ∀ x, 0 ≤ E x)
    {r d e : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (he : 0 < e)
    (hbudget : μ.prob (fun x => ¬good (word x)) +
      16 * μ.mean (fun x => plus (total x) ^ 2) +
      16 * μ.mean (fun x => minus (total x) ^ 2) +
      r + μ.mean D / d + μ.mean E / e < 1) :
    ∃ z : W × S, ∃ hz : 0 < atom μ (fun x => (word x, total x)) z,
      good z.1 ∧ |plus z.2| ≤ 1/4 ∧ |minus z.2| ≤ 1/4 ∧
      r / Fintype.card S * atom μ word z.1 ≤ atom μ (fun x => (word x, total x)) z ∧
      (μ.given (fun x => (word x, total x) = z) hz).mean D ≤ d ∧
      (μ.given (fun x => (word x, total x) = z) hz).mean E ≤ e := by
  let key := fun x => (word x, total x)
  let k := r / (Fintype.card S : ℝ)
  have hk : 0 ≤ k := by unfold k; positivity
  let cost : X → ℝ := fun x =>
    (if ¬good (word x) then 1 else 0) +
    16 * plus (total x) ^ 2 + 16 * minus (total x) ^ 2 +
    k * inverseAtom μ word total (key x) +
    posterior μ key D (key x) / d + posterior μ key E (key x) / e
  have hi : k * μ.mean (fun x => inverseAtom μ word total (key x)) ≤ r := by
    refine le_trans (mul_le_mul_of_nonneg_left (mean_inverse_le μ word total) hk) ?_
    have hs : (Fintype.card S : ℝ) ≠ 0 := by positivity
    exact le_of_eq (div_mul_cancel₀ _ hs)
  have hc : μ.mean cost < 1 := by
    have heq : μ.mean (fun x => if ¬good (word x) then 1 else 0) =
        μ.prob (fun x => ¬good (word x)) := by
      unfold Law.prob
      apply congrArg μ.mean
      funext x
      by_cases h : good (word x) <;> simp [h]
    unfold cost
    simp only [Law.mean_add, Law.mul_mean, mean_div, heq]
    exact lt_of_le_of_lt (add_le_add (add_le_add (add_le_add le_rfl hi)
      (div_le_div_of_nonneg_right (mean_posterior_le μ key D hD) hd.le))
      (div_le_div_of_nonneg_right (mean_posterior_le μ key E hE) he.le)) hbudget
  obtain ⟨x, hx, h⟩ := below_one μ cost hc
  have hp := atom_pos μ key hx
  have hp' : 0 ≤ k * inverseAtom μ word total (key x) :=
    mul_nonneg hk (div_nonneg (atom_nonneg μ word _) hp.le)
  have hb : 0 ≤ (if ¬good (word x) then (1:ℝ) else 0) := by split <;> norm_num
  have ha := sq_nonneg (plus (total x))
  have hm := sq_nonneg (minus (total x))
  have hD' := div_nonneg (posterior_nonneg μ key D hD (key x)) hd.le
  have hE' := div_nonneg (posterior_nonneg μ key E hE (key x)) he.le
  unfold cost at h
  refine ⟨key x, hp, ?_, abs_quarter ?_, abs_quarter ?_, ?_, ?_, ?_⟩
  · change good (word x)
    by_contra hbad
    simp only [hbad, not_false_eq_true, ↓reduceIte] at h
    linarith only [h, ha, hm, hD', hE', hp']
  · change 16 * plus (total x) ^ 2 ≤ 1
    linarith only [h, hb, hm, hD', hE', hp']
  · change 16 * minus (total x) ^ 2 ≤ 1
    linarith only [h, hb, ha, hD', hE', hp']
  · have hi' : k * inverseAtom μ word total (key x) ≤ 1 := by
      linarith only [h, ha, hm, hb, hD', hE']
    unfold inverseAtom at hi'
    rw [← mul_div_assoc, div_le_iff₀ hp, one_mul] at hi'
    exact hi'
  · have hd' : posterior μ key D (key x) / d ≤ 1 := by
      linarith only [h, ha, hm, hb, hp', hE']
    rw [div_le_iff₀ hd, one_mul] at hd'
    rw [mean_given_eq μ key]
    exact hd'
  · have he' : posterior μ key E (key x) / e ≤ 1 := by
      linarith only [h, ha, hm, hb, hp', hD']
    rw [div_le_iff₀ he, one_mul] at he'
    rw [mean_given_eq μ key]
    exact he'
end
end Bounty.Regular82.Condition
end SourceConditionChoice
section SourceConditionFix
namespace Bounty.Regular82.Condition
open Finset Selection
open scoped Classical
noncomputable section
variable {X W S I : Type} [Fintype X] [Fintype W] [Fintype I] [Fintype S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sumLabel [AddCommMonoid S] (p : X → S) (y : I → X) := ∑ i, p (y i)
omit [Fintype S] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bias_iid [AddCommMonoid S] (i : I) (μ : Law X) (p : X → S) (bias : S → ℝ)
    {b : ℝ} (h : ∀ s, μ.mean (fun x => bias (p x + s) ^ 2) ≤ b) :
    (iid I μ).mean (fun y => bias (sumLabel p y) ^ 2) ≤ b := by
  unfold iid
  rw [Law.resample_one _ i]
  apply Law.mean_le
  intro y
  have he (x : X) : sumLabel p (Function.update y i x) =
      p x + ∑ j ∈ univ.erase i, p (y j) := by
    unfold sumLabel
    rw [← add_sum_erase _ _ (mem_univ i), Function.update_self]
    apply congrArg (p x + ·)
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp_rw [he]
  exact h _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def wordLaw (μ : Law X) (word : X → W) (hp : ∀ w, 0 < atom μ word w) (w : I → W) :
    Law (I → X) :=
  Law.product fun i => μ.given (fun x => word x = w i) (hp (w i))
omit [Fintype W] [Fintype S] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_pair (μ : Law X) (word : X → W) (hp : ∀ w, 0 < atom μ word w)
    (total : (I → X) → S) (w : I → W) (s : S)
    (h : 0 < atom (iid I μ) (fun y => (words word y, total y)) (w,s)) {a : ℝ}
    (ha : a * atom (iid I μ) (words word) w ≤
      atom (iid I μ) (fun y => (words word y, total y)) (w,s)) :
    ∃ hs : 0 < atom (wordLaw μ word hp w) total s,
      a ≤ atom (wordLaw μ word hp w) total s ∧
      (iid I μ).given (fun y => (words word y, total y) = (w,s)) h =
      (wordLaw μ word hp w).given (fun y => total y = s) hs := by
  obtain ⟨hw, hs, he, eq⟩ := given_pair (iid I μ) (words word) total w s h
  have hw' : (iid I μ).given (fun y => words word y = w) hw = wordLaw μ word hp w :=
    words_given μ word w hw (fun i => hp _)
  rw [← hw']
  refine ⟨hs, ?_, eq⟩
  rw [he]
  exact (le_div_iff₀ hw).mpr ha
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fix_data [Nonempty W] [AddCommMonoid S] (i : I)
    (μ : Law X) (word : X → W) (hp : ∀ w, 0 < atom μ word w)
    (p : X → S) (good : (I → W) → Prop) (plus minus : S → ℝ)
    (D E : (I → X) → ℝ) (hD : ∀ y, 0 ≤ D y) (hE : ∀ y, 0 ≤ E y)
    {r d e b b₁ b₂ : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (he : 0 < e)
    (hflat : ∀ w, atom μ word w * Fintype.card W ≤ b)
    (hplus : ∀ s, μ.mean (fun x => plus (p x + s) ^ 2) ≤ b₁)
    (hminus : ∀ s, μ.mean (fun x => minus (p x + s) ^ 2) ≤ b₂)
    (hbudget : b ^ Fintype.card I * (Law.uniform (I → W)).prob (fun w => ¬ good w) +
        16 * b₁ + 16 * b₂ + r + (iid I μ).mean D / d + (iid I μ).mean E / e < 1) :
    ∃ w : I → W, ∃ s : S, ∃ hs : 0 < atom (wordLaw μ word hp w) (sumLabel p) s,
      good w ∧ |plus s| ≤ 1 / 4 ∧ |minus s| ≤ 1 / 4 ∧
      r / Fintype.card S ≤ atom (wordLaw μ word hp w) (sumLabel p) s ∧
      ((wordLaw μ word hp w).given (fun y => sumLabel p y = s) hs).mean D ≤ d ∧
      ((wordLaw μ word hp w).given (fun y => sumLabel p y = s) hs).mean E ≤ e := by
  have h₁ := bias_iid i μ p plus hplus
  have h₂ := bias_iid i μ p minus hminus
  have h₃ := words_event μ word (fun w => ¬good w) hflat
  have hcost := lt_of_le_of_lt
    (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add h₃ (mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ 16 by norm_num)))
      (mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ 16 by norm_num))) le_rfl)
      le_rfl) le_rfl) hbudget
  obtain ⟨⟨w,s⟩, hz, hgood, hpos, hneg, hlow, hdeg, herr⟩ :=
    joint_choice (iid I μ) (words word) (sumLabel p) good plus minus D E hD hE hr hd he hcost
  obtain ⟨hs,hmass,heq⟩ := fixed_pair μ word hp (sumLabel p) w s hz hlow
  refine ⟨w,s,hs,hgood,hpos,hneg,hmass,?_,?_⟩
  · rw [← heq]; exact hdeg
  · rw [← heq]; exact herr
end
end Bounty.Regular82.Condition
end SourceConditionFix
section SourceConditionBridge
namespace Bounty.Regular82.Condition
open Finset Selection Pool
open scoped Classical
noncomputable section
variable {V F I : Type} [Fintype V] [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_bias [Add F] {S T : Set V} (hs : S.Nonempty) (ht : T.Nonempty)
    (χ : V → F → ℝ) (b : V → ℝ) (p : V → F)
    {K : V → V → ℝ} {ε : ℝ} (hop : NormLE S T K ε)
    (hmul : ∀ x ∈ S, ∀ a c, χ x (a + c) = χ x a * χ x c)
    (hsq : ∀ x ∈ S, ∀ a, χ x a ^ 2 = 1)
    (hb : ∀ x ∈ S, b x ^ 2 = 1)
    (href : ∀ x ∈ S, ∀ y ∈ T, K x y = b x * χ x (p y)) (s : F) :
    (onSet T ht).mean
      (fun y => ((onSet S hs).mean fun x => χ x (p y + s)) ^ 2) ≤ ε ^ 2 := by
  let f := fun x => b x * χ x s
  have hf : ∀ x ∈ S, f x ^ 2 ≤ 1 := by
    intro x hx
    simp only [f, mul_pow, hb x hx, hsq x hx, one_mul, le_refl]
  refine le_of_eq_of_le ?_ (operator_uniform hs ht hop f hf)
  rw [onSet_mean, onSet_mean T]
  apply congrArg (· / (T.ncard : ℝ))
  apply sum_congr rfl
  intro y hy
  rw [onSet_mean, onSet_mean]
  apply congrArg (· ^ 2)
  apply congrArg (· / (S.ncard : ℝ))
  apply sum_congr rfl
  intro x hx
  have hx' := Set.mem_toFinset.mp hx
  rw [hmul x hx', href x hx' y (Set.mem_toFinset.mp hy)]
  unfold f
  calc
    _ = b x ^ 2 * (χ x (p y) * χ x s) := by rw [hb x hx', one_mul]
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def editRisk (ν : Law (I → V)) (edit : V → V → ℝ) (x : V) : ℝ :=
  ∑ i, ν.mean fun y => edit x (y i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_risk (μ : Law V) (ν : Law (I → V)) (edit : V → V → ℝ) :
    μ.mean (editRisk ν edit) =
    ν.mean (fun y => ∑ i, μ.mean (fun x => edit x (y i))) := by
  unfold editRisk
  rw [Law.mean_sum, Law.mean_sum]
  apply sum_congr rfl
  intro i _
  exact Law.mean_comm μ ν (fun x y => edit x (y i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eligible_risk {S : Set V} (hs : S.Nonempty)
    (χ : V → ℝ) (bank : V → Prop) (ν : Law (I → V)) (edit : V → V → ℝ)
    (hedit : ∀ x y, 0 ≤ edit x y)
    (hχ : ∀ x ∈ S, χ x = 1 ∨ χ x = -1) (hbal : |(onSet S hs).mean χ| ≤ 1/4)
    {β e θ : ℝ} (hθ : 0 < θ)
    (hb : (onSet S hs).prob bank ≤ β)
    (he : ν.mean (fun y => ∑ i, (onSet S hs).mean (fun x => edit x (y i))) ≤ e)
    (hcost : β + e / θ ≤ 1 / 8) :
    (S.ncard : ℝ) / 4 ≤ ((eligible S χ bank (editRisk ν edit) θ).ncard : ℝ) := by
  have hp := size_pos hs
  apply eligible_large _ _ _ _ hθ hχ
  · rw [onSet_mean, abs_div, abs_of_pos hp, div_le_iff₀ hp] at hbal
    linarith only [hbal]
  · exact fun x _ => sum_nonneg fun i _ => ν.mean_nonneg fun y => hedit x (y i)
  · rw [Law.prob, onSet_mean, div_le_iff₀ hp] at hb
    rw [← mean_risk, onSet_mean, div_le_iff₀ hp] at he
    have hh := div_le_div_of_nonneg_right he hθ.le
    rw [mul_div_right_comm] at hh
    linarith only [hb,hh,mul_le_mul_of_nonneg_right hcost hp.le]
end
end Bounty.Regular82.Condition
end SourceConditionBridge
section SourceConditionPosterior
namespace Bounty.Regular82.Condition
open Finset Selection Pool
open scoped Classical
noncomputable section
variable {V F I W : Type} [Fintype V] [Fintype I] [AddCommGroup F]
  {G : SimpleGraph V} {P U : Finset V} {A : V → V → ZMod 2} {ε : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def law (P : Finset V) (hp : P.Nonempty) := onSet (P : Set V) (by simpa using hp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem law_mean (hp : P.Nonempty) (f : V → ℝ) :
    (law P hp).mean f = (∑ x ∈ P, f x) / P.card := by
  unfold law
  simp only [onSet_mean, Set.ncard_coe_finset, Finset.toFinset_coe]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem law_wt (hp : P.Nonempty) (x : V) : (law P hp).wt x = Trace.uniform P x := by
  simp only [law, onSet, Finset.toFinset_coe]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem law_atom (hp : P.Nonempty) (x : V) : (law P hp).wt x ≤ (P.card : ℝ)⁻¹ := by
  rw [law_wt]
  unfold Trace.uniform
  split <;> first | exact le_rfl | positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem law_bank (hp : P.Nonempty) {bad : V → Prop}
    (h : (∑ y ∈ P, if bad y then (1:ℝ) else 0) ≤ ε * P.card) :
    (law P hp).prob bad ≤ ε := by
  rw [Law.prob, law_mean, div_le_iff₀ (by exact_mod_cast hp.card_pos : 0 < (P.card : ℝ))]
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def discrepancy (G : SimpleGraph V) (A : V → V → ZMod 2) (y x : V) : Prop :=
  adj G x y ≠ A x y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem law_pair (hp : P.Nonempty) (hu : U.Nonempty) (h : MeanLE G ↑U ↑P A ε) :
    (law P hp).mean (fun y => (law U hu).prob (discrepancy G A y)) ≤ ε := by
  have he (x y : V) : (if discrepancy G A y x then (1:ℝ) else 0) = error G A x y := by
    by_cases hh : adj G x y = A x y <;> simp [hh, discrepancy, error]
  simp_rw [Law.prob, law_mean, he]
  rw [← sum_div, sum_comm, div_le_iff₀ (by exact_mod_cast hp.card_pos : 0 < (P.card : ℝ)),
    div_le_iff₀ (by exact_mod_cast hu.card_pos : 0 < (U.card : ℝ))]
  unfold MeanLE at h
  simp only [Set.ncard_coe_finset, Finset.toFinset_coe] at h
  exact h.trans_eq (by ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem law_support (hp : P.Nonempty) (x : V) (hx : 0 < (law P hp).wt x) : x ∈ P := by
  by_contra he
  simp [law_wt, Trace.uniform, he] at hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem given_support {X : Type} [Fintype X] (μ : Law X) (event : X → Prop)
    (h : 0 < μ.prob event) (x : X) (hx : 0 < (μ.given event h).wt x) :
    event x ∧ 0 < μ.wt x := by
  by_cases he : event x
  · refine ⟨he, ?_⟩
    simp only [Law.given, he, ↓reduceIte] at hx
    rw [lt_div_iff₀ h, zero_mul] at hx
    exact hx
  · simp [Law.given, he] at hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem word_support (hp : P.Nonempty) (word : V → W)
    (hw : ∀ w, 0 < atom (law P hp) word w) (w : I → W)
    (y : I → V) (hy : 0 < (wordLaw (law P hp) word hw w).wt y) (i : I) :
    y i ∈ P ∧ word (y i) = w i := by
  let ν := fun j => (law P hp).given (fun x => word x = w j) (hw (w j))
  have hi : 0 < (ν i).wt (y i) := by
    refine lt_of_le_of_ne (ν i |>.nonneg _) ?_
    intro hzero
    exact hy.ne' (prod_eq_zero (mem_univ i) hzero.symm)
  obtain ⟨he,hs⟩ := given_support (law P hp) (fun x => word x = w i) (hw _) (y i) hi
  exact ⟨law_support hp _ hs, he⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Precount (P : Finset V) (word : V → W) (p : V → F)
    (w : I → W) (s : F) (μ : Law (I → V)) (r : ℝ) : Prop where
  support : ∀ y, 0 < μ.wt y → (∀ i, y i ∈ P ∧ word (y i) = w i) ∧ sumLabel p y = s
  exactLaw : ∃ hp : P.Nonempty, ∃ hw : ∀ z, 0 < atom (law P hp) word z,
    ∃ hs : 0 < atom (wordLaw (law P hp) word hw w) (sumLabel p) s,
      r ≤ atom (wordLaw (law P hp) word hw w) (sumLabel p) s ∧
      μ = (wordLaw (law P hp) word hw w).given (fun y => sumLabel p y = s) hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem precount_given (hp : P.Nonempty) (word : V → W) (p : V → F)
    (hw : ∀ z, 0 < atom (law P hp) word z) (w : I → W) (s : F)
    (hs : 0 < atom (wordLaw (law P hp) word hw w) (sumLabel p) s)
    {r : ℝ} (hr : r ≤ atom (wordLaw (law P hp) word hw w) (sumLabel p) s) :
    Precount P word p w s
      ((wordLaw (law P hp) word hw w).given (fun y => sumLabel p y = s) hs) r := by
  refine ⟨?_, hp, hw, hs, hr, rfl⟩
  intro y hy
  obtain ⟨he,hw'⟩ := given_support _ (fun y => sumLabel p y = s) hs y hy
  exact ⟨word_support hp word hw w y hw', he⟩
end
end Bounty.Regular82.Condition
end SourceConditionPosterior
section SourceMomentInitial
namespace Bounty.Regular82
namespace Moment
open Finset Selection
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [Fintype V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_centered (μ : Law V) (A : V → V → ℝ) (p : ℝ)
    (i l j : I) (hli : l ≠ i) (hji : j ≠ i) (hlj : l ≠ j) :
    (Law.product (A := fun _ : I => V) (fun _ => μ)).mean
      (fun y => (A (y i) (y l) - p) * (A (y i) (y j) - p)) =
    μ.mean (fun v => (μ.mean (A v) - p)^2) := by
  let P : ∀ _ : I, Law V := fun _ => μ
  rw [Law.resample_one P l]
  simp only [Function.update_self, Function.update_of_ne hli.symm,
    Function.update_of_ne hlj.symm, Law.mean_mul, Law.mean_sub, Law.mean_const]
  rw [Law.resample_one P j]
  simp only [Function.update_self, Function.update_of_ne hji.symm, Law.mul_mean,
    Law.mean_sub, Law.mean_const]
  simp only [P, ← sq]
  exact Law.marginal (A := fun _ : I => V) P i
    (fun v => (μ.mean (A v) - p)^2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem initial_degree_error (I : Type) [Fintype I] (μ : Law V) (A : V → V → ℝ)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (hA : ∀ u v, A u v ∈ Set.Icc 0 1) :
    (Law.product (A := fun _ : I => V) (fun _ => μ)).mean
      (fun y => intErr (fun i l => A (y i) (y l)) p) ≤
      (Fintype.card I : ℝ)^2 + (Fintype.card I : ℝ)^3 *
        μ.mean (fun v => (μ.mean (A v) - p)^2) := by
  let δ := μ.mean (fun v => (μ.mean (A v) - p)^2)
  have hδ : 0 ≤ δ := μ.mean_nonneg fun _ => sq_nonneg _
  have cost : (Fintype.card I : ℝ)^2 + (Fintype.card I : ℝ)^3 * δ =
      ∑ _ : I, ((Fintype.card I : ℝ) + (Fintype.card I : ℝ)^2 * δ) := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [cost]
  simp only [intErr, internal_sub_eq, Law.mean_sum]
  apply sum_le_sum
  intro i _
  let s := univ.erase i
  have hc : (s.card : ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ s
  have hsum : (s.card : ℝ) + (s.card : ℝ)^2 * δ ≤
      (Fintype.card I : ℝ) + (Fintype.card I : ℝ)^2 * δ := by gcongr
  let ν := Law.product (A := fun _ : I => V) (fun _ => μ)
  refine le_trans (mean_sq_sum_le ν s (fun y l => A (y i) (y l) - p) hδ ?_ ?_) hsum
  · exact fun l _ => diag_le_one ν (fun y => A (y i) (y l)) p (fun y => hA (y i) (y l)) hp
  · exact fun l hl j hj hlj => (pair_centered μ A p i l j
      (mem_erase.mp hl).1 (mem_erase.mp hj).1 hlj).le
end
end Moment
end Bounty.Regular82
end SourceMomentInitial
section SourceConditionData
namespace Bounty.Regular82.Condition
open Finset Selection Pool
open scoped Classical
noncomputable section
variable {V F I : Type} [Fintype V] [Fintype I] [AddCommGroup F]
  {G : SimpleGraph V} {P : Finset V} {Q : Bool → Finset V} {q : ℕ}
  {A : Bool → V → V → ZMod 2} {Apm : V → V → ZMod 2}
  {ordEdit : Bool → V → Prop} {sendEdit : V → Prop}
  {word : V → Bank.Word q} {p : V → F} {b : Bool → V → ℝ} {χ : Bool → V → F → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def graphErr (G : SimpleGraph V) (density : ℝ) (y : I → V) :=
  Moment.intErr (fun i j => (Assembly.edge G (y i) (y j) : ℝ)) density
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ordinaryLaw (Q : Bool → Finset V) (hq : ∀ u, (Q u).Nonempty) (u : Bool) :=
  law (Q u) (hq u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def allRisks (G : SimpleGraph V) (Q : Bool → Finset V) (hq : ∀ u, (Q u).Nonempty)
    (A : Bool → V → V → ZMod 2) (sendEdit : V → Prop) (y : I → V) :=
  Moment.risk (ordinaryLaw Q hq true) (ordinaryLaw Q hq false) sendEdit
    (discrepancy G (A true)) (discrepancy G (A false)) y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bias (Q : Bool → Finset V) (hq : ∀ u, (Q u).Nonempty)
    (χ : Bool → V → F → ℝ) (u : Bool) (s : F) :=
  (ordinaryLaw Q hq u).mean (fun x => χ u x s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_bias (hq : ∀ u, (Q u).Nonempty) (hp : P.Nonempty)
    (hs : Trace.Signs Q P A p b χ) {ξ : ℝ}
    (hn : ∀ u, NormLE ↑(Q u) ↑P (sign (A u)) ξ) (u : Bool) (s : F) :
    (law P hp).mean (fun y => bias Q hq χ u (p y + s) ^ 2) ≤ ξ ^ 2 := by
  have hu : (Q u : Set V).Nonempty := by simpa using hq u
  have hv : (P : Set V).Nonempty := by simpa using hp
  refine shifted_bias (V := V) (F := F) (S := ↑(Q u)) (T := ↑P) (K := Pool.sign (A u))
    (ε := ξ) hu hv (χ u) (b u) p ?_ ?_ ?_ ?_ ?_ s
  · exact hn u
  · exact fun x _ => hs.mul u x
  · intro x _ t
    rcases hs.char u x t with h|h <;> norm_num [h]
  · intro x _
    rcases hs.unit u x with h|h <;> norm_num [h]
  · exact fun x hx y hy => hs.repr u x hx y hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graphErr_iid (I : Type) [Fintype I] (hp : P.Nonempty)
    {d γ : ℝ} (hd : d ∈ Set.Icc (0:ℝ) 1)
    (hv : ∑ x ∈ P, Trace.squareError (fun u v => (Assembly.edge G u v : ℝ)) P d x ≤
      γ * P.card) :
    (iid I (law P hp)).mean (graphErr G d) ≤
      (Fintype.card I : ℝ)^2 + (Fintype.card I : ℝ)^3 * γ := by
  let B := fun u v => (Assembly.edge G u v : ℝ)
  have hB (u v : V) : B u v ∈ Set.Icc (0:ℝ) 1 := by
    by_cases h : G.Adj u v <;> simp [B, Assembly.edge, h]
  have hs : (law P hp).mean (fun v => ((law P hp).mean (B v) - d)^2) ≤ γ := by
    simp_rw [law_mean]
    exact (div_le_iff₀ (by exact_mod_cast hp.card_pos : 0 < (P.card : ℝ))).mpr hv
  exact (Moment.initial_degree_error I (law P hp) B hd hB).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by positivity)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem risks_iid (I : Type) [Fintype I] (hq : ∀ u, (Q u).Nonempty)
    (hp : P.Nonempty) {ε : ℝ} (he : Trace.Sparse G Q P A Apm ordEdit sendEdit ε) :
    (iid I (law P hp)).mean (allRisks G Q hq A sendEdit) ≤
      (Fintype.card I : ℝ)^2 * (P.card : ℝ)⁻¹ + 3 * Fintype.card I * ε :=
  Moment.risk_iid_le I (law P hp) (ordinaryLaw Q hq true) (ordinaryLaw Q hq false) sendEdit
    (discrepancy G (A true)) (discrepancy G (A false)) (by positivity) (law_atom hp)
    (law_bank hp he.sender) (law_pair hp (hq true) (he.pair true))
    (law_pair hp (hq false) (he.pair false))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Selected (G : SimpleGraph V) (Q : Bool → Finset V) (P : Finset V)
    (A : Bool → V → V → ZMod 2) (sendEdit : V → Prop)
    (word : V → Bank.Word q) (p : V → F) (χ : Bool → V → F → ℝ)
    (w : I → Bank.Word q) (s : F) (μ : Law (I → V)) (d r H α : ℝ) : Prop where
  pre : Precount P word p w s μ r
  balanced : ∀ hq : ∀ u, (Q u).Nonempty, ∀ u, |bias Q hq χ u s| ≤ 1/4
  rare : ∑ j, μ.prob (Moment.fault sendEdit j) ≤ α
  init : μ.mean (graphErr G d) ≤ H
  edits : ∀ u, ∀ h : (Q u).Nonempty,
    μ.mean (Moment.sideRisk (law (Q u) h) (discrepancy G (A u))) ≤ α
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selected_of_bounds {μ : Law (I → V)} {w : I → Bank.Word q} {s : F}
    {d r H α : ℝ} (hq : ∀ u, (Q u).Nonempty)
    (hpre : Precount P word p w s μ r)
    (h₁ : |bias Q hq χ true s| ≤ 1/4) (h₂ : |bias Q hq χ false s| ≤ 1/4)
    (hD : μ.mean (graphErr G d) ≤ H) (hE : μ.mean (allRisks G Q hq A sendEdit) ≤ α) :
    Selected G Q P A sendEdit word p χ w s μ d r H α := by
  refine ⟨hpre, ?_, ?_, hD, ?_⟩
  · intro _ u
    cases u
    · exact h₂
    · exact h₁
  · rw [← Moment.bare_mean]
    exact (μ.mean_mono (Moment.bare_le (ordinaryLaw Q hq true) (ordinaryLaw Q hq false)
      sendEdit (discrepancy G (A true)) (discrepancy G (A false)))).trans hE
  · intro u _
    cases u
    · exact (μ.mean_mono (Moment.minus_le (ordinaryLaw Q hq true) (ordinaryLaw Q hq false)
        sendEdit (discrepancy G (A true)) (discrepancy G (A false)))).trans hE
    · exact (μ.mean_mono (Moment.plus_le (ordinaryLaw Q hq true) (ordinaryLaw Q hq false)
        sendEdit (discrepancy G (A true)) (discrepancy G (A false)))).trans hE
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem select_data [Fintype F] (i : I) (good : (I → Bank.Word q) → Prop)
    (hq : ∀ u, (Q u).Nonempty) (hp : P.Nonempty)
    {d δ γ ε ξ r H α : ℝ} (hd : d ∈ Set.Icc (0:ℝ) 1)
    (hflat : Trace.Flat P word δ) (hδ : δ < 1)
    (hs : Trace.Signs Q P A p b χ)
    (hn : ∀ u, NormLE ↑(Q u) ↑P (sign (A u)) ξ)
    (he : Trace.Sparse G Q P A Apm ordEdit sendEdit ε)
    (hv : ∑ x ∈ P, Trace.squareError (fun u v => (Assembly.edge G u v : ℝ)) P d x ≤
      γ * P.card)
    (hr : 0 ≤ r) (hH : 0 < H) (hα : 0 < α)
    (hbudget : (1 + δ) ^ Fintype.card I *
        (Law.uniform (I → Bank.Word q)).prob (fun w => ¬good w) +
      16 * ξ ^ 2 + 16 * ξ ^ 2 + r +
      ((Fintype.card I : ℝ)^2 + (Fintype.card I : ℝ)^3 * γ) / H +
      ((Fintype.card I : ℝ)^2 * (P.card : ℝ)⁻¹ + 3 * Fintype.card I * ε) / α < 1) :
    ∃ w s μ, good w ∧ Selected G Q P A sendEdit word p χ w s μ d (r / Fintype.card F) H α := by
  have ht : (P : Set V).Nonempty := by simpa using hp
  have hw := all_words_positive ht word (δ := δ)
    (by simpa only [Finset.toFinset_coe] using hflat) hδ
  have hu := fun w => (flat_atom _ ht word (δ := δ)
    (by simpa only [Finset.toFinset_coe] using hflat) w).2
  have hD (y : I → V) : 0 ≤ graphErr G d y := sum_nonneg fun _ _ => sq_nonneg _
  have hE (y : I → V) : 0 ≤ allRisks G Q hq A sendEdit y :=
    Moment.risk_nonneg _ _ _ _ _ _
  have hc := lt_of_le_of_lt (add_le_add
    (add_le_add le_rfl (div_le_div_of_nonneg_right (graphErr_iid I hp hd hv) hH.le))
    (div_le_div_of_nonneg_right (risks_iid I hq hp he) hα.le)) hbudget
  obtain ⟨w,s,hz,hgood,h₁,h₂,hmass,hdeg,herr⟩ := fix_data i (law P hp) word hw p good
    (bias Q hq χ true) (bias Q hq χ false) (graphErr G d) (allRisks G Q hq A sendEdit)
    hD hE hr hH hα hu (finite_bias hq hp hs hn true) (finite_bias hq hp hs hn false) hc
  exact ⟨w,s,_,hgood,selected_of_bounds hq (precount_given hp word p hw w s hz hmass)
    h₁ h₂ hdeg herr⟩
end
end Bounty.Regular82.Condition
end SourceConditionData
section SourceConditionOrdinary
namespace Bounty.Regular82.Condition
open Finset Selection Pool Real
open scoped Classical
noncomputable section
variable {V F I : Type} [Fintype V] [Fintype I] [AddCommGroup F]
  {G : SimpleGraph V} {P : Finset V} {Q : Bool → Finset V} {q N : ℕ}
  {A : Bool → V → V → ZMod 2} {Apm : V → V → ZMod 2}
  {ordEdit : Bool → V → Prop} {sendEdit : V → Prop}
  {word : V → Bank.Word q} {p : V → F} {b : Bool → V → ℝ} {χ : Bool → V → F → ℝ}
  {w : I → Bank.Word q} {s : F} {μ : Law (I → V)}
  {d r H α η θ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def usable (G : SimpleGraph V) (Q : Bool → Finset V) (A : Bool → V → V → ZMod 2)
    (ordEdit : Bool → V → Prop) (χ : Bool → V → F → ℝ) (s : F)
    (μ : Law (I → V)) (θ : ℝ) (u : Bool) : Set V :=
  {x | x ∈ Q u ∧ χ u x s = 1 ∧ ¬ordEdit u x ∧
    ∑ i, μ.prob (fun y => discrepancy G (A u) (y i) x) ≤ θ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem usable_size (hq : ∀ u, (Q u).Nonempty)
    (hs : Selected G Q P A sendEdit word p χ w s μ d r H α)
    (hχ : Trace.Signs Q P A p b χ)
    (he : Trace.Sparse G Q P A Apm ordEdit sendEdit η)
    (hθ : 0 < θ) (hc : η + α / θ ≤ 1/8) (u : Bool) :
    ((Q u).card : ℝ) / 4 ≤ (usable G Q A ordEdit χ s μ θ u).ncard := by
  let S := (Q u : Set V)
  have hx : S.Nonempty := by simpa [S] using hq u
  let edit := fun x y => if discrepancy G (A u) y x then (1:ℝ) else 0
  have hp (x y) : 0 ≤ edit x y := by unfold edit; split <;> norm_num
  have h := eligible_risk hx (fun x => χ u x s) (ordEdit u) μ edit hp
    (fun x _ => hχ.char u x s) (hs.balanced hq u) hθ (law_bank (hq u) (he.ordinary u))
    (hs.edits u (hq u)) hc
  unfold S at h
  rw [Set.ncard_coe_finset] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure OrdinaryData (G : SimpleGraph V) (Q : Bool → Finset V) (P : Finset V)
    (A : Bool → V → V → ZMod 2) (ordEdit : Bool → V → Prop)
    (word : V → Bank.Word q) (χ : Bool → V → F → ℝ)
    (s : F) (μ : Law (I → V)) (C : Bool × Fin N → Set V)
    (size θ E B : ℝ) : Prop where
  sub : ∀ i, C i ⊆ ↑(Q i.1)
  size_le : ∀ i, size ≤ ((C i).ncard : ℝ)
  dis : Pairwise (fun i j => Disjoint (C i) (C j))
  sign : ∀ i x, x ∈ C i → χ i.1 x s = 1
  clean : ∀ i x, x ∈ C i → ¬ordEdit i.1 x
  edits : ∀ i x, x ∈ C i →
    ∑ l, μ.prob (fun y => discrepancy G (A i.1) (y l) x) ≤ θ
  op : ∀ i j, i ≠ j → NormLE (C i) (C j) (actualSign G) E
  ref : ∀ i z, NormLE (C i) (cell ↑P word z) (Pool.sign (A i.1)) B
end
end Bounty.Regular82.Condition
end SourceConditionOrdinary
section SourceParityPi
namespace Bounty.Regular82
namespace Parity
open scoped Classical
noncomputable section
variable {I A : Type*} [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem independent_series (f : I → A → ℝ) (hf : ∀ i, Summable (f i)) :
    HasSum (fun n : I → A => ∏ i, f i (n i)) (∏ i, ∑' j, f i j) := by
  classical
  let box : Finset A → Finset (I → A) := fun s => Fintype.piFinset (fun _ : I => s)
  have ht : Filter.Tendsto box Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 fun s => ?_
    filter_upwards [Filter.eventually_ge_atTop
      (s.biUnion (fun n => Finset.univ.image n))] with t ht
    intro n hn
    exact Fintype.mem_piFinset.mpr fun i =>
      ht (Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image_of_mem n (Finset.mem_univ i)⟩)
  apply hasSum_of_subseq_of_summable _ ht
  · simp only [box, ← Finset.prod_univ_sum (fun _ : I => _) f]
    exact tendsto_finsetProd _ fun i _ => (hf i).hasSum
  · apply summable_of_sum_le (c := ∏ i, ∑' a, ‖f i a‖) (fun _ => norm_nonneg _)
    intro s
    obtain ⟨t, ht⟩ := (ht.eventually (Filter.eventually_ge_atTop s)).exists
    calc
      _ ≤ ∑ n ∈ box t, ‖∏ i, f i (n i)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => norm_nonneg _)
      _ = ∏ i, ∑ a ∈ t, ‖f i a‖ := by
        simp only [box, norm_prod, Finset.prod_univ_sum]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
        (fun i _ => (hf i).norm.sum_le_tsum _ fun _ _ => norm_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasSum_total (w : ℕ → ℝ) (hw : Summable (fun n => w n * (2:ℝ)^n)) :
    HasSum (fun n : I → ℕ => (∏ i, w (n i)) * (2 : ℝ) ^ (∑ i, n i))
      ((∑' n, w n * 2^n) ^ Fintype.card I) := by
  simpa only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
    Finset.card_univ] using independent_series (fun _ : I => fun n => w n * (2:ℝ)^n) (fun _ => hw)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem summable_total (w : ℕ → ℝ) (hw : Summable (fun n => w n * (2:ℝ)^n)) :
    Summable (fun n : I → ℕ => (∏ i, w (n i)) * (2 : ℝ) ^ (∑ i, n i)) :=
  (hasSum_total w hw).summable
end
end Parity
end Bounty.Regular82
end SourceParityPi
section SourceSeries
namespace Bounty.Regular82.Series
open Filter
open scoped Topology
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def w (M α : ℝ) (n : ℕ) : ℝ := Real.exp (-α * ((n : ℝ) - M)^2 / M)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def B (M α : ℝ) (s u : ℕ) : ℝ := w M α (s + u) * ((s + u).choose s : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def F (M α : ℝ) (s : ℕ) (x : ℝ) : ℝ := ∑' u : ℕ, B M α s u * x^u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem w_pos (M α : ℝ) (n : ℕ) : 0 < w M α n := Real.exp_pos _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem B_pos (M α : ℝ) (s u : ℕ) : 0 < B M α s u :=
  mul_pos (w_pos M α _) (by exact_mod_cast Nat.choose_pos (Nat.le_add_right s u))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem B_symmetric (M α : ℝ) (s u : ℕ) : B M α s u = B M α u s := by
  unfold B
  rw [Nat.add_comm u s, Nat.choose_symm_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def step (M α : ℝ) (s : ℕ) : ℝ := Real.exp (-α * (1 + 2 * ((s : ℝ) - M)) / M)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem step_pos (M α : ℝ) (s : ℕ) : 0 < step M α s := Real.exp_pos _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem w_succ (M α : ℝ) (s u : ℕ) :
    w M α (s + (u + 1)) = w M α (s + u) *
      (step M α s * Real.exp (-(2 * α / M)) ^ u) := by
  unfold w step
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  push_cast
  congr 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem summable_shift_w_mul_pow {M α : ℝ} (hM : 0 < M) (hα : 0 < α)
    (s : ℕ) (x : ℝ) : Summable (fun u : ℕ => w M α (s + u) * x^u) := by
  have hr : Real.exp (-(2 * α / M)) < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < 2 * α / M := by positivity
    linarith)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hr).const_mul
    (step M α s * |x|)
  rw [mul_zero] at ht
  apply summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with u hu
  have := step_pos M α s
  rw [w_succ, pow_succ, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (w_pos M α _), abs_of_pos (mul_pos this (pow_pos (Real.exp_pos _) _)),
    abs_mul, abs_mul, abs_of_pos (w_pos M α _)]
  convert mul_le_mul_of_nonneg_right hu.le
    (mul_nonneg (w_pos M α (s + u)).le (abs_nonneg (x^u))) using 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem summable_w_mul_pow {M α : ℝ} (hM : 0 < M) (hα : 0 < α)
    (x : ℝ) : Summable (fun n : ℕ => w M α n * x^n) := by
  simpa using summable_shift_w_mul_pow hM hα 0 x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem summable_B_mul_pow {M α : ℝ} (hM : 0 < M) (hα : 0 < α) (s : ℕ) (x : ℝ) :
    Summable (fun u : ℕ => B M α s u * x^u) := by
  apply Summable.of_norm_bounded ((summable_shift_w_mul_pow hM hα s (2 * |x|)).mul_left (2^s))
  intro u
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (B_pos M α s u), abs_pow, B]
  have hc : ((s + u).choose s : ℝ) ≤ (2 : ℝ)^(s+u) := by
    exact_mod_cast Nat.choose_le_two_pow (s + u) s
  calc
    _ ≤ w M α (s+u) * 2^(s+u) * |x|^u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (w_pos _ _ _).le) (by positivity)
    _ = _ := by rw [pow_add, mul_pow]; ring
end
end Bounty.Regular82.Series
end SourceSeries
section SourceTiltGaussian
namespace Bounty.Regular82.Tilt
open Real Parity Series
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {K M α δ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def distance (M : ℝ) (n : I → ℕ) : ℝ := ∑ i, |(n i : ℝ) - M|
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def window (K M δ : ℝ) : Finset (I → ℕ) :=
  (Fintype.piFinset fun _ : I => Finset.Iic ⌈M + δ * K / 100⌉₊).filter
    (fun n => distance M n ≤ δ * K / 100)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coordinate_le (M : ℝ) (n : I → ℕ) (i : I) :
    (n i : ℝ) - M ≤ distance M n :=
  (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |(n j : ℝ) - M|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_window {n : I → ℕ} :
    n ∈ window K M δ ↔ distance M n ≤ δ * K / 100 := by
  unfold window
  rw [Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Iic.mpr ?_, h⟩⟩
  exact_mod_cast (le_trans (show (n i : ℝ) ≤ M + δ * K / 100 by
    linarith [coordinate_le M n i]) (Nat.le_ceil _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem count_le (hK : 0 < K) (hδ : δ ≤ 1) (hm : M * Fintype.card I = K)
    {n : I → ℕ} (hn : n ∈ window K M δ) :
    (Fintype.card (Pos n) : ℝ) ≤ 2 * K := by
  have hd := mem_window.mp hn
  have he : (∑ i, ((n i : ℝ) - M)) ≤ distance M n :=
    Finset.sum_le_sum fun i _ => le_abs_self _
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_comm _ M, hm] at he
  rw [pos_card, Nat.cast_sum]
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem single_count (hK : 0 < K) (hδ : 0 < δ) (hm : M ≤ δ*K/4)
    {n : I → ℕ} (hn : n ∈ window K M δ) (i : I) : (n i : ℝ) ≤ δ * K / 2 := by
  linarith [coordinate_le M n i, mem_window.mp hn, mul_pos hδ hK]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem geom_bound (hM : 0 < M) (hα : 10 ≤ α) (n : ℕ) :
    w M α n * 2^n ≤ exp (9*M/10) * exp (-(1/10)) ^ n := by
  have h2 : 2 ≤ exp (7/10) := (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mp
    (by linarith [Real.log_two_lt_d9])
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h2 n)
    (w_pos M α n).le) ?_
  unfold w
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp, ← le_sub_iff_add_le,
    div_le_iff₀ hM]
  linarith [mul_le_mul_of_nonneg_right hα (sq_nonneg ((n : ℝ) - M)),
    sq_nonneg (25 * (n : ℝ) - 26 * M), sq_nonneg M]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_sum (hM : 100 ≤ M) (hα : 10 ≤ α) :
    (∑' n, w M α n * 2^n) ≤ exp M := by
  have hM' : 0 < M := by linarith
  have hα' : 0 < α := by linarith
  have hr : exp (-(1/10)) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hs := hasSum_geometric_of_lt_one (exp_pos _).le hr
  refine le_trans ((summable_w_mul_pow hM' hα' 2).tsum_le_tsum (geom_bound hM' hα)
    (hs.mul_left (exp (9*M/10))).summable) ?_
  rw [(hs.mul_left (exp (9*M/10))).tsum_eq]
  have he : (1 - exp (-(1/10)))⁻¹ ≤ 11 := by
    have h : exp (-(1/10)) ≤ 10/11 := by
      rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
      linarith [add_one_le_exp (1/10)]
    rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hr)]
    linarith
  calc
    _ ≤ exp (9*M/10) * exp (M/10) := mul_le_mul_of_nonneg_left
      (he.trans (by linarith [add_one_le_exp (M/10)])) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem total_le (hM : 100 ≤ M) (hα : 10 ≤ α) (hm : M * Fintype.card I = K) :
    (∑' n : I → ℕ, coeff (w M α) n) ≤ exp K := by
  have hs := hasSum_total (I := I) _ (summable_w_mul_pow
    (show 0 < M by linarith) (show 0 < α by linarith) 2)
  unfold coeff
  rw [hs.tsum_eq]
  refine (pow_le_pow_left₀ (tsum_nonneg fun n => mul_nonneg (w_pos _ _ n).le (by positivity))
    (one_sum hM hα) _).trans ?_
  rw [← exp_nat_mul, mul_comm, hm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem penalty (hM : 0 < M) (hK : 0 < K) (hδ : 0 < δ)
    (hα : α = 10^6 / δ^2) (hm : M * Fintype.card I = K)
    {n : I → ℕ} (hn : n ∉ window K M δ) :
    4*K*M ≤ α/2 * ∑ i, ((n i : ℝ) - M)^2 := by
  have he := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |(n i : ℝ) - M|)
  simp only [Finset.card_univ, sq_abs] at he
  have hdist : δ * K / 100 ≤ distance M n := (lt_of_not_ge (mt mem_window.mpr hn)).le
  have hl := (pow_le_pow_left₀ (by positivity) hdist 2).trans he
  have hm' : 0 < (Fintype.card I : ℝ) := pos_of_mul_pos_right (hm.symm ▸ hK) hM.le
  have ha : 0 < α := hα.symm ▸ by positivity
  apply le_of_mul_le_mul_left _ hm'
  calc
    _ = 4*K*(M * Fintype.card I) := by ring
    _ ≤ α/2 * (δ*K/100)^2 := by
      rw [hm, hα]
      field_simp
      nlinarith [sq_nonneg K]
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left hl (show 0 ≤ α / 2 by positivity) using 1
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def outside (B : Finset (I → ℕ)) (w : ℕ → ℝ) (n : I → ℕ) : ℝ :=
  if n ∈ B then 0 else coeff w n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_weight (hM : 100 ≤ M) (hK : 0 < K) (hδ : 0 < δ)
    (hα : α = 10^6 / δ^2) (ha : 20 ≤ α) (hm : M * Fintype.card I = K) :
    (∑' n : I → ℕ, outside (window K M δ) (w M α) n) ≤ exp (-3*K) := by
  have hM' : 0 < M := by linarith
  have ha' : 10 ≤ α/2 := by linarith
  have hn : ∀ n : I → ℕ, 0 ≤ outside (window K M δ) (w M α) n := by
    intro n
    unfold outside
    split
    · exact le_rfl
    · exact coeff_nonneg (fun j => (w_pos M α j).le) n
  have hd (n : I → ℕ) : outside (window K M δ) (w M α) n ≤
      exp (-4*K) * coeff (w M (α/2)) n := by
    unfold outside
    split
    · exact mul_nonneg (exp_pos _).le (coeff_nonneg (fun j => (w_pos M (α/2) j).le) n)
    · next hx =>
        have hpen := penalty hM' hK hδ hα hm hx
        unfold coeff w
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [← exp_sum, ← exp_sum, ← exp_add, exp_le_exp, ← Finset.sum_div,
          ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hM']
        linarith
  have hs : Summable (coeff (I := I) (w M (α/2))) := summable_total _
    (summable_w_mul_pow hM' (by linarith) _)
  have ht := hs.mul_left (exp (-4*K))
  refine ((Summable.of_nonneg_of_le hn hd ht).tsum_le_tsum hd ht).trans ?_
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left (total_le hM ha' hm) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith
end
end Bounty.Regular82.Tilt
end SourceTiltGaussian
section SourceTiltExtract
namespace Bounty.Regular82.Tilt
open Real Parity
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [Fintype V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def prob (μ : I → V → ℝ) (n : I → ℕ) (F : (Pos n → V) → Prop) : ℝ :=
  ∑ X, if F X then ∏ j, μ j.1 (X j) else 0
variable {w : ℕ → ℝ} {G : SimpleGraph V} {B : Finset (I → ℕ)}
  {μ : I → V → ℝ} {K a : ℝ} {E F : Event I V}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem truncate (hw : ∀ j, 0 ≤ w j) (hμ : Law μ) (hs : Summable (coeff (I := I) w)) :
    Z w μ G ≤ em w G B μ (fun _ _ => True) + ∑' n, outside B w n := by
  let u (n : I → ℕ) := if n ∈ B then ∑ X, term w G μ n X else 0
  have hu : HasSum u (em w G B μ (fun _ _ => True)) := by
    have h : HasSum u (∑ n ∈ B, u n) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => by simp [u,hn])
    have he : ∑ n ∈ B, u n = em w G B μ (fun _ _ => True) := by
      unfold em
      exact Finset.sum_congr rfl fun n hn => by simp [u,hn]
    exact he ▸ h
  have ho : Summable (outside B w) := by
    refine Summable.of_nonneg_of_le ?_ ?_ hs
    · intro n
      unfold outside
      split
      · exact le_rfl
      · exact coeff_nonneg hw n
    · intro n
      unfold outside
      split
      · exact coeff_nonneg hw n
      · exact le_rfl
  rw [← (hu.add ho.hasSum).tsum_eq]
  refine (term_summable (G := G) hw hμ hs).tsum_le_tsum ?_ (hu.summable.add ho)
  intro n
  by_cases hn : n ∈ B
  · simp [u, outside, hn]
  · simpa [u, outside, hn] using term_le (G := G) hw hμ n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem absolute (hw : ∀ j, 0 ≤ w j) (hs : Summable (coeff (I := I) w))
    (ht : (∑' n : I → ℕ, coeff w n) ≤ exp K) (ha : 0 ≤ a)
    (he : ∀ n ∈ B, prob μ n (fun X => ok G X ∧ E n X) ≤ a) :
    em w G B μ E ≤ a * exp K := by
  calc
    _ = ∑ n ∈ B, coeff w n * prob μ n (fun X => ok G X ∧ E n X) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold prob
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun X _ => ?_
      by_cases he : E n X <;> by_cases ho : ok G X <;> simp [term,he,ho,mass,coeff]
    _ ≤ ∑ n ∈ B, coeff w n * a := Finset.sum_le_sum fun n hn =>
      mul_le_mul_of_nonneg_left (he n hn) (coeff_nonneg hw n)
    _ ≤ _ := by
      rw [← Finset.sum_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left ((hs.sum_le_tsum B
        (fun n _ => coeff_nonneg hw n)).trans ht) ha
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_bound (hw : ∀ j, 0 ≤ w j) (hμ : Law μ) (hs : Summable (coeff (I := I) w))
    (ht : (∑' n : I → ℕ, coeff w n) ≤ exp K)
    (hf : ∀ n ∈ B, prob μ n (F n) ≤ exp (-4*K)) :
    em w G B μ F ≤ exp (-3*K) := by
  have hp (n : I → ℕ) (hn : n ∈ B) :
      prob μ n (fun X => ok G X ∧ F n X) ≤ exp (-4*K) := by
    refine le_trans ?_ (hf n hn)
    refine Finset.sum_le_sum fun X _ => ?_
    have h0 : 0 ≤ ∏ j, μ j.1 (X j) := Finset.prod_nonneg fun _ _ => hμ.nonneg _ _
    by_cases he : F n X <;> by_cases ho : ok G X <;> simp [he,ho,h0]
  refine (absolute hw hs ht (exp_pos _).le hp).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem extract (hw : ∀ j, 0 ≤ w j) (hμ : Law μ) (hs : Summable (coeff (I := I) w))
    (ht : (∑' n : I → ℕ, coeff w n) ≤ exp K)
    (hout : (∑' n, outside B w n) ≤ exp (-3*K))
    (hK : 100 ≤ K) (hclean : exp (-3*K) ≤ 1/100)
    (hz : 1/6 ≤ Z w μ G) (hE : em w G B μ E ≤ 3/8 * Z w μ G)
    (hf : ∀ n ∈ B, prob μ n (F n) ≤ exp (-4*K)) :
    ∃ n ∈ B, exp (-2*K) ≤ prob μ n (fun X => ok G X ∧ ¬(E n X ∨ F n X)) := by
  by_contra! hx
  have hm := absolute (μ := μ) (E := fun n X => ¬(E n X ∨ F n X)) (G := G) hw hs ht
    (exp_pos (-2*K)).le (fun n hn => by simpa only [not_or] using (hx n hn).le)
  have he : exp (-2*K) * exp K ≤ 1 / 100 := by
    rw [← exp_add, show -2*K+K = -K by ring, exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp K])
  let D : Event I V := fun n X => E n X ∨ F n X
  have hspl : em w G B μ (fun _ _ => True) ≤ em w G B μ D +
      em w G B μ (fun n X => ¬ D n X) := by
    refine le_trans (em_mono hw hμ (F := fun n X => D n X ∨ ¬D n X)
      (fun n _ X _ => Classical.em _)) (em_or hw hμ)
  have hd : em w G B μ D ≤ 3/8 * Z w μ G + exp (-3*K) :=
    (em_or hw hμ).trans (add_le_add hE (global_bound hw hμ hs ht hf))
  have hh := truncate (B := B) (G := G) hw hμ hs
  unfold D at hspl hd
  linarith
end
end Bounty.Regular82.Tilt
end SourceTiltExtract
section SourceTiltCounts
namespace Bounty.Regular82.Tilt
open Real Parity Filter
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {N : ℕ} {K M A L : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem total_distance (n : I → ℕ) (hm : M * Fintype.card I = K) :
    |(Fintype.card (Pos n) : ℝ) - K| ≤ distance M n := by
  have hh := Finset.abs_sum_le_sum_abs (fun i => (n i : ℝ) - M) Finset.univ
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_comm _ M, hm] at hh
  rw [pos_card, Nat.cast_sum]
  exact hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ordinarySide {N : ℕ} {n : Bool × Fin N → ℕ} (j : Pos n) := j.1.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem signed_distance (n : Bool × Fin N → ℕ) (M : ℝ) :
    |(2 : ℝ) * Bank.count (ordinarySide (n := n)) true - Fintype.card (Pos n)| ≤
      distance M n := by
  have he : 2 * Bank.count (ordinarySide (n := n)) true - (Fintype.card (Pos n) : ℤ) =
      (∑ i, (n (true,i) : ℤ)) - ∑ i, (n (false,i) : ℤ) := by
    rw [← Bank.count_total (ordinarySide (n := n))]
    simp only [Bank.count, Fintype.sum_sigma, Fintype.sum_prod_type, Fintype.sum_bool,
      ordinarySide, Bank.side]
    simp <;> ring
  have hr : 2 * (Bank.count (ordinarySide (n := n)) true : ℝ) - Fintype.card (Pos n) =
      (∑ i, (n (true,i) : ℝ)) - ∑ i, (n (false,i) : ℝ) := by exact_mod_cast he
  rw [hr, distance, Fintype.sum_prod_type, Fintype.sum_bool]
  have ha (b : Bool) := Finset.abs_sum_le_sum_abs
    (fun i => (n (b,i) : ℝ) - M) Finset.univ
  have hp := (abs_sub _ _).trans (add_le_add (ha true) (ha false))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sub_sub_sub_cancel_right] at hp
  exact hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tol_exact (h : 0 < log (A * L)) :
    (log (A * L)) ^ (-(80 : ℝ)) * (A * L) = Scale.tol A L := by
  rw [Real.rpow_neg h.le, mul_comm, Scale.tol, div_eq_mul_inv]
  rw [show (80 : ℝ) = ((80 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tolerance_width (hA : 1 ≤ A) (hL : 0 < L) (hl : 0 < log L)
    (hbound : A ≤ log L ^ 72) : Scale.tol A L ≤ Scale.width L := by
  refine (Scale.tol_le hA hL hl).trans (le_trans ?_ (Scale.width_low L))
  refine (mul_le_mul_of_nonneg_right hbound
    (show 0 ≤ Scale.raw L 80 by unfold Scale.raw; positivity)).trans ?_
  unfold Scale.raw
  apply le_of_eq
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_counts {n : Bool × Fin N → ℕ} (hA : 1 ≤ A) (hL : 0 < L)
    (hl : 0 < log L) (hbound : A ≤ log L ^ 72)
    (hm : M * Fintype.card (Bool × Fin N) = A * L)
    (hn : distance M n ≤ (log (A*L)) ^ (-(80 : ℝ)) * (A*L)) :
    |(Fintype.card (Pos n) : ℝ) - A * L| ≤ Scale.tol A L ∧
    |2 * Bank.count (ordinarySide (n := n)) true - (Fintype.card (Pos n) : ℤ)| ≤
      2 * (Scale.mult L : ℤ) * (Scale.width L : ℤ) := by
  have he : 0 < log (A * L) := hl.trans_le
    (Real.log_le_log hL (le_mul_of_one_le_left hL.le hA))
  rw [tol_exact he] at hn
  refine ⟨(total_distance n hm).trans hn, ?_⟩
  have ht := (signed_distance n M).trans (hn.trans (tolerance_width hA hL hl hbound))
  have h1 : (1 : ℝ) ≤ 2 * (Scale.mult L : ℝ) := by
    have hu : 1 ≤ Scale.mult L := one_le_pow₀ (by decide : (1 : ℕ) ≤ 2)
    have hv : (1 : ℝ) ≤ Scale.mult L := by exact_mod_cast hu
    linarith
  exact_mod_cast ht.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ordinary_counts (hA : 1 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ (N : ℕ) (n : Bool × Fin N → ℕ) (M : ℝ),
    M * Fintype.card (Bool × Fin N) = A * L →
    distance M n ≤ (log (A*L)) ^ (-(80 : ℝ)) * (A*L) →
    |(Fintype.card (Pos n) : ℝ) - A * L| ≤ Scale.tol A L ∧
    |2 * Bank.count (ordinarySide (n := n)) true - (Fintype.card (Pos n) : ℤ)| ≤
      2 * (Scale.mult L : ℤ) * (Scale.width L : ℤ) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    Scale.log_power_large 72 (by decide) A] with L hL hl hbound
  exact fun _ _ _ hm hn => ordinary_counts hA hL hl hbound hm hn
end
end Bounty.Regular82.Tilt
end SourceTiltCounts
section SourceMarkedChecks
namespace Bounty.Regular82.MarkedQC
open Spectrum Tilt Finset Function
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Checks (I X : Type) where
  short : (I → X) → Prop
  many : (I → X) → Prop
  good : (I → X) → Prop
namespace Checks
variable {I X Λ : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def all (b : Λ → Checks I X) : Checks I X where
  short x := ∃ l, (b l).short x
  many x := ∃ l, (b l).many x
  good x := ∀ l, (b l).good x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def join (b c : Checks I X) : Checks I X where
  short x := b.short x ∨ c.short x
  many x := b.many x ∨ c.many x
  good x := b.good x ∧ c.good x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def globalOnly (F : (I → X) → Prop) : Checks I X where
  short _ := False
  many := F
  good x := ¬ F x
variable [Fintype I] [DecidableEq I] [Fintype X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Safe (b : Checks I X) (μ : I → X → ℝ) (d p q : ℝ) (z : ℕ) : Prop where
  local_mass : mass (joint μ) b.short ≤ p
  global_mass : ∀ μ', Feasible μ μ' d → mass (joint μ') b.many ≤ q
  cert : ∀ x, b.short x → ∃ t : Finset I, 1 ≤ t.card ∧ t.card ≤ z ∧
    ∀ y, (∀ i ∈ t, y i = x i) → b.short y
  avoid : ∀ x, ¬ b.short x → ¬ b.many x → b.good x
variable {μ : I → X → ℝ} {d p q p' q' : ℝ} {z z' : ℕ} {b c : Checks I X}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Safe.mono (h : b.Safe μ d p q z) (hp : p ≤ p') (hq : q ≤ q') (hz : z ≤ z') :
    b.Safe μ d p' q' z' := by
  refine ⟨h.local_mass.trans hp, fun μ' hf => (h.global_mass μ' hf).trans hq, ?_, h.avoid⟩
  intro x hx
  obtain ⟨t, ht, hc, hh⟩ := h.cert x hx
  exact ⟨t, ht, hc.trans hz, hh⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Safe.all [Fintype Λ] (hμ : Law μ) {a : Λ → Checks I X}
    (h : ∀ l, (a l).Safe μ d p q z) :
    (Checks.all a).Safe μ d (Fintype.card Λ * p) (Fintype.card Λ * q) z := by
  constructor
  · simpa only [Checks.all, mem_univ, true_and, card_univ] using
      mass_union _ (joint_nonneg μ hμ.nonneg) univ (fun l => (a l).short)
        (fun l _ => (h l).local_mass)
  · intro μ' hf
    simpa only [Checks.all, mem_univ, true_and, card_univ] using
      mass_union _ (joint_nonneg μ' hf.nonneg) univ (fun l => (a l).many)
        (fun l _ => (h l).global_mass μ' hf)
  · rintro x ⟨l, hl⟩
    obtain ⟨t, ht, hc, hh⟩ := (h l).cert x hl
    exact ⟨t, ht, hc, fun y hy => ⟨l, hh y hy⟩⟩
  · intro x hs hm l
    exact (h l).avoid x (fun h' => hs ⟨l, h'⟩) (fun h' => hm ⟨l, h'⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mass_or {Ω : Type} [Fintype Ω] {ν : Ω → ℝ} (hn : ∀ x, 0 ≤ ν x)
    (E F : Ω → Prop) : mass ν (fun x => E x ∨ F x) ≤ mass ν E + mass ν F := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases he : E x <;> by_cases hf : F x <;> simp [he, hf, hn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Safe.join (hμ : Law μ) (hb : b.Safe μ d p q z) (hc : c.Safe μ d p' q' z) :
    (b.join c).Safe μ d (p + p') (q + q') z := by
  refine ⟨(mass_or (joint_nonneg μ hμ.nonneg) _ _).trans (add_le_add hb.local_mass hc.local_mass),
    fun μ' hf => (mass_or (joint_nonneg μ' hf.nonneg) _ _).trans
      (add_le_add (hb.global_mass μ' hf) (hc.global_mass μ' hf)), ?_, ?_⟩
  · rintro x (hx | hx)
    · obtain ⟨t, ht, hn, hh⟩ := hb.cert x hx
      exact ⟨t, ht, hn, fun y hy => Or.inl (hh y hy)⟩
    · obtain ⟨t, ht, hn, hh⟩ := hc.cert x hx
      exact ⟨t, ht, hn, fun y hy => Or.inr (hh y hy)⟩
  · intro x hs hm
    exact ⟨hb.avoid x (fun h => hs (Or.inl h)) (fun h => hm (Or.inl h)),
      hc.avoid x (fun h => hs (Or.inr h)) (fun h => hm (Or.inr h))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Safe.globalOnly {F : (I → X) → Prop}
    (h : ∀ μ', Feasible μ μ' d → mass (joint μ') F ≤ q) :
    (Checks.globalOnly F).Safe μ d 0 q z := by
  refine ⟨?_, h, fun _ hx => hx.elim, fun _ _ hm => hm⟩
  simp [Checks.globalOnly, mass]
end Checks
end
end Bounty.Regular82.MarkedQC
end SourceMarkedChecks
section SourceMarkedMarginal
namespace Bounty.Regular82.MarkedQC
open Spectrum Finset Function
open scoped Classical
noncomputable section
variable {I X K : Type} [Fintype I] [Fintype K] [Fintype X]
  [DecidableEq I] [DecidableEq K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiber_mass (μ : I → X → ℝ) (hn : ∀ i, ∑ v, μ i v = 1) (j : K ↪ I) (Y : K → X) :
    (∑ x : I → X, if x ∘ j = Y then joint μ x else 0) = joint (μ ∘ j) Y := by
  let C := fun (i : I) (v : X) => ∀ k, j k = i → v = Y k
  let w := fun (i : I) (v : X) => if C i v then μ i v else 0
  have he (x : I → X) : (∀ i, C i (x i)) ↔ x ∘ j = Y := by
    constructor
    · intro h
      exact funext fun k => h _ k rfl
    · rintro h i k rfl
      exact congrFun h k
  have hout (i : I) (hi : i ∉ univ.map j) : ∑ v, w i v = 1 := by
    have hc : ∀ v, C i v := fun _ k hk =>
      (hi (mem_map.mpr ⟨k, mem_univ _, hk⟩)).elim
    simp only [w, hc, ite_true, hn]
  have hin (k : K) : ∑ v, w (j k) v = μ (j k) (Y k) := by
    have hc (v : X) : C (j k) v ↔ v = Y k := by
      constructor
      · exact fun h => h k rfl
      · intro hv k' hk'
        rw [j.injective hk']
        exact hv
    simp [w, hc]
  calc
    _ = ∑ x : I → X, ∏ i, w i (x i) := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hh : x ∘ j = Y
      · rw [if_pos hh]
        exact prod_congr rfl fun i _ => by simp [w, (he x).mpr hh i]
      · rw [if_neg hh]
        obtain ⟨i, hi⟩ := not_forall.mp (mt (he x).mp hh)
        exact (prod_eq_zero (mem_univ i) (show w i (x i) = 0 by simp [w, hi])).symm
    _ = ∏ i, ∑ v, w i v := (Fintype.prod_sum w).symm
    _ = ∏ i ∈ univ.map j, ∑ v, w i v :=
      (prod_subset (subset_univ _) (fun i _ hi => hout i hi)).symm
    _ = _ := by simp only [prod_map, hin, joint, comp_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marginal (μ : I → X → ℝ) (hn : ∀ i, ∑ v, μ i v = 1)
    (j : K ↪ I) (E : (K → X) → Prop) :
    mass (joint (μ ∘ j)) E = mass (joint μ) (fun x => E (x ∘ j)) := by
  calc
    _ = ∑ Y : K → X, ∑ x : I → X, if x ∘ j = Y then
        (if E Y then joint μ x else 0) else 0 := by
      refine sum_congr rfl fun Y _ => ?_
      by_cases he : E Y
      · simp only [he, ite_true]
        exact (fiber_mass μ hn j Y).symm
      · simp [he]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      simp
end
end Bounty.Regular82.MarkedQC
end SourceMarkedMarginal
section SourceTiltTestDefs
namespace Bounty.Regular82.Tilt
open Parity
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [Fintype V] {h : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Test (I V : Type) (h : ℕ) :=
  ∀ n : I → ℕ, (Fin h ↪ Pos n) → (Fin h → V) → Prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def small (B : Finset (I → ℕ)) (μ : I → V → ℝ) (T : Test I V h) (a : ℝ) : Prop :=
  ∀ n ∈ B, ∀ j : Fin h ↪ Pos n,
    (∑ Y, if T n j Y then ∏ i, μ (j i).1 (Y i) else 0) ≤ a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def stop (T : Test I V h) : Event I V :=
  fun n X => ∃ j : Fin h ↪ Pos n, T n j (X ∘ j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Marked (w : ℕ → ℝ) (G : SimpleGraph V) (B : Finset (I → ℕ)) (h : ℕ) (C : ℝ) : Prop :=
  ∀ μ : I → V → ℝ, Law μ → ∀ (T : Test I V h) (a : ℝ), 0 ≤ a → small B μ T a →
    em w G B μ (stop T) ≤ C * a * Z w μ G
end
end Bounty.Regular82.Tilt
end SourceTiltTestDefs
section SourceMarkedQE
namespace Bounty.Regular82.MarkedQC
open Spectrum Bounty.Regular82.Tilt Finset Function
open Parity (Pos)
open scoped Classical
noncomputable section
variable {I X C : Type} {d p q : ℝ} {z h : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def forced (b : Checks I X) (j : Fin h ↪ I) (y : Fin h → X) : Prop :=
  ∀ x : I → X, x ∘ j = y → b.short x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Trial (C X : Type) := ∀ n : C → ℕ, Checks (Pos n) X
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def localTest (a : Trial C X) (h : ℕ) : Test C X h := fun n => forced (a n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def globalTest (a : Trial C X) : Event C X := fun n => (a n).many
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lawAt (base : C → X → ℝ) (n : C → ℕ) (i : Pos n) : X → ℝ := base i.1
variable [Fintype I] [DecidableEq I] [Fintype X] {μ : I → X → ℝ} {b : Checks I X}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem forced_mass (hμ : Law μ) (hb : b.Safe μ d p q z) (j : Fin h ↪ I) :
    mass (joint (μ ∘ j)) (forced b j) ≤ p := by
  rw [marginal μ hμ.total]
  refine (mass_mono _ (joint_nonneg μ hμ.nonneg) ?_).trans hb.local_mass
  intro x hx
  exact hx x rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem short_forces (hb : b.Safe μ d p q z) (x : I → X) (hx : b.short x) :
    ∃ l ∈ Icc 1 z, ∃ j : Fin l ↪ I, forced b j (x ∘ j) := by
  obtain ⟨s, hs, hz, hc⟩ := hb.cert x hx
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let j : Fin s.card ↪ I := ⟨fun k => (e k).val,
    fun _ _ h => e.injective (Subtype.ext h)⟩
  refine ⟨s.card, mem_Icc.mpr ⟨hs, hz⟩, j, ?_⟩
  intro y he
  apply hc y
  intro i hi
  obtain ⟨k, hk⟩ := e.surjective ⟨i, hi⟩
  have hh : y (e k).val = x (e k).val := congrFun he k
  rw [hk] at hh
  exact hh
variable [Fintype C] {base ν : C → X → ℝ} {a : Trial C X}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lawAt_law (hb : Law base) (n : C → ℕ) : Law (lawAt base n) :=
  ⟨fun i => hb.nonneg i.1, fun i => hb.total i.1⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lawAt_feasible (hf : Feasible base ν d) (n : C → ℕ) :
    Feasible (lawAt base n) (lawAt ν n) d :=
  ⟨lawAt_law hf.toLaw n, hf.log_nonneg, fun i => hf.dom i.1⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_small (hb : Law base) {B : Finset (C → ℕ)}
    (ha : ∀ n ∈ B, (a n).Safe (lawAt base n) d p q z) (l : ℕ) :
    small B base (localTest a l) p := by
  intro n hn j
  exact forced_mass (lawAt_law hb n) (ha n hn) j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem good_of_pass {n : C → ℕ} {x : Pos n → X}
    (ha : (a n).Safe (lawAt base n) d p q z)
    (hs : ∀ l ∈ Icc 1 z, ∀ j : Fin l ↪ Pos n, ¬localTest a l n j (x ∘ j))
    (hg : ¬globalTest a n x) : (a n).good x := by
  refine ha.avoid x ?_ hg
  intro hx
  obtain ⟨l, hl, j, hj⟩ := short_forces ha x hx
  exact hs l hl j hj
end
end Bounty.Regular82.MarkedQC
end SourceMarkedQE
section SourceTiltOrdinary
namespace Bounty.Regular82.Tilt
open Real Parity MarkedQC
open scoped Classical
noncomputable section
variable {I V : Type} [Fintype I] [Fintype V] {N : ℕ}
  {G : SimpleGraph V} {base : I → V → ℝ} {a : Trial I V}
  {K M δ J e A L : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Trials (base : I → V → ℝ) (a : Trial I V) (K M δ J e : ℝ) : Prop :=
  ∀ n, distance M n ≤ δ * K → (a n).Safe (lawAt base n) (2 / (δ / 10000))
    (exp (-(e*K))) (exp (-4*K)) ⌊K/J⌋₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Trials.mk [DecidableEq I]
    (hs : ∀ n, distance M n ≤ δ * K → (a n).Safe (lawAt base n) (2 / (δ / 10000))
      (exp (-(e*K))) (exp (-4*K)) ⌊K/J⌋₊) : Trials base a K M δ J e := by
  intro n hn
  convert! hs n hn using 1 <;> apply Subsingleton.elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Trials.local_bound (h : Trials base a K M δ J e) (hb : Law base)
    (hK : 0 ≤ K) (hd : 0 ≤ δ) (l : ℕ) :
    small (window K M δ) base (localTest a l) (exp (-(e*K))) := by
  refine local_small hb (a := a) (d := 2 / (δ / 10000)) (z := ⌊K/J⌋₊)
    (q := exp (-4*K)) (fun n hn => h n ?_) l
  linarith [mem_window.mp hn, mul_nonneg hd hK]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Trials.global_bound (h : Trials base a K M δ J e)
    (ν : I → V → ℝ) (hν : Feasible base ν (2 / (δ / 10000)))
    (n : I → ℕ) (hn : distance M n ≤ δ * K) :
    prob ν n (globalTest a n) ≤ exp (-4*K) :=
  (h n hn).global_mass _ (lawAt_feasible hν n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Selected (G : SimpleGraph V) (Q : Bool × Fin N → Set V)
    (a : Trial (Bool × Fin N) V) (A L : ℝ) : Prop :=
  ∃ (n : Bool × Fin N → ℕ) (X : Pos n → V),
    distance (A*L / Fintype.card (Bool × Fin N)) n ≤ Scale.tol A L ∧
    |(Fintype.card (Pos n) : ℝ) - A*L| ≤ Scale.tol A L ∧
    |2 * Bank.count (ordinarySide (n := n)) true - (Fintype.card (Pos n) : ℤ)| ≤
      2 * ((Scale.mult L * Scale.width L : ℕ) : ℤ) ∧
    (∀ j, X j ∈ Q j.1) ∧ Function.Injective X ∧ ok G X ∧
    (∀ j, |(deg G X j : ℝ) - (Fintype.card (Pos n) : ℝ) / 2| ≤ Scale.tol A L) ∧
    (a n).good X
end
end Bounty.Regular82.Tilt
end SourceTiltOrdinary
section SourcePostTrial
namespace Bounty.Regular82.Post
open Real Scale Bank Parity Selection
open scoped Classical
noncomputable section
variable {V S X I F : Type} [Fintype V] [Fintype S] [Fintype X] [Fintype I]
    [Fintype F] [AddCommGroup F] {N : ℕ}
    {A L : ℝ} {G : SimpleGraph V} {D : Design (width L) S}
    {Q : Bool → Finset V} {P W T : Finset V} {a : Vertex S → V} {word : V → Word (width L)}
    {ordEdit : Bool → V → Prop} {sendEdit : V → Prop}
    {x : X → V} {o : X → Bool} {w : I → Word (width L)}
    {B : Bool → V → V → ZMod 2} {μ : Law (I → V)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem from_tests {e : X → V → ℝ} {ε σ : ℝ}
    (he : ∀ j v, e j v = 1 ↔ B (o j) (x j) v ≠ 0)
    (hh : ∀ j, 0 < req G x (Fintype.card I) j)
    (heps : 0 ≤ ε) (heps' : ε ≤ 1/L^7) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1/L^7)
    (hs : Moment.Signs μ (bit B o x) σ)
    (hcb : ∀ τ : Moment.Test I X, Transform.Estimate μ x e (req G x (Fintype.card I)) ε
      (Moment.query G B o sendEdit τ)) :
    Accurate L G B o x μ sendEdit := by
  obtain ⟨hm,hn⟩ := Moment.tests_to_inversion G B o sendEdit μ x e _ he hh hcb
  exact ⟨ε,ε,σ,heps,heps',heps,heps',hσ,hσ',hs,hm,hn⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Window (G : SimpleGraph V) (x : X → V) (t : ℕ) (δ : ℝ) : Prop :=
  ∀ j, Even (req G x t j) ∧ 0 < req G x t j ∧ req G x t j ≤ t ∧
    |(req G x t j : ℝ) - (t:ℝ)/2| ≤ 1 + δ
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem window (hL : 0 < L) (hu : numeric A L) (hk : |(Fintype.card X : ℝ) - A * L| ≤ tol A L)
    (hx : Function.Injective x) (he : Parity.ok G x)
    (hn : ∀ j, |(Parity.deg G x j : ℝ) - (Fintype.card X : ℝ)/2| ≤ tol A L) :
    Window G x (senders L) (tol A L) := by
  have hδ : 1 + tol A L < (senders L : ℝ)/2 := by
    exact (hu _ 0 0 0 0 0 0 hk (by positivity) (by positivity) (by positivity)
      le_rfl (by positivity) le_rfl (by positivity) le_rfl (by positivity)).2.2.2.1
  intro j
  have hh := Moment.demand_window (senders L) (Parity.deg G x) he hn hδ j
  unfold req
  rw [degree G hx]
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.2⟩
variable {R : Set V} {Apm : V → V → ZMod 2} {p : V → F}
    {b : Bool → V → ℝ} {χ : Bool → V → F → ℝ} {s : F}
    {Q' : Bool × Fin N → Set V} {c center size rank l K ε δ η γ r H α β m E E' : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finish_trial (hL : 0 < L) (hu : numeric A L)
    (hscale : Bank.AtScale c L S D) (hi : Fintype.card I = senders L)
    (hp : Trace.Prepared G R D Q P W T B Apm a word ordEdit sendEdit p b χ
      center size rank l K ε δ η γ)
    (hsel : Condition.Selected G Q P B sendEdit word p χ w s μ center r H α)
    (hord : Condition.OrdinaryData G Q P B ordEdit word χ s μ Q' m β E E')
    (hw : wordOK L w)
    (hα : α ≤ exp (-(log L)^1098)) (hβ : β ≤ exp (-(log L)^1098 / 2))
    (hH : H ≤ ((1/5000 : ℝ) * width L)^2 / 128)
    {tr : MarkedQC.Trial (Bool × Fin N) V}
    (htrial : Tilt.Selected G Q' tr A L)
    (hpass : ∀ (n : Bool × Fin N → ℕ) (z : Pos n → V),
      |(Fintype.card (Pos n) : ℝ) - A*L| ≤ tol A L →
      (∀ j, z j ∈ Q' j.1) → (tr n).good z →
      Window G z (Fintype.card I) (tol A L) →
      Accurate L G B (Tilt.ordinarySide (n := n)) z μ sendEdit) :
    HasSample G (A / 2 * L) := by
  obtain ⟨n,z,_,hk,hequi,hmem,hzi,he,hn,hgood⟩ := htrial
  have ha := hpass n z hk hmem hgood (by rw [hi]; exact window hL hu hk hzi he hn)
  refine at_scale (o := Tilt.ordinarySide (n := n)) (x := z) hu hi hp.sites hp.disQP
    hp.disQW hp.disPW hk ?_ hzi ?_ he hn hequi ?_ hsel.rare ?_ hsel.init hp.range hw
    hscale.small hscale.correct hα hβ hH ha
  · exact fun j => hord.sub j.1 (hmem j)
  · exact fun j => hord.clean j.1 _ (hmem j)
  · exact fun y hy => (hsel.pre.support y hy).1
  · exact fun j => hord.edits j.1 _ (hmem j)
end
end Bounty.Regular82.Post
end SourcePostTrial
section SourceSpectrumFiber
namespace Bounty.Regular82.Spectrum
open Finset Condition
open scoped Classical
noncomputable section
variable {V I W F : Type} [Fintype V] [Fintype I] [AddCommGroup F]
  {P : Finset V} {word : V → W} {p : V → F} {w : I → W} {s : F}
  {μ : Selection.Law (I → V)} {r : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def reference (Q : Bool → Finset V) (A : Bool → V → V → ZMod 2) (x y : V) : ℝ :=
  -Pool.sign (A (if x ∈ Q true then true else false)) x y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fiberWeights (P : Finset V) (word : V → W) (w : I → W) (i : I) : V → ℝ :=
  unif (cell (P : Set V) word (w i))
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiber_eq [DecidableEq W] (P : Finset V) (word : V → W) (w : I → W) (i : I) :
    fiberWeights P word w i = Trace.uniform (P.filter fun x => word x = w i) := by
  unfold fiberWeights unif
  congr 1
  ext x
  rw [Set.mem_toFinset, mem_filter]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cell_pos (hpre : Precount P word p w s μ r) (z : W) :
    (cell (P : Set V) word z).Nonempty := by
  obtain ⟨hp,hw,_⟩ := hpre.exactLaw
  exact cell_positive (T := (P : Set V)) (by simpa using hp) word z (hw z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiber_law (hpre : Precount P word p w s μ r) :
    Tilt.Law (fiberWeights P word w) := by
  have h (i : I) := Trace.uniform_prob (cell (P : Set V) word (w i)).toFinset
    (by simpa using cell_pos hpre (w i))
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiber_joint (hp : P.Nonempty) (word : V → W)
    (hw : ∀ z, 0 < atom (law P hp) word z) (w : I → W) :
    (wordLaw (law P hp) word hw w).wt = joint (fiberWeights P word w) := by
  funext y
  change (∏ i, ((law P hp).given (fun x => word x = w i) (hw (w i))).wt (y i)) = _
  refine prod_congr rfl fun i _ => ?_
  exact congrArg (fun ν : Selection.Law V => ν.wt (y i))
    (law_on_cell (T := (P : Set V)) (by simpa using hp) word (w i) (hw (w i)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiber_prior (hpre : Precount P word p w s μ r) :
    ∃ hm : 0 < Fourier.mass (joint (fiberWeights P word w)) (sumLabel p) s,
    r ≤ Fourier.mass (joint (fiberWeights P word w)) (sumLabel p) s ∧
    μ = Moment.priorLaw (joint (fiberWeights P word w)) (sumLabel p) s
      (joint_nonneg _ (fiber_law hpre).nonneg) hm := by
  obtain ⟨hp,hw,hs,hr,he⟩ := hpre.exactLaw
  let ν := wordLaw (law P hp) word hw w
  have heq : Fourier.mass (joint (fiberWeights P word w)) (sumLabel p) s =
      atom ν (sumLabel p) s := by
    rw [← fiber_joint hp word hw, Moment.mass_eq_prob]
    rfl
  refine ⟨hs.trans_eq heq.symm, hr.trans_eq heq.symm, ?_⟩
  have hh : μ = Moment.priorLaw ν.wt (sumLabel p) s ν.nonneg
      (show 0 < Fourier.mass ν.wt (sumLabel p) s by rw [Moment.mass_eq_prob]; exact hs) := by
    rw [Moment.priorLaw_eq_given]
    exact he
  refine hh.trans ?_
  apply law_ext
  intro y
  change Fourier.prior ν.wt (sumLabel p) s y = Fourier.prior _ _ _ y
  rw [show ν.wt = _ from fiber_joint hp word hw w]
end
end Bounty.Regular82.Spectrum
end SourceSpectrumFiber
section SourceSpectrumTransport
namespace Bounty.Regular82.Spectrum
open Finset
open scoped Classical
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]
  {μ μ' : X → ℝ} {ν ν' : Y → ℝ} {U V : X → Y → ℝ} {R S D E : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem op.mono (h : op μ ν U R) (hn : ∀ y, 0 ≤ ν y) (hs : R ≤ S) :
    op μ ν U S :=
  fun f => (h f).trans (mul_le_mul_of_nonneg_right hs (energy_nonneg ν hn f))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem op.neg (h : op μ ν U R) : op μ ν (fun x y => -U x y) R := by
  intro f
  simpa only [energy, act, neg_mul, mul_neg, sum_neg_distrib, neg_sq] using h f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem op.on_support (h : op μ ν U R) (he : ∀ x, μ x ≠ 0 → ∀ y, ν y ≠ 0 → U x y = V x y) :
    op μ ν V R := by
  intro f
  refine le_trans (le_of_eq ?_) (h f)
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : μ x = 0
  · simp [hx]
  have hact : act ν V f x = act ν U f x := by
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : ν y = 0
    · simp [hy]
    · rw [he x hx y hy]
  rw [hact]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem op.signs (h : op μ ν U R)
    (σ : X → ℝ) (τ : Y → ℝ) (hσ : ∀ x, |σ x| = 1) (hτ : ∀ y, |τ y| = 1) :
    op μ ν (fun x y => σ x * U x y * τ y) R := by
  intro f
  let g := fun y => τ y * f y
  have hact (x : X) : act ν (fun x y => σ x * U x y * τ y) f x = σ x * act ν U g x := by
    unfold act
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    unfold g
    ring
  have hs (x : X) : σ x ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have ht (y : Y) : τ y ^ 2 = 1 := by rw [← sq_abs, hτ, one_pow]
  have he : energy ν g = energy ν f := by simp [energy, g, mul_pow, ht]
  have hh := h g
  rw [he] at hh
  simpa only [energy, hact, mul_pow, hs, one_mul] using hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem op.reweight_both (h : op μ ν U R)
    (hμ : ∀ x, 0 ≤ μ' x) (hν : ∀ y, 0 ≤ ν y) (hν' : ∀ y, 0 ≤ ν' y)
    (hd : 0 ≤ D) (he : 0 ≤ E) (hr : 0 ≤ R)
    (hx : ∀ x, μ' x ≤ D * μ x) (hy : ∀ y, ν' y ≤ E * ν y) :
    op μ' ν' U (E * (D * R)) := by
  have h₁ := (h.reweight hd hx).transpose hμ hν (mul_nonneg hd hr)
  exact (h₁.reweight he hy).transpose hν' hμ (mul_nonneg he (mul_nonneg hd hr))
end
end Bounty.Regular82.Spectrum
end SourceSpectrumTransport
section SourceSpectrumGraph
namespace Bounty.Regular82.Spectrum
open Finset Condition
open scoped Classical
noncomputable section
variable {V I F : Type} [Fintype V] [Fintype I] [AddCommGroup F]
  {Q : Bool → Finset V} {P : Finset V} {A : Bool → V → V → ZMod 2}
  {q N : ℕ} {word : V → Bank.Word q} {p : V → F} {w : I → Bank.Word q} {s : F}
  {μ : Selection.Law (I → V)} {r size θ E B : ℝ}
  {G : SimpleGraph V} {C : Bool × Fin N → Set V} {χ : Bool → V → F → ℝ}
  {ordEdit : Bool → V → Prop}
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reference_unit (Q : Bool → Finset V) (A : Bool → V → V → ZMod 2) (x y : V) :
    |reference Q A x y| = 1 := by
  unfold reference Pool.sign
  split_ifs <;> norm_num
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reference_mem (A : Bool → V → V → ZMod 2) (hd : Disjoint (Q true) (Q false))
    {u : Bool} {x : V} (hx : x ∈ Q u) (y : V) :
    reference Q A x y = -Pool.sign (A u) x y := by
  cases u with
  | false =>
    have h : x ∉ Q true := fun ht => disjoint_left.mp hd ht hx
    simp [reference, h]
  | true => simp [reference, hx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unif_support {S : Set V} {x : V} (h : unif S x ≠ 0) : x ∈ S := by
  by_contra hn
  exact h (by simp [unif, Trace.uniform, Set.mem_toFinset, hn])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_inputs
    (hC : OrdinaryData G Q P A ordEdit word χ s μ C size θ E B)
    (hpre : Precount P word p w s μ r) (hsize : 0 < size) (hd : Disjoint (Q true) (Q false)) :
    Tilt.Law (fun j => unif (C j)) ∧ Tilt.Law (fiberWeights P word w) ∧
      (∀ x y, |reference Q A x y| = 1) ∧
      (∀ j i, op (unif (C j)) (fiberWeights P word w i) (reference Q A) (B ^ 2)) := by
  have hne (j) : (C j).Nonempty := by
    by_contra he
    have h := hsize.trans_le (hC.size_le j)
    rw [Set.not_nonempty_iff_eq_empty.mp he] at h
    simp at h
  have hμ (j) := Trace.uniform_prob (C j).toFinset (by simpa using hne j)
  refine ⟨⟨fun j => (hμ j).1, fun j => (hμ j).2⟩, fiber_law hpre, reference_unit Q A, ?_⟩
  intro j i
  have h := op_uniform (hC.ref j (w i)) (hne j) (cell_pos hpre (w i))
  refine h.neg.on_support ?_
  intro x hx y _
  exact (reference_mem A hd (hC.sub j (unif_support hx)) y).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem graph_extension
    (hC : OrdinaryData G Q P A ordEdit word χ s μ C size θ E B)
    (hpre : Precount P word p w s μ r) (hsize : 0 < size) (hd : Disjoint (Q true) (Q false))
    (U : V → V → ℝ)
    (he : ∀ u, ∀ x ∈ Q u, ∀ y ∈ P, U x y = -Pool.sign (A u) x y) (j : Bool × Fin N) (i : I) :
    op (unif (C j)) (fiberWeights P word w i) U (B ^ 2) := by
  refine ((graph_inputs hC hpre hsize hd).2.2.2 j i).on_support ?_
  intro x hx y hy
  have hx' : x ∈ Q j.1 := hC.sub j (unif_support hx)
  have hy' : y ∈ cell (P : Set V) word (w i) := unif_support hy
  exact (reference_mem A hd hx' y).trans (he j.1 x hx' y hy'.1).symm
variable {n : Bool × Fin N → ℕ} {x : Parity.Pos n → V}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reference_pos
    (hC : OrdinaryData G Q P A ordEdit word χ s μ C size θ E B)
    (hd : Disjoint (Q true) (Q false)) (hx : ∀ j, x j ∈ C j.1) (j : Parity.Pos n) (y : V) :
    reference Q A (x j) y = -Pool.sign (A j.1.1) (x j) y :=
  reference_mem A hd (hC.sub j.1 (hx j)) y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reference_bit
    (hC : OrdinaryData G Q P A ordEdit word χ s μ C size θ E B)
    (hd : Disjoint (Q true) (Q false)) (hx : ∀ j, x j ∈ C j.1)
    (y : I → V) (i : I) (j : Parity.Pos n) :
    Moment.signOf (Post.bit A (fun j => j.1.1) x y i j) = -reference Q A (x j) (y i) := by
  rw [reference_pos hC hd hx, neg_neg]
  by_cases h : A j.1.1 (x j) (y i) = 0 <;> norm_num [Moment.signOf, Post.bit, Pool.sign, h]
end
end Bounty.Regular82.Spectrum
end SourceSpectrumGraph
section SourceEntBSG
namespace Bounty.Regular82.Ent
noncomputable section
open Finset Real
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {F : Type} [AddCommGroup F] [Fintype F]
variable {q m : F → ℝ} {k : F → F → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bsgCode (m : F → ℝ) (z : F × F × F) : ℝ :=
  m z.2.1 * m z.2.2 * (m (z.1-z.2.2) * m (z.1-z.2.1)) / diffLaw m (z.2.1-z.2.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bsgCode_le (hm : Prob m) : ∑ z, bsgCode m z ≤ 1 := by
  rw [Fintype.sum_prod_type, sum_comm, ← (prob_copies hm).2]
  apply sum_le_sum
  rintro ⟨u,v⟩ _
  have h : ∑ s, m (s-v) * m (s-u) = diffLaw m (u-v) := by
    have e (s : F) : s-u = s-v-(u-v) := by abel
    simp_rw [e]
    exact sum_shift (fun x => m x * m (x-(u-v))) v
  change ∑ s, m u * m v * (m (s-v)*m (s-u)) / diffLaw m (u-v) ≤ m u * m v
  rw [← sum_div, ← mul_sum,h]
  by_cases h0 : diffLaw m (u-v) = 0
  · rw [h0, div_zero]
    exact mul_nonneg (hm.1 u) (hm.1 v)
  · rw [mul_div_cancel_right₀ _ h0]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bsgCode_nn (hm : Prob m) (z : F × F × F) : 0 ≤ bsgCode m z :=
  div_nonneg (mul_nonneg (mul_nonneg (hm.1 _) (hm.1 _)) (mul_nonneg (hm.1 _) (hm.1 _)))
    ((prob_diff hm).1 _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bsg_code_bound (hm : Prob m) {a : F → ℝ} {s : F} (ha : Prob a)
    (hr : Reflected a s) (hd : Dom a m) :
    av (copies a) (fun z => cost (bsgCode m) (s,z)) =
      4 * cross a m - cross (diffLaw a) (diffLaw m) := by
  calc
    _ = av (copies a) (fun z => cost m z.1 + cost m z.2 +
        (cost m (s-z.2) + cost m (s-z.1)) - cost (diffLaw m) (z.1-z.2)) := by
      apply av_congr (prob_copies ha)
      rintro ⟨u,v⟩ h
      obtain ⟨hu,hv⟩ := (joint_pos ha (k := fun _ => a)).mp h
      have h1 := hd u hu
      have h2 := hd v hv
      have h3 := hd (s-v) ((hr v).symm ▸ hv)
      have h4 := hd (s-u) ((hr u).symm ▸ hu)
      have h5 := diff_pos hm h1 h2
      unfold bsgCode cost
      dsimp only
      rw [log_div (mul_pos (mul_pos h1 h2) (mul_pos h3 h4)).ne' h5.ne',
        log_mul (mul_pos h1 h2).ne' (mul_pos h3 h4).ne', log_mul h1.ne' h2.ne',
        log_mul h3.ne' h4.ne']
      ring
    _ = _ := by
      rw [av_sub, av_add, av_add, av_add, av_diff, av_copies_left ha, av_copies_right ha,
        av_copies_right ha (fun x => cost m (s-x)), av_copies_left ha (fun x => cost m (s-x)),
        av_reflect hr]
      unfold cross
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bsg (hq : Prob q) (hk : ∀ s, 0 < q s → Prob (k s))
    (hr : ∀ s, 0 < q s → Reflected (k s) s) :
    av q (fun s => H (diffLaw (k s)) - H (k s)) ≤
      (2*H (mix q k)-H q-av q (fun s => H (k s))) +
      2*(H (mix q k)-av q (fun s => H (k s))) := by
  let m := mix q k
  let l := fun s => copies (k s)
  have hm : Prob m := mix_prob hq hk
  have hl : ∀ s, 0 < q s → Prob (l s) := fun s hs => prob_copies (hk s hs)
  have hd : ∀ s, 0 < q s → Dom (k s) m := fun _ hs _ hu => mix_pos hq hk hs hu
  have hdom : Dom (joint q l) (bsgCode m) := by
    rintro ⟨s,u,v⟩ h
    obtain ⟨hs,hz⟩ := (joint_pos hq).mp h
    obtain ⟨hu,hv⟩ := (joint_pos (hk s hs) (k := fun _ => k s)).mp hz
    have h1 := hd s hs u hu
    have h2 := hd s hs v hv
    have h3 := hd s hs (s-v) ((hr s hs v).symm ▸ hv)
    have h4 := hd s hs (s-u) ((hr s hs u).symm ▸ hu)
    exact div_pos (mul_pos (mul_pos h1 h2) (mul_pos h3 h4)) (diff_pos hm h1 h2)
  have hc := gibbs_subprob (prob_joint hq hl) (bsgCode_nn hm) (bsgCode_le hm) hdom
  have he : cross (joint q l) (bsgCode m) =
      4*H m - av q (fun s => cross (diffLaw (k s)) (diffLaw m)) := by
    unfold cross
    rw [av_joint]
    have e := av_congr hq fun s hs => bsg_code_bound hm (hk s hs) (hr s hs) (hd s hs)
    rw [av_sub, av_mul] at e
    unfold cross at e
    rw [av_mix] at e
    exact e
  have hdiff := av_mono hq fun s hs => gibbs (prob_diff (hk s hs)) (prob_diff hm)
    (diff_dom (hk s hs) hm (hd s hs))
  have he' : av q (fun s => H (l s)) = 2 * av q (fun s => H (k s)) :=
    (av_congr hq fun s hs => H_copies (hk s hs)).trans (av_mul _ _ _)
  rw [H_joint hq hl, he, he'] at hc
  rw [av_sub]
  unfold m at hc hdiff
  linarith
end
end Bounty.Regular82.Ent
end SourceEntBSG
section SourceEntPair
namespace Bounty.Regular82.Ent
noncomputable section
open Finset Real
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {F : Type} [AddCommGroup F] [Fintype F]
variable {p q : F → ℝ} {k : F → F → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def halves (p : F → ℝ) (s u : F) : ℝ := p u * p (s-u) / conv p p s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem halves_prob (hp : Prob p) {s : F} (hs : 0 < conv p p s) : Prob (halves p s) := by
  constructor
  · exact fun _ => div_nonneg (mul_nonneg (hp.1 _) (hp.1 _)) hs.le
  · unfold halves
    rw [← sum_div]
    exact div_self hs.ne'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem halves_reflected (p : F → ℝ) (s : F) : Reflected (halves p s) s := by
  intro u
  simp [halves,mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem halves_dom (hp : Prob p) (s : F) : Dom (halves p s) p := by
  intro u h
  by_contra! he
  exact h.ne' (by simp [halves, he.antisymm (hp.1 u)])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem halves_cross (hp : Prob p) {s : F} (hs : 0 < conv p p s) :
    H (halves p s) = 2*cross (halves p s) p - cost (conv p p) s := by
  have ha := halves_prob hp hs
  have e : H (halves p s) = av (halves p s) (fun u =>
      cost p u + cost p (s-u) - cost (conv p p) s) := by
    apply av_congr ha
    intro u hu
    have h1 := halves_dom hp s u hu
    have h2 := halves_dom hp s (s-u) ((halves_reflected p s u).symm ▸ hu)
    unfold cost halves
    rw [log_div (mul_pos h1 h2).ne' hs.ne', log_mul h1.ne' h2.ne']
    ring
  rw [e,av_sub,av_add,av_const ha,av_reflect (halves_reflected p s),two_mul]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem avg_halves_cross (hp : Prob p) (hq : Prob q) (hd : Dom q (conv p p)) :
    av q (fun s => H (halves p s)) =
    2 * cross (mix q (halves p)) p - cross q (conv p p) := by
  have h := av_congr hq fun s hs => halves_cross hp (hd s hs)
  rw [h, av_sub, av_mul]
  unfold cross
  rw [av_mix]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mix_halves_dom (hp : Prob p) :
    Dom (mix q (halves p)) p := by
  intro u h
  by_contra! he
  exact h.ne' (by simp [mix,halves,he.antisymm (hp.1 u)])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pairInfo (q : F → ℝ) (k : F → F → ℝ) : ℝ :=
  2*H (mix q k)-H q-av q (fun s => H (k s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def delta (q : F → ℝ) (k : F → F → ℝ) : ℝ :=
  H (mix q k)-av q (fun s => H (k s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pairInfo_nn (hq : Prob q) (hk : ∀ s, 0 < q s → Prob (k s))
    (hr : ∀ s, 0 < q s → Reflected (k s) s) : 0 ≤ pairInfo q k := by
  let m := mix q k
  have hm : Prob m := mix_prob hq hk
  let r := fun z : F × F => m z.2 * m (z.1-z.2)
  have hpr : Prob r := by
    constructor
    · exact fun _ => mul_nonneg (hm.1 _) (hm.1 _)
    · rw [Fintype.sum_prod_type]
      exact (prob_conv hm hm).2
  have hdr : Dom (joint q k) r := by
    rintro ⟨s,u⟩ h
    obtain ⟨hs,hu⟩ := (joint_pos hq).mp h
    exact mul_pos (mix_pos hq hk hs hu) (mix_pos hq hk hs ((hr s hs u).symm ▸ hu))
  have e : cross (joint q k) r = 2 * H m := by
    refine Eq.trans ?_ (av_both hq hr (cost m))
    apply av_congr (prob_joint hq hk)
    rintro ⟨s,u⟩ h
    obtain ⟨hs,hu⟩ := (joint_pos hq).mp h
    have hu' : 0 < k s (s-u) := (hr s hs u).symm ▸ hu
    have h1 : 0 < m u := mix_pos hq hk hs hu
    have h2 : 0 < m (s-u) := mix_pos hq hk hs hu'
    simp only [cost,r,log_mul h1.ne' h2.ne']
    ring
  have h := gibbs (prob_joint hq hk) hpr hdr
  rw [H_joint hq hk, e] at h
  unfold pairInfo
  unfold m at h
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem halves_chain (hp : Prob p) (hq : Prob q) (hd : Dom q (conv p p)) :
    2 * KL (mix q (halves p)) p + pairInfo q (halves p) = KL q (conv p p) := by
  unfold pairInfo KL
  linarith [avg_halves_cross hp hq hd]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem halves_cost (p q : F → ℝ) :
    av q (fun s => KL (halves p s) p) =
    KL (mix q (halves p)) p + delta q (halves p) := by
  unfold KL delta cross
  rw [av_sub, av_mix]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem delta_identity (q : F → ℝ) (k : F → F → ℝ) :
    delta q k = H q - H (mix q k) + pairInfo q k := by
  unfold delta pairInfo
  ring
end
end Bounty.Regular82.Ent
end SourceEntPair
section SourceEntMean
namespace Bounty.Regular82.Ent
noncomputable section
open Finset Real
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {F : Type} [AddCommGroup F] [Fintype F]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def residual (p : F → ℝ) (V : AddSubgroup F) :=
  H (push p (QuotientAddGroup.mk' V))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_subgroup {m : ℕ} {C : ℝ} (hg : GGMT m C) (hC : 1 ≤ C)
    (hm : ∀ x : F, m • x = 0) {q : F → ℝ} {k : F → F → ℝ}
    (hq : Prob q) (hk : ∀ s, 0 < q s → Prob (k s)) (hr : ∀ s, 0 < q s → Reflected (k s) s) :
    ∃ V : F → AddSubgroup F,
      av q (fun s => residual (k s) (V s)) ≤ 2*C*(pairInfo q k + 2*delta q k) ∧
      av q (fun s => log (Nat.card (V s))) ≤ av q (fun s => H (k s)) +
        2*C*(pairInfo q k + 2*delta q k) := by
  let d := fun s => H (diffLaw (k s)) - H (k s)
  have he (s : F) : ∃ V : AddSubgroup F, 0 < q s →
      residual (k s) V ≤ 2*C*d s ∧ log (Nat.card V) ≤ H (k s)+2*C*d s := by
    by_cases hs : 0 < q s
    · obtain ⟨V,hV⟩ := hg F hm (k s) (hk s hs) s (hr s hs)
      exact ⟨V,fun _ => hV⟩
    · exact ⟨⊥,fun h => (hs h).elim⟩
  choose V hV using he
  have h1 := av_mono hq fun s hs => (hV s hs).1
  have h2 := av_mono hq fun s hs => (hV s hs).2
  have h3 : 2*C*av q d ≤ 2*C*(pairInfo q k + 2*delta q k) :=
    mul_le_mul_of_nonneg_left (bsg hq hk hr) (by linarith)
  rw [av_mul] at h1
  rw [av_add,av_mul] at h2
  exact ⟨V,h1.trans h3,h2.trans (add_le_add le_rfl h3)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem halves_mean_subgroup {m : ℕ} {C : ℝ} (hg : GGMT m C) (hC : 1 ≤ C)
    (hm : ∀ x : F, m • x = 0) {p q : F → ℝ}
    (hp : Prob p) (hq : Prob q) (hd : Dom q (conv p p)) :
    ∃ V : F → AddSubgroup F,
      av q (fun s => residual (halves p s) (V s)) ≤
        2*C*(pairInfo q (halves p) + 2*delta q (halves p)) ∧
      av q (fun s => log (Nat.card (V s))) ≤ av q (fun s => H (halves p s)) +
        2*C*(pairInfo q (halves p) + 2*delta q (halves p)) :=
  mean_subgroup hg hC hm hq (fun s hs => halves_prob hp (hd s hs))
    (fun s _ => halves_reflected p s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem halves_info_nn {p q : F → ℝ} (hp : Prob p) (hq : Prob q)
    (hd : Dom q (conv p p)) : 0 ≤ pairInfo q (halves p) :=
  pairInfo_nn hq (fun s hs => halves_prob hp (hd s hs)) (fun s _ => halves_reflected p s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem halves_mix_prob {p q : F → ℝ} (hp : Prob p) (hq : Prob q)
    (hd : Dom q (conv p p)) : Prob (mix q (halves p)) :=
  mix_prob hq (fun s hs => halves_prob hp (hd s hs))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem halves_delta_nn {p q : F → ℝ} (hp : Prob p) (hq : Prob q)
    (hd : Dom q (conv p p)) : 0 ≤ delta q (halves p) :=
  sub_nonneg.mpr (H_mix hq fun s hs => halves_prob hp (hd s hs))
end
end Bounty.Regular82.Ent
end SourceEntMean
section SourceEntEnergy
namespace Bounty.Regular82.Ent
noncomputable section
open Finset Real
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {F : Type} [AddCommGroup F] [Fintype F]
variable {p q : F → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def collision (p : X → ℝ) (x : X) := p x ^ 2 / energy p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem energy_pos {p : X → ℝ} (hp : Prob p) : 0 < energy p := by
  obtain ⟨x,hx,_⟩ := av_choose hp (av_const hp 0).le
  exact (pow_pos hx 2).trans_le (single_le_sum (f := fun y => p y ^ 2)
    (fun y _ => sq_nonneg (p y)) (mem_univ x))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem energy_le {p : X → ℝ} (hp : Prob p) : energy p ≤ 1 := by
  refine le_trans ?_ hp.2.le
  apply sum_le_sum
  intro x _
  rw [pow_two]
  exact mul_le_of_le_one_right (hp.1 x) (prob_le_one hp x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prob_collision {p : X → ℝ} (hp : Prob p) : Prob (collision p) := by
  constructor
  · exact fun x => div_nonneg (sq_nonneg _) (energy_pos hp).le
  · unfold collision
    rw [← sum_div]
    exact div_self (energy_pos hp).ne'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dom_collision {p : X → ℝ} (hp : Prob p) : Dom (collision p) p := by
  intro x hx
  rcases (hp.1 x).eq_or_lt with h|h
  · simp [collision,← h] at hx
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem H_collision {p : X → ℝ} (hp : Prob p) :
    H (collision p) = 2*cross (collision p) p + log (energy p) := by
  have hq := prob_collision hp
  have he : H (collision p) = av (collision p) (fun x => 2*cost p x+log (energy p)) := by
    apply av_congr hq
    intro x hx
    have h := dom_collision hp x hx
    unfold cost collision
    rw [log_div (pow_pos h 2).ne' (energy_pos hp).ne', log_pow]
    norm_num
    ring
  rw [he, av_add, av_mul, av_const hq]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cross_collision_le {p : X → ℝ} (hp : Prob p) :
    cross (collision p) p ≤ -log (energy p) := by
  linarith [H_collision hp, gibbs (prob_collision hp) hp (dom_collision hp)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cross_lower {p q : X → ℝ} (hq : Prob q) (hd : Dom q p) {t : ℝ}
    (ht : ∀ x, p x ≤ t) : -log t ≤ cross q p := by
  rw [← av_const hq (-log t)]
  exact av_mono hq fun x hx => neg_le_neg (log_le_log (hd x hx) (ht x))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conv_le_energy (p : F → ℝ) (s : F) : conv p p s ≤ energy p := by
  have h : ∑ x, 2 * (p x * p (s-x)) ≤ ∑ x, (p x^2 + p (s-x)^2) :=
    sum_le_sum fun x _ => by nlinarith [sq_nonneg (p x - p (s-x))]
  rw [← mul_sum, sum_add_distrib, sum_reflect (fun x => p x^2)] at h
  unfold conv energy
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conv_bound (hp : Prob p) {t : ℝ} (ht : ∀ x, p x ≤ t) (s : F) :
    conv p p s ≤ t :=
  (av_mono hp (f := fun x => p (s-x)) (g := fun _ => t)
    fun x _ => ht (s-x)).trans (av_const hp t).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem collision_info (hp : Prob p) {t : ℝ} (ht : ∀ x, p x ≤ t) :
    let q := collision (conv p p)
    let k := halves p
    let v := -log (energy (conv p p))
    let u := -log t
    u ≤ v ∧ pairInfo q k ≤ v-u ∧ delta q k ≤ v-u ∧
    av q (fun s => H (k s)) ≤ v ∧ av q (fun s => KL (k s) p) ≤ v-u := by
  let q := collision (conv p p)
  let k := halves p
  have hpp := prob_conv hp hp
  have hq : Prob q := prob_collision hpp
  have hd : Dom q (conv p p) := dom_collision hpp
  have h1 : cross q (conv p p) ≤ -log (energy (conv p p)) := cross_collision_le hpp
  have h2 : -log t ≤ cross q (conv p p) := cross_lower hq hd (conv_bound hp ht)
  have h3 : H q = 2*cross q (conv p p)+log (energy (conv p p)) := H_collision hpp
  have hm : Prob (mix q k) := halves_mix_prob hp hq hd
  have hmd : Dom (mix q k) p := mix_halves_dom hp
  have h4 := cross_lower hm hmd ht
  have h5 := gibbs hm hp hmd
  have h6 : av q (fun s => H (k s)) = 2*cross (mix q k) p - cross q (conv p p) :=
    avg_halves_cross hp hq hd
  have h7 : 0 ≤ delta q k := halves_delta_nn hp hq hd
  have h8 : av q (fun s => KL (k s) p) = KL (mix q k) p + delta q k := halves_cost p q
  change _ ∧ pairInfo q k ≤ _ ∧ delta q k ≤ _ ∧
    av q (fun s => H (k s)) ≤ _ ∧ av q (fun s => KL (k s) p) ≤ _
  rw [h8]
  unfold delta at h7
  unfold pairInfo delta KL
  refine ⟨h2.trans h1, ?_, ?_, ?_, ?_⟩ <;> linarith
end
end Bounty.Regular82.Ent
end SourceEntEnergy
