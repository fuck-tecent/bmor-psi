import Mathlib
import Conjectures.Erdos.P52.Part038

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace TailCoding
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
variable {f y : Ω → B} {a : Ω → ℝ} {b c : Ω → Prop}
abbrev Signs := Fin 3 × Fin 3

 
set_option maxHeartbeats 4000000 in
lemma with_slack (s : Finset Ω) (f : Ω → B) (q : B → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hq : ∀ i ∈ s, 0 < q (f i)) (hs : ∑ y ∈ s.image f, q y ≤ 1 + r) :
    ent s f ≤ ∑ i ∈ s, (r - Real.log (q (f i))) := by
  have hv : 0 < 1 + r := by positivity
  apply le_trans (coding s f (fun y => q y / (1 + r))
    (fun _ hi => div_pos (hq _ hi) hv) (by
      rw [← sum_div]
      exact (div_le_one hv).mpr hs))
  apply sum_le_sum
  intro i hi
  rw [Real.log_div (hq _ hi).ne' hv.ne']
  linarith [Real.log_le_sub_one_of_pos hv]

 
set_option maxHeartbeats 4000000 in
lemma prediction [Fintype B] (s : Finset Ω) (f : Ω → B) (y : B) (a : ℝ)
    (ha : 0 ≤ a) (he : ∀ i ∈ s, f i ≠ y → 0 < a) :
    ent s f ≤ ∑ i ∈ s, (Fintype.card B * a + if f i = y then 0 else -Real.log a) := by
  let q : B → ℝ := fun z => if z = y then 1 else a
  have hq : ∀ i ∈ s, 0 < q (f i) := by
    intro i hi
    unfold q
    split
    · exact one_pos
    · exact he i hi ‹_›
  have hmass : ∑ z ∈ s.image f, q z ≤ 1 + Fintype.card B * a := by
    calc
      _ ≤ ∑ z ∈ s.image f, ((if z = y then 1 else 0) + a) := by
        apply sum_le_sum
        intro z _
        unfold q
        split <;> linarith
      _ = (if y ∈ s.image f then 1 else 0) + (s.image f).card * a := by
        rw [sum_add_distrib, sum_ite_eq', sum_const, nsmul_eq_mul]
      _ ≤ _ := add_le_add (by split <;> simp)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) ha)
  apply le_trans (with_slack _ _ q _ (by positivity) hq hmass)
  apply sum_le_sum
  intro i _
  unfold q
  split <;> simp [sub_eq_add_neg]

set_option maxHeartbeats 4000000 in
theorem conditional_prediction [Fintype B] (hy : det s p y) (hd : det s p a)
    (ha : ∀ i ∈ s, 0 ≤ a i) (he : ∀ i ∈ s, f i ≠ y i → 0 < a i) :
    info s f p ≤ ∑ i ∈ s, (Fintype.card B * a i + if f i = y i then 0 else -Real.log (a i)) := by
  rw [← cells_ent, ← by_cells s p]
  apply sum_le_sum
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  have hh : ∀ i ∈ cell s p (p x), y i = y x ∧ a i = a x :=
    fun i hi => ⟨hy i (cell_iff.mp hi).1 x hx (cell_iff.mp hi).2,
                  hd i (cell_iff.mp hi).1 x hx (cell_iff.mp hi).2⟩
  apply le_trans (prediction _ _ (y x) (a x) (ha _ hx) ?_)
  · apply sum_le_sum
    intro i hi
    rw [(hh i hi).1,(hh i hi).2]
  · intro i hi e
    rw [← (hh i hi).2]
    exact he i (cell_iff.mp hi).1 (by rw [(hh i hi).1]; exact e)

set_option maxHeartbeats 4000000 in
lemma small_ent [Fintype B] (g : Ω → B) (ht : s.Nonempty) (hb : Fintype.card B ≤ 2) :
    ent s g ≤ (s.card : ℝ) := by
  have hpos : (0 : ℝ) < (s.image g).card :=
    Nat.cast_pos.mpr (card_pos.mpr (ht.image g))
  have hm : (s.image g).card ≤ 2 := (card_le_univ _).trans hb
  have hl : Real.log ((s.image g).card : ℝ) ≤ 1 :=
    (Real.log_le_sub_one_of_pos hpos).trans (sub_le_iff_le_add.mpr (by norm_num; exact hm))
  exact (ent_size s g).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hl)

set_option maxHeartbeats 4000000 in
lemma binary_on (g : Ω → Bool) (b : Ω → Prop) (hb : det s p b)
    (hf : ∀ i ∈ s, ∀ j ∈ s, p i = p j → ¬ b i → g i = g j) :
    info s g p ≤ mass s b := by
  unfold mass
  rw [← cells_ent, ← by_cells s p]
  apply sum_le_sum
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  let T := cell s p (p x)
  have hh : ∀ i ∈ T, b i = b x :=
    fun i hi => hb i (cell_iff.mp hi).1 x hx (cell_iff.mp hi).2
  by_cases h : b x
  · have hh' : ∑ i ∈ T, bit b i = T.card := by
      calc
        _ = ∑ _i ∈ T, (1 : ℝ) := sum_congr rfl fun i hi => bit_true ((hh i hi).symm ▸ h)
        _ = _ := by simp
    rw [hh']
    exact small_ent g ⟨x,cell_iff.mpr ⟨hx,rfl⟩⟩ (by decide)
  · have hu : det T (null Ω) g := by
      intro i hi j hj _
      have hi' := cell_iff.mp hi
      have hj' := cell_iff.mp hj
      exact hf i hi'.1 j hj'.1 (hi'.2.trans hj'.2.symm) (by rw [hh i hi]; exact h)
    exact (FiniteInformation.zero hu).le.trans (mass_nonneg T b)

def emergency (s : Finset Ω) (p : Ω → A) (b : Ω → Prop) (bad : Ω → Prop) (i : Ω) : ℝ :=
  bit bad i * fee s p b i

set_option maxHeartbeats 4000000 in
lemma emergency_nonneg (hi : i ∈ s) (p : Ω → A) (b bad : Ω → Prop) :
    0 ≤ emergency s p b bad i :=
  mul_nonneg (bit_nonneg _ _) (fee_nonneg hi _ _)

variable {u : Ω → B} {w : Ω → C} {L : ℝ} {dx dz : Ω → Prop}

set_option maxHeartbeats 4000000 in
lemma error_price (hL : 1 ≤ L) (hi : i ∈ s) (hb : b i) (hd : dx i)
    {v : ℝ} (hv : prob s u b i ≤ v) :
    -Real.log (v / (9*L)) ≤ 9*L * emergency s u b dx i := by
  have hL' : 0 < L := by linarith
  have hp := prob_pos hi hb u
  have hv' := hp.trans_le hv
  have hp' := Real.log_nonpos hp.le (prob_le_one hi u b)
  rw [Real.log_div hv'.ne' (by positivity)]
  unfold emergency
  rw [bit_true hd, one_mul]
  simp only [fee, weight, ite_eq_left hb, price]
  have hneg := mul_nonpos_of_nonneg_of_nonpos
    (by linarith : 0 ≤ 9 * L - 1) hp'
  linarith [Real.log_le_log hp hv,Real.log_le_sub_one_of_pos (by positivity : 0 < 9 * L)]

def bill (s : Finset Ω) (u : Ω → B) (b dx : Ω → Prop) :=
  ∑ i ∈ s, emergency s u b dx i

set_option maxHeartbeats 4000000 in
lemma two_sides {z y : Ω → Signs} (hL : 1 ≤ L)
    (hu : det s p u) (hw : det s p w) (hy : det s p y)
    (hf : ∀ i ∈ s, z i ≠ y i → (b i ∧ dx i) ∨ (c i ∧ dz i)) :
    info s z p ≤ (mass s b + mass s c)/L +
      9*L * (bill s u b dx + bill s w c dz) := by
  let v : Ω → ℝ := fun i => prob s u b i + prob s w c i
  let a : Ω → ℝ := fun i => v i / (9*L)
  have hL' : 0 < L := by linarith
  have hd : det s p a := by
    intro i hi j hj e
    unfold a v
    rw [hu.trans (prob_det s u b) i hi j hj e,hw.trans (prob_det s w c) i hi j hj e]
  have hv : ∀ i, 0 ≤ v i := fun _ => add_nonneg (prob_nonneg ..) (prob_nonneg ..)
  have ha : ∀ i ∈ s, 0 ≤ a i := fun _ _ => div_nonneg (hv _) (by positivity)
  have he : ∀ i ∈ s, z i ≠ y i → 0 < a i := by
    intro i hi e
    apply div_pos _ (by positivity)
    rcases hf i hi e with ⟨h,_⟩ | ⟨h,_⟩
    · exact add_pos_of_pos_of_nonneg (prob_pos hi h u) (prob_nonneg ..)
    · exact add_pos_of_nonneg_of_pos (prob_nonneg ..) (prob_pos hi h w)
  apply le_trans (conditional_prediction hy hd ha he)
  rw [sum_add_distrib]
  apply add_le_add
  · unfold a
    rw [← mul_sum,← sum_div,show Fintype.card Signs = 9 by decide]
    norm_num
    unfold v
    rw [sum_add_distrib, sum_prob, sum_prob]
    exact le_of_eq (by field_simp)
  · unfold bill
    rw [← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_add]
    have hx := emergency_nonneg hi u b dx
    have hz := emergency_nonneg hi w c dz
    split
    · positivity
    · rename_i e
      rcases hf i hi e with ⟨h,h'⟩ | ⟨h,h'⟩
      · exact le_add_of_le_of_nonneg
          (error_price hL hi h h' (le_add_of_nonneg_right (prob_nonneg ..)))
          (by positivity)
      · exact le_add_of_nonneg_of_le (by positivity)
          (error_price hL hi h h' (le_add_of_nonneg_left (prob_nonneg ..)))

def boundary (R t : ℕ) (x : ℤ) : Prop :=
  x.natAbs ≤ t + R ∧ t < x.natAbs + R

def failureSide (R t : ℕ) (x z : ℤ) (q θ : ℝ) : Prop :=
  boundary R t x ∨ R < z.natAbs ∨ θ < q

def orient (p q θ : ℝ) (x y : Fin 3) : Bool :=
  if y = 0 then false else if θ < p then true else
    if θ < q then false else decide (x ≠ 0)

def readPair (o : Bool) (y : Fin 3) : Signs :=
  if o then (y,0) else (0,y)

set_option maxHeartbeats 4000000 in
lemma add_stable {R t : ℕ} {x z : ℤ} (hz : z.natAbs ≤ R)
    (hx : ¬ boundary R t x) : signAt t (x+z) = signAt t x := by
  unfold boundary at hx
  unfold signAt
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma sign_bound {S t : ℕ} {x z : ℤ} (ht : 2*S ≤ t)
    (he : signAt t (x+z) ≠ 0) : S < x.natAbs ∨ S < z.natAbs := by
  rw [sign_ne] at he
  omega

set_option maxHeartbeats 4000000 in
lemma read_zero (o : Bool) : readPair o 0 = (0,0) := by
  unfold readPair
  split <;> rfl

set_option maxHeartbeats 4000000 in
lemma read_error {R S t : ℕ} {x z : ℤ} (p q θ : ℝ) (hR : R ≤ S) (ht : 2*S ≤ t)
    (he : (signAt t x,signAt t z) ≠
      readPair (orient p q θ (signAt t x) (signAt t (x+z))) (signAt t (x+z))) :
    (S < x.natAbs ∧ failureSide R t x z q θ) ∨
    (S < z.natAbs ∧ failureSide R t z x p θ) := by
  by_contra hx
  apply he
  by_cases hu : S < x.natAbs
  · have hu' : ¬ failureSide R t x z q θ := fun e => hx (.inl ⟨hu,e⟩)
    unfold failureSide at hu'
    push Not at hu'
    rw [add_stable hu'.2.1 hu'.1, (sign_zero t z).mpr (by omega)]
    by_cases h : signAt t x = 0
    · rw [h,read_zero]
    have hn : ¬ θ < q := not_lt.mpr hu'.2.2
    unfold orient
    simp only [h, hn, ite_false, ne_eq, not_false_eq_true, decide_true, ite_self]
    rfl
  by_cases hv : S < z.natAbs
  · have hv' : ¬ failureSide R t z x p θ := fun e => hx (.inr ⟨hv,e⟩)
    unfold failureSide at hv'
    push Not at hv'
    rw [add_comm x z,add_stable hv'.2.1 hv'.1,(sign_zero t x).mpr (by omega)]
    have hn : ¬ θ < p := not_lt.mpr hv'.2.2
    simp [orient,readPair,hn]
  · rw [(sign_zero t x).mpr (by omega), (sign_zero t z).mpr (by omega),
        (sign_zero t (x+z)).mpr (by omega), read_zero]

def need (p q θ : ℝ) (y : Fin 3) : Prop :=
  p ≤ θ ∧ q ≤ θ ∧ y ≠ 0

set_option maxHeartbeats 4000000 in
lemma frozen (p q θ : ℝ) (x x' y : Fin 3) (h : ¬ need p q θ y) :
    orient p q θ x y = orient p q θ x' y := by
  by_cases he : y = 0
  · simp [orient,he]
  by_cases hp : θ < p
  · simp [orient,he,hp]
  have hq : θ < q := lt_of_not_ge (fun hq => h ⟨not_lt.mp hp,hq,he⟩)
  simp [orient,he,hp,hq]

set_option maxHeartbeats 4000000 in
lemma need_le (L : ℝ) (hi : i ∈ s) {y : Fin 3}
    (hy : y ≠ 0 → b i ∨ c i) :
    bit (fun j => need (prob s u b j) (prob s w c j) (Real.exp (-L)) y) i * L ≤
      fee s u b i + fee s w c i := by
  by_cases h : need (prob s u b i) (prob s w c i) (Real.exp (-L)) y
  · rw [bit_true (b := fun j => need (prob s u b j) (prob s w c j)
        (Real.exp (-L)) y) h, one_mul]
    rcases hy h.2.2 with hb | hc
    · apply le_add_of_le_of_nonneg _ (fee_nonneg hi _ _)
      simp only [fee, weight, ite_eq_left hb]
      exact rare_price (prob_pos hi hb u) h.1
    · apply le_add_of_nonneg_of_le (fee_nonneg hi _ _) _
      simp only [fee, weight, ite_eq_left hc]
      exact rare_price (prob_pos hi hc w) h.2.1
  · rw [bit_false (b := fun j => need (prob s u b j) (prob s w c j)
        (Real.exp (-L)) y) h, zero_mul]
    exact add_nonneg (fee_nonneg hi _ _) (fee_nonneg hi _ _)

set_option maxHeartbeats 4000000 in
lemma orientation_cost {x y : Ω → Fin 3} (hL : 1 ≤ L)
    (hu : det s p u) (hw : det s p w) (hy : det s p y)
    (he : ∀ i ∈ s, y i ≠ 0 → b i ∨ c i) :
    info s (fun i => orient (prob s u b i) (prob s w c i) (Real.exp (-L)) (x i) (y i)) p ≤
      (cost s u b + cost s w c) / L := by
  let d := fun i => need (prob s u b i) (prob s w c i) (Real.exp (-L)) (y i)
  have hd : det s p d := by
    intro i hi j hj e
    unfold d
    rw [hu.trans (prob_det s u b) i hi j hj e,hw.trans (prob_det s w c) i hi j hj e,
        hy i hi j hj e]
  apply le_trans (binary_on _ d hd ?_)
  · apply (le_div_iff₀ (by linarith : 0 < L)).mpr
    unfold mass cost
    rw [sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    change (if need (prob s u b i) (prob s w c i) (Real.exp (-L)) (y i) then 1 else 0) * L ≤ _
    exact need_le L hi (he i hi)
  · intro i hi j hj e hn
    rw [← hu.trans (prob_det s u b) i hi j hj e,← hw.trans (prob_det s w c) i hi j hj e,
        ← hy i hi j hj e]
    exact frozen _ _ _ _ _ _ hn

variable {x z : Ω → ℤ} {S R t : ℕ}

def issue (s : Finset Ω) (w : Ω → C) (R S t : ℕ) (L : ℝ)
    (x z : Ω → ℤ) (i : Ω) : Prop :=
  failureSide R t (x i) (z i) (prob s w (outside S z) i) (Real.exp (-L))

def penalty (s : Finset Ω) (u : Ω → B) (w : Ω → C) (R S t : ℕ) (L : ℝ)
    (x z : Ω → ℤ) : ℝ :=
  bill s u (outside S x) (issue s w R S t L x z)

def joint (s : Finset Ω) (u : Ω → B) (w : Ω → C) (S : ℕ)
    (x z : Ω → ℤ) : ℝ :=
  cost s u (outside S x) + cost s w (outside S z)

 
set_option maxHeartbeats 4000000 in
theorem two_trits (hL : 1 ≤ L) (hR : R ≤ S) (ht : 2*S ≤ t)
    (hu : det s p u) (hw : det s p w) (hy : det s p (fun i => x i + z i)) :
    info s (pair (trit t x) (trit t z)) p ≤
      2 * joint s u w S x z / L +
      9*L * (penalty s u w R S t L x z + penalty s w u R S t L z x) := by
  let y := fun i => signAt t (x i + z i)
  have hy' : det s p y := fun i hi j hj e => congrArg (signAt t) (hy i hi j hj e)
  let b := outside S x
  let c := outside S z
  let o := fun i => orient (prob s u b i) (prob s w c i) (Real.exp (-L)) (trit t x i) (y i)
  have ho : info s o p ≤ (cost s u b + cost s w c) / L :=
    orientation_cost hL hu hw hy' (fun _ _ he => sign_bound ht he)
  let g := fun i => readPair (o i) (y i)
  have hg : det s (pair p o) g := by
    intro i hi j hj e
    have h : p i = p j ∧ o i = o j := Prod.mk.inj e
    unfold g
    rw [h.2,hy' i hi j hj h.1]
  have hm : info s (pair (trit t x) (trit t z)) (pair p o) ≤
      (mass s b + mass s c)/L +
      9*L * (penalty s u w R S t L x z + penalty s w u R S t L z x) :=
    two_sides (dx := issue s w R S t L x z) (dz := issue s u R S t L z x)
      hL (first_det.trans hu) (first_det.trans hw) hg
      (fun i _ he => read_error (prob s u b i) (prob s w c i) _ hR ht he)
  apply le_trans (sub_info _ _ o _)
  apply le_trans (add_le_add ho hm)
  rw [← add_assoc]
  refine add_le_add ?_ le_rfl
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by linarith)
  change _ ≤ 2 * (cost s u b + cost s w c)
  linarith [mass_le_cost s u b, mass_le_cost s w c]

end
end TailCoding
end

section
namespace TailContraction
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
open TailCoding

variable {D E : Type} {X : Ω → D} {Z : Ω → E}
variable {u : Ω → B} {w : Ω → C} {x z : Ω → ℤ} {R S t : ℕ} {L γ θ : ℝ}

def Indep (s : Finset Ω) (X : Ω → D) (Z : Ω → E) : Prop :=
  ∀ a b : Ω → ℝ, det s X a → det s Z b →
    s.card * (∑ i ∈ s, a i * b i) = (∑ i ∈ s, a i) * (∑ i ∈ s, b i)

set_option maxHeartbeats 4000000 in
lemma Indep.symm (h : Indep s X Z) : Indep s Z X := by
  intro a b ha hb
  have e : ∑ i ∈ s, a i * b i = ∑ i ∈ s, b i * a i := sum_congr rfl fun _ _ => mul_comm _ _
  rw [e, h b a hb ha, mul_comm]

set_option maxHeartbeats 4000000 in
lemma Indep.bound (h : Indep s X Z) {a b : Ω → ℝ} (ha : det s X a) (hb : det s Z b)
    (hn : ∀ i ∈ s, 0 ≤ a i) (hc : ∑ i ∈ s, b i ≤ γ * s.card) :
    ∑ i ∈ s, a i * b i ≤ γ * ∑ i ∈ s, a i := by
  rcases eq_empty_or_nonempty s with rfl | hs
  · simp
  apply le_of_mul_le_mul_left _ (by exact Nat.cast_pos.mpr (card_pos.mpr hs) : (0 : ℝ) < s.card)
  rw [h a b ha hb]
  exact (mul_le_mul_of_nonneg_left hc (sum_nonneg hn)).trans_eq (by ring)

set_option maxHeartbeats 4000000 in
lemma det_fee (hu : det s X u) (hx : det s X x) (S : ℕ) :
    det s X (fee s u (outside S x)) := by
  intro i hi j hj e
  have hh : prob s u (outside S x) i = prob s u (outside S x) j :=
    hu.trans (prob_det s u _) i hi j hj e
  simp only [fee,weight,hh]
  have he : outside S x i = outside S x j := by simp [outside,hx i hi j hj e]
  split <;> rename_i h
  · rw [ite_eq_left (he ▸ h)]
  · rw [ite_eq_right (he ▸ h)]

def exceptional (s : Finset Ω) (w : Ω → C) (R S : ℕ) (L : ℝ) (z : Ω → ℤ) (i : Ω) :=
  R < (z i).natAbs ∨ Real.exp (-L) < prob s w (outside S z) i

set_option maxHeartbeats 4000000 in
lemma det_exceptional (hw : det s Z w) (hz : det s Z z) (R S : ℕ) (L : ℝ) :
    det s Z (bit (exceptional s w R S L z)) := by
  intro i hi j hj e
  have hh : prob s w (outside S z) i = prob s w (outside S z) j :=
    hw.trans (prob_det s w _) i hi j hj e
  have he : exceptional s w R S L z i = exceptional s w R S L z j := by
    simp only [exceptional,hh,hz i hi j hj e]
  unfold bit weight
  rw [he]

set_option maxHeartbeats 4000000 in
lemma exceptional_mass (hR : R ≤ S) (hw : mass s (outside R z) ≤ γ * s.card)
    (hL : 1 ≤ L) (hg : γ ≤ Real.exp (-L) / L^2) (w : Ω → C) :
    mass s (exceptional s w R S L z) ≤ (2 / L^2) * s.card := by
  let θ := Real.exp (-L)
  have ht : 0 < θ := Real.exp_pos _
  have h1 : θ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hL' : 0 < L := by linarith
  have h : ∀ i ∈ s, bit (exceptional s w R S L z) i ≤
        bit (outside R z) i + prob s w (outside S z) i / θ := by
    intro i _
    have hq := prob_nonneg s w (outside S z) i
    by_cases he : exceptional s w R S L z i
    · rw [bit_true he]
      rcases he with hu | hv
      · rw [bit_true (show outside R z i from hu)]
        exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_of_le (bit_nonneg ..) ((one_le_div ht).mpr hv.le)
    · rw [bit_false he]
      exact add_nonneg (bit_nonneg ..) (by positivity)
  apply le_trans (sum_le_sum h)
  rw [sum_add_distrib, ← sum_div, sum_prob]
  change mass s (outside R z) + _ ≤ _
  have hh : mass s (outside S z) ≤ γ * s.card :=
    (mass_mono (fun _ _ e => lt_of_le_of_lt hR e)).trans hw
  have hm : γ ≤ 1 / L^2 := hg.trans (div_le_div_of_nonneg_right h1 (sq_nonneg _))
  have hb : γ * s.card / θ ≤ 1 / L^2 * s.card := by
    apply le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _)) ht.le)
    change θ / L^2 * (s.card : ℝ) / θ ≤ _
    exact le_of_eq (by field_simp)
  apply le_trans (add_le_add (hw.trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)))
    ((div_le_div_of_nonneg_right hh ht.le).trans hb))
  exact le_of_eq (by ring)

def window (S : ℕ) := range (2*S+1)
def level (S k : ℕ) := 2*S+k

set_option maxHeartbeats 4000000 in
lemma wind_pos (S : ℕ) : (0 : ℝ) < (window S).card := by
  simp [window]
  positivity

set_option maxHeartbeats 4000000 in
lemma boundary_mass (S R : ℕ) (v : ℤ) :
    mass (window S) (fun k => boundary R (level S k) v) ≤ (2 : ℝ) * R := by
  rw [mass_card]
  have hm : ((window S).filter (fun k => boundary R (level S k) v)).card ≤
      (range (2*R)).card := by
    apply card_le_card_of_injOn (fun k => level S k + R - v.natAbs)
    · intro k hk
      have hv := (mem_filter.mp hk).2
      unfold boundary at hv
      apply mem_range.mpr
      dsimp only
      omega
    · intro i hi j hj he
      have hv := (mem_filter.mp hi).2
      have hw := (mem_filter.mp hj).2
      unfold boundary level at *
      dsimp only at he
      omega
  rw [card_range] at hm
  exact_mod_cast hm

 
set_option maxHeartbeats 4000000 in
lemma count_issues (s : Finset Ω) (w : Ω → C) (R S : ℕ) (L : ℝ) (x z : Ω → ℤ) (i : Ω) :
    (∑ k ∈ window S, bit (issue s w R S (level S k) L x z) i) ≤
      (2 : ℝ) * R + (window S).card * bit (exceptional s w R S L z) i := by
  calc
    _ ≤ ∑ k ∈ window S, (bit (fun k => boundary R (level S k) (x i)) k +
                         bit (exceptional s w R S L z) i) := by
      apply sum_le_sum
      intro k _
      by_cases h : issue s w R S (level S k) L x z i
      · rw [bit_true h]
        rcases h with h | h
        · apply le_add_of_le_of_nonneg _ (bit_nonneg ..)
          exact (bit_true (b := fun k => boundary R (level S k) (x i)) (i := k) h).symm.le
        · exact le_add_of_nonneg_of_le (bit_nonneg ..)
            (bit_true (b := exceptional s w R S L z) (i := i) h).symm.le
      · rw [bit_false h]
        exact add_nonneg (bit_nonneg ..) (bit_nonneg ..)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      exact add_le_add (boundary_mass S R (x i)) le_rfl

set_option maxHeartbeats 4000000 in
lemma mass_window (hL : 1 ≤ L) (hscale : L^2 * R ≤ (S : ℝ)) :
    (2 : ℝ) * R ≤ (window S).card / L^2 := by
  have hL' : 0 < L := by linarith
  apply (le_div_iff₀ (by positivity : 0 < L^2)).mpr
  simp only [window,card_range,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  linarith

set_option maxHeartbeats 4000000 in
theorem penalty_sum (h : Indep s X Z)
    (hu : det s X u) (hw : det s Z w) (hx : det s X x) (hz : det s Z z)
    (hR : R ≤ S) (hout : mass s (outside R z) ≤ γ * s.card)
    (hL : 1 ≤ L) (hg : γ ≤ Real.exp (-L) / L^2)
    (hscale : L^2 * R ≤ (S : ℝ)) :
    (∑ k ∈ window S, penalty s u w R S (level S k) L x z)
      ≤ (window S).card * (3 / L^2) * cost s u (outside S x) := by
  let a := fee s u (outside S x)
  let b := bit (exceptional s w R S L z)
  have ha : ∀ i ∈ s, 0 ≤ a i := fun _ hi => fee_nonneg hi _ _
  have hind : ∑ i ∈ s, a i * b i ≤ (2 / L^2) * cost s u (outside S x) :=
    h.bound (det_fee hu hx S) (det_exceptional hw hz R S L)
      ha (exceptional_mass hR hout hL hg w)
  unfold penalty bill emergency
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ s, (((window S).card / L^2) * a i + (window S).card * (a i * b i)) := by
      apply sum_le_sum
      intro i hi
      rw [← sum_mul]
      have h1 := (count_issues s w R S L x z i).trans
        (add_le_add (mass_window hL hscale) le_rfl)
      apply le_trans (mul_le_mul_of_nonneg_right h1 (ha i hi))
      unfold b
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hind (Nat.cast_nonneg _)))
      change (window S).card / L^2 * cost s u (outside S x) + _ ≤ _
      exact le_of_eq (by ring)

variable {e : ℝ}

def Cuts (s : Finset Ω) (p : Ω → A) (u : Ω → B) (w : Ω → C) (x z : Ω → ℤ) (e : ℝ) :=
  ∀ t, e * (info s (trit t x) u + info s (trit t z) w) ≤
    info s (pair (trit t x) (trit t z)) p

set_option maxHeartbeats 4000000 in
lemma joint_nonneg (s : Finset Ω) (u : Ω → B) (w : Ω → C) (S : ℕ) (x z : Ω → ℤ) :
    0 ≤ joint s u w S x z := add_nonneg (cost_nonneg ..) (cost_nonneg ..)

set_option maxHeartbeats 4000000 in
lemma joint_mono (u : Ω → B) (w : Ω → C) (x z : Ω → ℤ) (ht : t ≤ S) :
    joint s u w S x z ≤ joint s u w t x z := add_le_add (larger_threshold ht ..) (larger_threshold ht ..)

set_option maxHeartbeats 4000000 in
lemma cut_bound (he : 0 ≤ e) (hx : centered s u x) (hz : centered s w z)
    (hc : Cuts s p u w x z e) (ht : t ≤ S) :
    e * joint s u w S x z ≤ 3 * info s (pair (trit t x) (trit t z)) p := by
  have h := (joint_mono (s := s) u w x z ht).trans (add_le_add (cost_trit hx t) (cost_trit hz t))
  rw [← mul_add] at h
  exact (mul_le_mul_of_nonneg_left h he).trans (by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hc t) (by norm_num))

set_option maxHeartbeats 4000000 in
theorem avg_info (hi : Indep s X Z)
    (hu : det s X u) (hw : det s Z w) (hx : det s X x) (hz : det s Z z)
    (hxu : det s p u) (hzw : det s p w) (hy : det s p (fun i => x i + z i))
    (hR : R ≤ S) (ho : mass s (outside R x) + mass s (outside R z) ≤ γ * s.card)
    (hL : 1 ≤ L) (hg : γ ≤ Real.exp (-L) / L^2)
    (hscale : L^2 * R ≤ (S : ℝ)) :
    (∑ k ∈ window S, info s (pair (trit (level S k) x) (trit (level S k) z)) p) ≤
      (window S).card * (29 * joint s u w S x z / L) := by
  have hl : 0 < L := by linarith
  have ho1 : mass s (outside R x) ≤ γ * s.card :=
    (le_add_of_nonneg_right (mass_nonneg _ _)).trans ho
  have ho2 : mass s (outside R z) ≤ γ * s.card :=
    (le_add_of_nonneg_left (mass_nonneg _ _)).trans ho
  have hsum := add_le_add
    (penalty_sum hi hu hw hx hz hR ho2 hL hg hscale)
    (penalty_sum hi.symm hw hu hz hx hR ho1 hL hg hscale)
  rw [← sum_add_distrib,← mul_add] at hsum
  apply le_trans (sum_le_sum (fun k _ =>
    two_trits hL hR (show 2*S ≤ level S k from Nat.le_add_right _ _) hxu hzw hy))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity)))
  unfold joint
  exact le_of_eq (by field_simp; ring)

set_option maxHeartbeats 4000000 in
theorem contraction (hi : Indep s X Z)
    (hu : det s X u) (hw : det s Z w) (hx : det s X x) (hz : det s Z z)
    (hxu : det s p u) (hzw : det s p w) (hy : det s p (fun i => x i + z i))
    (cx : centered s u x) (cz : centered s w z) (hc : Cuts s p u w x z e)
    (hR : R ≤ S) (ho : mass s (outside R x) + mass s (outside R z) ≤ γ * s.card)
    (he : 0 < e) (hlarge : 2000 ≤ L*e)
    (hL : 1 ≤ L) (hg : γ ≤ Real.exp (-L) / L^2)
    (hscale : L^2 * R ≤ (S : ℝ)) :
    16 * joint s u w (4*S) x z ≤ joint s u w S x z := by
  have hl : 0 < L := by linarith
  have hlow := sum_le_sum (s := window S) (fun k hk => cut_bound he.le cx cz hc
    (show level S k ≤ 4*S by
      have := mem_range.mp hk
      unfold level
      omega))
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hlow
  have hub := avg_info hi hu hw hx hz hxu hzw hy hR ho hL hg hscale
  have htot := hlow.trans (mul_le_mul_of_nonneg_left hub (show (0:ℝ) ≤ 3 by norm_num))
  rw [mul_left_comm (3:ℝ)] at htot
  have hfin := le_of_mul_le_mul_left htot (wind_pos S)
  rw [← mul_div_assoc] at hfin
  have hfin' := (le_div_iff₀ hl).mp hfin
  linarith only [hfin',mul_le_mul_of_nonneg_right hlarge (joint_nonneg s u w (4*S) x z),
    joint_nonneg s u w (4*S) x z]

def excess (s : Finset Ω) (S : ℕ) (x z : Ω → ℤ) : ℝ :=
  ∑ i ∈ s, (((x i).natAbs - S : ℕ) + ((z i).natAbs - S : ℕ) : ℝ)

set_option maxHeartbeats 4000000 in
lemma one_step (S : ℕ) (x : Ω → ℤ) (i : Ω) :
    (((x i).natAbs - S : ℕ) : ℝ) ≤
      (3:ℝ)*S * bit (outside S x) i + (((x i).natAbs - 4*S : ℕ) : ℝ) := by
  by_cases h : outside S x i
  · rw [bit_true h,mul_one]
    exact_mod_cast (show (x i).natAbs - S ≤ 3*S + ((x i).natAbs - 4*S) by omega)
  · have hh : (x i).natAbs ≤ S := le_of_not_gt h
    rw [Nat.sub_eq_zero_of_le hh,Nat.cast_zero]
    have := bit_nonneg (outside S x) i
    positivity

set_option maxHeartbeats 4000000 in
lemma step_excess (s : Finset Ω) (u : Ω → B) (w : Ω → C) (S : ℕ) (x z : Ω → ℤ) :
    excess s S x z ≤ 3 * S * joint s u w S x z + excess s (4*S) x z := by
  unfold excess joint cost
  rw [← sum_add_distrib,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_left
    (add_le_add (bit_le_fee hi u (outside S x)) (bit_le_fee hi w (outside S z)))
    (by positivity : 0 ≤ (3:ℝ)*S)
  linarith only [h,one_step S x i,one_step S z i]

set_option maxHeartbeats 4000000 in
lemma excess_zero {T : ℕ} (hb : ∀ i ∈ s, (x i).natAbs ≤ T ∧ (z i).natAbs ≤ T)
    (h : T ≤ S) : excess s S x z = 0 := by
  unfold excess
  apply sum_eq_zero
  intro i hi
  simp only [Nat.sub_eq_zero_of_le ((hb i hi).1.trans h),
    Nat.sub_eq_zero_of_le ((hb i hi).2.trans h),Nat.cast_zero,add_zero]

set_option maxHeartbeats 4000000 in
lemma cutoff (s : Finset Ω) (x z : Ω → ℤ) :
    ∃ T : ℕ, ∀ i ∈ s, (x i).natAbs ≤ T ∧ (z i).natAbs ≤ T := by
  refine ⟨s.sup (fun i => max (x i).natAbs (z i).natAbs), ?_⟩
  intro i hi
  exact max_le_iff.mp (le_sup (f := fun i => max (x i).natAbs (z i).natAbs) hi)

set_option maxHeartbeats 4000000 in
lemma decay_excess {a : ℕ}
    (hc : ∀ S : ℕ, a ≤ S → 16 * joint s u w (4*S) x z ≤ joint s u w S x z)
    (ha : 0 < a) :
    excess s a x z ≤ 6 * a * joint s u w a x z := by
  obtain ⟨T,hT⟩ := cutoff s x z
  suffices hh : ∀ k S : ℕ, a ≤ S → T ≤ S+k →
        excess s S x z ≤ 6 * S * joint s u w S x z from
    hh T a le_rfl (by omega)
  intro k
  induction k with
  | zero =>
    intro S _ h
    rw [excess_zero hT (by omega)]
    exact mul_nonneg (by positivity) (joint_nonneg ..)
  | succ k ih =>
    intro S hs ht
    apply (step_excess s u w S x z).trans
    have hb := ih (4*S) (by omega) (by omega)
    push_cast at hb
    have hd := mul_le_mul_of_nonneg_left (hc S hs) (Nat.cast_nonneg (α := ℝ) S)
    have he := mul_nonneg (Nat.cast_nonneg (α := ℝ) S) (joint_nonneg s u w S x z)
    linarith only [hb,hd,he]

set_option maxHeartbeats 4000000 in
lemma sum_simple (s : Finset Ω) (x z : Ω → ℤ) (S : ℕ) :
    (∑ i ∈ s, ((x i).natAbs + (z i).natAbs : ℝ)) ≤
    2 * S * s.card + excess s S x z := by
  have hm : (2:ℝ) * S * s.card = ∑ _i ∈ s, (2:ℝ)*S := by
    rw [sum_const, nsmul_eq_mul,mul_comm]
  unfold excess
  rw [hm, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  exact_mod_cast (show (x i).natAbs + (z i).natAbs ≤
    2*S + ((x i).natAbs-S + ((z i).natAbs-S)) by omega)

set_option maxHeartbeats 4000000 in
lemma decay_moment {a : ℕ}
    (hc : ∀ S : ℕ, a ≤ S → 16 * joint s u w (4*S) x z ≤ joint s u w S x z) :
    (∑ i ∈ s, ((x i).natAbs + (z i).natAbs : ℝ)) ≤ 14 * a * s.card := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have ht := hc 0 le_rfl
    rw [mul_zero] at ht
    have hm : mass s (outside 0 x) + mass s (outside 0 z) ≤ 0 :=
      (add_le_add (mass_le_cost s u _) (mass_le_cost s w _)).trans
        (show joint s u w 0 x z ≤ 0 by linarith)
    have hh : ∀ i ∈ s, (x i).natAbs = 0 ∧ (z i).natAbs = 0 := by
      intro i hi
      constructor
      · by_contra h
        exact (not_lt_of_ge hm) (add_pos_of_pos_of_nonneg
          (mass_pos hi (show outside 0 x i from Nat.pos_of_ne_zero h)) (mass_nonneg _ _))
      · by_contra h
        exact (not_lt_of_ge hm) (add_pos_of_nonneg_of_pos (mass_nonneg _ _)
          (mass_pos hi (show outside 0 z i from Nat.pos_of_ne_zero h)))
    simp only [Nat.cast_zero,mul_zero,zero_mul]
    exact le_of_eq (sum_eq_zero fun i hi => by simp [(hh i hi).1,(hh i hi).2])
  · have hj : joint s u w a x z ≤ (s.card : ℝ) + s.card := add_le_add (cost_le ..) (cost_le ..)
    exact (sum_simple s x z a).trans ((add_le_add le_rfl
      ((decay_excess hc ha).trans (mul_le_mul_of_nonneg_left hj (by positivity)))).trans_eq
        (by ring))

 
set_option maxHeartbeats 4000000 in
theorem moment_of_quantile {K : ℕ} (hi : Indep s X Z)
    (hu : det s X u) (hw : det s Z w) (hx : det s X x) (hz : det s Z z)
    (hxu : det s p u) (hzw : det s p w) (hy : det s p (fun i => x i + z i))
    (cx : centered s u x) (cz : centered s w z) (hc : Cuts s p u w x z e)
    (ho : mass s (outside R x) + mass s (outside R z) ≤ γ * s.card)
    (he : 0 < e) (hlarge : 2000 ≤ L*e)
    (hL : 1 ≤ L) (hg : γ ≤ Real.exp (-L) / L^2)
    (hK : L^2 ≤ K) :
    (∑ i ∈ s, ((x i).natAbs + (z i).natAbs : ℝ)) ≤ 14 * K * R * s.card := by
  rw [mul_assoc (14:ℝ),← Nat.cast_mul]
  apply decay_moment (u := u) (w := w)
  intro S hs
  have hk : (1 : ℝ) ≤ K := (one_le_pow₀ hL).trans hK
  have hr : R ≤ S := (le_mul_of_one_le_left (Nat.zero_le R)
    (by exact_mod_cast hk : 1 ≤ K)).trans hs
  have hscale : L^2 * R ≤ (S : ℝ) :=
    (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg R)).trans (by exact_mod_cast hs)
  exact contraction hi hu hw hx hz hxu hzw hy cx cz hc hr ho he hlarge hL hg hscale

end
end TailContraction
end

section
namespace TailPosterior
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
open TailCoding TailContraction

variable {u : Ω → B} {w : Ω → C} {x z : Ω → ℤ} {R S t : ℕ} {e γ τ δ : ℝ}

def joined (s : Finset Ω) (p : Ω → A) (g : Ω → Ω → ℝ) : ℝ :=
  ∑ a ∈ s.image p, (∑ i ∈ cell s p a, ∑ j ∈ cell s p a, g i j) / (cell s p a).card

set_option maxHeartbeats 4000000 in
lemma cell_pos {a : A} (ha : a ∈ s.image p) : (0 : ℝ) < (cell s p a).card := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact co_pos hi p

set_option maxHeartbeats 4000000 in
lemma joined_left (s : Finset Ω) (p : Ω → A) (f : Ω → ℝ) :
    joined s p (fun i _ => f i) = ∑ i ∈ s, f i := by
  unfold joined
  rw [← by_cells s p f]
  apply sum_congr rfl
  intro a ha
  simp only [sum_const,nsmul_eq_mul,← mul_sum]
  exact mul_div_cancel_left₀ _ (cell_pos ha).ne'

set_option maxHeartbeats 4000000 in
lemma joined_swap (s : Finset Ω) (p : Ω → A) (g : Ω → Ω → ℝ) :
    joined s p (fun i j => g j i) = joined s p g := by
  unfold joined
  apply sum_congr rfl
  intro a _
  rw [sum_comm]

set_option maxHeartbeats 4000000 in
lemma joined_right (s : Finset Ω) (p : Ω → A) (f : Ω → ℝ) :
    joined s p (fun _ j => f j) = ∑ i ∈ s, f i :=
  (joined_swap s p (fun i _ => f i)).trans (joined_left s p f)

set_option maxHeartbeats 4000000 in
lemma joined_const (s : Finset Ω) (p : Ω → A) (t : ℝ) :
    joined s p (fun _ _ => t) = s.card * t := by
  rw [joined_left s p (fun _ => t),sum_const,nsmul_eq_mul]

set_option maxHeartbeats 4000000 in
lemma joined_add (s : Finset Ω) (p : Ω → A) (f g : Ω → Ω → ℝ) :
    joined s p (fun i j => f i j + g i j) = joined s p f + joined s p g := by
  simp only [joined,sum_add_distrib,add_div]

set_option maxHeartbeats 4000000 in
lemma joined_mul (s : Finset Ω) (p : Ω → A) (f : Ω → Ω → ℝ) (c : ℝ) :
    joined s p (fun i j => c * f i j) = c * joined s p f := by
  simp only [joined,← mul_sum,mul_div_assoc]

set_option maxHeartbeats 4000000 in
lemma joined_mono {f g : Ω → Ω → ℝ} (h : ∀ i ∈ s, ∀ j ∈ s, p i = p j → f i j ≤ g i j) :
    joined s p f ≤ joined s p g := by
  apply sum_le_sum
  intro a ha
  apply div_le_div_of_nonneg_right _ (cell_pos ha).le
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  exact h i (cell_iff.mp hi).1 j (cell_iff.mp hj).1
    ((cell_iff.mp hi).2.trans (cell_iff.mp hj).2.symm)

set_option maxHeartbeats 4000000 in
lemma joined_sum {ι : Type} (s : Finset Ω) (p : Ω → A) (F : Finset ι)
    (f : ι → Ω → Ω → ℝ) :
    (∑ t ∈ F, joined s p (f t)) = joined s p (fun i j => ∑ t ∈ F, f t i j) := by
  unfold joined
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← sum_div, sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_comm

set_option maxHeartbeats 4000000 in
lemma joined_triangle (s : Finset Ω) (p : Ω → A) (z : Ω → ℤ) :
    joined s p (fun i j => (Int.natAbs (z i - z j) : ℝ)) ≤
      2 * ∑ i ∈ s, ((z i).natAbs : ℝ) := by
  calc
    _ ≤ joined s p (fun i j => ((z i).natAbs + (z j).natAbs : ℝ)) := by
      apply joined_mono
      intro i _ j _ _
      exact_mod_cast (show (z i - z j).natAbs ≤ (z i).natAbs + (z j).natAbs by omega)
    _ = _ := by
      rw [joined_add s p (fun i _ => ((z i).natAbs : ℝ)) (fun _ j => ((z j).natAbs : ℝ)),
        joined_left,joined_right,two_mul]

def different (y : Ω → Signs) (i j : Ω) : ℝ :=
  if y i = y j then 0 else 1

set_option maxHeartbeats 4000000 in
lemma one_guess (s : Finset Ω) (y : Ω → Signs) (j : Ω) (hδ : 0 < δ) :
    ent s y ≤ 9*δ*s.card + δ⁻¹ * ∑ i ∈ s, different y i j := by
  apply le_trans (prediction s y (y j) δ hδ.le (by intros; exact hδ))
  have hh : (Fintype.card Signs : ℝ) = 9 := by norm_num [Signs]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,hh,mul_comm _ (9*δ),mul_sum]
  refine add_le_add le_rfl ?_
  apply sum_le_sum
  intro i _
  unfold different
  split
  · simp
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hδ)
    rw [Real.log_inv] at h
    linarith

set_option maxHeartbeats 4000000 in
lemma all_guesses (s : Finset Ω) (y : Ω → Signs) (hs : 0 < (s.card : ℝ)) (hδ : 0 < δ) :
    ent s y ≤ 9*δ*s.card + δ⁻¹ * ((∑ i ∈ s, ∑ j ∈ s, different y i j) / s.card) := by
  have hh := sum_le_sum (s := s) (fun j _ => one_guess s y j hδ)
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_comm] at hh
  apply le_of_mul_le_mul_left _ hs
  apply hh.trans_eq
  field_simp

set_option maxHeartbeats 4000000 in
theorem information_from_disagreement (s : Finset Ω) (p : Ω → A) (y : Ω → Signs)
    (hδ : 0 < δ) :
    info s y p ≤ 9*δ*s.card + δ⁻¹ * joined s p (different y) := by
  rw [← cells_ent]
  apply le_trans (sum_le_sum fun a ha => all_guesses (cell s p a) y (cell_pos ha) hδ)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have ht : ∑ a ∈ s.image p, ((cell s p a).card : ℝ) = s.card := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using by_cells s p (fun _ => (1:ℝ))
  rw [ht]
  exact le_rfl

def wall (x y : ℤ) (t : ℕ) :=
  if min x y ≤ (t:ℤ) ∧ (t:ℤ) < max x y then (t:ℤ) else -(t:ℤ)-1

set_option maxHeartbeats 4000000 in
lemma at_wall {x y : ℤ} {t : ℕ} (h : signAt t x ≠ signAt t y) :
    min x y ≤ wall x y t ∧ wall x y t < max x y := by
  unfold signAt at h
  unfold wall
  split_ifs at * <;> omega

set_option maxHeartbeats 4000000 in
lemma filter_fact {b : Ω → Prop} (h : i ∈ s.filter b) : b i := (mem_filter.mp h).2

set_option maxHeartbeats 4000000 in
lemma count_one (R : ℕ) (x y : ℤ) :
    mass (range R) (fun t => signAt t x ≠ signAt t y) ≤ ((x-y).natAbs : ℝ) := by
  rw [mass_card]
  apply Nat.cast_le.mpr
  rw [← card_range (x-y).natAbs]
  apply card_le_card_of_injOn (fun t => (wall x y t - min x y).toNat)
  · intro t ht
    have hh := at_wall (filter_fact (b := fun t => signAt t x ≠ signAt t y) (s := range R) (i := t) ht)
    apply mem_range.mpr
    dsimp only
    omega
  · intro t ht k hk he
    have h1 := at_wall (filter_fact (b := fun t => signAt t x ≠ signAt t y) (s := range R) (i := t) ht)
    have h2 := at_wall (filter_fact (b := fun t => signAt t x ≠ signAt t y) (s := range R) (i := k) hk)
    dsimp only at he
    have : wall x y t = wall x y k := by omega
    unfold wall at this
    split_ifs at this <;> omega

def compareAt (x z : Ω → ℤ) (t : ℕ) := pair (trit t x) (trit t z)

set_option maxHeartbeats 4000000 in
lemma count_both (R : ℕ) (x z : Ω → ℤ) (i j : Ω) :
    (∑ t ∈ range R, different (compareAt x z t) i j) ≤
      ((x i - x j).natAbs + (z i - z j).natAbs : ℝ) := by
  apply le_trans _ (add_le_add (count_one R (x i) (x j)) (count_one R (z i) (z j)))
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro t _
  simp only [different,compareAt,pair,trit,Prod.mk.injEq,bit,weight]
  split_ifs <;> norm_num1
  all_goals tauto

def apart (R : ℕ) (τ : ℝ) (z : Ω → ℤ) (i j : Ω) : ℝ :=
  if τ * R ≤ ((z i - z j).natAbs : ℝ) then 1 else 0

set_option maxHeartbeats 4000000 in
lemma pair_count (R : ℕ) (hτ : 0 ≤ τ) (hy : x i + z i = x j + z j) :
    (∑ t ∈ range R, different (compareAt x z t) i j) ≤
      2 * τ * R + R * apart R τ z i j := by
  unfold apart
  split
  · rw [mul_one]
    apply le_add_of_nonneg_of_le (by positivity)
    calc
      _ ≤ ∑ _t ∈ range R, (1 : ℝ) := by
        apply sum_le_sum
        intro _ _
        unfold different
        split <;> norm_num
      _ = _ := by simp
  · rename_i hn
    rw [mul_zero, add_zero]
    apply (count_both R x z i j).trans
    rw [show (x i-x j).natAbs = (z i-z j).natAbs by omega]
    linarith

set_option maxHeartbeats 4000000 in
lemma disagreement_sum (R : ℕ) (hτ : 0 ≤ τ) (hy : det s p (fun i => x i + z i)) :
    (∑ t ∈ range R, joined s p (different (compareAt x z t))) ≤
    s.card * (2 * τ * R) + R * joined s p (apart R τ z) := by
  rw [joined_sum s p (range R) (fun t => different (compareAt x z t))]
  apply le_trans (joined_mono (g := fun i j => 2*τ*R + R * apart R τ z i j)
    (fun i hi j hj e => pair_count R hτ (hy i hi j hj e)))
  rw [joined_add s p (fun _ _ => 2*τ*R) (fun i j => (R:ℝ) * apart R τ z i j),
      joined_const,joined_mul]

set_option maxHeartbeats 4000000 in
theorem separation (hR : 0 < R) (hδ : 0 < δ) (he : 0 < e) (hdef : 100 * δ ≤ e*γ)
    (hγ : ∀ t < R, γ * s.card < mass s (outside t x) + mass s (outside t z))
    (hy : det s p (fun i => x i + z i)) (cx : centered s u x) (cz : centered s w z)
    (hc : Cuts s p u w x z e) :
    δ^2 * s.card ≤ joined s p (apart R (δ^2) z) := by
  have step : ∀ t ∈ range R, e * (γ * s.card) ≤
      3 * (9 * δ * s.card + δ⁻¹ * joined s p (different (compareAt x z t))) := by
    intro t ht
    have hlow : γ * s.card ≤ joint s u w t x z :=
      (hγ t (mem_range.mp ht)).le.trans (add_le_add (mass_le_cost ..) (mass_le_cost ..))
    exact (mul_le_mul_of_nonneg_left hlow he.le).trans
      ((cut_bound he.le cx cz hc le_rfl).trans (mul_le_mul_of_nonneg_left
        (information_from_disagreement s p (compareAt x z t) hδ) (by norm_num)))
  have hab := sum_le_sum step
  rw [sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib,
    sum_const,nsmul_eq_mul,card_range,← mul_sum] at hab
  have hd := disagreement_sum R (sq_nonneg δ) hy
  by_contra! hb
  have hu := hd.trans_lt (add_lt_add_right
    (mul_lt_mul_of_pos_left hb (Nat.cast_pos.mpr hR)) _)
  have he' := mul_le_mul_of_nonneg_right hdef
    (Nat.cast_nonneg (α := ℝ) s.card)
  have htot := hab.trans_lt (mul_lt_mul_of_pos_left (add_lt_add_right
    (mul_lt_mul_of_pos_left hu (inv_pos.mpr hδ)) _) (by norm_num : (0:ℝ)<3))
  field_simp at htot
  linarith only [he',htot,show (0:ℝ) ≤ δ * s.card by positivity]

set_option maxHeartbeats 4000000 in
lemma quantile (hg : 0 ≤ γ) (s : Finset Ω) (x z : Ω → ℤ) :
    ∃ R : ℕ, mass s (outside R x) + mass s (outside R z) ≤ γ * s.card ∧
      ∀ t < R, γ * s.card < mass s (outside t x) + mass s (outside t z) := by
  have h : ∃ R : ℕ, mass s (outside R x) + mass s (outside R z) ≤ γ * s.card := by
    obtain ⟨T,hT⟩ := cutoff s x z
    refine ⟨T,le_trans (le_of_eq ?_) (show (0:ℝ) ≤ γ * s.card by positivity)⟩
    unfold mass
    rw [← sum_add_distrib]
    apply sum_eq_zero
    intro i hi
    rw [bit_false (show ¬outside T x i from not_lt.mpr (hT i hi).1),
        bit_false (show ¬outside T z i from not_lt.mpr (hT i hi).2),add_zero]
  exact ⟨Nat.find h,Nat.find_spec h,fun _ ht => not_le.mp (Nat.find_min h ht)⟩

def distance (z : Ω → ℤ) (i j : Ω) : ℝ := (z i - z j).natAbs

set_option maxHeartbeats 4000000 in
lemma pointwise_bound (s : Finset Ω) (p : Ω → A) (z : Ω → ℤ) (hi : i ∈ s) (hj : j ∈ s)
    (he : p i = p j) :
    distance z i j / co s p i ≤ joined s p (distance z) := by
  let g := distance z
  have h0 : ∀ i j, 0 ≤ g i j := fun _ _ => Nat.cast_nonneg _
  have hpos : ∀ a, 0 ≤ ∑ i ∈ cell s p a, ∑ j ∈ cell s p a, g i j :=
    fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => h0 _ _
  have h2 : ∀ k ∈ cell s p (p i), 0 ≤ ∑ j ∈ cell s p (p i), g k j :=
    fun _ _ => sum_nonneg fun _ _ => h0 _ _
  have h3 := single_le_sum h2 (show i ∈ cell s p (p i) from cell_iff.mpr ⟨hi,rfl⟩)
  have h4 := single_le_sum (s := cell s p (p i)) (f := g i)
    (fun _ _ => h0 _ _) (cell_iff.mpr ⟨hj,he.symm⟩)
  apply le_trans (div_le_div_of_nonneg_right (h4.trans h3) (co_pos hi p).le)
  unfold joined
  exact single_le_sum (fun a _ => div_nonneg (hpos a) (Nat.cast_nonneg (cell s p a).card))
    (mem_image_of_mem p hi)

set_option maxHeartbeats 4000000 in
lemma zero_radius (s : Finset Ω) (p : Ω → A) (z : Ω → ℤ) (D : ℝ)
    (h : joined s p (distance z) ≤ D * R)
    (hi : i ∈ s) (hj : j ∈ s) (he : p i = p j) (hr : R = 0) : z i = z j := by
  rw [hr, Nat.cast_zero, mul_zero] at h
  have v := (pointwise_bound s p z hi hj he).trans h
  by_contra hn
  have hp : 0 < (z i - z j).natAbs := by omega
  exact not_lt.mpr v (div_pos (Nat.cast_pos.mpr hp) (co_pos hi p))

structure Variation (s : Finset Ω) (p : Ω → A) (z : Ω → ℤ) (D τ : ℝ) (R : ℕ) : Prop where
  avg : joined s p (distance z) ≤ D * R * s.card
  spread : 0 < R → τ * s.card ≤ joined s p (apart R τ z)
  exactZero : R = 0 → det s p z

set_option maxHeartbeats 4000000 in
lemma transport {z' : Ω → ℤ} {D : ℝ} (v : Variation s p z D τ R)
    (h : ∀ i ∈ s, ∀ j ∈ s, p i = p j → z' i - z' j = z i - z j) :
    Variation s p z' D τ R := by
  constructor
  · apply le_trans _ v.avg
    apply joined_mono
    intro i hi j hj e
    simp only [distance,h i hi j hj e,le_refl]
  · intro hr
    apply le_trans (v.spread hr)
    apply joined_mono
    intro i hi j hj e
    unfold apart
    rw [h i hi j hj e]
  · intro hr i hi j hj e
    exact sub_eq_zero.mp ((h i hi j hj e).trans (sub_eq_zero.mpr (v.exactZero hr i hi j hj e)))

set_option maxHeartbeats 4000000 in
theorem at_quantile {D E : Type} {X : Ω → D} {Z : Ω → E} {L : ℝ} {K : ℕ}
    (hi : Indep s X Z)
    (hu : det s X u) (hw : det s Z w) (hx : det s X x) (hz : det s Z z)
    (hxu : det s p u) (hzw : det s p w) (hy : det s p (fun i => x i + z i))
    (cx : centered s u x) (cz : centered s w z) (hc : Cuts s p u w x z e)
    (he : 0 < e) (hlarge : 2000 ≤ L*e) (hL : 1 ≤ L)
    (hγ : 0 < γ) (hg : γ ≤ Real.exp (-L) / L^2) (hK : L^2 ≤ K)
    (hδ : 0 < δ) (hd : 100 * δ ≤ e*γ) :
    ∃ R : ℕ, Variation s p z (28*K) (δ^2) R := by
  obtain ⟨r,hr,hr'⟩ := quantile hγ.le s x z
  have hm := moment_of_quantile hi hu hw hx hz hxu hzw hy cx cz hc hr he hlarge hL hg hK
  have hsum : ∑ i ∈ s, ((z i).natAbs : ℝ) ≤ 14 * K * r * s.card := by
    apply le_trans _ hm
    apply sum_le_sum
    intro i _
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hv : joined s p (distance z) ≤ 28*K*r*s.card :=
    (joined_triangle s p z).trans ((mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ)≤2)).trans_eq
      (by ring))
  refine ⟨r,hv,fun h => separation h hδ he hd hr' hy cx cz hc, ?_⟩
  intro hn i h1 j h2 e
  rw [mul_right_comm _ (r:ℝ)] at hv
  exact zero_radius _ _ _ _ hv h1 h2 e hn

end
end TailPosterior
end

section
namespace SeparateHistories
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
open TailCoding TailContraction TailPosterior

variable {D E : Type} {X : Ω → D} {Z : Ω → E} {x z : Ω → ℤ}
variable {u : Ω → B} {w : Ω → C} {e δ γ : ℝ} {R : ℕ}

set_option maxHeartbeats 4000000 in
lemma median (s : Finset Ω) (x : Ω → ℤ) :
    ∃ m : ℤ, 2 * (s.filter fun i => m < x i).card ≤ s.card ∧
      2 * (s.filter fun i => x i < m).card ≤ s.card := by
  rcases eq_empty_or_nonempty s with rfl | hs
  · exact ⟨0,by simp⟩
  let lo := fun a => s.filter fun i => x i ≤ a
  let high := s.filter fun j => s.card ≤ 2 * (lo (x j)).card
  obtain ⟨i,hi,hmax⟩ := exists_max_image s x hs
  have hmax' : lo (x i) = s := filter_true_of_mem (fun j hj => hmax j hj)
  have hh : high.Nonempty := ⟨i,mem_filter.mpr ⟨hi,by rw [hmax']; omega⟩⟩
  obtain ⟨k,hk,hmin⟩ := exists_min_image high x hh
  refine ⟨x k,?_,?_⟩
  · have h := (mem_filter.mp hk).2
    have hsum := card_filter_add_card_filter_not (s := s) (fun i => x i ≤ x k)
    simp only [not_le] at hsum
    unfold lo at h
    omega
  · let T := s.filter fun j => x j < x k
    rcases eq_empty_or_nonempty T with ht | ht
    · rw [show s.filter (fun j => x j < x k) = ∅ from ht]
      simp
    obtain ⟨i,hi,hmax⟩ := exists_max_image T x ht
    have hs' : T ⊆ lo (x i) :=
      fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1,hmax j hj⟩
    change 2 * T.card ≤ s.card
    by_contra! h
    have he := (mem_filter.mp hi).2
    have hh' : i ∈ high := mem_filter.mpr ⟨(mem_filter.mp hi).1,by
      have := card_le_card hs'; omega⟩
    exact (not_lt.mpr (hmin i hh')) he

set_option maxHeartbeats 4000000 in
lemma mass_of_decision (s : Finset Ω) (b : Ω → Prop) [DecidablePred b] :
    mass s b = ((s.filter b).card : ℝ) := by
  rw [mass_card]
  have h : @filter Ω b (fun i => Classical.propDecidable (b i)) s =
      @filter Ω b inferInstance s := by congr
  rw [h]

set_option maxHeartbeats 4000000 in
lemma center (s : Finset Ω) (u : Ω → B) (x : Ω → ℤ) :
    ∃ m : B → ℤ, centered s u (fun i => x i - m (u i)) := by
  choose m hm using fun a => median (cell s u a) x
  refine ⟨m,?_⟩
  intro i hi
  have h1 := (hm (u i)).1
  have h2 := (hm (u i)).2
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_left
      (mass_mono (s := blocks s u i) (c := fun j => m (u i) < x j)
        (fun j hj he => by
          change 0 < x j - m (u j) at he
          rw [(cell_iff.mp hj).2] at he
          omega)) (by norm_num : (0:ℝ) ≤ 2))
    rw [mass_of_decision]
    unfold blocks co
    exact_mod_cast h1
  · apply le_trans (mul_le_mul_of_nonneg_left
      (mass_mono (s := blocks s u i) (c := fun j => x j < m (u i))
        (fun j hj he => by
          change x j - m (u j) < 0 at he
          rw [(cell_iff.mp hj).2] at he
          omega)) (by norm_num : (0:ℝ) ≤ 2))
    rw [mass_of_decision]
    unfold blocks co
    exact_mod_cast h2

 
structure Parameters (e : ℝ) where
  L : ℝ
  K : ℕ
  γ : ℝ
  δ : ℝ
  epos : 0 < e
  large : 2000 ≤ L * e
  Lge : 1 ≤ L
  rare : 0 < γ
  upper : γ ≤ Real.exp (-L) / L^2
  cap : L^2 ≤ K
  pos : 0 < δ
  small : 100*δ ≤ e*γ
  short : δ^2 < 1/4

def constants (he : 0 < e) : Parameters e := by
  let L := max 1 (2000/e)
  let γ := Real.exp (-L) / L^2
  let δ := min (e*γ/100) (1/4)
  have hL : 1 ≤ L := le_max_left _ _
  have hp : 0 < L := by linarith
  have hg : 0 < γ := by unfold γ; positivity
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨L,⌈L^2⌉₊,γ,δ,he,?_,hL,hg,le_rfl,Nat.le_ceil _,hd,?_,?_⟩
  · exact (div_le_iff₀ he).mp (le_max_right _ _)
  · have : δ ≤ e*γ/100 := min_le_left _ _
    linarith
  · have : δ ≤ 1/4 := min_le_right _ _
    nlinarith

def bound (c : Parameters e) : ℝ := 28 * c.K
def tolerance (c : Parameters e) : ℝ := c.δ^2

set_option maxHeartbeats 4000000 in
lemma bound_ge_one (c : Parameters e) : 1 ≤ bound c := by
  have h : (1 : ℝ) ≤ c.K := (one_le_pow₀ c.Lge).trans c.cap
  unfold bound
  linarith

set_option maxHeartbeats 4000000 in
lemma tolerance_range (c : Parameters e) : 0 < tolerance c ∧ tolerance c < 1/4 :=
  ⟨pow_pos c.pos _,c.short⟩

def CutAll (s : Finset Ω) (p : Ω → A) (X : Ω → D) (Z : Ω → E)
    (u : Ω → B) (w : Ω → C) (e : ℝ) :=
  ∀ (f g : Ω → Fin 3), det s X f → det s Z g →
    e * (info s f u + info s g w) ≤ info s (pair f g) p

set_option maxHeartbeats 4000000 in
lemma cuts_apply (hc : CutAll s p X Z u w e) (hx : det s X x) (hz : det s Z z) :
    Cuts s p u w x z e := by
  intro t
  exact hc _ _ (fun _ hi _ hj h => congrArg (signAt t) (hx _ hi _ hj h))
    (fun _ hi _ hj h => congrArg (signAt t) (hz _ hi _ hj h))

set_option maxHeartbeats 4000000 in
theorem all_scales (c : Parameters e) (hi : Indep s X Z)
    (hu : det s X u) (hw : det s Z w)
    (hxu : det s p u) (hzw : det s p w) (hc : CutAll s p X Z u w e)
    (hx : det s X x) (hz : det s Z z) (hy : det s p (fun i => x i + z i)) :
    ∃ R : ℕ, Variation s p z (bound c) (tolerance c) R := by
  obtain ⟨m,hm⟩ := center s u x
  obtain ⟨n,hn⟩ := center s w z
  let U := fun i => x i - m (u i)
  let V := fun i => z i - n (w i)
  have hU : det s X U := by
    intro i hi j hj h
    unfold U
    rw [hx i hi j hj h,hu i hi j hj h]
  have hV : det s Z V := by
    intro i hi j hj h
    unfold V
    rw [hz i hi j hj h,hw i hi j hj h]
  have hY : det s p (fun i => U i + V i) := by
    intro i hi j hj h
    have hsum : x i + z i = x j + z j := hy i hi j hj h
    change U i + V i = U j + V j
    unfold U V
    rw [hxu i hi j hj h,hzw i hi j hj h]
    omega
  obtain ⟨R,hR⟩ := at_quantile hi hu hw hU hV hxu hzw hY hm hn
    (cuts_apply hc hU hV) c.epos c.large c.Lge c.rare c.upper c.cap c.pos c.small
  refine ⟨R,transport hR ?_⟩
  intro i hi j hj h
  unfold V
  rw [hzw i hi j hj h]
  omega

 
set_option maxHeartbeats 4000000 in
theorem refine_simultaneously [Fintype Ω] (c : Parameters e)
    (hi : Indep s X Z) (hinj : det s (pair p Z) id)
    {b : ℝ} (hb : 0 ≤ b) :
    ∃ u w : Ω → Finset Ω, det s X u ∧ det s Z w ∧
    let P := publicLabel s b p u w
    det s P (pair p (pair u w)) ∧
    (∀ i ∈ s, co s P i = 1 ∨ b ≤ Real.log (co s P i)) ∧
    info s Z p - s.card*b - e*(ent s X + ent s Z) ≤ info s Z P ∧
    ∀ x z : Ω → ℤ, det s X x → det s Z z → det s p (fun i => x i + z i) →
      ∃ R : ℕ, Variation s P z (bound c) (tolerance c) R := by
  obtain ⟨u,w,hu,hw,hP,hsize,hcost,hc⟩ :=
    separate_histories s p X Z hinj hb c.epos.le
  refine ⟨u,w,hu,hw,hP,hsize,hcost,?_⟩
  intro x z hx hz hy
  exact all_scales c hi hu hw (hP.trans (second_det.trans first_det))
    (hP.trans (second_det.trans second_det))
    (fun f g hf hg => hc f g hf hg) hx hz (hP.trans (first_det.trans hy))

abbrev Refined (Ω A : Type) := (A × Finset Ω × Finset Ω) × Option Ω

section Products
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

set_option maxHeartbeats 4000000 in
lemma independent_inputs (a : I → D) (c : J → E) :
    Indep (univ : Finset ((I × J) × K)) (fun i => a i.1.1) (fun i => c i.1.2) := by
  intro f g hf hg
  rcases isEmpty_or_nonempty I with hI|hI
  · simp
  rcases isEmpty_or_nonempty J with hJ|hJ
  · simp
  rcases isEmpty_or_nonempty K with hK|hK
  · simp
  let A := fun i => f ((i, hJ.some), hK.some)
  let B := fun j => g ((hI.some, j), hK.some)
  have he : f = (fun v : (I × J) × K => A v.1.1) :=
    funext fun v => hf v (mem_univ _) _ (mem_univ _) rfl
  have hk : g = (fun v : (I × J) × K => B v.1.2) :=
    funext fun v => hg v (mem_univ _) _ (mem_univ _) rfl
  rw [he,hk]
  simp only [Fintype.sum_prod_type, card_univ, Fintype.card_prod, Nat.cast_mul,
    sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
  ring

variable {F : Type} [Field F]

 
set_option maxHeartbeats 4000000 in
theorem product_scale (param : Parameters e) (a : I → F) (c : J → F)
    (p : ((I × J) × K) → A)
    (hinj : det univ (pair p (fun v => c v.1.2)) id)
    (ht : det univ p (fun v => a v.1.1 * c v.1.2))
    {b : ℝ} (hb : 0 ≤ b) :
    ∃ P : ((I × J) × K) → Refined ((I × J) × K) A,
    det univ P p ∧
    (∀ i, co univ P i = 1 ∨ b ≤ Real.log (co univ P i)) ∧
    info univ (fun v => c v.1.2) p - (Fintype.card ((I × J) × K) : ℝ) * b -
      e * (ent (univ : Finset ((I × J) × K)) (fun v => a v.1.1) +
        ent (univ : Finset ((I × J) × K)) (fun v => c v.1.2)) ≤
      info univ (fun v => c v.1.2) P ∧
    ∀ μ : F → ℤ, (∀ i j, μ (a i * c j) = μ (a i) + μ (c j)) →
      ∃ R : ℕ, Variation univ P (fun v => μ (c v.1.2)) (bound param) (tolerance param) R := by
  obtain ⟨u,w,_,_,hP,hsize,hcost,hv⟩ :=
    refine_simultaneously param (independent_inputs (K := K) a c) hinj hb
  let Q := publicLabel univ b p u w
  refine ⟨Q,hP.trans first_det,fun i => hsize i (mem_univ _),?_,?_⟩
  · simpa only [card_univ] using hcost
  · intro μ hμ
    have hy : det univ p (fun v => μ (a v.1.1) + μ (c v.1.2)) := by
      intro i hi j hj h
      show μ (a i.1.1) + μ (c i.1.2) = μ (a j.1.1) + μ (c j.1.2)
      rw [← hμ,← hμ]
      exact congrArg μ (ht i hi j hj h)
    obtain ⟨R,hr⟩ := hv (fun v => μ (a v.1.1)) (fun v => μ (c v.1.2))
      (fun i hi j hj h => congrArg μ h) (fun i hi j hj h => congrArg μ h) hy
    exact ⟨R,hr⟩

end Products

end
end SeparateHistories
end
