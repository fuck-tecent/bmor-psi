import Conjectures.Cuts.Refute5be6ac18a249c484d791ea11.Part2


noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace GreenNeg.Pair

/- If no frequency is detected, the nonnegative sum is small by the
comparison estimate. On the other hand, the core contributes a fixed fraction
of the volume at the preceding scale. These estimates contradict each other. -/

lemma choose_eps {γ : ℝ} (hg : 0 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ε^2 ≤ γ ∧ ε^4 < γ ∧
      2*(2*ε^4 + 32*ε) < (γ - ε^2)^16 := by
  let ε := min (min (1/2 : ℝ) (γ/2)) ((γ/2)^16 / 200)
  have he : 0 < ε := by unfold ε; positivity
  have h1 : ε ≤ 1/2 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : ε ≤ γ/2 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : ε ≤ (γ/2)^16 / 200 := min_le_right _ _
  have hs : ε^2 ≤ ε := by nlinarith
  have ht : ε^4 ≤ ε := by nlinarith [pow_le_pow_left₀ (sq_nonneg _) hs 2]
  refine ⟨ε, he, by linarith, by linarith, ?_⟩
  exact lt_of_lt_of_le (show 2*(2*ε^4 + 32*ε) < (γ/2)^16 by linarith)
    (pow_le_pow_left₀ (by positivity) (by linarith) _)

section Detect
variable {m : ℕ} [NeZero m] {a : Fin 4 → ZMod m} {c : ZMod m}
variable {core support : ZMod m → Prop}

def uVol (a : Fin 4 → ZMod m) (c : ZMod m) (K : ZMod m → ℝ) (F : ZMod m → ℂ) : ℝ :=
  ∑ t, ∏ j, upper K (shiftF F (a j*t)) (shiftF F ((a j-c)*t)) ^ 4

def gap (F : ZMod m → ℂ) (z z' : ZMod m) : ℝ :=
  ∑ v, ‖shiftF F z v - shiftF F z' v‖ ^ 2

def NoDetection (a : Fin 4 → ZMod m) (c : ZMod m) (support : ZMod m → Prop)
    (F : ZMod m → ℂ) (ε : ℝ) : Prop :=
    ∀ t, (∀ j, ε^4 < Piece (shiftF F (a j*t)) support ∧
                 ε^4 < Piece (shiftF F ((a j-c)*t)) support) →
      ∀ j, gap F (a j*t) ((a j-c)*t) ≤ ε^4

lemma uVol_lower (k : Kernel a c core support) {F : ZMod m → ℂ}
    (hf : (∑ v, ‖F v‖^2) ≤ 1) {γ ε : ℝ}
    (hγ : γ ≤ Piece F core) (he : ε^2 ≤ γ) (hel : ε^4 < γ)
    (hnd : NoDetection a c support F ε) :
    (γ - ε^2)^16 * volume a c k.K₀ ≤ uVol a c k.K F := by
  rw [volume, Finset.mul_sum, uVol]
  refine Finset.sum_le_sum fun t _ => ?_
  let B (j : Fin 4) := k.K₀ (a j*t)^2 * k.K₀ ((a j-c)*t)^2
  by_cases hz : (∏ j, B j) = 0
  · change (γ - ε^2)^16 * (∏ j, B j) ≤ _
    rw [hz, mul_zero]
    exact Finset.prod_nonneg (fun _ _ => pow_nonneg (upper_nonneg k.hK _ _) 4)
  have hD := hnd t (fun j => by
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hz j (mem_univ _))
    refine ⟨(hel.trans_le hγ).trans_le (k.mass_le F ?_),
            (hel.trans_le hγ).trans_le (k.mass_le F ?_)⟩
    · exact fun h => hx (by simp [h])
    · exact fun h => hy (by simp [h]))
  calc
    _ = ∏ j, (γ - ε^2)^4 * B j := by
      rw [Finset.prod_mul_distrib (g:=B), Finset.prod_const, card_univ, Fintype.card_fin, ← pow_mul]
    _ ≤ _ := Finset.prod_le_prod₀
        (fun j _ => mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
        (fun j _ => k.shift_lower_four F hf hγ he (hD j))

lemma uVol_upper (k : Kernel a c core support) {F : ZMod m → ℂ}
    (hf : (∑ v, ‖F v‖^2) ≤ 1) {ε : ℝ} (he : 0 ≤ ε)
    (hnd : NoDetection a c support F ε)
    (hz : (∑ t, ∏ j, corr k.K (shiftF F (a j*t)) (shiftF F ((a j-c)*t))^4) = 0) :
    uVol a c k.K F ≤ (2*ε^4+32*ε) * volume a c k.K := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (weightedVolume_le k.gram a c F hf) (by positivity))
  let U (t : ZMod m) := ∏ j, upper k.K (shiftF F (a j*t)) (shiftF F ((a j-c)*t))^4
  let A (t : ZMod m) := ∏ j, corr k.K (shiftF F (a j*t)) (shiftF F ((a j-c)*t))^4
  have h0 : 0 ≤ ∑ t, U t :=
    Finset.sum_nonneg fun t _ => Finset.prod_nonneg fun j _ =>
      pow_nonneg (upper_nonneg k.hK _ _) 4
  have heq : uVol a c k.K F = ‖∑ t, (A t - (U t : ℂ))‖ := by
    change (∑ t, A t) = 0 at hz
    rw [Finset.sum_sub_distrib, hz, zero_sub, norm_neg, ← Complex.ofReal_sum,
        Complex.norm_of_nonneg h0]
    rfl
  rw [heq, weightedVolume, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  apply prod_comparison k.hK (univ.filter support) (fun i hi => by
    exact by_contra fun hne => hi (mem_filter.mpr ⟨mem_univ _, k.hs i hne⟩))
    (fun j => shiftF F (a j*t)) (fun j => shiftF F ((a j-c)*t))
    (fun j => shift_one hf _) (fun j => shift_one hf _) he
  intro hall
  apply hnd t
  simpa only [piece_mass] using hall

lemma detect (k : Kernel a c core support) (E : ZMod m → Prop) (w : ZMod m → ℝ)
    (havoid : Avoid a c E) (hw : 0 < SqTotal w) {γ ε : ℝ}
    (he : 0 < ε) (he₂ : ε^2 ≤ γ) (he₄ : ε^4 < γ)
    (hsmall : 2*(2*ε^4 + 32*ε) < (γ - ε^2)^16)
    (hγ : γ ≤ Piece (FT (Normal w E)) core) :
    ∃ t, ε^4 < Energy w (c*t) ∧
      ∀ j, ε^4 < Piece (shiftF (FT (Normal w E)) (a j*t)) support ∧
           ε^4 < Piece (shiftF (FT (Normal w E)) ((a j-c)*t)) support := by
  by_contra! hcontra
  have hno : NoDetection a c support (FT (Normal w E)) ε := by
    intro t hall j
    have hle : Energy w (c*t) ≤ ε^4 := by
      by_contra! hx
      obtain ⟨i,hi⟩ := hcontra t hx
      exact (not_lt_of_ge (hi (hall i).1)) (hall i).2
    refine (FT_diff_normal_le w E hw (a j*t) ((a j-c)*t)).trans ?_
    rw [show a j*t - (a j-c)*t = c*t by ring]
    exact hle
  have hf := FT_sq_normal_le w E hw
  have hlo := uVol_lower k hf hγ he₂ he₄ hno
  have hup := uVol_upper k hf he.le hno (avoid_sum_zero k.K a c E w havoid)
  have hkpos : 0 < volume a c k.K₀ := by linarith [k.pos,k.ratio]
  have ht := mul_le_mul_of_nonneg_left k.ratio
    (show 0 ≤ 2*ε^4+32*ε by positivity)
  apply not_lt_of_ge (hlo.trans (hup.trans ht))
  rw [← mul_assoc, mul_comm _ (2:ℝ)]
  exact mul_lt_mul_of_pos_right hsmall hkpos

end Detect
end GreenNeg.Pair

namespace GreenNeg
open Pair
theorem pairedDetection : PairedDetection := by
  intro γ hγ
  obtain ⟨ε,he,he₂,he₄,hsmall⟩ := choose_eps hγ
  refine ⟨ε^4, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (8:ℕ)] with L hL
  intro q N m hm hmq hq hN a c ha hg n hn u E w hav hw hf
  obtain ⟨k⟩ := kernel_exists hL hmq hq hN c ha hg hn u
  obtain ⟨t,ht,hj⟩ := detect k E w hav hw he he₂ he₄ hsmall hf
  exact ⟨t,ht, fun j => (hj j).1, (hj 0).2⟩

end GreenNeg
end

/- ## 5. Choosing one probability vector

For each probability vector p, at least one frequency s is detected. This
condition is open in p, as all the threshold inequalities are strict.
We need a p for which every s with p(s) > 0 is detected at that very p.
The cubical parity argument below proves the covering lemma `Cube.pick`.
-/

noncomputable section
open Finset Filter
open scoped Classical
namespace GreenNeg.Cube

/- A cubical covering lemma. A parity is assigned to each box and list
   of colours. Subdivision in one direction preserves the boundary rule. -/
variable {ι : Type} [DecidableEq ι]

abbrev Cochain (ι : Type) := Finset ι → (ι → ℝ) → ZMod 2

def step (d : ι → ℝ) (i : ι) : ι → ℝ := Pi.single i (d i)

def Bdy (d : ι → ℝ) (v : Cochain ι) : Cochain ι :=
  fun s x => ∑ i ∈ s, (v (s.erase i) x + v (s.erase i) (x + step d i))

lemma twice (x : ZMod 2) : x+x=0 := by
  rw [← two_mul, show (2:ZMod 2) = 0 by decide, zero_mul]

lemma cancel_pairs (s : Finset ι) (f : ι → ι → ZMod 2)
    (h : ∀ i j, f i j = f j i) : ∑ i ∈ s, ∑ j ∈ s.erase i, f i j = 0 := by
  rw [sum_sigma' (σ := fun _ => ι)]
  apply sum_involution (fun ij _ => ⟨ij.2,ij.1⟩)
  · intro p _; exact (h p.1 p.2 ▸ twice (f p.2 p.1))
  · rintro ⟨i,j⟩ hp _ he
    have hne : j ≠ i := (mem_erase.mp (mem_sigma.mp hp).2).1
    exact hne (congrArg Sigma.fst he)
  · intro p _; rfl
  · rintro ⟨i,j⟩ hp
    simp only [mem_sigma, mem_erase] at *
    exact ⟨hp.2.2, hp.2.1.symm, hp.1⟩

lemma Bdy_Bdy (d : ι → ℝ) (v : Cochain ι) (s : Finset ι) (x : ι → ℝ) :
    Bdy d (Bdy d v) s x = 0 := by
  simp only [Bdy, ← sum_add_distrib]
  apply cancel_pairs
  intro i j
  rw [erase_right_comm, add_right_comm x (step d i)]
  abel

def grow (d : ι → ℝ) (i : ι) : ι → ℝ :=
  fun j => if j = i then d j + d j else d j

def doubleIn (d : ι → ℝ) (i : ι) (v : Cochain ι) : Cochain ι :=
  fun s x => if i ∈ s then v s x + v s (x + step d i) else v s x

lemma step_grow_self (d : ι → ℝ) (i : ι) :
    step (grow d i) i = step d i + step d i := by
  ext j
  by_cases h : j = i <;> simp [step, grow, Pi.single_apply, h]

lemma step_grow_ne (d : ι → ℝ) {i j : ι} (h : j ≠ i) :
    step (grow d i) j = step d j := by simp [step, grow, h]

lemma bdy_double (d : ι → ℝ) (v : Cochain ι) (i : ι) (s : Finset ι) (x : ι → ℝ) :
    Bdy (grow d i) (doubleIn d i v) s x = doubleIn d i (Bdy d v) s x := by
  unfold doubleIn Bdy
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    by_cases hij : j = i
    · subst j
      simp only [notMem_erase, ite_false, step_grow_self, ← add_assoc]
      rw [add_assoc (v _ x) (v _ (x + step d i)), twice, add_zero]
    · have hmem : i ∈ s.erase j := mem_erase.mpr ⟨Ne.symm hij,hi⟩
      simp only [hmem, ite_true, step_grow_ne _ hij]
      rw [add_right_comm x (step d j)]
      abel
  · rw [ite_eq_right hi]
    refine sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [hi, step_grow_ne d hji]

def box (d : ι → ℝ) (s : Finset ι) (x : ι → ℝ) : Set (ι → ℝ) :=
  { y | ∀ j, x j ≤ y j ∧ y j ≤ x j + (if j ∈ s then d j else 0) }

variable {d : ι → ℝ} {s : Finset ι} {x : ι → ℝ} {i : ι}

lemma self_box (hd : ∀ i, 0 ≤ d i) (s : Finset ι) (x : ι → ℝ) : x ∈ box d s x :=
  fun j => ⟨le_rfl, le_add_of_nonneg_right (ite_nonneg (hd j) le_rfl)⟩

lemma faces (hd : ∀ i, 0 ≤ d i) (hi : i ∈ s) :
    box d (s.erase i) x ⊆ box d s x ∧
    box d (s.erase i) (x + step d i) ⊆ box d s x := by
  constructor <;> intro y hy j <;> have H := hy j <;> by_cases h : j = i
  · subst j
    simpa [hi] using And.intro H.1 (H.2.trans (by simpa using hd i) :
      y i ≤ x i + d i)
  · simpa [mem_erase, h] using H
  · subst j
    simp only [Pi.add_apply, step, Pi.single_eq_same, notMem_erase, ite_false, add_zero] at H
    rw [ite_eq_left hi]
    exact ⟨(le_add_of_nonneg_right (hd i)).trans H.1,H.2⟩
  · simpa [mem_erase, h, step, Pi.single_apply] using H

lemma grow_in (hd : ∀ i, 0 ≤ d i) (i : ι) (s : Finset ι) (x : ι → ℝ) :
    box d s x ⊆ box (grow d i) s x := by
  intro y hy j
  refine ⟨(hy j).1, (hy j).2.trans (add_le_add_right ?_ _)⟩
  by_cases h : j = i
  · simp only [grow, h, ite_true]
    split <;> first | exact le_rfl | exact le_add_of_nonneg_right (hd _)
  · simp [grow, h]

lemma grow_in' (hd : ∀ i, 0 ≤ d i) (hi : i ∈ s) :
    box d s (x + step d i) ⊆ box (grow d i) s x := by
  intro y hy j
  have H := hy j
  by_cases h : j = i
  · subst j
    simp only [Pi.add_apply, step, Pi.single_eq_same, hi, ite_true, add_assoc] at H
    simpa [hi,grow] using And.intro ((le_add_of_nonneg_right (hd i)).trans H.1) H.2
  · simpa [grow, h, step, Pi.single_apply] using H

variable (b : ι) (col : (ι → ℝ) → ι)

def Seen (d : ι → ℝ) (s : Finset ι) (x : ι → ℝ) (i : ι) : Prop :=
  ∃ y ∈ box d s x, col y = i

def init : List ι → Cochain ι
  | [], _, x => if col x = b then 1 else 0
  | i::l, s, x => if Seen col d s x i then Bdy d (init l) s x else 0

lemma Bdy_ne {v : Cochain ι} (h : Bdy d v s x ≠ 0) :
    ∃ i ∈ s, v (s.erase i) x ≠ 0 ∨ v (s.erase i) (x+step d i) ≠ 0 := by
  by_contra! he
  exact h (sum_eq_zero fun i hi => by rw [(he i hi).1, (he i hi).2, add_zero])

lemma init_seen (hd : ∀ i, 0 ≤ d i) (l : List ι)
    (hv : init b col (d:=d) l s x ≠ 0) :
    ∀ a ∈ b::l, Seen col d s x a := by
  induction l generalizing s x with
  | nil =>
    intro a ha
    have e : col x = b := by simpa [init] using hv
    exact ⟨x, self_box hd _ _, by simpa [show a = b by simpa using ha] using e⟩
  | cons i l ih =>
    rw [init] at hv
    split at hv
    next h =>
      intro a ha
      by_cases h' : a = i
      · exact h' ▸ h
      have hb : a ∈ b::l := by simpa [h'] using ha
      obtain ⟨j,hj,hv'|hv'⟩ := Bdy_ne hv
      · obtain ⟨y,hy,e⟩ := ih hv' a hb
        exact ⟨y,(faces hd hj).1 hy,e⟩
      · obtain ⟨y,hy,e⟩ := ih hv' a hb
        exact ⟨y,(faces hd hj).2 hy,e⟩
    next => contradiction

lemma init_rule (hd : ∀ i, 0 ≤ d i) (l : List ι) (i : ι)
    (hc : ∀ y ∈ box d s x, col y ∈ b::i::l) :
    init b col (d:=d) (i::l) s x = Bdy d (init b col (d:=d) l) s x := by
  induction l generalizing i s x with
  | nil =>
    rw [init]
    split
    · rfl
    next habs =>
      have h (y) (hy : y ∈ box d s x) : col y = b := by
        have hn : col y ≠ i := fun h => habs ⟨y,hy,h⟩
        simpa [hn] using hc y hy
      symm
      exact sum_eq_zero fun j hj => by
        rw [init, init, ite_eq_left (h _ ((faces hd hj).1 (self_box hd _ _))),
          ite_eq_left (h _ ((faces hd hj).2 (self_box hd _ _))), twice]
  | cons a l ih =>
    rw [init]
    split
    · rfl
    next habs =>
      have h (y) (hy : y ∈ box d s x) : col y ∈ b::a::l := by
        have hn : col y ≠ i := fun h => habs ⟨y,hy,h⟩
        simpa [hn] using hc y hy
      symm
      refine Eq.trans ?_ (Bdy_Bdy d (init b col (d:=d) l) s x)
      refine sum_congr rfl fun j hj => ?_
      rw [ih a (fun y hy => h y ((faces hd hj).1 hy)),
          ih a (fun y hy => h y ((faces hd hj).2 hy))]

def cube (ι : Type) : Set (ι → ℝ) := Set.Icc (fun _ => 0) (fun _ => 1)

structure Valid (d : ι → ℝ) (v : List ι → Cochain ι) : Prop where
  nonneg : ∀ i, 0 ≤ d i
  start : ∀ x, col x = b → v [] ∅ x = 1
  rule : ∀ (l : List ι) i s x, (∀ y ∈ box d s x, col y ∈ b::i::l) →
    v (i::l) s x = Bdy d (v l) s x
  seen : ∀ (l : List ι) s x, v l s x ≠ 0 → ∀ a ∈ b::l, Seen col d s x a
  vanish : ∀ (l : List ι) s x, (∀ a, a ∈ b::l) → box d s x ⊆ cube ι → v l s x = 0

variable {b col} {v : List ι → Cochain ι}

lemma Valid.double (V : Valid b col d v) (i : ι) :
    Valid b col (grow d i) (fun l => doubleIn d i (v l)) := by
  have hd := V.nonneg
  constructor
  · intro a
    unfold grow
    split
    · exact add_nonneg (hd _) (hd _)
    · exact hd _
  · intro x h
    simp [doubleIn,V.start x h]
  · intro l a s x hc
    rw [bdy_double]
    have hx := V.rule l a s x (fun y hy => hc y (grow_in hd i s x hy))
    by_cases hi : i ∈ s
    · have hx' := V.rule l a s (x+step d i) (fun y hy => hc y (grow_in' hd hi hy))
      simp only [doubleIn, hi, ite_true, hx, hx']
    · simp only [doubleIn, hi, ite_false, hx]
  · intro l s x hn a ha
    by_cases hv : v l s x = 0
    · by_cases hi : i ∈ s
      · simp only [doubleIn, hi, ite_true, hv, zero_add] at hn
        obtain ⟨y,hy,he⟩ := V.seen _ _ _ hn a ha
        exact ⟨y,grow_in' hd hi hy,he⟩
      · simp [doubleIn,hi,hv] at hn
    · obtain ⟨y,hy,he⟩ := V.seen _ _ _ hv a ha
      exact ⟨y,grow_in hd i s x hy,he⟩
  · intro l s x hall hc
    have hx := V.vanish l s x hall ((grow_in hd i s x).trans hc)
    by_cases hi : i ∈ s
    · have hx' := V.vanish l s (x+step d i) hall ((grow_in' hd hi).trans hc)
      simp [doubleIn,hi,hx,hx']
    · simp [doubleIn,hi,hx]

lemma grow_many (d : ι → ℝ) (V : ∃ v, Valid b col d v) (s : Finset ι) :
    ∃ v, Valid b col (fun i => if i ∈ s then d i + d i else d i) v := by
  induction s using Finset.induction_on with
  | empty => simpa using V
  | @insert i s hi ih =>
    obtain ⟨v,hv⟩ := ih
    have h : (fun j => if j ∈ insert i s then d j + d j else d j) =
        grow (fun j => if j ∈ s then d j + d j else d j) i := by
      ext j
      by_cases he : j = i <;> simp [grow, he, hi]
    rw [h]
    exact ⟨_,hv.double i⟩

lemma grow_to_one [Fintype ι] (n : ℕ)
    (V : ∃ v, Valid b col (fun _ => ((2:ℝ)^n)⁻¹) v) :
    ∃ v, Valid b col (fun _ => 1) v := by
  induction n with
  | zero => simpa using V
  | succ n ih =>
    have h : ((2:ℝ)^(n+1))⁻¹ + ((2:ℝ)^(n+1))⁻¹ = ((2:ℝ)^n)⁻¹ := by
      rw [pow_succ, mul_inv]
      ring
    apply ih
    simpa only [mem_univ, ite_true, h] using grow_many _ V Finset.univ

structure Boundary (b : ι) (col : (ι → ℝ) → ι) : Prop where
  lo : ∀ x i, i ≠ b → x i = 0 → col x ≠ i
  hi : ∀ x i, i ≠ b → x i = 1 → col x ≠ b

lemma at_zero (C : Boundary b col) (s : Finset ι) (y : ι → ℝ)
    (hy : y ∈ box (fun _ => 1) s 0) : col y = b ∨ col y ∈ s := by
  by_contra! he
  have h := hy (col y)
  simp [he.2] at h
  exact C.lo _ _ he.1 (le_antisymm h.2 h.1) rfl

lemma at_one (C : Boundary b col) (V : Valid b col (fun _ => 1) v)
    (l : List ι) (s : Finset ι) {j : ι} (hj : j ≠ b) :
    v l (s.erase j) (0+step (fun _ => 1) j) = 0 := by
  by_contra hv
  obtain ⟨y,hy,he⟩ := V.seen _ _ _ hv b (List.mem_cons_self)
  have hy' := hy j
  simp [step] at hy'
  exact C.hi y j hj (le_antisymm hy'.2 hy'.1) he

lemma top_value (C : Boundary b col) (V : Valid b col (fun _ => 1) v)
    (l : List ι) (hl : l.Nodup) (hb : b ∉ l) :
    v l l.toFinset 0 = 1 := by
  induction l with
  | nil =>
    have h : col 0 = b := by
      by_contra h
      exact C.lo 0 _ h rfl rfl
    exact V.start _ h
  | cons i l ih =>
    obtain ⟨hi,hl'⟩ := List.nodup_cons.mp hl
    simp only [List.mem_cons, not_or] at hb
    rw [V.rule _ _ _ _ (fun y hy => List.mem_cons.mpr
      ((at_zero C _ y hy).imp_right List.mem_toFinset.mp)), Bdy]
    rw [sum_eq_single_of_mem i (by simp)]
    · rw [at_one C V _ _ (Ne.symm hb.1)]
      simpa [hi] using ih hl' hb.2
    · intro j hj hji
      have hjl : j ∈ l := (List.mem_cons.mp (List.mem_toFinset.mp hj)).resolve_left hji
      have hjb : j ≠ b := fun h => hb.2 (h ▸ hjl)
      rw [at_one C V _ _ hjb, add_zero]
      by_contra h
      obtain ⟨y,hy,hcol⟩ := V.seen _ _ _ h j (List.mem_cons_of_mem _ hjl)
      have hlow := at_zero C _ _ hy
      simp [hcol,hjb] at hlow

variable [Fintype ι]

theorem cover_label (C : Boundary b col) (u : ι → Set (ι → ℝ)) (hu : ∀ i, IsOpen (u i))
    (hc : ∀ x, ∃ i, x ∈ u i) : ∃ x, x ∈ u (col x) := by
  by_contra! miss
  obtain ⟨δ,hδ,hcover⟩ := lebesgue_number_lemma_of_metric
    (show IsCompact (cube ι) from isCompact_Icc) hu
    (fun x _ => Set.mem_iUnion.mpr (hc x))
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hδ (show (2:ℝ)⁻¹ < 1 by norm_num)
  rw [inv_pow] at hn
  let d : ι → ℝ := fun _ => ((2:ℝ)^n)⁻¹
  have hd : ∀ i, 0 ≤ d i := fun _ => by dsimp [d]; positivity
  have valid : Valid b col d (init b col (d:=d)) := by
    refine ⟨hd, fun x hx => by simp [init,hx],
      fun l i s x h => init_rule b col hd l i h, fun l s x hv =>
        init_seen b col hd l hv, ?_⟩
    intro l s x hall hbox
    by_contra he
    obtain ⟨i,hi⟩ := hcover x (hbox (self_box hd _ _))
    obtain ⟨y,hy,he'⟩ := init_seen b col hd l he i (hall i)
    apply miss y
    rw [he']
    apply hi
    rw [Metric.mem_ball]
    apply lt_of_le_of_lt _ hn
    apply (dist_pi_le_iff (by positivity)).mpr
    intro j
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hy j).1)]
    have h := (hy j).2
    simp only [d] at h
    split at h <;> linarith [hd j, show d j = ((2:ℝ)^n)⁻¹ from rfl]
  obtain ⟨v,hv⟩ := grow_to_one n ⟨_,valid⟩
  let l := (Finset.univ.erase b).toList
  have h1 := top_value C hv l (Finset.nodup_toList _) (by simp [l])
  have hall (a : ι) : a ∈ b::l := by by_cases h : a = b <;> simp [l,h]
  have hbox : box (fun _ => 1) l.toFinset 0 ⊆ cube ι := by
    intro y hy
    refine ⟨fun j => (hy j).1,fun j => ?_⟩
    have h := (hy j).2
    simp only [Pi.zero_apply, zero_add] at h
    exact h.trans (by split <;> norm_num)
  have h0 := hv.vanish l _ _ hall hbox
  exact one_ne_zero (h1.symm.trans h0)

def raw (b : ι) (x : ι → ℝ) (i : ι) : ℝ :=
  if i=b then ∏ j ∈ univ.erase b, max 0 (1-x j) else max 0 (x i)

def prob (b : ι) (x : ι → ℝ) (i : ι) : ℝ := raw b x i / ∑ j, raw b x j

lemma raw_nonneg (b : ι) (x : ι → ℝ) (i : ι) : 0 ≤ raw b x i := by
  unfold raw
  split
  · exact prod_nonneg fun j _ => le_max_left _ _
  · exact le_max_left _ _

lemma raw_pos (b : ι) (x : ι → ℝ) : 0 < ∑ j, raw b x j := by
  apply sum_pos' (fun i _ => raw_nonneg b x i)
  by_cases h : ∃ i, i ≠ b ∧ 0 < x i
  · obtain ⟨i,hn,hi⟩ := h
    exact ⟨i, mem_univ _, by simp [raw,hn,hi]⟩
  · push Not at h
    refine ⟨b,mem_univ _, ?_⟩
    simp only [raw, ite_true]
    refine prod_pos fun i hi => lt_max_of_lt_right (by linarith [h i (mem_erase.mp hi).1])

lemma prob_nonneg (b : ι) (x : ι → ℝ) (i : ι) : 0 ≤ prob b x i :=
  div_nonneg (raw_nonneg b x i) (raw_pos b x).le

lemma prob_sum (b : ι) (x : ι → ℝ) : ∑ i, prob b x i = 1 := by
  simp only [prob, ← sum_div]
  exact div_self (raw_pos b x).ne'

lemma prob_continuous (b : ι) : Continuous (prob b) := by
  have hr (i : ι) : Continuous (fun x => raw b x i) := by
    unfold raw
    by_cases h : i = b
    · simp only [ite_eq_left h]
      fun_prop
    · simp only [ite_eq_right h]
      fun_prop
  exact continuous_pi fun i => (hr i).div (continuous_finsetSum _ (fun j _ => hr j))
    (fun x => (raw_pos b x).ne')

theorem pick [Nonempty ι] (U : (ι → ℝ) → ι → Prop)
    (cover : ∀ p : ι → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → ∃ i, U p i)
    (openAt : ∀ p : ι → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      ∀ i, U p i → ∀ᶠ q in nhds p, U q i) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ ∀ i, 0 < p i → U p i := by
  let b := Classical.arbitrary ι
  by_contra h
  have ex (x : ι → ℝ) : ∃ i, 0 < prob b x i ∧ ¬U (prob b x) i := by
    by_contra! hn
    exact h ⟨_,prob_nonneg b x,prob_sum b x,hn⟩
  choose col hcol hbad using ex
  have pos (x : ι → ℝ) : 0 < raw b x (col x) :=
    (div_pos_iff_of_pos_right (raw_pos b x)).mp (hcol x)
  have hc : Boundary b col := by
    constructor
    · intro x i hi hx he
      have H := pos x
      simp [raw, he, hi, hx] at H
    · intro x i hi hx he
      have H := pos x
      have hz : (∏ j ∈ univ.erase b, max 0 (1 - x j)) = 0 :=
        prod_eq_zero (mem_erase.mpr ⟨hi, mem_univ _⟩) (by simp [hx])
      simp [raw, he, hz] at H
  let u := fun i => {x | U (prob b x) i}
  have hu (i : ι) : IsOpen (u i) := by
    rw [isOpen_iff_mem_nhds]
    exact fun x hx => (prob_continuous b).continuousAt.eventually
      (openAt _ (prob_nonneg b x) (prob_sum b x) i hx)
  obtain ⟨x,hx⟩ := cover_label hc u hu (fun x => cover _ (prob_nonneg b x) (prob_sum b x))
  exact hbad x hx

end GreenNeg.Cube
end

noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace GreenNeg

variable {m : ℕ} [NeZero m] {L q r : ℕ} {η δ : ℝ}

lemma weight_cont (ψ : ZMod m → ℝ) (x : ZMod m) :
    Continuous (fun p => Weight L ψ p x) := by
  unfold Weight Wave
  fun_prop

lemma sq_cont (ψ : ZMod m → ℝ) :
    Continuous (fun p => SqTotal (Weight L ψ p)) :=
  continuous_finsetSum _ fun x _ => (weight_cont _ x).pow _

lemma energy_cont (ψ p : ZMod m → ℝ)
    (hp : 0 < SqTotal (Weight L ψ p)) (x : ZMod m) :
    ContinuousAt (fun v => Energy (Weight L ψ v) x) p := by
  exact (continuous_finsetSum _ fun y _ => ((weight_cont ψ y).pow 2).mul
    (continuous_const (y := ‖1 - ZMod.stdAddChar (x*y)‖^2))).continuousAt.div
      (sq_cont _).continuousAt hp.ne'

lemma normal_cont (ψ p : ZMod m → ℝ) (hp : 0 < SqTotal (Weight L ψ p))
    (E : ZMod m → Prop) (x : ZMod m) :
    ContinuousAt (fun v => Normal (Weight L ψ v) E x) p := by
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  by_cases he : E x
  · simp only [Normal,he,ite_true]
    have h : (↑(Real.sqrt (SqTotal (Weight L ψ p) / (m:ℝ))) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (div_pos hp hm)).ne'
    exact (Complex.continuous_ofReal.comp (weight_cont ψ x)).continuousAt.div
      (Complex.continuous_ofReal.comp ((sq_cont ψ).div_const _).sqrt).continuousAt h
  · simp only [Normal,he,ite_false]
    exact continuousAt_const

lemma cont_sum {X Y ι : Type} [TopologicalSpace X] [Fintype ι]
    [AddCommMonoid Y] [TopologicalSpace Y] [ContinuousAdd Y]
    {f : ι → X → Y} {x : X} (h : ∀ i, ContinuousAt (f i) x) :
    ContinuousAt (fun z => ∑ i, f i z) x :=
  tendsto_finsetSum _ (fun i _ => h i)

lemma piece_cont (ψ p : ZMod m → ℝ) (hp : 0 < SqTotal (Weight L ψ p))
    (E : ZMod m → Prop) (z : ZMod m) (P : ZMod m → Prop) :
    ContinuousAt (fun v => Piece (fun u => FT (Normal (Weight L ψ v) E) (z+u)) P) p := by
  unfold Piece
  apply cont_sum
  intro t
  by_cases ht : P t
  · simp only [ht, ite_true]
    apply ContinuousAt.pow
    apply ContinuousAt.norm
    apply ContinuousAt.div_const
    apply cont_sum
    intro x
    exact continuousAt_const.mul (normal_cont ψ p hp E x)
  · simp only [ht,ite_false]; exact continuousAt_const

def Detects (L q : ℕ) (η δ : ℝ) (a : Fin 4 → ZMod m) (c : ZMod m)
    (ψ : ZMod m → ℝ) (E : Fin r → ZMod m → Prop) (p : ZMod m → ℝ)
    (s : ZMod m) : Prop :=
  ∃ (t : ZMod m) (e : Fin r) (n : ℕ) (u : Fin n → ZMod m),
    s = c*t ∧ n ≤ L^4 ∧ (∀ i, u i = 0 ∨ Heavy q η p (u i)) ∧
    δ < Energy (Weight L ψ p) s ∧
    (∀ j : Fin 4, δ < Piece
      (fun v => FT (Normal (Weight L ψ p) (E e)) (a j*t+v)) (Short q (L^24) u)) ∧
    δ < Piece (fun v => FT (Normal (Weight L ψ p) (E e)) ((a 0 - c)*t+v))
      (Short q (L^24) u)

lemma heavy_open {s : ZMod m} {p : ZMod m → ℝ}
    (hp : Heavy q η p s) : ∀ᶠ v in nhds p, Heavy q η v s := by
  have hc : Continuous (fun v : ZMod m → ℝ =>
      ∑ t : ZMod m, if t.val / q = s.val / q then v t else 0) := by
    refine continuous_finsetSum _ fun t _ => ?_
    by_cases h : t.val / q = s.val / q <;> simp [h,continuous_apply,continuous_const]
  exact continuousAt_const.eventually_lt hc.continuousAt hp

lemma detects_open {a : Fin 4 → ZMod m} {c s : ZMod m} {ψ p : ZMod m → ℝ}
    {E : Fin r → ZMod m → Prop} (hp : 0 < SqTotal (Weight L ψ p))
    (h : Detects L q η δ a c ψ E p s) :
    ∀ᶠ v in nhds p, Detects L q η δ a c ψ E v s := by
  obtain ⟨t,e,n,u,ht,hn,hu,hg,hj,h0⟩ := h
  have hv : ∀ᶠ v in nhds p, ∀ i, u i = 0 ∨ Heavy q η v (u i) := by
    apply eventually_all.mpr
    intro i
    rcases hu i with hi|hi
    · exact Eventually.of_forall (fun _ => Or.inl hi)
    · exact (heavy_open hi).mono (fun _ hs => Or.inr hs)
  let good (v : ZMod m → ℝ) (z : ZMod m) :=
    δ < Piece (fun x => FT (Normal (Weight L ψ v) (E e)) (z+x)) (Short q (L^24) u)
  have hgood (z : ZMod m) (h : good p z) : ∀ᶠ v in nhds p, good v z :=
    continuousAt_const.eventually_lt (piece_cont ψ p hp (E e) z _) h
  have hh : ∀ᶠ v in nhds p, ∀ j, good v (a j*t) :=
    eventually_all.mpr fun j => hgood _ (hj j)
  filter_upwards [hv, continuousAt_const.eventually_lt (energy_cont ψ p hp s) hg,
      hh,hgood _ h0] with v hv' hg' hj' h0'
  exact ⟨t,e,n,u,ht,hn,hv',hg',hj',h0'⟩

lemma choose_probability (a : Fin 4 → ZMod m) (c : ZMod m) (ψ : ZMod m → ℝ)
    (E : Fin r → ZMod m → Prop)
    (h : ∀ p : ZMod m → ℝ, (∀ s, 0 ≤ p s) → (∑ s, p s) = 1 →
      0 < SqTotal (Weight L ψ p) ∧ ∃ s, Detects L q η δ a c ψ E p s) :
    ∃ p : ZMod m → ℝ, (∀ s, 0 ≤ p s) ∧ (∑ s, p s) = 1 ∧
      ∀ s, 0 < p s → Detects L q η δ a c ψ E p s :=
  Cube.pick _ (fun p hp hs => (h p hp hs).2)
    (fun p hp hs _ hd => detects_open (h p hp hs).1 hd)

end GreenNeg
end

noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace GreenNeg

variable {r m L q N : ℕ} [NeZero m]

/-- One colour carries a fixed fraction of the weight, even after omitting zero. -/
lemma heavy_colour (hr : 1 ≤ r) (E : Fin r → ZMod m → Prop)
    (he : ∀ x, Near N x → x ≠ 0 → ∃ i, E i x)
    (w : ZMod m → ℝ) (hw : ∀ x, ¬ Near N x → w x = 0)
    (hw0 : w 0 ^ 2 ≤ 1) (hW : 2 ≤ SqTotal w) :
    ∃ i, 1/(2*(r:ℝ)) * SqTotal w ≤ ∑ x, if E i x then (w x)^2 else 0 := by
  let f (i : Fin r) (x : ZMod m) := if E i x then (w x)^2 else 0
  have hf (i x) : 0 ≤ f i x := by unfold f; split <;> positivity
  have h (x : ZMod m) : w x ^ 2 ≤ (if x=0 then (1:ℝ) else 0) + ∑ i, f i x := by
    by_cases hz : x = 0
    · rw [ite_eq_left hz, hz]
      exact hw0.trans (le_add_of_nonneg_right (sum_nonneg fun i _ => hf i _))
    rw [ite_eq_right hz,zero_add]
    by_cases hx : Near N x
    · obtain ⟨i,hi⟩ := he x hx hz
      simpa only [f,hi,ite_true] using
        (single_le_sum (f:=fun j => f j x) (fun j _ => hf j x) (mem_univ i))
    · rw [hw x hx,zero_pow (by decide : 2 ≠ 0)]
      exact sum_nonneg fun i _ => hf i _
  have hsum : SqTotal w ≤ 1 + ∑ i, ∑ x, f i x := by
    have hh := sum_le_sum (s:=univ) fun i _ => h i
    rw [sum_add_distrib,sum_comm (f:=fun x i => f i x)] at hh
    simpa [SqTotal] using hh
  by_contra! hsmall
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  have hlt := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun i _ => hsmall i)
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  change ∑ i, ∑ x, f i x < ∑ _i : Fin r, (1/(2*(r:ℝ))) * SqTotal w at hlt
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hlt
  rw [show (r:ℝ) * (1/(2*(r:ℝ)) * SqTotal w) = SqTotal w / 2 by field_simp] at hlt
  linarith

lemma weight_large (L : ℕ) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ (1/4:ℝ)^(L^3) * ((N:ℝ)/4) := by
  have h : (0:ℝ) < (1/4:ℝ)^(L^3) := by positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (8 / ((1/4:ℝ)^(L^3))))] with n hn
  have := (div_le_iff₀ h).mp hn
  nlinarith

def Window (N : ℕ) (ψ : ZMod m → ℝ) : Prop :=
  (∀ x, 0 ≤ ψ x) ∧ (∀ x, ψ x ≤ 1) ∧
  (∀ x, Near (N/4) x → ψ x = 1) ∧ (∀ x, ¬ Near N x → ψ x = 0)

def Selected (r L : ℕ) (δ η : ℝ) (N : ℕ) : Prop :=
  ∀ (m q : ℕ) [NeZero m], m = q*N → 16 ≤ q →
  ∀ (a : Fin 4 → ZMod m) (c : ZMod m), a 0 = 1 → GridOK q L (a 1) →
  ∀ E : Fin r → ZMod m → Prop,
    (∀ x, Near N x → x ≠ 0 → ∃ i, E i x) → (∀ i, Avoid a c (E i)) →
    ∃ ψ p : ZMod m → ℝ, Window N ψ ∧
      (∀ s, 0 ≤ p s) ∧ (∑ s, p s) = 1 ∧ 0 < SqTotal (Weight L ψ p) ∧
      (∀ s, 0 < p s → Detects L q η δ a c ψ E p s)

theorem select_probability (mass : MassSpec) (pairs : PairedDetection) (r : ℕ)
    (hr : 1 ≤ r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℕ in atTop,
       ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, Selected r L δ η N := by
  have hr0 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hg : 1 / (2*(r:ℝ)) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨γ,hγ,hMass⟩ := mass _ (by positivity) hg
  obtain ⟨δ,hδ,hPairs⟩ := pairs _ hγ
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hMass,hPairs,eventually_ge_atTop 2] with L hL₁ hL₂ hL
  obtain ⟨η,hη,hη'⟩ := hL₁
  refine ⟨η,hη,?_⟩
  filter_upwards [hη',weight_large L,eventually_ge_atTop (L^60)] with N hN htot hNL
  intro m q inst hm hq a c ha hgrid E he hav
  obtain ⟨ψ,hψ0,hψ1,hψ2,hψ3,hψ⟩ := hN m q hm hq
  have hNm : N ≤ m := by rw [hm]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hw (p : ZMod m → ℝ) (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1) :
      2 ≤ SqTotal (Weight L ψ p) :=
    htot.trans (Mass.weight_lower hL hNm ψ p hψ2 hp hs)
  have hcover (p : ZMod m → ℝ) (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1) :
      0 < SqTotal (Weight L ψ p) ∧ ∃ s, Detects L q η δ a c ψ E p s := by
    have hpos : 0 < SqTotal (Weight L ψ p) := lt_of_lt_of_le (by norm_num) (hw p hp hs)
    have hx (x) (h : ¬Near N x) : Weight L ψ p x = 0 := by
      rw [Weight, hψ3 _ h,zero_mul]
    have hzero : (Weight L ψ p 0)^2 ≤ 1 := by
      obtain ⟨h1,h2⟩ := Mass.weight_bounds hL ψ p hψ0 hψ1 hp hs 0
      nlinarith
    obtain ⟨i,hi⟩ := heavy_colour hr E he _ hx hzero (hw p hp hs)
    obtain ⟨n,hn,u,hu,hpiece⟩ := hψ p hp hs (E i) hpos hi
    obtain ⟨t,ht,hp1,hp2⟩ := hL₂ q N m hm hq hNL a c ha hgrid n hn u (E i)
      (Weight L ψ p) (hav i) hpos hpiece
    exact ⟨hpos,c*t,t,i,n,u,rfl,hn,hu,ht,hp1,hp2⟩
  obtain ⟨p,hp,hs,hp'⟩ := choose_probability a c ψ E hcover
  exact ⟨ψ,p,⟨hψ0,hψ1,hψ2,hψ3⟩,hp,hs,(hcover _ hp hs).1,hp'⟩

end GreenNeg
end

/- ## 6. Packing the detected shifts

Choose representatives z of the heavy frequency intervals. A maximal disjoint
collection of translates of short sums has bounded size by Parseval. Hence
each required shift lies near an integer combination of z plus one of a
bounded number of offsets. The bound on the offsets is independent of L.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace GreenNeg

variable {m q n b D : ℕ} [NeZero m]

/-- The coefficients have bounded total absolute value, independent of n. -/
def Block (q D : ℕ) (z : Fin n → ZMod m) (x : ZMod m) : Prop :=
  ∃ v : Fin n → ℤ, (∑ i, (v i).natAbs) ≤ D ∧
    Near (q * D) (x - ∑ i, v i • z i)

lemma pad_list {α β : Type} (T : Finset α) (h : T.card ≤ b)
    (f : T → β) (P : β → Prop) (hf : ∀ i, P (f i)) (x₀ : β) (h₀ : P x₀) :
    ∃ g : Fin b → β, (∀ j, P (g j)) ∧ ∀ i, ∃ j, g j = f i := by
  let e := Fintype.equivFin T
  let g := fun j : Fin b => if hj : j.val < Fintype.card T then
    f (e.symm ⟨j.val,hj⟩) else x₀
  refine ⟨g, fun j => ?_, fun i => ?_⟩
  · unfold g
    split
    · exact hf _
    · exact h₀
  · have he : Fintype.card T ≤ b := by simpa using h
    refine ⟨(e i).castLE he, ?_⟩
    unfold g
    rw [dite_eq_left (show ((e i).castLE he).val < Fintype.card T from (e i).isLt)]
    exact congrArg f (e.symm_apply_apply i)

lemma card_mass_bound {α : Type} (S : Finset α) {δ B : ℝ} (hδ : 0 < δ)
    (g : α → ℝ) (hg : ∀ x ∈ S, δ ≤ g x) (ht : (∑ x ∈ S, g x) ≤ B) :
    S.card ≤ ⌈B / δ⌉₊ := by
  have hx : (S.card:ℝ)*δ ≤ B := by
    simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum hg).trans ht
  exact_mod_cast ((le_div_iff₀ hδ).mpr hx).trans (Nat.le_ceil _)

lemma heavy_reps {η : ℝ} (hη : 0 < η) (hq : 0 < q)
    (p : ZMod m → ℝ) (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1) :
    ∃ z : Fin ⌈1 / η⌉₊ → ZMod m, (∀ i, 0 < p (z i)) ∧
    ∀ u, Heavy q η p u → ∃ i, Near q (u - z i) := by
  let mass (j : ℕ) := ∑ t : ZMod m, if t.val / q = j then p t else 0
  let T := (univ.image (fun u : ZMod m => u.val / q)).filter (fun j => η < mass j)
  have hm : (∑ j ∈ T, mass j) ≤ 1 := by
    unfold mass
    rw [sum_comm, ← hs]
    refine sum_le_sum fun t _ => ?_
    rw [sum_ite_eq]
    split
    · exact le_rfl
    · exact hp t
  have hc := card_mass_bound T hη _ (fun j hj => (mem_filter.mp hj).2.le) hm
  have h0 : ∃ x, 0 < p x := by
    by_contra! h
    have := sum_nonpos (s:=univ) (fun i _ => h i)
    linarith
  have hex (j : T) : ∃ t : ZMod m, 0 < p t ∧ t.val / q = j.val := by
    have hj : 0 < mass j.val := hη.trans (mem_filter.mp j.property).2
    by_contra he
    apply (not_le_of_gt hj)
    refine sum_nonpos (fun t _ => ?_)
    split
    next eq => exact le_of_not_gt (fun h => he ⟨t,h,eq⟩)
    next => exact le_rfl
  choose f hf heq using hex
  obtain ⟨x,hx⟩ := h0
  obtain ⟨z,hz,hcov⟩ := pad_list T hc f (fun t => 0 < p t) hf x hx
  refine ⟨z,hz,fun u hu => ?_⟩
  let j : T := ⟨u.val / q, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ u),hu⟩⟩
  obtain ⟨i,hi⟩ := hcov j
  have he : (z i).val / q = u.val / q := by rw [hi]; exact heq j
  refine ⟨i,(u.val:ℤ) - (z i).val, ?_, ?_⟩
  · have h1 := Nat.mod_add_div u.val q
    have h2 := Nat.mod_add_div (z i).val q
    rw [he] at h2
    have h3 := Nat.mod_lt u.val hq
    have h4 := Nat.mod_lt (z i).val hq
    omega
  · simp

omit [NeZero m] in
lemma block_sub {z : Fin n → ZMod m} {x y : ZMod m}
    (hx : Block q D z x) (hy : Block q D z y) :
    Block q (2*D) z (x-y) := by
  obtain ⟨v,hv,a,ha,he⟩ := hx
  obtain ⟨w,hw,b,hb,hf⟩ := hy
  refine ⟨fun i => v i - w i, ?_, a-b, ?_, ?_⟩
  · exact (sum_le_sum fun i _ => Int.natAbs_sub_le (v i) (w i)).trans (by
      rw [sum_add_distrib]; omega)
  · refine (Int.natAbs_sub_le a b).trans ?_
    rw [show q * (2 * D) = q * D + q * D by ring]
    omega
  · simp only [sub_smul, sum_sub_distrib, Int.cast_sub, ← he, ← hf]
    abel

omit [NeZero m] in
lemma collapse_sum {k : ℕ} (u : Fin k → Fin n) (v : Fin k → ℤ)
    (z : Fin n → ZMod m) :
    ∃ w : Fin n → ℤ, (∑ j, (w j).natAbs) ≤ (∑ i, (v i).natAbs) ∧
      (∑ j, w j • z j) = (∑ i, v i • z (u i)) := by
  refine ⟨fun j => ∑ i : Fin k with u i = j, v i, ?_, ?_⟩
  · exact (sum_le_sum fun j _ => Int.natAbs_sum_le _ v).trans_eq
      (sum_fiberwise univ u (fun i => (v i).natAbs))
  · conv_rhs => rw [← sum_fiberwise univ u (fun i => v i • z (u i))]
    apply sum_congr rfl
    intro j _
    rw [sum_smul]
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2]

lemma short_block {k R L : ℕ} {p : ZMod m → ℝ} {η : ℝ}
    (u : Fin k → ZMod m) (hu : ∀ i, u i = 0 ∨ Heavy q η p (u i))
    (z : Fin n → ZMod m) (hn : 0 < n)
    (hrep : ∀ t, Heavy q η p t → ∃ j, Near q (t - z j))
    (hD : k * R + R ≤ L) (x : ZMod m) (hx : Short q R u x) : Block q L z x := by
  obtain ⟨v,hv,a,ha,hx⟩ := hx
  have hrep' (i : Fin k) :
      ∃ (j : Fin n) (w : ℤ) (e : ℤ), w.natAbs ≤ R ∧ e.natAbs ≤ R*q ∧
        v i • u i = w • z j + (e : ZMod m) := by
    rcases hu i with h|h
    · exact ⟨⟨0,hn⟩,0,0,by simp,by simp,by simp [h]⟩
    · obtain ⟨j,e,he,heq⟩ := hrep _ h
      refine ⟨j,v i,v i * e,hv i, ?_, ?_⟩
      · rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hv i) he
      · rw [Int.cast_mul, ← heq, zsmul_eq_mul, zsmul_eq_mul]
        ring
  choose j w e hw he heq using hrep'
  obtain ⟨t,ht,ht'⟩ := collapse_sum j w z
  refine ⟨t,ht.trans ?_, (∑ i, e i)+a, ?_, ?_⟩
  · refine (sum_le_sum (fun i _ => hw i)).trans ?_
    simpa using Nat.le_trans (Nat.le_add_right (k*R) R) hD
  · refine (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add ((Int.natAbs_sum_le _ e).trans (sum_le_sum (fun i _ => he i))) ha |>.trans ?_)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact le_trans (le_of_eq (by ring : k*(R*q)+q*R=q*(k*R+R))) (Nat.mul_le_mul_left _ hD)
  · simp only [hx, heq, ht', sum_add_distrib, Int.cast_add, Int.cast_sum]
    abel

lemma pack {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (Ω : X → Finset Y) (f : Y → ℝ) (hf : ∀ t, 0 ≤ f t)
    {B δ : ℝ} (hB : ∑ t, f t ≤ B) (hδ : 0 < δ) :
    ∃ T : Finset X, T.card ≤ ⌈B / δ⌉₊ ∧
      ∀ x, δ < ∑ t ∈ Ω x, f t → ∃ x' ∈ T, ∃ t ∈ Ω x, t ∈ Ω x' := by
  let A : Finset (Finset X) := univ.filter fun T =>
    (T : Set X).PairwiseDisjoint Ω ∧ ∀ x ∈ T, δ < ∑ t ∈ Ω x, f t
  have hA : A.Nonempty := ⟨∅, by simp [A]⟩
  obtain ⟨T,hT,hmax⟩ := A.exists_max_image Finset.card hA
  obtain ⟨hd,hm⟩ := (mem_filter.mp hT).2
  refine ⟨T,card_mass_bound T hδ _ (fun i hi => (hm i hi).le) ?_, ?_⟩
  · rw [← sum_biUnion hd]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun t _ _ => hf t)).trans hB
  intro x hx
  by_cases h : x ∈ T
  · have hne : (Ω x).Nonempty := by
      by_contra! he
      rw [he, sum_empty] at hx
      linarith
    obtain ⟨t,ht⟩ := hne
    exact ⟨x,h,t,ht,ht⟩
  · by_contra! he
    have ha : insert x T ∈ A := by
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · rw [coe_insert, Set.pairwiseDisjoint_insert]
        exact ⟨hd,fun y hy _ => disjoint_left.mpr (fun t ht => he y hy t ht)⟩
      · intro y hy
        rcases mem_insert.mp hy with h'|h'
        · subst y; exact hx
        · exact hm y h'
    have := hmax _ ha
    rw [card_insert_of_notMem h] at this
    omega

lemma pack_centres (z : Fin n → ZMod m) (f : ZMod m → ℝ) (hf : ∀ t, 0 ≤ f t)
    {B δ : ℝ} (hB : ∑ t, f t ≤ B) (hδ : 0 < δ) (q D : ℕ) :
    ∃ l : Fin ⌈B / δ⌉₊ → ZMod m, ∀ x,
      δ < ∑ t ∈ univ.filter (fun t => Block q D z (t-x)), f t →
      ∃ i, Block q (2*D) z (x - l i) := by
  let Ω : ZMod m → Finset (ZMod m) := fun x => univ.filter (fun t => Block q D z (t-x))
  obtain ⟨T,hT,hcov⟩ := pack Ω f hf hB hδ
  obtain ⟨l,_,hl⟩ := pad_list T hT Subtype.val (fun _ => True) (fun _ => trivial) 0 trivial
  refine ⟨l,fun x hx => ?_⟩
  obtain ⟨y,hy,t,ht,ht'⟩ := hcov x hx
  obtain ⟨i,hi⟩ := hl ⟨y,hy⟩
  have h1 : Block q D z (t-x) := (mem_filter.mp ht).2
  have h2 : Block q D z (t-y) := (mem_filter.mp ht').2
  refine ⟨i,?_⟩
  rw [hi]
  simpa only [sub_sub_sub_cancel_left] using block_sub h2 h1

lemma large_translate {P : ZMod m → Prop} (z : Fin n → ZMod m)
    (hP : ∀ v, P v → Block q D z v)
    (f : ZMod m → ℝ) (hf : ∀ t, 0 ≤ f t)
    (F : ZMod m → ℂ) (hF : ∀ t, ‖F t‖^2 ≤ f t) (x : ZMod m) :
    Piece (fun v => F (x+v)) P ≤ ∑ t ∈ univ.filter (fun t => Block q D z (t-x)), f t := by
  rw [sum_filter]
  refine le_trans ?_ (le_of_eq (Fintype.sum_equiv (Equiv.addLeft x) _
    (fun t => if Block q D z (t-x) then f t else 0) (fun i => rfl)))
  unfold Piece
  refine sum_le_sum fun v _ => ?_
  change (if P v then ‖F (x+v)‖^2 else 0) ≤ (if Block q D z (x+v-x) then f (x+v) else 0)
  rw [add_sub_cancel_left]
  by_cases hv : P v
  · simpa [hv,hP v hv] using hF (x+v)
  · simp only [hv, ite_false]
    split
    · exact hf _
    · exact le_rfl

end GreenNeg
end

noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace GreenNeg

variable {m n b L q r : ℕ} [NeZero m] {δ η : ℝ}

/-- The same finite family of shifts works for every frequency of positive mass. -/
def Traces (q D : ℕ) (a : Fin 4 → ZMod m) (c : ZMod m)
    (p : ZMod m → ℝ) (z : Fin n → ZMod m) (l : Fin b → ZMod m) : Prop :=
  (∀ i, 0 < p (z i)) ∧
  ∀ s, 0 < p s → ∃ t, c*t = s ∧
    (∀ j, ∃ i, Block q D z (a j*t - l i)) ∧
    (∃ i, Block q D z ((a 0 - c)*t - l i))

lemma short_length (hL : 2 ≤ L) {k : ℕ} (hk : k ≤ L^4) :
    k * L^24 + L^24 ≤ L^29 := by
  have h1 : 1 ≤ L := by omega
  have h2 : 1 ≤ L^4 := one_le_pow₀ h1
  calc
    _ = (k+1)*L^24 := by ring
    _ ≤ (L*L^4)*L^24 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by ring

lemma select_traces (hL : 2 ≤ L) (hq : 0 < q) (hδ : 0 < δ) (hη : 0 < η)
    (a : Fin 4 → ZMod m) (c : ZMod m) (ψ p : ZMod m → ℝ)
    (E : Fin r → ZMod m → Prop)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hw : 0 < SqTotal (Weight L ψ p))
    (h : ∀ s, 0 < p s → Detects L q η δ a c ψ E p s) :
    (∀ s, 0 < p s → δ < Energy (Weight L ψ p) s) ∧
    ∃ (z : Fin ⌈1 / η⌉₊ → ZMod m) (l : Fin ⌈(r:ℝ) / δ⌉₊ → ZMod m),
      Traces q (2*L^29) a c p z l := by
  constructor
  · intro s hsp
    obtain ⟨_,_,_,_,_,_,_,hg,_⟩ := h s hsp
    exact hg
  let w := Weight L ψ p
  let F := fun i => FT (Normal w (E i))
  let f := fun t => ∑ i, ‖F i t‖^2
  have hf (t) : 0 ≤ f t := sum_nonneg fun _ _ => sq_nonneg _
  have hF (i) (t) : ‖F i t‖^2 ≤ f t :=
    single_le_sum (f:=fun j => ‖F j t‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hB : ∑ t, f t ≤ (r:ℝ) := by
    unfold f
    rw [sum_comm]
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
      sum_le_sum (s:=univ) (fun i _ => FT_sq_normal_le w (E i) hw)
  obtain ⟨z,hz,hrep⟩ := heavy_reps hη hq p hp hs
  obtain ⟨l,hl⟩ := pack_centres z f hf hB hδ q (L^29)
  refine ⟨z,l,hz,?_⟩
  intro s hsp
  obtain ⟨t,e,k,u,ht,hk,hu,_,hj,h0⟩ := h s hsp
  have hn : 0 < ⌈1/η⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hblock := short_block u hu z hn hrep (short_length hL hk)
  have hcov (x) (hx : δ < Piece (fun v => F e (x+v)) (Short q (L^24) u)) :=
    hl x (lt_of_lt_of_le hx (large_translate z hblock f hf _ (hF e) x))
  exact ⟨t,ht.symm,fun j => hcov _ (hj j),hcov _ h0⟩

end GreenNeg
end

/- ## 7. Compressing the integer relations

Each representative zᵢ has positive p-mass. Applying section 6 to s = zᵢ
gives a tᵢ with c tᵢ = zᵢ. Each aⱼ tᵢ is a short integer combination of the
z's and the offsets, up to error D/N on the circle. We need bounds that
depend only on the number b of offsets, even when the list z is very long.

`FreePair.dim_bound` bounds the dimension of a subspace whose images under
two operators add few dimensions. The key hypothesis is that the rectangular
orbits of every nonzero vector are linearly independent. To obtain integral
coefficients of controlled size, `packed_of_equations` then lowers the rank
of the residual list one step at a time.
-/

namespace GreenNeg.Algebra

open Module
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Every nonzero vector generates arbitrarily large independent rectangular orbits. -/
def FreePair (Y Z : Module.End ℚ V) : Prop :=
  ∀ (x : V), x ≠ 0 → ∀ m n : ℕ, LinearIndependent ℚ
    (fun p : Fin (m+1) × Fin (n+1) ↦ (Y^p.1.val) ((Z^p.2.val) x))

lemma FreePair.inj₁ {Y Z : Module.End ℚ V} (h : FreePair Y Z) :
    Function.Injective Y := by
  apply (injective_iff_map_eq_zero Y).2
  intro x hx
  by_contra hne
  have hb := (h x hne 1 0).ne_zero (1, 0)
  exact hb (by simpa using hx)

lemma FreePair.inj₂ {Y Z : Module.End ℚ V} (h : FreePair Y Z) :
    Function.Injective Z := by
  apply (injective_iff_map_eq_zero Z).2
  intro x hx
  by_contra hne
  have hb := (h x hne 0 1).ne_zero (0, 1)
  exact hb (by simpa using hx)

private def retractSpace (Z : Module.End ℚ V) (W : Submodule ℚ V) : ℕ → Submodule ℚ V
  | 0 => W
  | k+1 => W ⊓ (retractSpace Z W k).comap Z

private lemma retractSpace_le (Z : Module.End ℚ V) (W : Submodule ℚ V) (k : ℕ) :
    retractSpace Z W k ≤ W := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact inf_le_left

private lemma retractSpace_mem (Z : Module.End ℚ V) (W : Submodule ℚ V) {k : ℕ} {x : V}
    (hx : x ∈ retractSpace Z W k) {i : ℕ} (hi : i ≤ k) :
    (Z^i) x ∈ W := by
  induction k generalizing i x with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hi, pow_zero]
    exact hx
  | succ k ih =>
    cases i with
    | zero =>
      rw [pow_zero]
      exact hx.1
    | succ i =>
      rw [pow_succ, Module.End.mul_apply]
      exact ih hx.2 (by omega)

private lemma retractSpace_dim (Z : Module.End ℚ V) (hZ : Function.Injective Z)
    (W : Submodule ℚ V) [FiniteDimensional ℚ W]
    {b : ℕ} (h : finrank ℚ (W ⊔ W.map Z : Submodule ℚ V) ≤ finrank ℚ W + b)
    (k : ℕ) : finrank ℚ W ≤ finrank ℚ (retractSpace Z W k) + k * b := by
  induction k with
  | zero => rw [retractSpace, Nat.zero_mul, Nat.add_zero]
  | succ k ih =>
    let A := retractSpace Z W k
    have hAW : A ≤ W := retractSpace_le Z W k
    let _ : FiniteDimensional ℚ A := Submodule.finiteDimensional_of_le hAW
    have hs := A.finrank_sup_add_finrank_inf_eq (W.map Z)
    have hle : A ⊔ W.map Z ≤ W ⊔ W.map Z := sup_le_sup hAW le_rfl
    have hsup := Submodule.finrank_mono hle
    have hi : (retractSpace Z W (k+1)).map Z = A ⊓ W.map Z := by
      rw [retractSpace, inf_comm A, Submodule.map_inf_eq_map_inf_comap]
    have hid : finrank ℚ (retractSpace Z W (k+1)) = finrank ℚ (A ⊓ W.map Z : Submodule ℚ V) := by
      rw [← hi]
      exact (Submodule.equivMapOfInjective Z hZ _).finrank_eq
    rw [← (Submodule.equivMapOfInjective Z hZ W).finrank_eq] at hs
    rw [hid, Nat.succ_mul]
    change finrank ℚ W ≤ finrank ℚ A + k*b at ih
    omega

private def growSpace (Y : Module.End ℚ V) (W : Submodule ℚ V) : ℕ → Submodule ℚ V
  | 0 => W
  | k+1 => W ⊔ (growSpace Y W k).map Y

private lemma le_growSpace (Y : Module.End ℚ V) (W : Submodule ℚ V) (k : ℕ) :
    W ≤ growSpace Y W k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_sup_left

private lemma growSpace_mem (Y : Module.End ℚ V) (W : Submodule ℚ V) (k : ℕ)
    {x : V} (hx : x ∈ W) {i : ℕ} (hi : i ≤ k) :
    (Y^i) x ∈ growSpace Y W k := by
  induction k generalizing i with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hi, pow_zero]
    exact hx
  | succ k ih =>
    cases i with
    | zero =>
      rw [pow_zero]
      exact le_growSpace Y W _ hx
    | succ i =>
      rw [pow_succ', Module.End.mul_apply, growSpace]
      exact Submodule.mem_sup_right (Submodule.mem_map_of_mem (ih (by omega)))

private lemma growSpace_finite (Y : Module.End ℚ V) (W : Submodule ℚ V)
    [FiniteDimensional ℚ W] (k : ℕ) : FiniteDimensional ℚ (growSpace Y W k) := by
  induction k with
  | zero => exact inferInstanceAs (FiniteDimensional ℚ W)
  | succ k ih =>
    rw [growSpace]
    infer_instance

private lemma growSpace_dim (Y : Module.End ℚ V) (hY : Function.Injective Y)
    (W : Submodule ℚ V) [FiniteDimensional ℚ W]
    {b : ℕ} (h : finrank ℚ (W ⊔ W.map Y : Submodule ℚ V) ≤ finrank ℚ W + b)
    (k : ℕ) : finrank ℚ (growSpace Y W k) ≤ finrank ℚ W + k*b := by
  induction k with
  | zero => rw [growSpace, Nat.zero_mul, Nat.add_zero]
  | succ k ih =>
    let A := growSpace Y W k
    let _ : FiniteDimensional ℚ A := growSpace_finite Y W k
    have hW := W.finrank_sup_add_finrank_inf_eq (W.map Y)
    have hA := W.finrank_sup_add_finrank_inf_eq (A.map Y)
    have hle : W ⊓ W.map Y ≤ W ⊓ A.map Y :=
      inf_le_inf_left _ (Submodule.map_mono (le_growSpace Y W k))
    have hm := Submodule.finrank_mono hle
    rw [← (Submodule.equivMapOfInjective Y hY W).finrank_eq] at hW
    rw [← (Submodule.equivMapOfInjective Y hY A).finrank_eq] at hA
    change finrank ℚ A ≤ finrank ℚ W + k*b at ih
    change finrank ℚ (W ⊔ A.map Y : Submodule ℚ V) ≤ _
    rw [Nat.succ_mul]
    omega

/-- If m = dim W exceeds b², at most b dimensions are lost at each of b successive
intersections with inverse images under Z. A surviving nonzero vector then yields
(m+1)(b+1) independent vectors in W + YW + ⋯ + Y^m W, of dimension at most m+mb. -/
theorem FreePair.dim_bound {Y Z : Module.End ℚ V} (h : FreePair Y Z)
    (W : Submodule ℚ V) [FiniteDimensional ℚ W] {b : ℕ}
    (hY : finrank ℚ (W ⊔ W.map Y : Submodule ℚ V) ≤ finrank ℚ W + b)
    (hZ : finrank ℚ (W ⊔ W.map Z : Submodule ℚ V) ≤ finrank ℚ W + b) :
    finrank ℚ W ≤ b*b := by
  by_contra! hm
  have hr := retractSpace_dim Z h.inj₂ W hZ b
  have he : retractSpace Z W b ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hr
    omega
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  let m := finrank ℚ W
  let T := growSpace Y W m
  let _ : FiniteDimensional ℚ T := growSpace_finite Y W m
  let f : Fin (m+1) × Fin (b+1) → T := fun p ↦
    ⟨(Y^p.1.val) ((Z^p.2.val) x), growSpace_mem Y W m
      (retractSpace_mem Z W hx (Nat.le_of_lt_succ p.2.isLt)) (Nat.le_of_lt_succ p.1.isLt)⟩
  have hli : LinearIndependent ℚ f := LinearIndependent.of_comp T.subtype (h x hne m b)
  have hc := hli.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hc
  have hu : finrank ℚ T ≤ m + m*b := growSpace_dim Y h.inj₁ W hY m
  nlinarith

end GreenNeg.Algebra

namespace GreenNeg.Algebra

open Module

variable {V U : Type*} [AddCommGroup V] [AddCommGroup U] {n m b d D E : ℕ}

/-- The whole list is contained in an integral box on a bounded number of generators. -/
def Packed (b D : ℕ) (s : Fin n → V) : Prop :=
  ∃ θ : Fin b → V, ∃ R : Fin n → Fin b → ℤ, (∀ i j, (R i j).natAbs ≤ D) ∧
    ∀ i, s i = ∑ j, R i j • θ j

def mix (M : Fin m → Fin n → ℤ) (s : Fin n → V) (i : Fin m) : V := ∑ k, M i k • s k

lemma mix_map (M : Fin m → Fin n → ℤ) (s : Fin n → V) (f : V →+ U) (i : Fin m) :
    f (mix M s i) = mix M (fun i ↦ f (s i)) i := by
  simp only [mix, map_sum, map_zsmul]

lemma mix_add (M : Fin m → Fin n → ℤ) (s t : Fin n → V) (i : Fin m) :
    mix M (fun i ↦ s i + t i) i = mix M s i + mix M t i := by
  simp only [mix, smul_add, Finset.sum_add_distrib]

lemma mix_sub (M : Fin m → Fin n → ℤ) (s t : Fin n → V) (i : Fin m) :
    mix M (fun i ↦ s i - t i) i = mix M s i - mix M t i := by
  simp only [mix, smul_sub, Finset.sum_sub_distrib]

lemma packed_mix (M : Fin m → Fin b → ℤ) (s : Fin b → V)
    (h : ∀ i, ∑ j, (M i j).natAbs ≤ D) : Packed b D (mix M s) := by
  refine ⟨s, M, fun i j ↦ ?_, fun _ ↦ rfl⟩
  exact (Finset.single_le_sum (f := fun k ↦ (M i k).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans (h i)

lemma Packed.zero (b D : ℕ) : Packed b D (fun _ : Fin n ↦ (0 : V)) :=
  ⟨fun _ ↦ 0, fun _ _ ↦ 0, by simp, by simp⟩

variable {s t : Fin n → V}

lemma Packed.mono_height (hs : Packed b D s) (h : D ≤ E) : Packed b E s := by
  obtain ⟨θ, R, hR, hθ⟩ := hs
  exact ⟨θ, R, fun i j ↦ (hR i j).trans h, hθ⟩

lemma Packed.add (hs : Packed b D s) (ht : Packed d D t) :
    Packed (b + d) D (fun i ↦ s i + t i) := by
  obtain ⟨θ, R, hR, hθ⟩ := hs
  obtain ⟨θ', R', hR', hθ'⟩ := ht
  refine ⟨Fin.append θ θ', fun i ↦ Fin.append (R i) (R' i), ?_, ?_⟩
  · intro i j
    refine Fin.addCases ?_ ?_ j
    · intro k
      simp only [Fin.append_left]
      exact hR i k
    · intro k
      simp only [Fin.append_right]
      exact hR' i k
  · intro i
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, hθ, hθ']

lemma Packed.mono_size (hs : Packed b D s) (h : b ≤ d) : Packed d D s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using hs.add (Packed.zero (V := V) k D)

lemma Packed.mono (hs : Packed b D s) (hb : b ≤ d) (hD : D ≤ E) :
    Packed d E s := (hs.mono_size hb).mono_height hD

lemma Packed.map (hs : Packed b D s) (f : V →+ U) :
    Packed b D (fun i ↦ f (s i)) := by
  obtain ⟨θ,R,hR,hs'⟩ := hs
  refine ⟨fun j ↦ f (θ j), R, hR, fun i ↦ ?_⟩
  simp only [hs', map_sum, map_zsmul]

lemma Packed.neg (hs : Packed b D s) : Packed b D (fun i ↦ -s i) :=
  hs.map (-AddMonoidHom.id V)

lemma Packed.sub (hs : Packed b D s) (ht : Packed d D t) :
    Packed (b+d) D (fun i ↦ s i - t i) := by
  simpa only [sub_eq_add_neg] using hs.add ht.neg

lemma Packed.congr (hs : Packed b D s) (h : ∀ i, s i = t i) : Packed b D t :=
  funext h ▸ hs

lemma Packed.mix (hs : Packed b D s) (M : Fin m → Fin n → ℤ)
    (h : ∀ i, ∑ j, (M i j).natAbs ≤ E) : Packed b (E * D) (mix M s) := by
  obtain ⟨θ,R,hR,hs'⟩ := hs
  refine ⟨θ, fun i j ↦ ∑ k, M i k * R k j, ?_, ?_⟩
  · intro i j
    refine (Int.natAbs_sum_le _ _).trans ?_
    apply le_trans _ (Nat.mul_le_mul_right D (h i))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦ by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ (hR k j)
  · intro i
    change (∑ k, M i k • s k) = _
    simp only [hs', Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]

section Rank

variable [Module ℚ V]

noncomputable def listSpan (s : Fin n → V) : Submodule ℚ V :=
  Submodule.span ℚ (Set.range s)

instance finite_listSpan (s : Fin n → V) : FiniteDimensional ℚ (listSpan s) :=
  FiniteDimensional.span_of_finite _ (Set.finite_range s)

lemma mem_listSpan (s : Fin n → V) (i : Fin n) : s i ∈ listSpan s :=
  Submodule.subset_span (Set.mem_range_self i)

lemma listSpan_le {W : Submodule ℚ V} (h : ∀ i, s i ∈ W) : listSpan s ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact h i

lemma map_listSpan_le {W : Submodule ℚ V} (f : V →ₗ[ℚ] V) (h : ∀ i, f (s i) ∈ W) :
    (listSpan s).map f ≤ W :=
  Submodule.map_le_iff_le_comap.mpr (listSpan_le fun i ↦ h i)

lemma mix_mem (M : Fin m → Fin n → ℤ) (s : Fin n → V) (i : Fin m) :
    mix M s i ∈ listSpan s := by
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  exact (listSpan s).toAddSubgroup.zsmul_mem (mem_listSpan s j) (M i j)

lemma Packed.rank (hs : Packed b D s) : finrank ℚ (listSpan s) ≤ b := by
  obtain ⟨θ,R,hR,hs'⟩ := hs
  have hle : listSpan s ≤ listSpan θ :=
    listSpan_le fun i ↦ (hs' i).symm ▸ mix_mem R θ i
  have hr : finrank ℚ (listSpan θ) ≤ Fintype.card (Fin b) := finrank_range_le_card θ
  rw [Fintype.card_fin] at hr
  exact (Submodule.finrank_mono hle).trans hr

end Rank

end GreenNeg.Algebra

namespace GreenNeg.Algebra

open Module
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]
variable {n b D : ℕ}

lemma linearLifting (f : V →ₗ[ℚ] U) :
    ∃ g : U →ₗ[ℚ] V, ∀ x, f (g (f x)) = f x := by
  obtain ⟨p,hp⟩ := f.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr f.range.subtype_injective)
  obtain ⟨i,hi⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  refine ⟨i.comp p, fun x ↦ ?_⟩
  have he : p (f x) = f.rangeRestrict x := LinearMap.congr_fun hp (f.rangeRestrict x)
  rw [LinearMap.comp_apply, he]
  exact congrArg Subtype.val (LinearMap.congr_fun hi (f.rangeRestrict x))

private lemma liftTerms (B : Submodule ℚ V) (L : Fin 3 → Module.End ℚ V) :
    ∃ g : Fin 3 → Module.End ℚ V,
      (∀ j, ∀ x ∈ B, g j x = 0) ∧
      (∀ x j, L j (x - ∑ k, g k (L k x)) ∈ B) := by
  let f : V →ₗ[ℚ] (Fin 3 → V ⧸ B) := LinearMap.pi fun j ↦ B.mkQ.comp (L j)
  obtain ⟨p,hp⟩ := linearLifting f
  let g (j : Fin 3) : Module.End ℚ V :=
    p.comp ((LinearMap.single ℚ (fun _ : Fin 3 ↦ V ⧸ B) j).comp B.mkQ)
  refine ⟨g, ?_, ?_⟩
  · intro j x hx
    have hb : B.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero B).mpr hx
    simp only [g, LinearMap.comp_apply, hb, map_zero]
  · intro x j
    have hs : (∑ k, g k (L k x)) = p (f x) := by
      simp only [g, LinearMap.comp_apply, LinearMap.single_apply, ← map_sum]
      congr 1
      ext k
      rw [Finset.sum_apply]
      exact Fintype.sum_pi_single k (fun j ↦ B.mkQ (L j x))
    rw [hs]
    have hf : f (x - p (f x)) = 0 := by rw [map_sub, hp, sub_self]
    exact (Submodule.Quotient.mk_eq_zero B).mp (congrFun hf j)

private lemma span_step_bound (s : Fin n → V)
    (T Y : Module.End ℚ V) (M M' : Fin n → Fin n → ℤ)
    (h : Packed b D (fun i ↦ s i - T (mix M s i)))
    (h' : Packed b D (fun i ↦ Y (s i) - T (mix M' s i))) :
    finrank ℚ (listSpan s ⊔ (listSpan s).map Y : Submodule ℚ V) ≤
      finrank ℚ (listSpan s) + (b+b) := by
  let B := (listSpan s).map T
  let A := listSpan (fun i ↦ s i - T (mix M s i))
  let A' := listSpan (fun i ↦ Y (s i) - T (mix M' s i))
  have hle : listSpan s ⊔ (listSpan s).map Y ≤ B ⊔ A ⊔ A' := by
    refine sup_le (listSpan_le fun i ↦ ?_) (map_listSpan_le Y fun i ↦ ?_)
    · apply Submodule.mem_sup_left
      exact Submodule.mem_sup.mpr ⟨_, Submodule.mem_map_of_mem (mix_mem M s i), _,
        mem_listSpan (fun i ↦ s i - T (mix M s i)) i, add_sub_cancel _ _⟩
    · exact Submodule.mem_sup.mpr ⟨_, Submodule.mem_sup_left
        (Submodule.mem_map_of_mem (mix_mem M' s i)), _,
        mem_listSpan (fun i ↦ Y (s i) - T (mix M' s i)) i, add_sub_cancel _ _⟩
  have hB : finrank ℚ B ≤ finrank ℚ (listSpan s) := Submodule.finrank_map_le _ _
  have hA : finrank ℚ A ≤ b := h.rank
  have hA' : finrank ℚ A' ≤ b := h'.rank
  have hu := B.finrank_sup_add_finrank_inf_eq A
  have hv := (B ⊔ A : Submodule ℚ V).finrank_sup_add_finrank_inf_eq A'
  exact (Submodule.finrank_mono hle).trans (by omega)

private lemma rank_drop (B : Submodule ℚ V) [FiniteDimensional ℚ B]
    {L : Fin 3 → Module.End ℚ V} (hL : L 0 = 1) (hf : FreePair (L 1) (L 2))
    (v : Fin n → V) (h : ∀ i j, L j (v i) ∈ B) :
    finrank ℚ (listSpan v) ≤ finrank ℚ B - 1 := by
  have hle : listSpan v ≤ B := listSpan_le fun i ↦ by simpa [hL] using h i 0
  rcases hle.eq_or_lt with heq|hlt
  · have he : ∀ j, (listSpan v).map (L j) ≤ listSpan v :=
      fun j ↦ map_listSpan_le (L j) fun i ↦ heq.symm ▸ h i j
    have hz := hf.dim_bound (listSpan v) (b := 0)
        (by rw [sup_eq_left.mpr (he 1), Nat.add_zero])
        (by rw [sup_eq_left.mpr (he 2), Nat.add_zero])
    omega
  · have := Submodule.finrank_lt_finrank_of_lt hlt
    omega

/-- Lift the three observations of s modulo B = T(span(s-u)). The lift uses only
the already packed u and the three packed errors. The new residual and its two
images lie in B, so its rank drops unless it has already reached zero. -/
private lemma packed_step (s u : Fin n → V)
    {L : Fin 3 → Module.End ℚ V} (hL : L 0 = 1) (hf : FreePair (L 1) (L 2))
    (T : Module.End ℚ V)
    (M : Fin 3 → Fin n → Fin n → ℤ) (hM : ∀ j i, ∑ k, (M j i k).natAbs ≤ D)
    (h : ∀ j, Packed b D (fun i ↦ L j (s i) - T (mix (M j) s i)))
    {A d : ℕ} (hA : 1 ≤ A) (hu : Packed d A u) :
    ∃ u' : Fin n → V, Packed ((d+b)+(d+b)+(d+b)) (D*A) u' ∧
      finrank ℚ (listSpan (fun i ↦ s i - u' i)) ≤
        finrank ℚ (listSpan (fun i ↦ s i - u i)) - 1 := by
  let W := listSpan (fun i ↦ s i - u i)
  let B := W.map T
  obtain ⟨g,hg,hg'⟩ := liftTerms B L
  let u' := fun i ↦ ∑ k, g k (L k (s i))
  refine ⟨u', ?_, ?_⟩
  · have hj : ∀ j, Packed (d+b) (D*A) (fun i ↦ g j (L j (s i))) := by
      intro j
      have hpacked := ((hu.mix (M j) (hM j)).map T.toAddMonoidHom).add
        ((h j).mono_height (show D ≤ D*A by simpa using Nat.mul_le_mul_left D hA))
      apply (hpacked.map (g j).toAddMonoidHom).congr
      intro i
      change g j (T (mix (M j) u i) + (L j (s i) - T (mix (M j) s i))) = _
      have hnull := hg j _ (Submodule.mem_map_of_mem (mix_mem (M j) (fun i ↦ s i - u i) i))
      rw [mix_sub, map_sub, map_sub, sub_eq_zero] at hnull
      rw [map_add, map_sub, hnull, add_sub_cancel]
    exact (((hj 0).add (hj 1)).add (hj 2)).congr fun i ↦
      (Fin.sum_univ_three (fun k ↦ g k (L k (s i)))).symm
  · exact (rank_drop B hL hf _ (fun i ↦ hg' (s i))).trans
      (Nat.sub_le_sub_right (Submodule.finrank_map_le T W) _)

def growth (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (growth b k+b)+(growth b k+b)+(growth b k+b)

def numSteps (b : ℕ) : ℕ := (b+b)*(b+b)

def numGen (b : ℕ) : ℕ := growth b (numSteps b)

/-- Initial rank is at most (2b)². Each rank reduction multiplies the coefficient
bound by D, giving a height estimate uniform in the length of the list. -/
theorem packed_of_equations (s : Fin n → V)
    {L : Fin 3 → Module.End ℚ V} (hL : L 0 = 1) (hf : FreePair (L 1) (L 2))
    (T : Module.End ℚ V)
    (M : Fin 3 → Fin n → Fin n → ℤ) (hM : ∀ j i, ∑ k, (M j i k).natAbs ≤ D)
    (hD : 1 ≤ D)
    (h : ∀ j, Packed b D (fun i ↦ L j (s i) - T (mix (M j) s i))) :
    Packed (numGen b) (D ^ numSteps b) s := by
  have h0 := h 0
  rw [hL] at h0
  have hr : finrank ℚ (listSpan s) ≤ numSteps b :=
    hf.dim_bound (listSpan s)
      (span_step_bound s T _ _ _ h0 (h 1)) (span_step_bound s T _ _ _ h0 (h 2))
  have aux : ∀ k, ∃ u : Fin n → V, Packed (growth b k) (D^k) u ∧
      finrank ℚ (listSpan (fun i ↦ s i - u i)) ≤ numSteps b - k := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ ↦ 0, Packed.zero _ _, ?_⟩
      have hzero : (fun i ↦ s i - (0 : V)) = s := funext fun i ↦ sub_zero _
      rw [hzero, Nat.sub_zero]
      exact hr
    | succ k ih =>
      obtain ⟨u,hu,hrank⟩ := ih
      obtain ⟨u',hu',hrank'⟩ := packed_step s u hL hf T M hM h
        (Nat.one_le_pow k D hD) hu
      refine ⟨u', ?_, by omega⟩
      rw [pow_succ', growth]
      exact hu'
  obtain ⟨u,hu,hrank⟩ := aux (numSteps b)
  have heq : listSpan (fun i ↦ s i - u i) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  refine hu.congr fun i ↦ ?_
  have hx := mem_listSpan (fun i ↦ s i - u i) i
  rw [heq, Submodule.mem_bot, sub_eq_zero] at hx
  exact hx.symm

end GreenNeg.Algebra
