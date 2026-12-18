import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part004

-- WeightedGram
section
open Finset
namespace Seven
noncomputable section

variable {Y X : Type*} [Fintype Y] [Fintype X]

/-- The row weight is nonnegative both entrywise and as a quadratic form. -/
structure PositiveWeight (w : Y → Y → ℝ) : Prop where
  nonneg : ∀ y z, 0 ≤ w y z
  symm : ∀ y z, w y z = w z y
  psd : ∀ f : Y → ℝ, 0 ≤ ∑ y, ∑ z, w y z * (f y * f z)

def wForm (w : Y → Y → ℝ) (f g : Y → ℝ) := ∑ y, ∑ z, w y z * (f y * g z)

def rowGram (G F : Y → X → ℝ) (y z : Y) := ∑ i, G y i * F z i

def gramMixed (w : Y → Y → ℝ) (G F : Y → X → ℝ) : ℝ :=
  ∑ y, ∑ z, w y z * (rowGram G F y z)^2

def gramEnergy (w : Y → Y → ℝ) (F : Y → X → ℝ) := gramMixed w F F

def gramTest (w : Y → Y → ℝ) (G F : Y → X → ℝ) :=
  ∑ y, ∑ z, w y z * (rowGram G F y z * rowGram F F y z)

variable {w : Y → Y → ℝ}

lemma PositiveWeight.form_symm (h : PositiveWeight w) (f g : Y → ℝ) :
    wForm w f g = wForm w g f := by
  unfold wForm
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by rw [h.symm y z, mul_comm (f y)]

lemma PositiveWeight.young (h : PositiveWeight w) (f g : Y → ℝ) (a : ℝ) :
    2*a*wForm w f g ≤ wForm w f f + a^2 * wForm w g g := by
  have ht : 0 ≤ wForm w f f + a^2 * wForm w g g - a * wForm w f g - a * wForm w g f := by
    refine (h.psd (fun i => f i - a * g i)).trans_eq ?_
    unfold wForm
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h.form_symm g f] at ht
  linarith

lemma gram_dual (w : Y → Y → ℝ) (G F : Y → X → ℝ) :
    gramMixed w G F = ∑ i, ∑ j,
      wForm w (fun y => G y i * G y j) (fun z => F z i * F z j) := by
  unfold gramMixed rowGram wForm
  simp only [sq, sum_mul_sum]
  simp only [mul_sum]
  simp only [← Fintype.sum_prod_type' (α₁ := X) (α₂ := X),
    ← Fintype.sum_prod_type' (α₁ := Y) (α₂ := Y)]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma PositiveWeight.mixed (h : PositiveWeight w) (G F : Y → X → ℝ) (a : ℝ) :
    2*a*gramMixed w G F ≤ gramEnergy w G + a^2 * gramEnergy w F := by
  unfold gramEnergy
  rw [gram_dual, gram_dual w G G, gram_dual w F F]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    h.young (fun y => G y i * G y j) (fun z => F z i * F z j) a

lemma PositiveWeight.energy_nonneg (h : PositiveWeight w) (F : Y → X → ℝ) :
    0 ≤ gramEnergy w F := by
  unfold gramEnergy gramMixed
  exact sum_nonneg fun y _ => sum_nonneg fun z _ => mul_nonneg (h.nonneg y z) (sq_nonneg _)

lemma PositiveWeight.test (h : PositiveWeight w) (G F : Y → X → ℝ) (t : ℝ) :
    4*t^3*gramTest w G F ≤ gramEnergy w G + 3*t^4*gramEnergy w F := by
  have ht : 2*t*gramTest w G F ≤ gramMixed w G F + t^2*gramEnergy w F := by
    unfold gramTest gramEnergy gramMixed
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
    have hn := mul_nonneg (h.nonneg y z) (sq_nonneg (rowGram G F y z - t * rowGram F F y z))
    linarith only [hn]
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg t), h.mixed G F (t^2)]

lemma PositiveWeight.test_sum {ι : Type*} (h : PositiveWeight w)
    (s : Finset ι) (G : ι → Y → X → ℝ) (F : Y → X → ℝ) (t : ℝ) :
    4*t^3*gramTest w (∑ i ∈ s, G i) F ≤
      (∑ i ∈ s, gramEnergy w (G i)) + s.card * (3*t^4*gramEnergy w F) := by
  have he : gramTest w (∑ i ∈ s, G i) F = ∑ i ∈ s, gramTest w (G i) F := by
    unfold gramTest
    have hg (y z : Y) : rowGram (∑ i ∈ s, G i) F y z = ∑ i ∈ s, rowGram (G i) F y z := by
      simp only [rowGram, Finset.sum_apply, sum_mul]
      rw [sum_comm]
    simp only [hg, sum_mul, mul_sum]
    rw [sum_comm (s := s)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he, mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  exact sum_le_sum fun i _ => h.test (G i) F t

lemma gramTest_add (w : Y → Y → ℝ) (G G' F : Y → X → ℝ) :
    gramTest w (G+G') F = gramTest w G F + gramTest w G' F := by
  simp only [gramTest, rowGram, Pi.add_apply, add_mul, mul_add, sum_add_distrib]

lemma gramTest_smul (w : Y → Y → ℝ) (G F : Y → X → ℝ) (r : ℝ) :
    gramTest w (r • G) F = r * gramTest w G F := by
  have he (y z) : rowGram (r • G) F y z = r * rowGram G F y z := by
    simp only [rowGram, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
  unfold gramTest
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun z _ => by rw [he]; ring

lemma PositiveWeight.positive_one (Y : Type*) [Fintype Y] :
    PositiveWeight (fun _ _ : Y => (1:ℝ)) := by
  refine ⟨fun _ _ => zero_le_one, fun _ _ => rfl, fun f => ?_⟩
  simp only [one_mul, ← mul_sum, ← sum_mul]
  exact mul_self_nonneg _

lemma PositiveWeight.split {ι : Type*} [Fintype ι] [DecidableEq ι] (h : PositiveWeight w)
    (c : Y → ι) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    PositiveWeight (fun y z => (if c y = c z then 1 else a) * w y z) := by
  refine ⟨fun y z => mul_nonneg (by split <;> positivity) (h.nonneg y z),?_,?_⟩
  · intro y z
    rw [h.symm y z]
    by_cases ht : c y = c z
    · simp [ht]
    simp [ht,Ne.symm ht]
  intro f
  let g (i : ι) (y : Y) := if i = c y then f y else 0
  have he (y z) :
      (if c y = c z then 1 else a) * w y z * (f y * f z) =
       a * (w y z * (f y * f z)) + (1-a) * ∑ i, w y z * (g i y * g i z) := by
    simp [g, ite_mul, mul_ite]
    split
    · next ht => rw [ite_eq_left ht.symm]; ring
    · next ht => rw [ite_eq_right (Ne.symm ht)]; ring
  simp_rw [he, sum_add_distrib, ← mul_sum]
  refine add_nonneg (mul_nonneg ha (h.psd f)) (mul_nonneg (sub_nonneg.mpr ha') ?_)
  have hh := sum_nonneg (s := univ) fun i _ => h.psd (g i)
  rw [sum_comm] at hh
  refine hh.trans_eq ?_
  exact sum_congr rfl fun _ _ => by simp only [mul_sum]; exact sum_comm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def colBlock (t : X → ι) (u : ι) (F : Y → X → ℝ) : Y → X → ℝ :=
  fun y i => if t i = u then F y i else 0

def rowMatch (s : Y → ι) (t : X → ι) (F : Y → X → ℝ) : Y → X → ℝ :=
  fun y i => if t i = s y then F y i else 0

lemma PositiveWeight.col_blocks (h : PositiveWeight w) (t : X → ι) (F : Y → X → ℝ) :
    ∑ u, gramEnergy w (colBlock t u F) ≤ gramEnergy w F := by
  let g (i j : X) (y : Y) := F y i * F y j
  have hh (i j : X) :
      (∑ u : ι, wForm w
        (fun y => colBlock t u F y i * colBlock t u F y j)
        (fun y => colBlock t u F y i * colBlock t u F y j)) ≤
        wForm w (g i j) (g i j) := by
    rw [sum_eq_single (t i)]
    · by_cases he : t j = t i
      · simp [g,colBlock,he]
      · have hz := h.psd (g i j)
        simpa [wForm,colBlock,he] using hz
    · intro u _ hu
      simp [wForm, colBlock, Ne.symm hu]
    · simp
  simp only [gramEnergy, gram_dual]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun j _ => hh i j

structure Coordinate (s : Y → ι) (write : Y → ι → Y) : Prop where
  read : ∀ y u, s (write y u) = u
  same : ∀ y, write y (s y) = y
  last : ∀ y u v, write (write y u) v = write y v

namespace Coordinate

variable {s : Y → ι} {write : Y → ι → Y}

omit [DecidableEq ι] [Fintype ι] [Fintype Y] in
def swap (h : Coordinate s write) : Y × ι ≃ Y × ι where
  toFun z := (write z.1 z.2,s z.1)
  invFun z := (write z.1 z.2,s z.1)
  left_inv z := by simp [h.read, h.last, h.same]
  right_inv z := by simp [h.read, h.last, h.same]

omit [DecidableEq ι] in
lemma pass (h : Coordinate s write) (g : Y → ℝ) :
    (∑ y, ∑ u, g (write y u)) = (Fintype.card ι:ℝ) * ∑ y, g y := by
  calc
    _ = ∑ y, ∑ _u : ι, g y := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv h.swap _ _ fun _ => rfl
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]

omit [DecidableEq ι] in
lemma pass_two (h : Coordinate s write) (g : Y → Y → ℝ) :
    (∑ y, ∑ z, ∑ u, ∑ v, g (write y u) (write z v)) =
      (Fintype.card ι:ℝ)^2 * ∑ y, ∑ z, g y z := by
  have he (y : Y) :
      (∑ z, ∑ u, ∑ v, g (write y u) (write z v)) =
        Fintype.card ι * ∑ u, ∑ z, g (write y u) z := by
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun u _ => h.pass (g (write y u))
  simp_rw [he, ← mul_sum]
  rw [h.pass (fun y => ∑ z, g y z), sq, mul_assoc]

def link (s : Y → ι) (a : ℝ) (w : Y → Y → ℝ) (y z : Y) :=
  (if s y = s z then 1 else a) * w y z

set_option maxHeartbeats 550000 in
lemma match_bound (h : Coordinate s write) (hw : PositiveWeight w)
    (hw' : ∀ y z u v, w (write y u) (write z v) = w y z)
    (t : X → ι) (F : Y → X → ℝ) (hf : ∀ y u, F (write y u) = F y) (a : ℝ) :
    (Fintype.card ι:ℝ)^2 * gramEnergy (link s a w) (rowMatch s t F) ≤ gramEnergy w F := by
  let G := rowMatch s t F
  have hx (y z : Y) (u : ι) :
      (∑ v, link s a w (write y u) (write z v) *
        rowGram G G (write y u) (write z v)^2) =
      w y z * rowGram (colBlock t u F) (colBlock t u F) y z ^ 2 := by
    rw [sum_eq_single u]
    · simp [link, h.read, hw', rowGram, G, colBlock, rowMatch, hf]
    · intro v _ hv
      have hz : rowGram G G (write y u) (write z v) = 0 := by
        refine sum_eq_zero fun i _ => ?_
        simp only [G, rowMatch, h.read]
        by_cases hi : t i = u
        · simp [hi,Ne.symm hv]
        simp [hi]
      rw [hz]
      simp
    · simp
  apply le_trans _ (hw.col_blocks t F)
  unfold gramEnergy gramMixed
  rw [← h.pass_two (fun y z => link s a w y z * rowGram G G y z^2)]
  simp_rw [hx]
  rw [sum_comm (s := (univ : Finset ι))]
  exact le_of_eq (sum_congr rfl fun _ _ => sum_comm)

end Coordinate

omit [Fintype ι] [DecidableEq ι] in
lemma gramMixed_comm (h : PositiveWeight w) (F G : Y → X → ℝ) :
    gramMixed w F G = gramMixed w G F := by
  rw [gram_dual, gram_dual w G F]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => h.form_symm _ _

def rowFactor (a : Y → ℝ) (F : Y → X → ℝ) : Y → X → ℝ := fun y i => a y * F y i

lemma PositiveWeight.reduce (h : PositiveWeight w) (F : Y → X → ℝ) (a : Y → ℝ)
    (ha : ∀ y, |a y| ≤ 1) : gramEnergy w (rowFactor a F) ≤ gramEnergy w F := by
  have he (y z) : rowGram (rowFactor a F) (rowFactor a F) y z =
      a y * a z * rowGram F F y z := by
    unfold rowGram
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by unfold rowFactor; ring
  refine sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
  rw [he, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (h.nonneg _ _)
  apply mul_le_of_le_one_left (sq_nonneg _)
  rw [← sq_abs, abs_mul]
  exact pow_le_one₀ (by positivity)
    ((mul_le_mul (ha _) (ha _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))

namespace Coordinate
variable {s : Y → ι} {write : Y → ι → Y} [Nonempty ι]

def average (write : Y → ι → Y) (F : Y → X → ℝ) (y : Y) (i : X) :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ u, F (write y u) i

omit [DecidableEq ι] [Nonempty ι] [Fintype Y] [Fintype X] in
lemma average_const (h : Coordinate s write) (F : Y → X → ℝ) (y : Y) (u : ι) :
    average write F (write y u) = average write F y := by
  funext i
  simp only [average, h.last]

omit [DecidableEq ι] [Fintype Y] in
lemma gram_average (F G : Y → X → ℝ) (y z : Y) :
    (Fintype.card ι : ℝ) * rowGram (average write F) G y z ^ 2 ≤
      ∑ u, rowGram F G (write y u) z ^ 2 := by
  have he : rowGram (average write F) G y z =
      (Fintype.card ι:ℝ)⁻¹ * ∑ u, rowGram F G (write y u) z := by
    simp only [rowGram, average, mul_assoc, sum_mul, ← mul_sum]
    congr 1
    exact sum_comm
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ))
    (fun u => rowGram F G (write y u) z)
  simp only [one_pow, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at hh
  rw [he, mul_pow, inv_pow]
  field_simp
  exact hh

omit [DecidableEq ι] in
lemma contract_mixed (h : Coordinate s write) (hw : PositiveWeight w)
    (hw' : ∀ y z u v, w (write y u) (write z v) = w y z) (F G : Y → X → ℝ) :
    gramMixed w (average write F) G ≤ gramMixed w F G := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card ι:ℝ))
  unfold gramMixed
  rw [← h.pass (fun y => ∑ z, w y z * rowGram F G y z ^ 2), mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [sum_comm (s := (univ : Finset ι)), mul_sum]
  refine sum_le_sum fun z _ => ?_
  have hi (u : ι) : w (write y u) z = w y z := by
    simpa only [h.same] using hw' y z u (s z)
  simp only [hi, ← mul_sum]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (gram_average F G y z) (hw.nonneg _ _)

omit [DecidableEq ι] in
lemma contract (h : Coordinate s write) (hw : PositiveWeight w)
    (hw' : ∀ y z u v, w (write y u) (write z v) = w y z) (F : Y → X → ℝ) :
    gramEnergy w (average write F) ≤ gramEnergy w F := by
  apply (h.contract_mixed hw hw' F (average write F)).trans
  rw [gramMixed_comm hw]
  exact h.contract_mixed hw hw' F F

theorem match_loss (h : Coordinate s write) (hw : PositiveWeight w)
    (hw' : ∀ y z u v, w (write y u) (write z v) = w y z)
    (t : X → ι) (F : Y → X → ℝ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hn : 1 ≤ (Fintype.card ι : ℝ) * a)
    (b : Y → ℝ) (hb : ∀ y, |b y| ≤ 1) :
    (Fintype.card ι : ℝ) * gramEnergy (link s a w)
        (rowFactor b (rowMatch s t (average write F))) ≤
      gramEnergy (link s a w) F := by
  have hl : PositiveWeight (link s a w) := hw.split s ha ha'
  have hw0 := hl.energy_nonneg (rowMatch s t (average write F))
  apply (mul_le_mul_of_nonneg_left (hl.reduce _ b hb) (Nat.cast_nonneg _)).trans
  apply le_trans _ (show a * gramEnergy w F ≤ gramEnergy (link s a w) F from ?_)
  · apply le_trans _ (mul_le_mul_of_nonneg_left
      ((h.match_bound hw hw' t (average write F) (h.average_const F) a).trans
      (h.contract hw hw' F)) ha)
    rw [← mul_assoc, sq, mul_comm a, mul_assoc (Fintype.card ι : ℝ)
      (Fintype.card ι : ℝ) a]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) hn) hw0
  unfold gramEnergy gramMixed
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [← mul_assoc, link]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (by split <;> first | assumption | exact le_rfl) (hw.nonneg _ _)

end Coordinate

end
end Seven
end

-- SkewAverage
section
open Finset
namespace Seven
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def bias (z : ι) (r : ℝ) (i : ι) := if i = z then 1 else r

lemma bias_sum (z : ι) (r : ℝ) (x : ι → ℝ) :
    (∑ i, bias z r i * x i) = r * (∑ i, x i) + (1-r) * x z := by
  have he (i : ι) : bias z r i * x i = r * x i + if i = z then (1-r)*x z else 0 := by
    by_cases hi : i = z
    · simp [bias,hi]; ring
    simp [bias,hi]
  simp_rw [he, sum_add_distrib, ← mul_sum]
  simp

lemma bias_sq_sum (z : ι) (r : ℝ) (x : ι → ℝ) :
    (∑ i, bias z r i ^ 2 * x i) = r^2 * (∑ i, x i) + (1-r^2) * x z := by
  rw [← bias_sum z (r^2) x]
  exact sum_congr rfl fun i _ => by simp only [bias]; split <;> simp

set_option maxHeartbeats 500000 in
lemma bias_skew (z : ι) (r ε : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (he : 0 ≤ ε)
    (hq : 1 ≤ ε^2 * (Fintype.card ι : ℝ) * r^2) (x : ι → ℝ) :
    (∑ i, bias z r i * x i)^2 ≤
      (∑ i, bias z r i ^ 2 * x i) * (∑ i, x i) +
      ε * (Fintype.card ι:ℝ) * ∑ i, (bias z r i * x i)^2 := by
  let q : ℝ := Fintype.card ι
  let S : ℝ := ∑ i ∈ univ.erase z, x i
  let X : ℝ := ∑ i, (bias z r i * x i)^2
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  have hx : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have hz : x z ^ 2 ≤ X := by
    simpa only [X,bias,ite_true,one_mul] using
      single_le_sum (s := univ) (f := fun i => (bias z r i * x i)^2)
        (fun _ _ => sq_nonneg _) (mem_univ z)
  have hs : (r*S)^2 ≤ q * X := by
    have hh : r*S = ∑ i ∈ univ.erase z, (1:ℝ) * (bias z r i * x i) := by
      unfold S
      rw [mul_sum]
      exact sum_congr rfl fun i hi => by simp [bias,(mem_erase.mp hi).1]
    rw [hh]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    refine mul_le_mul ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun _ _ _ => sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _) hq0
    simp [q]
  have hr0 : 0 < r := lt_of_le_of_ne hr (by rintro h; rw [← h] at hq; norm_num at hq)
  have hprod : -(x z*S) ≤ ε*q*X := by
    apply le_of_mul_le_mul_left _ hr0
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ = x z ^ 2 * (r*S)^2 := by ring
      _ ≤ X * (q*X) := mul_le_mul hz hs (sq_nonneg _) hx
      _ ≤ (ε^2 * q * r^2) * (X * (q*X)) := le_mul_of_one_le_left (by positivity) hq
      _ = _ := by ring
  have hh : (1-r)^2 * (-(x z*S)) ≤ ε*q*X :=
    (mul_le_mul_of_nonneg_left hprod (sq_nonneg _)).trans
      (mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (sub_nonneg.mpr hr') (by linarith)))
  rw [bias_sum,bias_sq_sum,← sum_erase_add _ x (mem_univ z)]
  change (r * (S + x z) + (1-r) * x z)^2 ≤
    (r^2 * (S + x z) + (1-r^2) * x z) * (S + x z) + ε*q*X
  linarith only [hh]

namespace Coordinate

variable {Y : Type*} [Fintype Y] {s : Y → ι} {write : Y → ι → Y} [Nonempty ι]

def mean (write : Y → ι → Y) (f : Y → ℝ) (y : Y) : ℝ :=
  (Fintype.card ι:ℝ)⁻¹ * ∑ u, f (write y u)

omit [DecidableEq ι] [Nonempty ι] [Fintype Y] in
lemma mean_const (h : Coordinate s write) (f : Y → ℝ) (y : Y) (u : ι) :
    mean write f (write y u) = mean write f y := by
  simp only [mean,h.last]

omit [DecidableEq ι] in
lemma mean_scalar (h : Coordinate s write) (f g : Y → ℝ) :
    (Fintype.card ι:ℝ)^2 * (∑ y, f y * mean write g y) =
      ∑ y, (∑ u, f (write y u)) * (∑ v, g (write y v)) := by
  rw [sq,mul_assoc,← h.pass (fun y => f y * mean write g y),mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [h.mean_const, ← sum_mul]
  unfold mean
  field_simp

lemma mean_skew (h : Coordinate s write)
    (t : Y → ℝ) (f : Y → ℝ) (z : ι) (r ε : ℝ)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (he : 0 ≤ ε)
    (hq : 1 ≤ ε^2 * (Fintype.card ι : ℝ) * r^2)
    (ht : ∀ y, ∃ b, ∀ i, t (write y i) = bias z r i * b) :
    (∑ y, (t y * f y) * mean write (fun x => t x * f x) y) ≤
      (∑ y, t y ^ 2 * f y * mean write f y) + ε * ∑ y, (t y * f y)^2 := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card ι:ℝ)^2)
  rw [h.mean_scalar (fun y => t y * f y), mul_add,
    h.mean_scalar (fun y => t y ^ 2 * f y), mul_left_comm _ ε, sq, mul_assoc,
    ← h.pass (fun y => (t y * f y)^2), ← mul_assoc ε, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  obtain ⟨b,hb⟩ := ht y
  have hh := mul_le_mul_of_nonneg_left
    (bias_skew z r ε hr hr' he hq (fun i => f (write y i))) (sq_nonneg b)
  have h1 (i) : t (write y i) * f (write y i) = b * (bias z r i * f (write y i)) := by
    rw [hb]; ring
  have h2 (i) : t (write y i)^2 * f (write y i) = b^2 * (bias z r i ^ 2 * f (write y i)) := by
    rw [hb]; ring
  have h3 (i) : (b * (bias z r i * f (write y i)))^2 =
      b^2 * (bias z r i * f (write y i))^2 := mul_pow _ _ _
  simp only [h1, h2, h3, ← mul_sum]
  linarith only [hh]

end Coordinate

end
end Seven
end

-- RowBias
section
open scoped Classical
open Finset Function

namespace Seven
noncomputable section

variable {P : Type*} (F : P → Type*) [∀ p, AddCommGroup (F p)]

def rowWrite (p : P) (x : SieveRow F) (u : AddChar (F p) ℂ) : SieveRow F := update x p u

lemma row_coordinate (p : P) : Coordinate (fun x : SieveRow F => x p) (rowWrite F p) :=
  ⟨fun _ _ => by simp [rowWrite],fun _ => by simp [rowWrite],fun _ _ _ => by simp [rowWrite]⟩

def rowRoot (r : P → ℝ) (I : Finset P) (x z : SieveRow F) :=
  ∏ p ∈ I, bias (z p) (r p) (x p)

def rowWeight (r : P → ℝ) (I : Finset P) (x z : SieveRow F) := rowRoot F r I x z ^ 2

lemma row_root_insert {p : P} {I : Finset P} (hp : p ∉ I)
    (r : P → ℝ) (x z : SieveRow F) :
    rowRoot F r (insert p I) x z = bias (z p) (r p) (x p) * rowRoot F r I x z := by
  rw [rowRoot, prod_insert hp]; rfl

lemma row_weight_insert {p : P} {I : Finset P} (hp : p ∉ I) (r : P → ℝ) :
    rowWeight F r (insert p I) = Coordinate.link (fun x => x p) ((r p)^2) (rowWeight F r I) := by
  funext x z
  rw [rowWeight,row_root_insert F hp, mul_pow, Coordinate.link, rowWeight, bias]
  split <;> simp

lemma row_root_free {p : P} {I : Finset P} (hp : p ∉ I)
    (r : P → ℝ) (z x : SieveRow F) (u : AddChar (F p) ℂ) :
    rowRoot F r I (rowWrite F p x u) z = rowRoot F r I x z := by
  unfold rowRoot
  refine prod_congr rfl fun i hi => ?_
  rw [rowWrite, update_of_ne (show i ≠ p from fun e => hp (e ▸ hi))]

lemma row_weight_free {p : P} {I : Finset P} (hp : p ∉ I)
    (r : P → ℝ) (x z : SieveRow F) (u v : AddChar (F p) ℂ) :
    rowWeight F r I (rowWrite F p x u) (rowWrite F p z v) = rowWeight F r I x z := by
  rw [rowWeight, rowWeight, row_root_free F hp]
  unfold rowRoot
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [rowWrite, update_of_ne (show i ≠ p from fun e => hp (e ▸ hi))]

lemma row_root_hit {p : P} {I : Finset P} (hp : p ∈ I)
    (r : P → ℝ) (x z : SieveRow F) (u : AddChar (F p) ℂ) :
    rowRoot F r I (rowWrite F p x u) z =
      bias (z p) (r p) u * rowRoot F r (I.erase p) x z := by
  conv_lhs => rw [← insert_erase hp]
  rw [row_root_insert F (notMem_erase _ _), row_root_free F (notMem_erase _ _)]
  simp [rowWrite]

variable [Fintype P] [∀ p, Fintype (F p)]

lemma row_weight_psd {r : P → ℝ} (hr : ∀ p, 0 ≤ r p) (hr' : ∀ p, r p ≤ 1) (I : Finset P) :
    PositiveWeight (rowWeight F r I) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [show rowWeight F r ∅ = fun _ _ => (1:ℝ) from by funext x y; simp [rowWeight, rowRoot]]
    exact PositiveWeight.positive_one (SieveRow F)
  | @insert p I hp ih =>
    rw [row_weight_insert F hp]
    exact ih.split (fun x => x p) (sq_nonneg _) (pow_le_one₀ (hr p) (hr' p))

def rowAverage (p : P) (f : SieveRow F → ℝ) :=
  Coordinate.mean (rowWrite F p) f

lemma row_average_skew {p : P} {r : P → ℝ} (hr : 0 ≤ r p) (hr' : r p ≤ 1)
    {ε : ℝ} (he : 0 ≤ ε) (hq : 1 ≤ ε^2 * Fintype.card (F p) * r p ^ 2)
    (I : Finset P) (z : SieveRow F) (f : SieveRow F → ℝ) :
    (∑ y, (rowRoot F r I y z * f y) *
      rowAverage F p (fun x => rowRoot F r I x z * f x) y) ≤
    (∑ y, rowWeight F r I y z * f y * rowAverage F p f y) +
      (if p ∈ I then ε else 0) * ∑ y, (rowRoot F r I y z * f y)^2 := by
  by_cases hp : p ∈ I
  · rw [ite_eq_left hp]
    exact (row_coordinate F p).mean_skew (fun y => rowRoot F r I y z) f (z p)
      (r p) ε hr hr' he (by rwa [AddChar.card_eq])
      (fun y => ⟨_,row_root_hit F hp r y z⟩)
  rw [ite_eq_right hp, zero_mul, add_zero]
  refine le_of_eq (sum_congr rfl fun y _ => ?_)
  have h : rowAverage F p (fun x => rowRoot F r I x z * f x) y =
      rowRoot F r I y z * rowAverage F p f y := by
    simp only [rowAverage, Coordinate.mean, row_root_free F hp, ← mul_sum]
    ring
  rw [h, rowWeight]
  ring

lemma row_match_bound {X : Type*} [Fintype X] {p : P} {r : P → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hr' : ∀ i, r i ≤ 1)
    (hq : 1 ≤ (Fintype.card (F p):ℝ) * r p ^ 2)
    {I : Finset P} (hp : p ∈ I) (t : X → AddChar (F p) ℂ)
    (U : SieveRow F → X → ℝ) (b : SieveRow F → ℝ) (hb : ∀ y, |b y| ≤ 1) :
    (Fintype.card (F p):ℝ) * gramEnergy (rowWeight F r I)
        (rowFactor b (rowMatch (fun x => x p) t (Coordinate.average (rowWrite F p) U))) ≤
      gramEnergy (rowWeight F r I) U := by
  have h := (row_coordinate F p).match_loss (row_weight_psd F hr hr' (I.erase p))
    (row_weight_free F (notMem_erase p I) r) t U (sq_nonneg (r p))
    (pow_le_one₀ (hr p) (hr' p)) (by rwa [AddChar.card_eq]) b hb
  rw [← row_weight_insert F (notMem_erase _ _), insert_erase hp, AddChar.card_eq] at h
  exact h

def rowVector (g : SieveRow F → ℝ) : SieveSpace F :=
  WithLp.toLp 2 (fun y => (g y : ℂ))

lemma rowVector_norm (g : SieveRow F → ℝ) :
    ‖rowVector F g‖^2 = ∑ y, g y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [rowVector, Complex.norm_real, Real.norm_eq_abs, sq_abs]

omit [Fintype P] in
lemma rowVector_mean (p : P) (g : SieveRow F → ℝ) :
    rowMean F p (rowVector F g) = rowVector F (rowAverage F p g) := by
  apply PiLp.ext
  intro y
  rw [rowMean_apply]
  simp only [rowAverage, Coordinate.mean, rowVector, WithLp.ofLp_toLp, rowWrite,
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sum, AddChar.card_eq]

omit [Fintype P] [∀ p, Fintype (F p)] in
lemma rowVector_cut (b g : SieveRow F → ℝ) :
    rowCut F b (rowVector F g) = rowVector F (fun y => b y * g y) := by
  apply PiLp.ext
  intro y
  rw [rowCut_apply]
  simp [rowVector, Complex.real_smul]

def RowFixed (p : P) (a : SieveRow F → ℝ) :=
  ∀ x v, a (rowWrite F p x v) = a x

omit [Fintype P] in
lemma row_average_factor {p : P} {b : SieveRow F → ℝ} (hb : RowFixed F p b)
    (g : SieveRow F → ℝ) (y : SieveRow F) :
    rowAverage F p (fun z => b z * g z) y = b y * rowAverage F p g y := by
  simp only [rowAverage, Coordinate.mean, hb y, ← mul_sum]
  ring

lemma row_avg_adjoint (p : P) (f g : SieveRow F → ℝ) :
    (∑ y, f y * rowAverage F p g y) = ∑ y, g y * rowAverage F p f y := by
  apply mul_left_cancel₀ (by positivity : (Fintype.card (AddChar (F p) ℂ):ℝ)^2 ≠ 0)
  unfold rowAverage
  rw [(row_coordinate F p).mean_scalar, (row_coordinate F p).mean_scalar]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma row_avg_inner (p : P) (g : SieveRow F → ℝ) :
    (∑ y, g y * rowAverage F p g y) = ∑ y, (rowAverage F p g y)^2 := by
  have he : rowAverage F p (rowAverage F p g) = rowAverage F p g := by
    funext x
    change Coordinate.mean (rowWrite F p) (Coordinate.mean (rowWrite F p) g) x =
      Coordinate.mean (rowWrite F p) g x
    conv_lhs => rw [Coordinate.mean]
    simp only [(row_coordinate F p).mean_const, sum_const, card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ (by positivity : (Fintype.card (AddChar (F p) ℂ):ℝ) ≠ 0)]
  have hh := row_avg_adjoint F p g (rowAverage F p g)
  rw [he] at hh
  simpa only [sq] using hh

def rowOp (d : SieveRow F → ℝ) (c : ℝ) (b : P → SieveRow F → ℝ)
    (g : SieveRow F → ℝ) (x : SieveRow F) :=
  d x * g x + c * ∑ p, b p x ^ 2 * rowAverage F p g x

def rowQuad (d : SieveRow F → ℝ) (c : ℝ) (b : P → SieveRow F → ℝ)
    (g : SieveRow F → ℝ) := ∑ y, g y * rowOp F d c b g y

lemma rowQuad_eq (d : SieveRow F → ℝ) (c : ℝ) (b : P → SieveRow F → ℝ)
    (hb : ∀ p, RowFixed F p (b p)) (g : SieveRow F → ℝ) :
    rowQuad F d c b g = (∑ y, d y * g y^2) +
      c * ∑ p, ∑ y, (b p y * rowAverage F p g y)^2 := by
  have hh (p) : (∑ y, g y * (b p y ^ 2 * rowAverage F p g y)) =
      ∑ y, (b p y * rowAverage F p g y)^2 := by
    have h := row_avg_inner F p (fun y => b p y * g y)
    simp only [row_average_factor F (hb p)] at h
    rw [← h]
    exact sum_congr rfl fun _ _ => by ring
  have he (y) : g y * rowOp F d c b g y = d y * g y^2 +
      c * ∑ p, g y * (b p y ^ 2 * rowAverage F p g y) := by
    rw [rowOp, ← mul_sum]
    ring
  rw [rowQuad]
  simp_rw [he]
  rw [sum_add_distrib, ← mul_sum]
  rw [sum_comm (s := (univ : Finset (SieveRow F))) (t := (univ : Finset P))]
  simp_rw [hh]

lemma rowQuad_shift (d : SieveRow F → ℝ) (c : ℝ) (b : P → SieveRow F → ℝ)
    (g t : SieveRow F → ℝ) :
    (∑ y, t y^2 * g y * rowOp F d c b g y) =
    (∑ y, d y * (t y * g y)^2) +
    c * ∑ p, ∑ y, t y^2 * g y * (b p y^2 * rowAverage F p g y) := by
  have he (y) : t y^2 * g y * rowOp F d c b g y =
      d y * (t y * g y)^2 + c * ∑ p, t y^2 * g y * (b p y^2 * rowAverage F p g y) := by
    rw [rowOp, ← mul_sum]
    ring
  simp_rw [he]
  rw [sum_add_distrib, ← mul_sum, sum_comm (s := (univ : Finset (SieveRow F)))
    (t := (univ : Finset P))]

lemma row_average_cut_skew {p : P} {r : P → ℝ} (hr : 0 ≤ r p) (hr' : r p ≤ 1)
    {ε : ℝ} (he : 0 ≤ ε) (hq : 1 ≤ ε^2 * Fintype.card (F p) * r p ^ 2)
    (I : Finset P) (z : SieveRow F) (f b : SieveRow F → ℝ)
    (hb : RowFixed F p b) (hb' : ∀ y, |b y| ≤ 1) :
    (∑ y, (b y * rowAverage F p (fun x => rowRoot F r I x z * f x) y)^2) ≤
      (∑ y, rowRoot F r I y z^2 * f y * (b y^2 * rowAverage F p f y)) +
      (if p ∈ I then ε else 0) * ∑ y, (rowRoot F r I y z * f y)^2 := by
  let t (y : SieveRow F) := rowRoot F r I y z
  have hcomm : (fun x => t x * (b x * f x)) = fun x => b x * (t x * f x) :=
    funext fun _ => mul_left_comm _ _ _
  have hs := row_average_skew F hr hr' he hq I z (fun x => b x * f x)
  change (∑ y, (b y * rowAverage F p (fun x => t x * f x) y)^2) ≤ _
  have eq0 := row_avg_inner F p (fun y => b y * (t y * f y))
  simp only [row_average_factor F hb] at eq0
  rw [← eq0]
  change (∑ y, t y * (b y * f y) * rowAverage F p (fun x => t x * (b x * f x)) y) ≤ _ at hs
  rw [hcomm] at hs
  simp only [row_average_factor F hb] at hs
  refine le_trans ?_ (hs.trans ?_)
  · exact le_of_eq (sum_congr rfl fun _ _ => by ring)
  apply add_le_add
  · exact le_of_eq (sum_congr rfl fun _ _ => by unfold rowWeight; ring)
  · apply mul_le_mul_of_nonneg_left _ (by split <;> positivity)
    refine sum_le_sum fun y _ => ?_
    rw [mul_left_comm, mul_pow (b y)]
    apply mul_le_of_le_one_left (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hb' _)

set_option maxHeartbeats 500000 in
theorem row_weighted_lower (d : SieveRow F → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (b : P → SieveRow F → ℝ) (hb : ∀ p, RowFixed F p (b p)) (hb' : ∀ p y, |b p y| ≤ 1)
    {r : P → ℝ} (hr : ∀ p, 0 ≤ r p) (hr' : ∀ p, r p ≤ 1)
    {ε : ℝ} (he : 0 ≤ ε) (hq : ∀ p, 1 ≤ ε^2 * Fintype.card (F p) * r p ^ 2)
    (I : Finset P) (z : SieveRow F) (f : SieveRow F → ℝ)
    (hsmall : c * I.card * ε ≤ 1/4)
    (hl : let g := fun y => rowRoot F r I y z * f y
          (∑ y, g y^2) / 2 ≤ rowQuad F d c b g) :
    (∑ y, rowWeight F r I y z * f y^2) / 4 ≤
      ∑ y, rowWeight F r I y z * f y * rowOp F d c b f y := by
  let t (y : SieveRow F) := rowRoot F r I y z
  let S := ∑ y, (t y * f y)^2
  have hs : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hh := sum_le_sum (s := univ) fun p _ =>
    row_average_cut_skew F (hr p) (hr' p) he (hq p) I z f (b p) (hb p) (hb' p)
  rw [sum_add_distrib, ← sum_mul, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    nsmul_eq_mul] at hh
  dsimp only at hl
  rw [rowQuad_eq F d c b hb] at hl
  change (∑ y, t y^2 * f y^2) / 4 ≤ ∑ y, t y^2 * f y * rowOp F d c b f y
  rw [rowQuad_shift]
  simp_rw [← mul_pow]
  dsimp only [S, t] at hs ⊢
  linarith only [hl, mul_le_mul_of_nonneg_left hh hc,
    mul_le_mul_of_nonneg_right hsmall hs]

lemma real_row_lower (g : SieveRow F → ℝ)
    (b : P → SieveRow F → ℝ) (hb : ∀ p, RowFixed F p (b p))
    (ψ : SieveRow F → ℝ) (c R : ℝ) {s : ℝ} (hs : s ≤ 0)
    (h : ‖rowVector F g‖^2 / 2 ≤ ‖rowVector F g‖^2 +
      c * (∑ p, ‖rowCut F (b p) (rowMean F p (rowVector F g))‖^2) -
        R * ‖rowCut F ψ (rowVector F g)‖^2) :
    (∑ x, g x ^ 2) / 2 ≤ rowQuad F (fun x => 1-s-R * ψ x ^ 2) c b g := by
  simp only [rowVector_mean, rowVector_cut, rowVector_norm] at h
  rw [rowQuad_eq F _ c b hb]
  have he : (∑ x, (1-s-R * ψ x ^ 2) * g x ^ 2) =
      (1-s) * (∑ x, g x^2) - R * (∑ x, (ψ x * g x)^2) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  linarith only [h, mul_nonpos_of_nonpos_of_nonneg hs
    (show 0 ≤ ∑ x, g x ^ 2 from sum_nonneg fun _ _ => sq_nonneg _)]

def rowLower (H : ℕ) (d : SieveRow F → ℝ) (c : ℝ) (b : P → SieveRow F → ℝ) :=
  ∀ g, (∀ x, g x ≠ 0 → (rowActive F x).card ≤ H) →
    (∑ x, g x ^ 2) / 2 ≤ rowQuad F d c b g

variable {Γ : Type*} [AddCommGroup Γ] (π : ∀ p, Γ →+ F p)

def rowSymbol (κ : AddChar Γ ℂ) (Ψ : AddChar Γ ℂ → ℝ) (s R : ℝ) (y : SieveRow F) :=
  1 - s - R * Ψ (κ + rowShift F π y)^2

def rowMask (κ : AddChar Γ ℂ) (φ : P → AddChar Γ ℂ → ℝ) (p : P) (y : SieveRow F) :=
  φ p (κ + rowShift F π y)

def FibreConstant (φ : P → AddChar Γ ℂ → ℝ) :=
  ∀ (p : P) (ξ : AddChar Γ ℂ) (v : AddChar (F p) ℂ),
    φ p (ξ + v.compAddMonoidHom (π p)) = φ p ξ

omit [∀ p, Fintype (F p)] in
lemma mask_fixed (κ : AddChar Γ ℂ) {φ : P → AddChar Γ ℂ → ℝ}
    (h : FibreConstant F π φ) (p : P) : RowFixed F p (rowMask F π κ φ p) := by
  intro x v
  have hh := rowShift_change F π x p (x p)
  rw [update_eq_self] at hh
  rw [rowMask, rowMask, rowWrite, rowShift_change, hh, ← add_assoc, ← add_assoc,
    h p, h p]

variable [∀ p, Nontrivial (F p)]

set_option maxHeartbeats 600000 in
theorem row_lower_sieve (κ : AddChar Γ ℂ)
    (Ω : AddChar Γ ℂ → Prop) (Ψ : AddChar Γ ℂ → ℝ) (φ : P → AddChar Γ ℂ → ℝ)
    {H k : ℕ} {W ε : ℝ} (hB : 0 < sieveB F)
    (hw : 0 ≤ W) (hW : ∀ p, sieveW F p ≤ W)
    (hΨ : ∀ ξ, |Ψ ξ| ≤ 1) (hs : ∀ ξ, Ψ ξ ≠ 0 → Ω ξ)
    (hφ : SieveWindow F π Ω φ k) (hfix : FibreConstant F π φ)
    (h : SectorEstimate F π Ω κ H k ε)
    (hk : 0 < k) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hsmall : (k+1:ℝ)^2 * (sieveB F + 1)^k * ε ≤ 1)
    (hsize : 2 * sieveB F ≤ k+1)
    (hrare : 6 * (k+1:ℝ) * ((H+k:ℝ) * W) * Real.exp (sieveB F) ≤ 1)
    {s : ℝ} (hneg : s ≤ 0) :
    rowLower F H (rowSymbol F π κ Ψ s (sieveSaving (sieveB F)))
      (sievePenalty (sieveB F) k) (rowMask F π κ φ) := by
  intro g hg
  have hu : ∀ x, rowVector F g x ≠ 0 → (rowActive F x).card ≤ H := by
    intro x hx
    exact hg _ (fun he => hx (by simp [rowVector,he]))
  exact real_row_lower F g (rowMask F π κ φ) (mask_fixed F π κ hfix)
    (fun y => Ψ (κ + rowShift F π y)) _ _ hneg
    (sieve_form_lower F π (rowVector F g) κ Ω Ψ φ hB hw hW hu hΨ hs hφ h hk he he'
      hsmall hsize hrare)

end
end Seven
end

-- RowInverse
section
open Finset
namespace Seven
noncomputable section

variable {Y X P : Type*} [Fintype Y] [Fintype X]

lemma gram_scale (w : Y → Y → ℝ) (F : Y → X → ℝ) (c : ℝ) :
    gramEnergy w (c • F) = c^4 * gramEnergy w F := by
  have he (y z : Y) : rowGram (c • F) (c • F) y z = c^2 * rowGram F F y z := by
    unfold rowGram
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by simp only [Pi.smul_apply,smul_eq_mul]; ring
  unfold gramEnergy gramMixed
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by rw [he]; ring

lemma gram_equation {w : Y → Y → ℝ} (hw : PositiveWeight w) (I : Finset P)
    (G Z : P → Y → X → ℝ) (U : Y → X → ℝ)
    {t d : ℝ} (ht : 0 ≤ t) (ht' : 12 * I.card * t ≤ 1)
    (hd : I.card * d ≤ t^3/4)
    (hz : ∀ p ∈ I, gramEnergy w (Z p) ≤ d * gramEnergy w U)
    (h : gramEnergy w U / 4 ≤ gramTest w ((∑ p ∈ I, G p) + ∑ p ∈ I, Z p) U) :
    t^3 / 4 * gramEnergy w U ≤ ∑ p ∈ I, gramEnergy w (G p) := by
  have hu := hw.energy_nonneg U
  have h1 := hw.test_sum I G U t
  have h2 := hw.test_sum I Z U t
  have h3 := sum_le_sum hz
  rw [sum_const, nsmul_eq_mul] at h3
  have he := mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ t^3 * gramEnergy w U)
  have h4 := mul_le_mul_of_nonneg_right hd hu
  rw [gramTest_add] at h
  have h5 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*t^3)
  linarith only [he,h1,h2,h3,h4,h5]

open scoped Classical

variable (F : P → Type*) [∀ p, AddCommGroup (F p)] [Fintype P] [∀ p, Fintype (F p)]

def matrixOp (d : SieveRow F → ℝ) (c : ℝ) (b : P → SieveRow F → ℝ)
    (U : SieveRow F → X → ℝ) (y : SieveRow F) (i : X) :=
  rowOp F d c b (fun x => U x i) y

omit [Fintype P] in
lemma gram_mean (p : P) (U : SieveRow F → X → ℝ) (y z : SieveRow F) :
    rowAverage F p (fun x => rowGram U U x z) y =
      ∑ i, rowAverage F p (fun x => U x i) y * U z i := by
  unfold rowAverage Coordinate.mean rowGram
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun _ _ => by rw [← sum_mul, mul_assoc]

lemma gram_operator (d : SieveRow F → ℝ) (c : ℝ) (b : P → SieveRow F → ℝ)
    (U : SieveRow F → X → ℝ) (y z : SieveRow F) :
    rowOp F d c b (fun x => rowGram U U x z) y =
      rowGram (matrixOp F d c b U) U y z := by
  rw [rowOp, rowGram, rowGram]
  simp only [matrixOp, rowOp, gram_mean, add_mul, sum_add_distrib, mul_assoc, mul_sum, sum_mul]
  congr 1
  rw [sum_comm]
  
theorem gram_lower {H : ℕ} {d : SieveRow F → ℝ} {c : ℝ} (hc : 0 ≤ c)
    {b : P → SieveRow F → ℝ} (hb : ∀ p, RowFixed F p (b p)) (hb' : ∀ p y, |b p y| ≤ 1)
    {r : P → ℝ} (hr : ∀ p, 0 ≤ r p) (hr' : ∀ p, r p ≤ 1)
    {ε : ℝ} (he : 0 ≤ ε) (hq : ∀ p, 1 ≤ ε^2 * Fintype.card (F p) * r p ^ 2)
    {I : Finset P} (hsmall : c * I.card * ε ≤ 1/4)
    (hl : rowLower F H d c b)
    (U V : SieveRow F → X → ℝ)
    (hs : ∀ y, (∃ i, U y i ≠ 0) → (rowActive F y).card ≤ H)
    (hop : ∀ y, (∃ i, U y i ≠ 0) → ∀ i, matrixOp F d c b U y i = V y i) :
    gramEnergy (rowWeight F r I) U / 4 ≤ gramTest (rowWeight F r I) V U := by
  unfold gramEnergy gramMixed gramTest
  rw [sum_comm, sum_comm (f := fun y z =>
    rowWeight F r I y z * (rowGram V U y z * rowGram U U y z)), Finset.sum_div]
  refine sum_le_sum fun z _ => ?_
  have hi (y : SieveRow F) (hy : rowGram U U y z ≠ 0) : ∃ i, U y i ≠ 0 := by
    by_contra! hn
    exact hy (sum_eq_zero fun i _ => by rw [hn, zero_mul])
  have h0 := row_weighted_lower F d hc b hb hb' hr hr' he hq I z (fun y => rowGram U U y z)
    hsmall (hl _ fun y hy => hs y (hi y (right_ne_zero_of_mul hy)))
  refine h0.trans_eq (sum_congr rfl fun y _ => ?_)
  rw [gram_operator]
  by_cases hy : rowGram U U y z = 0
  · rw [hy]; ring
  have hv : rowGram (matrixOp F d c b U) U y z = rowGram V U y z :=
    sum_congr rfl fun i _ => by rw [hop y (hi y hy) i]
  rw [hv]
  ring

def matchTerm (c : ℝ) (b : P → SieveRow F → ℝ) (col : X → SieveRow F)
    (U : SieveRow F → X → ℝ) (p : P) :=
  c • rowFactor (fun y => b p y ^ 2)
    (rowMatch (fun y => y p) (fun i => col i p) (Coordinate.average (rowWrite F p) U))

omit [Fintype X] [Fintype P] in
lemma match_apply (c : ℝ) (b : P → SieveRow F → ℝ) (col : X → SieveRow F)
    (U : SieveRow F → X → ℝ) (p : P) (y : SieveRow F) (i : X) :
    matchTerm F c b col U p y i =
      if col i p = y p then c * (b p y ^ 2 * rowAverage F p (fun x => U x i) y) else 0 := by
  simp only [matchTerm, Pi.smul_apply, smul_eq_mul, rowFactor, rowMatch]
  split
  · rfl
  rw [mul_zero, mul_zero]

/- A uniform fourth moment bound on any matrix solving the compressed equation.
The input is allowed to have one summand for each permanent coordinate. -/
set_option maxHeartbeats 650000 in
theorem row_matrix_bound {H : ℕ} {d : SieveRow F → ℝ} {c : ℝ} (hc : 0 ≤ c)
    {b : P → SieveRow F → ℝ} (hb : ∀ p, RowFixed F p (b p)) (hb' : ∀ p y, |b p y| ≤ 1)
    {r : P → ℝ} (hr : ∀ p, 0 ≤ r p) (hr' : ∀ p, r p ≤ 1)
    {ε : ℝ} (he : 0 ≤ ε) (hq : ∀ p, 1 ≤ ε^2 * Fintype.card (F p) * r p ^ 2)
    (hq' : ∀ p, 1 ≤ (Fintype.card (F p):ℝ) * r p ^ 2)
    {I : Finset P} (hsmall : c * I.card * ε ≤ 1/4)
    {t D : ℝ} (ht : 0 ≤ t) (ht' : 12 * I.card * t ≤ 1)
    (hd : I.card * D ≤ t^3/4) (hD : ∀ p ∈ I, c^4 ≤ D * Fintype.card (F p))
    (hl : rowLower F H d c b)
    (U : SieveRow F → X → ℝ) (col : X → SieveRow F) (G : P → SieveRow F → X → ℝ)
    (hs : ∀ y, (∃ i, U y i ≠ 0) → (rowActive F y).card ≤ H)
    (hop : ∀ y, (∃ i, U y i ≠ 0) → ∀ i, matrixOp F d c b U y i =
      (∑ p ∈ I, G p y i) + ∑ p ∈ I, matchTerm F c b col U p y i) :
    t^3/4 * gramEnergy (rowWeight F r I) U ≤
      ∑ p ∈ I, gramEnergy (rowWeight F r I) (G p) := by
  have hw := row_weight_psd F hr hr' I
  refine gram_equation hw I G (matchTerm F c b col U) U ht ht' hd ?_ ?_
  · intro p hp
    have h := row_match_bound F hr hr' (hq' p) hp (fun i => col i p) U
      (fun y => b p y^2) (fun y => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (hb' p y))
    rw [matchTerm, gram_scale]
    apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (F p):ℝ) by positivity)
    rw [mul_left_comm, ← mul_assoc (Fintype.card (F p):ℝ), mul_comm _ D]
    exact mul_le_mul (hD p hp) h
      (mul_nonneg (Nat.cast_nonneg _) (hw.energy_nonneg _))
      ((pow_nonneg (by positivity) _).trans (hD p hp))
  apply gram_lower F hc hb hb' hr hr' he hq hsmall hl U _ hs
  intro y hy i
  simp only [Pi.add_apply, Finset.sum_apply, hop y hy i]

end
end Seven
end

-- Anchors
section
open Finset Function
open scoped Classical
namespace Seven
noncomputable section

variable {P : Type*} (F : P → Type*) [∀ p, AddCommGroup (F p)]

def anchor (I : Finset P) (x : SieveRow F) : SieveRow F :=
  fun p => if p ∈ I then x p else 0

def apart (I : Finset P) (y x : SieveRow F) := ∀ p ∈ I, x p ≠ y p

def slice (I : Finset P) (x : SieveRow F) (f : SieveRow F → ℝ) (y : SieveRow F) :=
  if apart F I y x then f y else 0

lemma anchor_mem {p : P} {I : Finset P} (hp : p ∈ I) (x : SieveRow F) :
    anchor F I x p = x p := ite_eq_left hp

lemma anchor_free {p : P} {I : Finset P} (hp : p ∉ I) (x : SieveRow F)
    (v : AddChar (F p) ℂ) : anchor F I (rowWrite F p x v) = anchor F I x := by
  funext r
  by_cases hr : r = p
  · simp [anchor,hr,hp]
  simp [anchor,rowWrite,hr]

lemma anchor_erase {p : P} {I : Finset P} (_hp : p ∈ I) (x : SieveRow F) :
    anchor F (I.erase p) x = rowWrite F p (anchor F I x) 0 := by
  funext r
  by_cases hr : r = p
  · subst r; simp [anchor,rowWrite]
  simp [anchor,hr,rowWrite]

lemma rowWrite_sub (p : P) (x y : SieveRow F) (v : AddChar (F p) ℂ) :
    rowWrite F p y v - x = rowWrite F p (y-x) (v-x p) := by
  funext i
  by_cases hi : i = p
  · subst i; simp [rowWrite]
  simp [rowWrite,hi]

lemma anchor_sub {p : P} {I : Finset P} (hp : p ∈ I) (x y : SieveRow F) :
    rowWrite F p y (x p) - anchor F I x =
      rowWrite F p y 0 - anchor F (I.erase p) x := by
  funext i
  by_cases hi : i = p
  · subst i; simp [rowWrite, anchor_mem F hp,anchor_erase F hp,update_self]
  simp [rowWrite,anchor,hi]

lemma apart_change {I : Finset P} {p : P} (hp : p ∉ I)
    (x y : SieveRow F) (v : AddChar (F p) ℂ) :
    apart F I (rowWrite F p y v) x ↔ apart F I y x := by
  unfold apart
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [rowWrite, update_of_ne (show i ≠ p from fun h => hp (h ▸ hi))]

lemma apart_erase {p : P} {I : Finset P} (hp : p ∈ I) (x y : SieveRow F) :
    apart F I y x ↔ x p ≠ y p ∧ apart F (I.erase p) y x := by
  constructor
  · exact fun h => ⟨h p hp,fun i hi => h i (mem_erase.mp hi).2⟩
  rintro ⟨h0,h⟩ i hi
  by_cases he : i = p
  · subst i; exact h0
  exact h i (mem_erase.mpr ⟨he,hi⟩)

variable [Fintype P] [∀ p, Fintype (F p)]

omit [∀ p, Fintype (F p)] in
lemma anchor_active {I : Finset P} {y x : SieveRow F} (h : apart F I y x) :
    rowActive F (y - anchor F I x) = I ∪ rowActive F y := by
  ext i
  rw [mem_active,mem_union,mem_active,Pi.sub_apply]
  by_cases hi : i ∈ I
  · rw [anchor_mem F hi]
    exact iff_of_true (sub_ne_zero.mpr (h i hi).symm) (Or.inl hi)
  simp [anchor,hi]

omit [Fintype P] in
lemma translate_mean (p : P) (f : SieveRow F → ℝ) (a y : SieveRow F) :
    rowAverage F p (fun v => f (v-a)) y = rowAverage F p f (y-a) := by
  unfold rowAverage Coordinate.mean
  congr 1
  refine Fintype.sum_equiv (Equiv.subRight (a p)) _ _ fun v => ?_
  dsimp only
  rw [rowWrite_sub]
  rfl

omit [Fintype P] in
lemma mean_slice_free (p : P) {I : Finset P} (hp : p ∉ I) (x y : SieveRow F)
    (f : SieveRow F → ℝ) :
    rowAverage F p (slice F I x f) y =
      if apart F I y x then rowAverage F p f y else 0 := by
  simp only [rowAverage, Coordinate.mean, slice, apart_change F hp]
  split <;> simp_all

omit [Fintype P] in
lemma mean_slice_hit (p : P) {I : Finset P} (hp : p ∈ I) (x y : SieveRow F)
    (h : x p ≠ y p) (f : SieveRow F → ℝ) :
    rowAverage F p (slice F I x f) y =
      (if apart F I y x then rowAverage F p f y else 0) -
        (Fintype.card (F p):ℝ)⁻¹ * slice F (I.erase p) x f (rowWrite F p y (x p)) := by
  have he (v : AddChar (F p) ℂ) :
      slice F I x f (rowWrite F p y v) =
      slice F (I.erase p) x f (rowWrite F p y v) -
        if v = x p then slice F (I.erase p) x f (rowWrite F p y (x p)) else 0 := by
    by_cases hv : v = x p
    · subst v
      simp [slice,apart_erase F hp,rowWrite]
    simp [slice,apart_erase F hp,rowWrite, hv,Ne.symm hv]
    split_ifs <;> simp_all
  rw [apart_erase F hp, and_iff_right h,
    ← mean_slice_free F p (notMem_erase p I) x y f]
  simp only [rowAverage, Coordinate.mean, he, sum_sub_distrib, AddChar.card_eq]
  simp [mul_sub]

def omitted (c : ℝ) (b : P → SieveRow F → ℝ) (I : Finset P)
    (g : SieveRow F → ℝ) (p : P) (y x : SieveRow F) : ℝ :=
  if x p = y p then 0 else
    -c * (b p y ^ 2 * ((Fintype.card (F p):ℝ)⁻¹ *
      slice F (I.erase p) x g (rowWrite F p y (x p))))

lemma slice_equation (d : SieveRow F → ℝ) (c : ℝ) (b : P → SieveRow F → ℝ)
    (I : Finset P) (x y : SieveRow F) (g : SieveRow F → ℝ) :
    rowOp F d c b (slice F I x g) y =
      slice F I x (rowOp F d c b g) y +
      (∑ p ∈ I, omitted F c b I g p y x) +
      ∑ p ∈ I, if x p = y p then c * (b p y ^ 2 * rowAverage F p (slice F I x g) y) else 0 := by
  let R (p : P) := c * (b p y^2 * rowAverage F p (slice F I x g) y) -
    if apart F I y x then c * (b p y^2 * rowAverage F p g y) else 0
  have hz (p : P) (hp : p ∉ I) : R p = 0 := by
    unfold R
    rw [mean_slice_free F p hp]
    split <;> ring
  have ht : (∑ p, R p) = ∑ p ∈ I, R p :=
    (sum_subset (subset_univ _) (fun p _ hp => hz p hp)).symm
  have h0 : rowOp F d c b (slice F I x g) y = slice F I x (rowOp F d c b g) y + ∑ p, R p := by
    rw [rowOp]
    conv_rhs =>
      lhs
      rw [slice, rowOp]
    unfold R
    rw [sum_sub_distrib]
    by_cases h : apart F I y x
    · simp only [slice, ite_eq_left h, ← mul_sum]
      ring
    · simp only [slice, ite_eq_right h, sum_const_zero, ← mul_sum]
      ring
  rw [h0,ht,add_assoc,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  unfold R omitted
  by_cases he : x p = y p
  · have hd : ¬apart F I y x := fun h => h p hp he
    rw [ite_eq_right hd, ite_eq_left he, ite_eq_left he]
    ring
  rw [ite_eq_right he, ite_eq_right he, mean_slice_hit F p hp _ _ he]
  split <;> ring

variable {Γ : Type*} [AddCommGroup Γ] (π : ∀ p, Γ →+ F p)

omit [∀ p, Fintype (F p)] in
lemma rowShift_sub (x y : SieveRow F) :
    rowShift F π (y-x) = rowShift F π y - rowShift F π x := by
  rw [rowShift, rowShift, rowShift, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  ext
  simp only [Pi.sub_apply, AddChar.compAddMonoidHom_apply, AddChar.sub_apply,map_neg]

omit [∀ p, Fintype (F p)] in
lemma row_shift_cancel (β : AddChar Γ ℂ) (x y : SieveRow F) :
    β + rowShift F π x + rowShift F π (y-x) = β + rowShift F π y := by
  rw [rowShift_sub]; abel

omit [∀ p, Fintype (F p)] in
lemma anchor_shift {I : Finset P} {p : P} (hp : p ∈ I) (x : SieveRow F) :
    rowShift F π (anchor F I x) = rowShift F π (anchor F (I.erase p) x) +
      (x p).compAddMonoidHom (π p) := by
  have hs := rowShift_change F π (anchor F I x) p (anchor F I x p)
  rw [update_eq_self, anchor_mem F hp] at hs
  rw [anchor_erase F hp]
  exact hs

def shiftedColumn (U : AddChar Γ ℂ → SieveRow F → ℝ)
    (I : Finset P) (β : AddChar Γ ℂ) (x y : SieveRow F) :=
  U (β + rowShift F π (anchor F I x)) (y - anchor F I x)

def sectionMatrix (U : AddChar Γ ℂ → SieveRow F → ℝ)
    (I : Finset P) (β : AddChar Γ ℂ) (y x : SieveRow F) :=
  slice F I x (shiftedColumn F π U I β x) y

def sectionSource (U : AddChar Γ ℂ → SieveRow F → ℝ)
    (c : ℝ) (φ : P → AddChar Γ ℂ → ℝ) (I : Finset P) (β : AddChar Γ ℂ)
    (p : P) (y x : SieveRow F) : ℝ :=
  if x p = y p then 0 else
    -c * (rowMask F π β φ p y ^ 2 * ((Fintype.card (F p):ℝ)⁻¹ *
      sectionMatrix F π U (I.erase p) (β + (x p).compAddMonoidHom (π p))
        (rowWrite F p y 0) x))

lemma omitted_eq (U : AddChar Γ ℂ → SieveRow F → ℝ) (c : ℝ)
    (φ : P → AddChar Γ ℂ → ℝ) {I : Finset P} {p : P} (hp : p ∈ I)
    (β : AddChar Γ ℂ) (x y : SieveRow F) :
    omitted F c (rowMask F π β φ) I (shiftedColumn F π U I β x) p y x =
      sectionSource F π U c φ I β p y x := by
  unfold omitted sectionSource sectionMatrix slice shiftedColumn
  rw [apart_change F (notMem_erase _ _), apart_change F (notMem_erase _ _),
    anchor_sub F hp, anchor_shift F π hp, add_comm (rowShift F π (anchor F (I.erase p) x)),
    ← add_assoc]

def profile (d : AddChar Γ ℂ → ℝ) (β : AddChar Γ ℂ) (y : SieveRow F) :=
  d (β + rowShift F π y)

def rowSystem (d : AddChar Γ ℂ → ℝ) (c : ℝ) (φ : P → AddChar Γ ℂ → ℝ)
    (β : AddChar Γ ℂ) := rowOp F (profile F π d β) c (rowMask F π β φ)

lemma row_translate (d : AddChar Γ ℂ → ℝ) (c : ℝ) (φ : P → AddChar Γ ℂ → ℝ)
    (β : AddChar Γ ℂ) (u : SieveRow F → ℝ) (x y : SieveRow F) :
    rowSystem F π d c φ β (fun z => u (z-x)) y =
      rowSystem F π d c φ (β + rowShift F π x) u (y-x) := by
  simp only [rowSystem, rowOp, rowMask, profile, translate_mean, row_shift_cancel]

structure VacuumSolution (ok : Finset P → Prop) (d : AddChar Γ ℂ → ℝ)
    (c : ℝ) (φ : P → AddChar Γ ℂ → ℝ) (U : AddChar Γ ℂ → SieveRow F → ℝ) : Prop where
  support : ∀ β y, U β y ≠ 0 → ok (rowActive F y)
  equation : ∀ β y, ok (rowActive F y) →
    rowSystem F π d c φ β (U β) y = if y = 0 then 1 else 0

variable {ok : Finset P → Prop} {d : AddChar Γ ℂ → ℝ} {c : ℝ}
    {φ : P → AddChar Γ ℂ → ℝ} {U : AddChar Γ ℂ → SieveRow F → ℝ} {I : Finset P}

lemma section_support (h : VacuumSolution F π ok d c φ U) (β : AddChar Γ ℂ)
    (y : SieveRow F) (hy : ∃ i, sectionMatrix F π U I β y i ≠ 0) :
    ok (I ∪ rowActive F y) := by
  obtain ⟨x,hx⟩ := hy
  by_cases ha : apart F I y x
  · rw [sectionMatrix, slice, ite_eq_left ha] at hx
    rw [← anchor_active F ha]
    exact h.support _ _ hx
  exact False.elim (hx (ite_eq_right ha))

lemma section_vanish (h : VacuumSolution F π ok d c φ U) (hI : I.Nonempty)
    (β : AddChar Γ ℂ) (x y : SieveRow F) (hy : ok (I ∪ rowActive F y)) :
    slice F I x (rowSystem F π d c φ β (shiftedColumn F π U I β x)) y = 0 := by
  rw [slice]
  split
  · next ha =>
    have hz : y - anchor F I x ≠ 0 := by
      obtain ⟨p,hp⟩ := hI
      intro he
      have hh := congrFun (sub_eq_zero.mp he) p
      rw [anchor_mem F hp] at hh
      exact ha p hp hh.symm
    unfold shiftedColumn
    rw [row_translate, h.equation _ _ (by rwa [anchor_active F ha]), ite_eq_right hz]
  · rfl

theorem section_equation (h : VacuumSolution F π ok d c φ U) (hI : I.Nonempty)
    (β : AddChar Γ ℂ) (y : SieveRow F)
    (hy : ∃ i, sectionMatrix F π U I β y i ≠ 0) (x : SieveRow F) :
    let b := rowMask F π β φ
    let M := sectionMatrix F π U I β
    matrixOp F (profile F π d β) c b M y x =
      (∑ p ∈ I, sectionSource F π U c φ I β p y x) +
        ∑ p ∈ I, matchTerm F c b id M p y x := by
  let b := rowMask F π β φ
  let g := shiftedColumn F π U I β x
  have he := slice_equation F (profile F π d β) c b I x y g
  have hz := section_vanish F π h hI β x y (section_support F π h β y hy)
  change slice F I x (rowOp F (profile F π d β) c b g) y = 0 at hz
  rw [hz, zero_add] at he
  refine he.trans (congrArg₂ (·+·) ?_ ?_)
  · exact sum_congr rfl fun p hp => omitted_eq F π U c φ hp β x y
  exact sum_congr rfl fun p _ => (match_apply F c b id (sectionMatrix F π U I β) p y x).symm

set_option maxHeartbeats 600000 in
theorem section_energy (h : VacuumSolution F π ok d c φ U) (hI : I.Nonempty)
    (β : AddChar Γ ℂ) {H : ℕ}
    (hok : ∀ J, ok J → J.card ≤ H) (hc : 0 ≤ c)
    (hfix : FibreConstant F π φ) (hφ : ∀ p ξ, |φ p ξ| ≤ 1)
    {r : P → ℝ} (hr : ∀ p, 0 ≤ r p) (hr' : ∀ p, r p ≤ 1)
    {ε : ℝ} (he : 0 ≤ ε) (hq : ∀ p, 1 ≤ ε^2 * Fintype.card (F p) * r p ^ 2)
    (hq' : ∀ p, 1 ≤ (Fintype.card (F p):ℝ) * r p ^ 2)
    (hsmall : c * I.card * ε ≤ 1/4)
    {t D : ℝ} (ht : 0 ≤ t) (ht' : 12 * I.card * t ≤ 1)
    (hd : I.card * D ≤ t^3/4) (hD : ∀ p ∈ I, c^4 ≤ D * Fintype.card (F p))
    (hl : rowLower F H (profile F π d β) c (rowMask F π β φ)) :
    t^3/4 * gramEnergy (rowWeight F r I) (sectionMatrix F π U I β) ≤
      ∑ p ∈ I, gramEnergy (rowWeight F r I) (sectionSource F π U c φ I β p) := by
  refine row_matrix_bound F hc (mask_fixed F π β hfix) (fun p y => hφ p _)
    hr hr' he hq hq' hsmall ht ht' hd hD hl _ id _ ?_ (section_equation F π h hI β)
  intro y hy
  exact (card_le_card subset_union_right).trans (hok _ (section_support F π h β y hy))

def solveRows (ok : Finset P → Prop) (a : SieveRow F → ℝ) (c : ℝ)
    (b : P → SieveRow F → ℝ) :
    (SieveRow F → ℝ) →ₗ[ℝ] (SieveRow F → ℝ) where
  toFun f y := if ok (rowActive F y) then rowOp F a c b f y else f y
  map_add' f g := by
    funext y
    simp only [Pi.add_apply]
    split
    · simp only [rowOp, rowAverage, Coordinate.mean, Pi.add_apply, mul_add, sum_add_distrib]
      ring
    · rfl
  map_smul' r f := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split
    · have he (p : P) : rowAverage F p (r • f) y = r * rowAverage F p f y := by
        simp only [rowAverage, Coordinate.mean,Pi.smul_apply,smul_eq_mul,← mul_sum]
        ring
      simp only [rowOp, he, Pi.smul_apply, smul_eq_mul]
      rw [mul_add, mul_left_comm r c]
      congr 1
      · ring
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · rfl

lemma solveRows_apply (ok : Finset P → Prop) (a : SieveRow F → ℝ) (c : ℝ)
    (b : P → SieveRow F → ℝ) (f : SieveRow F → ℝ) (y : SieveRow F) :
    solveRows F ok a c b f y = if ok (rowActive F y) then rowOp F a c b f y else f y := rfl

lemma solveRows_onto {H : ℕ} (hok : ∀ J, ok J → J.card ≤ H)
    {a : SieveRow F → ℝ} {b : P → SieveRow F → ℝ} (hl : rowLower F H a c b) :
    Surjective (solveRows F ok a c b) := by
  apply LinearMap.injective_iff_surjective.mp
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  have he (y : SieveRow F) : (if ok (rowActive F y) then rowOp F a c b g y else g y) = 0 :=
    congrFun hg y
  have hs (y : SieveRow F) (hy : g y ≠ 0) : ok (rowActive F y) := by
    by_contra hn
    exact hy ((ite_eq_right hn).symm.trans (he y))
  have hh := hl g (fun y hy => hok _ (hs y hy))
  have hz : rowQuad F a c b g = 0 := by
    apply sum_eq_zero
    intro y _
    by_cases hy : g y = 0
    · rw [hy,zero_mul]
    have ho := he y
    rw [ite_eq_left (hs y hy)] at ho
    rw [ho,mul_zero]
  rw [hz] at hh
  funext y
  have hv := single_le_sum (f := fun x => g x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ y)
  change g y = 0
  nlinarith

omit [∀ p, Fintype (F p)] in
lemma row_zero_active : rowActive F 0 = ∅ := by ext; simp [mem_active]

theorem solve_vacuum {H : ℕ} (hok : ∀ J, ok J → J.card ≤ H) (hz : ok ∅)
    (hl : ∀ β, rowLower F H (profile F π d β) c (rowMask F π β φ)) :
    ∃ u, VacuumSolution F π ok d c φ u := by
  have hs (β : AddChar Γ ℂ) := solveRows_onto F hok (hl β)
    (fun x => if x = 0 then 1 else 0)
  choose u hu using hs
  have he (β : AddChar Γ ℂ) (x : SieveRow F) := congrFun (hu β) x
  refine ⟨u, ?_, ?_⟩
  · intro β x hx
    have hx0 := he β x
    rw [solveRows_apply] at hx0
    by_cases h0 : x = 0
    · rwa [h0,row_zero_active]
    by_contra hn
    rw [ite_eq_right hn, ite_eq_right h0] at hx0
    exact hx hx0
  intro β x hx
  have hx0 := he β x
  rw [solveRows_apply, ite_eq_left hx] at hx0
  exact hx0

theorem vacuum_energy (h : VacuumSolution F π ok d c φ U)
    {H : ℕ} (hok : ∀ J, ok J → J.card ≤ H) (β : AddChar Γ ℂ)
    (hl : rowLower F H (profile F π d β) c (rowMask F π β φ)) :
    (∑ y, U β y ^ 2) ≤ 4 := by
  have hh := hl (U β) (fun y hy => hok _ (h.support _ _ hy))
  have he : rowQuad F (profile F π d β) c (rowMask F π β φ) (U β) = U β 0 := by
    unfold rowQuad
    calc
      _ = ∑ y, U β y * if y = 0 then (1:ℝ) else 0 := by
        refine sum_congr rfl fun y _ => ?_
        by_cases hy : U β y = 0
        · rw [hy, zero_mul, zero_mul]
        exact congrArg (U β y * ·) (h.equation β y (h.support _ _ hy))
      _ = _ := by simp [mul_ite]
  rw [he] at hh
  have hv := single_le_sum (f := fun y => U β y ^ 2) (fun _ _ => sq_nonneg _) (mem_univ 0)
  nlinarith [sq_nonneg (U β 0 - 2)]

end
end Seven
end

-- SectionGram
section
open scoped Classical
open Finset Function
namespace Seven
noncomputable section

variable {P Γ : Type*} [AddCommGroup Γ] (F : P → Type*) [∀ p, AddCommGroup (F p)]
    (π : ∀ p, Γ →+ F p) [Fintype P]

omit [Fintype P] in
lemma row_not_used {p : P} {I : Finset P} (hp : p ∉ I) (x y : SieveRow F)
    (v : AddChar (F p) ℂ) : apart F I y (rowWrite F p x v) ↔ apart F I y x := by
  unfold apart
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [rowWrite, update_of_ne (show i ≠ p from fun h => hp (h ▸ hi))]

lemma column_free {p : P} {I : Finset P} (hp : p ∉ I)
    (U : AddChar Γ ℂ → SieveRow F → ℝ) (β : AddChar Γ ℂ)
    (y x : SieveRow F) (v : AddChar (F p) ℂ) :
    sectionMatrix F π U I β y (rowWrite F p x v) = sectionMatrix F π U I β y x := by
  simp only [sectionMatrix, slice, row_not_used F hp, shiftedColumn, anchor_free F hp]

variable [∀ p, Fintype (F p)]

def sectionGram (U : AddChar Γ ℂ → SieveRow F → ℝ) (I : Finset P)
    (y z : SieveRow F) (β : AddChar Γ ℂ) : ℝ :=
  rowGram (sectionMatrix F π U I β) (sectionMatrix F π U I β) y z

def shiftSum (p : P) (h : AddChar Γ ℂ → ℝ) (β : AddChar Γ ℂ) :=
  (Fintype.card (F p):ℝ)⁻¹ * ∑ v : AddChar (F p) ℂ, h (β + v.compAddMonoidHom (π p))

def shiftExcept (p : P) (a b : AddChar (F p) ℂ) (h : AddChar Γ ℂ → ℝ)
    (β : AddChar Γ ℂ) :=
  (Fintype.card (F p):ℝ)⁻¹ * ∑ v : AddChar (F p) ℂ,
    if v = a ∨ v = b then 0 else h (β + v.compAddMonoidHom (π p))

lemma column_average (p : P) (g : SieveRow F → ℝ) :
    ∑ x, g x = (Fintype.card (F p):ℝ)⁻¹ * ∑ v, ∑ x, g (rowWrite F p x v) := by
  rw [sum_comm (s := (univ : Finset (AddChar (F p) ℂ))), (row_coordinate F p).pass g,
    AddChar.card_eq,inv_mul_cancel_left₀ (by positivity)]

set_option maxHeartbeats 700000 in
theorem source_gram (U : AddChar Γ ℂ → SieveRow F → ℝ) (c : ℝ)
    (φ : P → AddChar Γ ℂ → ℝ) (I : Finset P) (p : P) (β : AddChar Γ ℂ) (y z : SieveRow F) :
    let G := sectionSource F π U c φ I β p
    rowGram G G y z = (c / Fintype.card (F p))^2 *
      rowMask F π β φ p y ^ 2 * rowMask F π β φ p z ^ 2 *
      shiftExcept F π p (y p) (z p)
        (sectionGram F π U (I.erase p) (rowWrite F p y 0) (rowWrite F p z 0)) β := by
  dsimp only [rowGram]
  rw [column_average F p,shiftExcept]
  let r := (c / Fintype.card (F p))^2 * rowMask F π β φ p y ^ 2 * rowMask F π β φ p z ^ 2
  rw [mul_left_comm r]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have he (x : SieveRow F) (u : AddChar (F p) ℂ) :
      rowWrite F p x u p = u := (row_coordinate F p).read x u
  by_cases hv : v = y p ∨ v = z p
  · rw [ite_eq_left hv, mul_zero]
    rcases hv with h|h
    · simp only [sectionSource,he,h,ite_true,zero_mul,sum_const_zero]
    simp only [sectionSource,he,h,ite_true,mul_zero,sum_const_zero]
  rw [ite_eq_right hv, sectionGram, rowGram, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [sectionSource,he,ite_eq_right (not_or.mp hv).1,ite_eq_right (not_or.mp hv).2,
    column_free F π (notMem_erase _ _)]
  dsimp only [r]
  rw [div_eq_mul_inv]
  ring

variable [Fintype Γ]

omit [Fintype P] [Fintype Γ] in
lemma shift_expand (p : P) (a b : AddChar (F p) ℂ) (g : AddChar Γ ℂ → ℝ)
    (β : AddChar Γ ℂ) :
    shiftExcept F π p a b g β = shiftSum F π p g β -
      (Fintype.card (F p):ℝ)⁻¹ *
        (g (β + a.compAddMonoidHom (π p)) + if a = b then 0 else g (β + b.compAddMonoidHom (π p))) := by
  let h (v : AddChar (F p) ℂ) := g (β + v.compAddMonoidHom (π p))
  have he (v : AddChar (F p) ℂ) :
      (if v = a ∨ v = b then 0 else h v) = h v - ((if v = a then h a else 0) +
        (if v = b then (if a = b then 0 else h b) else 0)) := by
    by_cases hv : v = a
    · subst v; by_cases hab : a = b <;> simp [hab]
    by_cases hv' : v = b
    · subst v; simp [hv,Ne.symm hv]
    simp [hv,hv']
  unfold shiftExcept shiftSum
  rw [← mul_sub]
  congr 1
  change (∑ v, if v = a ∨ v = b then 0 else h v) = _
  simp_rw [he,sum_sub_distrib,sum_add_distrib]
  simp [h]

omit [Fintype P] in
theorem shift_contraction (p : P) (g : AddChar Γ ℂ → ℝ) :
    ∑ β, shiftSum F π p g β ^ 2 ≤ ∑ β, g β ^ 2 := by
  let q : ℝ := Fintype.card (F p)
  have hq : 0 < q := by unfold q; positivity
  have hh (β : AddChar Γ ℂ) :
      shiftSum F π p g β ^ 2 ≤ q⁻¹ * ∑ v : AddChar (F p) ℂ,
        g (β + v.compAddMonoidHom (π p)) ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : AddChar (F p) ℂ => (1:ℝ))
      (fun v => g (β + v.compAddMonoidHom (π p)))
    simp only [one_pow, one_mul, sum_const, card_univ, nsmul_eq_mul, AddChar.card_eq, mul_one] at h
    unfold shiftSum
    dsimp [q]
    field_simp
    exact h
  apply (sum_le_sum fun β _ => hh β).trans
  rw [← mul_sum, sum_comm]
  have ht (v : AddChar (F p) ℂ) : ∑ β, g (β + v.compAddMonoidHom (π p)) ^ 2 = ∑ β, g β^2 :=
    Equiv.sum_comp (Equiv.addRight _) (fun β => g β^2)
  simp only [ht,sum_const,card_univ,AddChar.card_eq,nsmul_eq_mul,q,inv_mul_cancel_left₀
    (by positivity : (Fintype.card (F p):ℝ) ≠ 0),le_refl]

omit [Fintype P] in
lemma shift_holes (p : P) (a b : AddChar (F p) ℂ) (g : AddChar Γ ℂ → ℝ) :
    (∑ β, (shiftSum F π p g β - shiftExcept F π p a b g β)^2) ≤
      4 * (Fintype.card (F p):ℝ)⁻¹ ^ 2 * ∑ β, g β ^ 2 := by
  let G (v : AddChar (F p) ℂ) (β : AddChar Γ ℂ) := g (β + v.compAddMonoidHom (π p))
  have ht (v : AddChar (F p) ℂ) : ∑ β, G v β ^ 2 = ∑ β, g β^2 :=
    Equiv.sum_comp (Equiv.addRight _) (fun β => g β^2)
  let q : ℝ := (Fintype.card (F p):ℝ)⁻¹
  have hh (β : AddChar Γ ℂ) : (shiftSum F π p g β - shiftExcept F π p a b g β)^2 ≤
      q^2 * (2 * (G a β ^ 2 + G b β ^ 2)) := by
    rw [shift_expand, sub_sub_cancel, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    change (G a β + (if a = b then 0 else G b β))^2 ≤ _
    split <;> nlinarith [sq_nonneg (G a β - G b β),sq_nonneg (G a β),sq_nonneg (G b β)]
  apply (sum_le_sum fun β _ => hh β).trans_eq
  rw [← mul_sum, ← mul_sum, sum_add_distrib, ht, ht]
  unfold q
  ring

omit [Fintype P] in
lemma shift_except_energy (p : P) (a b : AddChar (F p) ℂ) (g : AddChar Γ ℂ → ℝ) :
    (∑ β, shiftExcept F π p a b g β ^ 2) ≤
      2 * ∑ β, shiftSum F π p g β ^ 2 +
      8 * (Fintype.card (F p):ℝ)⁻¹ ^ 2 * ∑ β, g β ^ 2 := by
  let x := shiftSum F π p g
  let y := shiftExcept F π p a b g
  have hh (β) : y β ^ 2 ≤ 2 * x β ^ 2 + 2 * (x β - y β)^2 := by
    nlinarith only [sq_nonneg (2*x β - y β)]
  apply (sum_le_sum fun β _ => hh β).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (shift_holes F π p a b g)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

def screen (h : AddChar Γ ℂ → ℝ) (y : SieveRow F) (g : AddChar Γ ℂ → ℝ)
    (β : AddChar Γ ℂ) := h (β + rowShift F π y) * g β

omit [∀ p, Fintype (F p)] in
lemma screen_bound {h : AddChar Γ ℂ → ℝ} (hh : ∀ ξ, |h ξ| ≤ 1)
    (y : SieveRow F) (g : AddChar Γ ℂ → ℝ) :
    (∑ β, screen F π h y g β ^ 2) ≤ ∑ β, g β ^ 2 := by
  refine sum_le_sum fun β _ => ?_
  rw [screen, mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (hh _)

omit [Fintype Γ] in
lemma screen_agree {φ : P → AddChar Γ ℂ → ℝ} {h : AddChar Γ ℂ → ℝ}
    (hc : FibreConstant F π φ) (hs : ∀ p ξ, φ p ξ ≠ 0 → h ξ = 1)
    (p : P) (y : SieveRow F) (β : AddChar Γ ℂ)
    (hy : rowMask F π β φ p y ≠ 0) (a b : AddChar (F p) ℂ)
    (g : AddChar Γ ℂ → ℝ) :
    shiftExcept F π p a b g β =
      shiftExcept F π p a b (screen F π h (rowWrite F p y 0) g) β := by
  have hk (v : AddChar (F p) ℂ) :
      φ p (β + v.compAddMonoidHom (π p) + rowShift F π (rowWrite F p y 0)) =
        rowMask F π β φ p y := by
    have he := rowShift_change F π y p (y p)
    rw [update_eq_self] at he
    rw [rowMask, he, ← add_assoc, hc p, rowWrite, add_right_comm, hc p]
  unfold shiftExcept
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [screen,hs p _ (by rwa [hk]), one_mul]

def sourceBudget (p : P) (g : AddChar Γ ℂ → ℝ) (h : AddChar Γ ℂ → ℝ)
    (y : SieveRow F) :=
  2 * (∑ β, shiftSum F π p (screen F π h y g) β ^ 2) +
    8 * (Fintype.card (F p):ℝ)⁻¹ ^ 2 * ∑ β, g β ^ 2

set_option maxHeartbeats 600000 in
lemma source_bound (U : AddChar Γ ℂ → SieveRow F → ℝ) (c : ℝ)
    {φ : P → AddChar Γ ℂ → ℝ} {h : AddChar Γ ℂ → ℝ}
    (hc : FibreConstant F π φ) (hs : ∀ p ξ, φ p ξ ≠ 0 → h ξ = 1)
    (hh : ∀ ξ, |h ξ| ≤ 1) (hφ : ∀ p ξ, |φ p ξ| ≤ 1)
    (I : Finset P) (p : P) (y z : SieveRow F) :
    (∑ β, (rowGram (sectionSource F π U c φ I β p)
      (sectionSource F π U c φ I β p) y z)^2) ≤
      (c / Fintype.card (F p))^4 * sourceBudget F π p
        (sectionGram F π U (I.erase p) (rowWrite F p y 0) (rowWrite F p z 0)) h
        (rowWrite F p y 0) := by
  let g := sectionGram F π U (I.erase p) (rowWrite F p y 0) (rowWrite F p z 0)
  let G := screen F π h (rowWrite F p y 0) g
  have ht : (∑ β, shiftExcept F π p (y p) (z p) G β ^ 2) ≤
      sourceBudget F π p g h (rowWrite F p y 0) := by
    refine (shift_except_energy F π p (y p) (z p) G).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (screen_bound F π hh _ g)
      (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun β _ => ?_
  rw [source_gram F π U c φ I p β y z]
  by_cases hy : rowMask F π β φ p y = 0
  · rw [hy]
    simp only [zero_pow (by decide : 2≠0), mul_zero, zero_mul]
    positivity
  have hv (w : SieveRow F) : |rowMask F π β φ p w| ≤ 1 := hφ p _
  rw [screen_agree F π hc hs p y β hy, mul_pow, mul_pow, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hm (w) : (rowMask F π β φ p w ^ 2)^2 ≤ 1 := by
    rw [← sq_abs (rowMask F π β φ p w)]
    exact pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) (hv w))
  apply (mul_le_of_le_one_right (by positivity) (hm z)).trans
  apply (mul_le_of_le_one_right (by positivity) (hm y)).trans
  exact le_of_eq (by ring)

end
end Seven
end

-- SectionSum
section
open scoped Classical
open Finset Function
namespace Seven
noncomputable section

variable {Y A : Type*} [Fintype Y] [Fintype A] [DecidableEq A]

def linkMass (q a : ℝ) := q * (1 + (q - 1) * a)

omit [Fintype Y] in
lemma link_sum (a : ℝ) :
    (∑ u : A, ∑ v : A, if u = v then (1:ℝ) else a) = linkMass (Fintype.card A) a := by
  have he (u v : A) : (if u = v then (1:ℝ) else a) = (if u = v then 1-a else 0) + a := by
    split <;> ring
  simp_rw [he,sum_add_distrib]
  simp [linkMass]
  ring

set_option maxHeartbeats 450000 in
lemma Coordinate.link_relax {s : Y → A} {write : Y → A → Y} (h : Coordinate s write)
    (b : A) {a : ℝ} (ha : 0 ≤ a) (w : Y → Y → ℝ)
    (hw : ∀ y z u v, w (write y u) (write z v) = w y z)
    (g : Y → Y → ℝ) (hg : ∀ y z, 0 ≤ w y z * g y z) :
    (∑ y, ∑ z, Coordinate.link s a w y z * g (write y b) (write z b)) ≤
    linkMass (Fintype.card A) a * ∑ y, ∑ z, w y z * g y z := by
  have : Nonempty A := ⟨b⟩
  have hm : 0 ≤ linkMass (Fintype.card A) a := by
    rw [← link_sum (A := A)]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card A : ℝ)^2)
  rw [← h.pass_two, mul_left_comm _ (linkMass _ _), ← h.pass_two, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  simp only [Coordinate.link,hw,h.read,h.last,mul_assoc,← sum_mul,link_sum]
  apply mul_le_mul_of_nonneg_left _ hm
  have ht (u v : A) : 0 ≤ w y z * g (write y u) (write z v) := by
    simpa only [hw] using hg (write y u) (write z v)
  exact (single_le_sum (f := fun v => w y z * g (write y b) (write z v))
    (fun v _ => ht b v) (mem_univ b)).trans (single_le_sum
    (f := fun u => ∑ v, w y z * g (write y u) (write z v))
    (fun u _ => sum_nonneg fun v _ => ht u v) (mem_univ b))

variable {P Γ : Type*} [AddCommGroup Γ] (F : P → Type*) [∀ p, AddCommGroup (F p)]
    (π : ∀ p, Γ →+ F p) [Fintype P] [∀ p, Fintype (F p)] [Fintype Γ]

def gramTotal (r : P → ℝ) (I : Finset P)
    (G : AddChar Γ ℂ → SieveRow F → SieveRow F → ℝ) :=
  ∑ β, gramEnergy (rowWeight F r I) (G β)

lemma total_expand (r : P → ℝ) (I : Finset P)
    (G : AddChar Γ ℂ → SieveRow F → SieveRow F → ℝ) :
    gramTotal F r I G = ∑ y, ∑ z, rowWeight F r I y z *
      ∑ β, rowGram (G β) (G β) y z ^ 2 := by
  unfold gramTotal gramEnergy gramMixed
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun z _ => (mul_sum _ _ _).symm

def sectionTotal (U : AddChar Γ ℂ → SieveRow F → ℝ) (r : P → ℝ) (I : Finset P) :=
  gramTotal F r I (sectionMatrix F π U I)

def budgetTotal (U : AddChar Γ ℂ → SieveRow F → ℝ) (r : P → ℝ) (I : Finset P)
    (h : AddChar Γ ℂ → ℝ) (p : P) :=
  ∑ y, ∑ z, rowWeight F r I y z * sourceBudget F π p (sectionGram F π U I y z) h y

def sourceFactor (r : P → ℝ) (c : ℝ) (p : P) :=
  (c / Fintype.card (F p))^4 * linkMass (Fintype.card (F p)) ((r p)^2)

lemma budget_nonneg (U : AddChar Γ ℂ → SieveRow F → ℝ) (r : P → ℝ) (I : Finset P)
    (h : AddChar Γ ℂ → ℝ) (p : P) : 0 ≤ budgetTotal F π U r I h p := by
  unfold budgetTotal rowWeight sourceBudget
  positivity

set_option maxHeartbeats 550000 in
theorem source_total (U : AddChar Γ ℂ → SieveRow F → ℝ) (c : ℝ) (r : P → ℝ)
    {φ : P → AddChar Γ ℂ → ℝ} {h : AddChar Γ ℂ → ℝ}
    (hc : FibreConstant F π φ) (hs : ∀ p ξ, φ p ξ ≠ 0 → h ξ = 1)
    (hh : ∀ ξ, |h ξ| ≤ 1) (hφ : ∀ p ξ, |φ p ξ| ≤ 1)
    {I : Finset P} {p : P} (hp : p ∈ I) :
    gramTotal F r I (fun β => sectionSource F π U c φ I β p) ≤
      sourceFactor F r c p * budgetTotal F π U r (I.erase p) h p := by
  let J := I.erase p
  have hj : p ∉ J := notMem_erase p I
  let g (y z) := sourceBudget F π p (sectionGram F π U J y z) h y
  have hg (y z) : 0 ≤ rowWeight F r J y z * g y z := by
    unfold rowWeight g sourceBudget
    positivity
  have ht := (row_coordinate F p).link_relax 0 (sq_nonneg (r p)) _
    (row_weight_free F hj r) g hg
  have he : rowWeight F r I =
      Coordinate.link (fun x => x p) (r p ^ 2) (rowWeight F r J) := by
    rw [← row_weight_insert F hj, show insert p J = I from insert_erase hp]
  rw [AddChar.card_eq, ← he] at ht
  rw [total_expand,sourceFactor,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [mul_left_comm _ (rowWeight _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (source_bound F π U c hc hs hh hφ I p y z) (sq_nonneg _)


lemma sum_at_erase (𝒟 : Finset (Finset P)) (hd : ∀ I ∈ 𝒟, ∀ p ∈ I, I.erase p ∈ 𝒟)
    (g : Finset P → P → ℝ) (hg : ∀ I p, 0 ≤ g I p) :
    (∑ I ∈ 𝒟, ∑ p ∈ I, g (I.erase p) p) ≤ ∑ I ∈ 𝒟, ∑ p, g I p := by
  have he (I : Finset P) :
      (∑ p ∈ I, g (I.erase p) p) = ∑ p, if p ∈ I then g (I.erase p) p else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [he]
  rw [sum_comm, sum_comm (s := 𝒟)]
  refine sum_le_sum fun p _ => ?_
  rw [← sum_filter]
  let S := 𝒟.filter (fun I => p ∈ I)
  have hin : Set.InjOn (fun I : Finset P => I.erase p) ↑S := by
    intro I hi J hj hij
    obtain ⟨_,hi'⟩ := mem_filter.mp hi
    obtain ⟨_,hj'⟩ := mem_filter.mp hj
    change I.erase p = J.erase p at hij
    rw [← insert_erase hi', hij, insert_erase hj']
  have hsub : S.image (fun I => I.erase p) ⊆ 𝒟 := by
    intro J hj
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hj
    exact hd I (mem_filter.mp hi).1 p (mem_filter.mp hi).2
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun I => g I p) hsub
    (fun I _ _ => hg I p))
  rw [sum_image hin]

theorem sum_recur (𝒟 : Finset (Finset P)) (h0 : ∅ ∈ 𝒟)
    (hd : ∀ I ∈ 𝒟, ∀ p ∈ I, I.erase p ∈ 𝒟)
    (E : Finset P → ℝ) (g : Finset P → P → ℝ) (hg : ∀ I p, 0 ≤ g I p)
    {a : ℝ} (ha : 0 < a) (b : Finset P → ℝ)
    (he : ∀ I ∈ 𝒟, I.Nonempty → a * E I ≤ ∑ p ∈ I, g (I.erase p) p)
    (hs : ∀ I ∈ 𝒟, (∑ p, g I p) ≤ a / 2 * E I + a / 2 * b I) :
    (∑ I ∈ 𝒟, E I) ≤ 2 * E ∅ + ∑ I ∈ 𝒟, b I := by
  have he' : ∀ I ∈ 𝒟, a * E I ≤ (if I = ∅ then a * E ∅ else 0) +
      ∑ p ∈ I, g (I.erase p) p := by
    intro I hI
    rcases I.eq_empty_or_nonempty with h|h
    · simp [h]
    rw [ite_eq_right h.ne_empty,zero_add]
    exact he I hI h
  have hh := sum_le_sum he'
  rw [← mul_sum,sum_add_distrib,sum_ite_eq',ite_eq_left h0] at hh
  have hm := (sum_at_erase 𝒟 hd g hg).trans (sum_le_sum hs)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hm
  apply le_of_mul_le_mul_left _ ha
  linarith only [hh,hm]


structure RowSetup (𝒟 : Finset (Finset P)) (d : AddChar Γ ℂ → ℝ) (c : ℝ)
    (φ : P → AddChar Γ ℂ → ℝ) (h : AddChar Γ ℂ → ℝ)
    (r : P → ℝ) (H : ℕ) (ε t D : ℝ) : Prop where
  base : ∅ ∈ 𝒟
  down : ∀ I ∈ 𝒟, ∀ p ∈ I, I.erase p ∈ 𝒟
  size : ∀ I ∈ 𝒟, I.card ≤ H
  penalty : 0 ≤ c
  fixed : FibreConstant F π φ
  cap : ∀ p ξ, |φ p ξ| ≤ 1
  agree : ∀ p ξ, φ p ξ ≠ 0 → h ξ = 1
  mask : ∀ ξ, |h ξ| ≤ 1
  nonneg : ∀ p, 0 ≤ r p
  unit : ∀ p, r p ≤ 1
  eps : 0 ≤ ε
  large : ∀ p, 1 ≤ ε^2 * Fintype.card (F p) * r p ^ 2
  large' : ∀ p, 1 ≤ (Fintype.card (F p):ℝ) * r p ^ 2
  small : c * H * ε ≤ 1/4
  time : 0 < t
  time' : 12 * H * t ≤ 1
  bound : 0 ≤ D
  diff : H * D ≤ t^3/4
  cost : ∀ p, c^4 ≤ D * Fintype.card (F p)
  lower : ∀ β, rowLower F H (profile F π d β) c (rowMask F π β φ)

variable {𝒟 : Finset (Finset P)} {d h : AddChar Γ ℂ → ℝ} {φ : P → AddChar Γ ℂ → ℝ}
    {r : P → ℝ} {H : ℕ} {c ε t D : ℝ} {U : AddChar Γ ℂ → SieveRow F → ℝ}

theorem section_step (s : RowSetup F π 𝒟 d c φ h r H ε t D)
    (u : VacuumSolution F π (· ∈ 𝒟) d c φ U) {I : Finset P}
    (hi : I ∈ 𝒟) (hne : I.Nonempty) :
    t^3/4 * sectionTotal F π U r I ≤
      ∑ p ∈ I, sourceFactor F r c p * budgetTotal F π U r (I.erase p) h p := by
  have hh : (I.card:ℝ) ≤ H := by exact_mod_cast s.size _ hi
  have h1 := s.time.le
  have h2 := s.penalty
  have h3 := s.eps
  have h4 := s.bound
  have he (β) := section_energy F π u hne β s.size s.penalty s.fixed s.cap s.nonneg
    s.unit s.eps s.large s.large' (le_trans (by gcongr) s.small) h1
    (le_trans (by gcongr) s.time') (le_trans (by gcongr) s.diff) (fun p _ => s.cost p) (s.lower β)
  unfold sectionTotal gramTotal
  rw [mul_sum]
  apply (sum_le_sum fun β _ => he β).trans
  rw [sum_comm]
  exact sum_le_sum fun p hp => source_total F π U c r s.fixed s.agree s.mask s.cap hp

omit [Fintype P] in
lemma sourceFactor_nonneg (r : P → ℝ) (c : ℝ) (p : P) : 0 ≤ sourceFactor F r c p := by
  have hq : (1:ℝ) ≤ Fintype.card (F p) := by exact_mod_cast Fintype.card_pos (α := F p)
  unfold sourceFactor linkMass
  have : 0 ≤ (Fintype.card (F p):ℝ) - 1 := sub_nonneg.mpr hq
  positivity

def sourcePrice (r w : P → ℝ) (c : ℝ) (p : P) := w p * sourceFactor F r c p

set_option maxHeartbeats 600000 in
theorem section_sum (s : RowSetup F π 𝒟 d c φ h r H ε t D)
    (u : VacuumSolution F π (· ∈ 𝒟) d c φ U)
    {w : P → ℝ} (hw : ∀ p, 0 ≤ w p) (B : ℝ)
    (hs : ∀ I ∈ 𝒟, (∑ p, sourcePrice F r w c p * budgetTotal F π U r I h p) ≤
      t^3/4/2 * sectionTotal F π U r I + t^3/4/2 * B) :
    (∑ I ∈ 𝒟, (∏ p ∈ I, w p) * sectionTotal F π U r I) ≤
      2 * sectionTotal F π U r ∅ + (∑ I ∈ 𝒟, ∏ p ∈ I, w p) * B := by
  let g (I : Finset P) (p : P) :=
    (∏ j ∈ I, w j) * (sourcePrice F r w c p * budgetTotal F π U r I h p)
  have hn (I : Finset P) : 0 ≤ ∏ j ∈ I, w j := prod_nonneg (fun j _ => hw j)
  have hg (I p) : 0 ≤ g I p := mul_nonneg (hn _) (mul_nonneg
    (mul_nonneg (hw _) (sourceFactor_nonneg F _ _ _)) (budget_nonneg F π _ _ _ _ _))
  have ht := s.time
  rw [sum_mul]
  refine le_trans (sum_recur 𝒟 s.base s.down (fun I => (∏ p ∈ I, w p) * sectionTotal F π U r I)
    g hg (by positivity : 0 < t^3/4) (fun I => (∏ p ∈ I, w p) * B) ?_ ?_) (by simp)
  · intro I hi hne
    rw [mul_left_comm]
    apply (mul_le_mul_of_nonneg_left (section_step F π s u hi hne) (hn I)).trans_eq
    rw [mul_sum]
    refine sum_congr rfl fun p hp => ?_
    unfold g sourcePrice
    rw [← mul_prod_erase I w hp]
    ring
  · intro I hi
    unfold g
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (hs I hi) (hn I)).trans_eq (by ring)

end
end Seven
end

