import Conjectures.Erdos.P838.TreePack
import Conjectures.Erdos.P838.PosetOrders

noncomputable section
open Finset
open scoped Classical
namespace Erdos838.Tree

abbrev Cell := ℕ × ℕ
abbrev Record := List Cell
abbrev Event := ℝ × ℕ

structure State where
  s : Finset Pt
  μ : Pt → ℝ
  law : Poset.IsLaw s μ

structure Sensor (X : State) where
  obs : Finset Event
  pr : Event → ℝ
  law : Poset.IsLaw obs pr
  step : Event → State
  smaller : ∀ o ∈ obs, (step o).s ⊆ X.s
  mean : ∀ f : Pt → ℝ,
    (∑ o ∈ obs, pr o * ∑ i ∈ (step o).s, (step o).μ i * f i) =
      ∑ i ∈ X.s, X.μ i * f i

variable {R : Rules} {X : State} {S A B U D : Finset Pt} {μ : Pt → ℝ} {ρ : ℝ}

def fiber {α : Type} (S : Finset Pt) (f : Pt → α) (a : α) : Finset Pt :=
  S.filter fun i => f i = a

@[simp] lemma mem_fiber {α : Type} {i : Pt} {f : Pt → α} {a : α} :
    i ∈ fiber S f a ↔ i ∈ S ∧ f i = a := mem_filter

lemma fiber_sub {α : Type} (S : Finset Pt) (f : Pt → α) (a : α) :
    fiber S f a ⊆ S := filter_subset _ _

def piece (S : Finset Pt) (W : Pt → Record) (w : Record) (f : Pt → Cell) (c : Cell) :=
  fiber (fiber S W w) f c

@[simp] lemma mem_piece {i : Pt} {W : Pt → Record} {w : Record} {f : Pt → Cell} {c : Cell} :
    i ∈ piece S W w f c ↔ (i ∈ S ∧ W i = w) ∧ f i = c := by simp [piece]

def save (W : Pt → Record) (f : Pt → Cell) (i : Pt) := f i :: W i

lemma fiber_save (S : Finset Pt) (W : Pt → Record) (w : Record) (f : Pt → Cell) (c : Cell) :
    fiber S (save W f) (c::w) = piece S W w f c := by
  ext a
  simp [save, and_assoc, and_comm]

lemma mass_inter (μ : Pt → ℝ) (S A : Finset Pt) :
    mass μ (S ∩ A) = ∑ i ∈ S, μ i * (if i ∈ A then (1 : ℝ) else 0) := by
  rw [mass]
  simp only [mul_ite,mul_one,mul_zero,←sum_filter,filter_mem_eq_inter]

lemma Sensor.mean_mass (Z : Sensor X) (W : Finset Pt) :
    (∑ o ∈ Z.obs, Z.pr o * mass (Z.step o).μ ((Z.step o).s ∩ W)) =
      mass X.μ (X.s ∩ W) := by
  simp_rw [mass_inter]
  exact Z.mean _

lemma Sensor.mean_sub (Z : Sensor X) (hw : A ⊆ X.s) :
    (∑ o ∈ Z.obs, Z.pr o * mass (Z.step o).μ ((Z.step o).s ∩ A)) = mass X.μ A := by
  rw [Z.mean_mass,inter_eq_right.mpr hw]

lemma mass_fiber_sum {α : Type} (S : Finset Pt) (μ : Pt → ℝ) (f : Pt → α)
    {T : Finset α} (hm : ∀ i ∈ S, f i ∈ T) :
    (∑ w ∈ T, mass μ (fiber S f w)) = mass μ S := by
  exact sum_fiberwise_of_maps_to hm μ

lemma mass_fiber_sum_diff {α : Type} (S A : Finset Pt) (μ : Pt → ℝ) (f : Pt → α)
    {T : Finset α} (hm : ∀ i ∈ S, f i ∈ T) :
    (∑ w ∈ T, mass μ (fiber S f w \ A)) = mass μ (S \ A) := by
  rw [←mass_fiber_sum (S \ A) μ f (T := T) (fun i hi => hm i (mem_sdiff.mp hi).1)]
  apply sum_congr rfl
  intro w _
  congr 1
  ext i
  simp only [mem_fiber,mem_sdiff]
  tauto

@[simp] lemma worth_empty (R : Rules) (μ : Pt → ℝ) (ρ : ℝ) (D : Finset Pt) :
    worth R μ ρ D ∅ = 0 := by
  obtain ⟨U,_,he⟩ := worth_attained R μ ρ D ∅
  rw [he]
  simp [mass]

def value (R : Rules) (X : State) (ρ : Record → ℝ) (D : Finset Pt) (W : Pt → Record) :=
  ∑ w ∈ X.s.image W, worth R X.μ (ρ w) D (fiber X.s W w)

lemma value_nonneg (R : Rules) (X : State) {ρ : Record → ℝ} (D : Finset Pt) (W : Pt → Record)
    (hp : ∀ w ∈ X.s.image W, 0 ≤ ρ w) :
    0 ≤ value R X ρ D W :=
  sum_nonneg fun w hw => worth_nonneg _ X.law (hp w hw) _ (fiber_sub _ _ _)

lemma value_le (R : Rules) (X : State) (ρ : Record → ℝ) (D : Finset Pt) (W : Pt → Record) :
    value R X ρ D W ≤ 1 := by
  refine (sum_le_sum (s := X.s.image W)
    (fun w _ => worth_mass R X.law (ρ w) D (fiber_sub X.s W w))).trans ?_
  rw [mass_fiber_sum X.s X.μ W (fun _ hi => mem_image_of_mem W hi)]
  exact X.law.total.le

lemma value_extend (R : Rules) (X : State) (ρ : Record → ℝ) (D : Finset Pt) (W : Pt → Record)
    {V : Finset Record} (h : X.s.image W ⊆ V) :
    value R X ρ D W = ∑ w ∈ V, worth R X.μ (ρ w) D (fiber X.s W w) := by
  apply sum_subset h
  intro w _ hw
  have he : fiber X.s W w = ∅ := eq_empty_of_forall_notMem fun i hi =>
    hw (mem_image.mpr ⟨i,mem_fiber.mp hi⟩)
  rw [he,worth_empty]

lemma value_save (R : Rules) (X : State) (ρ : Record → ℝ) (D : Finset Pt)
    (W : Pt → Record) (f : Pt → Cell) (h : X.s ⊆ S) :
    value R X ρ D (save W f) =
      ∑ w ∈ S.image W, ∑ c ∈ S.image f,
        worth R X.μ (ρ (c::w)) D (piece X.s W w f c) := by
  let pack : Record × Cell → Record := fun z => z.2 :: z.1
  have hi : Function.Injective pack := by
    intro a b he
    exact Prod.ext (List.cons.inj he).2 (List.cons.inj he).1
  have hm : X.s.image (save W f) ⊆ ((S.image W) ×ˢ (S.image f)).image pack := by
    intro w hw
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨(W i,f i),mem_product.mpr
      ⟨mem_image_of_mem W (h hi'),mem_image_of_mem f (h hi')⟩,rfl⟩
  rw [value_extend _ _ _ _ _ hm,sum_image hi.injOn,sum_product]
  simp only [pack, fiber_save]

lemma Sensor.worth_step (Z : Sensor X) (R : Rules) (hp : 0 ≤ ρ)
    (D U A : Finset Pt) (hU : U ⊆ X.s) :
    (∑ o ∈ Z.obs, Z.pr o * worth R (Z.step o).μ ρ D ((Z.step o).s ∩ U)) ≤
      mass X.μ U * gain R ρ (D ∩ U ∩ A) + mass X.μ (U \ A) := by
  let g := gain R ρ (D ∩ U ∩ A)
  calc
    _ ≤ ∑ o ∈ Z.obs, Z.pr o * (mass (Z.step o).μ ((Z.step o).s ∩ U) * g +
        mass (Z.step o).μ ((Z.step o).s ∩ (U \ A))) := by
      apply sum_le_sum
      intro o ho
      apply mul_le_mul_of_nonneg_left _ (Z.law.pos o ho).le
      have he : ((Z.step o).s ∩ U) \ ((Z.step o).s ∩ U ∩ A) = (Z.step o).s ∩ (U \ A) := by
        ext i
        simp only [mem_sdiff,mem_inter]
        tauto
      have hsub : D ∩ ((Z.step o).s ∩ U ∩ A) ⊆ D ∩ U ∩ A := by
        intro i hi
        simp only [mem_inter] at *
        tauto
      have hw := worth_le R (Z.step o).μ ρ D
        (show (Z.step o).s ∩ U ∩ A ⊆ (Z.step o).s ∩ U from inter_subset_left)
      rw [he] at hw
      exact hw.trans (add_le_add_left
        (mul_le_mul_of_nonneg_left (gain_mono R hp hsub)
          (mass_nonneg (Z.step o).law inter_subset_left)) _)
    _ = _ := by
      simp_rw [mul_add,←mul_assoc]
      rw [sum_add_distrib,←sum_mul,Z.mean_sub hU,Z.mean_sub (sdiff_subset.trans hU)]

lemma Sensor.inactive (Z : Sensor X) (R : Rules) {ρ : Record → ℝ}
    (D : Finset Pt) (W : Pt → Record) (hp : ∀ w ∈ X.s.image W, 0 ≤ ρ w) :
    (∑ o ∈ Z.obs, Z.pr o * value R (Z.step o) ρ D W) ≤ value R X ρ D W := by
  have hv (o : Event) (ho : o ∈ Z.obs) :
      value R (Z.step o) ρ D W =
      ∑ w ∈ X.s.image W, worth R (Z.step o).μ (ρ w) D ((Z.step o).s ∩ fiber X.s W w) := by
    rw [value_extend _ _ _ _ _ (image_subset_image (Z.smaller o ho))]
    refine sum_congr rfl fun w _ => ?_
    have he : fiber (Z.step o).s W w = (Z.step o).s ∩ fiber X.s W w := by
      ext a
      simp only [mem_fiber,mem_inter]
      exact ⟨fun h => ⟨h.1,Z.smaller o ho h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    rw [he]
  refine le_of_eq_of_le (sum_congr rfl (fun o ho => congrArg (fun e => Z.pr o * e) (hv o ho))) ?_
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro w hw
  obtain ⟨U,hu,he⟩ := worth_attained R X.μ (ρ w) D (fiber X.s W w)
  rw [he]
  have hs := Z.worth_step R (hp w hw) D _ U (fiber_sub X.s W w)
  rw [inter_assoc, inter_eq_right.mpr hu] at hs
  exact hs

end Erdos838.Tree
