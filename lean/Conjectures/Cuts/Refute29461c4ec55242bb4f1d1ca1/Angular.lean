import Conjectures.Cuts.Refute29461c4ec55242bb4f1d1ca1.ModelB
import Mathlib.Tactic.LinearCombination

/-! Adapted from github.com/GitDrippin/Erdos773 (Apache License 2.0, author Tyler Holland),
file Unconditional773/Angular.lean. Changes: module and visibility markers, diagnostic commands and
local irreducibility hints written with seal; modulo operators spaced; long files split. -/


/-! ## AngularLine -/

section

/-! Discrete discrepancy for one horizontal shear of a convex window. -/
open Finset Filter Classical
noncomputable section
namespace IndependentPowerAudit.Model.Angle

abbrev Plane := RealPair → ℂ

structure Window (F : Plane) (H A : ℝ) : Prop where
  bounded : ∀ p, ‖F p‖ ≤ 1
  vanishes : ∀ p, H < ‖p‖ → F p = 0
  convex : Convex ℝ (Function.support F)
  variation : ∀ p q, F p ≠ 0 → F q ≠ 0 → ‖F p-F q‖ ≤ A/H*‖p-q‖

variable {F : Plane} {H A : ℝ}

theorem Window.inside (w : Window F H A) {p : RealPair} (hp : F p ≠ 0) : ‖p‖ ≤ H :=
  le_of_not_gt (fun h => hp (w.vanishes _ h))

theorem Window.between (w : Window F H A) {x y z b : ℝ}
    (hx : F (x,b) ≠ 0) (hz : F (z,b) ≠ 0) (hxy : x ≤ y) (hyz : y ≤ z) :
    F (y,b) ≠ 0 := by
  rcases lt_or_eq_of_le (hxy.trans hyz) with h|h
  · let t := (y-x)/(z-x)
    have h₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h.le)
    have h₁ : t ≤ 1 := by unfold t; rw [div_le_iff₀ (by linarith)]; linarith
    have hl : (1-t) • (x,b) + t • (z,b) = (y,b) := by
      ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      · unfold t
        field_simp
        ring
      · ring
    have hc := w.convex hx hz (sub_nonneg.mpr h₁) h₀ (by ring)
    rw [hl] at hc
    exact hc
  · rwa [show y = x by linarith]

theorem line_variation (w : Window F H A) (hh : 0 < H) (ha : 0 ≤ A)
    (S : Finset ℤ) (y : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∑ i ∈ S, ‖F (i+t,y)-F (i,y)‖ ≤ S.card*(A/H) + 2 := by
  let P := fun i : ℤ => F (i,y) ≠ 0 ∧ F (i+t,y) = 0
  let Q := fun i : ℤ => F (i,y) = 0 ∧ F (i+t,y) ≠ 0
  have hP : (S.filter P).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have hn (a b : ℤ) (h₁ : P a) (h₂ : P b) (h : a < b) : False := by
      have h' : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
      exact w.between h₁.1 h₂.1 (by linarith) (by linarith) h₁.2
    exact le_antisymm (le_of_not_gt (hn j i (mem_filter.mp hj).2 (mem_filter.mp hi).2))
      (le_of_not_gt (hn i j (mem_filter.mp hi).2 (mem_filter.mp hj).2))
  have hQ : (S.filter Q).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have hn (a b : ℤ) (h₁ : Q a) (h₂ : Q b) (h : a < b) : False := by
      have h' : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
      exact w.between h₁.2 h₂.2 (by linarith) (by linarith) h₂.1
    exact le_antisymm (le_of_not_gt (hn j i (mem_filter.mp hj).2 (mem_filter.mp hi).2))
      (le_of_not_gt (hn i j (mem_filter.mp hi).2 (mem_filter.mp hj).2))
  have he (i : ℤ) (_ : i ∈ S) :
      ‖F (i+t,y)-F (i,y)‖ ≤ A/H + (if P i then 1 else 0) + (if Q i then 1 else 0) := by
    have ha' := div_nonneg ha hh.le
    by_cases hi : F (i,y) = 0 <;> by_cases hi' : F (i+t,y) = 0
    · simpa [P,Q,hi,hi'] using ha'
    · simp [P,Q,hi,hi']
      linarith only [ha',w.bounded (i+t,y)]
    · simp [P,Q,hi,hi']
      linarith only [ha',w.bounded (i,y)]
    · have h := w.variation (i+t,y) (i,y) hi' hi
      have hδ : ‖((i+t,y):RealPair)-((i:ℝ),y)‖ ≤ 1 := by
        simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
        rw [add_sub_cancel_left,sub_self,abs_zero,abs_of_nonneg ht]
        exact max_le ht' zero_le_one
      simpa [P,Q,hi,hi'] using h.trans (mul_le_of_le_one_right ha' hδ)
  have h := sum_le_sum he
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,sum_const,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at h
  linarith only [h,show ((S.filter P).card:ℝ) ≤ 1 by exact_mod_cast hP,
    show ((S.filter Q).card:ℝ) ≤ 1 by exact_mod_cast hQ]

end IndependentPowerAudit.Model.Angle

end

end

/-! ## AngularShear -/

section

open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Model.Angle

variable {F : Plane} {H A : ℝ} {T : ℕ}

theorem shift_line (u : ℤ → ℂ) (q : ℤ)
    (h : ∀ z, u z ≠ 0 → z ∈ side T ∧ z-q ∈ side T) :
    ∑ i ∈ side T, u (i+q) = ∑ i ∈ side T, u i := by
  let J := (side T).image fun i => i+q
  have hf : ∑ i ∈ side T, u (i+q) = ∑ i ∈ J, u i :=
    (sum_image (fun _ _ _ _ he => add_right_cancel he)).symm
  rw [hf]
  calc
    _ = ∑ i ∈ J ∪ side T, u i := sum_subset subset_union_left fun i _ hi => by
      by_contra hu
      exact hi (mem_image.mpr ⟨i-q,(h i hu).2,sub_add_cancel _ _⟩)
    _ = _ := (sum_subset subset_union_right fun i _ hi => by
      by_contra hu
      exact hi (h i hu).1).symm

theorem within {x : ℤ} (h : |(x:ℝ)| ≤ T) : x ∈ side T :=
  mem_Icc.mpr (abs_le.mp (by exact_mod_cast h))

theorem shear_row (w : Window F H A) (hh : 1 ≤ H) (ha : 1 ≤ A)
    (ht : 4*H ≤ T) (a : ℝ) (ha' : |a| ≤ 1) (b : ℤ) :
    ‖(∑ i ∈ side T, F (i+a*b,b)) - ∑ i ∈ side T, F (i,b)‖ ≤
      (side T).card*(A/H)+2 := by
  let t := a*b-(⌊a*b⌋:ℤ)
  let u := fun i : ℤ => F (i+t,b)
  have ht₀ : 0 ≤ t := sub_nonneg.mpr (Int.floor_le _)
  have ht₁ : t ≤ 1 := by unfold t; linarith [Int.lt_floor_add_one (a*b)]
  have h (z : ℤ) (hz : u z ≠ 0) : z ∈ side T ∧ z-⌊a*b⌋ ∈ side T := by
    have h₀ : ‖((z+t,b):RealPair)‖ ≤ H := w.inside hz
    obtain ⟨hx,hy⟩ := norm_prod_le_iff.mp h₀
    change ‖(z:ℝ)+t‖ ≤ H at hx
    change ‖(b:ℝ)‖ ≤ H at hy
    rw [Real.norm_eq_abs,abs_le] at hx
    rw [Real.norm_eq_abs] at hy
    have h₁ : |a*b| ≤ H := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha').trans hy
    constructor
    · exact within (abs_le.mpr (by constructor <;> linarith))
    · apply within
      rw [Int.cast_sub]
      unfold t at hx
      exact abs_le.mpr (by constructor <;> linarith [abs_le.mp h₁])
  have he (i : ℤ) : F (i+a*b,b) = u (i+⌊a*b⌋) := by
    unfold u t
    rw [Int.cast_add]
    congr 2
    ring
  simp_rw [he]
  rw [shift_line u _ h,← sum_sub_distrib]
  exact (norm_sum_le _ _).trans
    (line_variation w (by linarith) (by linarith) _ _ ht₀ ht₁)

def skew (a : ℝ) : RealPair →ₗ[ℝ] RealPair where
  toFun z := (z.1+a*z.2,z.2)
  map_add' := by intro u v; ext <;> simp; ring
  map_smul' := by intro r z; ext <;> simp; ring

def total (T : ℕ) (F : Plane) := ∑ p ∈ box T, F (embed p)

theorem over_rows (hh : 1 ≤ H) (ha : 1 ≤ A) (ht : (T:ℝ) ≤ 256*H)
    (C : ℝ) (hc : 0 ≤ C) {f g : ℤ → ℤ → ℂ}
    (h : ∀ b ∈ side T, ‖(∑ i ∈ side T, f i b)-(∑ i ∈ side T, g i b)‖ ≤
      C*((side T).card*(A/H)+2)) :
    ‖(∑ p ∈ box T, f p.1 p.2)-(∑ p ∈ box T, g p.1 p.2)‖ ≤ C*(300000*H*A) := by
  have hp : 0 < H := by linarith
  have hp' : 0 < A := by linarith
  have hT : ((side T).card:ℝ) ≤ 513*H := by rw [side_card]; push_cast; linarith
  have h₀ : (side T).card*(A/H)+2 ≤ 515*A := by
    rw [← mul_div_assoc]
    have h₁ := (div_le_iff₀ hp).mpr (show (side T).card*A ≤ 513*A*H by
      linarith only [mul_le_mul_of_nonneg_right hT hp'.le])
    linarith only [h₁,ha]
  rw [box,sum_product,sum_product,sum_comm, sum_comm (f:=g),← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans (sum_le_sum h)
  rw [sum_const,nsmul_eq_mul,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hc
  apply le_trans (mul_le_mul hT h₀ (by positivity) (by positivity))
  linarith only [mul_nonneg hp.le hp'.le]

theorem skew_change (w : Window F H A) (hh : 1 ≤ H) (ha : 1 ≤ A)
    (ht : 4*H ≤ T) (ht' : (T:ℝ) ≤ 256*H) {a : ℝ} (ha' : |a| ≤ 1) :
    ‖total T (F ∘ skew a) - total T F‖ ≤ 300000*H*A := by
  have h := over_rows (f:=fun i b => F (i+a*b,b)) (g:=fun i b => F (i,b))
    hh ha ht' 1 zero_le_one (fun b _ => by rw [one_mul]; exact shear_row w hh ha ht _ ha' b)
  rw [one_mul] at h
  exact h

end IndependentPowerAudit.Model.Angle

end

end

/-! ## AngularWeight -/

section

/-! Unit translations of an arbitrary bounded weight on the integer lattice. -/
open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Model.Angle

variable {F : Plane} {H A : ℝ} {T : ℕ}

def swapLin : RealPair →ₗ[ℝ] RealPair where
  toFun z := z.swap
  map_add' := by intro u v; rfl
  map_smul' := by intro a u; rfl

theorem swap_norm (z : RealPair) : ‖swapLin z‖ = ‖z‖ := max_comm _ _

theorem Window.swap (w : Window F H A) : Window (F ∘ swapLin) H A where
  bounded z := w.bounded _
  vanishes z hz := w.vanishes _ (by simpa only [swap_norm] using hz)
  convex := w.convex.linear_preimage swapLin
  variation p q hp hq := by
    have h := w.variation _ _ hp hq
    rw [← map_sub,swap_norm] at h
    exact h

theorem sum_swap (T : ℕ) (f : Pair → ℂ) :
    ∑ p ∈ box T, f p.swap = ∑ p ∈ box T, f p := by
  rw [box,sum_product,sum_product,sum_comm]
  rfl

def weightedTotal (T : ℕ) (F : Plane) (P : Pair → ℂ) := ∑ p ∈ box T, P p * F (embed p)

theorem weight_row (w : Window F H A) (hh : 1 ≤ H) (ha : 1 ≤ A) (ht : 4*H ≤ T)
    {P : Pair → ℂ} (hp : ∀ p, ‖P p‖ ≤ 2) (b : ℤ) :
    ‖(∑ i ∈ side T, P (i+1,b) * F (i,b)) - ∑ i ∈ side T, P (i,b) * F (i,b)‖ ≤
      2*((side T).card*(A/H)+2) := by
  let u := fun i : ℤ => P (i,b) * F (i,b)
  have hu (i) (hi : u i ≠ 0) : i ∈ side T ∧ i-1 ∈ side T := by
    have hc : ‖((i,b):RealPair)‖ ≤ H := w.inside (right_ne_zero_of_mul hi)
    have he := norm_prod_le_iff.mp hc |>.1
    change ‖(i:ℝ)‖ ≤ H at he
    rw [Real.norm_eq_abs,abs_le] at he
    refine ⟨within (abs_le.mpr (by constructor <;> linarith)),within ?_⟩
    rw [Int.cast_sub,Int.cast_one,abs_le]
    constructor <;> linarith
  change ‖_ - ∑ i ∈ side T, u i‖ ≤ _
  rw [← shift_line u 1 hu,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (line_variation w (by linarith) (by linarith) (side T) b zero_le_one le_rfl)
    (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  unfold u
  rw [← mul_sub,norm_mul,norm_sub_rev,Int.cast_add,Int.cast_one]
  exact mul_le_mul_of_nonneg_right (hp _) (norm_nonneg _)

theorem weight_shift (w : Window F H A) (hh : 1 ≤ H) (ha : 1 ≤ A)
    (ht : 4*H ≤ T) (ht' : (T:ℝ) ≤ 256*H)
    {P : Pair → ℂ} (hp : ∀ p, ‖P p‖ ≤ 2) :
    ‖weightedTotal T F (fun p => P (p.1+1,p.2)) - weightedTotal T F P‖ ≤ 600000*H*A := by
  have h := over_rows (f:=fun i b => P (i+1,b)*F (i,b)) (g:=fun i b => P (i,b)*F (i,b))
    hh ha ht' 2 (by norm_num) (fun b _ => weight_row w hh ha ht hp b)
  exact h.trans_eq (by ring)

theorem weight_shift_y (w : Window F H A) (hh : 1 ≤ H) (ha : 1 ≤ A)
    (ht : 4*H ≤ T) (ht' : (T:ℝ) ≤ 256*H)
    {P : Pair → ℂ} (hp : ∀ p, ‖P p‖ ≤ 2) :
    ‖weightedTotal T F (fun p => P (p.1,p.2+1)) - weightedTotal T F P‖ ≤ 600000*H*A := by
  have h := weight_shift w.swap hh ha ht ht' (P:=fun p => P p.swap) (fun _ => hp _)
  unfold weightedTotal
  rw [← sum_swap,← sum_swap T (fun p => P p * F (embed p))]
  exact h

end IndependentPowerAudit.Model.Angle

end

end

/-! ## AngularWindow -/

section

open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Model.Angle

variable {F : Plane} {H A : ℝ}

theorem Window.change (w : Window F H A) (hh : 0 < H) (ha : 0 ≤ A)
    (l : RealPair →ₗ[ℝ] RealPair) {B C : ℝ} (hc : 0 < C)
    (h : ∀ p, ‖l p‖ ≤ B*‖p‖) (h' : ∀ p, ‖p‖ ≤ C*‖l p‖) :
    Window (F ∘ l) (C*H) (B*C*A) where
  bounded z := w.bounded _
  vanishes p hp := by
    apply w.vanishes
    exact lt_of_mul_lt_mul_left (hp.trans_le (h' p)) hc.le
  convex := w.convex.linear_preimage l
  variation p q hp hq := by
    have hv := w.variation _ _ hp hq
    rw [← map_sub] at hv
    exact hv.trans ((mul_le_mul_of_nonneg_left (h _) (by positivity)).trans_eq
      (by field_simp))

def dilate (c : ℕ) (F : Plane) : Plane := fun p => F ((c:ℝ) • p)

theorem Window.dilate (w : Window F H A) (hh : 0 < H) (ha : 0 ≤ A)
    {c : ℕ} (hc : 0 < c) :
    Window (Angle.dilate c F) (H/c) A := by
  let l : RealPair →ₗ[ℝ] RealPair := (c:ℝ) • LinearMap.id
  have h (z : RealPair) : ‖l z‖ = c*‖z‖ := by
    simp only [l,LinearMap.smul_apply,LinearMap.id_apply,norm_smul,Real.norm_eq_abs,Nat.abs_cast]
  have hc' : (c:ℝ) ≠ 0 := by positivity
  have wh := w.change hh ha l (B:=c) (C:=(c:ℝ)⁻¹) (by positivity)
    (fun z => (h z).le) (fun z => by rw [h,inv_mul_cancel_left₀ hc'])
  rw [mul_inv_cancel₀ hc',one_mul,inv_mul_eq_div] at wh
  exact wh

theorem skew_norm {a : ℝ} (ha : |a| ≤ 1) (z : RealPair) :
    ‖skew a z‖ ≤ 2*‖z‖ := by
  have hx : |z.1| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le z
  have hy : |z.2| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le z
  apply norm_prod_le_iff.mpr
  change ‖z.1+a*z.2‖ ≤ _ ∧ ‖z.2‖ ≤ _
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  have hl : |a*z.2| ≤ ‖z‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hy
  constructor <;> linarith [norm_nonneg z,abs_add_le z.1 (a*z.2)]

theorem Window.skew (w : Window F H A) (hh : 0 < H) (ha : 0 ≤ A)
    {a : ℝ} (ha' : |a| ≤ 1) :
    Window (F ∘ Angle.skew a) (2*H) (4*A) := by
  have h := w.change hh ha (Angle.skew a) (C:=2) (by norm_num) (skew_norm ha') (by
    intro z
    have he : Angle.skew (-a) (Angle.skew a z) = z := by
      ext <;> simp [Angle.skew]
    simpa only [he] using skew_norm (show |-a| ≤ 1 by rwa [abs_neg]) (Angle.skew a z))
  norm_num only [show (2:ℝ)*2=4 by norm_num] at h
  exact h

end IndependentPowerAudit.Model.Angle

end

end

/-! ## AngularRotate -/

section

/-! Two horizontal shears and one vertical shear implement a rotation. -/
open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Model.Angle

def rise (a : ℝ) := swapLin.comp ((skew a).comp swapLin)
def reverseTurn (t : Turn) : Turn := ⟨-t.c,-t.s,by simpa using t.unit⟩

variable {F : Plane} {H A : ℝ} {T : ℕ}

theorem Window.rise (w : Window F H A) (hh : 0 < H) (ha : 0 ≤ A)
    {a : ℝ} (ha' : |a| ≤ 1) :
    Window (F ∘ Angle.rise a) (2*H) (4*A) :=
  (w.swap.skew hh ha ha').swap

theorem total_swap (T : ℕ) (F : Plane) : total T (F ∘ swapLin) = total T F :=
  sum_swap T (fun z => F (embed z))

theorem rise_change (w : Window F H A) (hh : 1 ≤ H) (ha : 1 ≤ A)
    (ht : 4*H ≤ T) (ht' : (T:ℝ) ≤ 256*H) {a : ℝ} (ha' : |a| ≤ 1) :
    ‖total T (F ∘ rise a) - total T F‖ ≤ 300000*H*A := by
  change ‖total T (((F ∘ swapLin) ∘ skew a) ∘ swapLin) - total T F‖ ≤ _
  rw [total_swap,← total_swap T F]
  exact skew_change w.swap hh ha ht ht' ha'

theorem rotation_shears (t : Turn) (hc : 0 ≤ t.c) :
    ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧
      ∀ z, t.linear z = skew a (rise b (skew a z)) := by
  have hb : |t.s| ≤ 1 := le_of_sq_le_sq (by rw [sq_abs]; linarith [t.unit,sq_nonneg t.c])
    zero_le_one
  have hp : 0 < 1+t.c := by linarith
  let a := -t.s/(1+t.c)
  have ha : |a| ≤ 1 := by
    unfold a
    rw [abs_div,abs_neg,abs_of_pos hp,div_le_iff₀ hp]
    linarith
  have h₀ : 1+t.s*a = t.c := by
    unfold a
    field_simp
    linarith only [t.unit]
  have h₁ : a+t.c*a = -t.s := by
    rw [← one_add_mul]
    unfold a
    exact mul_div_cancel₀ _ hp.ne'
  refine ⟨a,t.s,ha,hb,?_⟩
  intro z
  have he : z.2+t.s*(z.1+a*z.2) = t.s*z.1+t.c*z.2 := by
    linarith only [congrArg (fun k : ℝ => k*z.2) h₀]
  apply Prod.ext
  · change t.c*z.1-t.s*z.2 = z.1+a*z.2+a*(z.2+t.s*(z.1+a*z.2))
    rw [he]
    linarith only [congrArg (fun k : ℝ => k*z.1) h₀,congrArg (fun k : ℝ => k*z.2) h₁]
  · exact he.symm

theorem three_changes (w : Window F H A) (hh : 1 ≤ H) (ha : 1 ≤ A)
    (ht : 32*H ≤ T) (ht' : (T:ℝ) ≤ 256*H) (t : Turn) (hc : 0 ≤ t.c) :
    ‖total T (F ∘ t.linear) - total T F‖ ≤ 30000000*H*A := by
  obtain ⟨a,b,ha',hb',he⟩ := rotation_shears t hc
  have hh' := zero_lt_one.trans_le hh
  have h₁ := skew_change w hh ha (by linarith) ht' ha'
  have w₁ := w.skew hh' (by linarith) ha'
  have h₂ := rise_change w₁ (by linarith) (by linarith) (by linarith)
    (by linarith : (T:ℝ) ≤ 256*(2*H)) hb'
  have w₂ := w₁.rise (by linarith) (by linarith) hb'
  have h₃ := skew_change w₂ (by linarith) (by linarith) (by linarith)
    (by linarith : (T:ℝ) ≤ 256*(2*(2*H))) ha'
  have he' : F ∘ t.linear = ((F ∘ skew a) ∘ rise b) ∘ skew a := by
    funext z
    exact congrArg F (he z)
  rw [he']
  apply le_trans (by_two h₃ (by_two h₂ h₁))
  linarith only [mul_nonneg hh'.le (zero_le_one.trans ha)]

theorem total_reverse (T : ℕ) (F : Plane) (t : Turn) :
    total T (F ∘ t.linear) = total T (F ∘ (reverseTurn t).linear) := by
  have h (p : Pair) (hp : p ∈ box T) : (-p.1,-p.2) ∈ box T := by
    have h₁ := mem_Icc.mp (mem_product.mp hp).1
    have h₂ := mem_Icc.mp (mem_product.mp hp).2
    exact mem_product.mpr ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩
  unfold total
  refine sum_bij' (fun p _ => (-p.1,-p.2)) (fun p _ => (-p.1,-p.2)) h h
    (fun p _ => by simp) (fun p _ => by simp) ?_
  intro p _
  simp only [Function.comp_apply]
  congr 1
  ext <;> simp [Turn.linear,reverseTurn,embed,sub_eq_add_neg]

theorem rotation_change (w : Window F H A) (hh : 1 ≤ H) (ha : 1 ≤ A)
    (ht : 32*H ≤ T) (ht' : (T:ℝ) ≤ 256*H) (t : Turn) :
    ‖total T (F ∘ t.linear) - total T F‖ ≤ 30000000*H*A := by
  rcases le_total 0 t.c with h|h
  · exact three_changes w hh ha ht ht' t h
  · rw [total_reverse T F t]
    exact three_changes w hh ha ht ht' (reverseTurn t) (neg_nonneg.mpr h)

end IndependentPowerAudit.Model.Angle

end

end

/-! ## AngularShift -/

section

open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Model.Angle

variable {F : Plane} {H A : ℝ} {T d : ℕ}

def meanZero (d : ℕ) (P : Pair → ℂ) :=
  ∀ p : Pair, ∑ q ∈ modSquare d, P (p.1+q.1,p.2+q.2) = 0

theorem shifted (w : Window F H A) (hh : 1 ≤ H) (ha : 1 ≤ A)
    (ht : 4*H ≤ T) (ht' : (T:ℝ) ≤ 256*H)
    {P : Pair → ℂ} (hp : ∀ p, ‖P p‖ ≤ 2) (i j : ℕ) :
    ‖weightedTotal T F (fun p => P (p.1+i,p.2+j)) - weightedTotal T F P‖ ≤
      ((i:ℝ)+j)*(600000*H*A) := by
  let Q := fun (i j : ℕ) (p : Pair) => P (p.1+i,p.2+j)
  change ‖weightedTotal T F (Q i j) - weightedTotal T F P‖ ≤ _
  induction j with
  | zero =>
    induction i with
    | zero =>
      have h : Q 0 0 = P := by funext p; simp [Q]
      rw [h,sub_self,norm_zero]
      simp
    | succ i ih =>
      have h := weight_shift w hh ha ht ht' (P:=Q i 0) (fun _ => hp _)
      have he : Q (i+1) 0 = fun p => Q i 0 (p.1+1,p.2) := by
        funext p
        unfold Q
        push_cast
        congr 2
        ring
      rw [he]
      exact (by_two h ih).trans_eq (by push_cast; ring)
  | succ j ih =>
    have h := weight_shift_y w hh ha ht ht' (P:=Q i j) (fun _ => hp _)
    have he : Q i (j+1) = fun p => Q i j (p.1,p.2+1) := by
      funext p
      unfold Q
      push_cast
      congr 2
      ring
    rw [he]
    exact (by_two h ih).trans_eq (by push_cast; ring)

theorem square_positive (hd : 0 < d) : 0 < ((modSquare d).card:ℝ) := by
  rw [modSquare,card_product,Int.card_Ico,sub_zero,Int.toNat_natCast]
  positivity

theorem weighted_small (w : Window F H A) (hh : 1 ≤ H) (ha : 1 ≤ A)
    (ht : 4*H ≤ T) (ht' : (T:ℝ) ≤ 256*H)
    {P : Pair → ℂ} (hp : ∀ p, ‖P p‖ ≤ 2) (hd : 0 < d) (hz : meanZero d P) :
    ‖weightedTotal T F P‖ ≤ 1200000*d*H*A := by
  let V := fun q : Pair => weightedTotal T F (fun p => P (p.1+q.1,p.2+q.2))
  have he : ∑ q ∈ modSquare d, V q = 0 := by
    unfold V weightedTotal
    rw [sum_comm]
    refine sum_eq_zero fun p _ => ?_
    rw [← sum_mul,hz p,zero_mul]
  have hδ (q : Pair) (hq : q ∈ modSquare d) :
      ‖V q - weightedTotal T F P‖ ≤ 1200000*d*H*A := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hq
    obtain ⟨h₁,h₁'⟩ := mem_Ico.mp h₁
    obtain ⟨h₂,h₂'⟩ := mem_Ico.mp h₂
    have h := shifted w hh ha ht ht' hp q.1.toNat q.2.toNat
    simp only [Int.toNat_of_nonneg h₁,Int.toNat_of_nonneg h₂] at h
    have hl : (q.1.toNat:ℝ)+q.2.toNat ≤ 2*d := by
      exact_mod_cast (show q.1.toNat+q.2.toNat ≤ 2*d by omega)
    have hp' : 0 < H := by linarith
    have ha' : 0 < A := by linarith
    exact h.trans ((mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq (by ring))
  have h := (norm_sum_le _ _).trans (sum_le_sum hδ)
  rw [sum_sub_distrib,he,sum_const,sum_const,zero_sub,norm_neg,nsmul_eq_mul,
    nsmul_eq_mul,norm_mul,Complex.norm_natCast] at h
  exact le_of_mul_le_mul_left h (square_positive hd)

end IndependentPowerAudit.Model.Angle

end

end

/-! ## AngularResidue -/

section

/-! Periodic two-dimensional means and their primitive-slope restriction. -/
open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Model.Angle

variable {c d : ℕ} {P : Pair → ℂ}

def mulPoint (c : ℕ) (p : Pair) : Pair := (c*p.1,c*p.2)

def prim (d : ℕ) (p : Pair) := (Int.gcd p.1 p.2).Coprime d

theorem prim_mod {x x' y y' : ℤ}
    (hx : x ≡ x' [ZMOD (d:ℤ)]) (hy : y ≡ y' [ZMOD (d:ℤ)]) :
    prim d (x,y) ↔ prim d (x',y') := by
  have he (m : ℕ) (hm : m ∣ d) : m ∣ Int.gcd x y ↔ m ∣ Int.gcd x' y' := by
    have hm' : (m:ℤ) ∣ (d:ℤ) := by exact_mod_cast hm
    rw [Int.dvd_gcd_iff,Int.dvd_gcd_iff,(hx.of_dvd hm').dvd_iff,(hy.of_dvd hm').dvd_iff]
  have hh : Nat.gcd (Int.gcd x y) d = Nat.gcd (Int.gcd x' y') d :=
    Nat.dvd_antisymm (Nat.dvd_gcd ((he _ (Nat.gcd_dvd_right _ _)).mp
      (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
      (Nat.dvd_gcd ((he _ (Nat.gcd_dvd_right _ _)).mpr
      (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
  simp only [prim,Nat.coprime_iff_gcd_eq_one,hh]

theorem prim_mul (c d : ℕ) (p : Pair) :
    prim d (mulPoint c p) ↔ c.Coprime d ∧ prim d p := by
  simp only [prim,mulPoint,Int.gcd_def,Int.natAbs_mul,Int.natAbs_natCast,Nat.gcd_mul_left,
    Nat.coprime_mul_iff_left]

def classRep (d : ℕ) (p : Pair) : Pair := (p.1 % (d:ℤ),p.2 % (d:ℤ))

theorem classRep_mem (hd : 0 < d) (p : Pair) : classRep d p ∈ modSquare d := by
  have hd' : (0:ℤ) < d := by exact_mod_cast hd
  exact mem_product.mpr ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ hd'.ne',Int.emod_lt_of_pos _ hd'⟩,
    mem_Ico.mpr ⟨Int.emod_nonneg _ hd'.ne',Int.emod_lt_of_pos _ hd'⟩⟩

theorem period_rep (h : period d P) (p : Pair) : P (classRep d p) = P p := by
  apply h <;> simp [Int.ModEq]

theorem map_sum_period (hd : 0 < d) (hc : c.Coprime d) (hp : period d P) (z : Pair) :
    (∑ q ∈ modSquare d, P (mulPoint c (z.1+q.1,z.2+q.2))) =
      ∑ q ∈ modSquare d, P q := by
  let f := fun q : Pair => classRep d (mulPoint c (z.1+q.1,z.2+q.2))
  have hcancel (x y a : ℤ) (hx : x ∈ Ico (0:ℤ) d) (hy : y ∈ Ico (0:ℤ) d)
      (he : c*(a+x) ≡ c*(a+y) [ZMOD (d:ℤ)]) : x = y := by
    have h := Int.ModEq.cancel_left_div_gcd (by exact_mod_cast hd) he
    rw [Int.gcd_def,Int.natAbs_natCast,Int.natAbs_natCast,hc.symm.gcd_eq_one,
      Nat.cast_one,Int.ediv_one] at h
    have h' := Int.ModEq.add_left_cancel' a h
    unfold Int.ModEq at h'
    rw [Int.emod_eq_of_lt (mem_Ico.mp hx).1 (mem_Ico.mp hx).2,
      Int.emod_eq_of_lt (mem_Ico.mp hy).1 (mem_Ico.mp hy).2] at h'
    exact h'
  have hinj : Set.InjOn f ↑(modSquare d) := by
    intro p hp q hq he
    exact Prod.ext (hcancel _ _ z.1 (mem_product.mp hp).1 (mem_product.mp hq).1
      (congrArg Prod.fst he)) (hcancel _ _ z.2 (mem_product.mp hp).2 (mem_product.mp hq).2
      (congrArg Prod.snd he))
  have he : (modSquare d).image f = modSquare d := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun q _ => classRep_mem hd _)) (card_image_of_injOn hinj).symm.le
  conv_rhs => rw [← he,sum_image hinj]
  exact sum_congr rfl fun q _ => (period_rep hp _).symm

theorem meanZero_of_sum (hd : 0 < d) (hp : period d P)
    (hs : ∑ q ∈ modSquare d, P q = 0) : meanZero d P := by
  intro z
  simpa only [mulPoint,Nat.cast_one,one_mul] using
    (map_sum_period hd (Nat.coprime_one_left d) hp z).trans hs

def restrictPrim (d : ℕ) (P : Pair → ℂ) (z : Pair) :=
  if prim d z then P z else 0

theorem meanZero_prim (hd : 0 < d) (hp : period d P)
    (hs : ∑ q ∈ modSlopes d, P q = 0) (c : ℕ) :
    meanZero d (restrictPrim d P ∘ mulPoint c) := by
  have ht : period d (restrictPrim d P) := by
    intro x x' y y' hx hy
    simp only [restrictPrim,prim_mod hx hy,hp x x' y y' hx hy]
  intro z
  by_cases hc : c.Coprime d
  · exact (map_sum_period hd hc ht z).trans (by
      unfold restrictPrim
      rw [← sum_filter]
      convert hs using 1
      congr!
      ext q
      rw [modSlopes,mem_filter,mem_filter]
      rfl)
  · exact sum_eq_zero fun q _ => by simp [restrictPrim,prim_mul,hc]

end IndependentPowerAudit.Model.Angle

end

end

/-! ## AngularSieve -/

section

/-! Möbius expansion of the primitive annulus. The origin is allowed in
the two disk sums and cancels on subtraction. -/
open Finset Classical ArithmeticFunction
noncomputable section
namespace IndependentPowerAudit.Model.Angle

variable {c M : ℕ} {X A : ℝ} {F : Plane}

def mu (c : ℕ) := (moebius c:ℂ)
def coeff (M : ℕ) (p : Pair) :=
  ∑ c ∈ Icc 1 M, if c ∣ Int.gcd p.1 p.2 then mu c else 0

def sieved (X : ℝ) (P : Pair → ℂ) (F : Plane) :=
  ∑ p ∈ box ⌊X⌋₊, coeff ⌊X⌋₊ p * (P p * F (embed p))

def extent (X : ℝ) := ⌈32*X⌉₊

theorem extent_bounds (hx : 1 ≤ X) :
    32*X ≤ (extent X:ℝ) ∧ (extent X:ℝ) ≤ 256*X := by
  refine ⟨Nat.le_ceil _,?_⟩
  unfold extent
  linarith only [hx,Nat.ceil_lt_add_one (by linarith : 0 ≤ 32*X)]

theorem mu_bound (c : ℕ) : ‖mu c‖ ≤ 1 := by
  rw [mu,Complex.norm_intCast]
  exact_mod_cast (abs_moebius_le_one (n:=c))

theorem coeff_gcd {p : Pair} (hp : p ∈ box M) (hne : Int.gcd p.1 p.2 ≠ 0) :
    coeff M p = if Int.gcd p.1 p.2 = 1 then 1 else 0 := by
  let g := Int.gcd p.1 p.2
  have h : g ≤ M := by
    have hx := mem_Icc.mp (mem_product.mp hp).1
    have hy := mem_Icc.mp (mem_product.mp hp).2
    by_cases h₀ : p.1.natAbs = 0
    · unfold g
      rw [Int.gcd_def,h₀,Nat.gcd_zero_left]
      omega
    exact (Nat.le_of_dvd (by omega)
      (Nat.gcd_dvd_left p.1.natAbs p.2.natAbs)).trans (by omega)
  have he : ((Icc 1 M).filter fun c => c ∣ g) = g.divisors := by
    ext c
    simp only [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun hc => ⟨hc.2,hne⟩,fun hc =>
      ⟨⟨Nat.pos_of_dvd_of_pos hc.1 (Nat.pos_of_ne_zero hne),
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hc.1).trans h⟩,hc.1⟩⟩
  unfold coeff mu
  rw [← sum_filter,he,← Int.cast_sum,← coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  unfold g
  split <;> simp

theorem norm_embed {p : Pair} (hp : p ∈ box ⌊X⌋₊) (hx : 0 ≤ X) :
    ‖embed p‖ ≤ X := by
  apply norm_prod_le_iff.mpr
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact ⟨(abs_le.mpr (by exact_mod_cast mem_Icc.mp (mem_product.mp hp).1 :
    -(⌊X⌋₊:ℝ) ≤ (p.1:ℝ) ∧ (p.1:ℝ) ≤ ⌊X⌋₊)).trans (Nat.floor_le hx),
    (abs_le.mpr (by exact_mod_cast mem_Icc.mp (mem_product.mp hp).2 :
    -(⌊X⌋₊:ℝ) ≤ (p.2:ℝ) ∧ (p.2:ℝ) ≤ ⌊X⌋₊)).trans (Nat.floor_le hx)⟩

theorem embed_box {p : Pair} (h : ‖embed p‖ ≤ X) : p ∈ box ⌊X⌋₊ := by
  have h' := norm_prod_le_iff.mp h
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h'
  exact mem_product.mpr ⟨mem_side_floor h'.1,mem_side_floor h'.2⟩

theorem embed_mul (c : ℕ) (p : Pair) : embed (mulPoint c p) = (c:ℝ) • embed p := by
  ext <;> simp [embed,mulPoint]

theorem mulPoint_inj (hc : 0 < c) : Function.Injective (mulPoint c) := by
  intro u v h
  have hc' : (c:ℤ) ≠ 0 := by positivity
  exact Prod.ext (mul_left_cancel₀ hc' (congrArg Prod.fst h))
    (mul_left_cancel₀ hc' (congrArg Prod.snd h))

theorem inner_mult (hx : 1 ≤ X) (w : Window F X A) (P : Pair → ℂ)
    (hc : c ∈ Icc 1 ⌊X⌋₊) :
    ∑ p ∈ (box ⌊X⌋₊).filter (fun p => c ∣ Int.gcd p.1 p.2), P p * F (embed p) =
      weightedTotal (extent (X/c)) (dilate c F) (P ∘ mulPoint c) := by
  have hc₀ : 0 < c := (mem_Icc.mp hc).1
  have hc' : 0 < (c:ℝ) := by positivity
  have hcx : (c:ℝ) ≤ X :=
    (Nat.cast_le.mpr (mem_Icc.mp hc).2).trans (Nat.floor_le (by linarith))
  have he : 1 ≤ X/c := (one_le_div hc').mpr hcx
  let B := box (extent (X/c))
  have hsub : ((box ⌊X⌋₊).filter fun p => c ∣ Int.gcd p.1 p.2) ⊆ B.image (mulPoint c) := by
    intro p hp
    obtain ⟨hp,hg⟩ := mem_filter.mp hp
    obtain ⟨⟨x,hx'⟩,⟨y,hy'⟩⟩ := Int.dvd_gcd_iff.mp hg
    let q := (x,y)
    have hq : mulPoint c q = p := Prod.ext hx'.symm hy'.symm
    refine mem_image.mpr ⟨q,?_,hq⟩
    have hh := norm_embed hp (by linarith)
    rw [← hq,embed_mul,norm_smul,Real.norm_eq_abs,Nat.abs_cast] at hh
    have h₀ : ‖embed q‖ ≤ X/c := by rw [le_div_iff₀ hc',mul_comm]; exact hh
    have hu := (extent_bounds he).1
    simpa only [B,Nat.floor_natCast] using embed_box (p:=q)
      (show ‖embed q‖ ≤ (extent (X/c):ℝ) by linarith)
  have hs := sum_subset (f:=fun p => P p * F (embed p)) hsub (by
    intro p hp hh
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    by_cases hw : F (embed (mulPoint c q)) = 0
    · rw [hw,mul_zero]
    exact (hh (mem_filter.mpr ⟨embed_box (w.inside hw),
      Int.dvd_gcd (dvd_mul_right _ _) (dvd_mul_right _ _)⟩)).elim)
  rw [sum_image (mulPoint_inj hc₀).injOn] at hs
  simpa only [B,embed_mul,weightedTotal,dilate,Function.comp_apply] using hs

theorem sieve (hx : 1 ≤ X) (w : Window F X A) (P : Pair → ℂ) :
    sieved X P F = ∑ c ∈ Icc 1 ⌊X⌋₊,
      mu c * weightedTotal (extent (X/c)) (dilate c F) (P ∘ mulPoint c) := by
  unfold sieved coeff
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun c hc => ?_
  rw [← sum_filter,← inner_mult hx w P hc,mul_sum]

end IndependentPowerAudit.Model.Angle

end

end

/-! ## AngularBound -/

section

open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Model.Angle

variable {X A : ℝ} {F : Plane}

theorem sieve_bound {C : ℝ} (hx : 1 ≤ X) (hc : 0 ≤ C) {f : ℕ → ℂ}
    (hf : ∀ c ∈ Icc 1 ⌊X⌋₊, ‖f c‖ ≤ C*(X/c)) :
    ‖∑ c ∈ Icc 1 ⌊X⌋₊, mu c*f c‖ ≤ C*X*(1+Real.log X) := by
  have hx₀ : 0 < X := by linarith
  have h : 0 < (⌊X⌋₊:ℝ) := by exact_mod_cast Nat.floor_pos.mpr hx
  have ht := harmonic_le_one_add_log ⌊X⌋₊
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at ht
  have hl := ht.trans (add_le_add_right (Real.log_le_log h (Nat.floor_le hx₀.le)) _)
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (mul_nonneg hc hx₀.le))
  rw [mul_sum]
  apply sum_le_sum
  intro c hh
  rw [norm_mul]
  exact ((mul_le_of_le_one_left (norm_nonneg _) (mu_bound _)).trans
    (hf c hh)).trans_eq (by ring)

theorem sieved_weight {d : ℕ} (w : Window F X A) (hx : 1 ≤ X) (ha : 1 ≤ A)
    {P : Pair → ℂ} (hp : ∀ p, ‖P p‖ ≤ 2) (hd : 0 < d)
    (hzero : ∀ c : ℕ, meanZero d (P ∘ mulPoint c)) :
    ‖sieved X P F‖ ≤ (1200000*d*A)*X*(1+Real.log X) := by
  have hx₀ : 0 < X := by linarith
  have ha₀ : 0 < A := by linarith
  rw [sieve hx w]
  apply sieve_bound hx (by positivity)
  intro c hc
  have hc₀ : 0 < c := (mem_Icc.mp hc).1
  have hcx := (Nat.cast_le.mpr (mem_Icc.mp hc).2).trans (Nat.floor_le hx₀.le)
  have hh : 1 ≤ X/c := (one_le_div (by positivity)).mpr hcx
  obtain ⟨ht,ht'⟩ := extent_bounds hh
  exact (weighted_small (w.dilate hx₀ ha₀.le hc₀) hh ha (by linarith only [ht,hh])
    ht' (P:=P ∘ mulPoint c) (fun p => hp _) hd (hzero _)).trans_eq (by ring)

end IndependentPowerAudit.Model.Angle

end

end

/-! ## AngularScale -/

section

open Finset Filter
noncomputable section
namespace IndependentPowerAudit.Model.Angle

def smooth (n : ℕ) := Rscale n^250000
def eps (n : ℕ) := (Rscale n^300)⁻¹

structure Scale (n : ℕ) : Prop where
  pos : 0 < n
  large : 100 ≤ Rscale n
  lower : 8 ≤ K n
  upper : K n ≤ radius n
  power : Rscale n^1000000 ≤ K n
  divisors : Cap n (Rscale n)
  log : 1+Real.log (2*K n) ≤ Rscale n^3

variable {n : ℕ}

theorem eventually_scale : ∀ᶠ n : ℕ in atTop, Scale n := by
  have hu : ∀ᶠ n : ℕ in atTop, Rscale n^1000000 ≤ K n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    unfold Rscale K
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  filter_upwards [eventually_ge_atTop 1,detection_scales,hu] with n hn h hp
  obtain ⟨hr,hk,hc,_,hl,_⟩ := h
  have he : K n ≤ radius n := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
    (by norm_num)
  exact ⟨hn,hr,hk,he,hp,hc,(add_le_add_right
    (Real.log_le_log (by linarith) (by linarith : 2*K n ≤ 8*(2*radius n))) _).trans hl⟩

theorem Scale.rpos (s : Scale n) : 0 < Rscale n := by linarith only [s.large]
theorem Scale.rone (s : Scale n) : 1 ≤ Rscale n := by linarith only [s.large]
theorem Scale.kpos (s : Scale n) : 0 < K n := by linarith only [s.lower]
theorem Scale.radpos (s : Scale n) : 0 < radius n := s.kpos.trans_le s.upper
theorem Scale.smooth (s : Scale n) : 1 ≤ Angle.smooth n := one_le_pow₀ s.rone
theorem Scale.eps (s : Scale n) : 0 < Angle.eps n := by
  unfold Angle.eps
  have := s.rpos
  positivity

theorem Scale.half (s : Scale n) {B M : ℝ} (hb : K n ≤ B)
    (hm : B^2 ≤ 4*Rscale n*M) :
    1000000000*Rscale n^300100*Angle.smooth n*B*Rscale n^3 ≤ Angle.eps n*M := by
  have hp := s.rpos
  have hk := s.kpos.trans_le hb
  unfold Angle.eps Angle.smooth
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*Rscale n)
  apply le_trans _ hm
  calc
    _ = 4000000000*Rscale n^550404*B := by ring
    _ ≤ Rscale n^5*Rscale n^550404*B := by
      have h : 4000000000 ≤ Rscale n^5 := (show (4000000000:ℝ) ≤ 100^5 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) s.large _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) hk.le
    _ ≤ B*B := by
      rw [← pow_add]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ s.rone (by decide : 5+550404 ≤ 1000000)).trans
          (s.power.trans hb)) hk.le
    _ = _ := (sq _).symm

theorem Scale.slope_error (s : Scale n) :
    1000000000*Rscale n^300100*Angle.smooth n*K n*Rscale n^3 ≤
      Angle.eps n*(slopes n).card :=
  s.half le_rfl (slopes_lower n s.pos s.lower s.rpos.le s.divisors)

theorem Scale.lift_error (s : Scale n) :
    1000000000*Rscale n^300100*Angle.smooth n*radius n*Rscale n^3 ≤
      Angle.eps n*(lifts n).card := by
  have hw : radius n ≤ width n := by
    unfold width
    linarith [Nat.lt_floor_add_one (radius n),show (0:ℝ) ≤ ⌊radius n⌋₊ by positivity]
  apply s.half s.upper
  exact ((pow_le_pow_left₀ s.radpos.le hw 2).trans (many_lifts n)).trans
    (le_mul_of_one_le_left (by positivity) (by linarith only [s.large]))

theorem Scale.ten_eps (s : Scale n) : 10*Angle.eps n ≤ (Rscale n^210)⁻¹ ∧
    10*Angle.eps n ≤ tiny n := by
  have hp := s.rpos
  have h (j : ℕ) (hj : j+1 ≤ 300) : 10*Angle.eps n ≤ (Rscale n^j)⁻¹ := by
    unfold Angle.eps
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (by linarith only [s.large] : 10 ≤ Rscale n)
      (by positivity : 0 ≤ Rscale n^j)).trans
      ((pow_succ' _ _).symm.le.trans (pow_le_pow_right₀ s.rone hj))
  exact ⟨h _ (by decide),h _ (by decide)⟩

end IndependentPowerAudit.Model.Angle

end

end

/-! ## AngularDisk -/

section

/-! Exact disk cutoffs for the lifted lattice and the primitive annulus. -/
open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Model.Angle

def sqNorm (p : RealPair) := p.1^2+p.2^2

def disk (r : ℝ) (strict : Bool) : Set RealPair :=
  {p | sqNorm p ≤ r^2 ∧ (strict = true → sqNorm p < r^2)}

def cut (r : ℝ) (strict : Bool) (F : Plane) : Plane :=
  fun p => if p ∈ disk r strict then F p else 0

theorem disk_convex (r : ℝ) (strict : Bool) : Convex ℝ (disk r strict) := by
  intro p hp q hq a b ha hb hab
  have h : sqNorm (a • p+b • q) ≤ a*sqNorm p+b*sqNorm q := by
    simp only [sqNorm,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linarith only [square_combo ha hb hab p.1 q.1,square_combo ha hb hab p.2 q.2]
  constructor
  · linarith only [h,mul_le_mul_of_nonneg_left hp.1 ha,mul_le_mul_of_nonneg_left hq.1 hb,
      congrArg (fun t : ℝ => t*r^2) hab]
  · intro hs
    have hδ := max_lt (hp.2 hs) (hq.2 hs)
    apply lt_of_le_of_lt h
    exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)).trans_lt
        (by rw [← add_mul,hab,one_mul]; exact hδ)

theorem sup_bound {r : ℝ} (hr : 0 ≤ r) {p : RealPair} (hp : sqNorm p ≤ r^2) :
    ‖p‖ ≤ r := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  unfold sqNorm at hp
  exact ⟨le_of_sq_le_sq (by rw [sq_abs]; linarith [sq_nonneg p.2]) hr,
    le_of_sq_le_sq (by rw [sq_abs]; linarith [sq_nonneg p.1]) hr⟩

structure Tame (F : Plane) (X A : ℝ) : Prop where
  bounded : ∀ p, ‖F p‖ ≤ 1
  convex : Convex ℝ (Function.support F)
  variation : ∀ p q, ‖p‖ ≤ X → ‖q‖ ≤ X →
    F p ≠ 0 → F q ≠ 0 → ‖F p-F q‖ ≤ A/X*‖p-q‖

variable {F : Plane} {X A r : ℝ}

theorem Tame.window (h : Tame F X A) (hr : 0 ≤ r) (hr' : r ≤ X) (strict : Bool) :
    Window (cut r strict F) X A := by
  have he (p : RealPair) : cut r strict F p ≠ 0 ↔ p ∈ disk r strict ∧ F p ≠ 0 := by
    by_cases hp : p ∈ disk r strict <;> simp [cut,hp]
  have hb (p : RealPair) (hp : p ∈ disk r strict) : ‖p‖ ≤ X :=
    (sup_bound hr hp.1).trans hr'
  refine ⟨?_,?_,?_,?_⟩
  · intro p
    unfold cut
    split
    · exact h.bounded _
    · simp
  · intro p hp
    by_contra hu
    exact hp.not_ge (hb p ((he p).mp hu).1)
  · have hs : Function.support (cut r strict F) = disk r strict ∩ Function.support F :=
      Set.ext he
    rw [hs]
    exact (disk_convex _ _).inter h.convex
  · intro p q hp hq
    obtain ⟨hp,hp'⟩ := (he p).mp hp
    obtain ⟨hq,hq'⟩ := (he q).mp hq
    simp only [cut,hp,hq,ite_true]
    exact h.variation p q (hb p hp) (hb q hq) hp' hq'

theorem one_tame (hx : 0 ≤ X) (ha : 0 ≤ A) : Tame (fun _ => 1) X A := by
  refine ⟨fun _ => by simp,?_,?_⟩
  · intro p _ q _ a b _ _ _
    exact one_ne_zero
  · intro p q _ _ _ _
    rw [sub_self,norm_zero]
    positivity

theorem cut_open (r : ℝ) (F : Plane) (p : Pair) :
    cut r true F (embed p) = if lengthSq p < r^2 then F (embed p) else 0 := by
  have he : embed p ∈ disk r true ↔ lengthSq p < r^2 :=
    ⟨fun h => h.2 rfl,fun h => ⟨h.le,fun _ => h⟩⟩
  simp only [cut,he]

theorem cut_closed (r : ℝ) (F : Plane) (p : Pair) :
    cut r false F (embed p) = if lengthSq p ≤ r^2 then F (embed p) else 0 := by
  have he : embed p ∈ disk r false ↔ lengthSq p ≤ r^2 :=
    ⟨fun h => h.1,fun h => ⟨h,by simp⟩⟩
  simp only [cut,he]

end IndependentPowerAudit.Model.Angle

end

end

/-! ## AngularDomain -/

section

open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Model.Angle

variable {n : ℕ} {p : Pair} {d : ℕ}

theorem abs_one {z : ℤ} (h : z.natAbs = 1) : (z:ℝ)^2 = 1 := by
  have hz : z = 1 ∨ z = -1 := by omega
  rcases hz with rfl|rfl <;> norm_num

theorem slope_regular (hk : 8 ≤ K n) (h₀ : K n^2 ≤ lengthSq p)
    (h : Int.gcd p.1 p.2 = 1) : regular p := by
  unfold lengthSq at h₀
  rw [Int.gcd_def] at h
  have hK : 2 < K n^2 := by nlinarith
  refine ⟨?_,?_,?_⟩
  · intro hy
    rw [hy,Int.natAbs_zero,Nat.gcd_zero_right] at h
    rw [hy,Int.cast_zero,abs_one h] at h₀
    linarith
  · intro hy
    rw [hy,Nat.gcd_self] at h
    rw [hy,abs_one h] at h₀
    linarith
  · intro hy
    rw [hy,Int.natAbs_neg,Nat.gcd_self] at h
    rw [hy,Int.cast_neg,neg_sq,abs_one h] at h₀
    linarith

theorem in_shell (hk : 8 ≤ K n) :
    p ∈ slopes n ↔ Int.gcd p.1 p.2 = 1 ∧ K n^2 ≤ lengthSq p ∧ lengthSq p < (2*K n)^2 := by
  constructor
  · exact fun h => (mem_filter.mp h).2.2
  · rintro ⟨h,h₀,h₁⟩
    have hp : 0 ≤ K n := by linarith
    refine mem_filter.mpr ⟨mem_product.mpr ⟨side_mem ?_ hp,side_mem ?_ hp⟩,
      slope_regular hk h₀ h,h,h₀,h₁⟩
    · exact (le_add_of_nonneg_right (sq_nonneg _)).trans h₁.le
    · exact (le_add_of_nonneg_left (sq_nonneg _)).trans h₁.le

theorem shell_identity (hk : 8 ≤ K n) (P : Pair → ℂ) (F : Plane) :
    ∑ p ∈ slopes n, P p*F (embed p) =
      sieved (2*K n) P (cut (2*K n) true F) -
      sieved (2*K n) P (cut (K n) true F) := by
  have hs : slopes n ⊆ box ⌊2*K n⌋₊ := fun p hp =>
    embed_box (sup_bound (by linarith) ((in_shell hk).mp hp).2.2.le)
  have hset : (box ⌊2*K n⌋₊).filter (fun p => p ∈ slopes n) = slopes n :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr hs)
  conv_lhs => rw [← hset,sum_filter]
  unfold sieved
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  simp only [cut_open,in_shell hk]
  by_cases h : K n^2 ≤ lengthSq p
  · have hne : Int.gcd p.1 p.2 ≠ 0 := by
      intro he
      rw [Int.gcd_def,Nat.gcd_eq_zero_iff] at he
      have h₁ : p.1 = 0 := by omega
      have h₂ : p.2 = 0 := by omega
      simp only [lengthSq,h₁,h₂,Int.cast_zero] at h
      nlinarith
    rw [coeff_gcd hp hne]
    by_cases hg : Int.gcd p.1 p.2 = 1 <;>
      by_cases hl : lengthSq p < (2*K n)^2 <;> simp [hg,h,hl,not_lt.mpr h]
  · have hh : lengthSq p < K n^2 := lt_of_not_ge h
    have hh' : lengthSq p < (2*K n)^2 := hh.trans_le (by nlinarith)
    simp [h,hh,hh']

theorem lift_identity (hr : 1 ≤ 2*radius n) (P : Pair → ℂ) (F : Plane) :
    ∑ p ∈ lifts n, P p*F (embed p) =
      weightedTotal (extent (2*radius n)) (cut (2*radius n) false F) P := by
  have hh := (extent_bounds hr).1
  have hr' : 0 ≤ radius n := by linarith
  have hset : (box (extent (2*radius n))).filter
      (fun p => lengthSq p ≤ (2*radius n)^2) = lifts n := by
    ext p
    rw [mem_filter,lifts,mem_filter]
    constructor
    · rintro ⟨_,h⟩
      refine ⟨mem_product.mpr ⟨side_mem ?_ hr',side_mem ?_ hr'⟩,h⟩
      · exact (le_add_of_nonneg_right (sq_nonneg _)).trans h
      · exact (le_add_of_nonneg_left (sq_nonneg _)).trans h
    · rintro ⟨_,h⟩
      refine ⟨?_,h⟩
      have hb : ‖embed p‖ ≤ 2*radius n := sup_bound (by linarith) h
      simpa only [Nat.floor_natCast] using
        embed_box (p:=p) (show ‖embed p‖ ≤ (extent (2*radius n):ℝ) by linarith)
  rw [← hset,sum_filter,weightedTotal]
  simp only [cut_closed,mul_ite,mul_zero]

end IndependentPowerAudit.Model.Angle

end

end

/-! ## AngularCentered -/

section

/-! Empirical cancellation of mean-zero arithmetic weights. -/
open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Model.Angle
seal smooth eps
variable {n d : ℕ} {P : Pair → ℂ} {F : Plane}

theorem lift_centered (s : Scale n) (hd : 0 < d) (hd' : (d:ℝ) ≤ Rscale n^300100)
    (hp : ∀ p, ‖P p‖ ≤ 2) (hper : period d P)
    (hz : ∑ p ∈ modSquare d, P p = 0)
    (hf : Tame F (2*radius n) (smooth n)) :
    ‖∑ p ∈ lifts n, P p*F (embed p)‖ ≤ eps n*(lifts n).card := by
  have hh : 1 ≤ 2*radius n := by linarith only [s.lower,s.upper]
  have hs := s.smooth
  have hr := s.radpos
  have hv := s.rpos
  have ha : 0 < smooth n := zero_lt_one.trans_le hs
  obtain ⟨ht,ht'⟩ := extent_bounds hh
  rw [lift_identity hh]
  apply le_trans (weighted_small (hf.window (by linarith only [hh]) le_rfl false) hh hs
    (by linarith only [ht,hh]) ht' hp hd (meanZero_of_sum hd hper hz))
  apply le_trans _ s.lift_error
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ s.rone))
  have h := mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ radius n*smooth n)
  linarith only [h,show 0 ≤ Rscale n^300100*radius n*smooth n by positivity]

theorem slope_centered (s : Scale n) (hd : 0 < d) (hd' : (d:ℝ) ≤ Rscale n^300100)
    (hp : ∀ p, ‖P p‖ ≤ 2) (hper : period d P)
    (hz : ∑ p ∈ modSlopes d, P p = 0)
    (hf : Tame F (2*K n) (smooth n)) :
    ‖∑ p ∈ slopes n, P p*F (embed p)‖ ≤ eps n*(slopes n).card := by
  have hh : 1 ≤ 2*K n := by linarith only [s.lower]
  have hs := s.smooth
  have hr := s.kpos
  have hv := s.rpos
  have ha : 0 < smooth n := zero_lt_one.trans_le hs
  have hp' (p) : ‖restrictPrim d P p‖ ≤ 2 := by
    unfold restrictPrim
    split
    · exact hp _
    · simp
  have hsum : ∑ p ∈ slopes n, P p*F (embed p) =
      ∑ p ∈ slopes n, restrictPrim d P p*F (embed p) := by
    apply sum_congr rfl
    intro p h
    have h₀ := ((in_shell s.lower).mp h).1
    simp [restrictPrim,prim,h₀]
  rw [hsum,shell_identity s.lower]
  have hw (r : ℝ) (h : 0 ≤ r) (h' : r ≤ 2*K n) :=
    sieved_weight (hf.window h h' true) hh hs hp' hd (meanZero_prim hd hper hz)
  apply le_trans (norm_sub_le _ _)
  apply le_trans (add_le_add (hw _ (by positivity) le_rfl) (hw _ hr.le (by linarith only [hr])))
  apply le_trans _ s.slope_error
  have h₀ := mul_le_mul_of_nonneg_left s.log
    (show 0 ≤ (1200000:ℝ)*d*smooth n*(2*K n) by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hd'
    (by positivity : 0 ≤ smooth n*K n*Rscale n^3)
  linarith only [h₀,h₁,show 0 ≤ Rscale n^300100*smooth n*K n*Rscale n^3 by positivity]

end IndependentPowerAudit.Model.Angle

end

end

/-! ## AngularRotBound -/

section

open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Model.Angle

seal smooth eps
variable {n : ℕ} {F : Plane} {X A r : ℝ}

theorem turn_sq (t : Turn) (z : RealPair) : sqNorm (t.linear z) = sqNorm z := by
  simp only [sqNorm,Turn.linear,LinearMap.coe_mk,AddHom.coe_mk]
  linarith only [congrArg (fun a : ℝ => a*(z.1^2+z.2^2)) t.unit]

theorem turn_bound (t : Turn) (z : RealPair) : ‖t.linear z‖ ≤ 2*‖z‖ := by
  have hx : |z.1| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le z
  have hy : |z.2| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le z
  apply sup_bound (by positivity)
  rw [turn_sq,sqNorm]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at h₁ h₂
  linarith only [h₁,h₂,sq_nonneg ‖z‖]

theorem turn_disk (r : ℝ) (b : Bool) (t : Turn) (p : RealPair) :
    t.linear p ∈ disk r b ↔ p ∈ disk r b := by simp [disk,turn_sq]

theorem cut_comp (r : ℝ) (b : Bool) (t : Turn) (F : Plane) :
    cut r b (F ∘ t.linear) = cut r b F ∘ t.linear := by
  funext p
  simp only [Function.comp_apply,cut,turn_disk]

theorem cut_turn (h : Tame F X A) (hh : 1 ≤ X) (ha : 1 ≤ A)
    (hr : 0 ≤ r) (hr' : r ≤ X) (strict : Bool) (t : Turn) :
    Window (cut r strict F ∘ t.linear) X (2*A) := by
  have w := h.window hr hr' strict
  have hp : 0 < X := by linarith
  have hp' : 0 < A := by linarith
  refine ⟨fun _ => w.bounded _,?_,w.convex.linear_preimage t.linear,?_⟩
  · intro p ht
    have hn : t.linear p ∉ disk r strict := fun h =>
      ht.not_ge ((sup_bound hr ((turn_disk r strict t p).mp h).1).trans hr')
    simp [cut,hn]
  · intro p q hp hq
    have hv := w.variation _ _ hp hq
    rw [← map_sub] at hv
    apply hv.trans
    exact (mul_le_mul_of_nonneg_left (turn_bound _ _) (by positivity)).trans_eq (by ring)

theorem dilate_comp (c : ℕ) (t : Turn) :
    dilate c (F ∘ t.linear) = dilate c F ∘ t.linear := by
  funext p
  simp only [dilate,Function.comp_apply,map_smul]

theorem unweighted_sieve (hx : 1 ≤ X) (w : Window F X A) :
    sieved X (fun _ => 1) F =
      ∑ c ∈ Icc 1 ⌊X⌋₊, mu c * total (extent (X/c)) (dilate c F) := by
  simpa only [weightedTotal,Function.comp_apply,one_mul,total] using sieve hx w (fun _ => 1)

theorem sieve_rotation (hx : 1 ≤ X) (ha : 1 ≤ A) (h : Tame F X A)
    (hr : 0 ≤ r) (hr' : r ≤ X) (t : Turn) :
    ‖sieved X (fun _ => 1) (cut r true (F ∘ t.linear)) -
      sieved X (fun _ => 1) (cut r true F)‖ ≤ (30000000*A)*X*(1+Real.log X) := by
  have hp : 0 < X := by linarith
  have hp' : 0 < A := by linarith
  have w := h.window hr hr' true
  rw [cut_comp,unweighted_sieve hx (cut_turn h hx ha hr hr' true t),unweighted_sieve hx w,
    ← sum_sub_distrib]
  simp only [← mul_sub,dilate_comp]
  apply sieve_bound hx (by positivity)
  intro c hc
  have hc₀ : 0 < c := (mem_Icc.mp hc).1
  have hcx := (Nat.cast_le.mpr (mem_Icc.mp hc).2).trans (Nat.floor_le hp.le)
  have hh : 1 ≤ X/c := (one_le_div (by positivity)).mpr hcx
  obtain ⟨ht,ht'⟩ := extent_bounds hh
  exact (rotation_change (w.dilate hp hp'.le hc₀) hh ha ht ht' t).trans_eq (by ring)

theorem slope_rotation (s : Scale n) (t : Turn)
    (h : Tame F (2*K n) (smooth n)) :
    ‖(∑ z ∈ slopes n, F (t.linear (embed z))) - ∑ z ∈ slopes n, F (embed z)‖ ≤
      eps n*(slopes n).card := by
  have hh : 1 ≤ 2*K n := by linarith only [s.lower]
  have hk := s.kpos
  have ha := zero_lt_one.trans_le s.smooth
  have he (G : Plane) :
      ∑ z ∈ slopes n, G (embed z) = sieved (2*K n) (fun _ => 1) (cut (2*K n) true G)
        - sieved (2*K n) (fun _ => 1) (cut (K n) true G) := by
    simpa only [one_mul] using shell_identity s.lower (fun _ => 1) G
  change ‖(∑ z ∈ slopes n, (F ∘ t.linear) (embed z)) - _‖ ≤ _
  rw [he,he,sub_sub_sub_comm]
  have h₁ := sieve_rotation hh s.smooth h (by positivity) le_rfl t
  have h₂ := sieve_rotation hh s.smooth h hk.le (by linarith only [hk]) t
  apply (norm_sub_le _ _).trans
  apply le_trans (add_le_add h₁ h₂)
  apply le_trans _ s.slope_error
  have h₀ := mul_le_mul_of_nonneg_left s.log
    (show 0 ≤ (30000000:ℝ)*smooth n*(2*K n) by positivity)
  have hv := s.rpos
  have h₃ := mul_le_mul_of_nonneg_right (one_le_pow₀ s.rone (n:=300100))
    (by positivity : 0 ≤ smooth n*K n*Rscale n^3)
  linarith only [h₀,h₃,show 0 ≤ smooth n*K n*Rscale n^3 by positivity]

theorem lift_rotation (s : Scale n) (t : Turn)
    (h : Tame F (2*radius n) (smooth n)) :
    ‖(∑ z ∈ lifts n, F (t.linear (embed z))) - ∑ z ∈ lifts n, F (embed z)‖ ≤
      eps n*(lifts n).card := by
  have hh : 1 ≤ 2*radius n := by linarith only [s.lower,s.upper]
  have hk := s.radpos
  have ha := zero_lt_one.trans_le s.smooth
  have he (G : Plane) : ∑ z ∈ lifts n, G (embed z) =
      total (extent (2*radius n)) (cut (2*radius n) false G) := by
    simpa only [one_mul,weightedTotal,total] using lift_identity hh (fun _ => 1) G
  change ‖(∑ z ∈ lifts n, (F ∘ t.linear) (embed z)) - _‖ ≤ _
  rw [he,he,cut_comp]
  obtain ⟨ht,ht'⟩ := extent_bounds hh
  apply le_trans (rotation_change (h.window (by positivity) le_rfl false) hh s.smooth ht ht' t)
  apply le_trans _ s.lift_error
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ s.rone))
  have h₃ := mul_le_mul_of_nonneg_right (one_le_pow₀ s.rone (n:=300100))
    (by positivity : 0 ≤ smooth n*radius n)
  linarith only [h₃,show 0 ≤ smooth n*radius n by positivity]

end IndependentPowerAudit.Model.Angle

end

end

/-! ## AngularVariation -/

section

/-! Uniform variation of the slow real phases. -/
open Finset Classical
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model.Angle
variable {n : ℕ} {δ : ℝ} {A B : Atom}

def slowScale (n : ℕ) := Rscale n^220000

theorem slow_large (s : Scale n) : 1000000*slowScale n ≤ smooth n := by
  have hp := s.rpos
  unfold slowScale smooth
  have h : 1000000 ≤ Rscale n^3 := (show (1000000:ℝ) ≤ 100^3 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) s.large _)
  apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
  rw [← pow_add]
  exact pow_le_pow_right₀ s.rone (by decide)

theorem small_large (s : Scale n) : Rscale n^10000 ≤ slowScale n :=
  pow_le_pow_right₀ s.rone (by decide : 10000 ≤ 220000)

theorem slow_pos (s : Scale n) : 0 < slowScale n := by
  unfold slowScale
  have := s.rpos
  positivity

seal smooth eps slowScale

def rp (δ : ℝ) (A : Atom) (z : RealPair) :=
  δ*z.1^2 + (δ+A.p.b)*z.2^2 + A.p.l*z.1 + A.p.m*z.2

def eval (δ : ℝ) (A B : Atom) (p q : RealPair) :=
  phase (δ*sqNorm p) * (A.eval p.1 p.2 * conj (B.eval q.1 q.2))

theorem eval_eq (ha : small n A) (hb : small n B) (δ : ℝ) (p q : RealPair) :
    eval δ A B p q = if p ∈ A.region ∧ q ∈ B.region then phase (rp δ A p - rp 0 B q) else 0 := by
  unfold eval Atom.eval
  by_cases hp : p ∈ A.region <;> by_cases hq : q ∈ B.region <;> simp [hp,hq]
  rw [← phase_neg,← phase_add,← phase_add]
  congr 1
  simp only [rp,sqNorm,Coeff.eval,ha.1.1,ha.2.1,hb.1.1,hb.2.1]
  ring

theorem eval_ne (ha : small n A) (hb : small n B) (δ : ℝ) (p q : RealPair) :
    eval δ A B p q ≠ 0 ↔ p ∈ A.region ∧ q ∈ B.region := by
  rw [eval_eq ha hb]
  split
  · exact iff_of_true (norm_pos_iff.mp (by rw [phase_norm]; norm_num)) (by assumption)
  · simp_all only [ne_eq,not_true_eq_false]

theorem eval_le (δ : ℝ) (A B : Atom) (p q : RealPair) : ‖eval δ A B p q‖ ≤ 1 := by
  rw [eval,norm_mul,phase_norm,one_mul,norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (eval_norm _ _ _)).trans (eval_norm _ _ _)

theorem coordinate_sq {x y b D r M : ℝ} (hr : 0 < r) (hm : 0 ≤ M)
    (hb : |b| ≤ 2*M/r^2) (hx : |x| ≤ 64*r) (hy : |y| ≤ 64*r)
    (h : |x-y| ≤ D) : |b*(x^2-y^2)| ≤ 256*M/r*D := by
  have h₀ : |x+y| ≤ 128*r := (abs_add_le _ _).trans (by linarith)
  rw [abs_mul,sq_sub_sq,abs_mul]
  exact (mul_le_mul hb (mul_le_mul h₀ h (abs_nonneg _) (by positivity))
    (by positivity) (by positivity)).trans_eq (by field_simp; ring)

theorem fst_le (z : RealPair) : |z.1| ≤ ‖z‖ := by
  simpa only [Real.norm_eq_abs] using norm_fst_le z

theorem snd_le (z : RealPair) : |z.2| ≤ ‖z‖ := by
  simpa only [Real.norm_eq_abs] using norm_snd_le z

theorem rp_bound (s : Scale n) (ha : small n A) (hδ : |δ| ≤ slowScale n/(n:ℝ)^2)
    {p q : RealPair} (hp : ‖p‖ ≤ 64*n) (hq : ‖q‖ ≤ 64*n) :
    |rp δ A p-rp δ A q| ≤ 514*slowScale n/n*‖p-q‖ := by
  have hm := slow_pos s
  have hn : 0 < (n:ℝ) := by exact_mod_cast s.pos
  have h₀ : |δ| ≤ 2*slowScale n/(n:ℝ)^2 := hδ.trans
    (div_le_div_of_nonneg_right (by linarith only [hm]) (by positivity))
  have h₁ : |δ+A.p.b| ≤ 2*slowScale n/(n:ℝ)^2 := by
    apply (abs_add_le _ _).trans
    have h := ha.2.2.1.trans (div_le_div_of_nonneg_right (small_large s) (by positivity))
    rw [mul_div_assoc,two_mul]
    exact add_le_add hδ h
  have hx := coordinate_sq hn hm.le h₀ ((fst_le p).trans hp) ((fst_le q).trans hq)
    (fst_le (p-q))
  have hy := coordinate_sq hn hm.le h₁ ((snd_le p).trans hp) ((snd_le q).trans hq)
    (snd_le (p-q))
  have h₂ := ha.2.2.2.1.trans (div_le_div_of_nonneg_right (small_large s) hn.le)
  have h₃ := ha.2.2.2.2.trans (div_le_div_of_nonneg_right (small_large s) hn.le)
  have hl : |A.p.l*(p.1-q.1)| ≤ slowScale n/n*‖p-q‖ := by
    rw [abs_mul]
    exact mul_le_mul h₂ (fst_le (p-q)) (abs_nonneg _) (by positivity)
  have hv : |A.p.m*(p.2-q.2)| ≤ slowScale n/n*‖p-q‖ := by
    rw [abs_mul]
    exact mul_le_mul h₃ (snd_le (p-q)) (abs_nonneg _) (by positivity)
  rw [show rp δ A p-rp δ A q = (δ*(p.1^2-q.1^2)+(δ+A.p.b)*(p.2^2-q.2^2)) +
    (A.p.l*(p.1-q.1)+A.p.m*(p.2-q.2)) by unfold rp; ring]
  apply (abs_add_le _ _).trans
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add hx hy))
    ((abs_add_le _ _).trans (add_le_add hl hv))).trans_eq (by ring)

end IndependentPowerAudit.Model.Angle

end

end

/-! ## AngularTame -/

section

open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Model.Angle
seal smooth eps slowScale
variable {n : ℕ} {δ X C : ℝ} {A B : Atom}

theorem tame_cost (s : Scale n) (hx : 0 < X) (hc : C*X ≤ 64*n) :
    8*(514*slowScale n/n*C+514*slowScale n/n*C) ≤ smooth n/X := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast s.pos
  have h := slow_large s
  rw [le_div_iff₀ hx]
  calc
    _ = 8224*slowScale n*(C*X)/n := by ring
    _ ≤ 8224*slowScale n*(64*n)/n := by
      have := slow_pos s
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) hn.le
    _ ≤ _ := by
      rw [div_le_iff₀ hn]
      linarith only [mul_le_mul_of_nonneg_right h hn.le,mul_nonneg (slow_pos s).le hn.le]

abbrev Lin := RealPair →ₗ[ℝ] RealPair

def stretch (f : Lin) (C : ℝ) := ∀ z, ‖f z‖ ≤ C*‖z‖

theorem stretch.diff {f : Lin} (hf : stretch f C) (p q : RealPair) :
    ‖f p-f q‖ ≤ C*‖p-q‖ := by rw [← map_sub]; exact hf _

theorem tame (s : Scale n) (ha : small n A) (hb : small n B)
    (hδ : |δ| ≤ slowScale n/(n:ℝ)^2)
    (hx : 0 < X) (hc : 0 ≤ C) (hc' : C*X ≤ 64*n)
    {f g : Lin} (hf : stretch f C) (hg : stretch g C) :
    Tame (fun z => eval δ A B (f z) (g z)) X (smooth n) := by
  have hm := slow_pos s
  have hn : 0 < (n:ℝ) := by exact_mod_cast s.pos
  refine ⟨fun _ => eval_le _ _ _ _ _,?_,?_⟩
  · have he : Function.support (fun z => eval δ A B (f z) (g z)) =
        (f ⁻¹' A.region) ∩ (g ⁻¹' B.region) :=
      Set.ext fun z => eval_ne ha hb _ _ _
    rw [he]
    exact (A.convex.linear_preimage f).inter (B.convex.linear_preimage g)
  intro p q hp hq hp' hq'
  have he (l : Lin) (hl : stretch l C) (z : RealPair) (hz : ‖z‖ ≤ X) : ‖l z‖ ≤ 64*n :=
    (hl z).trans ((mul_le_mul_of_nonneg_left hz hc).trans hc')
  have h₁ := rp_bound s ha hδ (he f hf p hp) (he f hf q hq)
  have h₂ := rp_bound s hb (δ:=0) (by rw [abs_zero]; positivity) (he g hg p hp) (he g hg q hq)
  have hm' : 0 ≤ 514*slowScale n/n := by positivity
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_left (hf.diff p q) hm')
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_left (hg.diff p q) hm')
  rw [eval_eq ha hb,eval_eq ha hb,ite_eq_left ((eval_ne ha hb _ _ _).mp hp'),
    ite_eq_left ((eval_ne ha hb _ _ _).mp hq')]
  apply le_trans (phase_diff (E:=514*slowScale n/n*(C*‖p-q‖)+514*slowScale n/n*(C*‖p-q‖))
    ⟨0,by rw [Int.cast_zero,sub_zero,sub_sub_sub_comm]; exact (abs_sub _ _).trans (add_le_add h₁' h₂')⟩)
  · exact (show 8*(514*slowScale n/n*(C*‖p-q‖)+514*slowScale n/n*(C*‖p-q‖)) =
      8*(514*slowScale n/n*C+514*slowScale n/n*C)*‖p-q‖ by ring).le.trans
      (mul_le_mul_of_nonneg_right (tame_cost s hx hc') (norm_nonneg _))

end IndependentPowerAudit.Model.Angle

end

end

/-! ## AngularTurns -/

section

/-! Plane rotations. The square of the direction of the first input
takes the incoming vector to the outgoing vector. -/
open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Model.Angle

def ident : Turn := ⟨1,0,by norm_num⟩
def inverse (u : Turn) : Turn := ⟨u.c,-u.s,by simpa using u.unit⟩
def times (u v : Turn) : Turn :=
  ⟨u.c*v.c-u.s*v.s,u.s*v.c+u.c*v.s,by
    calc
      _ = (u.c^2+u.s^2)*(v.c^2+v.s^2) := by ring
      _ = 1 := by rw [u.unit,v.unit,mul_one]⟩

theorem turn_ext {u v : Turn} (hc : u.c = v.c) (hs : u.s = v.s) : u = v := by
  cases u
  cases v
  congr

theorem times_comm (u v : Turn) : times u v = times v u := by
  apply turn_ext <;> simp only [times] <;> ring

theorem times_assoc (u v w : Turn) : times (times u v) w = times u (times v w) := by
  apply turn_ext <;> simp only [times] <;> ring

theorem times_swap (u v w : Turn) : times (times u v) w = times (times u w) v := by
  rw [times_assoc,times_comm v,times_assoc]

theorem times_one (u : Turn) : times u ident = u := by
  apply turn_ext <;> simp [times,ident]

theorem times_inv (u : Turn) : times u (inverse u) = ident := by
  apply turn_ext <;> simp only [times,inverse,ident]
  · linarith only [u.unit]
  · ring

theorem turn_times (u v : Turn) (p : RealPair) :
    (times u v).linear p = u.linear (v.linear p) := by
  ext <;> simp [Turn.linear,times] <;> ring

theorem turn_ident (p : RealPair) : ident.linear p = p := by
  ext <;> simp [Turn.linear,ident]

theorem mul_square (u v : Turn) :
    times (times u v) (times u v) = times (times u u) (times v v) := by
  rw [times_assoc u v (times u v),← times_assoc v u v,times_comm v u,
    times_assoc u v v,times_assoc u u (times v v)]

def incoming (p q : RealPair) : RealPair :=
  (p.1*q.1+p.2*q.2,p.1*q.2-p.2*q.1)

def outgoing (p q : RealPair) : RealPair :=
  (p.1*q.1-p.2*q.2,p.1*q.2+p.2*q.1)

theorem incoming_label (z w : Pair) :
    incoming (embed z) (embed w) = (((label z w).x:ℝ),((label z w).y:ℝ)) :=
  imageZ_label z w

theorem outgoing_label (z w : Pair) :
    outgoing (embed z) (embed w) = (((label z w).u:ℝ),((label z w).v:ℝ)) := by
  simp [outgoing,embed,label,Label.u,Label.v]

theorem rotate_in (u v : Turn) (p q : RealPair) :
    incoming ((times v (inverse u)).linear p) ((times v u).linear q) =
      (times u u).linear (incoming p q) := by
  ext <;> simp only [incoming,times,inverse,Turn.linear,LinearMap.coe_mk,AddHom.coe_mk]
  · linear_combination (u.c*u.c*(p.1*q.1+p.2*q.2)-u.s*u.s*(p.1*q.1+p.2*q.2)
      -2*u.s*u.c*(p.1*q.2-p.2*q.1))*v.unit
  · linear_combination (u.c*u.c*(p.1*q.2-p.2*q.1)-u.s*u.s*(p.1*q.2-p.2*q.1)
      +2*u.s*u.c*(p.1*q.1+p.2*q.2))*v.unit

theorem rotate_out (u v : Turn) (p q : RealPair) :
    outgoing ((times v (inverse u)).linear p) ((times v u).linear q) =
      (times v v).linear (outgoing p q) := by
  ext <;> simp only [outgoing,times,inverse,Turn.linear,LinearMap.coe_mk,AddHom.coe_mk]
  · linear_combination (v.c*v.c*(p.1*q.1-p.2*q.2)-v.s*v.s*(p.1*q.1-p.2*q.2)
      -2*v.s*v.c*(p.1*q.2+p.2*q.1))*u.unit
  · linear_combination (v.c*v.c*(p.1*q.2+p.2*q.1)-v.s*v.s*(p.1*q.2+p.2*q.1)
      +2*v.s*v.c*(p.1*q.1-p.2*q.2))*u.unit

def direction (p : RealPair) : Turn :=
  if hp : 0 < sqNorm p then
    ⟨p.1/Real.sqrt (sqNorm p),p.2/Real.sqrt (sqNorm p),by
      rw [div_pow,div_pow,← add_div,Real.sq_sqrt hp.le]
      exact div_self hp.ne'⟩
  else ident

theorem direction_change {p : RealPair} (hp : 0 < sqNorm p) (q : RealPair) :
    (times (direction p) (direction p)).linear (incoming p q) = outgoing p q := by
  let r := Real.sqrt (sqNorm p)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hsq : r^2 = p.1^2+p.2^2 := Real.sq_sqrt hp.le
  unfold direction
  rw [dite_eq_left hp]
  change (times ⟨p.1/r,p.2/r,_⟩ ⟨p.1/r,p.2/r,_⟩).linear _ = _
  ext <;> simp only [outgoing,incoming,times,Turn.linear,LinearMap.coe_mk,AddHom.coe_mk]
  all_goals field_simp
  all_goals rw [hsq]; ring

end IndependentPowerAudit.Model.Angle

end

end

/-! ## AngularMeans -/

section

open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Model.Angle
variable {n d : ℕ} {G U : Test}

def partialMean (d : ℕ) (G : Test) (p : Pair) :=
  (∑ q ∈ modSquare d, G (label p q)) / ((modSquare d).card:ℂ)

theorem modSlopes_pos (hd : 0 < d) : 0 < (modSlopes d).card := by
  apply card_pos.mpr
  by_cases h : d=1
  · subst d
    exact ⟨(0,0),by simp [modSlopes,modSquare]⟩
  · exact ⟨(1,0),by simp [modSlopes,modSquare]; omega⟩

theorem squareCard (hd : 0 < d) : ((modSquare d).card:ℂ) ≠ 0 :=
  by exact_mod_cast (show (modSquare d).card ≠ 0 by exact_mod_cast (square_positive hd).ne')

theorem slopeCard (hd : 0 < d) : ((modSlopes d).card:ℂ) ≠ 0 :=
  by exact_mod_cast (modSlopes_pos hd).ne'

theorem partial_total (d : ℕ) (G : Test) :
    (∑ p ∈ modSlopes d, partialMean d G p)/((modSlopes d).card:ℂ) = modMean d G := by
  unfold partialMean
  rw [← sum_div,modMean_product]
  ring

theorem partial_bound (hG : finiteTest d G) (p : Pair) :
    ‖partialMean d G p‖ ≤ 1 := by
  unfold partialMean
  rw [norm_div,Complex.norm_natCast]
  apply div_le_one_of_le₀ _ (by positivity)
  exact (norm_sum_le _ _).trans ((sum_le_sum fun q _ => hG.1 (label p q)).trans_eq
    (by rw [sum_const,nsmul_eq_mul,mul_one]))

theorem modMean_bound (hG : finiteTest d G) : ‖modMean d G‖ ≤ 1 := by
  unfold modMean
  rw [norm_div,Complex.norm_natCast]
  apply div_le_one_of_le₀ _ (by positivity)
  exact (norm_sum_le _ _).trans ((sum_le_sum fun p _ => hG.1 p).trans_eq
    (by rw [sum_const,nsmul_eq_mul,mul_one]))

theorem partial_period (hG : finiteTest d G) : period d (partialMean d G) := by
  intro x x' y y' hx hy
  unfold partialMean
  congr 1
  exact sum_congr rfl fun _ _ => hG.2 _ _ ⟨hx,hy,.refl _,.refl _⟩

theorem partial_zero (hd : 0 < d) (G : Test) (z : Pair) :
    ∑ w ∈ modSquare d, (G (label z w) - partialMean d G z) = 0 := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,partialMean,mul_div_cancel₀ _ (squareCard hd),
    sub_self]

theorem total_zero (hd : 0 < d) (G : Test) :
    ∑ z ∈ modSlopes d, (partialMean d G z - modMean d G) = 0 := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← partial_total,
    mul_div_cancel₀ _ (slopeCard hd),sub_self]

structure Separate (n : ℕ) (U : Test) : Prop where
  fst : ∀ w ∈ lifts n, ∃ F : Plane, Tame F (2*K n) (smooth n) ∧
    ∀ z ∈ slopes n, U (label z w) = F (embed z)
  snd : ∀ z ∈ slopes n, ∃ F : Plane, Tame F (2*radius n) (smooth n) ∧
    ∀ w ∈ lifts n, U (label z w) = F (embed w)

theorem plane_lift (s : Scale n) (hd : 0 < d) (hd' : (d:ℝ) ≤ Rscale n^300100)
    (hG : finiteTest d G) (hU : Separate n U) (z : Pair) (hz : z ∈ slopes n) :
    ‖∑ w ∈ lifts n, (G (label z w)-partialMean d G z)*U (label z w)‖ ≤
      eps n*(lifts n).card := by
  obtain ⟨F,hf,he⟩ := hU.snd _ hz
  let P := fun w => G (label z w)-partialMean d G z
  have hh : period d P := by
    intro x x' y y' hx hy
    unfold P
    rw [hG.2 (label z (x,y)) (label z (x',y')) ⟨.refl _,.refl _,hx,hy⟩]
  have hp (w) : ‖P w‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (hG.1 _) (partial_bound hG z)).trans_eq (by norm_num))
  rw [sum_congr rfl (g:=fun w => P w*F (embed w)) (fun w hw => by rw [he w hw])]
  exact lift_centered s hd hd' hp hh (partial_zero hd G z) hf

theorem plane_slope (s : Scale n) (hd : 0 < d) (hd' : (d:ℝ) ≤ Rscale n^300100)
    (hG : finiteTest d G) (hU : Separate n U) (w : Pair) (hw : w ∈ lifts n) :
    ‖∑ z ∈ slopes n, (partialMean d G z-modMean d G)*U (label z w)‖ ≤
      eps n*(slopes n).card := by
  obtain ⟨F,hf,he⟩ := hU.fst _ hw
  let P := fun z => partialMean d G z-modMean d G
  have hh : period d P := by
    intro x x' y y' hx hy
    unfold P
    rw [partial_period hG x x' y y' hx hy]
  have hp (z) : ‖P z‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (partial_bound hG z) (modMean_bound hG)).trans_eq
      (by norm_num))
  rw [sum_congr rfl (g:=fun z => P z*F (embed z)) (fun z hz => by rw [he z hz])]
  exact slope_centered s hd hd' hp hh (total_zero hd G) hf

end IndependentPowerAudit.Model.Angle

end

end

/-! ## AngularEmpirical -/

section

/-! Simultaneous real and residue estimates for the empirical law. -/
open Finset Filter Classical
noncomputable section
namespace IndependentPowerAudit.Model.Angle
seal smooth eps
variable {n d : ℕ} {G U : Test}

theorem sum_norm {α : Type*} {I : Finset α} {f : α → ℂ} {e : ℝ}
    (h : ∀ i ∈ I, ‖f i‖ ≤ e) : ‖∑ i ∈ I, f i‖ ≤ I.card*e :=
  (norm_sum_le _ _).trans ((sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul]))

theorem mixed (s : Scale n) (hd : 0 < d) (hd' : (d:ℝ) ≤ Rscale n^300100)
    (hG : finiteTest d G) (hU : Separate n U) :
    ‖E n (G*U) - modMean d G*E n U‖ ≤ 2*eps n := by
  have h := sum_norm (plane_lift s hd hd' hG hU)
  have h' := sum_norm (plane_slope s hd hd' hG hU)
  rw [sum_comm] at h'
  rw [E_product,E_product,← mul_div_assoc,← sub_div,norm_div,Complex.norm_natCast,
    div_le_iff₀ (sample_positive s.pos s.lower s.rpos.le s.divisors)]
  have he (z w : Pair) : (G*U) (label z w) - modMean d G*U (label z w) =
      (G (label z w)-partialMean d G z)*U (label z w) +
      (partialMean d G z-modMean d G)*U (label z w) := by
    rw [Pi.mul_apply]
    ring
  simp only [mul_sum,← sum_sub_distrib,he,sum_add_distrib]
  apply le_trans (norm_add_le _ _)
  exact (add_le_add h h').trans_eq (by rw [sample,card_map,card_product,Nat.cast_mul]; ring)

theorem separate_one (s : Scale n) : Separate n (fun _ => 1) := by
  have h := zero_le_one.trans s.smooth
  exact ⟨fun _ _ => ⟨_,one_tame (mul_nonneg (by norm_num) s.kpos.le) h,fun _ _ => rfl⟩,
    fun _ _ => ⟨_,one_tame (mul_nonneg (by norm_num) s.radpos.le) h,fun _ _ => rfl⟩⟩

theorem empirical (s : Scale n) (hd : 0 < d) (hd' : (d:ℝ) ≤ Rscale n^300100)
    (hG : finiteTest d G) : ‖E n G-modMean d G‖ ≤ 2*eps n := by
  have h := mixed s hd hd' hG (separate_one s)
  have h₁ : E n (fun _ => 1) = 1 := by
    have hne : ((sample n).card:ℂ) ≠ 0 := by
      exact_mod_cast (sample_positive s.pos s.lower s.rpos.le s.divisors).ne'
    rw [E,sum_const,nsmul_eq_mul,mul_one,div_self hne]
  rwa [h₁,mul_one,show (G*(fun _ => (1:ℂ))) = G by ext; simp] at h

theorem residue_law : ∀ᶠ n : ℕ in atTop, residueLaw n := by
  filter_upwards [eventually_scale] with n s
  intro d hd hd' G hG
  exact (empirical s hd hd' hG).trans
    ((mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 10) s.eps.le).trans s.ten_eps.1)

theorem independent (s : Scale n) (hU : Separate n U) (hu : ∀ t, ‖U t‖ ≤ 1) :
    decorrelated n U := by
  intro d hd hd' G hG
  have h := mixed s hd hd' hG hU
  have h' : ‖modMean d G*E n U - E n G*E n U‖ ≤ 2*eps n := by
    rw [← sub_mul,norm_mul,norm_sub_rev]
    exact (mul_le_of_le_one_right (norm_nonneg _) (E_bound n U hu)).trans (empirical s hd hd' hG)
  exact (by_two h h').trans ((show 2*eps n + 2*eps n ≤ 10*eps n by
    linarith only [s.eps]).trans s.ten_eps.2)

end IndependentPowerAudit.Model.Angle

end

end

/-! ## AngularPlane -/

section

/-! Separate control in the two real lattice variables. -/
open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Model.Angle
seal smooth eps slowScale

def axis (b : Bool) (p q : RealPair) := if b then outgoing p q else incoming p q

def variable₁ (b : Bool) (q : RealPair) : Lin where
  toFun p := axis b p q
  map_add' := by intro u v; cases b <;> ext <;> simp [axis,outgoing,incoming] <;> ring
  map_smul' := by intro a u; cases b <;> ext <;> simp [axis,outgoing,incoming] <;> ring

def variable₂ (b : Bool) (p : RealPair) : Lin where
  toFun q := axis b p q
  map_add' := by intro u v; cases b <;> ext <;> simp [axis,outgoing,incoming] <;> ring
  map_smul' := by intro a u; cases b <;> ext <;> simp [axis,outgoing,incoming] <;> ring

theorem axis_norm (b : Bool) (p q : RealPair) :
    ‖axis b p q‖ ≤ 2*‖p‖*‖q‖ := by
  have h (x y : ℝ) (hx : |x| ≤ ‖p‖) (hy : |y| ≤ ‖q‖) :
      |x*y| ≤ ‖p‖*‖q‖ := by rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) (norm_nonneg _)
  have h₁ := h _ _ (fst_le p) (fst_le q)
  have h₂ := h _ _ (snd_le p) (snd_le q)
  have h₃ := h _ _ (fst_le p) (snd_le q)
  have h₄ := h _ _ (snd_le p) (fst_le q)
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  cases b
  · exact ⟨(abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring)),
      (abs_sub _ _).trans ((add_le_add h₃ h₄).trans_eq (by ring))⟩
  · exact ⟨(abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring)),
      (abs_add_le _ _).trans ((add_le_add h₃ h₄).trans_eq (by ring))⟩

theorem stretch₁ (b : Bool) (u : Turn) {q : RealPair} {a : ℝ} (hq : ‖q‖ ≤ 4*a) :
    stretch (u.linear.comp (variable₁ b q)) (16*a) := by
  intro p
  have h := (turn_bound u _).trans
    (mul_le_mul_of_nonneg_left (axis_norm b p q) (by norm_num : (0:ℝ) ≤ 2))
  exact h.trans (by linarith only [mul_le_mul_of_nonneg_left hq (norm_nonneg p)])

theorem stretch₂ (b : Bool) (u : Turn) {p : RealPair} {a : ℝ} (hp : ‖p‖ ≤ 4*a) :
    stretch (u.linear.comp (variable₂ b p)) (16*a) := by
  intro q
  have h := (turn_bound u _).trans
    (mul_le_mul_of_nonneg_left (axis_norm b p q) (by norm_num : (0:ℝ) ≤ 2))
  exact h.trans (by linarith only [mul_le_mul_of_nonneg_right hp (norm_nonneg q)])

def scene (δ : ℝ) (A B : Atom) (u v : Turn) (b : Bool) (p q : RealPair) :=
  eval δ A B (u.linear (incoming p q)) (v.linear (axis b p q))

def observed (δ : ℝ) (A B : Atom) (u v : Turn) (b : Bool) : Test :=
  fun t => scene δ A B u v b (embed (t.k,t.j)) (embed (t.h,t.b))

variable {n : ℕ} {δ : ℝ} {A B : Atom}

set_option maxHeartbeats 550000 in
theorem scene₁ (s : Scale n) (ha : small n A) (hb : small n B)
    (hδ : |δ| ≤ slowScale n/(n:ℝ)^2)
    (u v : Turn) (b : Bool) {q : RealPair} (hq : ‖q‖ ≤ 4*radius n) :
    Tame (fun p => scene δ A B u v b p q) (2*K n) (smooth n) := by
  have hk := s.kpos
  have hr := s.radpos
  have hh : 16*radius n*(2*K n) ≤ 64*n := by
    linarith only [scale_product n s.pos,Nat.cast_nonneg (α:=ℝ) n]
  exact tame (X:=2*K n) (C:=16*radius n) (f:=u.linear.comp (variable₁ false q))
    (g:=v.linear.comp (variable₁ b q)) s ha hb hδ (by positivity) (by positivity)
    hh
    (stretch₁ false u hq) (stretch₁ b v hq)

set_option maxHeartbeats 550000 in
theorem scene₂ (s : Scale n) (ha : small n A) (hb : small n B)
    (hδ : |δ| ≤ slowScale n/(n:ℝ)^2)
    (u v : Turn) (b : Bool) {p : RealPair} (hp : ‖p‖ ≤ 4*K n) :
    Tame (scene δ A B u v b p) (2*radius n) (smooth n) := by
  have hk := s.kpos
  have hr := s.radpos
  have hh : 16*K n*(2*radius n) ≤ 64*n := by
    linarith only [scale_product n s.pos,Nat.cast_nonneg (α:=ℝ) n]
  exact tame (X:=2*radius n) (C:=16*K n) (f:=u.linear.comp (variable₂ false p))
    (g:=v.linear.comp (variable₂ b p)) s ha hb hδ (by positivity) (by positivity)
    hh
    (stretch₂ false u hp) (stretch₂ b v hp)

theorem lift_sup (s : Scale n) {w : Pair} (hw : w ∈ lifts n) :
    ‖embed w‖ ≤ 2*radius n :=
  sup_bound (mul_nonneg (by norm_num) s.radpos.le) (mem_filter.mp hw).2

theorem slope_sup (s : Scale n) {z : Pair} (hz : z ∈ slopes n) :
    ‖embed z‖ ≤ 2*K n :=
  sup_bound (mul_nonneg (by norm_num) s.kpos.le) (((in_shell s.lower).mp hz).2.2.le)

theorem observed_independent (s : Scale n) (ha : small n A) (hb : small n B)
    (hδ : |δ| ≤ slowScale n/(n:ℝ)^2)
    (u v : Turn) (b : Bool) : decorrelated n (observed δ A B u v b) := by
  apply independent s _ (fun _ => eval_le _ _ _ _ _)
  constructor
  · intro w hw
    have he : ‖embed w‖ ≤ 4*radius n := by linarith only [lift_sup s hw,s.radpos]
    exact ⟨_,scene₁ s ha hb hδ u v b he,fun _ _ => rfl⟩
  · intro z hz
    have he : ‖embed z‖ ≤ 4*K n := by linarith only [slope_sup s hz,s.kpos]
    exact ⟨_,scene₂ s ha hb hδ u v b he,fun _ _ => rfl⟩

end IndependentPowerAudit.Model.Angle

end

end

/-! ## AngularInvariance -/

section

open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Model.Angle
seal smooth eps slowScale
variable {n : ℕ} {δ : ℝ} {A B : Atom}

theorem raw_eq (δ : ℝ) (A B : Atom) : raw δ A B = observed δ A B ident ident true := by
  funext t
  obtain ⟨k,j,h,b⟩ := t
  change raw δ A B (label (k,j) (h,b)) =
    scene δ A B ident ident true (embed (k,j)) (embed (h,b))
  simp only [scene,axis,ite_true,turn_ident,incoming_label,outgoing_label]
  rfl

theorem observed_label (δ : ℝ) (A B : Atom) (u v : Turn) (b : Bool) (z w : Pair) :
    observed δ A B u v b (label z w) = scene δ A B u v b (embed z) (embed w) := rfl

theorem scene_rotated (δ : ℝ) (A B : Atom) (u v : Turn) (p q : RealPair) :
    scene δ A B (times u u) (times v v) true p q =
      scene δ A B ident ident true ((times v (inverse u)).linear p) ((times v u).linear q) := by
  simp only [scene,axis,ite_true,turn_ident,rotate_in,rotate_out]

set_option maxHeartbeats 800000 in
theorem invariant (s : Scale n) (ha : small n A) (hb : small n B)
    (hδ : |δ| ≤ slowScale n/(n:ℝ)^2) (u v : Turn) :
    ‖E n (observed δ A B (times u u) (times v v) true) - E n (raw δ A B)‖ ≤ 2*eps n := by
  let H := scene δ A B ident ident true
  let f := (times v (inverse u)).linear
  let g := (times v u).linear
  have h₁ (w) (hw : w ∈ lifts n) :
      ‖(∑ z ∈ slopes n, H (f (embed z)) (g (embed w))) -
        ∑ z ∈ slopes n, H (embed z) (g (embed w))‖ ≤ eps n*(slopes n).card := by
    have he : ‖g (embed w)‖ ≤ 4*radius n :=
      (turn_bound _ _).trans (by linarith only [lift_sup s hw])
    exact slope_rotation (F:=fun z => H z (g (embed w))) s (times v (inverse u)) (scene₁ s ha hb hδ ident ident true he)
  have h₂ (z) (hz : z ∈ slopes n) :
      ‖(∑ w ∈ lifts n, H (embed z) (g (embed w))) -
        ∑ w ∈ lifts n, H (embed z) (embed w)‖ ≤ eps n*(lifts n).card := by
    have he : ‖embed z‖ ≤ 4*K n := by linarith only [slope_sup s hz,s.kpos]
    exact lift_rotation (F:=H (embed z)) s (times v u) (scene₂ s ha hb hδ ident ident true he)
  have hs := sum_norm h₁
  have hl := sum_norm h₂
  rw [sum_sub_distrib,sum_comm,sum_comm (s:=lifts n)] at hs
  rw [sum_sub_distrib] at hl
  rw [raw_eq,E_product,E_product,← sub_div,norm_div,Complex.norm_natCast,
    div_le_iff₀ (sample_positive s.pos s.lower s.rpos.le s.divisors)]
  simp only [observed_label,scene_rotated]
  exact (by_two hs hl).trans_eq (by rw [sample,card_map,card_product,Nat.cast_mul]; ring)

end IndependentPowerAudit.Model.Angle

end

end

/-! ## AngularAverage -/

section

open Finset Classical
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model.Angle

def mean {m : ℕ} (f : Fin m → ℂ) := (∑ i, f i) / (m:ℂ)

variable {m k n : ℕ}

theorem mean_bound {f : Fin m → ℂ} {η : ℝ} (hm : 0 < m) (h : ∀ i, ‖f i‖ ≤ η) :
    ‖mean f‖ ≤ η := by
  rw [mean,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  apply (norm_sum_le _ _).trans
  apply le_trans (sum_le_sum fun i _ => h i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem mean_diff {f g : Fin m → ℂ} {η : ℝ} (hm : 0 < m)
    (h : ∀ i, ‖f i-g i‖ ≤ η) : ‖mean f-mean g‖ ≤ η := by
  simpa only [mean,sum_sub_distrib,sub_div] using
    mean_bound (f:=fun i => f i-g i) hm h

theorem mean_const (hm : 0 < m) (a : ℂ) : mean (fun _ : Fin m => a) = a := by
  rw [mean,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm,
    mul_div_cancel_right₀ _ (by exact_mod_cast hm.ne' : (m:ℂ) ≠ 0)]

theorem mean_comm (f : Fin m → Fin k → ℂ) :
    mean (fun i => mean (f i)) = mean (fun j => mean fun i => f i j) := by
  unfold mean
  rw [← sum_div,← sum_div,sum_comm,div_right_comm]

theorem mean_product (f : Fin m × Fin k → ℂ) :
    mean (fun p : Fin (m*k) => f (finProdFinEquiv.symm p)) =
      mean (fun i => mean (fun j => f (i,j))) := by
  unfold mean
  rw [Equiv.sum_comp finProdFinEquiv.symm f,Fintype.sum_prod_type,← sum_div,Nat.cast_mul]
  ring

theorem mean_range (f : ℕ → ℂ) (m : ℕ) :
    mean (fun i : Fin m => f i.val) = (∑ i ∈ range m, f i)/(m:ℂ) := by
  rw [mean,Fin.sum_univ_eq_sum_range]

theorem mean_E (n : ℕ) (F : Fin m → Test) :
    E n (fun s => mean (fun i => F i s)) = mean (fun i => E n (F i)) := by
  unfold mean E
  rw [← sum_div,← sum_div,sum_comm,div_right_comm]

theorem mean_sub (f g : Fin m → ℂ) :
    mean (fun i => f i-g i) = mean f-mean g := by rw [mean,mean,mean,sum_sub_distrib,sub_div]

theorem mean_mul (a : ℂ) (f : Fin m → ℂ) :
    mean (fun i => a*f i) = a*mean f := by rw [mean,mean,← mul_sum,mul_div_assoc]

theorem mean_mul' (a : ℂ) (f : Fin m → ℂ) :
    mean (fun i => f i*a) = mean f*a := by rw [mean,mean,← sum_mul,div_mul_eq_mul_div]

theorem mean_conj (f : Fin m → ℂ) :
    mean (fun i => conj (f i)) = conj (mean f) := by
  rw [mean,mean,map_div₀,map_sum,map_natCast]

end IndependentPowerAudit.Model.Angle

end

end

/-! ## AngularStable -/

section

/-! Finite angular averages. Stability is obtained separately for every
direction in a prescribed finite set by telescoping a finite orbit. -/
open Finset Classical
noncomputable section
namespace IndependentPowerAudit.Model.Angle
variable {m k : ℕ} {η : ℝ}

def orbit (u v : Turn) : ℕ → Turn
  | 0 => u
  | j+1 => times (orbit u v j) v

theorem orbit_comm (u v w : Turn) (j : ℕ) :
    orbit (times u w) v j = times (orbit u v j) w := by
  induction j with
  | zero => rfl
  | succ j ih => rw [orbit,orbit,ih,times_swap]

theorem telescope (u v : Turn) (F : Turn → ℂ) (hF : ∀ t, ‖F t‖ ≤ 1)
    (hk : 0 < k) (hη : 2 ≤ η*k) :
    ‖mean (fun j : Fin k => F (times (orbit u v j.val) v)) -
      mean (fun j : Fin k => F (orbit u v j.val))‖ ≤ η := by
  let f := fun i => F (orbit u v i)
  change ‖mean (fun j : Fin k => f (j.val+1)) - mean (fun j : Fin k => f j.val)‖ ≤ _
  rw [mean_range (fun j => f (j+1)) k,mean_range f k,← sub_div,
    ← sum_sub_distrib,sum_range_sub,norm_div,Complex.norm_natCast,
    div_le_iff₀ (by positivity)]
  exact (norm_sub_le _ _).trans ((add_le_add (hF _) (hF _)).trans (by norm_num; exact hη))

def atSlope (z : Pair) := direction (embed z)

def Stable (S : Finset Pair) (η : ℝ) (v : Fin m → Turn) :=
  ∀ z ∈ S, ∀ F : Turn → ℂ, (∀ t, ‖F t‖ ≤ 1) →
    ‖mean (fun i => F (times (v i) (atSlope z))) - mean (fun i => F (v i))‖ ≤ η

def extend (v : Fin m → Turn) (t : Turn) (k : ℕ) (p : Fin (m*k)) :=
  let q := finProdFinEquiv.symm p
  orbit (v q.1) t q.2.val

theorem extend_mean (v : Fin m → Turn) (t : Turn) (k : ℕ) (F : Turn → ℂ) :
    mean (fun i => F (extend v t k i)) =
      mean (fun i => mean (fun j : Fin k => F (orbit (v i) t j.val))) :=
  mean_product (fun p : Fin m × Fin k => F (orbit (v p.1) t p.2.val))

theorem extend_stable {S : Finset Pair} {v : Fin m → Turn} (hv : Stable S η v)
    (hm : 0 < m) (hk : 0 < k) (hη : 2 ≤ η*k) (z : Pair) :
    Stable (insert z S) η (extend v (atSlope z) k) := by
  intro p hp F hF
  rw [extend_mean _ _ _ (fun t => F (times t (atSlope p))),extend_mean]
  rcases mem_insert.mp hp with rfl|hp
  · exact mean_diff hm fun _ => telescope _ _ F hF hk hη
  · rw [mean_comm,mean_comm (m:=m)]
    apply mean_diff hk
    intro j
    simpa only [orbit_comm] using hv p hp (fun u => F (orbit u (atSlope z) j.val))
      (fun _ => hF _)

theorem exists_stable (S : Finset Pair) (hη : 0 < η) :
    ∃ m : ℕ, 0 < m ∧ ∃ v : Fin m → Turn, Stable S η v := by
  let k := ⌈2/η⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hk' : 2 ≤ η*k := by rw [mul_comm]; exact (div_le_iff₀ hη).mp (Nat.le_ceil _)
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,fun _ => ident,fun z hz => by simp at hz⟩
  | @insert z S _ ih =>
    obtain ⟨m,hm,v,hv⟩ := ih
    exact ⟨m*k,Nat.mul_pos hm hk,_,extend_stable hv hm hk hk' z⟩

end IndependentPowerAudit.Model.Angle

end

end

/-! ## AngularMixture -/

section

open Finset Classical
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Model.Angle
variable {m n : ℕ}

def squareTurns (hm : 0 < m) (v : Fin m → Turn) : Angles where
  count := m
  turn i := if hi : i < m then times (v ⟨i,hi⟩) (v ⟨i,hi⟩) else ident
  w _ := (m:ℝ)⁻¹
  nonneg := fun _ _ => by positivity
  total := by rw [sum_const,card_range,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

def atTurn (A : Atom) (s : Label) (u : Turn) :=
  let z := u.linear ((s.x:ℝ),(s.y:ℝ))
  A.eval z.1 z.2

theorem square_project (hm : 0 < m) (v : Fin m → Turn) (A : Atom) (s : Label) :
    (squareTurns hm v).project A s = mean (fun i => atTurn A s (times (v i) (v i))) := by
  let L := squareTurns hm v
  change (∑ i ∈ range m, (((m:ℝ)⁻¹:ℝ):ℂ)*atTurn A s (L.turn i)) = _
  rw [← mul_sum,← Fin.sum_univ_eq_sum_range,mean,Complex.ofReal_inv,Complex.ofReal_natCast,
    mul_comm,← div_eq_mul_inv]
  apply congrArg (fun z : ℂ => z / (m:ℂ))
  exact sum_congr rfl fun i _ => by simp only [L,squareTurns,dite_eq_left i.isLt]

theorem observed_same (δ : ℝ) (A B : Atom) (u v : Turn) (s : Label) :
    observed δ A B u v false s = phase (δ*radial s) * (atTurn A s u * conj (atTurn B s v)) := by
  obtain ⟨k,j,h,b⟩ := s
  change scene δ A B u v false (embed (k,j)) (embed (h,b)) = _
  simp only [scene,axis,Bool.false_eq_true,ite_false,incoming_label,eval,turn_sq]
  rfl

def blended (v : Fin m → Turn) (δ : ℝ) (A B : Atom) (b : Bool) : Test :=
  fun s => mean fun i => mean fun j =>
    observed δ A B (times (v i) (v i)) (times (v j) (v j)) b s

theorem blended_eq (hm : 0 < m) (v : Fin m → Turn) (δ : ℝ) (A B : Atom) :
    blended v δ A B false = Model.image (squareTurns hm v) δ A B := by
  funext s
  simp only [blended,observed_same,mean_mul,mean_conj,mean_mul',Model.image,shake,square_project]

theorem mean_independent (hm : 0 < m) {F : Fin m → Test}
    (h : ∀ i, decorrelated n (F i)) :
    decorrelated n (fun s => mean (fun i => F i s)) := by
  intro d hd hd' G hG
  have he : G*(fun s => mean (fun i => F i s)) = fun s => mean fun i => (G*F i) s := by
    funext s
    simp only [Pi.mul_apply,mean_mul]
  rw [he,mean_E _ (fun i => G*F i),mean_E,← mean_mul]
  exact mean_diff hm fun i => h i d hd hd' G hG

theorem blend_independent (s : Scale n) {A B : Atom} {δ : ℝ}
    (ha : small n A) (hb : small n B) (hδ : |δ| ≤ slowScale n/(n:ℝ)^2)
    (hm : 0 < m) (v : Fin m → Turn) (b : Bool) :
    decorrelated n (blended v δ A B b) := by
  let O := fun i j => observed δ A B (times (v i) (v i)) (times (v j) (v j)) b
  exact mean_independent hm (F:=fun i t => mean fun j => O i j t)
    (fun i => mean_independent hm (F:=O i)
      (fun j => observed_independent s ha hb hδ _ _ _))

theorem E_blended (v : Fin m → Turn) (δ : ℝ) (A B : Atom) (b : Bool) :
    E n (blended v δ A B b) = mean fun i => mean fun j =>
      E n (observed δ A B (times (v i) (v i)) (times (v j) (v j)) b) := by
  let O := fun i j => observed δ A B (times (v i) (v i)) (times (v j) (v j)) b
  unfold blended
  rw [mean_E _ (fun i t => mean fun j => O i j t)]
  exact congrArg mean (funext fun i => mean_E _ (O i))

end IndependentPowerAudit.Model.Angle

end

end

/-! ## Angular -/

section

/-! A single finite angular law for every slow pair of atoms. -/
open Finset Classical Filter
noncomputable section
namespace IndependentPowerAudit.Model.Angle
seal smooth eps slowScale
variable {m n : ℕ} {δ : ℝ} {A B : Atom}

theorem atSlope_forward (s : Scale n) {z : Pair} (hz : z ∈ slopes n) (w : Pair) (u : Turn) :
    (times (times u (atSlope z)) (times u (atSlope z))).linear
      (incoming (embed z) (embed w)) =
    (times u u).linear (outgoing (embed z) (embed w)) := by
  have h : 0 < sqNorm (embed z) := (pow_pos s.kpos 2).trans_le ((in_shell s.lower).mp hz).2.1
  unfold atSlope
  rw [mul_square,turn_times,direction_change h]

theorem pointwise (s : Scale n) {v : Fin m → Turn} (hm : 0 < m)
    (hv : Stable (slopes n) (eps n) v) (δ : ℝ) (A B : Atom)
    {z : Pair} (hz : z ∈ slopes n) (w : Pair) :
    ‖blended v δ A B true (label z w) - blended v δ A B false (label z w)‖ ≤ eps n := by
  unfold blended
  apply mean_diff hm
  intro i
  let p := incoming (embed z) (embed w)
  let q := outgoing (embed z) (embed w)
  let a := (times (v i) (v i)).linear p
  let F := fun u => eval δ A B a ((times u u).linear p)
  have h := hv z hz F (fun _ => eval_le _ _ _ _ _)
  have he (j : Fin m) : F (times (v j) (atSlope z)) =
      eval δ A B a ((times (v j) (v j)).linear q) :=
    congrArg (eval δ A B a) (atSlope_forward s hz w (v j))
  simp_rw [he] at h
  exact h

theorem exchange (s : Scale n) {v : Fin m → Turn} (hm : 0 < m)
    (hv : Stable (slopes n) (eps n) v) (δ : ℝ) (A B : Atom) :
    ‖E n (blended v δ A B true) - E n (blended v δ A B false)‖ ≤ eps n := by
  rw [E_product,E_product,← sub_div,norm_div,Complex.norm_natCast,
    div_le_iff₀ (sample_positive s.pos s.lower s.rpos.le s.divisors)]
  simp only [← sum_sub_distrib]
  have h := sum_norm (I:=slopes n) (fun z hz => sum_norm (I:=lifts n)
    (fun w _ => pointwise s hm hv δ A B hz w))
  exact h.trans_eq (by rw [sample,card_map,card_product,Nat.cast_mul]; ring)

theorem blended_comparison (s : Scale n) (ha : small n A) (hb : small n B)
    (hδ : |δ| ≤ slowScale n/(n:ℝ)^2) (hm : 0 < m) (v : Fin m → Turn) :
    ‖E n (raw δ A B) - E n (blended v δ A B true)‖ ≤ 2*eps n := by
  rw [norm_sub_rev,E_blended]
  let R := E n (raw δ A B)
  let H := fun i j => E n (observed δ A B (times (v i) (v i)) (times (v j) (v j)) true)
  have h (i : Fin m) : ‖mean (H i)-R‖ ≤ 2*eps n := by
    rw [← mean_const hm R]
    exact mean_diff hm fun j => invariant s ha hb hδ (v i) (v j)
  have h' := mean_diff (f:=fun i => mean (H i)) (g:=fun _ => R) hm h
  rw [mean_const hm] at h'
  exact h'

theorem construct (s : Scale n) : ∃ L : Angles, Angular n L := by
  obtain ⟨m,hm,v,hv⟩ := exists_stable (slopes n) s.eps
  refine ⟨squareTurns hm v,?_⟩
  intro A B ha hb δ hδ
  have hδ : |δ| ≤ slowScale n/(n:ℝ)^2 := by unfold slowScale; exact hδ
  rw [← blended_eq]
  refine ⟨?_,?_,blend_independent s ha hb hδ hm v false⟩
  · exact (by_two (blended_comparison s ha hb hδ hm v) (exchange s hm hv δ A B)).trans
      ((show 2*eps n+eps n ≤ 10*eps n by linarith only [s.eps]).trans s.ten_eps.2)
  · rw [raw_eq]
    exact observed_independent s ha hb hδ ident ident true

theorem angular : ∀ᶠ n : ℕ in atTop, ∃ L : Angles, Angular n L :=
  eventually_scale.mono (fun _ s => construct s)

end IndependentPowerAudit.Model.Angle

end

end
