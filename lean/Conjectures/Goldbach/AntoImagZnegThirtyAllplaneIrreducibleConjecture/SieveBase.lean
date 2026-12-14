import Mathlib
import Conjectures.Goldbach.AntoImagZnegThirtyAllplaneIrreducibleConjecture.OneMass
import Conjectures.Goldbach.AntoImagZnegThirtyAllplaneIrreducibleConjecture.LinearPrices
import Conjectures.Goldbach.AntoImagZnegThirtyAllplaneIrreducibleConjecture.Smoothing
import Conjectures.Goldbach.AntoImagZnegThirtyAllplaneIrreducibleConjecture.Core

-- Adapted from littlett0704, AgfImagZnegTwentyoneIrreducibleAllplaneConjecture, 03cd43662, and andrewli06, ed5f9ad1f (Apache-2.0).

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, SieveBase.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

namespace Sieve

open Mine41 Real Residues

variable {f : Idl → ℝ} {k : ℕ} {B M L : ℝ} {s d : Finset Idl}

variable {P : ℕ → ℕ} {σ b c t y r : ℝ} {a : Weight R} {m : Idl → R → Prop}


structure Base (B : ℝ) : Prop where
  big : 100000 ≤ B
  bridge : Bridge.Base B
  step : ∀ M L, 5/6*L ≤ M → M ≤ L → factor B M ≤ 3/2*factor B L
  joint : Covers g (-1) (792/100) (22/1000) B
  single : Covers invN 1 (792/100) (4/10000) B
  switched : Covers freq 1 (393/100) (35/1000) B

theorem base : ∀ᶠ B in atTop, Base B := by
  filter_upwards [eventually_ge_atTop (100000:ℝ),Bridge.base,step_threshold,
    joint_range,(single_range _ half_dim).2,(single_range _ switched_dim).1]
    with B h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

theorem Base.low (h : Base B) : 2 ≤ B := by linarith [h.big]

theorem Base.factor (h : Base B) (hL : 1 ≤ L) : (Irred30.factor B L)⁻¹ ≤ L^4 := by
  suffices ∀ N : ℕ, ∀ M : ℝ, M ≤ N → 1 ≤ M → (Irred30.factor B M)⁻¹ ≤ M^4 from
    this ⌈L⌉₊ L (Nat.le_ceil _) hL
  intro N
  induction N with
  | zero => intro M hm hm';push_cast at hm;linarith
  | succ N ih =>
    intro M hm hm'
    by_cases hx : M ≤ B
    · rw [factor_empty hx,inv_one]
      exact one_le_pow₀ hm'
    have hh : 6 ≤ M := by linarith [h.big]
    have he := ih (5/6*M) (by push_cast at hm;linarith) (by linarith)
    have hu := h.step (5/6*M) M le_rfl (by linarith)
    have hv := factor_pos h.low M
    have ht := factor_pos h.low (5/6*M)
    have hi : (Irred30.factor B M)⁻¹ ≤ 3/2 * (Irred30.factor B (5/6*M))⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ ht,inv_mul_le_iff₀ hv]
      linarith
    exact hi.trans ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3/2)).trans
      (by nlinarith [show 0 ≤ M^4 by positivity]))

theorem Base.inv (h : Base B) (hf : Dimension f k) (hL : 1 ≤ L) :
    (V f (band B L))⁻¹ ≤ L^4 :=
  (inv_anti₀ (factor_pos h.low L) (hf.compare h.low L)).trans (h.factor hL)

theorem Base.pay (h : Base B) (hf : Dimension f k) (hL : 1 ≤ L)
    {w : ℝ} (hw : 0 ≤ w) (n : ℕ) :
    w * loss L (n+48) * (V f (band B L))⁻¹^12 ≤ w * loss L n := by
  have hv := (hf.regular h.low L).V_pos
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (h.inv hf hL) 12)
    (mul_nonneg hw (loss_pos _ _).le))
  rw [mul_assoc,mul_comm (loss _ _),← pow_mul]
  exact le_of_eq (congrArg (w * ·) (loss_mul (zero_lt_one.trans_le hL) 48 n))

theorem Base.small (h : Base B) (hf : Dimension f k) (hL : 10000 ≤ L) :
    loss L 5 ≤ V f (band B L)/10000 := by
  have hp : 0 < L := by linarith
  have hv := (hf.regular h.low L).V_pos
  apply (mul_le_mul_iff_left₀ (inv_pos.mpr hv)).mp
  rw [div_mul_eq_mul_div,mul_inv_cancel₀ hv.ne']
  refine (mul_le_mul_of_nonneg_left (h.inv hf (by linarith)) (loss_pos ..).le).trans ?_
  rw [mul_comm,loss_mul hp 4 1,loss,Nat.cast_one,neg_one_mul,exp_neg,exp_log hp,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hL

theorem screened_count (x : Finset R) (m : Idl → R → Prop) (s : Finset Idl) :
    screened (Weight.counting x) m s = survivors x m s := by
  simp only [screened,Weight.count,bit,sum_boole,survivors]

theorem lattice_ok (h : Base B) (hf : Dimension f k) (hL : 10000 ≤ L)
    {x : Finset R} (hy : 0 ≤ y)
    (hl : Level x m ell f (band B L) y (loss L 53) (792/100*L))
    (hc : Covers f σ (792/100) b B) :
    σ * (survivors x m (band B L) - y * V f (band B L)) ≤ y * V f (band B L) * (b+1/10000) := by
  have hr := hc (M:=L) (by linarith) Subset.rfl hy le_rfl (Weight.counting x) m
  rw [Control,screened_count] at hr
  have hb := cap_count (hf.regular h.low L) hl (mul_nonneg (loss_pos ..).le hy)
  rw [mul_comm (loss ..)] at hb
  have he := hb.trans (h.pay hf (by linarith) hy 5)
  linarith [he.trans (mul_le_mul_of_nonneg_left (h.small hf hL) hy)]

end Sieve
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Paid.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Sieve Mine41 Real Residues

def meetZ (z : R) (p : Idl) (a : R) := red p a = red p z
def divides (p : Idl) (a : R) := red p a = 0

theorem safe_meetZ (s : Finset Idl) (z a : R) :
    safe (meetZ z) s a ↔ Avoid s (prin (z-a)) := by
  simp only [safe,meetZ,Avoid,← red_iff_dvd,map_sub,sub_eq_zero]
  exact forall_congr' fun _ => forall_congr' fun _ => not_congr eq_comm

namespace Channel

variable {F D : Idl} {r z : R} {B L n m : ℝ} {T : Finset Idl} {U : Finset (Finset Idl)}

theorem center_sum (a : Weight R) (z : R) (s : Finset Idl) (t : ℝ) :
    bill (err a (center (meetZ z) freq) (fun _ => 0) (a (fun _ => 1))) 16 ell s t ≤
      ∑ q ∈ (cut ell s t).filter Finset.Nonempty, toll q * |a (Residues.test q z)| := by
  unfold bill
  rw [sum_filter]
  refine sum_le_sum fun q hq => ?_
  by_cases h : q.Nonempty
  · have he : coeff (fun _ : Idl => (0:ℝ)) q = 0 := prod_eq_zero h.choose_spec (by rfl)
    have hm : moment a (center (meetZ z) freq) q = a (Residues.test q z) := by
      refine a.congr fun x => prod_congr rfl fun p _ => ?_
      simp only [center,hit,meetZ,bit]
      by_cases hp : red p x = red p z <;> simp [hp]
    rw [ite_eq_left h,err,he,mul_zero,sub_zero,hm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by norm_num) _)
      (abs_nonneg _)
  rw [not_nonempty_iff_eq_empty.mp h]
  simp [err,moment,coeff]

theorem paid (h : Channel F D r) (ha : Ready F D L) (hb : B ≤ L) (hB : Sieve.Base B)
    (hc : Below B (F*D)) (hz : Good (band B L) z)
    (hj : ∀ j ∈ T, Rough L j) (ht : ∀ j ∈ T, mass j ≤ exp n)
    (hm : L ≤ m) (hm' : m ≤ 10*L) (hn : L ≤ n) (hx : 790/100*L ≤ m+n) :
    let a := law F D r T L m
    a (fun x => bit (safe (meetZ z) (band B L) x)) ≤
      a (fun _ => 1) * V freq (band B L) * (1035/1000) + exp m * exp n * loss L 1750 := by
  let a := law F D r T L m
  let y := a (fun _ => 1)
  have hy : 0 ≤ y := a.nonneg _ fun _ => zero_le_one
  have hl : 1 ≤ L := by linarith [hB.big]
  have hu := hB.switched (M:=L) (by linarith) Subset.rfl hy le_rfl a (meetZ z)
  let U := (cut ell (band B L) (393/100*L)).filter Finset.Nonempty
  have hsub (s) (hs : s ∈ U) := (mem_cut.mp (mem_filter.mp hs).1).1
  have hh (s) (hs : s ∈ U) : ell (md s) ≤ 393/100*L := by
    rw [md_log ((primes_band B L).sub (hsub s hs))]
    exact (mem_cut.mp (mem_filter.mp hs).1).2
  have he := switched h ha hb hB.bridge hc hz hj ht hm hm' hn hx hsub
    (fun _ hs => (mem_filter.mp hs).2) hh
  have hc' := (center_sum a z (band B L) (393/100*L)).trans he
  have hv := switched_dim.regular hB.low L
  have hc₁ := (cap_center (a:=a) (m:=meetZ z) (y:=y) (t:=393/100*L) hv (weights_nn B L)).trans
    (mul_le_mul_of_nonneg_right hc' (by positivity))
  have hc₂ := hc₁.trans (hB.pay switched_dim hl (by positivity) 1750)
  rw [Control,screened] at hu
  change a _ ≤ y * _ * _ + _
  linarith
end Channel

end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Circles.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Mine41 Real Residues

variable {I J p H : Idl} {B L X : ℝ} {a b z r : R} {s : Finset Idl}


def disk (X : ℝ) := insert (0 : R) ((ball X).biUnion gens)

theorem mem_disk (h : 0 ≤ X) : a ∈ disk X ↔ mass (prin a) ≤ X := by
  rw [disk,mem_insert,mem_biUnion]
  constructor
  · rintro (rfl|⟨i,hi,he⟩)
    · rw [prin_zero,mass,map_zero,Nat.cast_zero]
      exact h
    rw [mem_gens.mp he]
    exact (mem_ball h |>.mp hi).2
  intro hu
  by_cases ha : a = 0
  · exact Or.inl ha
  exact Or.inr ⟨prin a,(mem_ball h).mpr ⟨prin_nz ha,hu⟩,mem_gens.mpr rfl⟩

theorem zero_disk (X : ℝ) : 0 ∈ disk X := mem_insert_self ..

def radius (L : ℝ) := exp (794/100*L)
def middle (L : ℝ) := 10001/10000 * radius L
def outer (L : ℝ) := 10002/10000 * radius L
def extent (L : ℝ) := 10003/10000 * radius L

theorem radius_pos (L : ℝ) : 0 < radius L := exp_pos _
theorem middle_pos (L : ℝ) : 0 < middle L := mul_pos (by norm_num) (radius_pos _)
theorem outer_pos (L : ℝ) : 0 < outer L := mul_pos (by norm_num) (radius_pos _)
theorem extent_pos (L : ℝ) : 0 < extent L := mul_pos (by norm_num) (radius_pos _)

def widthN (L : ℝ) := ⌊exp (3967/1000*L)⌋₊
def square (L : ℝ) := box 0 (widthN L)
def tile (L : ℝ) (x : R) := (square L).image (x+·)

theorem width_bounds (h : 10000 ≤ L) : 1 ≤ widthN L ∧
    exp (3967/1000*L) ≤ 2 * (widthN L:ℝ) ∧ (widthN L:ℝ) ≤ exp (3967/1000*L) := by
  have he : 2 ≤ exp (3967/1000*L) := by linarith [add_one_le_exp (3967/1000*L)]
  have hl : exp (3967/1000*L) < widthN L + 1 := Nat.lt_floor_add_one _
  refine ⟨Nat.le_floor (by norm_num;linarith),by linarith,Nat.floor_le (exp_pos _).le⟩

theorem shift_bound (a b : R) :
    mass (prin (a+b)) ≤ 40001/40000 * mass (prin a) + 40001 * mass (prin b) := by
  simp only [mass,norm_cast,Zsqrtd.re_add,Zsqrtd.im_add,Int.cast_add]
  linarith [sq_nonneg ((a.re:ℝ)-40000*b.re),sq_nonneg ((a.im:ℝ)-40000*b.im)]

def ShortShift (L : ℝ) (u : R) := 10^9 * mass (prin u) ≤ radius L

theorem tiny_shifts (hL : 100000 ≤ L) (hu : a ∈ square L) : ShortShift L a := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_box.mp hu
  simp only [zero_add] at h₂ h₄
  have hh : mass (prin a) ≤ 31 * (widthN L:ℝ)^2 := by
    rw [mass,norm_cast]
    have h₅ : (a.re:ℝ)^2 ≤ (widthN L:ℝ)^2 :=
      pow_le_pow_left₀ (by exact_mod_cast h₁) (by exact_mod_cast h₂.le) _
    have h₆ : (a.im:ℝ)^2 ≤ (widthN L:ℝ)^2 :=
      pow_le_pow_left₀ (by exact_mod_cast h₃) (by exact_mod_cast h₄.le) _
    linarith
  have h₇ := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (widthN L))
    (width_bounds (by linarith : 10000 ≤ L)).2.2 2
  have h₈ : (10:ℝ)^9 * 31 ≤ exp (6/1000*L) := by
    have he : (2:ℝ)^40 ≤ exp 1 ^ 40 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    rw [← exp_nat_mul] at he
    apply le_trans _ (exp_le_exp.mpr (show (40:ℕ)*(1:ℝ) ≤ 6/1000*L by norm_num;linarith))
    linarith
  have he := mul_le_mul h₈ h₇ (by positivity) (exp_pos _).le
  rw [sq (exp _),← exp_add,← exp_add,show 6/1000*L+(3967/1000*L+3967/1000*L) =
      794/100*L by ring] at he
  unfold ShortShift radius
  linarith

theorem tiny_fixed (z : R) : ∀ᶠ L in atTop, ShortShift L z := by
  exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop
    (by norm_num : (0:ℝ) < 794/100))).eventually (eventually_ge_atTop _)

theorem inner_shift (ha : a ∈ disk (radius L)) (hb : ShortShift L b) :
    a-b ∈ disk (middle L) := by
  rw [mem_disk (middle_pos L).le,sub_eq_add_neg]
  have he := shift_bound a (-b)
  rw [prin_neg] at he
  unfold middle
  unfold ShortShift at hb
  linarith [(mem_disk (radius_pos L).le).mp ha,radius_pos L]

theorem outer_shift (ha : a ∈ disk (middle L)) (hb : ShortShift L b) :
    a+b ∈ disk (outer L) := by
  rw [mem_disk (middle_pos L).le] at ha
  rw [mem_disk (outer_pos L).le]
  unfold ShortShift at hb
  unfold middle at ha
  unfold outer
  linarith [shift_bound a b,radius_pos L]

theorem swap_shift (ha : a ∈ disk (outer L)) (hz : ShortShift L z) :
    z-a ∈ disk (extent L) := by
  rw [mem_disk (outer_pos L).le] at ha
  rw [mem_disk (extent_pos L).le,sub_eq_neg_add]
  have he := shift_bound (-a) z
  rw [prin_neg] at he
  unfold ShortShift at hz
  unfold outer at ha
  unfold extent
  linarith [radius_pos L]

theorem outer_subset (L : ℝ) : disk (outer L) ⊆ disk (extent L) :=
  fun _ ha => (mem_disk (extent_pos L).le).mpr (((mem_disk (outer_pos L).le).mp ha).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (radius_pos L).le))

end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Buckets.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Mine41 Real Residues

variable {I J p H : Idl} {B L X : ℝ} {a b z r : R} {s : Finset Idl}


namespace Sums

variable {i j n : ℕ}

def bucket (L : ℝ) (p : Idl) := ⌈100 * ell p / L⌉₊ - 1
def stock (L : ℝ) := band L (7*L)
def shelf (L : ℝ) (j : ℕ) := (stock L).filter (fun p => bucket L p = j)
def idxSet (L : ℝ) (n : ℕ) := (stock L).powerset.filter fun q => idx (bucket L) q = n
def capital (L : ℝ) (n : ℕ) := ∑ q ∈ idxSet L n, invN (md q)
def supply (L : ℝ) := (stock L).powerset.filter fun q => idx (bucket L) q ≤ 694

theorem mem_index : s ∈ idxSet L n ↔ s ⊆ stock L ∧ idx (bucket L) s = n := by
  rw [idxSet,mem_filter,mem_powerset]

theorem mem_supply : s ∈ supply L ↔ s ⊆ stock L ∧ idx (bucket L) s ≤ 694 := by
  rw [supply,mem_filter,mem_powerset]

theorem bucket_eq (hl : 0 < L) (hp : L < ell p) (j : ℕ) :
    bucket L p = j ↔ (j:ℝ)/100 * L < ell p ∧ ell p ≤ ((j:ℝ)+1)/100 * L := by
  have hx := Nat.ceil_pos.mpr (show 0 < 100*ell p / L by
    have := hl.trans hp;positivity)
  have he : bucket L p = j ↔ j < ⌈100*ell p / L⌉₊ ∧ ⌈100*ell p/L⌉₊ ≤ j+1 := by
    unfold bucket
    omega
  rw [he,Nat.lt_ceil,Nat.ceil_le,Nat.cast_add,Nat.cast_one,lt_div_iff₀ hl,div_le_iff₀ hl]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem bucket_min (hl : 0 < L) (hp : p ∈ stock L) : 100 ≤ bucket L p := by
  have hh : 100 < ⌈100*ell p / L⌉₊ := by
    rw [Nat.lt_ceil,lt_div_iff₀ hl]
    push_cast
    linarith [(mem_band.mp hp).2.1]
  unfold bucket
  omega

theorem shelf_eq (hl : 0 < L) (hj : j ∈ Icc 100 694) :
    shelf L j = band ((j:ℝ)/100*L) (((j:ℝ)+1)/100*L) := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  have hh : 100 ≤ (j:ℝ) := by exact_mod_cast h₁
  have hh' : (j:ℝ) ≤ 694 := by exact_mod_cast h₂
  ext p
  rw [shelf,mem_filter,stock,mem_band,mem_band]
  constructor
  · rintro ⟨⟨hp,he,_⟩,h⟩
    exact ⟨hp,(bucket_eq hl he j).mp h⟩
  rintro ⟨hp,h₃,h₄⟩
  have he : L < ell p := by nlinarith
  exact ⟨⟨hp,he,by nlinarith⟩,(bucket_eq hl he j).mpr ⟨h₃,h₄⟩⟩

theorem band_cost (hj : j ∈ Icc 100 694) :
    ∀ᶠ L in atTop, (j:ℝ)*(∑ p ∈ shelf L j, invN p) ≤ 1 := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j from
    lt_of_lt_of_le (by decide) (mem_Icc.mp hj).1)
  have h := (prime_band (a:=(j:ℝ)/100) (b:=((j:ℝ)+1)/100) (by positivity)
    (by linarith)).const_mul (j:ℝ)
  rw [div_div_div_cancel_right₀ (by norm_num : (100:ℝ) ≠ 0)] at h
  have he : ((j:ℝ)+1)/j ≠ 1 := ne_of_gt ((one_lt_div hj').mpr (by linarith))
  have ht := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (by positivity) he) hj'
  rw [mul_sub,mul_div_cancel₀ _ hj'.ne'] at ht
  filter_upwards [eventually_gt_atTop (0:ℝ),h.eventually_lt_const
    (show _ < (1:ℝ) from ht.trans_eq (by ring))] with L hl hu
  rw [shelf_eq hl hj]
  exact hu.le

theorem band_floor (hj : j ∈ Icc 100 694) (C : Cl) :
    ∀ᶠ L in atTop, density * (1/((j:ℝ)+1)) ≤
      ∑ p ∈ shelf L j with cl p = C, invN p := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j from
    lt_of_lt_of_le (by decide) (mem_Icc.mp hj).1)
  have h := class_band C (a:=(j:ℝ)/100) (b:=((j:ℝ)+1)/100) (by positivity)
    (by linarith)
  rw [div_div_div_cancel_right₀ (by norm_num : (100:ℝ) ≠ 0)] at h
  have he : (j:ℝ)/(j+1) ≠ 1 := ne_of_lt ((div_lt_one (by positivity)).mpr (by linarith))
  have ht := log_lt_sub_one_of_pos (by positivity) he
  rw [← inv_div,log_inv] at ht
  have hn : 1/((j:ℝ)+1) < log (((j:ℝ)+1)/j) := by
    have h₁ : 1/((j:ℝ)+1) = 1-(((j:ℝ)+1)/j)⁻¹ := by field_simp;ring
    linarith
  filter_upwards [eventually_gt_atTop (0:ℝ),h.eventually_const_lt
    (mul_lt_mul_of_pos_left hn density_pos)] with L hl hu
  rw [shelf_eq hl hj]
  exact hu.le

structure Sound (L : ℝ) : Prop where
  pos : 0 < L
  cost : ∀ j ∈ Icc (100:ℕ) 694, (j:ℝ)*(∑ p ∈ shelf L j, invN p) ≤ 1
  floor : ∀ j ∈ Icc (100:ℕ) 694, ∀ C : Cl, density * (1/((j:ℝ)+1)) ≤
    ∑ p ∈ shelf L j with cl p = C, invN p

theorem sound : ∀ᶠ L in atTop, Sound L := by
  filter_upwards [eventually_gt_atTop (0:ℝ),(eventually_all_finset _).mpr
    (fun _ hj => band_cost hj),(eventually_all_finset _).mpr
    (fun _ hj => eventually_all.mpr (band_floor hj))] with L h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

end Sums

def lot (L : ℝ) := (Sums.supply L).image md

end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Removal.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Mine41 Real Residues

variable {I J p H : Idl} {B L X : ℝ} {a b z r : R} {s : Finset Idl}


namespace Sums

variable {i j n : ℕ}


theorem cap_nonneg (L : ℝ) (n : ℕ) : 0 ≤ capital L n :=
  sum_nonneg fun _ _ => invN_nonneg _

theorem respects (hs : s ∈ idxSet L n) (hp : p ∈ s) : bucket L p ≤ n := by
  rw [← (mem_index.mp hs).2]
  exact single_le_sum (fun _ _ => Nat.zero_le _) hp

theorem cap_remove (p : Idl) (L : ℝ) (n : ℕ) :
    (∑ q ∈ idxSet L n with p ∈ q, invN (md q)) ≤ invN p * capital L (n-bucket L p) := by
  rw [capital,mul_sum]
  apply sum_le_sum_of_injOn (fun q => erase q p)
  · intro q hq r hr h
    simpa only [insert_erase (mem_filter.mp hq).2,insert_erase (mem_filter.mp hr).2]
      using congrArg (insert p) h
  · intro q hq
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
    obtain ⟨hr,hp⟩ := mem_filter.mp hr
    obtain ⟨h₁,h₂⟩ := mem_index.mp hr
    apply mem_index.mpr
    refine ⟨(erase_subset ..).trans h₁,?_⟩
    have he : idx (bucket L) (r.erase p) + bucket L p = n := (sum_erase_add _ _ hp).trans h₂
    omega
  · intro q hq
    rw [← invN_mul,md,md,mul_prod_erase q (fun x => x) (mem_filter.mp hq).2]
  exact fun _ _ _ => mul_nonneg (invN_nonneg _) (invN_nonneg _)

theorem cap_decompose (hL : 0 < L) (n : ℕ) :
    (n:ℝ) * capital L n = ∑ j ∈ Icc 100 n, ∑ p ∈ shelf L j,
      (bucket L p:ℝ) * ∑ q ∈ idxSet L n with p ∈ q, invN (md q) := by
  unfold shelf capital
  rw [sum_fibers,mul_sum]
  conv_rhs =>
    arg 2;ext p
    rw [sum_filter,mul_sum]
  rw [sum_comm (s:=filter _ (stock L))]
  refine sum_congr rfl fun q hq => ?_
  have hs : (filter (fun p => bucket L p ∈ Icc 100 n) (stock L)).filter (· ∈ q) = q := by
    ext p
    rw [mem_filter,mem_filter]
    refine ⟨And.right,fun hp => ?_⟩
    have he := (mem_index.mp hq).1 hp
    exact ⟨⟨he,mem_Icc.mpr ⟨bucket_min hL he,respects hq hp⟩⟩,hp⟩
  conv_rhs => simp only [mul_ite_zero,← sum_filter]
  rw [hs,← sum_mul,← Nat.cast_sum]
  rw [← (mem_index.mp hq).2]
  rfl

theorem Sound.recur (h : Sound L) (hn : n ≤ 694) :
    (n:ℝ)*capital L n ≤ ∑ j ∈ Icc 100 n, capital L (n-j) := by
  rw [cap_decompose h.pos]
  refine sum_le_sum fun j hj => ?_
  have he := h.cost j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans hn⟩)
  apply le_trans _ (mul_le_of_le_one_left (cap_nonneg L (n-j)) he)
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro p hp
  have hh := cap_remove p L n
  rw [(mem_filter.mp hp).2] at hh ⊢
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)

theorem zero_cap (hL : 0 < L) : capital L 0 = 1 := by
  have he : idxSet L 0 = {∅} := by
    ext q
    rw [mem_singleton]
    refine ⟨fun hq => ?_,by rintro rfl;rw [mem_index];simp [idx]⟩
    by_contra hn
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hn
    have hl := bucket_min hL ((mem_index.mp hq).1 hp)
    have hu := respects hq hp
    omega
  rw [capital,he,sum_singleton,md,prod_empty,invN_one]

theorem reverse_sum (j : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ Icc 100 j, f (j-r)) = ∑ t ∈ range (j+1-100), f t := by
  apply sum_bij' (fun i _ => j-i) (fun i _ => j-i)
  · intro i hi;rw [mem_Icc] at hi;rw [mem_range];omega
  · intro i hi;rw [mem_range] at hi;rw [mem_Icc];omega
  · intro i hi;rw [mem_Icc] at hi;omega
  · intro i hi;rw [mem_range] at hi;omega
  intro i hi
  rfl

end Sums
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Ledger.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30.Sums

open SieveCertificate Mine41 Real
def aTabBlock (n : ℕ) : ℕ :=
  bif Nat.blt n 384 then
    bif Nat.blt n 128 then
      0x2e325a88e2de6aa4b62d9a5f0b62d4d7648c2cffed73e2cb1c1ed02c62f103b2c1377f652bc353f172b72820f42b20ff56e2acec8bbd2a7bdb1d32a283345029d3cde78297ea7a252928bcfba28d20a617287a8c28728223e8b627c91da9e276f258772714520a726b89efb0265c0801d25fe88a6d25a01c5002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be4002540be400000000000
    else
      bif Nat.blt n 256 then
        0x4a56082ed4a1ff6d0149e9ed65149b3ec674497df452f494805a74491220e6548dc4695748a6773cf4870b3687483afba6e4805508aa47cfb2a98479a229ce4764a101d472f2e79446f9cba7f46c47936a468f37d23465a082bb4624eaf8845efe0f2845baead824586096c745513d777451c87c6044e7e92a444b3627b7447ef4964444aa05d0441666b7a43e24894243ae46e67437a62a8c43469cdbc4312f686c42df70b7e42ac0c8444278cb0844245ad67d4212b4ce841dfe26fd41ad37878417ab559b41485d3344116306a240e4305d640b25e75c4080bc25e404f4aeaa401e0c4b53fed01da53fbc2d3523f8b9004f3f5b2bff03f2b02e503efb168573ecaec2fc3e9a8342e3e69db1b53e38f31313e07ca8193dd660bb93da4b51333d72c6d7e3d40955633d0e1fd7e3cdb65a3c3ca865fdc3c752026b3c41935c43c0dbed913bd9a1d483ba53b8293b708b13e3b3b8fb5a3b06489183ad0b4cd83a9ad38c03a64a3eba3a2e2507039f755f4f39c035c823988c38f33950fe5463918e51dc38e076ece38a7b2bec386e978bc38352447837fb57e0b37c1314113786af4d3374bd0e47371094e0d36d4fa16d3698ff553365ca364f361fe509335e2c2fee35a53bfcc35674eb333528f9cbd34ea3be9b34ab13a8d346b7f9e2342b7e57433eb0e5a433aa2e2593368dc2fa332716e6c32e4dcb0f32a22beb9325f02eb1321b5ffaf31d7415d33192a54a4314d89f0b3107ed74e30c1cdf0a307b2972f3033fdffd2fec498fb2fa40a0f32f5b3d5ed2f11e15282ec7f3b142e7d7234c
      else
        0x6552204ed651c5473664e688f4164b0bdd29647af3107644528af0640f5eaf663d99512a63a3cbd9a636e0304f63383a9516302728a462ccaae486296e3a3b62611cc77622b564f261f59039e61bfca86a618a05340615440406611e7ba9f60e8b76e860b2f38bb607d2ffec60476cc4a6011a9da05fdbe73b35fa624e435f7062d0a5f3aa0fbe5f04df60d5ecf1df9f5e995cc175e639bb115e2ddac235df819eda5dc2592be5d8c9874f5d56d7c055d21170505ceb563995cb5955405c7fd449c5c4a130fc5c14519a55bde8fdd35ba8cdcb85b730b57d5b3d4873f5b07851115ad1c11fb5a9bfc8f95a66374fd5a30714ea59faaa79959c4e2bd5598f1a05b5959503dc5923854f958edb924558b7eba4458821cb69584c4c41958167a2a757e0a655557aad0a535774f8fbf573f1f3a45709433f956d364ea1569d8416b5667a0a0e5631ba62d55fbd135355c5e4ef4558ff566a555a026f655240bdc054ee117d354b81321f548210978544c09a925415fe20253dfedc3f53a9d859d5373bda4f533d9dd195307790d052d14f858529b216a75264eeec2522eb83c251f87d8cf51c23f125518bfd0125155b78f7511f6ef4850e92368d50b2d5263507c8467a504631699500fdc69b4fd985a724fa32d6274f6cd3dda4f36795c24f001e2304ec9c278c4e9366a584e5d0af304e26afacb4df0551fb4db9fb9ae4d83a36ef4d4d4cee54d16f86d64ce0a64274caa56c5c4c740a5184c3dc14214c077bf5e4bd13acd84b9afe2bc4b64c675b4b2e9412c4af8676cb4ac240efc4a8c210ab
  else
    bif Nat.blt n 512 then
      0x803a6b5f080049b2417fcecae9e7f98fab057f632a7777f2d5a3f37ef78a0787ec1b9d057e8be999a7e56196357e20492d67dea78f7c7db4a8c257d7ed88d17d490857d7d13382297cdd67ed27ca797b777c71c78167c3bf74ad7c06271397bd056db97b9a86a2a7b64b66897b2ee62d47af915f097ac345b247a8d757237a57a53037a21d4ec079ec04a5879b6345c779806410a794a93c1d7914c36fd78def31a778a922c17787352649783d8203a7807b19e677d1e134a779c10c6177664052877306fd9b76fa9f5b676c4ced76768efe4d776592dbd576235d26c75ed8c89975b7bbe587581eb3a5754c1a87d751649cdc74e0790c074aaa84257474d7708743f06966740935b3c73d364c87739d93d457367c2d747331f1d1272fc20c1d72c64fa9372907e873725aad5bc7224dc26d71ef0ae8671b939a067183684ee714d96f3f7117c58f970e1f421e70ac22ab07076512b170407fa25700aae10f6fd4dc7726f9f0ad546f69392ba6f33677a96efd95c296ec7c40416e91f23f96e5c2075a6e264ea6d6df07cd3e6dbaaafd86d84d92486d4f0749c6d19356e26ce36392a6cad91b866c77bfe076c41ee0c26c0c1c3cb6bd64a7396ba078b236b6aa6fa36b34d54d46aff03ad26ac9321bc6a93609b26a5d8f2d66a27bdd4d69f1ec93c69bc1b6cc69864a62869507977c691aa8af868e4d80cd68af07930687937459684367282680d973e367d7c78b467a1f812b676c28d7c673659dda67008b27766cabcb826694ee929665f20b976629532f765f385f7165bdb912b6587ec849
    else
      bif Nat.blt n 640 then
        0x9b22944ea9aecc3f9f9ab6f3a549a81235099a4b52fbd9a1582a7199dfb252599a9e1fd9997411a8d993e41540990870ff398d2a0aa6989cd055898670000a98312fabc97fb5f56d97c58f01e978fbeacf9759ee57f97241e02f96ee4dade96b87d58d9682ad03b964cdcae996170c59695e13c04295ab6baee95759b599953fcb0449509faaee94d42a597949e5a040946889ae89432b958f93fce903593c718ada93914857f935b780239325a7ac692efd756892ba07009928436aa9924e66549921895fe891e2c5a8691acf5523917724fbf914154a5a910b844f490d5b3f8d909fe3a26906a134be903442f558ffe729eb8fc8a24818f92d1f168f5d019aa8f273143e8ef160ed18ebb909648e85c03f68e4fefe888e1a1f91a8de44f3ac8dae7ee3e8d78ae8d08d42de3628d0d0ddf48cd73d8878ca16d31a8c6b9cdae8c35cc8438bfffc2d98bca2bd708b945b8088b5e8b2a18b28bad3c8af2ea7d98abd1a2788a8749d198a51797bd8a1ba926389e5d8d0c89b0087b8897a38268894467d1b890e977d288d8c728d88a2f6d4d886d268118837562da880185da887cbb587c8795e5356876014e36872a4491c86f47440986bea3efd8688d39f88653034fb861d3300685e762b1985b192635857bc21598545f1c878510217be84da512ff84a480e4a846eb099f8438e04ff84031006a83cd3fbe083976f76183619f2ee832bcee8682f5fea2a82c02e5db828a5e19882548dd61821ebd93781e8ed51981b31d108817d4cd0481477c90c8111ac52180dbdc14280a60bd7080703b9aa
      else
        0xa6e826d4aa6b2567fea67c862b2a646b5d66a610e581aa5db152cea5a544d82a56f74836a539a42eaa503d3d9ea4ce03852a49833306a46262dbba42c92870a3f6c2325a3c0f1ddaa38b2188fa35551344a31f80df9a2e9b08aea2b3e0363a27e0fe18a2483f8cda2126f382a1dc9ee37a1a6ce8eca170fe3a1a13b2de56a1055d90ba0cf8d3c0a099bce75a063ec92aa02e1c3e09ff84be969fc27b94c9f8cab4029f56daeb89f210a96e9eeb3a4249eb569eda9e7f999909e49c94469e13f8efc9dde289b29da8584689d7287f1e9d3cb79d49d06e748a9cd116f409c9b469f69c65764ac9c2fa5f619bf9d5a169bc4054cb9b8e34f809b5864a35

def aTab (n : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight (aTabBlock n) (36 * Nat.mod n 128)) 68719476736
def hTabBlock (n : ℕ) : ℕ :=
  bif Nat.blt n 384 then
    bif Nat.blt n 128 then
      0x8dd55e3208923e37508468df9e07fa42b9e07ad59f75075fd12280711a59bb06c2d4b2706735ba52062337a0505d265be30580e305e052eac6ae04dbbecc5048816f430433b196c03de8b51a0388a0ab00331ee10e02da6fd7f0282223af02290159801cf09372017435ba3011882aad00bbebb1b005e6c56c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    else
      bif Nat.blt n 256 then
        0x22c25d6a1229cf745b22776b6fd2251b99c2222be17d72205e2c5a21dfbd25a21b9704d82192fbec4216c5faff21459b459211eae59320f79895d20d059a5620a8f130c20815edfd2059a25932031bb4272009a94011fe16bf551fb9030441f906e0dd1f67acb1b1f3ebe8e51f15a340d1eec5a6521ec2e395e1e993e6c41e6f6a8031e45676841e1b34b991df0d207d1dc63ee541d9b7ae2b1d70858f61d455e7921d1a052c11cee7932d1cc2ba1661c96c75e11c6aa08f91c3e452ee1c11b4be31be4eebdf1bb7f2acc1b8ac00781b5d564911b2fb4ea81b01db62d1ad3c92731aa57daaa1a76f85e31a4838b0c1a193e0f119ea07e3b19ba95970198ae68f0195afa2f8192acfd9e18fa66ed118c9bec591898d6bd61867ae2bf183644660180498bdb17d2aa82717a07900d176e03829173b494e8170849a8916d503d1916a177073166da28411639857f916051f2db15d06ebf1159b7360e15662c3cd15309878e14fab737714c487972148e08b29145739a0914201973d13e8a73af13b0e20031378c8c9a13405a98d1307966ac12ce7b37d129507f3a125b3b8ce122114ed511e692f9811abb490d1170788d41134ddc3410f8e301b10bc87118107fc8b5d1042a6ab910051fa980fc7326000f88dd78b0f4a1f96a0f0af755d0ecb634b30e8b620460e4af20770e0a11d2d0dc8bfdcf0d86fa9420d44c05e60d020f9910cbee698a0c7b43a890c37250ae0bf288f800bad6d9e80b67d122c0b21b19e90adb0d20f0a93e1ade0a4c2d3dd0a03edbd609bb210d10971c500d0927d75fa
      else
        0x31e365a1331ca7f33731b18815d31988031e317f6771131663dbc9314d02fd73133b71c9311a5a0293100eb97f30e76bc5030cdda71d30b437865309a82ea43080bc8513066e43e2304cf9fc93032fda753018ef2512ffece5c52fe49b3362fca559052faffd5902f95927312f7b14c402f608430f2f45e09ef2f2b29f2b2f106010c2ef582dd62eda923cb2ebf8e1282ea4764262e894aafa2e6e0b3d62e52b7ce72e37504572e1bd484c2e00446e62de49fe432dc8e6c7c2dad18fa62d91365d02d753ed072d59323532d3d106b62d20d95302d048ccba2ce82ab4a2ccbb2ed02caf255392c9281c6b2c75c824a2c58f84b22c3c1217c2c1f1567c2c02021802be4d80512bc7970b32baa3f0652b8ccfd202b6f494982b51ab47c2b33f5a752b16284252af842f2b2ada4591f2abc2ff922a9e020112a7fbb8222a615c5452a42e44f42a24534a22a05a91be29e6e59ae29c8089d329a911f87298a0181e296ad70e4294b9271f292c3380f290cba0eb28ed25ee528cd76f2628adaced1288dc7b01286dc70cb284daad3a282d72d53280d1ee1227ecaec6d27cc2255127ab795a2278ab3a3d2769d0ff72748d139b2727b41ed2706797a826e52117e26c3aac1726a21641426806360b265e91e8b263ca1a17261a9252a25f863c3525d615b9e25b3a7fc325911a4f7256e6c783254b9e3a52528af59125059f97024e26eb5f24bf1c772249ba89b1247812e1924545b09a243080d1a240c83f7123e86436e23c4214d1239fbaf4f237b30e8f235682e2d2331b09b7230cb9cae22e79e285
  else
    bif Nat.blt n 512 then
      0x3c9e0dc153c8b640d63c78b0fb33c65f48163c532e9673c405f30e3c2d864713c1aa3cf53c07b7c003bf4c20f53be1c2b373bceb9a283bbba6d283ba88a3983b9563cd73b82338433b6ef95393b5bb53153b48671333b350eeec3b21acb993b0e406933afac9f303ae7494c73ad3be6ac3ac0294343aac89cb13a98dff753a852bbd03a716d1133a5da3e8c3a49d03883a35f1f533a22091393a0e1588339fa1747b39e60e46839d1fa79139bddbd3b39a9b24aa39957dd2239813e5e4396cf3e3139589e54839443da67392fd1ccb391b5abb03906d865038f24abe438ddb1ba438c90d4c738b45d682389fa2008388adb08c38760873f38612a351384c403f138374a84c382248f8d380d3b8de37f82236937e2fce5437cdcb8c637b88e1e437a3448d0378deecac37788cc9837631e7b2374da3d1837381cbe5372289333370ce921b36f73c7b336e18331036cbbd34636b5ea76736a00ae84368a1e7ab3674251e9365e1ec4936480b5d53631ead95361bbd2903605823c935ef3a04435d8e470135c2816ff35ac10f3c359592eb3357f0745e35686df343551c6e2b353b1203835244f44c350d7e95834f69fe4934dfb320c34c8b838b34b1af1ae349a97b5b348371f77346c3dce33454fb280343da9f2b34264a1c0340edb91833f75e40b33dfd216d33c83701233b08cecb3398d3c6633810b7af336933f6f33514d26f333956f7333215153f33093c29232f11762b32d8e2ec532c09eb1932a84a9dd328fe69c6327772985325eee7c932465a33e322db5a8d321500c5e31fc3b755
    else
      bif Nat.blt n 640 then
        0x44effaeaa44e10e3fe44d21b98144c322ee644b4243e044a51f821449614b5b448703d3f4477ecd7f4468cfbcb4459ac7d4444a83149443b537db442c1db38441ce1b10440d9f71043fe56ee743ef0824343dfb30d143d057a3e43c0f5e3643b18dc6643a21f4794392aa61a43832f0f44373ad4b24364250fe4354965814345011e44335655d04325c30ee43161a2e543066ab5d42f6b49fd42e6f7e6b42d73484e42c76a74b42b799b0842a7c23294297e3f524287fef2842781324e426820866425827114424826bf942381f8b74228116ef4217fc6414207e064e41f7bd6b541e79371541d76270d41c72a63b41b6eb43c41a6a50ae419657b2d4186033564175a78c4416544b124154da9db4144694b84133f0b43412370d154112e99c741025b0f040f1c522840e127d0640d08312040bfd6e0b40af2335d409e680aa408da5586407cdb185406c09439405b2fd35404a4ec0a40396604a40287598540177d74b40067d92c3ff575eb63fe4667773fd34f2fd3fc2300d43fb1090893f9fda1a73f8ea33ba3f7d6464c3f6c1d8e63f5aceb123f4977c583f3818c403f26b1a513f15426123f03caf083ef24b4b93ee0c36a93ecf3345b3ebd9ad533eabfa1133e9a50f1d3e889f6f23e76e58123e65231fd3e53584313e4184e2d3e2fa8f6e3e1dc47703e0bd75b03df9e19a93de7e32d53dd5dc0ae3dc3cc2ad3db1b38493d9f920fb3d8d67c383d7b349773d68f882d3d56b37cd3d44657cc3d320e79b3d1fae6ad3d0d454723cfad305b3ce8579d73cd5d30543cc3453403cb0ae207
      else
        0x47f5128a547e74f96747d9878b447cbba65047bde81ff47b010b8347a2342a047945271847866b8ad47787f721476a8e236475c979ae474e9bd4a47409accb4732947f1472488e7d47167802f470861cc746fa4640446ec255a646ddff16b46cfd371246c1a265a46b36bf0146a5300c44696eeb614688a7e96467a5ba1f466c09db8465db291f464f55c0f4640f364346328b77746241df664615aadcb46073226145f8b3ce145ea2fd0545dba628745cd16d2045be81c8945afe707a45a1468ab4592a04d44583f44ad4575427ed45668ae4b4557cd77d45490a339453a41136452b72128451c9d2c5450dc25c244fee19d2

def hTab (n : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight (hTabBlock n) (36 * Nat.mod n 128)) 68719476736
def vTabBlock (n : ℕ) : ℕ :=
  bif Nat.blt n 128 then
    0xe71b8ac50e01bb4ad0d901fa270d1cdde960ca7ee2080c31481170bb8e34cc0b3eb727d0ac2babad0a44e4de609c52c296094386eea08bfeb3a2083a4eceb07b2a722f0728e95ea069d0a579060efe8e7057eba2b704ec30fb004575669f03c01d81d032678e4c028a5ac9701ebb4f68014a78be000a696f88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  else
    bif Nat.blt n 256 then
      0x292ad79822916a43f0290220f3428ed4cf9b28d82794928c2b003828ace58382896c74ec2880549cc28698ca2228526e90a283af997128232ce16280b0798627f288e1e27d9afe0727c07bb3927a6eb777278cfe44f2772b33192758094f7273cffad227219555b2705c950926e99aa1726cd0848526b0114142692b48492674f10682656c5b7426383182e26193351525f9ca06125d9f480625b9b19b02599002c22577df05625564cf38253448bea2511d129d24eee4f3224cb82d3924a7a97ef248357a3a245e8beab243944f7924138168223ed3fd4523c67ece5239f3ce25237778963234f3069c232662d6422fd0e4e722d3313e722a8ca0b7227dd713d225256aeb2226472bf21f9a6d4121cc73e7e219eaca0721704f2ee214159bc42111ca69320e19f4e020b0d67a3207f6df46204d63ba3201ab5bfe1fe761f031fb3662c21f7ec04ad1f496e1921f136d5981edcbbc3b1ea5570481e6d3cbd91e346a84f1dfadde511dc0945c41d858b5c91d49c04b41d0d3080c1ccfd94831c91b7df01c52c974c1c130b2a91bd27a1301b91133191b4ed37a21b0bb7d0e1ac7bd09b1a82dfe7b1a3d1d1ce19f67149919aed8fc2196650b05191cd4ceb18d261ac61886f38a5183a8694a17ed16e25179ea0747174f1f35916fe8ef9216aceb7ac165a305d91606592b915b16154c155b442e81503fcf2b14ab86bed1451dc93513f6f9528139ad7bfd133d727ed12dec4121127ec6da5121d7515511bac8dcc1156bc25210f148bc8108a6849410221448e0fb8460e90f4cf6c1e0ee01f5d3
    else
      0x2c5540ff02c552ca962c54ef7b22c54893732c53f99fc2c53407662c525d7be2c51507052c501912f2c4eb72262c4d2a5c72c4b727e22c498f43b2c478068a2c4545a7a2c42deba82c404b5a52c3d8b3f42c3a9e20c2c3783b542c343bb282c30c5cd42c2d21b972c294f2a12c254dd142c211d6032c1cbd8732c182df582c136e5992c0e7e60d2c095db7a2c040c0972bfe8900c2bf8d446f2bf2ed8472becd46092be6888192be0098cc2bd9572632bd270f0e2bcb568ec2bc407a0a2bbc83c612bb4ca9d92bacdbc462ba4b6d692b9c5b6f12b93c92772b8aff9812b81fe5822b78c4fd72b6f531c82b65a84882b5bc41352b51a60d82b474dc622b3cbacaf2b31eca842b26e2e8e2b1b9d1632b101ab832b045b5532af85e7212aec239232adfaa3742ad2f1e172ac5fa0f32ab8c23d72aab49e752a9d908652a8f959232a815880f2a72d8c6d2a6415d632a550f1fb2a45c41202a363419e2a265ea242a16431402a05e0d6229f5374d829e445dcf29d30be5429c188c5129afbbd8f299da47b2298b4203b297893c872965991ce295251523293ebbb72

def vTab (n : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight (vTabBlock n) (36 * Nat.mod n 128)) 68719476736

def upTest (n : ℕ) :=
  Nat.ble (aTab n) (aTab (n+1)) &&
  Nat.ble (aTab (n+1-100)) (n * (aTab (n+1) - aTab n))

def firstTest (i : ℕ) :=
  let n := i+100
  Nat.ble ((n+1)*hTab (n+1)) (10000000000+(n+1)*hTab n)

def secondTest (i : ℕ) :=
  let n := i+100
  Nat.ble ((n+1)*vTab (n+1) + hTab (n+1)) (hTab (692-n)+(n+1)*vTab n)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem up_ok : everyBelow upTest 695 = true := by decide +kernel

set_option maxRecDepth 16000 in
theorem first_ok : everyBelow firstTest 593 = true := by decide +kernel

set_option maxRecDepth 16000 in
theorem second_ok : everyBelow secondTest 246 = true := by decide +kernel

theorem endpoints : aTab 0 = 0 ∧ aTab 1 = 10000000000 ∧ aTab 695 ≤ 44810000000 ∧
    hTab 100 = 0 ∧ 19315000000 ≤ hTab 693 ∧ vTab 100 = 0 ∧ 11900000000 ≤ vTab 346 := by
  decide +kernel

def ACost (n : ℕ) := stepMass aTab 10000000000 n
def share (i : ℕ) := 1 / ((i:ℝ)+1)

variable {n : ℕ}

theorem up_step (hn : n ≤ 694) :
    (∑ i ∈ range (n+1-100), ACost i) ≤ n * ACost n := by
  have he := everyBelow_spec up_ok n (by omega)
  simp only [upTest,Bool.and_eq_true,Nat.ble_eq] at he
  have hh : (aTab (n+1-100):ℝ) ≤ n * (↑(aTab (n+1)-aTab n:ℕ):ℝ) := by exact_mod_cast he.2
  rw [Nat.cast_sub he.1] at hh
  unfold ACost
  rw [sum_step,stepMass,endpoints.1,Nat.cast_zero]
  push_cast at hh ⊢
  linarith

theorem up_start : ACost 0 = 1 := by
  rw [ACost,stepMass,endpoints.1,endpoints.2.1]
  norm_num

theorem up_end : (∑ i ∈ range 695, ACost i) ≤ 4481/1000 := by
  unfold ACost
  rw [sum_step,endpoints.1,Nat.cast_zero]
  have he : (aTab 695:ℝ) ≤ 44810000000 := by exact_mod_cast endpoints.2.2.1
  push_cast
  linarith

theorem share_pos (i : ℕ) : 0 < share i := by unfold share;positivity

theorem first_le (hn : n ∈ Ico 100 693) : stepMass hTab 10000000000 n ≤ share n := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hn
  have he := everyBelow_spec first_ok (n-100) (by omega)
  simp only [firstTest,Nat.sub_add_cancel ha,Nat.ble_eq] at he
  have hh : ((n:ℝ)+1)*hTab (n+1) ≤ 10000000000+((n:ℝ)+1)*hTab n := by exact_mod_cast he
  rw [stepMass,share,le_div_iff₀ (by positivity)]
  push_cast
  linarith

theorem first_sum : 19315/10000 ≤ ∑ i ∈ Ico 100 693, share i := by
  apply le_trans _ (sum_le_sum fun _ h => first_le h)
  rw [sum_step_Ico _ _ _ _ (by decide),endpoints.2.2.2.1,Nat.cast_zero]
  have hh : (19315000000:ℝ) ≤ hTab 693 := by exact_mod_cast endpoints.2.2.2.2.1
  push_cast
  linarith

theorem second_le (hn : n ∈ Ico 100 346) :
    stepMass vTab 10000000000 n ≤ share n * ∑ j ∈ Ico (n+1) (692-n), share j := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hn
  have he := everyBelow_spec second_ok (n-100) (by omega)
  simp only [secondTest,Nat.sub_add_cancel ha,Nat.ble_eq] at he
  have hh : ((n:ℝ)+1)*vTab (n+1) + hTab (n+1) ≤ hTab (692-n)+((n:ℝ)+1)*vTab n := by
    exact_mod_cast he
  have hs : Ico (n+1) (692-n) ⊆ Ico 100 693 := by
    intro i hi
    simp only [mem_Ico] at hi ⊢
    omega
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_le_sum fun _ hj => first_le (hs hj))
    (share_pos n).le)
  rw [sum_step_Ico _ _ _ _ (by omega),stepMass,share,one_div,le_inv_mul_iff₀ (by positivity)]
  push_cast
  linarith

theorem second_sum :
    119/100 ≤ ∑ i ∈ Ico 100 346, share i * ∑ j ∈ Ico (i+1) (692-i), share j := by
  apply le_trans _ (sum_le_sum fun _ h => second_le h)
  rw [sum_step_Ico _ _ _ _ (by decide),endpoints.2.2.2.2.2.1,Nat.cast_zero]
  have hh : (11900000000:ℝ) ≤ vTab 346 := by exact_mod_cast endpoints.2.2.2.2.2.2
  push_cast
  linarith

end Irred30.Sums
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Inventory.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Mine41 Real Residues

variable {I J p H : Idl} {B L X : ℝ} {a b z r : R} {s : Finset Idl}


namespace Sums

variable {i j n : ℕ}


theorem Sound.line (h : Sound L) (hn : n ≤ 694) : capital L n ≤ ACost n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn' : n = 0
    · rw [hn',zero_cap h.pos,up_start]
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn') : 0 < (n:ℝ))).mp
    apply (h.recur hn).trans
    rw [reverse_sum]
    exact le_trans (sum_le_sum fun i hi => ih i (by rw [mem_range] at hi;omega)
      (by rw [mem_range] at hi;omega)) (up_step hn)

theorem reserve_eq (L : ℝ) :
    (∑ q ∈ supply L, invN (md q)) = ∑ i ∈ range 695, capital L i := by
  simp only [capital,idxSet]
  rw [sum_fibers]
  simp only [supply,mem_range,show ∀ i : ℕ, i < 695 ↔ i ≤ 694 from fun _ => by omega]

theorem Sound.full (h : Sound L) : (∑ J ∈ lot L, invN J) ≤ 4481/1000 := by
  have hd : Set.InjOn md (supply L) := fun _ hs _ ht =>
    md_inj ((primes_band L (7*L)).sub (mem_supply.mp hs).1) ((primes_band L (7*L)).sub (mem_supply.mp ht).1)
  rw [lot,sum_image hd,reserve_eq]
  exact le_trans (sum_le_sum fun i hi => h.line (by rw [mem_range] at hi;omega)) up_end

theorem bucket_weight (hl : 0 < L) (hs : s ⊆ stock L) :
    (idx (bucket L) s:ℝ) * L ≤ 100 * ell (md s) := by
  rw [idx,Nat.cast_sum,md_log ((primes_band L (7*L)).sub hs),sum_mul,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have h := ((bucket_eq hl (mem_band.mp (hs hp)).2.1 _) |>.mp rfl).1
  linarith

theorem into_lot (hl : 0 < L) (hs : s ⊆ stock L)
    (hx : ell (md s) ≤ 6941/1000*L) : md s ∈ lot L := by
  apply mem_image.mpr
  refine ⟨s,mem_supply.mpr ⟨hs,?_⟩,rfl⟩
  have hh : (idx (bucket L) s:ℝ) < 695 :=
    (mul_lt_mul_iff_left₀ hl).mp (by linarith [bucket_weight hl hs])
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

theorem one_lot (L : ℝ) : 1 ∈ lot L :=
  mem_image.mpr ⟨∅,mem_supply.mpr (by simp [idx]),by simp [md]⟩

theorem lot_rough (hi : I ∈ lot L) : Rough L I := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
  have h := (mem_supply.mp hs).1
  have hp := (primes_band L (7*L)).sub h
  exact ⟨hp.nz,fun p hq hd => (mem_band.mp (h ((hp.mem hq).mp hd))).2.1⟩

theorem lot_large (hi : I ∈ lot L) (hne : I ≠ 1) : L < ell I := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
  have h := (mem_supply.mp hs).1
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr
    (show s ≠ ∅ from fun e => hne (by rw [e,md,prod_empty]))
  have hh := (primes_band L (7*L)).sub h
  have he := mem_band.mp (h hp)
  exact he.2.1.trans_le (ell_mono ((hh.mem he.1).mpr hp) hh.nz)

end Sums
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Allowed.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Mine41 Real Residues

variable {I J p H : Idl} {B L X : ℝ} {a b z r : R} {s : Finset Idl}


def Favor (u : Bool) (J : Idl) : Prop :=
  J = 1 ∨ (Prime J ∧ cl J ≠ 1 ∧ (u = true ∨ cl J ≠ cl ram)) ∨
    (u = true ∧ ∃ p q : Idl, Prime p ∧ Prime q ∧ p*q=J ∧
      cl p ≠ 1 ∧ cl q ≠ 1 ∧ cl J ≠ 1)

def core (L : ℝ) (u : Bool) := (lot L).filter (fun I => Favor u I ∧ ell I ≤ 693/100*L)
def allowance (u : Bool) : ℝ := if u then 36/100 else 57/100

namespace Sums

variable {i j n : ℕ} {C : Cl} {u : Bool}

def clear (C : Cl) := (univ.erase (1 : Cl)).erase C

theorem clear_mass (C : Cl) : 1/2 ≤ ∑ _A ∈ clear C, density := by
  have he := add_sum_erase (univ : Finset Cl) (fun _ => density) (mem_univ (1:Cl))
  rw [total_density] at he
  unfold clear
  by_cases h : C ∈ univ.erase (1:Cl)
  · have hx := add_sum_erase (univ.erase (1:Cl)) (fun _ => density) h
    linarith [density_le]
  rw [erase_eq_of_notMem h]
  linarith [density_le]

theorem clear_one : 3/4 ≤ ∑ _A ∈ clear 1, density := by
  have he := add_sum_erase (univ : Finset Cl) (fun _ => density) (mem_univ (1:Cl))
  rw [total_density] at he
  rw [clear,erase_idem]
  linarith [density_le]

def choiceSet (L : ℝ) (C : Cl) (N : Finset ℕ) :=
  (stock L).filter fun p => bucket L p ∈ N ∧ cl p ∈ clear C

variable {N : Finset ℕ}

theorem mem_choice : p ∈ choiceSet L C N ↔
    p ∈ stock L ∧ bucket L p ∈ N ∧ cl p ≠ C ∧ cl p ≠ 1 := by
  simp [choiceSet,clear]

theorem Sound.single (h : Sound L) (hj : j ∈ Icc 100 694) {b : ℝ}
    (hc : b ≤ ∑ _A ∈ clear C, density) :
    b * share j ≤ ∑ p ∈ shelf L j with cl p ∈ clear C, invN p := by
  apply (mul_le_mul_of_nonneg_right hc (share_pos _).le).trans
  rw [sum_mul,← sum_fibers (shelf L j) (clear C) cl invN]
  exact sum_le_sum fun A _ => h.floor j hj A

theorem Sound.choice (h : Sound L) (hN : N ⊆ Icc 100 694) {b : ℝ}
    (hc : b ≤ ∑ _A ∈ clear C, density) (f : ℕ → ℝ) (hf : ∀ i ∈ N, 0 ≤ f i) :
    b * (∑ i ∈ N, share i * f i) ≤
       ∑ p ∈ choiceSet L C N, invN p * f (bucket L p) := by
  rw [mul_sum,← sum_fibers_eq _ N (bucket L) _ (fun _ hp => (mem_choice.mp hp).2.1)]
  refine sum_le_sum fun i hi => ?_
  have he : ((choiceSet L C N).filter fun p => bucket L p = i) =
      ((shelf L i).filter fun p => cl p ∈ clear C) := by
    ext p
    simp only [choiceSet,shelf,mem_filter]
    constructor
    · exact fun ⟨⟨hp,_,hc⟩,he⟩ => ⟨⟨hp,he⟩,hc⟩
    exact fun ⟨⟨hp,he⟩,hc⟩ => ⟨⟨hp,he.symm ▸ hi,hc⟩,he⟩
  rw [he,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (h.single (hN hi) hc) (hf i hi)).trans
  rw [sum_mul]
  exact sum_le_sum fun p hp => by rw [(mem_filter.mp (mem_filter.mp hp).1).2]

theorem Sound.choices (h : Sound L) (hN : N ⊆ Icc 100 694) {b : ℝ}
    (hc : b ≤ ∑ _A ∈ clear C, density) :
    b * (∑ i ∈ N, share i) ≤ ∑ p ∈ choiceSet L C N, invN p := by
  simpa only [mul_one] using h.choice hN hc (fun _ => 1) (fun _ _ => zero_le_one)

theorem shelf_cost (hl : 0 < L) (hp : p ∈ stock L) :
    ell p ≤ ((bucket L p:ℝ)+1)/100*L :=
  ((bucket_eq hl (mem_band.mp hp).2.1 _) |>.mp rfl).2

theorem single_core (hl : 0 < L) (hp : p ∈ choiceSet L (if u then 1 else cl ram) (Ico 100 693)) :
    p ∈ core L u ∧ Prime p := by
  obtain ⟨ha,hb,hc,hd⟩ := mem_choice.mp hp
  have hq := (mem_band.mp ha).1
  have hh : (bucket L p:ℝ) ≤ 692 := by exact_mod_cast Nat.le_of_lt_succ (mem_Ico.mp hb).2
  have hu : ell p ≤ 693/100*L := by nlinarith [shelf_cost hl ha]
  refine ⟨mem_filter.mpr ⟨?_,Or.inr (Or.inl ⟨hq,hd,?_⟩),hu⟩,hq⟩
  · have he : md {p} = p := prod_singleton (fun x => x) p
    rw [← he]
    exact into_lot hl (singleton_subset_iff.mpr ha) (by rw [he];linarith)
  · cases u
    · exact Or.inr hc
    exact Or.inl rfl

theorem Sound.singles (h : Sound L) (u : Bool) :
    (if u then 3/4 else 1/2) * (19315/10000) ≤ ∑ p ∈ core L u with Prime p, invN p := by
  have hc : (if u then 3/4 else 1/2) ≤ ∑ _A ∈ clear (if u then 1 else cl ram), density := by
    cases u
    · exact clear_mass _
    exact clear_one
  have hN : Ico 100 693 ⊆ Icc (100:ℕ) 694 := fun i hi => by
    rw [mem_Ico] at hi;rw [mem_Icc];omega
  have hu := (mul_le_mul_of_nonneg_left first_sum
    (show (0:ℝ) ≤ if u then 3/4 else 1/2 by split <;> norm_num)).trans (h.choices hN hc)
  exact hu.trans (sum_le_sum_of_subset_of_nonneg
    (fun _ hp => mem_filter.mpr (single_core h.pos hp)) (fun _ _ _ => invN_nonneg _))

end Sums
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Pairs.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Mine41 Real Residues

variable {I J p H : Idl} {B L X : ℝ} {a b z r : R} {s : Finset Idl}


namespace Sums

variable {i j n : ℕ}


def lead (L : ℝ) := choiceSet L 1 (Ico 100 346)
def follow (L : ℝ) (p : Idl) := choiceSet L (cl p)⁻¹ (Ico (bucket L p+1) (692-bucket L p))
def ordered (L : ℝ) := (lead L).sigma (follow L)

theorem ordered_props {p q : Idl} (hp : (⟨p,q⟩ : Σ _ : Idl, Idl) ∈ ordered L) :
    p ∈ stock L ∧ q ∈ stock L ∧ bucket L p < bucket L q ∧
      bucket L p + bucket L q ≤ 691 ∧ cl p ≠ 1 ∧ cl q ≠ 1 ∧ cl (p*q) ≠ 1 := by
  obtain ⟨hp,hq⟩ := mem_sigma.mp hp
  obtain ⟨hp,_,_,h₁⟩ := mem_choice.mp hp
  obtain ⟨hq,hj,h₂,h₃⟩ := mem_choice.mp hq
  rw [mem_Ico] at hj
  change bucket L p+1 ≤ bucket L q ∧ bucket L q < 692-bucket L p at hj
  refine ⟨hp,hq,hj.1,by omega,h₁,h₃,?_⟩
  rw [cl_mul (mem_band.mp hp).1.ne_zero (mem_band.mp hq).1.ne_zero]
  exact fun e => h₂ (eq_inv_of_mul_eq_one_right e)

theorem pair_inj : Set.InjOn (fun t : Σ _ : Idl, Idl => t.1*t.2) (ordered L) := by
  rintro ⟨p,q⟩ hp ⟨r,w⟩ hr (he : p*q = r*w)
  obtain ⟨hp,_,hi,_⟩ := ordered_props hp
  obtain ⟨hr,hw,hj,_⟩ := ordered_props hr
  have h := (mem_band.mp hp).1
  have hd : p ∣ r*w := he ▸ (dvd_mul_right p q)
  rcases h.dvd_or_dvd hd with hd|hd
  · have hpr := associated_iff_eq.mp ((h.dvd_prime_iff_associated (mem_band.mp hr).1).mp hd)
    subst r
    rw [mul_left_cancel₀ h.ne_zero he]
  have hpw := associated_iff_eq.mp ((h.dvd_prime_iff_associated (mem_band.mp hw).1).mp hd)
  subst w
  rw [mul_comm r] at he
  have he' := mul_left_cancel₀ h.ne_zero he
  subst r
  exact False.elim (hi.not_ge hj.le)

theorem pair_core (hl : 0 < L) {p q : Idl}
    (hp : (⟨p,q⟩ : Σ _ : Idl, Idl) ∈ ordered L) :
    p*q ∈ core L true ∧ ¬Prime (p*q) ∧ p*q ≠ 1 := by
  obtain ⟨hp,hq,hi,hj,h₁,h₂,h₃⟩ := ordered_props hp
  have hn : p ≠ q := fun e => hi.ne (by rw [e])
  have hv := (mem_band.mp hp).1
  have hw := (mem_band.mp hq).1
  have hu : ell (p*q) ≤ 693/100*L := by
    have he : (bucket L p:ℝ) + bucket L q ≤ 691 := by exact_mod_cast hj
    rw [ell_mul hv.ne_zero hw.ne_zero]
    linarith [shelf_cost hl hp,shelf_cost hl hq,mul_le_mul_of_nonneg_right he hl.le]
  refine ⟨mem_filter.mpr ⟨?_,Or.inr (Or.inr ⟨rfl,p,q,hv,hw,rfl,h₁,h₂,h₃⟩),hu⟩,
    fun e => ?_,fun e => hv.not_isUnit (isUnit_iff_dvd_one.mpr ⟨q,e.symm⟩)⟩
  · have he : md {p,q} = p*q := by rw [md,prod_insert (by simpa),prod_singleton]
    rw [← he]
    exact into_lot hl (insert_subset hp (singleton_subset_iff.mpr hq)) (by rw [he];linarith)
  exact (e.irreducible.isUnit_or_isUnit rfl).elim hv.not_isUnit hw.not_isUnit

def laterMass (i : ℕ) := ∑ j ∈ Ico (i+1) (692-i), share j

theorem Sound.ordered_mass (h : Sound L) :
    3/8 * (119/100) ≤ ∑ u ∈ ordered L, invN (u.1*u.2) := by
  have he := h.choice (N:=Ico 100 346)
    (fun i hi => by simp only [mem_Ico,mem_Icc] at hi ⊢;omega)
    clear_one laterMass (fun _ _ => sum_nonneg fun _ _ => (share_pos _).le)
  have hs : 3/4*(119/100) ≤ ∑ p ∈ lead L, invN p * laterMass (bucket L p) :=
    le_trans (mul_le_mul_of_nonneg_left second_sum (by norm_num)) he
  rw [ordered,sum_sigma]
  apply le_trans (b:=(1/2)*∑ p ∈ lead L, invN p * laterMass (bucket L p)) (by linarith)
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hn : Ico (bucket L p+1) (692-bucket L p) ⊆ Icc (100:ℕ) 694 := by
    have hi := (mem_choice.mp hp).2.1
    intro i hi'
    simp only [mem_Ico,mem_Icc] at hi hi' ⊢
    omega
  simp only [invN_mul,← mul_sum]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.choices hn (clear_mass _)) (invN_nonneg _)

theorem Sound.pairs (h : Sound L) :
    3/8 * (119/100) ≤ ∑ J ∈ (core L true).erase 1 with ¬Prime J, invN J := by
  apply h.ordered_mass.trans
  apply sum_le_sum_of_injOn (fun t : Σ _ : Idl, Idl => t.1*t.2) pair_inj
  · intro p hp
    obtain ⟨⟨q,r⟩,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨h₁,h₂,h₃⟩ := pair_core h.pos hq
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨h₃,h₁⟩,h₂⟩
  · exact fun _ _ => le_rfl
  exact fun _ _ _ => invN_nonneg _


theorem Sound.core_cost (h : Sound L) (u : Bool) :
    (if u then 2894/1000 else 1965/1000) ≤ ∑ J ∈ core L u, invN J := by
  have hn : 1 ∈ core L u := mem_filter.mpr ⟨one_lot L,Or.inl rfl,by
    rw [ell_one];linarith [h.pos]⟩
  have he : ((core L u).erase 1).filter Prime = (core L u).filter Prime := by
    ext I
    simp only [mem_filter,mem_erase]
    exact ⟨fun a => ⟨a.1.2,a.2⟩,fun a => ⟨⟨a.2.ne_one,a.1⟩,a.2⟩⟩
  rw [← add_sum_erase _ _ hn,invN_one,
    ← sum_filter_add_sum_filter_not ((core L u).erase 1) Prime,he]
  have hs := h.singles u
  cases u with
  | false =>
    have hg : 0 ≤ ∑ J ∈ (core L false).erase 1 with ¬Prime J, invN J :=
      sum_nonneg fun _ _ => invN_nonneg _
    norm_num at hs ⊢
    linarith
  | true =>
    norm_num at hs ⊢
    linarith [h.pairs]

theorem Sound.enough (h : Sound L) (u : Bool) :
    (1-allowance u+3/1000) * (∑ J ∈ lot L, invN J) ≤
      999/1000 * (∑ J ∈ core L u, invN J) := by
  have hg := h.core_cost u
  cases u <;> norm_num [allowance] at hg ⊢ <;> linarith [h.full]

end Sums
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Tiles.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Mine41 Real Residues

variable {I J p H : Idl} {B L X : ℝ} {a b z r : R} {s : Finset Idl}


def zone (D : Finset R) (I : Idl) (r : O ⧸ I) :=
  D.filter fun a => red I a = r

theorem mem_zone {D : Finset R} {r : O ⧸ I} :
    a ∈ zone D I r ↔ a ∈ D ∧ red I a = r := mem_filter

def expectation (D : Finset R) (I : Idl) := (D.card:ℝ) * invN I

def Flat (D : Finset R) (L : ℝ) : Prop :=
  ∀ ⦃I : Idl⦄, I ≠ 0 → ell I ≤ 793/100*L → ∀ r : O ⧸ I,
    |((zone D I r).card:ℝ) - expectation D I| ≤ loss L 53 * expectation D I

theorem tile_card (L : ℝ) (x : R) : (tile L x).card = (widthN L)^2 := by
  rw [tile,card_image_of_injective _ (add_right_injective _),square,size_box]

theorem zone_tile (x : R) (L : ℝ) (r : O ⧸ I) :
    (zone (tile L x) I r).card = (fibre I (r-red I x) 0 (widthN L)).card := by
  have he : zone (tile L x) I r =
      (fibre I (r-red I x) 0 (widthN L)).image (x+·) := by
    ext a
    simp only [zone,mem_filter,tile,mem_image,square,fibre]
    constructor
    · rintro ⟨⟨b,hb,rfl⟩,he⟩
      rw [map_add] at he
      exact ⟨b,⟨hb,eq_sub_of_add_eq (by rwa [add_comm])⟩,rfl⟩
    rintro ⟨b,⟨hb,he⟩,rfl⟩
    exact ⟨⟨b,hb,rfl⟩,by rw [map_add,he,add_sub_cancel]⟩
  rw [he,card_image_of_injective _ (add_right_injective _)]

theorem all_flat : ∀ᶠ L in atTop, ∀ x, Flat (tile L x) L := by
  filter_upwards [eventually_ge_atTop (10000:ℝ),
    loss_small 54 (2/1000) (by norm_num)] with L hL h x I hi hb r
  obtain ⟨_,hn,_⟩ := width_bounds hL
  have hp : 0 < L := by linarith
  have he : 252 * sqrt I.absNorm ≤ loss L 53 * widthN L := by
    have hs : sqrt I.absNorm ≤ exp (3965/1000*L) := by
      rw [sqrt_le_iff,sq,← exp_add,show 3965/1000*L+3965/1000*L=793/100*L by ring]
      exact ⟨(exp_pos _).le,(ell_le hi).mp hb⟩
    have ha : exp (3965/1000*L) ≤ loss L 54 * exp (3967/1000*L) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right h (exp_pos _).le)
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith)
    have ha' := (hs.trans ha).trans (mul_le_mul_of_nonneg_left hn (loss_pos ..).le)
    rw [← loss_rule L 53 hp,show (53:ℕ)+1 = 54 from rfl]
    linarith [mul_le_mul_of_nonneg_right (show 504 ≤ L by linarith)
      (mul_nonneg (loss_pos L 54).le (Nat.cast_nonneg (α:=ℝ) (widthN L)))]
  have hh := area_error hi (r-red I x) 0 (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by simp) (Real.log_nonneg (by linarith)))) he
  have hv := mass_pos hi
  rw [expectation,tile_card,zone_tile,Nat.cast_pow]
  apply (mul_le_mul_iff_right₀ hv).mp
  rw [← abs_of_pos hv,← abs_mul,abs_of_pos hv,mul_sub,mul_left_comm (mass I) (loss L 53),
    show mass I * ((widthN L:ℝ)^2 * invN I) = (widthN L:ℝ)^2 by
      rw [invN,mul_left_comm,mul_inv_cancel₀ hv.ne',mul_one]]
  exact hh

theorem square_size (hL : 10000 ≤ L) : 0 < ((square L).card:ℝ) := by
  rw [square,size_box,Nat.cast_pow]
  exact pow_pos (Nat.cast_pos.mpr (width_bounds hL).1) _

variable (D : Finset R)

theorem average_upper (f : R → ℝ) (hf : ∀ a, 0 ≤ f a) (hL : 100000 ≤ L)
    {y : ℝ} (hu : ∀ x ∈ disk (middle L), (∑ a ∈ tile L x, f a) ≤ (widthN L:ℝ)^2*y) :
    (∑ a ∈ disk (radius L), f a) ≤ ((disk (middle L)).card:ℝ)*y := by
  have ht := sum_le_sum hu
  simp only [tile,sum_image (add_right_injective _).injOn,sum_const,nsmul_eq_mul] at ht
  rw [sum_comm] at ht
  apply (mul_le_mul_iff_right₀ (square_size (by linarith : 10000 ≤ L))).mp
  calc
    _ = ∑ _u ∈ square L, ∑ a ∈ disk (radius L), f a := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ u ∈ square L, ∑ a ∈ disk (middle L), f (a+u) := by
      refine sum_le_sum fun u hu => sum_le_sum_of_injOn (· - u)
        (fun _ _ _ _ he => sub_left_inj.mp he) ?_ (fun a _ => by simp) (fun _ _ _ => hf _)
      intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact inner_shift ha (tiny_shifts hL hu)
    _ ≤ _ := by apply ht.trans;rw [square,size_box,Nat.cast_pow];exact le_of_eq (by ring)

theorem average_lower (f : R → ℝ) (hf : ∀ a, 0 ≤ f a) (hL : 100000 ≤ L)
    {y : ℝ} (hu : ∀ x ∈ disk (middle L), (widthN L:ℝ)^2*y ≤ ∑ a ∈ tile L x, f a) :
    ((disk (middle L)).card:ℝ)*y ≤ ∑ a ∈ disk (outer L), f a := by
  have ht := sum_le_sum hu
  simp only [tile,sum_image (add_right_injective _).injOn,sum_const,nsmul_eq_mul] at ht
  rw [sum_comm] at ht
  apply (mul_le_mul_iff_right₀ (square_size (by linarith : 10000 ≤ L))).mp
  calc
    _ ≤ ∑ u ∈ square L, ∑ a ∈ disk (middle L), f (a+u) := by
      apply le_trans _ ht
      rw [square,size_box,Nat.cast_pow];exact le_of_eq (by ring)
    _ ≤ ∑ _u ∈ square L, ∑ a ∈ disk (outer L), f a := by
      refine sum_le_sum fun u hu => sum_le_sum_of_injOn (· + u)
        (fun _ _ _ _ he => add_right_cancel he) ?_ (fun a _ => le_rfl) (fun _ _ _ => hf _)
      intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact outer_shift ha (tiny_shifts hL hu)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Pattern.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Mine41 Real Residues

variable {I J p H : Idl} {B L X : ℝ} {a b z r : R} {s : Finset Idl}


variable {D : Finset R} {m : Idl → R → Prop} {f : Idl → ℝ} {k : ℕ}

def Branches (m : Idl → R → Prop) (k : ℕ) (p : Idl) : Prop :=
  ∀ D : Finset R, ∀ I : Idl, IsCoprime I p → ∀ (r : O ⧸ I) (s : Finset Idl),
    ∃ v : Fin k → O ⧸ (I*p),
      tally (zone D I r) m (insert p s) =
        ∑ j, tally (zone D (I*p) (v j)) m s

theorem simple_branch (p : Idl) : Branches divides 1 p := by
  intro D I hc r s
  obtain ⟨u,hu⟩ := crt hc r 0
  refine ⟨fun _ => u,?_⟩
  rw [Fin.sum_univ_one]
  unfold tally
  congr 2
  ext a
  simp only [mem_filter,zone,hu,allHit,forall_mem_insert,divides,and_assoc]

theorem double_branch (hz : red p z ≠ 0) : Branches (mark z) 2 p := by
  intro D I hc r s
  obtain ⟨u,hu⟩ := crt hc r 0
  obtain ⟨v,hv⟩ := crt hc r (red p z)
  refine ⟨![u,v],?_⟩
  rw [Fin.sum_univ_two]
  change tally _ _ _ = tally (zone D (I*p) u) _ _ + tally (zone D (I*p) v) _ _
  unfold tally
  have hd : Disjoint ((zone D (I*p) u).filter (allHit (mark z) s))
      ((zone D (I*p) v).filter (allHit (mark z) s)) := by
    rw [disjoint_left]
    intro a ha ha'
    have h₁ := ((hu a).mp (mem_zone.mp (mem_filter.mp ha).1).2).2
    have h₂ := ((hv a).mp (mem_zone.mp (mem_filter.mp ha').1).2).2
    exact hz (h₂.symm.trans h₁)
  rw [← Nat.cast_add,← card_union_of_disjoint hd]
  congr 2
  ext a
  simp only [mem_filter,zone,mem_union,hu,hv,allHit,forall_mem_insert,mark]
  tauto

theorem Flat.tally (h : Flat D L)
    (hp : ∀ p ∈ s, Prime p ∧ Branches m k p ∧ f p = k * invN p)
    (hi : I ≠ 0) (hc : ∀ p ∈ s, IsCoprime I p)
    (hb : ell I + wt ell s ≤ 793/100*L) (r : O ⧸ I) :
    |Mine41.tally (zone D I r) m s - expectation D I * coeff f s| ≤
      loss L 53 * expectation D I * coeff f s := by
  induction s using Finset.induction_on generalizing I with
  | empty =>
    rw [tally_empty,coeff,prod_empty,mul_one,mul_one]
    exact h hi (by simpa [wt] using hb) r
  | @insert p s hn ih =>
    obtain ⟨hp',hm,hf⟩ := hp p (mem_insert_self _ _)
    obtain ⟨u,he⟩ := hm D I (hc p (mem_insert_self _ _)) r s
    have hs := fun q (hq : q ∈ s) => hp q (mem_insert_of_mem hq)
    have ht : ∀ q ∈ s, IsCoprime (I*p) q := fun q hq =>
      (hc q (mem_insert_of_mem hq)).mul_left
        (coprime_distinct hp' (hs q hq).1 (by rintro rfl;exact hn hq))
    have hu : ell (I*p) + wt ell s ≤ 793/100*L := by
      rw [ell_mul hi hp'.ne_zero,add_assoc]
      rwa [wt,sum_insert hn] at hb
    have ih' := ih hs (mul_ne_zero hi hp'.ne_zero) ht hu
    have key : expectation D I * coeff f (insert p s) =
        k * (expectation D (I*p) * coeff f s) := by
      rw [coeff_insert _ hn,hf,expectation,expectation,invN_mul]
      ring
    rw [he,mul_assoc (loss L 53),key]
    have hl := (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (s:=univ) (fun j _ => ih' (u j)))
    rw [sum_sub_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      nsmul_eq_mul] at hl
    exact hl.trans_eq (by ring)

theorem Flat.level (h : Flat D L)
    (hp : ∀ p ∈ s, Prime p ∧ Branches m k p ∧ f p = k * invN p)
    (hi : I ≠ 0) (hc : ∀ p ∈ s, IsCoprime I p)
    (hb : ell I ≤ 1/100*L) (r : O ⧸ I) :
    Level (zone D I r) m ell f s (expectation D I) (loss L 53) (792/100*L) :=
  fun _ hd hw => h.tally (fun p h => hp p (hd h)) hi (fun p h => hc p (hd h))
    (by linarith) r

end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Samples.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Mine41 Real Residues

variable {I J p H : Idl} {B L X : ℝ} {a b z r : R} {s : Finset Idl}


open Sieve

def strip (D : Finset R) (H : Idl) (r : R) (B L : ℝ) (m : Idl → R → Prop) :=
  (zone D H (red H r)).filter (safe m (band B L))

def solo (H : Idl) (r : R) (B L : ℝ) := strip (disk (radius L)) H r B L divides
def duo (H : Idl) (r z : R) (B L : ℝ) := strip (disk (outer L)) H r B L (mark z)

def mainTerm (H : Idl) (B L : ℝ) :=
  expectation (disk (middle L)) H * V invN (band B L)

def jointTerm (H : Idl) (B L : ℝ) := mainTerm H B L * V freq (band B L)

theorem joint_eq (H : Idl) (B L : ℝ) :
    jointTerm H B L = expectation (disk (middle L)) H * factor B L := by
  rw [jointTerm,mainTerm,mul_assoc,v_ident _ (primes_band B L),factor]

theorem main_pos (hi : H ≠ 0) (hb : 2 ≤ B) (L : ℝ) : 0 < mainTerm H B L :=
  mul_pos (mul_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨_,zero_disk _⟩)) (invN_pos hi))
    (half_dim.regular hb L).V_pos

theorem joint_pos (hi : H ≠ 0) (hb : 2 ≤ B) (L : ℝ) : 0 < jointTerm H B L :=
  mul_pos (main_pos hi hb L) (switched_dim.regular hb L).V_pos

theorem mem_solo : a ∈ solo H r B L ↔
    a ∈ disk (radius L) ∧ red H a = red H r ∧ Avoid (band B L) (prin a) := by
  simp only [solo,strip,mem_filter,zone,safe,divides,Avoid,red_iff_dvd,and_assoc]

theorem safe_mark (z a : R) (s : Finset Idl) :
    safe (mark z) s a ↔ Avoid s (prin a) ∧ Avoid s (prin (z-a)) := by
  simp only [safe,Avoid,mark_iff,not_or,forall_and]

theorem mem_duo : a ∈ duo H r z B L ↔ a ∈ disk (outer L) ∧
    red H a = red H r ∧ Avoid (band B L) (prin a) ∧ Avoid (band B L) (prin (z-a)) := by
  rw [duo,strip,mem_filter,mem_zone,safe_mark,and_assoc]

def checkPoint (H : Idl) (r : R) (B L : ℝ) (m : Idl → R → Prop) (a : R) :=
  bit (red H a = red H r ∧ safe m (band B L) a)

theorem check_sum (D : Finset R) (H : Idl) (r : R) (B L : ℝ) (m : Idl → R → Prop) :
    (∑ a ∈ D, checkPoint H r B L m a) =
      survivors (zone D H (red H r)) m (band B L) := by
  rw [survivors,zone,filter_filter,← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  unfold checkPoint bit
  by_cases he : red H x = red H r ∧ safe m (band B L) x <;> simp [he]

structure Local (H : Idl) (B L : ℝ) : Prop where
  source : Sieve.Base B
  nz : H ≠ 0
  low : Below B H
  big : 100000 ≤ L
  size : ell H ≤ 1/100*L
  flat : ∀ x, Flat (tile L x) L

theorem local_ok (h : Sieve.Base B) (hi : H ≠ 0) (hc : Below B H) :
    ∀ᶠ L in atTop, Local H B L := by
  filter_upwards [all_flat,eventually_ge_atTop (100000:ℝ),eventually_ge_atTop (100*ell H)]
    with L hL hl hh
  exact ⟨h,hi,hc,hl,by linarith,hL⟩

theorem Local.coprime (h : Local H B L) (p) (hp : p ∈ band B L) : IsCoprime H p :=
  (h.low.coprime (band_rough hp) le_rfl).symm

theorem tile_formula (x : R) (L : ℝ) (H : Idl) :
    expectation (tile L x) H = (widthN L:ℝ)^2 * invN H := by
  rw [expectation,tile_card,Nat.cast_pow]

theorem Local.solo (h : Local H B L) (r : R) :
    ((Irred30.solo H r B L).card:ℝ) ≤ mainTerm H B L * (10005/10000) := by
  let y := invN H * V invN (band B L) * (10005/10000)
  have he := average_upper (checkPoint H r B L divides) (fun _ => bit_nonneg _) h.big (y:=y)
  simp only [check_sum] at he
  have hh : mainTerm H B L * (10005/10000) = ((disk (middle L)).card:ℝ)*y := by
    unfold y mainTerm expectation;ring
  rw [hh]
  apply he
  intro x _
  have hl := (h.flat x).level (k:=1) (f:=invN) (m:=divides)
    (fun p hp => ⟨(mem_band.mp hp).1,simple_branch _,by norm_num⟩) h.nz h.coprime h.size (red H r)
  have hq := lattice_ok h.source half_dim (by linarith [h.big])
    (mul_nonneg (Nat.cast_nonneg _) (invN_nonneg _)) hl h.source.single
  rw [tile_card,Nat.cast_pow] at hq
  unfold y
  linarith

theorem Local.duo (h : Local H B L) (hz : Good (band B L) z) (r : R) :
    jointTerm H B L * (9779/10000) ≤ ((Irred30.duo H r z B L).card:ℝ) := by
  let y := invN H * V g (band B L) * (9779/10000)
  have he := average_lower (checkPoint H r B L (mark z)) (fun _ => bit_nonneg _) h.big (y:=y)
  simp only [check_sum] at he
  have hh : jointTerm H B L * (9779/10000) = ((disk (middle L)).card:ℝ)*y := by
    rw [joint_eq]
    unfold y factor expectation;ring
  rw [hh]
  apply he
  intro x _
  have hl := (h.flat x).level (k:=2) (f:=g) (m:=mark z)
    (fun p hp => ⟨(mem_band.mp hp).1,double_branch (hz p hp),by norm_num [g]⟩)
    h.nz h.coprime h.size (red H r)
  have hq := lattice_ok h.source double_dim (by linarith [h.big])
    (mul_nonneg (Nat.cast_nonneg _) (invN_nonneg _)) hl h.source.joint
  rw [tile_card,Nat.cast_pow] at hq
  unfold y
  linarith

end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Surplus.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Mine41 Real Residues

variable {I J p H : Idl} {B L X : ℝ} {a b z r : R} {s : Finset Idl}


open Sums

theorem allowance_pos (u : Bool) : 0 < allowance u := by cases u <;> norm_num [allowance]

theorem budget_bound {u : Bool} {c : ℝ} (hs : Sound L) (hc : 0 ≤ c)
    {f w : Idl → ℝ} {T : Finset Idl} (ht : T ⊆ lot L) (ha : ∀ J ∈ T, ¬Favor u J)
    (hf : ∀ J ∈ lot L, 0 ≤ f J)
    (hu : ∀ J ∈ lot L, f J ≤ 1001/1000*c * invN J)
    (hl : ∀ J ∈ core L u, 999/1000*c * invN J ≤ f J)
    (hw : ∀ J ∈ T, w J ≤ f J + 2/1000*c * invN J) :
    (∑ J ∈ T, w J) ≤ allowance u * ∑ J ∈ lot L, f J := by
  have hd : Disjoint T (core L u) :=
    disjoint_left.mpr fun J hj he => ha _ hj (mem_filter.mp he).2.1
  have hm := sum_le_sum hw
  have hm' := sum_le_sum hu
  have hm'' := sum_le_sum hl
  rw [sum_add_distrib,← mul_sum] at hm
  rw [← mul_sum] at hm' hm''
  have hsum : (∑ J ∈ T, f J) + (∑ J ∈ core L u, f J) ≤ ∑ J ∈ lot L, f J := by
    rw [← sum_union hd]
    exact sum_le_sum_of_subset_of_nonneg (union_subset ht (filter_subset _ _)) fun j hj _ => hf j hj
  have he : (∑ J ∈ T, invN J) ≤ ∑ J ∈ lot L, invN J :=
    sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => invN_nonneg _
  have h₁ := mul_le_mul_of_nonneg_left he hc
  have h₂ := mul_le_mul_of_nonneg_left (hs.enough u) hc
  have h₃ := mul_nonneg hc (sum_nonneg (s:=lot L) fun j _ => invN_nonneg j)
  cases u <;> norm_num [allowance] at h₂ ⊢ <;> linarith

open MaynardFiniteRay

def source (F D : Idl) (L : ℝ) := residueDensity D * (radius L * invN F)
def limitLog (F J : Idl) (L : ℝ) := 794/100*L - ell F - ell J
def topLog (F J : Idl) (L : ℝ) := log (extent L) - ell F - ell J

namespace Channel

variable {F D : Idl}

theorem source_pos (h : Channel F D r) (L : ℝ) : 0 < source F D L :=
  mul_pos (residueDensity_bounds h.modulus).1 (mul_pos (radius_pos _) (invN_pos h.fixed))

theorem exp_limit (hF : F ≠ 0) (hJ : J ≠ 0) (L : ℝ) :
    exp (limitLog F J L) = radius L * invN F * invN J := by
  rw [limitLog,exp_sub,exp_sub,exp_ell hF,exp_ell hJ,div_eq_mul_inv,div_eq_mul_inv]
  rfl

theorem exp_top (hF : F ≠ 0) (hJ : J ≠ 0) (L : ℝ) :
    exp (topLog F J L) = extent L * invN F * invN J := by
  rw [topLog,exp_sub,exp_sub,exp_log (extent_pos _),exp_ell hF,exp_ell hJ,
    div_eq_mul_inv,div_eq_mul_inv]
  rfl

def pay (F D : Idl) (r : R) (L : ℝ) (J : Idl) :=
  window F D r J L (max L (limitLog F J L))

theorem window_nonneg (F D : Idl) (r : R) (J : Idl) (L m : ℝ) :
    0 ≤ window F D r J L m := by
  exact sum_nonneg fun p hp => mul_nonneg (ell_pos (mem_band.mp hp).1).le
    (sum_nonneg fun _ _ => by split <;> norm_num)

theorem pay_nonneg (F D : Idl) (r : R) (L : ℝ) (J : Idl) : 0 ≤ pay F D r L J :=
  window_nonneg ..

end Channel
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Windows.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Bool} {T : Finset Idl}


open Channel

structure Stage (F D : Idl) (r : R) (B L : ℝ) : Prop where
  line : Channel F D r
  small : ell F ≤ 1
  data : Local (F*D) B L
  large : B ≤ L
  sound : Sound L
  law : Channel.Ready F D L
  ray : ∀ ⦃J⦄, Rough L J → ∀ m : ℝ, L ≤ m →
    |window F D r J L m - residueDensity D * (exp m - exp L)| ≤
      residueDensity D * exp m / 10000

theorem stage (h : Channel F D r) (hb : Sieve.Base B) (hf : ell F ≤ 1)
    (hd : Below B (F*D)) : ∀ᶠ L in atTop, Stage F D r B L := by
  have hp := (residueDensity_bounds h.modulus).1
  filter_upwards [local_ok hb h.full hd,eventually_ge_atTop B,sound,Channel.ready F D,
    accurate 1 (by norm_num : (0:ℝ) ≤ 1),eventually_ge_atTop (mass D),
      eventually_ge_atTop (10000/residueDensity D)] with L h₁ h₂ h₃ h₄ h₅ h₆ h₇
  refine ⟨h,hf,h₁,h₂,h₃,h₄,?_⟩
  intro J hj m hm
  have hL := h₃.pos
  have hD : mass D ≤ exp (1*log L) := by rwa [one_mul,exp_log hL]
  apply (h₅ m hm h hD hj.1 ((hd.sub (dvd_mul_left ..)).coprime hj h₂)).trans
  have he : loss L 1 ≤ residueDensity D / 10000 := by
    rw [loss,Nat.cast_one,neg_one_mul,exp_neg,exp_log hL,← one_div]
    rw [div_le_div_iff₀ hL (by norm_num)]
    rw [div_le_iff₀ hp] at h₇
    linarith
  linarith [mul_le_mul_of_nonneg_left he (exp_pos m).le]

namespace Stage

theorem pow_limit (h : Stage F D r B L) (hj : Rough L J) :
    residueDensity D * exp (limitLog F J L) = source F D L * invN J := by
  rw [exp_limit h.line.fixed hj.1,source,mul_assoc (residueDensity D)]

theorem sky (h : Stage F D r B L) (hj : Rough L J) :
    pay F D r L J ≤ 1001/1000 * source F D L * invN J := by
  have he := h.pow_limit hj
  have hv := (residueDensity_bounds h.line.modulus).1
  unfold pay
  rcases le_total L (limitLog F J L) with hm|hm
  · have hh := (abs_le.mp (h.ray hj _ hm)).2
    rw [max_eq_right hm]
    linarith [mul_pos hv (exp_pos L),mul_pos hv (exp_pos (limitLog F J L))]
  rw [max_eq_left hm,window,band_empty le_rfl,sum_empty]
  exact mul_nonneg (mul_nonneg (by norm_num) (h.line.source_pos _).le) (invN_nonneg _)

theorem floor (h : Stage F D r B L) (hj : Rough L J) (hb : ell J ≤ 693/100*L) :
    999/1000 * source F D L * invN J ≤ pay F D r L J := by
  have he := h.pow_limit hj
  have hv := (residueDensity_bounds h.line.modulus).1
  have hm : L + 10 ≤ limitLog F J L := by unfold limitLog;linarith [h.small,h.data.big]
  have hh := (abs_le.mp (h.ray hj _ (show L ≤ limitLog F J L by linarith))).1
  have hx : (2000:ℝ) ≤ exp 10 := by
    have hy := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 10
    rw [← exp_nat_mul] at hy
    norm_num at hy
    linarith
  have hz := (mul_le_mul_of_nonneg_left hx (exp_pos L).le).trans
    ((exp_add L 10).ge.trans (exp_le_exp.mpr hm))
  rw [pay,max_eq_right (by linarith : L ≤ limitLog F J L)]
  linarith [mul_le_mul_of_nonneg_left hz hv.le,mul_pos hv (exp_pos L)]

theorem widen (h : Stage F D r B L) (hj : Rough L J) (hm : L ≤ m)
    (hm' : exp m ≤ 1001/1000 * exp (limitLog F J L)) :
    window F D r J L m ≤ pay F D r L J + 2/1000 * source F D L * invN J := by
  have he := h.pow_limit hj
  have hv := (residueDensity_bounds h.line.modulus).1
  have hu := (abs_le.mp (h.ray hj _ hm)).2
  have hi := mul_le_mul_of_nonneg_left hm' hv.le
  have hp := mul_pos hv (exp_pos (limitLog F J L))
  rcases le_total L (limitLog F J L) with h₁|h₁
  · have hl := (abs_le.mp (h.ray hj _ h₁)).1
    rw [pay,max_eq_right h₁]
    linarith
  linarith [pay_nonneg F D r L J,mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₁) hv.le]

theorem savings (h : Stage F D r B L) (ht : T ⊆ lot L) (ha : ∀ J ∈ T, ¬ Favor u J)
    {v : Idl → ℝ} (hv : ∀ J ∈ T, L ≤ v J)
    (hx : ∀ J ∈ T, exp (v J) ≤ 1001/1000 * exp (limitLog F J L)) :
    (∑ J ∈ T, window F D r J L (v J)) ≤ allowance u * ∑ J ∈ lot L, pay F D r L J := by
  refine budget_bound h.sound (h.line.source_pos _).le ht ha
    (fun _ _ => pay_nonneg ..) (fun _ hj => h.sky (lot_rough hj)) ?_ ?_
  · exact fun _ hj => h.floor (lot_rough (mem_filter.mp hj).1) (mem_filter.mp hj).2.2
  exact fun J hj => h.widen (lot_rough (ht hj)) (hv J hj) (hx J hj)

end Stage
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Tickets.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Bool} {T : Finset Idl}


open Channel

abbrev Pick := Σ _ : Idl, Idl
def entry (F : Idl) (t : Pick) := t.2 * (F*t.1)
def tickets (L : ℝ) (T : Finset Idl) (v : Idl → ℝ) :=
  T.sigma (fun J => band L (v J))

def occurrences (F : Idl) (U : Finset Pick) (a : R) :=
  U.filter (fun t => prin a = entry F t)
def totalLog (F : Idl) (U : Finset Pick) (a : R) :=
  ∑ t ∈ occurrences F U a, ell t.2
def income (F D : Idl) (r : R) (U : Finset Pick) (f : R → ℝ) :=
  ∑ t ∈ U, ell t.2 * inClass (F*D) r (entry F t) f

variable {U : Finset Pick} {s : Finset R} {v : Idl → ℝ} {t : Pick}

theorem ticket_prime (h : t ∈ tickets L T v) : Prime t.2 :=
  (mem_band.mp (mem_sigma.mp h).2).1

theorem log_sum (s : Finset R) (F : Idl) (U : Finset Pick) :
    ∑ a ∈ s, totalLog F U a =
      ∑ t ∈ U, ell t.2 * ((s ∩ gens (entry F t)).card:ℝ) := by
  have he (t : Pick) :
      (s.filter (fun a => prin a = entry F t)) = s ∩ gens (entry F t) := by
    ext x
    rw [mem_filter,mem_inter,mem_gens]
  unfold totalLog occurrences
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,he,mul_comm]

theorem income_le (h : ∀ t ∈ U, Prime t.2)
    (hs : ∀ t ∈ U, ∀ a ∈ gens (entry F t), red (F*D) a = red (F*D) r → a ∈ s) :
    income F D r U (fun _ => 1) ≤ ∑ a ∈ s, totalLog F U a := by
  rw [log_sum]
  apply sum_le_sum
  intro t ht
  apply mul_le_mul_of_nonneg_left _ (ell_pos (h t ht)).le
  change inClass (F*D) r (entry F t) (fun _ => 1) ≤ _
  rw [inClass,sum_boole]
  exact Nat.cast_le.mpr (card_le_card fun x hx => mem_inter.mpr
    ⟨hs t ht x (mem_filter.mp hx).1 (mem_filter.mp hx).2,(mem_filter.mp hx).1⟩)

theorem le_income (h : ∀ t ∈ U, Prime t.2)
    {f : R → ℝ} (hf : ∀ a, 0 ≤ f a)
    (hs : ∀ a ∈ s, red (F*D) a = red (F*D) r ∧ f a = 1) :
    (∑ a ∈ s, totalLog F U a) ≤ income F D r U f := by
  rw [log_sum]
  refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (ell_pos (h t ht)).le
  calc
    _ = ∑ _x ∈ s ∩ gens (entry F t), (1:ℝ) := by simp
    _ = ∑ x ∈ s ∩ gens (entry F t), (if red (F*D) x = red (F*D) r then f x else 0) := by
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨hr,hx⟩ := hs _ (mem_inter.mp hx).1
      rw [ite_eq_left hr,hx]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right fun x _ _ =>
      by split;exact hf _;exact le_rfl

theorem md_dvd {q : Finset Idl} (hq : Primes q) (h : ∀ p ∈ q, p ∣ I) :
    md q ∣ I :=
  Finset.prod_dvd_of_coprime (s:=id)
    (fun _ hp _ hp' hn => coprime_distinct (hq _ hp) (hq _ hp') hn) h

theorem log_total_le (hf : F ≠ 0) (h : ∀ t ∈ U, Prime t.2)
    (hI : prin a ≠ 0) : totalLog F U a ≤ ell (prin a) := by
  have hi : Set.InjOn (fun t : Pick => t.2) (occurrences F U a) := by
    rintro ⟨j,p⟩ hp ⟨k,q⟩ hq (e : p=q)
    subst q
    have he : p*(F*j) = p*(F*k) := (mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2
    have := mul_left_cancel₀ hf (mul_left_cancel₀ (h _ (mem_filter.mp hp).1).ne_zero he)
    subst k
    rfl
  let q := (occurrences F U a).image (fun t : Pick => t.2)
  have hq : Primes q := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact h t (mem_filter.mp ht).1
  have hd : md q ∣ prin a := by
    refine md_dvd hq ?_
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    rw [(mem_filter.mp ht).2]
    exact dvd_mul_right ..
  have hb := ell_mono hd hI
  rw [md_log hq] at hb
  unfold q at hb
  rwa [sum_image hi] at hb

theorem distributed (F D : Idl) (r : R) (T : Finset Idl) (v : Idl → ℝ) (L : ℝ) :
    income F D r (tickets L T v) (fun _ => 1) = ∑ J ∈ T, window F D r J L (v J) := by
  rw [income,tickets,sum_sigma]
  rfl

end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Marginal.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Bool} {T : Finset Idl}


open Channel

def normalTickets (F : Idl) (L : ℝ) :=
  tickets L (lot L) (fun J => max L (limitLog F J L))

namespace Stage

variable {t : Pick}

theorem proper (h : Stage F D r B L) (ht : t ∈ normalTickets F L) :
    entry F t ≠ 0 ∧ ell (entry F t) ≤ 794/100*L ∧ Avoid (band B L) (entry F t) := by
  obtain ⟨hj,hp⟩ := mem_sigma.mp ht
  have hi := lot_rough hj
  have hq := band_rough hp
  have hf := h.line.fixed
  have hz := mul_ne_zero hf hi.1
  refine ⟨mul_ne_zero hq.1 hz,?_,?_⟩
  · rw [entry,ell_mul hq.1 hz,ell_mul hf hi.1]
    obtain ⟨_,ha,hu⟩ := mem_band.mp hp
    rcases le_max_iff.mp hu with h'|h'
    · exact False.elim (ha.not_ge h')
    unfold limitLog at h'
    linarith
  have he : Avoid (band B L) F := (h.data.low.sub (dvd_mul_right ..)).absent Subset.rfl
  exact Avoid.mul (primes_band B L) (avoid_of_rough hq)
    (Avoid.mul (primes_band B L) he (avoid_of_rough hi))

theorem normal_support (h : Stage F D r B L) (ht : t ∈ normalTickets F L)
    (ha : a ∈ gens (entry F t)) (hr : red (F*D) a = red (F*D) r) :
    a ∈ solo (F*D) r B L := by
  obtain ⟨he,hl,hh⟩ := h.proper ht
  rw [mem_solo,mem_disk (radius_pos _).le,mem_gens.mp ha]
  exact ⟨(ell_le he).mp hl,hr,hh⟩

theorem normal_upper (h : Stage F D r B L) (ha : a ∈ solo (F*D) r B L) :
    totalLog F (normalTickets F L) a ≤ 794/100*L := by
  by_cases he : prin a = 0
  · have hx : occurrences F (normalTickets F L) a = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      obtain ⟨ht,hq⟩ := mem_filter.mp ht
      exact (h.proper ht).1 (hq.symm.trans he)
    rw [totalLog,hx,sum_empty]
    linarith [h.sound.pos]
  exact (log_total_le h.line.fixed (fun _ ht => ticket_prime ht) he).trans
    ((ell_le he).mpr ((mem_disk (radius_pos _).le).mp (mem_solo.mp ha).1))

theorem marginal (h : Stage F D r B L) :
    (∑ J ∈ lot L, pay F D r L J) ≤
      794/100*L*(mainTerm (F*D) B L * (10005/10000)) := by
  have hl : 0 ≤ 794/100*L := by linarith [h.sound.pos]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.data.solo r) hl)
  unfold pay
  rw [← distributed]
  change income F D r (normalTickets F L) (fun _ => 1) ≤ _
  apply le_trans (income_le (fun _ ht => ticket_prime ht)
    (fun _ ht _ ha hr => h.normal_support ht ha hr))
  apply le_trans (sum_le_sum fun _ ha => h.normal_upper ha)
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem mainLower (h : Stage F D r B L) :
    source F D L ≤ 9*L*mainTerm (F*D) B L := by
  have hp := main_pos h.line.full h.data.source.low L
  have hw := h.floor (lot_rough (one_lot L)) (by rw [ell_one];linarith [h.sound.pos])
  rw [invN_one,mul_one] at hw
  have hh : pay F D r L 1 ≤ ∑ J ∈ lot L, pay F D r L J :=
    single_le_sum (fun _ _ => pay_nonneg ..) (one_lot _)
  linarith [hh.trans h.marginal,mul_pos h.sound.pos hp]

end Stage
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Cells.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Bool} {T : Finset Idl}


def rejected (F : Idl) (L : ℝ) (u : Bool) :=
  (lot L).filter (fun J => ¬ Favor u J ∧ L ≤ topLog F J L)

def tag (J : Idl) := ⌊10000*ell J⌋₊
def start (i : ℕ) : ℝ := i/10000
def stop (i : ℕ) : ℝ := start i + 1/10000
def endAt (F : Idl) (L : ℝ) (i : ℕ) := log (extent L) - ell F - start i
def liftMax (F : Idl) (L : ℝ) (J : Idl) := endAt F L (tag J)
def batch (F : Idl) (L : ℝ) (u : Bool) := tickets L (rejected F L u) (liftMax F L)

theorem tag_bounds (h : J ≠ 0) : start (tag J) ≤ ell J ∧ ell J < stop (tag J) := by
  have he := Nat.floor_le (mul_nonneg (show (0:ℝ) ≤ 10000 by norm_num) (ell_nonneg h))
  have hu := Nat.lt_floor_add_one (10000*ell J)
  unfold stop start tag
  constructor <;> linarith

theorem log_extent (L : ℝ) :
    794/100*L ≤ log (extent L) ∧ log (extent L) ≤ 794/100*L+1/2000 := by
  rw [extent,radius,log_mul (by norm_num) (exp_pos _).ne',log_exp]
  have hl := log_nonneg (by norm_num : (1:ℝ) ≤ 10003/10000)
  have hu := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10003/10000)
  constructor <;> linarith

theorem top_le_lift (h : J ≠ 0) : topLog F J L ≤ liftMax F L J :=
  sub_le_sub_left (tag_bounds h).1 _

theorem lift_upper (h : J ≠ 0) (F : Idl) (L : ℝ) :
    exp (liftMax F L J) ≤ 1001/1000 * exp (limitLog F J L) := by
  have he : liftMax F L J ≤ 1/2000 + limitLog F J L := by
    have ht := (tag_bounds h).2
    unfold stop at ht
    unfold liftMax endAt limitLog
    rw [extent,radius,log_mul (by norm_num) (exp_pos _).ne',log_exp]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10003/10000)]
  refine (exp_le_exp.mpr he).trans ?_
  rw [exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [exp_line (by norm_num : (0:ℝ) ≤ 1/2000) (by norm_num)]) (exp_pos _).le

theorem reject_data (hj : J ∈ rejected F L u) :
    J ∈ lot L ∧ Rough L J ∧ ¬ Favor u J ∧ L < ell J ∧ L ≤ liftMax F L J := by
  obtain ⟨hj,hn,he⟩ := mem_filter.mp hj
  have h := lot_rough hj
  exact ⟨hj,h,hn,lot_large hj (fun e => hn (Or.inl e)),he.trans (top_le_lift h.1)⟩

namespace Stage

variable {i : ℕ}

theorem bounds (h : Stage F D r B L) (hi : i ∈ (rejected F L u).image tag) :
    L ≤ endAt F L i ∧ endAt F L i ≤ 10*L ∧ L ≤ stop i ∧
    790/100*L ≤ endAt F L i + stop i ∧ endAt F L i + stop i ≤ 794/100*L+1/1000 := by
  obtain ⟨J,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨_,hr,_,hl,ht⟩ := reject_data hj
  refine ⟨ht,?_,(hl.trans (tag_bounds hr.1).2).le,?_,?_⟩
  · unfold endAt start
    linarith [(log_extent L).2,ell_nonneg h.line.fixed,Nat.cast_nonneg (α:=ℝ) (tag J),h.data.big]
  · unfold endAt stop
    linarith [(log_extent L).1,h.small,h.data.big]
  unfold endAt stop
  linarith [(log_extent L).2,ell_nonneg h.line.fixed]

theorem box_total (h : Stage F D r B L) (hi : i ∈ (rejected F L u).image tag) :
    exp (endAt F L i) * exp (stop i) ≤ 2*radius L := by
  rw [← exp_add]
  apply (exp_le_exp.mpr (h.bounds hi).2.2.2.2).trans
  rw [exp_add,mul_comm,radius]
  exact mul_le_mul_of_nonneg_right (by linarith [exp_line (by norm_num : (0:ℝ) ≤ 1/1000) (by norm_num)]) (exp_pos _).le

theorem batches (h : Stage F D r B L) (u : Bool) :
    (((rejected F L u).image tag).card:ℝ) ≤ L^2 := by
  have hs : (rejected F L u).image tag ⊆ range ⌈90000*L⌉₊ := by
    intro i hi
    have hh := (h.bounds hi).1
    rw [mem_range,Nat.lt_ceil]
    unfold endAt start at hh
    linarith [(log_extent L).2,ell_nonneg h.line.fixed,h.data.big]
  have he := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)
  rw [card_range] at he
  exact he.trans ((Nat.ceil_lt_add_one (show 0 ≤ 90000*L by linarith [h.data.big])).le.trans
    (by nlinarith [h.data.big]))

end Stage
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Payout.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Bool} {T : Finset Idl}


open Channel

def outgoing (B L : ℝ) (z a : R) := bit (safe (meetZ z) (band B L) a)

theorem batch_sum (F D : Idl) (r : R) (L : ℝ) (u : Bool) (f : R → ℝ) :
    income F D r (batch F L u) f =
      ∑ i ∈ (rejected F L u).image tag,
        law F D r ((rejected F L u).filter (fun J => tag J = i)) L (endAt F L i) f := by
  let T := rejected F L u
  rw [income,batch,tickets,sum_sigma,← sum_fibers_eq T (T.image tag) tag _
    (fun J hJ => mem_image_of_mem tag hJ)]
  refine sum_congr rfl fun i hi => ?_
  change _ = pairs _ _ _ _ _ _ _
  rw [pairs]
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J hJ => ?_
  simp only [liftMax,(mem_filter.mp hJ).2,entry]

namespace Stage

theorem batch_sieve (h : Stage F D r B L) (hz : Good (band B L) z) (u : Bool) :
    income F D r (batch F L u) (outgoing B L z) ≤
      income F D r (batch F L u) (fun _ => 1) * V freq (band B L) * (1035/1000) +
      radius L * loss L 20 := by
  let U := (rejected F L u).image tag
  let Z (i : ℕ) := Channel.law F D r ((rejected F L u).filter (fun J => tag J = i)) L (endAt F L i)
  have hl : 2 ≤ L := by linarith [h.data.big]
  have hp := h.sound.pos
  have hh (i) (hi : i ∈ U) : Z i (outgoing B L z) ≤
      Z i (fun _ => 1)* V freq (band B L)*(1035/1000)+ radius L * loss L 22 := by
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := h.bounds hi
    have hr (j) (hj : j ∈ (rejected F L u).filter (fun J => tag J = i)) :=
      (reject_data (mem_filter.mp hj).1).2.1
    have ht (j) (hj : j ∈ (rejected F L u).filter (fun J => tag J = i)) :
        mass j ≤ exp (stop i) := by
      rw [← (mem_filter.mp hj).2]
      exact (ell_le (hr j hj).1).mp (tag_bounds (hr j hj).1).2.le
    apply le_trans (h.line.paid h.law h.large h.data.source h.data.low hz hr ht h₁ h₂ h₃ h₄)
    refine add_le_add le_rfl ?_
    have he := mul_le_mul (h.box_total hi)
      (loss_anti (by linarith : 1 ≤ L) (show 22+1 ≤ 1750 by decide)) (loss_pos _ _).le
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (radius_pos L).le)
    rw [mul_assoc 2] at he
    exact he.trans (loss_pay hp (radius_pos L).le 22 hl)
  rw [batch_sum,batch_sum]
  apply (sum_le_sum hh).trans
  rw [sum_add_distrib,← sum_mul,← sum_mul,sum_const,nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  apply le_trans (mul_le_mul_of_nonneg_right (h.batches u)
    (mul_nonneg (radius_pos _).le (loss_pos _ _).le))
  rw [mul_left_comm,loss_mul hp 2 20]

theorem payout (h : Stage F D r B L) (hz : Good (band B L) z) (u : Bool) :
    income F D r (batch F L u) (outgoing B L z) ≤
      allowance u * (794/100*L*(mainTerm (F*D) B L * (10005/10000))) *
        V freq (band B L) * (1035/1000) + radius L * loss L 20 := by
  apply (h.batch_sieve hz u).trans
  have ht : rejected F L u ⊆ lot L := filter_subset _ _
  have hc := h.savings (u:=u) (v:=liftMax F L) ht
    (fun _ hj => (mem_filter.mp hj).2.1) (fun _ hj => (reject_data hj).2.2.2.2)
    (fun _ hj => lift_upper (lot_rough (ht hj)).1 _ _)
  rw [batch,distributed]
  have hv := (Sieve.switched_dim.regular h.data.source.low L).V_pos
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hc.trans (mul_le_mul_of_nonneg_left h.marginal (allowance_pos u).le)) hv.le)
      (by norm_num)) le_rfl

end Stage
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Atoms.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Bool} {T : Finset Idl}


namespace Atoms

variable {q v : Idl}

theorem one (hp : Prime p) (h : I*J = p) : I = 1 ∨ J = 1 :=
  (hp.irreducible.isUnit_or_isUnit h.symm).imp IsUnit.eq_one IsUnit.eq_one

theorem two_of_dvd (hp : Prime p) (hq : Prime q)
    (h : I*J = p*q) (hd : p ∣ I) : J = 1 ∨ J = q := by
  obtain ⟨K,hK⟩ := hd
  rw [hK,mul_assoc] at h
  have he := mul_left_cancel₀ hp.ne_zero h
  rcases one hq he with h₁|h₁
  · rw [h₁,one_mul] at he
    exact Or.inr he
  exact Or.inl h₁

theorem two (hp : Prime p) (hq : Prime q) (h : I*J = p*q) :
    I = 1 ∨ J = 1 ∨ I = p ∨ I = q := by
  have hd : p ∣ I*J := by rw [h];exact dvd_mul_right ..
  rcases hp.dvd_or_dvd hd with hi|hj
  · rcases two_of_dvd hp hq h hi with h₁|h₁
    · exact Or.inr (Or.inl h₁)
    rw [h₁] at h
    exact Or.inr (Or.inr (Or.inl (mul_right_cancel₀ hq.ne_zero h)))
  rcases two_of_dvd hp hq ((mul_comm ..).trans h) hj with h₁|h₁
  · exact Or.inl h₁
  exact Or.inr (Or.inr (Or.inr h₁))

theorem three_aux (hp : Prime p) (hq : Prime q) (hv : Prime v)
    (hc : cl p ≠ 1) (hd : cl q ≠ 1) (he : cl v ≠ 1)
    (h : prin a * prin b = p*(q*v)) (ha : p ∣ prin a) : IsUnit b := by
  obtain ⟨J,hJ⟩ := ha
  rw [hJ,mul_assoc,mul_comm J] at h
  have ht := mul_left_cancel₀ hp.ne_zero h
  rcases two hq hv ht with h₁|h₁|h₁|h₁
  · exact (prin_unit _).mp h₁
  · rw [h₁,mul_one] at hJ
    exact False.elim (hc ((cl_principal hp.ne_zero).mpr ⟨a,hJ.symm⟩))
  · exact False.elim (hd ((cl_principal hq.ne_zero).mpr ⟨b,h₁.symm⟩))
  exact False.elim (he ((cl_principal hv.ne_zero).mpr ⟨b,h₁.symm⟩))

theorem irred (hp : Prime p) (h : prin a = p*J)
    (hh : ∀ x y, prin x * prin y = p*J → IsUnit x ∨ IsUnit y) : Irreducible a := by
  constructor
  · intro ha
    rw [(prin_unit _).mpr ha] at h
    exact hp.not_isUnit (isUnit_iff_dvd_one.mpr ⟨J,h⟩)
  intro x y he
  exact hh x y (by rw [← prin_mul,← he,h])

theorem nonprincipal (hp : Prime p) (hi : J ≠ 0) (h : prin a = p*J)
    (hc : cl J ≠ 1) : cl p ≠ 1 := by
  intro he
  have hs := cl_mul hp.ne_zero hi
  rw [← h,prin,cl_span,he,one_mul] at hs
  exact hc hs.symm

theorem atom (hp : Prime p) (h : prin a = p) : Irreducible a := by
  refine irred hp (J:=1) (by rw [mul_one,h]) ?_
  intro x y he
  rw [mul_one] at he
  exact (one hp he).imp (prin_unit _).mp (prin_unit _).mp

theorem pair (hp : Prime p) (hq : Prime q) (h : prin a = p*q)
    (hc : cl q ≠ 1) : Irreducible a := by
  have hd := nonprincipal hp hq.ne_zero h hc
  refine irred hp h ?_
  intro x y he
  rcases two hp hq he with h₁|h₁|h₁|h₁
  · exact Or.inl ((prin_unit _).mp h₁)
  · exact Or.inr ((prin_unit _).mp h₁)
  · exact False.elim (hd ((cl_principal hp.ne_zero).mpr ⟨x,h₁.symm⟩))
  exact False.elim (hc ((cl_principal hq.ne_zero).mpr ⟨x,h₁.symm⟩))

theorem triple (hp : Prime p) (hq : Prime q) (hv : Prime v) (h : prin a = p*(q*v))
    (hc : cl q ≠ 1) (hd : cl v ≠ 1) (he : cl (q*v) ≠ 1) : Irreducible a := by
  have ht := nonprincipal hp (mul_ne_zero hq.ne_zero hv.ne_zero) h he
  refine irred hp h ?_
  intro x y hx
  have hu : p ∣ prin x * prin y := by rw [hx];exact dvd_mul_right ..
  rcases hp.dvd_or_dvd hu with hy|hy
  · exact Or.inr (three_aux hp hq hv ht hc hd hx hy)
  exact Or.inl (three_aux hp hq hv ht hc hd ((mul_comm ..).trans hx) hy)

theorem ram_cancel (hj : J ≠ 0) (hc : cl J ≠ cl ram) : cl (ram*J) ≠ 1 := by
  intro h
  have he := cl_mul ram_nz ram_nz
  rw [← sq,ram_sq,cl_span] at he
  rw [cl_mul ram_nz hj] at h
  exact hc (mul_left_cancel (h.trans he))

end Atoms

def Mode (u : Bool) (F : Idl) := F = 1 ∨ (u = false ∧ F = ram)

theorem favor_irred (hf : Mode u F) (hp : Prime p)
    (h : prin a = p*(F*J)) (hs : Favor u J) : Irreducible a := by
  rcases hf with rfl|⟨rfl,rfl⟩
  · rw [one_mul] at h
    rcases hs with rfl|⟨hj,hc,_⟩|⟨_,q,v,hq,hv,rfl,hc,hd,he⟩
    · rw [mul_one] at h
      exact Atoms.atom hp h
    · exact Atoms.pair hp hj h hc
    exact Atoms.triple hp hq hv h hc hd he
  rcases hs with rfl|⟨hj,hc,hd⟩|⟨he,_⟩
  · rw [mul_one] at h
    exact Atoms.pair hp ram_prime h ram_nonprincipal
  · exact Atoms.triple hp ram_prime hj h ram_nonprincipal hc
      (Atoms.ram_cancel hj.ne_zero (hd.resolve_left (by decide)))
  contradiction

end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Representation.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Bool} {T : Finset Idl}


open UniqueFactorizationMonoid

theorem prime_set (h : Squarefree I) : ∃ q : Finset Idl, Primes q ∧ md q = I := by
  have hd := (squarefree_iff_nodup_normalizedFactors h.ne_zero).mp h
  refine ⟨⟨normalizedFactors I,hd⟩,fun _ hp => prime_of_normalized_factor _ hp,?_⟩
  have he := associated_iff_eq.mp (prod_normalizedFactors h.ne_zero)
  rw [md,prod_eq_multiset_prod]
  simpa using he

theorem unclean (hi : I ≠ 0) (h : ¬ Squarefree I) : ∃ p : Idl, Prime p ∧ p*p ∣ I := by
  rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hi] at h
  push Not at h
  obtain ⟨p,hp,hd⟩ := h
  exact ⟨p,irreducible_iff_prime.mp hp,hd⟩

theorem sf_in_lot (hL : 0 < L) (h : Rough L J) (hs : Squarefree J)
    (ht : ell J ≤ 6941/1000*L) : J ∈ lot L := by
  obtain ⟨q,hq,rfl⟩ := prime_set hs
  apply into_lot hL _ ht
  intro p hp
  have hd := (hq.mem (hq _ hp)).mpr hp
  exact mem_band.mpr ⟨hq _ hp,h.2 _ (hq _ hp) hd,
    (ell_mono hd h.1).trans (by linarith)⟩

theorem Rough.sub (h : Rough L I) (hd : J ∣ I) : Rough L J :=
  ⟨ne_zero_of_dvd_ne_zero h.1 hd,fun p hp hx => h.2 p hp (hx.trans hd)⟩

theorem decompose_log (hI : Rough L I) (hF : F ≠ 0)
    (h : prin a = F*I) (ha : a ∈ disk (extent L)) (hp : Prime p) (he : I = p*J) :
    ell p ≤ topLog F J L := by
  have hj := (hI.sub (show J ∣ I by rw [he];exact dvd_mul_left ..)).1
  have hn : prin a ≠ 0 := h.trans_ne (mul_ne_zero hF hI.1)
  have hh := log_le_log (mass_pos hn) ((mem_disk (extent_pos L).le).mp ha)
  change ell (prin a) ≤ _ at hh
  rw [h,ell_mul hF hI.1,he,ell_mul hp.ne_zero hj] at hh
  unfold topLog
  linarith

theorem earns (hL : 100000 ≤ L) (hI : Rough L I) (hs : Squarefree I)
    (hF : F ≠ 0) (hf : Mode u F) (h : prin a = F*I)
    (ha : a ∈ disk (extent L)) (hb : ¬Irreducible a)
    (hp : Prime p) (he : I = p*J) :
    (⟨J,p⟩ : Pick) ∈ occurrences F (batch F L u) a := by
  have hd : J ∣ I := by rw [he];exact dvd_mul_left ..
  have hj := hI.sub hd
  have hx := decompose_log hI hF h ha hp he
  have hh := hI.2 p hp (by rw [he]; exact dvd_mul_right ..)
  have ht : ell J ≤ 6941/1000*L := by
    unfold topLog at hx
    linarith [(log_extent L).2,ell_nonneg hF]
  have hq := sf_in_lot (by linarith) hj (hs.squarefree_of_dvd hd) ht
  have hv : prin a = p*(F*J) := by rw [h,he,mul_left_comm]
  have hr : J ∈ rejected F L u := mem_filter.mpr
    ⟨hq, fun hg => hb (favor_irred hf hp hv hg),hh.le.trans hx⟩
  exact mem_filter.mpr ⟨mem_sigma.mpr ⟨hr,mem_band.mpr
    ⟨hp,hh,hx.trans (top_le_lift hj.1)⟩⟩,hv⟩

theorem earns_total (hL : 100000 ≤ L) (hI : Rough L I) (hs : Squarefree I)
    (hF : F ≠ 0) (hf : Mode u F) (h : prin a = F*I)
    (ha : a ∈ disk (extent L)) (hb : ¬Irreducible a) :
    ell I ≤ totalLog F (batch F L u) a := by
  obtain ⟨q,hq,hq'⟩ := prime_set hs
  conv_lhs => rw [← hq',md_log hq]
  apply sum_le_sum_of_injOn (fun p => (⟨md (q.erase p),p⟩ : Pick))
  · exact fun _ _ _ _ he => congrArg (fun t : Pick => t.2) he
  · intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    apply earns hL hI hs hF hf h ha hb (hq p hp)
    rw [← hq',md,md,mul_prod_erase q (fun x => x) hp]
  · exact fun _ _ => le_rfl
  exact fun _ ht _ => (ell_pos (ticket_prime (mem_filter.mp ht).1)).le

end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Exceptions.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Bool} {T : Finset Idl}


def multiples (I : Idl) (X : ℝ) :=
  (ball (X * invN I)).biUnion fun J => gens (I*J)

def repetitive (L : ℝ) := (band L (8*L)).biUnion fun p => multiples (p*p) (extent L)
def exceptions (L : ℝ) := multiples 1 (exp (7931/1000*L)) ∪ repetitive L

theorem mem_multiples (hx : mass (prin a) ≤ X) (ha : prin a ≠ 0) (hd : I ∣ prin a) :
    a ∈ multiples I X := by
  have hi := ne_zero_of_dvd_ne_zero ha hd
  have hp := mass_pos hi
  have hX := (mass_pos ha).le.trans hx
  obtain ⟨J,hj⟩ := hd
  have hn : J ≠ 0 := fun he => ha (by rw [hj,he,mul_zero])
  rw [hj,mass_mul] at hx
  have he : mass J ≤ X * invN I := by
    rw [invN,← div_eq_mul_inv,le_div_iff₀ hp,mul_comm];exact hx
  exact mem_biUnion.mpr ⟨J,(mem_ball (mul_nonneg hX (invN_nonneg _))).mpr ⟨hn,he⟩,
    mem_gens.mpr hj⟩

theorem card_multiples {C : ℝ}
    (hc : ∀ X : ℝ, 0 ≤ X → ((ball X).card:ℝ) ≤ C*X) (I : Idl) (hx : 0 ≤ X) :
    ((multiples I X).card:ℝ) ≤ 2*C*X*invN I := by
  have hu : (multiples I X).card ≤ ∑ _J ∈ ball (X * invN I), 2 :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => gens_card _)
  rw [sum_const,smul_eq_mul] at hu
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hu
  push_cast at hh
  linarith [hc _ (mul_nonneg hx (invN_nonneg I))]

theorem small_or_clean (hL : 100000 ≤ L) (ha : a ∈ disk (extent L)) (hf : F ≠ 0)
    (hb : ell F ≤ 1) (hi : Rough L I) (he : prin a = F*I) (hu : a ∉ exceptions L) :
    793/100*L ≤ ell I ∧ Squarefree I := by
  have hn := he.trans_ne (mul_ne_zero hf hi.1)
  have hv := (mem_disk (extent_pos _).le).mp ha
  have hl : ell (prin a) = ell F + ell I := by rw [he,ell_mul hf hi.1]
  constructor
  · by_contra! hh
    exact hu (mem_union_left _ (mem_multiples ((ell_le hn).mp (by linarith)) hn (one_dvd _)))
  by_contra hh
  obtain ⟨p,hp,hd⟩ := unclean hi.1 hh
  have hd' := (dvd_mul_right p p).trans hd
  have hi' : I ∣ prin a := by rw [he];exact dvd_mul_left ..
  have h₁ := ell_mono (hd'.trans hi') hn
  have h₂ := log_le_log (mass_pos hn) hv
  change ell (prin a) ≤ _ at h₂
  have hs : p ∈ band L (8*L) := mem_band.mpr
    ⟨hp,hi.2 _ hp hd',by linarith [(log_extent L).2]⟩
  exact hu (mem_union_right _ (mem_biUnion.mpr
    ⟨p,hs,mem_multiples hv hn (hd.trans hi')⟩))

theorem large_inverse (hp : p ∈ band L (8*L)) :
    invN p ≤ exp (-L) := by
  obtain ⟨hp,h,_⟩ := mem_band.mp hp
  rw [exp_neg,invN]
  exact inv_anti₀ (exp_pos _) (by rw [← exp_ell hp.ne_zero];exact exp_le_exp.mpr h.le)

theorem card_repetitive {C : ℝ} (hp : 1 ≤ C)
    (hc : ∀ X : ℝ, 0 ≤ X → ((ball X).card:ℝ) ≤ C*X)
    (hl : (∑ p ∈ band L (8*L), invN p) ≤ 4) :
    ((repetitive L).card:ℝ) ≤ 16*C*radius L*exp (-L) := by
  have hh : (repetitive L).card ≤ ∑ p ∈ band L (8*L), (multiples (p*p) (extent L)).card :=
    card_biUnion_le
  have he := Nat.cast_le (α:=ℝ) |>.mpr hh
  rw [Nat.cast_sum] at he
  have hp' : 0 ≤ C := by linarith
  have hx : extent L ≤ 2*radius L := by unfold extent;linarith [radius_pos L]
  apply he.trans
  calc
    _ ≤ ∑ p ∈ band L (8*L), 2*C*extent L*(exp (-L)*invN p) := by
      refine sum_le_sum fun p h => (card_multiples hc _ (extent_pos _).le).trans ?_
      rw [invN_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (large_inverse h) (invN_nonneg _))
        (mul_nonneg (by positivity) (extent_pos L).le)
    _ = 2*C*extent L*(exp (-L) * ∑ p ∈ band L (8*L), invN p) := by rw [← mul_sum,← mul_sum]
    _ ≤ 2*C*(2*radius L)*(exp (-L)*4) := by
      have h₀ : 0 ≤ ∑ p ∈ band L (8*L), invN p := sum_nonneg fun _ _ => invN_nonneg _
      have h₁ := radius_pos L
      have h₂ := extent_pos L
      gcongr
    _ = _ := by ring

theorem exceptions_small :
    ∀ᶠ L in atTop, ((exceptions L).card:ℝ) ≤ radius L * loss L 20 := by
  obtain ⟨C,hp,hc⟩ := ball_count
  have hh := prime_band (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) ≤ 8)
  have hlog : log ((8:ℝ)/1) < 4 := by
    rw [div_one,log_lt_iff_lt_exp (by norm_num)]
    have hx := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9] : (2:ℝ) ≤ exp 1) 4
    rw [← exp_nat_mul] at hx
    norm_num at hx
    linarith
  filter_upwards [hh.eventually_lt_const hlog,loss_small 21 (9/1000) (by norm_num),
    eventually_ge_atTop (18*C)] with L hL hl h
  rw [one_mul] at hL
  have h₀ := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le (multiples 1 (exp (7931/1000*L)))
    (repetitive L))
  rw [Nat.cast_add] at h₀
  have h₁ := card_multiples hc 1 (exp_pos (7931/1000*L)).le
  rw [invN_one,mul_one] at h₁
  have h₂ := card_repetitive hp hc hL.le
  have h₃ : exp (7931/1000*L) = radius L * exp (-(9/1000)*L) := by
    rw [radius,← exp_add];congr 1;ring
  rw [h₃] at h₁
  have h₄ := (exp_le_exp.mpr (show -L ≤ -(9/1000)*L by linarith)).trans hl
  have h₅ := mul_nonneg (zero_le_one.trans hp) (radius_pos L).le
  apply h₀.trans
  rw [h₃]
  apply le_trans _ (loss_pay (by linarith : 0 < L) (radius_pos L).le 20 h)
  rw [show (20:ℕ)+1 = 21 from rfl]
  linarith [mul_le_mul_of_nonneg_left hl h₅,mul_le_mul_of_nonneg_left h₄ h₅]

end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, BadSide.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Bool} {T : Finset Idl}


def Complete (B : ℝ) (I : Idl) := ∀ p : Idl, Prime p → ell p ≤ B → p ∣ I

theorem Channel.reduce (h : Channel F D r) (hB : 2 ≤ B) (hd : Complete B D)
    (hr : red (F*D) a = red (F*D) r) (hh : Avoid (band B L) (prin a)) :
    ∃ I, prin a = F*I ∧ Rough L I := by
  have same (J : Idl) (hj : J ∣ F*D) : J ∣ prin a ↔ J ∣ prin r := by
    rw [← red_iff_dvd,← red_iff_dvd,red_lower (Ideal.dvd_iff_le.mp hj) hr]
  obtain ⟨I,hi⟩ := (same F (dvd_mul_right ..)).mpr h.common
  have avoid (p : Idl) (hp : Prime p) (he : ell p ≤ B) : ¬ p ∣ I := by
    intro h₁
    have hx := hd _ hp he
    exact h.exactness _ hp hx ((same (F*p) (mul_dvd_mul_left _ hx)).mp
      (by rw [hi];exact mul_dvd_mul_left _ h₁))
  have hn : I ≠ 0 := fun he => avoid _ ram_prime (by linarith [ell_ram]) (by rw [he];simp)
  refine ⟨I,hi,hn,?_⟩
  intro p hp hv
  by_contra! hu
  have hb := lt_of_not_ge fun hh => avoid p hp hh hv
  exact hh p (mem_band.mpr ⟨hp,hb,hu⟩) (hv.trans (by rw [hi];exact dvd_mul_left ..))

def deficient (H : Idl) (r z : R) (B L : ℝ) :=
  (disk (extent L)).filter (fun a => red H a = red H r ∧
    Avoid (band B L) (prin a) ∧ Avoid (band B L) (prin (z-a)) ∧ ¬Irreducible a)

theorem mem_deficient : a ∈ deficient H r z B L ↔
    a ∈ disk (extent L) ∧ red H a = red H r ∧
      Avoid (band B L) (prin a) ∧ Avoid (band B L) (prin (z-a)) ∧ ¬Irreducible a := mem_filter

namespace Stage

theorem weighted_bad (h : Stage F D r B L) (hd : Complete B D) (hf : Mode u F) (z : R) :
    793/100*L*((deficient (F*D) r z B L \ exceptions L).card:ℝ) ≤
      income F D r (batch F L u) (outgoing B L z) := by
  have hl (a) (ha : a ∈ deficient (F*D) r z B L \ exceptions L) :
      793/100*L ≤ totalLog F (batch F L u) a := by
    obtain ⟨ha,he⟩ := mem_sdiff.mp ha
    obtain ⟨ha,hr,hh,_,hb⟩ := mem_deficient.mp ha
    obtain ⟨I,hi,hI⟩ := h.line.reduce h.data.source.low hd hr hh
    obtain ⟨hs,hs'⟩ := small_or_clean h.data.big ha h.line.fixed h.small hI hi he
    exact hs.trans (earns_total h.data.big hI hs' h.line.fixed hf hi ha hb)
  have hs (a) (ha : a ∈ deficient (F*D) r z B L \ exceptions L) :
      red (F*D) a = red (F*D) r ∧ outgoing B L z a = 1 := by
    obtain ⟨_,hr,_,hh,_⟩ := mem_deficient.mp (mem_sdiff.mp ha).1
    exact ⟨hr,bit_yes ((safe_meetZ ..).mpr hh)⟩
  have he := (sum_le_sum hl).trans (le_income (fun _ ht => ticket_prime ht)
    (fun _ => bit_nonneg _) hs)
  rwa [sum_const,nsmul_eq_mul,mul_comm] at he

theorem lower_joint (h : Stage F D r B L) :
    source F D L ≤ 9 * L^5 * jointTerm (F*D) B L := by
  have hm := main_pos h.line.full h.data.source.low L
  have hv := (Sieve.switched_dim.regular h.data.source.low L).V_pos
  have hi := h.data.source.inv Sieve.switched_dim (by linarith [h.data.big] : 1 ≤ L)
  rw [inv_le_iff_one_le_mul₀ hv] at hi
  apply h.mainLower.trans
  rw [jointTerm]
  have hh := mul_le_mul_of_nonneg_left hi (mul_pos h.sound.pos hm).le
  linarith

def Budgeted (F D : Idl) (L : ℝ) :=
  9000 / (residueDensity D * invN F) ≤ L ∧ ((exceptions L).card:ℝ) ≤ radius L * loss L 20

theorem budgeted (F D : Idl) : ∀ᶠ L in atTop, Budgeted F D L :=
  (eventually_ge_atTop _).and exceptions_small

theorem residual (h : Stage F D r B L) (he : Budgeted F D L) :
    radius L * loss L 20 ≤ jointTerm (F*D) B L / 1000 := by
  have hv := joint_pos h.line.full h.data.source.low L
  have hp := h.sound.pos
  have hc := mul_pos (residueDensity_bounds h.line.modulus).1 (invN_pos h.line.fixed)
  have hx := h.lower_joint
  rw [source,show residueDensity D * (radius L * invN F) =
    (residueDensity D * invN F)*radius L by ring] at hx
  have hl := (div_le_iff₀ hc).mp he.1
  have h₁ : 9000 ≤ (residueDensity D * invN F) * L := by linarith
  apply (mul_le_mul_iff_right₀ (mul_pos hc hp)).mp
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (loss_anti (by linarith [h.data.big] : 1 ≤ L) (by decide : 6 ≤ 20)) (radius_pos L).le)
      (mul_pos hc hp).le)
  have ht : L^6 * loss L 6 = 1 := by
    rw [loss_mul hp 6 0]
    simp [loss]
  have hr := mul_le_mul_of_nonneg_right hx (mul_pos hp (loss_pos L 6)).le
  have hs := congrArg (fun y => y * jointTerm (F*D) B L) ht
  linarith [mul_le_mul_of_nonneg_right h₁ hv.le]


theorem deficiency (h : Stage F D r B L) (hd : Complete B D) (hf : Mode u F)
    (he : Budgeted F D L) (hz : Good (band B L) z) :
    ((deficient (F*D) r z B L).card:ℝ) ≤
      (104/100*allowance u+2/1000) * jointTerm (F*D) B L := by
  let S := deficient (F*D) r z B L
  have hw := (h.weighted_bad hd hf z).trans ((h.payout hz u).trans
    (add_le_add le_rfl (h.residual he)))
  have hv := joint_pos h.line.full h.data.source.low L
  have hl := h.sound.pos
  have hs : ((S \ exceptions L).card:ℝ) ≤
      (104/100*allowance u+1/1000)*jointTerm (F*D) B L := by
    apply (mul_le_mul_iff_right₀ hl).mp
    have hi := mul_le_mul_of_nonneg_right h.data.big hv.le
    unfold jointTerm at hi hw hv ⊢
    unfold S
    cases u <;> norm_num [allowance] at hw ⊢ <;> linarith
  have hh : S ⊆ (S \ exceptions L) ∪ exceptions L := by
    intro x hx
    by_cases he : x ∈ exceptions L
    · exact mem_union_right _ he
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,he⟩)
  have hu := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hh).trans (card_union_le _ _))
  rw [Nat.cast_add] at hu
  change (S.card:ℝ) ≤ _
  linarith [he.2.trans (h.residual he)]

end Stage
end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Alignment.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Bool} {T : Finset Idl}


def Aligned (H : Idl) (r : R) (B : ℝ) (u : Bool) : Prop :=
  ∃ F D : Idl, H=F*D ∧ Channel F D r ∧ Complete B D ∧ Mode u F

theorem Complete.not_two (h : Complete B D) (hb : 2 ≤ B) : ¬ D ∣ prin 2 := by
  let q := rootId (0 : ZMod 3) (by decide)
  have hn : q.absNorm = 3 := norm_rootId _ _
  have hp := prime_of_norm (show q.absNorm.Prime by rw [hn];decide)
  have he : ell q ≤ B := by
    rw [ell,mass,hn]
    push_cast
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  intro hd
  have hs := Ideal.absNorm.map_dvd ((h q hp he).trans hd)
  change q.absNorm ∣ (prin 2).absNorm at hs
  rw [hn,prin,map_ofNat,show (Ideal.span {(2:O)}).absNorm = 4 by simpa using norm_int 2] at hs
  exact absurd hs (by decide)

theorem free_line (hn : H ≠ 0) (hb : 2 ≤ B) (ha : Below B H) (hc : Complete B H)
    (hr : ∀ p : Idl, Prime p → ell p ≤ B → ¬p ∣ prin r) (u : Bool) :
    Aligned H r B u := by
  refine ⟨1,H,(one_mul _).symm,⟨one_ne_zero,hn,one_dvd _,?_,hc.not_two hb⟩,
    hc,Or.inl rfl⟩
  intro p hp hd
  rw [one_mul]
  exact hr p hp (ha p hp hd)

theorem pick (z : R) (hb : 2 ≤ B) :
    ∃ (H : Idl) (r : R), H ≠ 0 ∧ Below B H ∧
      Aligned H r B false ∧ Aligned H (z-r) B true := by
  let s := (primes B).erase ram
  let H := modulus s
  let D := ram * md s
  have hs : ∀ p ∈ s, Prime p ∧ p ≠ ram :=
    fun _ hp => ⟨(mem_primes.mp (mem_erase.mp hp).2).1,(mem_erase.mp hp).1⟩
  have hq (p : Idl) (hp : Prime p) (he : ell p ≤ B) (hn : p ≠ ram) : p ∈ s :=
    mem_erase.mpr ⟨hn,mem_primes.mpr ⟨hp,he⟩⟩
  have hn : H ≠ 0 := modulus_nz hs
  have he : H = ram*D := by unfold H D modulus md;rw [sq,mul_assoc]
  have hd : D ∣ H := he.symm ▸ dvd_mul_left D ram
  have hp : Primes s := fun _ h => (hs _ h).1
  have hc : Complete B D := by
    intro p h ht
    by_cases ha : p = ram
    · rw [ha];exact dvd_mul_right ..
    exact ((hp.mem h).mpr (hq _ h ht ha)).trans (dvd_mul_left ..)
  have hc' : Complete B H := fun p h ht => (hc p h ht).trans hd
  have ht : Below B H := by
    intro p h hv
    by_contra! hx
    have hne : p ≠ ram := by rintro rfl; linarith [ell_ram]
    have hu := modulus_coprime hs h hne (fun hc => hx.not_ge (mem_primes.mp
      (mem_erase.mp hc).2).2)
    exact h.not_isUnit (hu.symm.isUnit_of_dvd hv)
  obtain ⟨w,hw⟩ := presieve z hs
  obtain ⟨r,hr⟩ := red_surj H w
  obtain ⟨h₁,h₂,h₃⟩ := hw r hr
  refine ⟨H,r,hn,ht,?_,free_line hn hb ht hc' ?_ true⟩
  · by_cases ha : ram ∣ prin r
    · refine ⟨ram,D,he,⟨ram_nz,ne_zero_of_dvd_ne_zero hn hd,ha,?_,hc.not_two hb⟩,
        hc,Or.inr ⟨rfl,rfl⟩⟩
      intro p h hv hj
      by_cases h' : p = ram
      · rw [h',← sq] at hj
        exact h₁ hj
      exact (h₃ p (hq p h (ht p h (hv.trans hd)) h')).1 ((dvd_mul_left ..).trans hj)
    refine free_line hn hb ht hc' ?_ false
    intro p h hh
    by_cases h' : p = ram
    · rwa [h']
    exact (h₃ p (hq p h hh h')).1
  intro p h hh
  by_cases h' : p = ram
  · rwa [h']
  exact (h₃ p (hq p h hh h')).2

theorem Aligned.bound (h : Aligned H r B u) (hb : Sieve.Base B)
    (hl : Below B H) (hz : prin z ≠ 0) (hz' : ell (prin z) ≤ B) :
    ∀ᶠ L in atTop, ((deficient H r z B L).card:ℝ) ≤
      (104/100*allowance u+2/1000) * jointTerm H B L := by
  obtain ⟨F,D,rfl,hf,hc,hm⟩ := h
  have h₁ : ell F ≤ 1 := by
    rcases hm with rfl|⟨_,rfl⟩
    · rw [ell_one];norm_num
    exact ell_ram.le
  filter_upwards [stage hf hb h₁ hl,Stage.budgeted F D] with L ha he
  exact ha.deficiency hc hm he (Avoid.of_small hz (fun p hp =>
    hz'.trans_lt (mem_band.mp hp).2.1)).good

end Irred30
end
end

section
-- Adapted for the field of discriminant -120 from andrewli06, ed5f9ad1f, Conclusion.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred30

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Bool} {T : Finset Idl}


theorem pigeonhole (hz : ShortShift L z)
    (hl : ((deficient H r z B L).card:ℝ) + (deficient H (z-r) z B L).card <
      (duo H r z B L).card) :
    ∃ u v : R, Irreducible u ∧ Irreducible v ∧ u+v=z := by
  by_contra h
  let S := duo H r z B L
  have h₁ : (S.filter (fun a => ¬Irreducible a)).card ≤
      (deficient H r z B L).card := by
    apply card_le_card
    intro a ha
    obtain ⟨ha,hn⟩ := mem_filter.mp ha
    obtain ⟨ha,hr,hh,ht⟩ := mem_duo.mp ha
    exact mem_deficient.mpr ⟨outer_subset L ha,hr,hh,ht,hn⟩
  have h₂ : (S.filter Irreducible).card ≤ (deficient H (z-r) z B L).card := by
    apply card_le_card_of_injOn (z-·) _ (fun _ _ _ _ he => sub_right_inj.mp he)
    intro a ha
    obtain ⟨ha,hu⟩ := mem_filter.mp ha
    obtain ⟨ha,hr,hh,ht⟩ := mem_duo.mp ha
    refine mem_deficient.mpr ⟨swap_shift ha hz,by rw [map_sub,map_sub,hr],ht,?_,?_⟩
    · rw [sub_sub_cancel];exact hh
    · exact fun hv => h ⟨a,z-a,hu,hv,add_sub_cancel ..⟩
  have ht := add_le_add h₂ h₁
  rw [card_filter_add_card_filter_not] at ht
  have he := Nat.cast_le (α:=ℝ) |>.mpr ht
  rw [Nat.cast_add,add_comm] at he
  exact hl.not_ge he

theorem nonzero_sum (z : R) (hz : z ≠ 0) :
    ∃ u v : R, Irreducible u ∧ Irreducible v ∧ u+v=z := by
  have hn := prin_nz hz
  obtain ⟨B,hb,he⟩ := (Sieve.base.and (eventually_ge_atTop (ell (prin z)))).exists
  obtain ⟨H,r,hH,hl,h₁,h₂⟩ := pick z hb.low
  obtain ⟨L,hL,hz',ha,hc⟩ := ((local_ok hb hH hl).and ((tiny_fixed z).and
    ((h₁.bound hb hl hn he).and (h₂.bound hb hl hn he)))).exists
  have hg : Good (band B L) z :=
    (Avoid.of_small hn (fun _ hp => he.trans_lt (mem_band.mp hp).2.1)).good
  have hd := hL.duo hg r
  have hv := joint_pos hH hb.low L
  apply pigeonhole (H:=H) (r:=r) (B:=B) hz'
  norm_num [allowance] at ha hc
  linarith

theorem representation (z : R) :
    ∃ u v : R, Irreducible u ∧ Irreducible v ∧ u+v=z := by
  by_cases hz : z = 0
  · obtain ⟨a,_,ha,_,_⟩ := nonzero_sum 1 one_ne_zero
    have h : Associated a (-a) := ⟨(-1 : Rˣ),by simp⟩
    exact ⟨a,-a,ha,h.irreducible ha,by rw [add_neg_cancel,hz]⟩
  exact nonzero_sum z hz

end Irred30
end
end
