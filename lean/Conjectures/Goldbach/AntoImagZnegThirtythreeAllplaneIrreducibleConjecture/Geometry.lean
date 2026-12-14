import Mathlib
import Conjectures.Goldbach.AntoImagZnegThirtythreeAllplaneIrreducibleConjecture.JointPrices
import Conjectures.Goldbach.AntoImagZnegThirtythreeAllplaneIrreducibleConjecture.LinearPrices
import Conjectures.Goldbach.AntoImagZnegThirtythreeAllplaneIrreducibleConjecture.Transfer
import Conjectures.Goldbach.AntoImagZnegThirtythreeAllplaneIrreducibleConjecture.Ledger

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, SieveBase.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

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

theorem Base.factor (h : Base B) (hL : 1 ≤ L) : (Irred33.factor B L)⁻¹ ≤ L^4 := by
  suffices ∀ N : ℕ, ∀ M : ℝ, M ≤ N → 1 ≤ M → (Irred33.factor B M)⁻¹ ≤ M^4 from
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
    have hi : (Irred33.factor B M)⁻¹ ≤ 3/2 * (Irred33.factor B (5/6*M))⁻¹ := by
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
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Paid.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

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

end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Circles.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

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
  have hh : mass (prin a) ≤ 34 * (widthN L:ℝ)^2 := by
    rw [mass,norm_cast]
    have h₅ : (a.re:ℝ)^2 ≤ (widthN L:ℝ)^2 :=
      pow_le_pow_left₀ (by exact_mod_cast h₁) (by exact_mod_cast h₂.le) _
    have h₆ : (a.im:ℝ)^2 ≤ (widthN L:ℝ)^2 :=
      pow_le_pow_left₀ (by exact_mod_cast h₃) (by exact_mod_cast h₄.le) _
    linarith
  have h₇ := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (widthN L))
    (width_bounds (by linarith : 10000 ≤ L)).2.2 2
  have h₈ : (10:ℝ)^9 * 34 ≤ exp (6/1000*L) := by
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

end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Buckets.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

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

end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Tiles.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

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

end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Removal.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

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
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Pattern.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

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

end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Inventory.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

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
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Samples.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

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
    ((Irred33.solo H r B L).card:ℝ) ≤ mainTerm H B L * (10005/10000) := by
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
    jointTerm H B L * (9779/10000) ≤ ((Irred33.duo H r z B L).card:ℝ) := by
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

end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Allowed.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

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
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Pairs.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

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
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Surplus.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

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
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Atoms.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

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

end Irred33
end
end
