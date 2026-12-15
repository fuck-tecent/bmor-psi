import Conjectures.Goldbach.PcDigitDiffProjection.Interior

namespace DigitCover.Path
noncomputable section
open Finset

def excess (i : ℕ) := major i ^ 14 - (131/250)^14

theorem diff_pow (x y z : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) (hz : y ≤ z) (n : ℕ) :
    y^n-x^n ≤ (n:ℝ) * z^(n-1) * (y-x) := by
  have hy' := hx.trans hy
  have hz' := hy'.trans hz
  rw [← geom_sum₂_mul, ← geom_sum₂_self]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hy)
  apply sum_le_sum
  intro k _
  gcongr
  exact hy.trans hz

theorem tail_point {i : ℕ} (hi : 32 ≤ i) :
    excess i ≤ 5*((((i:ℝ)-1)⁻¹) - (i:ℝ)⁻¹) := by
  have hh : 32 ≤ (i:ℝ) := by exact_mod_cast hi
  have hp : 0 < (i:ℝ) := by linarith
  have hm : 0 < (i:ℝ)-1 := by linarith
  have he : major i ≤ 63/100 := by
    rw [major,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    nlinarith only [hh,sq_nonneg ((i:ℝ)-32)]
  have h := diff_pow _ _ _ (by norm_num) (major_lb i) he 14
  apply le_trans (b:= 14*(63/100)^13*(major i-131/250))
  · unfold excess
    norm_num at h
    linarith only [h]
  rw [major,add_sub_cancel_left]
  field_simp
  linarith only [hp,sq_nonneg (i:ℝ)]

theorem tail_sum (b : ℕ) (hb : 32 ≤ b) :
    ∑ i ∈ Ico 32 b, excess i ≤ 5/31 := by
  let f := fun n : ℕ => -(((n:ℝ)-1)⁻¹)
  have hv := sum_le_sum (s:=Ico 32 b) (fun i hi => tail_point (mem_Ico.mp hi).1)
  apply hv.trans
  rw [← mul_sum]
  have he (i : ℕ) : (↑i-1:ℝ)⁻¹ - (i:ℝ)⁻¹ = f (i+1) - f i := by
    simp [f]
    ring
  simp_rw [he]
  rw [sum_Ico_sub _ hb]
  have hp : 0 ≤ ((b:ℝ)-1)⁻¹ := inv_nonneg.mpr
    (by linarith [show 32 ≤ (b:ℝ) by exact_mod_cast hb])
  unfold f
  push_cast
  linarith

theorem head_4 : ∑ i ∈ range 4, excess i ≤ (9363:ℝ)/1000 := by
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ]
  norm_num [excess,major]

theorem head_8 : ∑ i ∈ range 8, excess i ≤ (14005:ℝ)/1000 := by
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ]
  apply le_trans (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
    head_4 _) _) _) _)
  norm_num [excess,major]

theorem head_12 : ∑ i ∈ range 12, excess i ≤ (15358:ℝ)/1000 := by
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ]
  apply le_trans (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
    head_8 _) _) _) _)
  norm_num [excess,major]

theorem head_16 : ∑ i ∈ range 16, excess i ≤ (15701:ℝ)/1000 := by
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ]
  apply le_trans (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
    head_12 _) _) _) _)
  norm_num [excess,major]

theorem head_20 : ∑ i ∈ range 20, excess i ≤ (15801:ℝ)/1000 := by
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ]
  apply le_trans (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
    head_16 _) _) _) _)
  norm_num [excess,major]

theorem head_24 : ∑ i ∈ range 24, excess i ≤ (15838:ℝ)/1000 := by
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ]
  apply le_trans (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
    head_20 _) _) _) _)
  norm_num [excess,major]

theorem head_28 : ∑ i ∈ range 28, excess i ≤ (15855:ℝ)/1000 := by
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ]
  apply le_trans (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
    head_24 _) _) _) _)
  norm_num [excess,major]

theorem head_32 : ∑ i ∈ range 32, excess i ≤ (15865:ℝ)/1000 := by
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ]
  apply le_trans (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
    head_28 _) _) _) _)
  norm_num [excess,major]

end
end DigitCover.Path

namespace DigitCover.Path
noncomputable section
open Finset
variable {b : ℕ}

theorem excess_nonneg (i : ℕ) : 0 ≤ excess i :=
  sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num) (major_lb i) _)

theorem series_sum (hb : 32 ≤ b) : ∑ i ∈ range b, excess i ≤ (161:ℝ)/10 := by
  rw [← sum_range_add_sum_Ico _ hb]
  apply (add_le_add head_32 (tail_sum b hb)).trans
  norm_num

theorem reflected (hb : 32 ≤ b) :
    ∑ i ∈ range b, excess (b-i) ≤ (139:ℝ)/10 := by
  have he : ∑ i ∈ range b, excess (b-i) = ∑ i ∈ range b, excess (i+1) := by
    rw [← sum_range_reflect (fun i => excess (i+1))]
    apply sum_congr rfl
    intro i hi
    rw [show b-1-i+1=b-i by have := mem_range.mp hi; omega]
  rw [he]
  have hh := series_sum (b:=b+1) (by omega)
  rw [sum_range_succ'] at hh
  have hl : (22:ℝ)/10 ≤ excess 0 := by norm_num [excess,major]
  linarith only [hh,hl]

theorem radii_sum (hb : 32 ≤ b) :
    ∑ i ∈ range b, major (radius b i)^14 ≤ 30 + 3*b/25000 := by
  calc
    _ ≤ ∑ i ∈ range b, (excess i + excess (b-i) + 3/25000) := by
      apply sum_le_sum
      intro i _
      have hx : excess (radius b i) ≤ excess i + excess (b-i) := by
        unfold radius
        rcases le_total i (b-i) with h|h
        · rw [min_eq_left h]
          exact le_add_of_nonneg_right (excess_nonneg _)
        rw [min_eq_right h]
        exact le_add_of_nonneg_left (excess_nonneg _)
      exact le_trans (le_of_eq (sub_add_cancel (major (radius b i)^14)
        ((131/250:ℝ)^14)).symm) (add_le_add hx (by norm_num))
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
      linarith only [series_sum hb,reflected hb]

end
end DigitCover.Path

namespace DigitCover.Path
noncomputable section
open Finset Real
variable {b m : ℕ}

def reserve (x t : ℝ) := 30 + 3*x/25000 ≤ t^14 * x^(15/31:ℝ)

theorem reserve_pow (x t : ℝ) (hx : 0 < x)
    (hh : (30 + 3*x/25000)^31 ≤ (t^14)^31 * x^15) : reserve x t := by
  unfold reserve
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 31 ≠ 0)).mp
  rw [mul_pow,← rpow_mul_natCast hx.le,show (15/31:ℝ)*↑(31:ℕ)=↑(15:ℕ) by norm_num,
    rpow_natCast]
  exact hh

theorem reserve_between {x y z t : ℝ} (hx : 0 ≤ x) (he : x < y)
    (h₁ : x ≤ z) (h₂ : z ≤ y) (ha : reserve x t) (hb : reserve y t) :
    reserve z t := by
  have hp : 0 < y-x := sub_pos.mpr he
  let r := (z-x)/(y-x)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr h₁) hp.le
  have hs : 0 ≤ 1-r := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  have hu := (Real.concaveOn_rpow (by norm_num : 0 ≤ (15/31:ℝ)) (by norm_num)).2
    (show x ∈ Set.Ici 0 from hx) (show y ∈ Set.Ici 0 from hx.trans he.le) hs hr (by ring)
  simp only [smul_eq_mul] at hu
  have hz : (1-r)*x+r*y = z := by unfold r; field_simp; ring
  rw [hz] at hu
  unfold reserve at *
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity))
  linarith only [hz,mul_le_mul_of_nonneg_left ha hs,mul_le_mul_of_nonneg_left hb hr]

theorem reserve_wide (hb : 4001 ≤ b) (hu : b ≤ 2^21) : reserve b (24/25) := by
  apply reserve_between (x:=4001) (y:=2^21) (by norm_num) (by norm_num)
    (by exact_mod_cast hb) (by exact_mod_cast hu)
  · exact reserve_pow _ _ (by norm_num) (by norm_num)
  exact reserve_pow _ _ (by norm_num) (by norm_num)

theorem reserve_short (hb : 1400 ≤ b) (hu : b ≤ 4001) : reserve b (499/500) := by
  apply reserve_between (x:=1400) (y:=4001) (by norm_num) (by norm_num)
    (by exact_mod_cast hb) (by exact_mod_cast hu)
  · exact reserve_pow _ _ (by norm_num) (by norm_num)
  exact reserve_pow _ _ (by norm_num) (by norm_num)

theorem use_reserve (hb : 1400 ≤ b) {t : ℝ} (ht : 0 ≤ t)
    (hr : reserve b t) (hm : b*t ≤ m) :
    (b:ℝ)^14 * (30 + 3*b/25000) ≤ (m:ℝ)^14 * (b:ℝ)^(484/1000:ℝ) := by
  apply (mul_le_mul_of_nonneg_left hr (pow_nonneg (Nat.cast_nonneg (α:=ℝ) b) 14)).trans
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hm _)
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ b by omega)) (by norm_num))
    (by positivity) (by positivity)

theorem cost_bound (hb : 1400 ≤ b) (hu : b ≤ 2^21)
    (hm : 24*b ≤ 25*m) (he : b < 4001 → b ≤ m+2) :
    (b:ℝ)^14 * (∑ i ∈ range b, major (radius b i)^14) ≤
      (m:ℝ)^14 * (b:ℝ)^(484/1000:ℝ) := by
  apply (mul_le_mul_of_nonneg_left (radii_sum (by omega : 32 ≤ b)) (by positivity)).trans
  rcases lt_or_ge b 4001 with hl|hl
  · apply use_reserve hb (by norm_num) (reserve_short hb hl.le)
    linarith only [show 499*(b:ℝ) ≤ 500*m by exact_mod_cast (show 499*b ≤ 500*m by
      have := he hl; omega)]
  apply use_reserve hb (by norm_num) (reserve_wide hl hu)
  linarith only [show 24*(b:ℝ) ≤ 25*m by exact_mod_cast hm]

end
end DigitCover.Path

namespace DigitCover.Strip
noncomputable section
open Finset
variable {p : Site} {b d r j y n : ℕ}

structure Regular (p : Site) (b d : ℕ) : Prop where
  free : p.pin ≠ true
  size : 100 ≤ b
  width : 24*b ≤ 25*p.m
  top : p.s+p.m ≤ b
  step : d = 1 ∨ d = 2
  small : b < 1400 → b ≤ p.m + 2

theorem Regular.good (hp : Regular p b d) : p.Good b := by
  have := hp.small
  have := hp.width
  rw [Site.Good,ite_eq_right hp.free]
  exact ⟨hp.top,by omega⟩

def len (d r n : ℕ) := (n+d-1-r)/d
def pt (p : Site) (d r i : ℕ) := p.s + r + d*i
def which (p : Site) (d y : ℕ) := Nat.mod (y-p.s) d
def pos (p : Site) (d y : ℕ) := (y-p.s)/d

theorem len_iff (hd : d = 1 ∨ d = 2) : j < len d r n ↔ r + d*j < n := by
  unfold len
  rcases hd with rfl|rfl <;> omega

theorem len_big (hp : Regular p b d) (hr : r ∈ range d) :
    239*b ≤ 500*len d r p.m := by
  rw [mem_range] at hr
  have := hp.small
  have := hp.width
  have := hp.size
  unfold len
  rcases hp.step with e|e <;> subst d <;> omega

theorem len_lo (hp : Regular p b d) (hr : r ∈ range d) :
    48 ≤ len d r p.m := by
  have := hp.size
  have := len_big hp hr
  omega

theorem pt_pos (p : Site) (hd : d = 1 ∨ d = 2) (hr : r ∈ range d) (j : ℕ) :
    which p d (pt p d r j) = r ∧ pos p d (pt p d r j) = j := by
  rw [mem_range] at hr
  unfold which pos pt
  change (p.s + r + d*j - p.s) % d = r ∧ _
  rcases hd with rfl|rfl <;> omega

theorem pt_inj (p : Site) (hd : d = 1 ∨ d = 2) (r : ℕ) :
    Function.Injective (pt p d r) := by
  intro j k he
  unfold pt at he
  rcases hd with rfl|rfl <;> omega

theorem coord (hp : Regular p b d) (hy : y ∈ p.right) :
    which p d y ∈ range d ∧ pos p d y ∈ range (len d (which p d y) p.m) ∧
    pt p d (which p d y) (pos p d y) = y := by
  rw [Site.right,ite_eq_right hp.free,mem_Ico] at hy
  rw [mem_range,mem_range,len_iff hp.step]
  unfold which pos pt
  change (y-p.s) % d < d ∧ (y-p.s) % d + d*((y-p.s)/d) < p.m ∧
    p.s + (y-p.s) % d + d*((y-p.s)/d) = y
  rcases hp.step with e|e <;> subst d <;> omega

theorem pt_mem (hp : Regular p b d) (hj : j ∈ range (len d r p.m)) :
    pt p d r j ∈ p.right := by
  have := (len_iff hp.step).mp (mem_range.mp hj)
  rw [Site.right,ite_eq_right hp.free,mem_Ico,pt]
  omega

theorem expand {M : Type} [AddCommMonoid M] (hp : Regular p b d) (f : ℕ → M) :
    ∑ y ∈ p.right, f y =
      ∑ r ∈ range d, ∑ i ∈ range (len d r p.m), f (pt p d r i) := by
  rw [sum_sigma']
  symm
  refine sum_bij' (fun z _ => pt p d z.1 z.2) (fun y _ => ⟨which p d y,pos p d y⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun _ hz => pt_mem hp (mem_sigma.mp hz).2
  · exact fun _ hy => mem_sigma.mpr ⟨(coord hp hy).1,(coord hp hy).2.1⟩
  · rintro ⟨r,i⟩ hz
    obtain ⟨ha,hb⟩ := pt_pos p hp.step (mem_sigma.mp hz).1 i
    simp only [ha,hb]
  exact fun _ hy => (coord hp hy).2.2

theorem widths (hp : Regular p b d) : ∑ r ∈ range d, len d r p.m = p.m := by
  have he := expand hp (fun _ => (1:ℕ))
  simpa [Site.right,hp.free] using he.symm

def lo (m d r j : ℕ) := len d r (m-j)
def hi (m b d r j : ℕ) := min (len d r m) (len d r (b-j))

theorem bounds (hp : Regular p b d) (hr : r ∈ range d) (j : ℕ) :
    lo p.m d r j ≤ hi p.m b d r j ∧ hi p.m b d r j ≤ len d r p.m ∧
    20 * hi p.m b d r j ≤ 20 * lo p.m d r j + len d r p.m := by
  have := hp.small
  have := hp.width
  have := hp.size
  have := hp.top
  rw [mem_range] at hr
  unfold lo hi len
  rcases hp.step with e|e <;> subst d <;> omega

end
end DigitCover.Strip

namespace DigitCover.Strip
noncomputable section
open Finset
open scoped ComplexConjugate
variable {p : Site} {b d r : ℕ}

abbrev Slot := Σ _ : ℕ, Path.Slot
def stage (p : Site) (d : ℕ) : Stage ℕ Slot where
  inputs := p.right
  outputs := (range d).sigma (fun i => Path.slots (len d i p.m))
  charge y := y
  coef y k := if which p d y = k.1 then
    Path.coef (len d k.1 p.m) (pos p d y) k.2 else 0
  fee _ := 0

theorem row_eq (hp : Regular p b d) (f : ℕ → ℂ) (hr : r ∈ range d) (k : Path.Slot) :
    Frame.row (stage p d) f ⟨r,k⟩ =
      ∑ i ∈ range (len d r p.m), f (pt p d r i) * Path.coef (len d r p.m) i k := by
  rw [Frame.row,show (stage p d).inputs = p.right from rfl,expand hp,sum_eq_single_of_mem _ hr]
  · apply sum_congr rfl
    intro i _
    have hh := pt_pos p hp.step hr i
    simp only [stage,hh.1,hh.2,ite_true]
  intro u hu hne
  apply sum_eq_zero
  intro i _
  simp only [stage,(pt_pos p hp.step hu i).1,ite_eq_right hne,mul_zero]

theorem total_eq (hp : Regular p b d) (f : ℕ → ℂ) :
    ∑ k ∈ (stage p d).outputs, ‖Frame.row (stage p d) f k‖^2 =
      ∑ r ∈ range d, Path.value (len d r p.m) (fun i => f (pt p d r i)) := by
  rw [show (stage p d).outputs =
    (range d).sigma (fun i => Path.slots (len d i p.m)) from rfl,sum_sigma]
  apply sum_congr rfl
  intro r hr
  simp only [Path.value,row_eq hp f hr]

theorem full (hp : Regular p b d) : Frame.full (stage p d) := by
  intro f hf y hy
  let r := which p d y
  let j := pos p d y
  let l := len d r p.m
  have hr : r ∈ range d := (coord hp hy).1
  have hj : j ∈ range l := (coord hp hy).2.1
  have he : pt p d r j = y := (coord hp hy).2.2
  have hk : (⟨r,(0,j)⟩ : Slot) ∈ (stage p d).outputs :=
    mem_sigma.mpr ⟨hr,mem_product.mpr ⟨mem_range.mpr (by decide : 0 < 3),hj⟩⟩
  have ht := hf _ hk
  rw [row_eq hp f hr,sum_eq_single_of_mem j hj] at ht
  · simp only [Path.coef,ite_true,Path.atom,Path.spike,Complex.ofReal_one,mul_one,he] at ht
    exact (mul_eq_zero.mp ht).resolve_right (by norm_num)
  · intro i _ hn
    simp [Path.coef,Path.atom,Path.spike,hn]

theorem pos_gram (hp : Regular p b d) : positiveGram (stage p d) := by
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy⟩ := mem_product.mp h
  have hr := (coord hp hx).1
  rw [gram,show (stage p d).outputs =
    (range d).sigma (fun i => Path.slots (len d i p.m)) from rfl,
    sum_sigma,sum_eq_single_of_mem _ hr]
  · by_cases hxy : which p d y = which p d x
    · have hj := mem_range.mp (coord hp hy).2.1
      rw [hxy] at hj
      simp only [stage,hxy,ite_true,Path.coef_gram _ hj, Complex.norm_real]
      rw [Real.norm_of_nonneg]
      have ha : 0 ≤ Path.spike (pos p d x) (pos p d y) := by
        unfold Path.spike
        split <;> norm_num
      have := Path.base_nonneg (pos p d x) hj
      positivity
    simp [stage,hxy]
  intro r _ hn
  simp [stage,Ne.symm hn]

end
end DigitCover.Strip

namespace DigitCover.Strip
noncomputable section
open Finset
variable {p : Site} {b d r : ℕ}

def ix (b d i : ℕ) := Nat.mod (i*d) b

theorem ix_lt (hb : 0 < b) (d i : ℕ) : ix b d i < b := Nat.mod_lt _ hb
theorem inj (hc : b.Coprime d) : Set.InjOn (ix b d) ↑(range b) := by
  intro x hx y hy he
  exact (Nat.ModEq.cancel_right_of_coprime (a:=x) (b:=y) hc.gcd_eq_one he).eq_of_lt_of_lt
    (mem_range.mp hx) (mem_range.mp hy)

theorem phase_red (hb : 0 < b) (d i : ℕ) :
    e (-((i:ℝ)*d/b)) = e (-((ix b d i:ℝ)/b)) := by
  have hh : (ix b d i:ℝ) + (b:ℝ)*↑(i*d/b:ℕ) = i*d := by
    exact_mod_cast Nat.mod_add_div (i*d) b
  rw [← hh,show -(((ix b d i:ℝ) + (b:ℝ)*↑(i*d/b:ℕ))/b) =
    -((ix b d i:ℝ)/b) + ↑(-((i*d/b:ℕ):ℤ)) by rw [Int.cast_neg,Int.cast_natCast]; field_simp; ring,
    e_add',(dft_unit _).mpr ⟨_,rfl⟩,mul_one]

def series (p : Site) (b d i r j : ℕ) := tone b i (pt p d r j)

theorem is_geom (hb : 0 < b) (p : Site) (d i r : ℕ) :
    Path.Geometric (series p b d i r) (e (-((ix b d i:ℝ)/b))) := by
  refine ⟨e_norm' _,fun _ => e_norm' _,?_⟩
  intro j
  rw [← phase_red hb,series,series,tone,tone,← e_add']
  congr 1
  unfold pt
  push_cast
  ring

theorem series_le (hp : Regular p b d) (hlg : 1400 ≤ b) (i : ℕ) (hr : r ∈ range d) :
    Path.value (len d r p.m) (series p b d i r) ≤
      (len d r p.m:ℝ) * Path.major (Path.radius b (ix b d i)) := by
  have hb : 0 < b := lt_of_lt_of_le (by decide) hp.size
  exact (Path.geometric_cost (show 50 ≤ len d r p.m by have := len_big hp hr; omega) (is_geom hb p d i r)).trans
    (mul_le_mul_of_nonneg_left (Path.phase_bound hlg (len_big hp hr)
      (ix_lt hb d i)) (Nat.cast_nonneg _))

theorem slot_le (hp : Regular p b d) (hlg : 1400 ≤ b) (i : ℕ) :
    ∑ k ∈ (stage p d).outputs, ‖∑ y ∈ p.right, tone b i y * (stage p d).coef y k‖^2 ≤
      p.m * Path.major (Path.radius b (ix b d i)) := by
  change ∑ k ∈ (stage p d).outputs, ‖Frame.row (stage p d) (fun y => tone b i y) k‖^2 ≤ _
  rw [total_eq hp]
  apply le_trans (sum_le_sum (fun r hr => series_le hp hlg i hr))
  rw [← sum_mul,← Nat.cast_sum,widths hp]

theorem test_le (hp : Regular p b d) (hlg : 1400 ≤ b) (hc : b.Coprime d) :
    testPrice b 14 (stage p d) ≤ (p.m:ℝ)^14 *
      ∑ j ∈ range b, Path.major (Path.radius b j)^14 := by
  apply le_trans (b:=∑ i ∈ range b, ((p.m:ℝ)*Path.major (Path.radius b (ix b d i)))^14)
  · unfold testPrice
    apply sum_le_sum
    intro i _
    exact pow_le_pow_left₀ (by positivity) (slot_le hp hlg i) _
  simp only [mul_pow,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hb : 0 < b := lt_of_lt_of_le (by decide) hp.size
  rw [← sum_image (f:=fun j => Path.major (Path.radius b j)^14) (inj hc)]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun i _ => mem_range.mpr
    (ix_lt hb d i)) (by intros; positivity)

theorem tariff (hp : Regular p b d) (hlg : 1400 ≤ b) (hc : b.Coprime d) (ht : b ≤ 2^21)
    (hl : b < 4001 → b ≤ p.m + 2) :
    (b:ℝ)^14 * testPrice b 14 (stage p d) ≤
    ((p.left.card:ℝ)*p.right.card)^14 * (b:ℝ)^(484/1000:ℝ) := by
  apply (mul_le_mul_of_nonneg_left (test_le hp hlg hc) (by positivity)).trans
  simp only [Site.left,Site.right,ite_eq_right hp.free,Nat.card_Ico,Nat.add_sub_cancel_left]
  rw [mul_left_comm,mul_pow, mul_assoc ((p.m:ℝ)^14)]
  exact mul_le_mul_of_nonneg_left (Path.cost_bound hlg ht hp.width hl) (by positivity)

end
end DigitCover.Strip

namespace DigitCover.Abacus
open Finset
variable {ι : Type} {T r n a : ℕ}

def low (T c k : ℕ) := (c % T^k) % (T-1)
def charge (T r n c k : ℕ) :=
  low T c (r+1) - low T c r + low T c (r+1-k) + (n - low T c (r+k))

theorem below {S : Finset ι} {f w : ι → ℕ} (hn : (∑ i ∈ S, w i) < T-1)
    (k : ℕ) (hf : ∀ i ∈ S, f i < k) :
    ∑ i ∈ S, w i * T ^ f i < T^k := by
  have ht : 1 < T := by omega
  rcases k with _|k
  · have h : S = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => Nat.not_lt_zero _ (hf i hi)
    simp [h]
  calc
    _ ≤ ∑ i ∈ S, w i * T^k := by
      apply sum_le_sum
      intro i hi
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (hf i hi)))
    _ < T^(k+1) := by
      rw [← sum_mul,pow_succ']
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

theorem only_low (S : Finset ι) (w f : ι → ℕ) (hn : (∑ i ∈ S, w i) < T-1) (k : ℕ) :
    low T (∑ i ∈ S, w i * T ^ f i) k = ∑ i ∈ S with f i < k, w i := by
  let L := S.filter fun i => f i < k
  let H := S.filter fun i => ¬ f i < k
  have hl : ∑ i ∈ L, w i < T-1 := lt_of_le_of_lt
    (sum_le_sum_of_subset (filter_subset _ _)) hn
  have hd : T^k ∣ ∑ i ∈ H, w i * T ^ f i := by
    apply dvd_sum
    exact fun i hi => dvd_mul_of_dvd_right (pow_dvd_pow T
      (le_of_not_gt (mem_filter.mp hi).2)) _
  obtain ⟨j,hj⟩ := hd
  have hp : ∑ i ∈ S, w i * T ^ f i = (∑ i ∈ L, w i * T ^ f i) + T^k*j := by
    rw [← hj]
    exact (sum_filter_add_sum_filter_not S (fun i => f i < k) _).symm
  have he : (∑ i ∈ L, w i * T ^ f i) ≡ (∑ i ∈ L, w i) [MOD T-1] := by
    apply Nat.ModEq.sum
    intro i _
    simpa only [one_pow,mul_one] using
      (Nat.ModEq.pow (f i) (Nat.modEq_sub (by omega : 1 ≤ T))).mul_left (w i)
  rw [low,hp,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (below hl k
    (fun i hi => (mem_filter.mp hi).2 : ∀ i ∈ L, f i < k))]
  exact Eq.trans he (Nat.mod_eq_of_lt hl)

theorem sum_all (S : Finset ι) (w f : ι → ℕ) (hn : (∑ i ∈ S, w i) < T-1)
    (r k : ℕ) :
    charge T r (∑ i ∈ S, w i) (∑ i ∈ S, w i * T ^ f i) k =
      ∑ i ∈ S, ((if f i = r then w i else 0) + (if f i < r+1-k then w i else 0) +
        (if r+k ≤ f i then w i else 0)) := by
  simp only [charge,only_low S w f hn,sum_add_distrib,sum_filter]
  have he : ∑ i ∈ S, (if f i < r+1 then w i else 0) =
      (∑ i ∈ S, if f i = r then w i else 0) + ∑ i ∈ S, if f i < r then w i else 0 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split_ifs <;> omega
  have ha : ∑ i ∈ S, w i = (∑ i ∈ S, if r+k ≤ f i then w i else 0) +
      ∑ i ∈ S, if f i < r+k then w i else 0 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split_ifs <;> omega
  rw [he,ha,Nat.add_sub_cancel,Nat.add_sub_cancel]

end DigitCover.Abacus

namespace DigitCover.Abacus
open Finset
open scoped ComplexConjugate
variable {T r r' n n' a a' : ℕ} {H K : ℂ → ℂ}

def Encoded (T r n a : ℕ) (H : ℂ → ℂ) :=
  ∃ (ι : Type) (S : Finset ι) (w f : ι → ℕ),
    (∑ i ∈ S, w i) = n ∧ (∑ i ∈ S, w i * T^f i) = a ∧
    ∀ z : ℂ, ‖z‖ = 1 → ∑ i ∈ S, (w i:ℂ) * z^f i = z^r * H z

theorem constant (T r n : ℕ) : Encoded T r n (n*T^r) (fun _ => n) := by
  refine ⟨Unit,univ,fun _ => n,fun _ => r,by simp,by simp,?_⟩
  intros
  simp [mul_comm]

theorem Encoded.add (h : Encoded T r n a H) (k : Encoded T r n' a' K) :
    Encoded T r (n+n') (a+a') (fun z => H z+K z) := by
  obtain ⟨ι,S,w,f,rfl,rfl,h⟩ := h
  obtain ⟨κ,U,v,g,rfl,rfl,k⟩ := k
  refine ⟨ι ⊕ κ, S.disjSum U,Sum.elim w v,Sum.elim f g,?_,?_,?_⟩
  · rw [sum_disjSum]; rfl
  · rw [sum_disjSum]; rfl
  intro z hz
  simp only [sum_disjSum,Sum.elim_inl,Sum.elim_inr,h z hz,k z hz,mul_add]

theorem Encoded.mul (h : Encoded T r n a H) (k : Encoded T r' n' a' K) :
    Encoded T (r+r') (n*n') (a*a') (fun z => H z*K z) := by
  obtain ⟨ι,S,w,f,rfl,rfl,h⟩ := h
  obtain ⟨κ,U,v,g,rfl,rfl,k⟩ := k
  refine ⟨ι × κ, S ×ˢ U,fun p => w p.1 * v p.2,fun p => f p.1 + g p.2,?_,?_,?_⟩
  · simp only [sum_product,sum_mul_sum]
  · simp only [sum_product,sum_mul_sum,pow_add]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm .. 
  intro z hz
  rw [pow_add,mul_mul_mul_comm,← h z hz,← k z hz]
  simp only [sum_product,sum_mul_sum,pow_add,Nat.cast_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm ..

theorem Encoded.pow (h : Encoded T r n a H) (p : ℕ) :
    Encoded T (r*p) (n^p) (a^p) (fun z => H z^p) := by
  induction p with
  | zero => simpa using constant T 0 1
  | succ p ih =>
    simp only [Nat.mul_succ,pow_succ]
    exact ih.mul h

def codeSum (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => codeSum x n + x n

theorem cs_def (x : ℕ → ℕ) (n : ℕ) : codeSum x n = ∑ j ∈ range n, x j := by
  induction n with
  | zero => simp [codeSum]
  | succ n ih => rw [codeSum,ih,sum_range_succ]

def package (T n : ℕ) (u : ℕ → ℕ) :=
  codeSum (fun j => u j * (T^(n+(j+1))+T^(n-(j+1)))) n

noncomputable def waves (n : ℕ) (u : ℕ → ℕ) (z : ℂ) :=
  ∑ j ∈ range n, (u j:ℂ)*(z^(j+1)+conj z^(j+1))

theorem merge_bands {z : ℂ} (hz : ‖z‖ = 1) {t : ℕ} (ht : t ≤ n) :
    z^(n+t)+z^(n-t) = z^n*(z^t+conj z^t) := by
  rw [mul_add,pow_add]
  have he : z * conj z = 1 := by rw [Complex.mul_conj',hz]; norm_num
  have h : z^n * conj z^t = z^(n-t) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht,pow_add,mul_assoc,← mul_pow,he,one_pow,mul_one]
  rw [h]

theorem wave_code (T n : ℕ) (u : ℕ → ℕ) :
    Encoded T n (2 * codeSum u n) (package T n u) (waves n u) := by
  refine ⟨ℕ ⊕ ℕ,(range n).disjSum (range n),Sum.elim u u,
    Sum.elim (fun j => n+(j+1)) (fun j => n-(j+1)),?_,?_,?_⟩
  · simp [sum_disjSum,cs_def,two_mul]
  · simp [sum_disjSum,package,cs_def,mul_add,sum_add_distrib]
  intro z hz
  simp only [sum_disjSum,Sum.elim_inl,Sum.elim_inr,waves,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [← mul_add,merge_bands hz (show j+1 ≤ n from mem_range.mp hj),mul_left_comm]

end DigitCover.Abacus

namespace DigitCover.Abacus
noncomputable section
open Finset
open scoped ComplexConjugate
variable {T b r n a k : ℕ} {H : ℂ → ℂ}

def root (b j : ℕ) := e (-((j:ℝ)/b))

theorem test_root (b j t r : ℕ) :
    root b j^t * conj (root b j^r) = tone b j ((t:ℤ)-r) := by
  have h (s : ℕ) : root b j^s = e (-(j*s/(b:ℝ))) := by
    unfold root e
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h,h,e_conj',← e_add',tone]
  congr 1
  push_cast
  ring

theorem window (hb : 0 < b) (hk : k ≤ b) {t : ℕ}
    (hh : e (-(((t:ℤ)-r:ℤ):ℝ)/b) = 1) :
    t = r ∨ t < r+1-k ∨ r+k ≤ t := by
  obtain ⟨u,hu⟩ := (dft_unit _).mp hh
  rw [div_eq_iff (show (b:ℝ) ≠ 0 by positivity)] at hu
  have he : -((t:ℤ)-r) = u*b := by exact_mod_cast hu
  rcases lt_trichotomy u 0 with ha|ha|ha
  · have hl := mul_le_mul_of_nonneg_right (show u ≤ -1 by omega) (Int.natCast_nonneg b)
    omega
  · rw [ha,zero_mul] at he
    omega
  have hl := mul_le_mul_of_nonneg_right (show 1 ≤ u by omega) (Int.natCast_nonneg b)
  omega

theorem counted (hb : 0 < b) (hk : k ≤ b) (w t r : ℕ) :
    (∑ j ∈ range b, w * tone b j ((t:ℤ)-r)).re ≤
      b * (↑((if t = r then w else 0) + (if t < r+1-k then w else 0) +
        (if r+k ≤ t then w else 0)) : ℝ) := by
  rw [← mul_sum,tone_total hb]
  split
  · rename_i he
    have hh : w ≤ ((if t = r then w else 0) + (if t < r+1-k then w else 0) +
        (if r+k ≤ t then w else 0)) := by
      rcases window hb hk he with h|h|h <;> split_ifs <;> omega
    rw [mul_comm,Complex.mul_re,Complex.natCast_re,Complex.natCast_re,Complex.natCast_im,
      zero_mul,sub_zero]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by positivity)
  rw [mul_zero,Complex.zero_re]
  positivity

theorem tally (hb : 0 < b) (hk : k ≤ b) (hc : Encoded T r n a H) (hn : n < T-1) :
    (∑ j ∈ range b, H (root b j)).re ≤ b * (charge T r n a k:ℝ) := by
  obtain ⟨ι,S,w,f,rfl,rfl,h⟩ := hc
  have he (j : ℕ) : H (root b j) = ∑ i ∈ S, w i * tone b j ((f i:ℤ)-r) := by
    simp only [← test_root,← mul_assoc,← sum_mul,h _ (show ‖root b j‖ = 1 from e_norm' _)]
    rw [mul_right_comm,Complex.mul_conj',norm_pow,show ‖root b j‖ = 1 from e_norm' _]
    norm_num
  simp_rw [he]
  rw [sum_comm,Complex.re_sum,sum_all S w f hn,Nat.cast_sum,mul_sum]
  exact sum_le_sum fun i _ => counted hb hk _ _ _

end
end DigitCover.Abacus

namespace DigitCover.Abacus
open Finset
open scoped ComplexConjugate
variable {T r n a : ℕ} {H : ℂ → ℂ}

def part {R : Type} [Semiring R] (x y : R) : ℕ → R
  | 0 => 1
  | k+1 => x^(k+1)+y * part x y k

theorem part_mul (x y : ℝ) (k : ℕ) :
    (x-y) * part x y k = x^(k+1) - y^(k+1) := by
  induction k with
  | zero => simp [part]
  | succ k ih =>
    rw [part,mul_add,mul_left_comm (x-y) y,ih]
    ring

theorem pc (c : ℕ) (t : ℝ) (k : ℕ) :
    part (c:ℂ) (t:ℂ) k = (↑(part (c:ℝ) t k):ℂ) := by
  induction k with
  | zero => simp [part]
  | succ k ih => simp only [part,ih,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow,Complex.ofReal_natCast]

theorem part_code (h : Encoded T r n a H) (c k : ℕ) :
    Encoded T (r*k) (part c n k) (part (c*T^r) a k)
      (fun z => part (c:ℂ) (H z) k) := by
  induction k with
  | zero => simpa [part] using constant T 0 1
  | succ k ih =>
    have ha := ((constant T r c).pow (k+1))
    have he := h.mul ih
    rw [show r+r*k = r*(k+1) by ring] at he
    exact ha.add he

noncomputable section

def osc (z : ℂ) (i : ℕ) := 1-(z^(i+1)).re
def cosine (n : ℕ) (u : ℕ → ℕ) (z : ℂ) :=
  ∑ j ∈ range n, 2 * (u j:ℝ)*(z^(j+1)).re

theorem waves_real (n : ℕ) (u : ℕ → ℕ) (z : ℂ) : waves n u z = (cosine n u z:ℂ) := by
  rw [waves,cosine,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [← map_pow,Complex.add_conj]
  push_cast
  ring

def budget (n : ℕ) (u : ℕ → ℕ) := 2 * codeSum u n
def denom (n : ℕ) (u : ℕ → ℕ) := 10000 + budget n u
def factor (n : ℕ) (u : ℕ → ℕ) (z : ℂ) : ℝ :=
  1 + 2 * ∑ i ∈ range n, ((u i:ℝ)/10000) * osc z i

theorem gap (n : ℕ) (u : ℕ → ℕ) (z : ℂ) :
    (denom n u:ℝ) - cosine n u z = 10000 * factor n u z := by
  simp only [denom,budget,cs_def,cosine,factor,osc,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_sum]
  rw [add_sub_assoc,mul_add,mul_one,← mul_assoc,mul_sum,← sum_sub_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem osc_nn {z : ℂ} (hz : ‖z‖ = 1) (i : ℕ) : 0 ≤ osc z i := by
  apply sub_nonneg.mpr
  exact (Complex.re_le_norm _).trans (by rw [norm_pow,hz,one_pow])

theorem factor_pos {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) (u : ℕ → ℕ) :
    0 < factor n u z :=
  show _ from add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (by norm_num)
    (sum_nonneg (fun i _ => mul_nonneg (by positivity) (osc_nn hz i))))

theorem cos_bound {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) (u : ℕ → ℕ) :
    cosine n u z ≤ (budget n u:ℝ) := by
  simp only [cosine,budget,cs_def,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro i _
  exact mul_le_of_le_one_right (by positivity) (sub_nonneg.mp (osc_nn hz i))

def distance (c t : ℕ) := c^7 - t^7
theorem ratio {c t : ℕ} (hc : t < c) (v : ℝ) (hv : v ≤ t) (f : ℝ)
    (he : (c:ℝ) - v = 10000 * f) :
    0 < (distance c t:ℝ) ∧
    (1/f)^15 ≤ (10000:ℝ)^15 * (part (c:ℝ) v 6)^15 / (distance c t:ℝ)^15 := by
  have hlt : (t:ℝ) < c := by exact_mod_cast hc
  have hp : 0 < f := by linarith only [he,hv,hlt]
  have hpow := Nat.pow_lt_pow_left hc (show (7:ℕ) ≠ 0 by decide)
  have hd : 0 < (distance c t:ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hpow
  refine ⟨hd,?_⟩
  rw [← mul_pow,← div_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ hp hd,one_mul,mul_right_comm,← he,part_mul,distance,
    Nat.cast_sub hpow.le,Nat.cast_pow,Nat.cast_pow]
  exact sub_le_sub_left ((by norm_num : Odd 7).pow_le_pow.mpr hv) _

end
end DigitCover.Abacus

namespace DigitCover.Abacus
noncomputable section
open Finset
variable {b k p n : ℕ} {u : ℕ → ℕ}

def radix := 2^1700
def mass (n : ℕ) (u : ℕ → ℕ) := (part (denom n u) (budget n u) 6)^15
def normer (n : ℕ) (u : ℕ → ℕ) := distance (denom n u) (budget n u)
def value (n : ℕ) (u : ℕ → ℕ) :=
  (part (denom n u * radix^n) (package radix n u) 6)^15
def toll (n : ℕ) (u : ℕ → ℕ) (k : ℕ) :=
  charge radix (n*6*15) (mass n u) (value n u) k
def Certificate (n : ℕ) (u : ℕ → ℕ) (k p : ℕ) :=
  mass n u < radix-1 ∧ 1000000 * 10000^15 * toll n u k ≤ p * normer n u ^15

theorem less (n : ℕ) (u : ℕ → ℕ) : budget n u < denom n u := by
  rw [denom]
  omega

def trial (n : ℕ) (u : ℕ → ℕ) (z : ℂ) := part (denom n u:ℝ) (cosine n u z) 6

theorem trial_sum (hb : 0 < b) (hk : k ≤ b) (hh : mass n u < radix-1) :
    ∑ j ∈ range b, (trial n u (root b j))^15 ≤ b * (toll n u k:ℝ) := by
  have h := tally hb hk ((part_code (wave_code radix n u) (denom n u) 6).pow 15) hh
  simp only [waves_real,pc,← Complex.ofReal_pow,← Complex.ofReal_sum,Complex.ofReal_re] at h
  exact h

theorem factor_sum (hb : 0 < b) (hk : k ≤ b) (hh : Certificate n u k p) :
    ∑ j ∈ range b, (1/factor n u (root b j))^15 ≤ b * ((p:ℝ)/1000000) := by
  have hc (j : ℕ) := ratio (less n u) _ (cos_bound (show ‖root b j‖ = 1 from e_norm' _) n u)
    _ (gap n u (root b j))
  apply le_trans (sum_le_sum (s:=range b) (fun j _ => (hc j).2))
  change ∑ j ∈ range b, (10000:ℝ)^15 * (trial n u (root b j))^15 / (normer n u:ℝ)^15 ≤ _
  have hp : 0 < (normer n u:ℝ) := (hc 0).1
  rw [← sum_div,← mul_sum]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (trial_sum hb hk hh.1) (by norm_num)) (by positivity)).trans
  rw [mul_left_comm, mul_div_assoc,← mul_div_assoc]
  have h : 1000000 * (10000:ℝ)^15 * toll n u k ≤ p * (normer n u:ℝ)^15 := by
    exact_mod_cast hh.2
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [h]

end
end DigitCover.Abacus

namespace DigitCover.Abacus
open Finset

structure Plan where
  rates : List ℕ
  modes : List ℕ
  gap : ℕ
  width : ℕ
  lower : ℕ
  upper : ℕ
  edge : ℕ
  cap : ℕ
  avg : ℕ
  surplus : List ℕ

namespace Plan
variable (s : Plan)

def n := s.rates.length
def v (i : ℕ) := s.rates.getD i 0
def u (i : ℕ) := s.modes.getD i 0
def tail (i : ℕ) := codeSum (fun j => if i ≤ j then s.v j else 0) s.n
def due (i : ℕ) := if i < s.n then s.surplus.getD i (s.tail (i+s.gap)) else 0
def loss (i : ℕ) := s.tail i + s.due i
def need (t : ℕ) := codeSum (fun j => s.tail (j+s.gap)) t
def purse (t : ℕ) := codeSum s.due t
def enough (t : ℕ) := decide (s.need t ^ 2 ≤ s.purse t * s.purse s.n)
def exc (i : ℕ) := (2000000*s.loss i + (999-s.loss i)) / (1000-s.loss i)
def bump (i : ℕ) :=
  (1000000*(1000+s.loss i+2*s.tail i) + (999-s.loss i)) / (1000-s.loss i)
def gain (i : ℕ) := codeSum s.bump (i+1)
def localTest (i : ℕ) : Bool :=
  decide (s.loss i < 1000 ∧ s.u i ≤ 10*s.v i ∧
    s.u i * (s.width*1000000+s.edge*1000) + 10*s.v i * s.gain i ≤
    10*s.v i * (s.width*1000000+2*s.edge*1000))
def check (s : Plan) :=
  0 < s.width ∧ 3*s.n ≤ s.width ∧ codeSum s.exc s.n ≤ s.edge*1000 ∧
    (List.range s.n).all s.localTest = true ∧ (List.range (s.n+1)).all s.enough = true

def pass := Certificate s.n s.u s.lower s.avg

theorem test (h : s.check) {i : ℕ} (hi : i < s.n) :
    s.loss i < 1000 ∧ s.u i ≤ 10*s.v i ∧
    s.u i * (s.width*1000000+s.edge*1000) + 10*s.v i * s.gain i ≤
    10*s.v i * (s.width*1000000+2*s.edge*1000) :=
  of_decide_eq_true (List.all_eq_true.mp h.2.2.2.1 i (List.mem_range.mpr hi))

end Plan
end DigitCover.Abacus

namespace DigitCover.Abacus

def plan10 : Plan :=
  ⟨[66,33,22,16,13,11,9,8,7,7,6,6,8,26],
   [660,330,217,154,123,103,83,72,62,61,52,51,67,217],
   0,100,100,420,7003,7005,29521,[]⟩

theorem plan10_check : plan10.check := by
  unfold Plan.check
  decide +kernel

theorem plan10_pass : plan10.pass := by
  unfold Plan.pass Certificate
  decide +kernel

def plan11 : Plan :=
  ⟨[136,6,35,8,17,8,10,7,7,7,5,7,0,30],
   [1360,60,343,77,161,74,91,63,62,61,43,59,0,250],
   1,99,100,420,5813,6945,29910,[]⟩

theorem plan11_check : plan11.check := by
  unfold Plan.check
  decide +kernel

theorem plan11_pass : plan11.pass := by
  unfold Plan.pass Certificate
  decide +kernel

def plan12 : Plan :=
  ⟨[83,95,9,0,16,17,7,4,9,9,3,0,5,27],
   [830,944,87,0,151,158,64,36,80,79,25,0,42,224],
   2,98,100,420,5013,7263,30452,[]⟩

theorem plan12_check : plan12.check := by
  unfold Plan.check
  decide +kernel

theorem plan12_pass : plan12.pass := by
  unfold Plan.pass Certificate
  decide +kernel

def plan20 : Plan :=
  ⟨[67,33,22,17,13,11,9,8,7,6,6,5,5,5,5,4,4,4,5,5,8,31],
   [670,330,220,169,128,107,87,76,66,56,56,46,46,45,45,36,35,35,44,43,69,268],
   0,200,401,1400,12959,25985,16972,[]⟩

theorem plan20_check : plan20.check := by
  unfold Plan.check
  decide +kernel

theorem plan20_pass : plan20.pass := by
  unfold Plan.pass Certificate
  decide +kernel

def plan22 : Plan :=
  ⟨[145,0,38,8,18,8,11,7,8,6,6,5,5,5,5,4,4,4,4,5,0,40],
   [1450,0,380,79,177,78,106,67,76,56,56,46,46,45,45,36,35,35,35,43,0,345],
   1,199,401,1400,11922,26158,16497,[]⟩

theorem plan22_check : plan22.check := by
  unfold Plan.check
  decide +kernel

theorem plan22_pass : plan22.pass := by
  unfold Plan.pass Certificate
  decide +kernel

def plan30 : Plan :=
  ⟨[68,33,22,16,13,10,9,8,7,6,6,5,5,4,4,4,4,3,3,3,3,3,4,12],
   [680,330,220,158,127,96,86,76,65,56,55,45,45,36,35,35,35,26,26,25,25,25,33,100],
   0,166,333,405,9684,19429,21295,[]⟩

theorem plan30_check : plan30.check := by
  unfold Plan.check
  decide +kernel

theorem plan30_pass : plan30.pass := by
  unfold Plan.pass Certificate
  decide +kernel

def plan32 : Plan :=
  ⟨[143,0,40,5,20,6,12,6,8,5,6,5,5,4,4,4,3,4,3,4,2,4,0,17],
   [1429,0,400,49,195,58,115,56,75,46,55,45,45,36,35,35,26,34,25,34,17,33,0,141],
   1,165,333,405,9005,20299,20311,[]⟩

theorem plan32_check : plan32.check := by
  unfold Plan.check
  decide +kernel

theorem plan32_pass : plan32.pass := by
  unfold Plan.pass Certificate
  decide +kernel

end DigitCover.Abacus

namespace DigitCover.Abacus.Plan
noncomputable section
open Finset Real
variable (s : Plan)

def rate := (s.avg:ℝ) / 1000000
def coeff := (s.cap:ℝ)/1000
def endpoint (x : ℝ) :=
  s.rate^(1/15:ℝ) * (1+s.coeff*x) ≤ x^(16/465:ℝ)
def uniform := s.endpoint (s.lower:ℝ)⁻¹ ∧ s.endpoint (s.upper:ℝ)⁻¹
def valid := s.check ∧ s.pass ∧ s.uniform

theorem coeff_nn : 0 ≤ s.coeff := by unfold coeff; positivity
theorem rate_nn : 0 ≤ s.rate := by unfold rate; positivity

theorem endpoint_of {x : ℝ} (hx : 0 < x)
    (h : s.rate^31 * (1+s.coeff*x)^465 ≤ x^16) : s.endpoint x := by
  have hr := s.rate_nn
  have hc := s.coeff_nn
  unfold endpoint
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 465 ≠ 0)).mp
  rw [mul_pow,← rpow_mul_natCast hr,← rpow_mul_natCast hx.le,
    show (1/15:ℝ)*↑(465:ℕ)=↑(31:ℕ) by norm_num,
    show (16/465:ℝ)*↑(465:ℕ)=↑(16:ℕ) by norm_num,rpow_natCast,rpow_natCast]
  exact h

theorem between {a b x : ℝ} (ha : 0 ≤ a) (hl : a ≤ x) (hu : x ≤ b)
    (h : s.endpoint a) (h' : s.endpoint b) : s.endpoint x := by
  rcases eq_or_lt_of_le (hl.trans hu) with he|he
  · rwa [le_antisymm hl (hu.trans he.ge)] at h
  let r := (x-a)/(b-a)
  have hp : 0 < b-a := by linarith only [he]
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hl) hp.le
  have hr' : 0 ≤ 1-r := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  have hu' := (concaveOn_rpow (by norm_num : 0 ≤ (16/465:ℝ)) (by norm_num)).2
    (show a ∈ Set.Ici 0 from ha) (show b ∈ Set.Ici 0 from ha.trans he.le) hr' hr (by ring)
  have hz : (1-r)*a+r*b = x := by unfold r; field_simp; ring
  simp only [smul_eq_mul,hz] at hu'
  apply le_trans _ hu'
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left h hr')
    (mul_le_mul_of_nonneg_left h' hr))
  rw [← hz]
  exact le_of_eq (by ring)

theorem at_base {b : ℕ} (h : s.uniform) (hp : 0 < s.lower)
    (hl : s.lower ≤ b) (hu : b ≤ s.upper) : s.endpoint (b:ℝ)⁻¹ := by
  have h₁ : 0 < (s.lower:ℝ) := by exact_mod_cast hp
  have h₂ : (s.lower:ℝ) ≤ b := by exact_mod_cast hl
  have h₃ : (b:ℝ) ≤ s.upper := by exact_mod_cast hu
  exact s.between (by positivity) (by simpa using one_div_le_one_div_of_le (h₁.trans_le h₂) h₃) (by simpa using one_div_le_one_div_of_le h₁ h₂) h.2 h.1

theorem expense {b : ℕ} (hb : 1 ≤ b) (h : s.endpoint (b:ℝ)⁻¹) :
    (1+s.coeff*(b:ℝ)⁻¹)^15 * (b * s.rate) ≤ (b:ℝ)^(484/1000:ℝ) := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hp : 0 < (b:ℝ) := by linarith
  have hc := s.coeff_nn
  have hr := s.rate_nn
  have he := pow_le_pow_left₀ (by positivity) h 15
  rw [mul_pow,← rpow_mul_natCast hr,← rpow_mul_natCast (by positivity : 0 ≤ (b:ℝ)⁻¹),
    show (1/15:ℝ)*↑(15:ℕ)=1 by norm_num,show (16/465:ℝ)*↑(15:ℕ)=16/31 by norm_num,
    rpow_one,inv_rpow hp.le,← rpow_neg hp.le] at he
  rw [mul_left_comm,mul_comm _ s.rate]
  apply le_trans (mul_le_mul_of_nonneg_left he hp.le)
  conv_lhs => lhs; rw [← Real.rpow_one (b:ℝ)]
  rw [← rpow_add hp]
  exact rpow_le_rpow_of_exponent_le hb' (by norm_num)

end
end DigitCover.Abacus.Plan

namespace DigitCover.Abacus
noncomputable section
open Plan
theorem end_check (s : Plan) (b : ℕ) (hb : 0 < b)
    (hc : s.avg^31 * (1000*b+s.cap)^465 * b^16 ≤ 1000000^31 * (1000*b)^465) :
    s.endpoint (b:ℝ)⁻¹ := by
  have hp : 0 < (b:ℝ) := by positivity
  apply endpoint_of _ (by positivity)
  rw [rate,coeff,show 1+s.cap/(1000:ℝ)*(b:ℝ)⁻¹ = (1000*b+s.cap:ℝ)/(1000*b) by
    field_simp,div_pow,div_pow,div_mul_div_comm,inv_pow,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hc


theorem validated10 : plan10.valid := by
  refine ⟨plan10_check,plan10_pass,?_,?_⟩ <;>
    apply end_check <;> decide +kernel

theorem validated11 : plan11.valid := by
  refine ⟨plan11_check,plan11_pass,?_,?_⟩ <;>
    apply end_check <;> decide +kernel

theorem validated12 : plan12.valid := by
  refine ⟨plan12_check,plan12_pass,?_,?_⟩ <;>
    apply end_check <;> decide +kernel

theorem validated20 : plan20.valid := by
  refine ⟨plan20_check,plan20_pass,?_,?_⟩ <;>
    apply end_check <;> decide +kernel

theorem validated22 : plan22.valid := by
  refine ⟨plan22_check,plan22_pass,?_,?_⟩ <;>
    apply end_check <;> decide +kernel
theorem validated30 : plan30.valid := by
  refine ⟨plan30_check,plan30_pass,?_,?_⟩ <;>
    apply end_check <;> decide +kernel

theorem validated32 : plan32.valid := by
  refine ⟨plan32_check,plan32_pass,?_,?_⟩ <;>
    apply end_check <;> decide +kernel

end
end DigitCover.Abacus

namespace DigitCover.Abacus.Plan
noncomputable section
open Finset
variable {s : Plan} {l i : ℕ}

def price (s : Plan) (i : ℕ) := (s.v i:ℝ) / 1000
def rest (s : Plan) (i : ℕ) := (s.tail i:ℝ) / 1000
def debit (s : Plan) (i : ℕ) := (s.loss i:ℝ) / 1000
def reserve (s : Plan) (i : ℕ) := (s.due i:ℝ) / 1000
def fee (s : Plan) := (s.edge:ℝ)/1000
def burden (s : Plan) (i : ℕ) := (1+s.debit i+2*s.rest i)/(1-s.debit i)
def load (s : Plan) (i : ℕ) := ∑ j ∈ range (i+1), s.burden j

theorem price_nn (s : Plan) (i : ℕ) : 0 ≤ s.price i := by unfold price; positivity
theorem fee_nn (s : Plan) : 0 ≤ s.fee := by unfold fee; positivity
theorem debit_nn (s : Plan) (i : ℕ) : 0 ≤ s.debit i := by unfold debit; positivity

theorem rest_eq (s : Plan) (i : ℕ) :
    s.rest i = ∑ j ∈ range s.n, if i ≤ j then s.price j else 0 := by
  simp only [rest,tail,cs_def,Nat.cast_sum,apply_ite Nat.cast,Nat.cast_zero,price,sum_div,
    ite_div,zero_div]

theorem debit_eq (s : Plan) (i : ℕ) :
    s.debit i = s.rest i + s.reserve i := by
  rw [debit,loss,Nat.cast_add,add_div,rest,reserve]

theorem rest_zero (h : s.n ≤ i) : s.rest i = 0 := by
  rw [rest_eq]
  apply sum_eq_zero
  intro j hj
  exact ite_eq_right (by have := mem_range.mp hj; omega)

theorem debit_zero (h : s.n ≤ i) : s.debit i = 0 := by
  rw [debit_eq,rest_zero h,reserve,due,ite_eq_right (not_lt.mpr h)]
  simp

theorem debit_lt (hs : s.check) (i : ℕ) : s.debit i < 1 := by
  rcases lt_or_ge i s.n with hi|hi
  · unfold debit
    exact (div_lt_one (by norm_num)).mpr (by exact_mod_cast (s.test hs hi).1)
  rw [debit_zero hi]
  norm_num

theorem round_up (n d : ℕ) (hd : d < 1000) :
    (n:ℝ) ≤ (1000-d:ℝ) * ↑((n+(999-d))/(1000-d) : ℕ) := by
  have h := Nat.lt_mul_div_succ (n+(999-d)) (by omega : 0 < 1000-d)
  rw [Nat.mul_add,mul_one] at h
  have h' : n ≤ (1000-d)*((n+(999-d))/(1000-d)) := by omega
  have he : (n:ℝ) ≤ ↑((1000-d)*((n+(999-d))/(1000-d)) : ℕ) := by exact_mod_cast h'
  simpa only [Nat.cast_mul,Nat.cast_sub hd.le,Nat.cast_ofNat] using he

theorem exc_le (hs : s.check) (hi : i < s.n) :
    2 * s.debit i / (1-s.debit i) ≤ (s.exc i:ℝ)/1000000 := by
  rw [div_le_div_iff₀ (sub_pos.mpr (debit_lt hs i)) (by norm_num)]
  have h := round_up (2000000*s.loss i) _ (s.test hs hi).1
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  unfold debit exc
  linarith only [h]

theorem burden_le (hs : s.check) (hi : i < s.n) :
    s.burden i ≤ (s.bump i:ℝ)/1000000 := by
  rw [burden,div_le_div_iff₀ (sub_pos.mpr (debit_lt hs i)) (by norm_num)]
  have h := round_up (1000000*(1000+s.loss i+2*s.tail i)) _ (s.test hs hi).1
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at h
  unfold debit rest bump
  linarith only [h]

theorem fee_le (hs : s.check) :
    ∑ j ∈ range s.n, 2 * s.debit j / (1-s.debit j) ≤ s.fee := by
  apply le_trans (sum_le_sum fun j hj => exc_le hs (mem_range.mp hj))
  rw [← sum_div,← Nat.cast_sum,← cs_def,fee]
  have h : (codeSum s.exc s.n:ℝ) ≤ s.edge*1000 := by exact_mod_cast hs.2.2.1
  linarith only [h]

theorem load_le (hs : s.check) (hi : i < s.n) : s.load i ≤ (s.gain i:ℝ)/1000000 := by
  rw [load,gain,cs_def,Nat.cast_sum,sum_div]
  apply sum_le_sum
  intro j hj
  exact burden_le hs (lt_of_lt_of_le (mem_range.mp hj) hi)

theorem reduce_price (hs : s.check) (hi : i < s.n) : (s.u i:ℝ)/10000 ≤ s.price i := by
  have h : (s.u i:ℝ) ≤ 10*s.v i := by exact_mod_cast (s.test hs hi).2.1
  rw [price]
  linarith only [h]

theorem blend (hs : s.check) (hl : s.width ≤ l) (hi : i < s.n) :
    (l+s.fee) * ((s.u i:ℝ)/10000) + s.price i * s.load i ≤
    (l+2*s.fee) * s.price i := by
  have h : (s.u i:ℝ) * (s.width*1000000+s.edge*1000:ℝ) + 10*s.v i*s.gain i ≤
      10*(s.v i:ℝ) * (s.width*1000000+2*s.edge*1000:ℝ) := by
    exact_mod_cast (s.test hs hi).2.2
  have hh := mul_nonneg (sub_nonneg.mpr (show (s.width:ℝ) ≤ l by exact_mod_cast hl))
    (sub_nonneg.mpr (reduce_price hs hi))
  have hv := mul_le_mul_of_nonneg_left (load_le hs hi) (price_nn s i)
  unfold price fee at *
  linarith only [h,hh,hv]

end
end DigitCover.Abacus.Plan

namespace DigitCover.Abacus.Plan
noncomputable section
open Finset
variable {s : Plan} {l : ℕ} {z : ℂ}

def strength (s : Plan) (z : ℂ) := 1 + 2 * ∑ i ∈ range s.n, s.price i * osc z i
def extra (s : Plan) (z : ℂ) := 2 * ∑ i ∈ range s.n, s.price i * s.load i * osc z i

theorem strength_pos (s : Plan) (hz : ‖z‖ = 1) : 0 < s.strength z :=
  show _ from add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (by norm_num)
    (sum_nonneg fun i _ => mul_nonneg (s.price_nn i) (osc_nn hz i)))

theorem blend_sum (hs : s.check) (hl : s.width ≤ l) (hz : ‖z‖ = 1) :
    l * s.strength z + s.fee + s.extra z ≤
    (l+s.fee) * (2*s.strength z - factor s.n s.u z) := by
  have h := sum_le_sum (s:=range s.n) fun i hi => mul_le_mul_of_nonneg_right
    (blend hs hl (mem_range.mp hi)) (osc_nn hz i)
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum] at h
  unfold strength extra factor
  simp only [mul_assoc]
  linarith only [h]

theorem finish (hs : s.check) (hl : s.width ≤ l) (hz : ‖z‖ = 1) {x : ℝ}
    (hx : s.strength z ^ 2 * x ≤ l * s.strength z + s.fee + s.extra z) :
    x ≤ (l+s.fee) * (1 / factor s.n s.u z) := by
  have hm := factor_pos hz s.n s.u
  have hc := s.strength_pos hz
  have hp := add_nonneg (Nat.cast_nonneg (α:=ℝ) l) s.fee_nn
  rw [← mul_div_assoc,mul_one,le_div_iff₀ hm]
  apply le_of_mul_le_mul_left _ (pow_pos hc 2)
  have ht := mul_le_mul_of_nonneg_right (hx.trans (blend_sum hs hl hz)) hm.le
  linarith only [ht,mul_nonneg hp (sq_nonneg (s.strength z - factor s.n s.u z))]

theorem cover {b m : ℕ} (hb : 0 < b) (hm : 0 < m) (hl : 0 < l)
    (hp : (b:ℝ) ≤ m + s.coeff * ((m:ℝ)/b) - s.fee * ((b:ℝ)/l)) :
    (l:ℝ)+s.fee ≤ l * ((m:ℝ)/b) * (1+s.coeff*(b:ℝ)⁻¹) := by
  field_simp at hp ⊢
  linarith only [hp]

theorem tariff {b : ℕ} (h : s.valid) (hp : 0 < s.lower)
    (hl : s.lower ≤ b) (hu : b ≤ s.upper) :
    (1+s.coeff*(b:ℝ)⁻¹)^15 * ∑ j ∈ range b, (1 / factor s.n s.u (root b j))^15 ≤
      (b:ℝ)^(484/1000:ℝ) := by
  have hb := hp.trans_le hl
  have hc := s.coeff_nn
  exact (mul_le_mul_of_nonneg_left (factor_sum hb hl h.2.1)
    (by positivity)).trans (expense s hb (at_base s h.2.2 hp hl hu))

end
end DigitCover.Abacus.Plan

namespace DigitCover.Abacus.Plan
noncomputable section
open Finset DigitCover.Frame
open scoped ComplexConjugate
variable {s : Plan} {l x i : ℕ}

def Fits (s : Plan) (l : ℕ) := s.check ∧ s.width ≤ l

theorem Fits.length (h : s.Fits l) : 2*s.n ≤ l := by
  have := h.1.2.1.trans h.2
  omega
theorem Fits.pos (h : s.Fits l) : 0 < l := h.1.1.trans_le h.2

def diag (s : Plan) (l x : ℕ) := 1 - (s.debit x + s.debit (l-1-x))

theorem diag_pos (h : s.Fits l) (hx : x < l) : 0 < s.diag l x := by
  have hn := h.length
  rw [diag,sub_pos]
  rcases le_or_gt s.n x with ha|ha
  · rw [debit_zero ha,zero_add]
    exact debit_lt h.1 _
  rw [debit_zero (show s.n ≤ l-1-x by omega),add_zero]
  exact debit_lt h.1 _

abbrev Node := ℕ ⊕ ℕ × ℕ
def edges (s : Plan) (l : ℕ) :=
  (range s.n ×ˢ range l).filter (fun v => v.2+(v.1+1) < l)

def loc (i x : ℕ) : ℂ := if x = i then 1 else 0
def mapCoef (s : Plan) (l x : ℕ) (k : Node) : ℂ :=
  match k with
  | .inl j => (Real.sqrt (s.diag l j):ℂ) * loc j x
  | .inr v => (Real.sqrt (s.price v.1):ℂ) * (loc v.2 x - loc (v.2+(v.1+1)) x)

def net (s : Plan) (l : ℕ) : Stage ℕ Node where
  inputs := range l
  outputs := (range l).disjSum (s.edges l)
  charge y := y
  coef := s.mapCoef l
  fee _ := 0

theorem edge_iff {v : ℕ × ℕ} :
    v ∈ s.edges l ↔ v.1 < s.n ∧ v.2+(v.1+1) < l := by
  rw [edges,mem_filter,mem_product,mem_range,mem_range]
  omega

theorem edges_sum {M : Type} [AddCommMonoid M] (s : Plan) (l : ℕ) (f : ℕ × ℕ → M) :
    ∑ v ∈ s.edges l, f v = ∑ i ∈ range s.n, ∑ j ∈ range (l-(i+1)), f (i,j) := by
  rw [sum_sigma']
  refine sum_bij' (fun v _ => ⟨v.1,v.2⟩) (fun v _ => (v.1,v.2))
    ?_ ?_ (by intros; rfl) (by intros; rfl) (by intros; rfl)
  · intro v hv
    obtain ⟨h₁,h₂⟩ := edge_iff.mp hv
    exact mem_sigma.mpr ⟨mem_range.mpr h₁,mem_range.mpr (by dsimp; omega)⟩
  intro v hv
  obtain ⟨h₁,h₂⟩ := mem_sigma.mp hv
  rw [mem_range] at h₁ h₂
  rw [edge_iff]
  exact ⟨h₁,by dsimp; omega⟩

theorem loc_sum (hx : x < l) (f : ℕ → ℂ) :
    ∑ y ∈ range l, f y * loc x y = f x := by
  simp [loc,mul_ite,hx]

theorem row_node (s : Plan) (hx : x < l) (f : ℕ → ℂ) :
    row (s.net l) f (.inl x) = (Real.sqrt (s.diag l x):ℂ) * f x := by
  simp only [row,net,mapCoef,mul_left_comm (f _) ((Real.sqrt _ : ℝ):ℂ),← mul_sum,
    loc_sum hx]

theorem row_edge {v : ℕ × ℕ} (hv : v ∈ s.edges l) (f : ℕ → ℂ) :
    row (s.net l) f (.inr v) = (Real.sqrt (s.price v.1):ℂ) * (f v.2 - f (v.2+(v.1+1))) := by
  have hh := (edge_iff.mp hv).2
  have ht : v.2 < l := by omega
  simp only [row,net,mapCoef,mul_left_comm (f _) ((Real.sqrt _ : ℝ):ℂ),← mul_sum]
  rw [← loc_sum ht f,← loc_sum hh f,← sum_sub_distrib]
  simp only [mul_sub]

theorem rank (h : s.Fits l) : full (s.net l) := by
  intro f hf y hy
  have hy' : y < l := mem_range.mp hy
  have he := hf (.inl y) (mem_disjSum.mpr (Or.inl ⟨y,hy,rfl⟩))
  rw [row_node s hy'] at he
  exact (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (diag_pos h hy')).ne')

def energy (s : Plan) (l : ℕ) (f : ℕ → ℂ) :=
  ∑ k ∈ (s.net l).outputs, ‖row (s.net l) f k‖^2

theorem energy_eq (h : s.Fits l) (f : ℕ → ℂ) :
    s.energy l f = (∑ j ∈ range l, s.diag l j * ‖f j‖^2) +
    ∑ i ∈ range s.n, s.price i * ∑ j ∈ range (l-(i+1)), ‖f j - f (j+(i+1))‖^2 := by
  rw [energy,show (s.net l).outputs = (range l).disjSum (s.edges l) from rfl,sum_disjSum]
  congr 1
  · apply sum_congr rfl
    intro j hj
    rw [row_node s (mem_range.mp hj),norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,Real.sq_sqrt (diag_pos h (mem_range.mp hj)).le]
  rw [edges_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [row_edge ((edge_iff (s:=s) (l:=l) (v:=(i,j))).mpr ⟨mem_range.mp hi,
    by dsimp; have := mem_range.mp hj; omega⟩),norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt (s.price_nn i)]

end
end DigitCover.Abacus.Plan

namespace DigitCover.Abacus.Plan
noncomputable section
open Finset
variable {s : Plan} {l t u : ℕ}

def fund (s : Plan) (t : ℕ) := ∑ j ∈ range t, s.reserve j
def demand (s : Plan) (t : ℕ) := ∑ j ∈ range t, s.rest (j+s.gap)

theorem reserve_nn (s : Plan) (j : ℕ) : 0 ≤ s.reserve j := by
  unfold reserve
  positivity

theorem fund_nn (s : Plan) (t : ℕ) : 0 ≤ s.fund t :=
  sum_nonneg fun j _ => s.reserve_nn j

theorem fund_stable (h : s.n ≤ t) : s.fund t = s.fund s.n := by
  rw [fund,fund,← sum_range_add_sum_Ico _ h]
  have hh : ∑ j ∈ Ico s.n t, s.reserve j = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [reserve,due,not_lt.mpr (mem_Ico.mp hj).1]
  rw [hh,add_zero]

theorem credit (hs : s.check) (t : ℕ) : s.demand t ^ 2 ≤ s.fund t * s.fund s.n := by
  have aux (m : ℕ) (hm : m ≤ s.n) : s.demand m ^ 2 ≤ s.fund m * s.fund s.n := by
    have h : s.need m ^ 2 ≤ s.purse m * s.purse s.n :=
      of_decide_eq_true (List.all_eq_true.mp hs.2.2.2.2 _ (List.mem_range.mpr (Nat.lt_succ_of_le hm)))
    have hh : (s.need m:ℝ)^2 ≤ (s.purse m:ℝ)*s.purse s.n := by exact_mod_cast h
    simp only [need,purse,cs_def,Nat.cast_sum] at hh
    simp only [demand,fund,reserve,rest,← sum_div,div_pow,div_mul_div_comm]
    simp only [sq] at hh ⊢
    apply div_le_div_of_nonneg_right hh
    norm_num
  rcases le_total t s.n with he|he
  · exact aux t he
  have hd : s.demand t = s.demand s.n := by
    rw [demand,demand,← sum_range_add_sum_Ico _ he]
    have hh : ∑ j ∈ Ico s.n t, s.rest (j+s.gap) = 0 :=
      sum_eq_zero fun j hj => rest_zero ((mem_Ico.mp hj).1.trans (Nat.le_add_right _ _))
    rw [hh,add_zero]
  rw [hd,fund_stable he]
  exact aux s.n le_rfl

theorem cross_pay (hs : s.check) (t : ℕ) (hu : s.n ≤ u) (a b : ℝ) :
    s.demand t * (2*a*b) ≤ s.fund t * a^2 + s.fund u * b^2 := by
  rw [fund_stable hu]
  have h₁ := s.fund_nn t
  have h₂ := s.fund_nn s.n
  have h₃ := credit hs t
  by_cases ha : 0 < s.fund t
  · apply le_of_mul_le_mul_left _ ha
    nlinarith only [sq_nonneg (s.fund t*a-s.demand t*b),
      mul_le_mul_of_nonneg_right h₃ (sq_nonneg b)]
  have ht := le_antisymm (not_lt.mp ha) h₁
  rw [ht,zero_mul] at h₃
  have hz : s.demand t = 0 := by nlinarith
  rw [hz,ht,zero_mul,zero_mul,zero_add]
  positivity

theorem sharing (hs : s.Fits l) (ht : t ≤ u) (a b : ℂ) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
     (t+s.n ≤ u ∨ 2*‖a‖*‖b‖ ≤ x+y) ∧
       s.demand t*x + s.demand (l-u)*y ≤
        s.fund t*‖a‖^2 + s.fund (l-u)*‖b‖^2 := by
  rcases le_or_gt s.n (l-u) with hu|hu
  · refine ⟨2*‖a‖*‖b‖,0,by positivity,le_rfl,Or.inr (by simp),?_⟩
    simpa using cross_pay hs.1 t hu ‖a‖ ‖b‖
  rcases le_or_gt s.n t with hx|hx
  · refine ⟨0,2*‖b‖*‖a‖,le_rfl,by positivity,Or.inr (by linarith),?_⟩
    simpa only [mul_zero,zero_add,add_comm] using cross_pay hs.1 (l-u) hx ‖b‖ ‖a‖
  have := hs.1.2.1.trans hs.2
  refine ⟨0,0,le_rfl,le_rfl,Or.inl (by omega),?_⟩
  have h₁ := s.fund_nn t
  have h₂ := s.fund_nn (l-u)
  simp only [mul_zero,zero_add]
  positivity

end
end DigitCover.Abacus.Plan

namespace DigitCover.Abacus.Plan
noncomputable section
open Finset
variable {s : Plan} {l t u : ℕ} {x y : ℝ} {a b : ℂ}

def payer (s : Plan) (i k : ℕ) (a : ℂ) (x : ℝ) : ℝ :=
  (if k ≤ i then ‖a‖^2 else 0) + (if k+s.gap ≤ i then x else 0)
def signal (t u : ℕ) (a b : ℂ) (j : ℕ) : ℂ :=
  if j < t then a else if u ≤ j then b else 0

theorem payer_nn (s : Plan) (i k : ℕ) (a : ℂ) (hx : 0 ≤ x) :
    0 ≤ s.payer i k a x := by
  unfold payer
  split_ifs <;> positivity

theorem bill (s : Plan) (k : ℕ) (a : ℂ) (x : ℝ) :
    ∑ i ∈ range s.n, s.price i * s.payer i k a x =
      s.rest k*‖a‖^2+s.rest (k+s.gap)*x := by
  simp only [payer,mul_add,mul_ite,mul_zero,sum_add_distrib,rest_eq,sum_mul,ite_mul,zero_mul]

theorem ledger_side (s : Plan) (t : ℕ) (a : ℂ) (x : ℝ) :
    ∑ i ∈ range s.n, s.price i * (∑ k ∈ range t, s.payer i k a x) =
    (∑ k ∈ range t, s.rest k*‖a‖^2) + s.demand t*x := by
  simp only [mul_sum]
  rw [sum_comm]
  simp only [bill,sum_add_distrib,demand,sum_mul]

theorem crossing (ht : t ≤ u) (hg : t = 0 ∨ l ≤ u ∨ t+s.gap ≤ u)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : t+s.n ≤ u ∨ 2*‖a‖*‖b‖ ≤ x+y)
    (i j : ℕ) (hi : i < s.n) (hj : j+(i+1) < l) :
    ‖signal t u a b j - signal t u a b (j+(i+1))‖^2 ≤
    (if j < t then s.payer i (t-1-j) a x else 0) +
    (if u ≤ j+(i+1) then s.payer i (j+(i+1)-u) b y else 0) := by
  by_cases h₁ : j < t
  · rw [ite_eq_left h₁,signal,ite_eq_left h₁]
    by_cases h₂ : u ≤ j+(i+1)
    · have ha : t-1-j+s.gap ≤ i := by omega
      have hb : j+(i+1)-u+s.gap ≤ i := by omega
      have hc := hz.resolve_left (by omega)
      simp only [signal,payer,ite_eq_left h₂,ite_eq_right (not_lt.mpr (ht.trans h₂)),
        ite_eq_left ha,ite_eq_left hb,ite_eq_left (by omega : t-1-j ≤ i),
        ite_eq_left (by omega : j+(i+1)-u ≤ i)]
      linarith only [hc,pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2]
    rw [ite_eq_right h₂,add_zero,signal,ite_eq_right h₂]
    split
    · rw [sub_self,norm_zero]
      simpa using s.payer_nn i (t-1-j) a hx
    rw [sub_zero,payer,ite_eq_left (by omega : t-1-j ≤ i)]
    split <;> linarith only [hx]
  rw [ite_eq_right h₁,zero_add,signal,signal,ite_eq_right h₁,
    ite_eq_right (by omega : ¬ j+(i+1)<t)]
  by_cases h₂ : u ≤ j+(i+1)
  · rw [ite_eq_left h₂,ite_eq_left h₂]
    split
    · rw [sub_self,norm_zero]
      simpa using s.payer_nn i (j+(i+1)-u) b hy
    rw [zero_sub,norm_neg,payer,ite_eq_left (by omega : j+(i+1)-u ≤ i)]
    split <;> linarith only [hy]
  simp [h₂,show ¬u ≤ j by omega]

theorem one_charge (ht : t ≤ u) (hg : t = 0 ∨ l ≤ u ∨ t+s.gap ≤ u)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : t+s.n ≤ u ∨ 2*‖a‖*‖b‖ ≤ x+y)
    (i : ℕ) (hi : i < s.n) :
    (∑ j ∈ range (l-(i+1)), ‖signal t u a b j - signal t u a b (j+(i+1))‖^2) ≤
      (∑ k ∈ range t, s.payer i k a x) + ∑ k ∈ range (l-u), s.payer i k b y := by
  apply le_trans (sum_le_sum fun j hj => crossing ht hg hx hy hz i j hi
    (by have := mem_range.mp hj; omega))
  rw [sum_add_distrib,← sum_filter,← sum_filter]
  apply add_le_add
  · apply sum_le_sum_of_injOn (fun j => t-1-j)
    · intro j hj k hk he; dsimp at he
      have := (mem_filter.mp hj).2
      have := (mem_filter.mp hk).2
      omega
    · exact image_subset_iff.mpr fun j hj => mem_range.mpr (by have := (mem_filter.mp hj).2; omega)
    · intros; exact le_rfl
    · exact fun k _ _ => s.payer_nn i k _ hx
  apply sum_le_sum_of_injOn (fun j => j+(i+1)-u)
  · intro j hj k hk he; dsimp at he
    have := (mem_filter.mp hj).2
    have := (mem_filter.mp hk).2
    omega
  · apply image_subset_iff.mpr
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
    rw [mem_range] at h₁ ⊢
    omega
  · intros; exact le_rfl
  · exact fun k _ _ => s.payer_nn i k _ hy

theorem charges (hs : s.Fits l) (ht : t ≤ u) (hg : t = 0 ∨ l ≤ u ∨ t+s.gap ≤ u)
    (a b : ℂ) :
    ∑ i ∈ range s.n, s.price i *
      (∑ j ∈ range (l-(i+1)), ‖signal t u a b j - signal t u a b (j+(i+1))‖^2) ≤
      (∑ k ∈ range t, s.debit k*‖a‖^2) + ∑ k ∈ range (l-u), s.debit k*‖b‖^2 := by
  obtain ⟨x,y,hx,hy,hz,h⟩ := sharing hs ht a b
  apply le_trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (one_charge ht hg hx hy hz i (mem_range.mp hi)) (s.price_nn i))
  simp only [mul_add,sum_add_distrib,ledger_side,debit_eq,add_mul]
  simp only [fund,sum_mul] at h
  linarith only [h]

end
end DigitCover.Abacus.Plan

namespace DigitCover.Abacus.Plan
noncomputable section
open Finset
open scoped ComplexConjugate
variable {s : Plan} {l t u : ℕ}

theorem two_parts {M : Type} [AddCommMonoid M] (ht : t ≤ u) (hu : u ≤ l)
    (a b : ℂ) (f : ℕ → ℂ → M) (hf : ∀ j, f j 0 = 0) :
    (∑ j ∈ range l, f j (signal t u a b j)) =
    (∑ j ∈ range t, f j a) + ∑ j ∈ Ico u l, f j b := by
  rw [← sum_range_add_sum_Ico _ hu,← sum_range_add_sum_Ico _ ht]
  have hh : (∑ j ∈ Ico t u, f j (signal t u a b j)) = 0 := by
    apply sum_eq_zero
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
    rw [signal,ite_eq_right (not_lt.mpr h₁),ite_eq_right (not_le.mpr h₂),hf]
  rw [hh,add_zero]
  congr 1
  · exact sum_congr rfl fun j hj => by rw [signal,ite_eq_left (mem_range.mp hj)]
  apply sum_congr rfl
  intro j hj
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
  rw [signal,ite_eq_right (not_lt.mpr (ht.trans h₁)),ite_eq_left h₁]

theorem debit_flip (h : 0 < l) (s : Plan) (u : ℕ) (b : ℂ) :
    ∑ k ∈ range (l-u), s.debit k*‖b‖^2 =
    ∑ j ∈ Ico u l, s.debit (l-1-j)*‖b‖^2 := by
  have he := sum_Ico_reflect (fun k => s.debit k*‖b‖^2) u
    (m:=l) (n:=l-1) (by omega)
  simpa only [Nat.sub_add_cancel h,Nat.sub_self,show Ico 0 (l-u) = range (l-u) by ext j; simp] using he.symm

theorem two_energy (h : s.Fits l) (ht : t ≤ u) (hu : u ≤ l)
    (hg : t = 0 ∨ l ≤ u ∨ t+s.gap ≤ u) (a b : ℂ) :
    s.energy l (signal t u a b) ≤
      (range t).card * ‖a‖^2 + (Ico u l).card * ‖b‖^2 := by
  rw [energy_eq h,two_parts ht hu a b (fun j z => s.diag l j * ‖z‖^2) (by simp)]
  apply le_trans (add_le_add_right (charges h ht hg a b) _)
  rw [debit_flip h.pos,add_add_add_comm,← sum_add_distrib,← sum_add_distrib]
  have hx (S : Finset ℕ) (z : ℂ) : S.card * ‖z‖^2 = ∑ _j ∈ S, ‖z‖^2 := by simp
  rw [hx (range t),hx (Ico u l)]
  apply add_le_add
  · apply sum_le_sum
    intro j _
    rw [diag]
    linarith only [mul_nonneg (s.debit_nn (l-1-j)) (sq_nonneg ‖a‖)]
  apply sum_le_sum
  intro j _
  rw [diag]
  linarith only [mul_nonneg (s.debit_nn j) (sq_nonneg ‖b‖)]

def mean (S : Finset ℕ) (f : ℕ → ℂ) := (∑ j ∈ S, f j)/(S.card:ℂ)

theorem mean_pair (S : Finset ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ S, f j * conj (mean S f)).re = Path.cell S f ∧
      (S.card:ℝ)*‖mean S f‖^2 = Path.cell S f := by
  by_cases hs : S.card = 0
  · simp [hs,mean,Path.cell]
  have hp : (S.card:ℝ) ≠ 0 := by exact_mod_cast hs
  constructor
  · rw [← sum_mul,mean,map_div₀,map_natCast,← mul_div_assoc,Complex.mul_conj',Path.cell]
    push_cast
    rw [← Complex.ofReal_pow,← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.ofReal_re]
  rw [mean,norm_div,Complex.norm_natCast,div_pow,Path.cell]
  field_simp

theorem two_test (h : s.Fits l) (ht : t ≤ u) (hu : u ≤ l)
    (hg : t = 0 ∨ l ≤ u ∨ t+s.gap ≤ u) (f : ℕ → ℂ) :
    ∃ q : ℕ → ℂ, s.energy l q ≤ Path.cut l t u f ∧
      (∑ j ∈ range l, f j * conj (q j)).re = Path.cut l t u f := by
  refine ⟨signal t u (mean (range t) f) (mean (Ico u l) f),?_,?_⟩
  · apply (two_energy h ht hu hg _ _).trans
    rw [(mean_pair _ _).2,(mean_pair _ _).2,Path.cut]
  rw [two_parts ht hu _ _ (fun j z => f j * conj z) (by simp),Complex.add_re,
    (mean_pair _ _).1,(mean_pair _ _).1,Path.cut]

end
end DigitCover.Abacus.Plan

namespace DigitCover.Rim
noncomputable section
open Finset Abacus.Plan
open scoped ComplexConjugate
variable {l t u g k : ℕ}

def br (x y : ℂ) := (x * conj y).re
theorem br_sym (x y : ℂ) : br x y = br y x := by
  simp only [br,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring
theorem br_sq (x : ℂ) : br x x = ‖x‖^2 := by
  rw [br,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]
theorem br_zero (x : ℂ) : br 0 x = 0 := by simp [br]
theorem br_zero' (x : ℂ) : br x 0 = 0 := by simp [br]

def corr (l k : ℕ) (f : ℕ → ℂ) := ∑ j ∈ range (l-k), br (f j) (f (j+k))

theorem ind_sum (l a c : ℕ) (x : ℝ) :
    ∑ j ∈ range l, (if a ≤ j ∧ j < c then x else 0) = ((min l c - a:ℕ):ℝ) * x := by
  rw [← sum_filter,show (range l).filter (fun j => a ≤ j ∧ j < c) = Ico a (min l c) by
    ext j; simp; omega,sum_const,nsmul_eq_mul,Nat.card_Ico]

theorem corr_eq (ht : t ≤ u) (hu : u ≤ l) (a b : ℂ) (k : ℕ) :
    corr l k (signal t u a b) =
      ((t-k:ℕ):ℝ)*‖a‖^2 + ((l-k-u:ℕ):ℝ)*‖b‖^2 +
      ((min (l-k) t - (u-k):ℕ):ℝ)*br a b := by
  have he (j : ℕ) (hj : j ∈ range (l-k)) :
      br (signal t u a b j) (signal t u a b (j+k)) =
      (if 0 ≤ j ∧ j < t-k then ‖a‖^2 else 0) +
      (if u ≤ j ∧ j < l-k then ‖b‖^2 else 0) +
      (if u-k ≤ j ∧ j < t then br a b else 0) := by
    rw [mem_range] at hj
    by_cases hjt : j < t
    · rw [signal,ite_eq_left hjt,signal,ite_eq_right (by omega : ¬ (u ≤ j ∧ j < l-k))]
      split_ifs <;> first | omega | simp [br_zero',br_sq]
    rw [signal,ite_eq_right hjt,signal,ite_eq_right (by omega : ¬ j+k < t),
      ite_eq_right (by omega : ¬(0 ≤ j ∧ j < t-k)),
      ite_eq_right (by omega : ¬(u-k ≤ j ∧ j < t))]
    split_ifs <;> first | omega | simp [br_zero,br_sq]
  rw [corr,sum_congr rfl he,sum_add_distrib,sum_add_distrib,ind_sum,ind_sum,ind_sum,
    min_self,min_eq_right (by omega : t-k ≤ l-k),Nat.sub_zero]

theorem piece_mass (ht : t ≤ u) (hu : u ≤ l) (a b : ℂ) (e : ℕ) :
    ∑ j ∈ range l, (if j < e then ‖signal t u a b j‖^2 else 0) =
      (min e t:ℝ)*‖a‖^2 + ((min e l - u:ℕ):ℝ)*‖b‖^2 := by
  have he (j : ℕ) :
      (if j < e then ‖signal t u a b j‖^2 else 0) =
      (if 0 ≤ j ∧ j < min e t then ‖a‖^2 else 0) +
      (if u ≤ j ∧ j < e then ‖b‖^2 else 0) := by
    unfold signal
    split_ifs <;> first | omega | simp
  simp only [he,sum_add_distrib,ind_sum,min_eq_right (by omega : min e t ≤ l),
    min_comm l e,Nat.sub_zero,Nat.cast_min]
theorem last_mass (ht : t ≤ u) (hu : u ≤ l) (a b : ℂ) (e : ℕ) :
    ∑ j ∈ range l, (if l-1-j < e then ‖signal t u a b j‖^2 else 0) =
      ((t-(l-e):ℕ):ℝ)*‖a‖^2 + ((l-max u (l-e):ℕ):ℝ)*‖b‖^2 := by
  have he (j : ℕ) (hj : j ∈ range l) :
      (if l-1-j < e then ‖signal t u a b j‖^2 else 0) =
      (if l-e ≤ j ∧ j < t then ‖a‖^2 else 0) +
      (if max u (l-e) ≤ j ∧ j < l then ‖b‖^2 else 0) := by
    rw [mem_range] at hj
    unfold signal
    split_ifs <;> first | omega | simp
  rw [sum_congr rfl he,sum_add_distrib,ind_sum,ind_sum,min_self,min_eq_right (ht.trans hu)]

theorem echo (ht : t ≤ u) (hu : u ≤ l) (hg : t = 0 ∨ l ≤ u ∨ t+g = u)
    (hk : k ≤ l) (a b : ℂ) :
    let f := signal t u a b
    ∑ j ∈ range l, ‖f j‖^2 ≤ corr l k f - corr l (l+g-k) f +
      (∑ j ∈ range l, if j < k then ‖f j‖^2 else 0) +
      ∑ j ∈ range l, if l-1-j < k then ‖f j‖^2 else 0 := by
  dsimp
  have hc : min (l-k) t - (u-k) = min (l-(l+g-k)) t - (u-(l+g-k)) := by omega
  rw [corr_eq ht hu,corr_eq ht hu,hc,piece_mass ht hu,last_mass ht hu,
    two_parts ht hu a b (fun _ z => ‖z‖^2) (by simp)]
  simp only [sum_const,nsmul_eq_mul,Nat.card_Ico,card_range,min_eq_left hk,← Nat.cast_min]
  have ha : (t:ℝ) + ((t-(l+g-k):ℕ):ℝ) ≤
      ((t-k:ℕ):ℝ) + (min k t:ℕ) + ((t-(l-k):ℕ):ℝ) := by
    exact_mod_cast (show t+(t-(l+g-k)) ≤ t-k + min k t + (t-(l-k)) by omega)
  have hb : ((l-u:ℕ):ℝ) + ((l-(l+g-k)-u:ℕ):ℝ) ≤
      ((l-k-u:ℕ):ℝ) + ((k-u:ℕ):ℝ) + ((l-max u (l-k):ℕ):ℝ) := by
    exact_mod_cast (show l-u+(l-(l+g-k)-u) ≤ l-k-u+(k-u)+(l-max u (l-k)) by omega)
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖a‖),
    mul_le_mul_of_nonneg_right hb (sq_nonneg ‖b‖)]
end
end DigitCover.Rim

namespace DigitCover.Abacus.Plan
noncomputable section
open Finset DigitCover.Frame
open scoped ComplexConjugate
variable {s : Plan} {l t u : ℕ}

def applyNet (s : Plan) (l : ℕ) (f : ℕ → ℂ) := adj (s.net l) (row (s.net l) f)
def impulse (s : Plan) (l x : ℕ) := Classical.epsilon (fun f : ℕ → ℂ =>
  ∀ y ∈ range l, s.applyNet l f y = loc x y)

theorem impulse_eq (h : s.Fits l) (x : ℕ) : ∀ y ∈ range l, s.applyNet l (s.impulse l x) y =
    loc x y :=
  Classical.epsilon_spec (solve _ (rank h) (loc x))

def aux (s : Plan) (l x : ℕ) := row (s.net l) (s.impulse l x)
def combo (s : Plan) (l : ℕ) (f : ℕ → ℂ) (j : ℕ) :=
  ∑ x ∈ range l, f x * s.impulse l x j
def spend (s : Plan) (l : ℕ) (f : ℕ → ℂ) := s.energy l (s.combo l f)

theorem row_combo (s : Plan) (l : ℕ) (f : ℕ → ℂ) (k : Node) :
    row (s.net l) (s.combo l f) k = ∑ x ∈ range l, f x * s.aux l x k := by
  simp only [row,combo,sum_mul,aux,mul_sum,mul_assoc]
  rw [sum_comm]

theorem combo_eq (h : s.Fits l) (f : ℕ → ℂ) (y : ℕ) (hy : y ∈ range l) :
    s.applyNet l (s.combo l f) y = f y := by
  simp only [applyNet,adj,row_combo,sum_mul,mul_assoc]
  rw [sum_comm]
  have he (x : ℕ) : ∑ k ∈ (s.net l).outputs, s.aux l x k * conj ((s.net l).coef y k) =
      loc x y := impulse_eq h _ _ hy
  simp only [← mul_sum,he]
  simp [loc,mul_ite,hy]

theorem spend_eq (s : Plan) (l : ℕ) (f : ℕ → ℂ) :
    s.spend l f = ∑ k ∈ (s.net l).outputs, ‖∑ x ∈ range l, f x * s.aux l x k‖^2 := by
  simp only [spend,energy,row_combo]

theorem pairing (s : Plan) (l : ℕ) (f g : ℕ → ℂ) :
    ∑ k ∈ (s.net l).outputs, row (s.net l) f k * conj (row (s.net l) g k) =
      ∑ y ∈ range l, s.applyNet l f y * conj (g y) :=
  dual (s.net l) g _

theorem positive_pair (z w : ℂ) :
    2 * (z * conj w).re ≤ ‖z‖^2+‖w‖^2 := by
  have h := Complex.normSq_nonneg (z-w)
  rw [Complex.normSq_sub,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at h
  linarith only [h]

theorem sandwich (s : Plan) (l : ℕ) (f g : ℕ → ℂ) :
    2 * (∑ y ∈ range l, s.applyNet l f y * conj (g y)).re ≤ s.energy l f + s.energy l g := by
  rw [← pairing,Complex.re_sum,mul_sum,energy,energy,← sum_add_distrib]
  exact sum_le_sum fun _ _ => positive_pair _ _

theorem cut_paid (h : s.Fits l) (ht : t ≤ u) (hu : u ≤ l)
    (hg : t = 0 ∨ l ≤ u ∨ t+s.gap ≤ u) (f : ℕ → ℂ) :
    Path.cut l t u f ≤ s.spend l f := by
  obtain ⟨q,hq,hq'⟩ := two_test h ht hu hg f
  have he := s.sandwich l (s.combo l f) q
  have hj : ∑ y ∈ range l, s.applyNet l (s.combo l f) y * conj (q y) =
      ∑ y ∈ range l, f y * conj (q y) := sum_congr rfl fun y hy => by rw [combo_eq h _ _ hy]
  rw [hj,hq'] at he
  rw [spend]
  linarith only [he,hq]

theorem inverse_full (h : s.Fits l) (f : ℕ → ℂ)
    (hf : ∀ k ∈ (s.net l).outputs, (∑ x ∈ range l, f x * s.aux l x k) = 0)
    (y : ℕ) (hy : y ∈ range l) : f y = 0 := by
  rw [← combo_eq h f y hy,applyNet,adj]
  exact sum_eq_zero fun k hk => by rw [row_combo,hf k hk,zero_mul]

theorem gram_eq (h : s.Fits l) {x : ℕ} (hx : x ∈ range l) (y : ℕ) :
    ∑ k ∈ (s.net l).outputs, s.aux l x k * conj (s.aux l y k) =
      conj (s.impulse l y x) := by
  rw [aux,aux,pairing]
  apply (sum_eq_single_of_mem x hx ?_).trans
  · rw [impulse_eq h _ _ hx]
    simp [loc]
  intro j hj hne
  rw [impulse_eq h _ _ hj]
  simp [loc,hne]

end
end DigitCover.Abacus.Plan

namespace DigitCover.Abacus.Plan
noncomputable section
open Finset DigitCover.Frame
open scoped ComplexConjugate
variable {l j r : ℕ} {s : Plan}

def force (l r : ℕ) (f : ℕ → ℂ) (j : ℕ) :=
  (if j+r < l then f j-f (j+r) else 0) + (if r ≤ j then f j-f (j-r) else 0)

theorem forces (hj : j < l) (r : ℕ) (f : ℕ → ℂ) :
    ∑ i ∈ range (l-r), (f i - f (i+r)) * (loc i j - loc (i+r) j) = force l r f j := by
  simp only [mul_sub,sum_sub_distrib]
  have h₀ : ∑ i ∈ range (l-r), (f i-f (i+r)) * loc i j =
      if j+r < l then f j - f (j+r) else 0 := by
    simp [loc,mul_ite,show j < l-r ↔ j+r < l by omega]
  rw [h₀,force,sub_eq_add_neg]
  congr 1
  split
  · rename_i h
    rw [sum_eq_single_of_mem (j-r) (mem_range.mpr (by omega))]
    · simp [Nat.sub_add_cancel h,loc]
    intro i _ hne
    simp [loc,show j ≠ i+r by omega]
  rename_i h
  rw [sum_eq_zero,neg_zero]
  intro i _
  simp [loc,show j ≠ i+r by omega]

theorem edge_pair (s : Plan) (j : ℕ) (f : ℕ → ℂ) {v : ℕ × ℕ} (hv : v ∈ s.edges l) :
    row (s.net l) f (.inr v) * conj ((s.net l).coef j (.inr v)) =
      s.price v.1 * ((f v.2-f (v.2+(v.1+1))) * (loc v.2 j - loc (v.2+(v.1+1)) j)) := by
  rw [row_edge hv]
  change _ * conj ((_ : ℂ)*(loc _ _ - loc _ _)) = _
  have hl (k : ℕ) : conj (loc k j) = loc k j := by simp [loc,apply_ite (starRingEnd ℂ)]
  rw [map_mul,Complex.conj_ofReal,map_sub,hl,hl,mul_mul_mul_comm,← Complex.ofReal_mul,← sq,
    Real.sq_sqrt (s.price_nn v.1)]

theorem node_pair (h : s.Fits l) (hj : j < l) (f : ℕ → ℂ) :
    ∑ i ∈ range l, row (s.net l) f (.inl i) * conj ((s.net l).coef j (.inl i)) =
      s.diag l j * f j := by
  rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
  · rw [row_node s hj]
    change _ * conj ((_ : ℂ)*loc j j) = _
    simp only [loc,ite_true,mul_one,Complex.conj_ofReal]
    rw [mul_right_comm,← Complex.ofReal_mul,← sq,Real.sq_sqrt (diag_pos h hj).le]
  intro i _ hne
  simp [net,mapCoef,loc,Ne.symm hne]

theorem formula (h : s.Fits l) (hj : j < l) (f : ℕ → ℂ) :
    s.applyNet l f j = s.diag l j * f j +
      ∑ i ∈ range s.n, (s.price i:ℂ) * force l (i+1) f j := by
  rw [applyNet,adj,show (s.net l).outputs = (range l).disjSum (s.edges l) from rfl,
    sum_disjSum,node_pair h hj f,edges_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [← forces hj,mul_sum]
  apply sum_congr rfl
  intro k hk
  exact edge_pair s _ _ ((edge_iff (v:=(i,k))).mpr
    ⟨mem_range.mp hi,by dsimp; have := mem_range.mp hk; omega⟩)

end
end DigitCover.Abacus.Plan

namespace DigitCover.Abacus.Plan
noncomputable section
open Finset
open scoped ComplexConjugate
variable {s : Plan} {l : ℕ} {f : ℕ → ℂ}

theorem component (a : ℂ) (r : ℝ) (z : ℂ) : (a * (r*z)).re = r*(a*z).re := by
  rw [mul_left_comm,Complex.re_ofReal_mul]

theorem least (h : s.Fits l) (a : ℂ)
    (hf : ∀ j ∈ range l, 0 ≤ (a*s.applyNet l f j).re) (j : ℕ) (hj : j ∈ range l) :
    0 ≤ (a*f j).re := by
  obtain ⟨x,hx,hmin⟩ := exists_min_image (range l) (fun y => (a*f y).re) ⟨j,hj⟩
  apply le_trans _ (hmin j hj)
  have hx' := mem_range.mp hx
  have hh := hf x hx
  rw [formula h hx',mul_add,Complex.add_re,component,mul_sum,Complex.re_sum] at hh
  have he : ∑ i ∈ range s.n, (a*((s.price i:ℂ)*force l (i+1) f x)).re ≤ 0 := by
    apply sum_nonpos
    intro i _
    rw [component]
    apply mul_nonpos_of_nonneg_of_nonpos (s.price_nn i)
    rw [force,mul_add,Complex.add_re]
    apply add_nonpos
    · split
      · rename_i ht
        rw [mul_sub,Complex.sub_re,sub_nonpos]
        exact hmin _ (mem_range.mpr ht)
      simp
    split
    · rw [mul_sub,Complex.sub_re,sub_nonpos]
      exact hmin _ (mem_range.mpr (by omega))
    simp
  exact nonneg_of_mul_nonneg_right (by linarith only [he,hh] :
    0 ≤ s.diag l x * (a * f x).re) (diag_pos h hx')

theorem impulse_component (h : s.Fits l) {x : ℕ} (hx : x ∈ range l)
    (y : ℕ) (a : ℂ) (ha : 0 ≤ a.re) : 0 ≤ (a * s.impulse l y x).re := by
  apply least h _ _ _ hx
  intro j hj
  rw [impulse_eq h _ _ hj]
  unfold loc
  split <;> simp [ha]

theorem positive (h : s.Fits l) {x : ℕ} (hx : x ∈ range l) (y : ℕ) :
    (∑ k ∈ (s.net l).outputs, s.aux l x k * conj (s.aux l y k)) =
      (‖∑ k ∈ (s.net l).outputs, s.aux l x k * conj (s.aux l y k)‖:ℂ) := by
  rw [gram_eq h hx]
  have hp := impulse_component h hx y 1 (by simp)
  have ha := impulse_component h hx y Complex.I (by simp)
  have hb := impulse_component h hx y (-Complex.I) (by simp)
  simp only [one_mul,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.neg_re,
    zero_mul,one_mul,zero_sub,neg_mul,neg_neg] at hp ha hb
  have he : s.impulse l y x = ((s.impulse l y x).re:ℂ) := by
    apply Complex.ext <;> simp <;> linarith only [ha,hb]
  conv_lhs => rw [he]
  conv_rhs => rw [he]
  rw [Complex.conj_ofReal,Complex.norm_real,Real.norm_of_nonneg hp]

end
end DigitCover.Abacus.Plan

namespace DigitCover.Abacus.Plan
noncomputable section
open Finset DigitCover.Frame
open scoped ComplexConjugate
variable {s : Plan} {l : ℕ}

theorem cap_pair (z w : ℂ) {d : ℝ} (hd : 0 < d) :
    2*(z * conj w).re ≤ ‖z‖^2/d + d*‖w‖^2 := by
  have hh := Complex.re_le_norm (z*conj w)
  rw [norm_mul,RCLike.norm_conj] at hh
  rw [← sub_le_iff_le_add,le_div_iff₀ hd]
  linarith only [sq_nonneg (‖z‖-d*‖w‖),mul_le_mul_of_nonneg_right hh hd.le]

theorem energy_pair (s : Plan) (l : ℕ) (q : ℕ → ℂ) :
    s.energy l q = ∑ y ∈ range l, (s.applyNet l q y * conj (q y)).re := by
  rw [← Complex.re_sum,← pairing,Complex.re_sum,energy]
  apply sum_congr rfl
  intro k _
  rw [Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]

theorem cap_energy (h : s.Fits l) (q : ℕ → ℂ) :
    s.energy l q ≤ ∑ y ∈ range l, ‖s.applyNet l q y‖^2 / s.diag l y := by
  have hh := sum_le_sum (s:=range l) fun y hy =>
    cap_pair (s.applyNet l q y) (q y) (diag_pos h (mem_range.mp hy))
  rw [← mul_sum,← energy_pair,sum_add_distrib] at hh
  have he : ∑ y ∈ range l, s.diag l y * ‖q y‖^2 ≤ s.energy l q := by
    rw [energy_eq h]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (s.price_nn i)
      (sum_nonneg fun j _ => sq_nonneg _))
  linarith only [he,hh]

def residual (s : Plan) (l : ℕ) (L : ℝ) (f : ℕ → ℂ) (y : ℕ) :=
  (L:ℂ) * f y - s.applyNet l f y
def corrector (s : Plan) (l : ℕ) (L : ℝ) (f : ℕ → ℂ) (y : ℕ) :=
  (L:ℂ) * s.combo l f y - f y

theorem row_corrector (s : Plan) (l : ℕ) (L : ℝ) (f : ℕ → ℂ) (k : Node) :
    row (s.net l) (s.corrector l L f) k =
      (L:ℂ)*row (s.net l) (s.combo l f) k - row (s.net l) f k := by
  simp only [corrector,row,sub_mul,mul_assoc,sum_sub_distrib,mul_sum]

theorem corrector_eq (h : s.Fits l) (L : ℝ) (f : ℕ → ℂ) (y : ℕ) (hy : y ∈ range l) :
    s.applyNet l (s.corrector l L f) y = s.residual l L f y := by
  rw [residual,← combo_eq h f y hy]
  simp only [applyNet,adj,row_corrector,sub_mul,mul_assoc,sum_sub_distrib,mul_sum]

theorem corrector_sq (z w : ℂ) (L : ℝ) :
    ‖(L:ℂ)*z-w‖^2 = L^2*‖z‖^2 + ‖w‖^2 - 2*L*(z * conj w).re := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    mul_assoc (L:ℂ),Complex.re_ofReal_mul]
  ring

theorem correction (h : s.Fits l) (L : ℝ) (f : ℕ → ℂ) :
    s.energy l (s.corrector l L f) = L^2*s.spend l f + s.energy l f -
      2*L*∑ y ∈ range l, ‖f y‖^2 := by
  simp only [spend,energy,row_corrector,corrector_sq,sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [← Complex.re_sum,pairing,Complex.re_sum]
  congr 2
  apply sum_congr rfl
  intro y hy
  rw [combo_eq h _ _ hy,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]

def offset (s : Plan) (l : ℕ) (L : ℝ) (f : ℕ → ℂ) (j : ℕ) :=
  (s.residual l L f j * conj (f j)).re + ‖s.residual l L f j‖^2/s.diag l j

theorem pay_offset (h : s.Fits l) (L : ℝ) (f : ℕ → ℂ) :
    L^2 * s.spend l f ≤ L * (∑ j ∈ range l, ‖f j‖^2) +
      ∑ j ∈ range l, s.offset l L f j := by
  have hh := cap_energy h (s.corrector l L f)
  rw [correction h] at hh
  have he : ∑ y ∈ range l, (s.residual l L f y * conj (f y)).re =
      L * (∑ y ∈ range l, ‖f y‖^2) - s.energy l f := by
    rw [energy_pair,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    rw [residual,sub_mul,mul_assoc,Complex.sub_re,Complex.re_ofReal_mul,Complex.mul_conj',
      ← Complex.ofReal_pow,Complex.ofReal_re]
  have hk : ∑ y ∈ range l, ‖s.applyNet l (s.corrector l L f) y‖^2 / s.diag l y =
      ∑ y ∈ range l, ‖s.residual l L f y‖^2 / s.diag l y :=
    sum_congr rfl fun y hy => by rw [corrector_eq h _ _ _ hy]
  rw [hk] at hh
  unfold offset
  rw [sum_add_distrib,he]
  linarith only [hh]

end
end DigitCover.Abacus.Plan

namespace DigitCover.Abacus.Plan
noncomputable section
open Finset
open scoped ComplexConjugate
variable {s : Plan} {l j : ℕ} {f : ℕ → ℂ} {z : ℂ}

def fringe (s : Plan) (j : ℕ) (z : ℂ) :=
  ∑ i ∈ range s.n, (s.price i:ℂ) * (if j ≤ i then 1-z^(i+1) else 0)
def rim (s : Plan) (j : ℕ) (z : ℂ) := (s.debit j:ℂ)+s.fringe j z

theorem fringe_re (s : Plan) (j : ℕ) (z : ℂ) :
    (s.fringe j z).re = ∑ i ∈ range s.n, if j ≤ i then s.price i * osc z i else 0 := by
  simp only [fringe,Complex.re_sum,Complex.re_ofReal_mul,apply_ite Complex.re,Complex.sub_re,
    Complex.one_re,Complex.zero_re,osc,mul_ite,mul_zero]

theorem fringe_sq (s : Plan) (j : ℕ) (hz : ‖z‖ = 1) :
    ‖s.fringe j z‖^2 ≤ s.rest j * (2 * (s.fringe j z).re) := by
  rw [rest_eq,fringe_re,mul_sum,fringe]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    split
    · exact s.price_nn i
    exact le_rfl
  · intro i _
    apply mul_nonneg (by norm_num)
    split
    · exact mul_nonneg (s.price_nn i) (osc_nn hz i)
    exact le_rfl
  intro i _
  split
  · have he := Path.real_slope (show ‖z^(i+1)‖ = 1 by rw [norm_pow,hz,one_pow])
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,← Path.slopeMag,he,osc]
    exact le_of_eq (by ring)
  simp

theorem rim_zero (h : s.n ≤ j) (z : ℂ) : s.rim j z = 0 := by
  rw [rim,debit_zero h,Complex.ofReal_zero,zero_add,fringe]
  apply sum_eq_zero
  intro i hi
  rw [ite_eq_right (by have := mem_range.mp hi; omega : ¬j ≤ i),mul_zero]

theorem advance (h : Path.Geometric f z) (j k : ℕ) : f (j+k) = f j * z^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc,h.next,ih,mul_assoc,pow_succ]

theorem reverse (h : Path.Geometric f z) {r : ℕ} (hr : r ≤ j) :
    f (j-r) = f j * conj z^r := by
  have hh := advance h (j-r) r
  rw [Nat.sub_add_cancel hr] at hh
  conv_rhs => rw [hh,mul_assoc,← mul_pow,Complex.mul_conj',h.unit]
  simp

theorem force_phase (h : Path.Geometric f z) (hj : j < l) (i : ℕ) :
    force l (i+1) f j = f j * ((1-z^(i+1)) + (1-conj z^(i+1)) -
      ((if j ≤ i then 1-conj z^(i+1) else 0) +
       (if l-1-j ≤ i then 1-z^(i+1) else 0))) := by
  rw [force,advance h]
  by_cases hl : i+1 ≤ j
  · rw [ite_eq_left hl,reverse h hl,ite_eq_right (by omega : ¬j ≤ i)]
    split_ifs <;> first | omega | ring
  rw [ite_eq_right hl,ite_eq_left (by omega : j ≤ i)]
  split_ifs <;> first | omega | ring

theorem expand_strength (s : Plan) (z : ℂ) :
    (s.strength z:ℂ) = 1 + ∑ i ∈ range s.n,
      (s.price i:ℂ) * ((1-z^(i+1))+(1-conj z^(i+1))) := by
  rw [strength,Complex.ofReal_add,Complex.ofReal_one,mul_sum,Complex.ofReal_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  have he := Complex.add_conj (z^(i+1))
  rw [map_pow] at he
  simp only [osc,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  rw [Complex.ofReal_mul] at he
  norm_num only [Complex.ofReal_ofNat] at he ⊢
  linear_combination (s.price i:ℂ)*he

theorem residual_phase (hs : s.Fits l) (h : Path.Geometric f z) (hj : j < l) :
    s.residual l (s.strength z) f j =
      f j * (s.rim j (conj z) + s.rim (l-1-j) z) := by
  rw [residual,formula hs hj,expand_strength]
  have hh : (∑ i ∈ range s.n, (s.price i:ℂ) * force l (i+1) f j) =
      f j * ((∑ i ∈ range s.n, (s.price i:ℂ)*((1-z^(i+1))+(1-conj z^(i+1)))) -
        (s.fringe j (conj z) + s.fringe (l-1-j) z)) := by
    rw [fringe,fringe,← sum_add_distrib,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [force_phase h hj]
    ring
  rw [hh,diag,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_add,rim,rim]
  ring

end
end DigitCover.Abacus.Plan
