import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Field104

/- Adapted for discriminant -104 from andrewli06's proof for discriminant -164,
Goldbach commit 1473f4907f8dd76f7c09fd1cc7ca7a9f5de3ceac, Apache-2.0.
The changes here are for the six-class bound and the prime above two. -/

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

def coords : (ℤ × ℤ) ≃ R where
  toFun v := ⟨v.1,v.2⟩
  invFun a := (a.re,a.im)
  left_inv _ := rfl
  right_inv _ := rfl

def box (c : ℤ) (n : ℕ) : Finset R :=
  ((Ico c (c+n)) ×ˢ (Ico c (c+n))).map coords.toEmbedding

theorem mem_box {a : R} {c : ℤ} {n : ℕ} :
    a ∈ box c n ↔ c ≤ a.re ∧ a.re < c+n ∧ c ≤ a.im ∧ a.im < c+n := by
  rw [box,mem_map_equiv]
  simp [coords,and_assoc]

theorem size_box (c : ℤ) (n : ℕ) : (box c n).card = n^2 := by
  simp [box,card_product,Int.card_Ico,sq]

def red (I : Idl) : R →+* O ⧸ I := (Ideal.Quotient.mk I).comp iso.toRingHom

theorem red_surj (I : Idl) : Function.Surjective (red I) :=
  Ideal.Quotient.mk_surjective.comp iso.surjective

theorem red_zero (I : Idl) (a : R) : red I a = 0 ↔ iso a ∈ I :=
  Ideal.Quotient.eq_zero_iff_mem

theorem red_card (I : Idl) : Nat.card (O ⧸ I) = I.absNorm := by
  rw [Ideal.absNorm_apply]
  rfl

theorem red_finite {I : Idl} (hi : I ≠ 0) : Finite (O ⧸ I) :=
  Nat.finite_of_card_ne_zero ((red_card I).trans_ne (norm_pos hi).ne')

theorem small_period {I : Idl} (hi : I ≠ 0) :
    ∃ a : R, a ≠ 0 ∧ red I a = 0 ∧
      |a.re| ≤ (I.absNorm.sqrt:ℤ) ∧ |a.im| ≤ (I.absNorm.sqrt:ℤ) := by
  let := red_finite hi
  let := Fintype.ofFinite (O ⧸ I)
  let n := I.absNorm.sqrt
  have hh : (univ : Finset (O ⧸ I)).card < (box 0 (n+1)).card := by
    rw [card_univ,← Nat.card_eq_fintype_card,red_card,size_box,sq]
    exact Nat.lt_succ_sqrt _
  obtain ⟨a,ha,b,hb,he,hr⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f := red I) hh
    (fun _ _ => mem_univ _)
  refine ⟨a-b,sub_ne_zero.mpr he,by rw [map_sub,hr,sub_self],?_⟩
  rw [mem_box] at ha hb
  change |a.re-b.re| ≤ (n:ℤ) ∧ |a.im-b.im| ≤ (n:ℤ)
  rw [abs_le,abs_le]
  omega

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

theorem lattice_reduce {w : R} (hw : w ≠ 0) {t : ℤ} (hr : |w.re| ≤ t)
    (hi : |w.im| ≤ t) (a : R) :
    ∃ q : R, |(a-q*w).re| ≤ 27*t ∧ |(a-q*w).im| ≤ 27*t := by
  let d := w.re^2 + 26*w.im^2
  have hd : 0 < d := by
    by_cases he : w.re = 0
    · have h : w.im ≠ 0 := fun e => hw (Zsqrtd.ext he e)
      unfold d
      positivity
    unfold d
    positivity
  let m := a.re*w.re + 26*a.im*w.im
  let n := a.im*w.re - a.re*w.im
  let q : R := ⟨m/d,n/d⟩
  let u := m % d
  let v := n % d
  have hu : |u| ≤ d := by
    rw [abs_of_nonneg (Int.emod_nonneg m hd.ne')]
    exact (Int.emod_lt_of_pos m hd).le
  have hv : |v| ≤ d := by
    rw [abs_of_nonneg (Int.emod_nonneg n hd.ne')]
    exact (Int.emod_lt_of_pos n hd).le
  have ef : (a-q*w).re*d = u*w.re - 26*(v*w.im) := by
    change (a.re-(m/d*w.re + -26*(n/d)*w.im))*d = _
    rw [show u = m-d*(m/d) from Int.emod_def ..,show v = n-d*(n/d) from Int.emod_def ..]
    unfold m n d
    ring
  have eg : (a-q*w).im*d = u*w.im + v*w.re := by
    change (a.im-(m/d*w.im+n/d*w.re))*d = _
    rw [show u = m-d*(m/d) from Int.emod_def ..,show v = n-d*(n/d) from Int.emod_def ..]
    unfold m n d
    ring
  have ht : 0 ≤ t := (abs_nonneg _).trans hr
  refine ⟨q,le_of_mul_le_mul_right ?_ hd,le_of_mul_le_mul_right ?_ hd⟩
  · rw [← abs_of_pos hd,← abs_mul,ef,abs_of_pos hd]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℤ)<26)]
    linarith only [mul_le_mul hu hr (abs_nonneg _) hd.le, mul_le_mul hv hi (abs_nonneg _) hd.le]
  · rw [← abs_of_pos hd,← abs_mul,eg,abs_of_pos hd]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul hu hi (abs_nonneg _) hd.le, mul_le_mul hv hr (abs_nonneg _) hd.le,
      mul_nonneg hd.le ht]

def pad (I : Idl) := 27*I.absNorm.sqrt

theorem has_rep {I : Idl} (hi : I ≠ 0) (r : O ⧸ I) :
    ∃ a : R, red I a = r ∧ |a.re| ≤ (pad I:ℤ) ∧ |a.im| ≤ (pad I:ℤ) := by
  obtain ⟨w,hw,he,hr,him⟩ := small_period hi
  obtain ⟨a,rfl⟩ := red_surj I r
  obtain ⟨q,hq⟩ := lattice_reduce hw hr him a
  refine ⟨a-q*w,by rw [map_sub,map_mul,he,mul_zero,sub_zero],?_⟩
  simpa only [pad,Nat.cast_mul,Nat.cast_ofNat] using hq

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

def fibre (I : Idl) (r : O ⧸ I) (c : ℤ) (n : ℕ) :=
  (box c n).filter (fun a => red I a = r)

theorem fibre_total (I : Idl) [Fintype (O ⧸ I)] (c : ℤ) (n : ℕ) :
    ∑ r, (fibre I r c n).card = n^2 := by
  unfold fibre
  simp_rw [card_filter]
  rw [sum_comm]
  simp [size_box]

variable {I : Idl}

theorem shift_fibre (hi : I ≠ 0) (r s : O ⧸ I) (c : ℤ) (n : ℕ) :
    (fibre I r c n).card ≤ (fibre I s (c-pad I) (n+2*pad I)).card := by
  obtain ⟨d,hd,hr,him⟩ := has_rep hi (s-r)
  rw [abs_le] at hr him
  refine card_le_card_of_injOn (fun a : R => a+d) ?_ (fun _ _ _ _ e => add_right_cancel e)
  intro a ha
  obtain ⟨hb,he⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨?_,by rw [map_add,he,hd,add_sub_cancel]⟩
  rw [mem_box] at hb ⊢
  simp only [Zsqrtd.re_add,Zsqrtd.im_add]
  omega

theorem fibre_bounds (hi : I ≠ 0) (r : O ⧸ I) (c : ℤ) (n : ℕ) :
    (n-2*pad I)^2 ≤ I.absNorm * (fibre I r c n).card ∧
      I.absNorm * (fibre I r c n).card ≤ (n+2*pad I)^2 := by
  let := red_finite hi
  let := Fintype.ofFinite (O ⧸ I)
  constructor
  · by_cases hn : 2 * pad I ≤ n
    · have h := sum_le_sum (s := univ) (fun s _ => shift_fibre hi s r (c+pad I) (n-2*pad I))
      rw [fibre_total,add_sub_cancel_right,Nat.sub_add_cancel hn,sum_const,card_univ,
        ← Nat.card_eq_fintype_card,red_card,smul_eq_mul] at h
      exact h
    · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hn)]
  · have h := sum_le_sum (s := univ) (fun s _ => shift_fibre hi r s c n)
    rw [fibre_total,sum_const,card_univ,← Nat.card_eq_fintype_card,red_card,smul_eq_mul] at h
    exact h

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

open Real

theorem area_error {I : Idl} (hi : I ≠ 0) (r : O ⧸ I) (c : ℤ)
    {n : ℕ} {ε : ℝ} (he : ε ≤ 1)
    (h : 252 * sqrt (I.absNorm:ℝ) ≤ ε * n) :
    |(I.absNorm:ℝ) * (fibre I r c n).card - (n:ℝ)^2| ≤ ε * (n:ℝ)^2 := by
  have hp : 6 * (pad I:ℝ) ≤ ε * n := by
    have hm : (I.absNorm.sqrt:ℝ) ≤ sqrt I.absNorm :=
      Real.le_sqrt_of_sq_le (by rw [sq];exact_mod_cast Nat.sqrt_le _)
    unfold pad
    push_cast
    linarith
  have ht : 2 * (pad I:ℝ) ≤ n := by
    linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n),Nat.cast_nonneg (α := ℝ) (pad I)]
  obtain ⟨hl,hu⟩ := fibre_bounds hi r c n
  have hlow : ((n-2*pad I:ℕ):ℝ)^2 ≤ (I.absNorm:ℝ) * (fibre I r c n).card :=
    by exact_mod_cast hl
  rw [Nat.cast_sub (by exact_mod_cast ht : 2 * pad I ≤ n)] at hlow
  push_cast at hlow
  have hhi : (I.absNorm:ℝ) * (fibre I r c n).card ≤ ((n:ℝ)+2*pad I)^2 :=
    by exact_mod_cast hu
  have h1 := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg n)
  have h2 := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (pad I))
  have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (pad I)) (Nat.cast_nonneg (α := ℝ) n)
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (pad I:ℝ)]

def side (L : ℝ) : ℕ := ⌊exp (398/100*L)⌋₊

def precision (L : ℝ) := exp (-L/200)

theorem side_height {L : ℝ} (hL : 1024 ≤ L) :
    1 ≤ side L ∧ exp (398/100*L) ≤ 2 * (side L:ℝ) ∧ (side L:ℝ) ≤ exp (398/100*L) := by
  have he : 2 ≤ exp (398/100*L) := by linarith [add_one_le_exp (398/100*L)]
  have hl : exp (398/100*L) < side L + 1 := Nat.lt_floor_add_one _
  refine ⟨Nat.le_floor (by norm_num;linarith), by linarith,Nat.floor_le (exp_pos _).le⟩

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

open Real

theorem area_uniform {L : ℝ} (hL : 100000 ≤ L) {I : Idl} (hi : I ≠ 0)
    (hI : (I.absNorm:ℝ) ≤ exp (792/100*L)) (r : O ⧸ I) (c : ℤ) :
    |(I.absNorm:ℝ) * (fibre I r c (side L)).card - (side L:ℝ)^2| ≤
      precision L * (side L:ℝ)^2 := by
  obtain ⟨_,h,_⟩ := side_height (by linarith : 1024 ≤ L)
  apply area_error hi r c (exp_le_one_iff.mpr (by linarith))
  have hh : sqrt I.absNorm ≤ exp (396/100*L) := by
    rw [sqrt_le_iff]
    refine ⟨(exp_pos _).le,?_⟩
    rw [sq,← exp_add,show 396/100*L+396/100*L=792/100*L by ring]
    exact hI
  have he : 504 ≤ exp (3/200*L) := by linarith [add_one_le_exp (3/200*L)]
  have h1 := mul_le_mul he hh (sqrt_nonneg _) (exp_pos _).le
  rw [← exp_add,show 3/200*L+396/100*L = -L/200+398/100*L by ring,exp_add] at h1
  linarith only [h1,mul_le_mul_of_nonneg_left h (exp_pos (-L/200)).le]

def space (L : ℝ) := box (side L) (side L)

theorem side_unbounded : Tendsto side atTop atTop := by
  exact tendsto_nat_floor_atTop.comp
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 398/100)))

theorem height {L : ℝ} (hL : 100000 ≤ L) {a : R} (h : a ∈ space L) {z : R}
    (hz : |z.re| ≤ (side L:ℤ)) (hi : |z.im| < (side L:ℤ)) :
    1 < (prin (z-a)).absNorm ∧
      ((prin (z-a)).absNorm:ℝ) ≤ exp (798/100*L) := by
  obtain ⟨_,h1,h2⟩ := side_height (by linarith : 1024 ≤ L)
  change a ∈ box _ _ at h
  rw [mem_box] at h
  rw [abs_le] at hz
  rw [abs_lt] at hi
  have hn : (2:ℤ) ≤ side L := by
    have he : (2:ℝ) ≤ side L := by linarith [add_one_le_exp (398/100*L)]
    exact_mod_cast he
  have hb : |(z-a).re| ≤ 3 * (side L:ℤ) ∧ |(z-a).im| ≤ 3 * (side L:ℤ) := by
    change |z.re-a.re| ≤ _ ∧ |z.im-a.im| ≤ _
    rw [abs_le,abs_le]
    omega
  have b1 : |((z-a).re:ℝ)| ≤ 3 * (side L:ℝ) := by exact_mod_cast hb.1
  have b2 : |((z-a).im:ℝ)| ≤ 3 * (side L:ℝ) := by exact_mod_cast hb.2
  constructor
  · have hne : (z-a).im ≤ -1 := by change z.im-a.im ≤ _;omega
    have h3 : (1:ℤ) < (prin (z-a)).absNorm := by
      rw [norm_prin]
      nlinarith [sq_nonneg (z-a).re]
    exact_mod_cast h3
  rw [norm_cast]
  have he : 243 ≤ exp (2/100*L) := by linarith [add_one_le_exp (2/100*L)]
  have h3 := mul_le_mul he (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2)
    (sq_nonneg _) (exp_pos _).le
  rw [sq (exp _),← exp_add,← exp_add,show 2/100*L+(398/100*L+398/100*L) = 798/100*L by ring] at h3
  have h4 := pow_le_pow_left₀ (abs_nonneg _) b1 2
  have h5 := pow_le_pow_left₀ (abs_nonneg _) b2 2
  rw [sq_abs] at h4 h5
  linarith only [h3,h4,h5]

end Disc104
end
