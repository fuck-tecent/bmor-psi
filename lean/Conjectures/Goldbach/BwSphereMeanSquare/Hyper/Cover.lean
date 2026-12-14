import Mathlib
import Conjectures.Goldbach.BwSphereMeanSquare.Hyper.Digits

namespace SpHG
open Finset
open scoped Classical
noncomputable section

def letters (D : ℕ) : Finset ℤ := Icc (-(D : ℤ)) D

lemma letters_card (D : ℕ) : ((letters D).card : ℝ) = 2 * (D : ℝ) + 1 := by
  have h : (letters D).card = 2 * D + 1 := by
    rw [letters, Int.card_Icc]
    omega
  exact_mod_cast h

def words (D n : ℕ) (v : ℝ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset (fun _ : Fin n => letters D)).filter fun w =>
    ((univ.filter (fun i => w i ≠ 0)).card : ℝ) ≤ (D : ℝ) * n * v

private def wt (v : ℝ) (z : ℤ) : ℝ := if z ≠ 0 then v / 2 else 1

private lemma wt_nonneg {v : ℝ} (hv : 0 < v) (z : ℤ) : 0 ≤ wt v z := by
  unfold wt
  split <;> positivity

private lemma wt_sum (D : ℕ) (v : ℝ) (hv : 0 < v) :
    ∑ z ∈ letters D, wt v z ≤ Real.exp (((D : ℝ) + 1) * v) := by
  have h0 : (0 : ℤ) ∈ letters D := mem_Icc.mpr ⟨by omega, by omega⟩
  calc
    _ ≤ ∑ z ∈ letters D, ((if z = 0 then 1 else 0) + v/2) := by
      refine sum_le_sum fun z _ => ?_
      by_cases hz : z = 0
      · simp [wt, hz];exact half_pos hv |>.le
      · simp [wt, hz]
    _ = 1 + (2 * (D : ℝ) + 1) * (v/2) := by
      rw [sum_add_distrib, sum_ite_eq', ite_eq_left h0, sum_const,
        nsmul_eq_mul, letters_card]
    _ ≤ ((D : ℝ) + 1) * v + 1 := by linarith
    _ ≤ _ := Real.add_one_le_exp _

private lemma wt_total (D n : ℕ) (v : ℝ) (hv : 0 < v) :
    (∑ w ∈ words D n v, ∏ i, wt v (w i)) ≤ Real.exp ((n : ℝ) * (((D : ℝ) + 1)*v)) := by
  let S := Fintype.piFinset (fun _ : Fin n => letters D)
  have hs : words D n v ⊆ S := filter_subset _ _
  calc
    _ ≤ ∑ w ∈ S, ∏ i, wt v (w i) :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => prod_nonneg fun _ _ => wt_nonneg hv _
    _ = (∑ z ∈ letters D, wt v z)^n := (Finset.sum_pow' (letters D) (wt v) n).symm
    _ ≤ _ := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (sum_nonneg fun _ _ => wt_nonneg hv _) (wt_sum D v hv) _

private lemma wt_lower (D n : ℕ) (v : ℝ) (hv : 0 < v) (hl : 0 ≤ Real.log (2/v))
    (w : Fin n → ℤ) (hw : w ∈ words D n v) :
    Real.exp (-((D : ℝ) * n * v * Real.log (2 / v))) ≤ ∏ i, wt v (w i) := by
  have he : Real.exp (-Real.log (2 / v)) = v/2 := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  unfold wt
  rw [← prod_filter, prod_const, ← he, ← Real.exp_nat_mul, Real.exp_le_exp, mul_neg,
    neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right (mem_filter.mp hw).2 hl

theorem words_card (D n : ℕ) (v : ℝ) (hv : 0 < v) (hv' : v < 1/2) :
    ((words D n v).card : ℝ) ≤ Real.exp (6*((D : ℝ)+1)*n*v*Real.log (2/v)) := by
  have hlog : 1 ≤ 2 * Real.log (2/v) := by
    have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    have h3 : Real.log 2 ≤ Real.log (2/v) :=
      Real.log_le_log (by norm_num) ((le_div_iff₀ hv).mpr (by linarith))
    linarith
  have hl : 0 ≤ Real.log (2/v) := by linarith
  let A := (D : ℝ) * n * v * Real.log (2/v)
  let B := (n : ℝ) * (((D : ℝ) + 1)*v)
  have ht : ((words D n v).card : ℝ) * Real.exp (-A) ≤ Real.exp B := by
    calc
      _ = ∑ _w ∈ words D n v, Real.exp (-A) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ words D n v, ∏ i, wt v (w i) := sum_le_sum (wt_lower D n v hv hl)
      _ ≤ _ := wt_total D n v hv
  rw [Real.exp_neg, ← div_eq_mul_inv] at ht
  refine ((div_le_iff₀ (Real.exp_pos A)).mp ht).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  unfold B A
  have h1 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ ((D : ℝ)+1)*n*v by positivity)
  have h2 := mul_nonneg (show 0 ≤ (3*(D : ℝ)+4)*n*v by positivity) hl
  nlinarith only [h1,h2]

end
end SpHG

namespace SpHG

open Finset MeasureTheory

private lemma fiber_volume (s : Set ℝ) (R : ℝ) (hR : 0 < R)
    (hd : ∀ x ∈ s, ∀ y ∈ s, |x-y| ≤ R) : volume.real s ≤ 2*R := by
  rcases s.eq_empty_or_nonempty with h | ⟨y,hy⟩
  · rw [h, measureReal_empty]
    positivity
  have hs : s ⊆ Set.Icc (y-R) (y+R) := by
    intro x hx
    obtain ⟨hl,hu⟩ := abs_le.mp (hd x hx y hy)
    exact ⟨by linarith, by linarith⟩
  have hf : volume (Set.Icc (y-R) (y+R)) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  refine (measureReal_mono hs hf).trans_eq ?_
  rw [Real.volume_real_Icc_of_le (by linarith)]
  ring

theorem entropy (D n : ℕ) (Ω : Set ℝ) (code : ℝ → ℤ × (Fin n → ℤ))
    (v R : ℝ) (hv : 0 < v) (hv' : v < 1/2) (hR : 0 < R)
    (hcode : ∀ x ∈ Ω, |(code x).1| ≤ (D : ℤ) ∧ (∀ j, |(code x).2 j| ≤ (D : ℤ)) ∧
      ((univ.filter (fun j => (code x).2 j ≠ 0)).card : ℝ) ≤ (D : ℝ)*n*v)
    (hdiam : ∀ x ∈ Ω, ∀ y ∈ Ω, code x = code y → |x-y| ≤ R) :
    volume.real Ω ≤ 2*(2*(D : ℝ)+1)*R*Real.exp (6*((D : ℝ)+1)*n*v*Real.log (2/v)) := by
  let S := letters D ×ˢ words D n v
  let F := fun c : ℤ × (Fin n → ℤ) => {x | x ∈ Ω ∧ code x = c}
  have hmem (x : ℝ) (hx : x ∈ Ω) : code x ∈ S := by
    obtain ⟨h0,h1,h2⟩ := hcode x hx
    exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp h0),
      mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun j => mem_Icc.mpr (abs_le.mp (h1 j))),h2⟩⟩
  have he : Ω = ⋃ c ∈ S, F c := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      exact ⟨code x, hmem x hx, hx, rfl⟩
    · rintro ⟨c,_,hc⟩
      exact hc.1
  have hvol (c) : volume.real (F c) ≤ 2*R := by
    apply fiber_volume _ _ hR
    intro x hx y hy
    exact hdiam x hx.1 y hy.1 (hx.2.trans hy.2.symm)
  calc
    volume.real Ω = volume.real (⋃ c ∈ S, F c) := congrArg volume.real he
    _ ≤ ∑ c ∈ S, volume.real (F c) := measureReal_biUnion_finset_le S F
    _ ≤ ∑ _c ∈ S, 2*R := sum_le_sum fun c _ => hvol c
    _ = 2*(2*(D : ℝ)+1)*R*((words D n v).card : ℝ) := by
      unfold S
      rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, letters_card]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (words_card D n v hv hv') (by positivity)

end SpHG

namespace SpHG
open Finset
open scoped RealInnerProductSpace

theorem variance (n : ℕ) (hn : 1 ≤ n) (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (v : ℝ) (hv : 1-v < ‖center n z‖) :
    ∑ j ∈ Icc 1 n, ‖z j - center n z‖^2 ≤ 2*(n:ℝ)*v := by
  have hs : ∑ j ∈ Icc 1 n, z j = (n : ℝ) • center n z := by
    have h0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, center, ← mul_assoc,
      mul_inv_cancel₀ h0, one_mul]
  have ht : 1 - ‖center n z‖^2 ≤ 2*v := by
    nlinarith [sq_nonneg (‖center n z‖ - 1)]
  calc
    _ = (n : ℝ) * (1 - ‖center n z‖^2) := by
      simp only [norm_sub_sq_real, hz, sum_add_distrib, sum_sub_distrib, sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← sum_inner, Nat.card_Icc, Nat.add_sub_cancel]
      rw [hs, real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    _ ≤ (n : ℝ) * (2*v) := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
    _ = _ := by ring

end SpHG

namespace SpHG
open Finset SpBW
open scoped Classical
noncomputable section

lemma sparse (b n : ℕ) (u : ℕ → ℤ) (hb : 2 ≤ b) (hn : 1 ≤ n)
    (hu : ∀ j ∈ Icc 1 n, 1 ≤ (u j).natAbs ∧ (u j).natAbs ≤ b-1)
    (x v : ℝ) (hv : 1-v < ‖center n (phases b u x)‖) :
    ((univ.filter (fun j => (enc b n u x).2 j ≠ 0)).card : ℝ) ≤ (space b:ℝ)*n*v := by
  let I := univ.filter (fun j => (enc b n u x).2 j ≠ 0)
  let z := phases b u x
  let w := center n z
  let f := fun j => ‖z j - w‖^2
  let r := (radix b:ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hg (i : Fin n) (hi : i ∈ I) : 1 ≤ i.val ∧ i.val+2 ≤ n := by
    by_contra h
    exact (mem_filter.mp hi).2 (by simp [enc,h])
  have hsum (d : ℕ) (hd : d ≤ 2) : ∑ i ∈ I, f (i.val+d) ≤ 2*(n:ℝ)*v := by
    let g := fun i : Fin n => i.val+d
    have hi : Set.InjOn g I := fun i _ j _ h => Fin.ext (Nat.add_right_cancel h)
    have hs : I.image g ⊆ Icc 1 n := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      have := hg i hi
      rw [mem_Icc];unfold g;omega
    apply le_trans _ (variance n hn z (fun i => e_norm _) v hv)
    change (∑ i ∈ I, f (g i)) ≤ ∑ j ∈ Icc 1 n, f j
    rw [← sum_image hi]
    exact sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => sq_nonneg _)
  have hx (i : Fin n) (hi : i ∈ I) :
      (1:ℝ) ≤ 8*r^2*(f (i.val+2)+f (i.val+1)+f i.val) := by
    have hh : (1:ℤ) ≤ |(enc b n u x).2 i| := by
      have hh := abs_pos.mpr (mem_filter.mp hi).2
      omega
    refine tax hr ?_
    exact calc
      (1:ℝ) ≤ |((enc b n u x).2 i:ℝ)| := by exact_mod_cast hh
      _ ≤ _ := (error_pair hb hu x i (hg i hi)).trans
        (mul_le_mul_of_nonneg_left (add_le_add (err_one b u (i.val+1) x w)
          (err_one b u i.val x w)) hr)
  have ht := sum_le_sum hx
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum,sum_add_distrib,sum_add_distrib] at ht
  refine ht.trans ?_
  have ha := add_le_add (add_le_add (hsum 2 le_rfl) (hsum 1 (by decide))) (hsum 0 (by decide))
  refine (mul_le_mul_of_nonneg_left ha (show 0 ≤ 8*r^2 by positivity)).trans ?_
  unfold space r
  push_cast;exact le_of_eq (by ring)

open MeasureTheory

theorem volume_bound (b n : ℕ) (u : ℕ → ℤ) (hb : 2 ≤ b) (hn : 1 ≤ n)
    (hu : ∀ j ∈ Icc 1 n, 1 ≤ (u j).natAbs ∧ (u j).natAbs ≤ b-1)
    (v : ℝ) (hv : 0 < v) (hv' : v < 1/2) :
    volume.real {x : ℝ | x ∈ Set.Icc (0:ℝ) 1 ∧ 1-v < ‖center n (phases b u x)‖} ≤
      (2*(2*(space b:ℝ)+1)*b) * (b:ℝ)^(-(n:ℤ)) *
      Real.exp (6*((space b:ℝ)+1)*n*v*Real.log (2/v)) := by
  rw [mul_assoc (2*(2*(space b:ℝ)+1))]
  refine entropy (space b) n _ (enc b n u) v _ hv hv' (by positivity) ?_ ?_
  · intro x hx
    exact ⟨initial hb hu hx.1,symbol_size hb hu x,sparse b n u hb hn hu x v hx.2⟩
  · intro x hx y hy hxy
    exact diameter b n u hb hn hu x y hx.1 hy.1 hxy

end
end SpHG
