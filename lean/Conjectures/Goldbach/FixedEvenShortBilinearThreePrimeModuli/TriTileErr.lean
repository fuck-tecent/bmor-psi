import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriTileDefs
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOneBase
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriRectBound

/- TriTileCard -/
section

/-! Upper bound for the number of active multiplicative cells. -/

namespace Tri
open Finset Filter Real
open scoped Classical

private theorem log_two_mul_le : ∀ᶠ x : ℕ in atTop, log (2 * (x : ℝ)) ≤ L x := by
  have hlo := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.000001)).bound
      (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hlo, eventually_ge_atTop 2] with x hx hx₂
  have hxp : 0 < (x : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2x : 2 * (x : ℝ) ≤ (x : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx₂
    nlinarith
  have hlog2 : log (2 * (x : ℝ)) ≤ 2 * log (x : ℝ) := by
    calc log (2 * (x : ℝ))
      _ ≤ log ((x : ℝ) ^ 2) := log_le_log (by positivity) h2x
      _ = 2 * log (x : ℝ) := by rw [log_pow]; norm_num
  rw [Real.norm_of_nonneg (log_natCast_nonneg x),
    Real.norm_of_nonneg (rpow_nonneg hxp.le _)] at hx
  change log (x : ℝ) ≤ 1 / 2 * L x at hx
  linarith

private theorem label_le_floor {x p : ℕ} (hL : 0 ≤ L x)
    (hlog : log (2 * (x : ℝ)) ≤ L x) (hp₀ : 0 < p) (hp : p ≤ 2 * x) :
    label x p ≤ ⌊(L x) ^ 101⌋₊ := by
  apply Nat.floor_mono
  have hlogp : log (p : ℝ) ≤ L x :=
    (log_le_log (Nat.cast_pos.mpr hp₀) (by exact_mod_cast hp)).trans hlog
  calc (L x) ^ 100 * log (p : ℝ)
    _ ≤ (L x) ^ 100 * L x := mul_le_mul_of_nonneg_left hlogp (pow_nonneg hL 100)
    _ = (L x) ^ 101 := by ring

private theorem tile_tag_mem {x k : ℕ} {a b r u : Fin k → ℕ}
    (hL : 0 ≤ L x) (hlog : log (2 * (x : ℝ)) ≤ L x)
    (hu : u ∈ tile x a b r) (hv : val u ≤ 2 * x) :
    r ∈ Fintype.piFinset (fun _ : Fin k => Icc 0 ⌊(L x) ^ 101⌋₊) := by
  obtain ⟨hut, htag⟩ := mem_filter.mp hu
  have hprime : ∀ c : Fin k, (u c).Prime := fun c =>
    (mem_filter.mp (mem_filter.mp (Fintype.mem_piFinset.mp hut c)).1).2
  have hvpos : 0 < val u := Finset.prod_pos fun c _ => (hprime c).pos
  rw [← htag]
  refine Fintype.mem_piFinset.mpr fun c => mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
  exact label_le_floor hL hlog (hprime c).pos
    ((Nat.le_of_dvd hvpos (dvd_prod_of_mem u (mem_univ c))).trans hv)

private theorem side_card_le {x : ℕ} (hL : 2 ≤ L x) :
    ((Icc 0 ⌊(L x) ^ 101⌋₊).card : ℝ) ≤ (L x) ^ 102 := by
  have hL0 : 0 ≤ L x := by linarith
  have h1 : (1 : ℝ) ≤ (L x) ^ 101 := one_le_pow₀ (by linarith)
  rw [Nat.card_Icc, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
  have hf : (⌊(L x) ^ 101⌋₊ : ℝ) ≤ (L x) ^ 101 := Nat.floor_le (pow_nonneg hL0 101)
  calc (⌊(L x) ^ 101⌋₊ : ℝ) + 1
    _ ≤ (L x) ^ 101 + (L x) ^ 101 := add_le_add hf h1
    _ = 2 * (L x) ^ 101 := by ring
    _ ≤ L x * (L x) ^ 101 := mul_le_mul_of_nonneg_right hL (pow_nonneg hL0 101)
    _ = (L x) ^ 102 := by ring

theorem cells_card : ∀ᶠ x : ℕ in atTop,
    ∀ {D Q U y i j : ℕ} {a b : Fin i → ℕ} {c d : Fin j → ℕ},
    Scale x D Q U → Window x y → i+j ≤ 7 →
    ((cells x y U a b c d).card:ℝ) ≤ (L x)^730 := by
  filter_upwards [l_big 2, log_two_mul_le] with x hL hlog
  intro D Q U y i j a b c d _ hw hij
  have hL0 : 0 ≤ L x := by linarith
  let S := Icc 0 ⌊(L x) ^ 101⌋₊
  let B₁ : Finset (Fin i → ℕ) := Fintype.piFinset (fun _ => S)
  let B₂ : Finset (Fin j → ℕ) := Fintype.piFinset (fun _ => S)
  have hsub : cells x y U a b c d ⊆ B₁ ×ˢ B₂ := by
    intro z hz
    obtain ⟨_, u, hu, v, hv, _, hm, _, hmn⟩ := mem_filter.mp hz
    obtain ⟨hm₁, hm₂⟩ := mem_Icc.mp hm
    have hn₂ : val u ≤ 2 * x := by
      have hnu : val u ≤ val v * val u := Nat.le_mul_of_pos_left _ hm₁
      have hhi := hw.hi
      omega
    exact mem_product.mpr ⟨tile_tag_mem hL0 hlog hu hn₂, tile_tag_mem hL0 hlog hv hm₂⟩
  have hB : (B₁ ×ˢ B₂).card = S.card ^ (i + j) := by
    simp [B₁, B₂, card_product, Fintype.card_piFinset, pow_add]
  calc ((cells x y U a b c d).card : ℝ)
    _ ≤ ((B₁ ×ˢ B₂).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ = (S.card : ℝ) ^ (i + j) := by rw [hB, Nat.cast_pow]
    _ ≤ ((L x) ^ 102) ^ (i + j) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (side_card_le hL) (i + j)
    _ = (L x) ^ (102 * (i + j)) := (pow_mul (L x) 102 (i + j)).symm
    _ ≤ (L x) ^ 730 := pow_le_pow_right₀ (by linarith) (by omega)

end Tri

end

/- TriTileSum -/
section

/-! Counting pairs of prime tuples by their two products. Membership in
the main region or in the boundary strip provides the support restriction. -/

namespace Tri
open Finset
open scoped Classical

private theorem sum_by_val {R : Type*} [Semiring R] {i : ℕ}
    (P : Finset (Fin i → ℕ)) (S : Finset ℕ) (f : ℕ → R)
    (hs : ∀ n, f n ≠ 0 → n ∈ S) :
    (∑ u ∈ P, f (val u)) = ∑ n ∈ S, ((P.filter (fun u => val u = n)).card:R) * f n := by
  calc
    _ = ∑ u ∈ P, ∑ n ∈ S, if val u = n then f n else 0 := by
      refine sum_congr rfl fun u _ => ?_
      rw [sum_ite_eq]
      split
      · rfl
      · by_contra hn
        exact ‹val u ∉ S› (hs _ hn)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]

private theorem sum_tuples {R : Type*} [Semiring R] {x i j : ℕ}
    (a b : Fin i → ℕ) (c d : Fin j → ℕ)
    (S T : Finset ℕ) (f : ℕ → ℕ → R)
    (hs : ∀ n m, f n m ≠ 0 → n ∈ S ∧ m ∈ T) :
    (∑ u ∈ tuples x a b, ∑ v ∈ tuples x c d, f (val u) (val v)) =
    ∑ n ∈ S, ∑ m ∈ T, (((tuples x a b).filter (fun u => val u = n)).card:R) *
      (((tuples x c d).filter (fun v => val v = m)).card:R) * f n m := by
  rw [sum_by_val _ S (fun n => ∑ v ∈ tuples x c d, f n (val v))]
  · refine sum_congr rfl fun n _ => ?_
    rw [sum_by_val _ T (f n) (fun m hm => (hs n m hm).2),mul_sum]
    exact sum_congr rfl fun m _ => (mul_assoc _ _ _).symm
  · intro n hn
    obtain ⟨v,_,hv⟩ := exists_ne_zero_of_sum_ne_zero hn
    exact (hs n _ hv).1

theorem region_tuples (x y U q : ℕ) {i j : ℕ} (a b : Fin i → ℕ) (c d : Fin j → ℕ) :
    region x y U (coeff x i a b) (coeff x j c d) (delta x q) =
      ∑ u ∈ tuples x a b, ∑ v ∈ tuples x c d,
        if inside x y U (val u) (val v) then delta x q (val u) (val v) else 0 := by
  rw [sum_tuples a b c d (Ico U (2*U)) (Icc 1 (2*x))
    (fun n m => if inside x y U n m then delta x q n m else 0)]
  · unfold region
    refine sum_congr rfl fun n hn => sum_congr rfl fun m hm => ?_
    simp only [inside,hn,hm,true_and,coeff,Complex.ofReal_natCast,mul_ite,mul_zero]
  · intro n m h
    by_cases hm : inside x y U n m
    · exact ⟨hm.1,hm.2.1⟩
    · exact (h (ite_eq_right hm)).elim

theorem edge_tuples (x y U q : ℕ) {i j : ℕ} (a b : Fin i → ℕ) (c d : Fin j → ℕ) :
    (∑ u ∈ tuples x a b, ∑ v ∈ tuples x c d,
      if edge x y U (val u) (val v) then ‖delta x q (val u) (val v)‖ else 0) =
    ∑ n ∈ Icc 1 (2*x), ∑ m ∈ Icc 1 (2*x),
      if edge x y U n m then coeff x i a b n * coeff x j c d m * ‖delta x q n m‖ else 0 := by
  rw [sum_tuples a b c d (Icc 1 (2*x)) (Icc 1 (2*x))
    (fun n m => if edge x y U n m then ‖delta x q n m‖ else 0)]
  · simp only [coeff,mul_ite,mul_zero]
  · intro n m h
    by_cases hm : edge x y U n m
    · exact ⟨hm.1,hm.2.1⟩
    · exact (h (ite_eq_right hm)).elim

end Tri

end

/- TriTileCloseProduct -/
section

/-! Bounds for the logarithmic width of a tile and for the resulting error. -/
namespace Tri.TileClose
open Finset Real

variable {x k : ℕ} {a b r u v : Fin k → ℕ}

theorem gap (hl : 0 < L x) (hu : u ∈ tile x a b r) (hv : v ∈ tile x a b r) :
    log (val u) - log (val v) ≤ (k:ℝ) * (1 / L x ^ 100) := by
  unfold val
  rw [Nat.cast_prod, Nat.cast_prod, Real.log_prod (fun i _ =>
    (Nat.cast_pos.mpr (tile_prime hu i).pos).ne'), Real.log_prod (fun i _ =>
    (Nat.cast_pos.mpr (tile_prime hv i).pos).ne'), ← sum_sub_distrib]
  have he : tag x u = tag x v := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
  simpa only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] using
    (sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ =>
      label_gap (p := u i) (t := v i) hl (congrFun he i)))

private theorem close_aux {n m c A T : ℝ} (hn : 0 < n) (hm : 0 < m)
    (hma : m ≤ 2*A) (hc : c ≤ 1 / (4*T)) (ht : 2 ≤ T)
    (h : log n - log m ≤ c) (h' : log m - log n ≤ c) :
    |n - m| ≤ A / T := by
  have ht' : 0 < T := by linarith
  have t2 : c ≤ 1/2 := hc.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hn' := (defect hn hm h).trans (mul_le_mul_of_nonneg_right t2 hn.le)
  have cn : c * n ≤ A / T := by
    refine (mul_le_mul_of_nonneg_right hc hn.le).trans ?_
    field_simp
    linarith
  have cm : c * m ≤ A / T := by
    refine (mul_le_mul_of_nonneg_right hc hm.le).trans ?_
    field_simp
    linarith
  exact abs_sub_le_iff.mpr ⟨(defect hn hm h).trans cn, (defect hm hn h').trans cm⟩

set_option maxRecDepth 3000 in
theorem close {n m A : ℝ} (hl : 28 ≤ L x) (hn : 0 < n) (hm : 0 < m)
    (hma : m ≤ 2*A) (h : log n - log m ≤ 7 * (1 / L x ^ 100))
    (h' : log m - log n ≤ 7 * (1 / L x ^ 100)) :
    |n - m| ≤ A / L x ^ 80 := by
  have hL : 1 ≤ L x := by linarith
  have ht : 2 ≤ L x ^ 80 := (by linarith : 2 ≤ L x).trans (le_self_pow₀ hL (by decide))
  refine close_aux hn hm hma ?_ ht h h'
  have hp : 28 ≤ L x ^ 20 := hl.trans (le_self_pow₀ hL (by decide))
  rw [show (100:ℕ) = 80 + 20 from rfl, pow_add]
  have h80 : 0 < L x ^ 80 := by linarith only [ht]
  have h20 : 0 < L x ^ 20 := by linarith only [hp]
  field_simp
  linarith

end Tri.TileClose

end

/- TriTileClose -/
section

/-! Crossing one of the four faces of the active region places the
corresponding integer pair in its boundary strip. -/
namespace Tri
open Finset Filter Real

private theorem edge_of_close {x y U n m n' m' : ℕ}
    (hu : 0 < U) (hw : Window x y) (ht : 2 ≤ L x ^ 80) (hn : 0 < n) (hm : 0 < m)
    (ha : inside x y U n' m') (hno : ¬ inside x y U n m)
    (h1 : |(n:ℝ) - n'| ≤ U / (L x)^80)
    (h2 : |(m:ℝ)*n - (m':ℝ)*n'| ≤ x / (L x)^80) :
    edge x y U n m := by
  obtain ⟨hI, _, hxl, hyl⟩ := ha
  obtain ⟨hl,hr⟩ := mem_Ico.mp hI
  have hU : 0 < (U:ℝ) := by exact_mod_cast hu
  have hl' : (U:ℝ) ≤ n' := by exact_mod_cast hl
  have hr' : (n':ℝ) < 2*U := by exact_mod_cast hr
  have hx' : (x:ℝ) ≤ (m':ℝ)*n' := by exact_mod_cast hxl
  have hy' : (m':ℝ)*n' < y := by exact_mod_cast hyl
  have hw' : 2*(y:ℝ) ≤ 3*x := by exact_mod_cast hw.hi
  have hU2 := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) U) (by norm_num : (0:ℝ)<2) ht
  have hx2 := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) x) (by norm_num : (0:ℝ)<2) ht
  obtain ⟨e₁,e₂⟩ := abs_le.mp h1
  obtain ⟨e₃,e₄⟩ := abs_le.mp h2
  have hn0 : (U:ℝ)/2 ≤ n := by linarith only [e₁,hl',hU2]
  have hn1 : (n:ℝ) ≤ 3*U := by linarith only [e₂,hr',hU2,hU]
  have hmn : (m:ℝ)*n ≤ 2*x := by linarith only [hy',hw',e₄,hx2]
  have hx : m*n ≤ 2*x := by exact_mod_cast hmn
  have hnI := mem_Icc.mpr (And.intro hn ((Nat.le_mul_of_pos_left n hm).trans hx))
  have hmI := mem_Icc.mpr (And.intro hm ((Nat.le_mul_of_pos_right m hn).trans hx))
  refine ⟨hnI,hmI,hn0,hn1,?_,?_⟩
  · rw [M, ← mul_div_assoc, le_div_iff₀ hU]
    linarith only [hmn,mul_le_mul_of_nonneg_left hn0 (Nat.cast_nonneg (α:=ℝ) m)]
  · by_cases hlow : U ≤ n
    · by_cases hhigh : n < 2*U
      · by_cases hxlow : x ≤ m*n
        · have why : y ≤ m*n := not_lt.mp fun e =>
            hno ⟨mem_Ico.mpr ⟨hlow,hhigh⟩,hmI,hxlow,e⟩
          have wy : (y:ℝ) ≤ (m:ℝ)*n := by exact_mod_cast why
          right; right; right
          rw [abs_of_nonneg (sub_nonneg.mpr wy)]
          linarith only [hy',e₄]
        · have wx : (m:ℝ)*n < x := by exact_mod_cast lt_of_not_ge hxlow
          right; right; left
          rw [abs_of_nonpos (sub_nonpos.mpr wx.le)]
          linarith only [hx',e₃]
      · have hv : 2*(U:ℝ) ≤ n := by exact_mod_cast le_of_not_gt hhigh
        right; left
        rw [abs_of_nonneg (sub_nonneg.mpr hv)]
        linarith only [hr',e₂]
    · have hv : (n:ℝ) < U := by exact_mod_cast lt_of_not_ge hlow
      left
      rw [abs_of_nonpos (sub_nonpos.mpr hv.le)]
      linarith only [hl',e₁]

private theorem gap_two {x i j : ℕ} {a b r u u' : Fin i → ℕ} {c d s v v' : Fin j → ℕ}
    (hl : 0 < L x) (hk : i+j ≤ 7)
    (hu : u ∈ tile x a b r) (hu' : u' ∈ tile x a b r)
    (hv : v ∈ tile x c d s) (hv' : v' ∈ tile x c d s) :
    log ((val v : ℝ) * val u) - log ((val v' : ℝ) * val u') ≤ 7 * (1 / L x ^ 100) := by
  have hji : (j:ℝ) + i ≤ 7 := by exact_mod_cast (by omega : j + i ≤ 7)
  have h1 := mul_le_mul_of_nonneg_right hji
    (div_nonneg zero_le_one (pow_nonneg hl.le 100))
  rw [Real.log_mul (Nat.cast_pos.mpr (tile_val_pos hv)).ne' (Nat.cast_pos.mpr (tile_val_pos hu)).ne',
    Real.log_mul (Nat.cast_pos.mpr (tile_val_pos hv')).ne' (Nat.cast_pos.mpr (tile_val_pos hu')).ne', add_sub_add_comm]
  rw [add_mul] at h1
  exact (add_le_add (TileClose.gap hl hv hv') (TileClose.gap hl hu hu')).trans h1

theorem active_edge : ∀ᶠ x : ℕ in atTop, ∀ {D Q U y i j : ℕ} {a b : Fin i → ℕ}
    {c d : Fin j → ℕ} {r : Fin i → ℕ} {s : Fin j → ℕ} {u : Fin i → ℕ} {v : Fin j → ℕ},
    Scale x D Q U → Window x y → i+j ≤ 7 → active x y U a b c d r s →
    u ∈ tile x a b r → v ∈ tile x c d s → ¬ inside x y U (val u) (val v) →
    edge x y U (val u) (val v) := by
  filter_upwards [l_big 28] with x hl
  intro D Q U y i j a b c d r s u v hs hw hk ha hu hv hno
  obtain ⟨u', hu', v', hv', hI⟩ := ha
  have hL : 0 < L x := by linarith
  have ht : 2 ≤ L x ^ 80 :=
    (by linarith : 2 ≤ L x).trans (le_self_pow₀ (by linarith) (by decide))
  have hn : 0 < (val u:ℝ) := Nat.cast_pos.mpr (tile_val_pos hu)
  have hn' : 0 < (val u':ℝ) := Nat.cast_pos.mpr (tile_val_pos hu')
  have hm : 0 < (val v:ℝ) := Nat.cast_pos.mpr (tile_val_pos hv)
  have hm' : 0 < (val v':ℝ) := Nat.cast_pos.mpr (tile_val_pos hv')
  refine edge_of_close hs.hu hw ht (tile_val_pos hu) (tile_val_pos hv) hI hno ?_ ?_
  · have hi : (i:ℝ) ≤ 7 := by exact_mod_cast (by omega : i ≤ 7)
    have hi' := mul_le_mul_of_nonneg_right hi
      (div_nonneg zero_le_one (pow_nonneg hL.le 100))
    refine TileClose.close hl hn hn' ?_ ((TileClose.gap hL hu hu').trans hi')
      ((TileClose.gap hL hu' hu).trans hi')
    exact_mod_cast (mem_Ico.mp hI.1).2.le
  · refine TileClose.close hl (mul_pos hm hn) (mul_pos hm' hn') ?_
      (gap_two hL hk hu hu' hv hv') (gap_two hL hk hu' hu hv' hv)
    have hlt := hI.2.2.2
    have hy := hw.hi
    exact_mod_cast (show val v' * val u' ≤ 2*x by omega)

end Tri

end

/- TriTileErr -/
section

/-! Regroup prime tuples by their labels. The enlarged region agrees with
the original region on all of its points, and any new tuple belongs to
the boundary layer. -/

namespace Tri
open Finset Filter
open scoped Classical
noncomputable section

variable {x y U q i j : ℕ} {a b : Fin i → ℕ} {c d : Fin j → ℕ}

private theorem by_tag (x : ℕ) (a b : Fin i → ℕ) (f : (Fin i → ℕ) → ℂ) :
    (∑ r ∈ (tuples x a b).image (tag x), ∑ u ∈ tile x a b r, f u) =
      ∑ u ∈ tuples x a b, f u :=
  sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem (tag x)) f

private theorem all_rect_tuples (x y U q : ℕ) (a b : Fin i → ℕ) (c d : Fin j → ℕ) :
    allRect x y U q a b c d = ∑ u ∈ tuples x a b, ∑ v ∈ tuples x c d,
      if active x y U a b c d (tag x u) (tag x v) then delta x q (val u) (val v)
      else 0 := by
  rw [allRect, cells, sum_filter, labels, sum_product, ← by_tag x a b]
  refine sum_congr rfl fun r _ => ?_
  conv_rhs =>
    arg 2
    ext u
    rw [← by_tag x c d]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [rect, ite_sum_zero]
  refine sum_congr rfl fun u hu => ?_
  rw [ite_sum_zero]
  refine sum_congr rfl fun v hv => ?_
  rw [(mem_filter.mp hu).2, (mem_filter.mp hv).2]

private theorem tile_difference
    (he : ∀ {r : Fin i → ℕ} {s : Fin j → ℕ} {u : Fin i → ℕ} {v : Fin j → ℕ},
      active x y U a b c d r s → u ∈ tile x a b r → v ∈ tile x c d s →
      ¬ inside x y U (val u) (val v) → edge x y U (val u) (val v))
    (q : ℕ) :
    ‖(∑ u ∈ tuples x a b, ∑ v ∈ tuples x c d,
      if inside x y U (val u) (val v) then delta x q (val u) (val v) else 0) -
      allRect x y U q a b c d‖ ≤
      ∑ u ∈ tuples x a b, ∑ v ∈ tuples x c d,
        if edge x y U (val u) (val v) then ‖delta x q (val u) (val v)‖ else 0 := by
  rw [all_rect_tuples, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun u hu => ?_)
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun v hv => ?_)
  have hut : u ∈ tile x a b (tag x u) := mem_filter.mpr ⟨hu,rfl⟩
  have hvt : v ∈ tile x c d (tag x v) := mem_filter.mpr ⟨hv,rfl⟩
  by_cases hi : inside x y U (val u) (val v)
  · have hact : active x y U a b c d (tag x u) (tag x v) := ⟨u,hut,v,hvt,hi⟩
    rw [ite_eq_left hi, ite_eq_left hact, sub_self, norm_zero]
    split <;> positivity
  rw [ite_eq_right hi]
  by_cases hact : active x y U a b c d (tag x u) (tag x v)
  · rw [ite_eq_left hact, ite_eq_left (he hact hut hvt hi), zero_sub, norm_neg]
  · rw [ite_eq_right hact, sub_self, norm_zero]
    split <;> positivity

private theorem edge_budget
    (ha : SmallCoeffs x (coeff x i a b)) (hc : SmallCoeffs x (coeff x j c d))
    (y U q : ℕ) :
    (∑ n ∈ Icc 1 (2*x), ∑ m ∈ Icc 1 (2*x),
      if edge x y U n m then coeff x i a b n * coeff x j c d m * ‖delta x q n m‖
      else 0) ≤ L x ^ 2 * edgeMass x y U q := by
  rw [edgeMass, mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  by_cases he : edge x y U n m
  · rw [ite_eq_left he, ite_eq_left he, sq]
    exact mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul (ha.bound n hn) (hc.bound m hm) (abs_nonneg _)
          ((abs_nonneg _).trans (ha.bound n hn))))) (norm_nonneg _)
  rw [ite_eq_right he, ite_eq_right he, mul_zero]


theorem tile_error : ∀ᶠ x : ℕ in atTop, ∀ {D Q U y q i j : ℕ}
    {a b : Fin i → ℕ} {c d : Fin j → ℕ}, Scale x D Q U → Window x y → i+j ≤ 7 →
    SmallCoeffs x (coeff x i a b) → SmallCoeffs x (coeff x j c d) →
    ‖region x y U (coeff x i a b) (coeff x j c d) (delta x q) -
      allRect x y U q a b c d‖ ≤ (L x)^2 * edgeMass x y U q := by
  filter_upwards [active_edge] with x he
  intro D Q U y q i j a b c d hs hw hj ha hc
  rw [region_tuples]
  refine (tile_difference (x := x) (y := y) (U := U) (a := a) (b := b) (c := c)
    (d := d) (fun hact hu hv hn => he hs hw hj hact hu hv hn) q).trans ?_
  rw [edge_tuples]
  exact edge_budget ha hc y U q

end
end Tri

end
