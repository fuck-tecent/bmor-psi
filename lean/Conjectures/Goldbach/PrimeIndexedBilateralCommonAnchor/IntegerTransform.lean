import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.ProductOrders
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SliceTransport
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.MellinCell
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SliceEndpoint

open Finset MeasureTheory
namespace BilateralAnchor.Cost
open Mellin

variable {a b c N : ℕ} (hN : 1 ≤ N)

noncomputable def atomLower (N : ℕ) (i : Slots a b c) := sliceEnd N (sliceLo i)
noncomputable def atomUpper (N : ℕ) (i : Slots a b c) := sliceEnd N (sliceWide i)

theorem slot_actual (i : Slots a b c) :
    (Ioc ⌊atomLower N i⌋₊ ⌊atomUpper N i⌋₊).filter Nat.Prime =
      (actualBands N hN).slots a b c i := by
  have hr : ⌊sliceEnd N 2000⌋₊ = N^2 := by
    rw [sliceEnd,show ((2000:ℕ):ℝ) / 1000 = ((2:ℕ):ℝ) by norm_num,
      Real.rpow_natCast,← Nat.cast_pow,Nat.floor_natCast]
  rcases i with i | (i | i)
  · rfl
  · rfl
  · change (Ioc ⌊sliceEnd N 274⌋₊ ⌊sliceEnd N 2000⌋₊).filter Nat.Prime = _
    rw [hr]; rfl

noncomputable def candidates (N : ℕ) (hN : 1 ≤ N) (a b c : ℕ) :=
  Fintype.piFinset ((actualBands N hN).slots a b c)

theorem candidate_prime {p : Slots a b c → ℕ} (hp : p ∈ candidates N hN a b c)
    (i : Slots a b c) : (p i).Prime :=
  ((actualBands N hN).slot_prime (Fintype.mem_piFinset.mp hp i)).1

theorem candidate_bound {p : Slots a b c → ℕ} (hp : p ∈ candidates N hN a b c)
    (i : Slots a b c) : (p i:ℝ) ≤ atomUpper N i := by
  have hi := Fintype.mem_piFinset.mp hp i
  rw [← slot_actual] at hi
  apply (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hi).1).2).trans
  exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem product_collect {R : Type*} [Semiring R] (a b c : ℕ) (S : Finset ℕ) (F : ℕ → R) :
    (∑ p ∈ candidates N hN a b c, if ∏ i, p i ∈ S then F (∏ i, p i) else 0) =
      ∑ n ∈ S, (((actualBands N hN).tuples a b c n).card : R) * F n := by
  have hn (n : ℕ) :
      (((actualBands N hN).tuples a b c n).card : R) * F n =
        ∑ p ∈ candidates N hN a b c, if ∏ i, p i = n then F n else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  simp_rw [hn]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => by rw [sum_ite_eq]

theorem mem_Ioc_real {n : ℕ} {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) :
    (n:ℝ) ∈ Set.Ioc l u ↔ n ∈ Ioc ⌊l⌋₊ ⌊u⌋₊ := by
  rw [Set.mem_Ioc,mem_Ioc,Nat.floor_lt hl,Nat.le_floor_iff hu]

theorem tuples_uniform {n : ℕ} (hn : 1 < n) (hnN : n ≤ N) (hj : a+b+c ≤ 10) :
    ((actualBands N hN).tuples a b c n).card ≤ 10^10 := by
  let d := actualBands N hN
  rcases (d.tuples a b c n).eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [he,card_empty]; omega
  have hp := (mem_Icc.mp (large_factors_bound hN hn hnN (Bands.is_rough hx))).2
  exact (d.tuples_bound a b c n).trans
    ((Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right (by decide) hj))

end BilateralAnchor.Cost

open Finset
namespace BilateralAnchor.Cost
open Mellin

variable {N a b c q K : ℕ} [NeZero K] (hN : 1 ≤ N) (χ : DirichletCharacter ℂ q)

noncomputable def twist (t : ℝ) (n : ℕ) := χ (n : ZMod q) * phase t n

theorem twist_bound (t : ℝ) (n : ℕ) : ‖twist χ t n‖ ≤ 1 := by
  rw [twist,norm_mul,wave_norm,mul_one]
  exact χ.norm_le_one _

theorem twist_prod {p : Slots a b c → ℕ} (hp : p ∈ candidates N hN a b c) (t : ℝ) :
    twist χ t (∏ i, p i) = ∏ i, χ (p i : ZMod q) * phase t (p i) := by
  have hi (i) : (1:ℝ) < p i := by exact_mod_cast (candidate_prime hN hp i).one_lt
  rw [twist,Nat.cast_prod,Nat.cast_prod,map_prod,slice_phase_prod t hi,prod_mul_distrib]

noncomputable def primeSlide (a b c N K : ℕ) [NeZero K] (δ t : ℝ) (w : ℕ) (z : ZMod K) :=
  slide (bundle (fun i : Slots a b c => primeGrid χ K δ t (atomLower N i) (atomUpper N i)))
    (segment K w 0) z

theorem primeSlide_eq (a b c : ℕ) (δ t : ℝ) (w : ℕ) (z : ZMod K) :
    primeSlide χ a b c N K δ t w z =
      ∑ p ∈ candidates N hN a b c,
        segment K w 0 ((∑ i, (bucket δ (p i):ZMod K)) - z) * twist χ t (∏ i, p i) := by
  rw [primeSlide,slide_primeGrid]
  simp only [slot_actual hN]
  exact sum_congr rfl fun p hp => by rw [twist_prod hN χ hp t]

noncomputable def atomFactor (N a b c : ℕ) : ℂ :=
  (Real.log N:ℂ) / ((fac a:ℂ) * fac b * fac c)

theorem atomFactor_norm (N a b c : ℕ) : ‖atomFactor N a b c‖ ≤ Real.log N := by
  have hd : (1:ℝ) ≤ (fac a:ℝ) * fac b * fac c := by
    exact_mod_cast (show 1 ≤ fac a * fac b * fac c by
      simp only [Bands.fac_eq]
      exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos b))
        (Nat.factorial_pos c))
  simp only [atomFactor,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _)]
  exact div_le_self (Real.log_natCast_nonneg _) hd

noncomputable def atomRange (a b c : ℕ) (t : ℝ) (S : Finset ℕ) : ℂ :=
  ∑ n ∈ S, (primeAtom N hN n a b c:ℂ) * twist χ t n

theorem atomRange_eq (a b c : ℕ) (t : ℝ) (S : Finset ℕ) :
    atomRange hN χ a b c t S =
      atomFactor N a b c * (∑ p ∈ candidates N hN a b c,
        if ∏ i, p i ∈ S then twist χ t (∏ i, p i) else 0) := by
  rw [product_collect,mul_sum,atomRange]
  refine sum_congr rfl fun n _ => ?_
  simp only [primeAtom,atomFactor,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast]
  ring

end BilateralAnchor.Cost

open Finset
namespace BilateralAnchor.Cost
open Mellin

variable {N a b c K w : ℕ} [NeZero K] {x δ : ℝ} {z : ZMod K} (hN : 1 ≤ N)

noncomputable def edge (x : ℝ) := Icc ⌊x⌋₊ (⌊x⌋₊+2)

theorem mem_edge {n : ℕ} (hx : 0 ≤ x) (hn : (n:ℝ) ∈ Set.Ioc (x-1) (x+2)) :
    n ∈ edge x := by
  have h₁ := (Set.mem_Ioc.mp hn).1
  have h₂ := (Set.mem_Ioc.mp hn).2
  have h₃ : ⌊x⌋₊ < n+1 := (Nat.floor_lt hx).mpr (by push_cast; linarith)
  have h₄ : n < ⌊x⌋₊+3 := by
    have hr : (n:ℝ) < ((⌊x⌋₊+3:ℕ):ℝ) := by push_cast; linarith [Nat.lt_floor_add_one x]
    exact_mod_cast hr
  exact mem_Icc.mpr (by omega)

theorem edge_bound (hj : a+b+c ≤ 10) (hx : 2 ≤ x) (hu : x+2 ≤ N) :
    (∑ p ∈ candidates N hN a b c, if ∏ i, p i ∈ edge x then (1:ℝ) else 0) ≤ 3*10^10 := by
  rw [product_collect hN a b c (edge x) (fun _ => (1:ℝ))]
  have he : (edge x).card = 3 := by rw [edge,Nat.card_Icc]; omega
  refine (sum_le_card_nsmul _ _ ((10:ℝ)^10) ?_).trans_eq (by rw [he,nsmul_eq_mul]; norm_num)
  intro n hn
  have ht : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hf : ⌊x⌋₊+2 ≤ N := by
    have hs : ((⌊x⌋₊+2:ℕ):ℝ) ≤ N := by push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ x)]
    exact_mod_cast hs
  have hn' := mem_Icc.mp hn
  rw [mul_one]
  exact_mod_cast tuples_uniform hN (n := n) (by omega) (by omega) hj

noncomputable def gridHit (K w : ℕ) [NeZero K] (δ : ℝ) (z : ZMod K)
    (p : Slots a b c → ℕ) := segment K w 0 ((∑ i, (bucket δ (p i):ZMod K)) - z)

theorem grid_disagree (hj : a+b+c ≤ 10) (hd : 0 < δ) (hdN : δ*N ≤ 1/100)
    (hx : 0 < x) (hxN : x ≤ N) (hs : Real.exp (δ*w) ≤ 2)
    (hz : z.val+w ≤ K) (hl : Real.log x ≤ δ*z.val) (hu : δ*z.val < Real.log (x+1))
    (hk : ∑ i : Slots a b c, bucket δ (atomUpper N i) < K)
    {p : Slots a b c → ℕ} (hp : p ∈ candidates N hN a b c) :
    ‖gridHit K w δ z p - (if ∏ i, p i ∈ Ioc ⌊x⌋₊ ⌊x*Real.exp (δ*w)⌋₊ then (1:ℂ) else 0)‖ ≤
      (if ∏ i, p i ∈ edge x then (1:ℝ) else 0) +
      (if ∏ i, p i ∈ edge (x*Real.exp (δ*w)) then (1:ℝ) else 0) := by
  have hv : 0 ≤ x*Real.exp (δ*w) := by positivity
  simp only [← mem_Ioc_real hx.le hv]
  by_cases he : gridHit K w δ z p = (if ((∏ i, p i : ℕ):ℝ) ∈ Set.Ioc x (x*Real.exp (δ*w))
      then (1:ℂ) else 0)
  · rw [he,sub_self,norm_zero]
    split_ifs <;> norm_num
  have hem : (∏ i, p i) ∈ edge x ∨ (∏ i, p i) ∈ edge (x*Real.exp (δ*w)) := by
    have hy (i) : 1 ≤ (p i:ℝ) := by exact_mod_cast (candidate_prime hN hp i).pos
    have hb : ∑ i, bucket δ (p i) < K := lt_of_le_of_lt (sum_le_sum fun i _ =>
      bucket_mono hd (zero_lt_one.trans_le (hy i)) (candidate_bound hN hp i)) hk
    apply Or.imp (mem_edge hx.le) (mem_edge hv)
    rw [Nat.cast_prod] at he ⊢
    exact slice_segment_disagree (y := fun i => (p i:ℝ)) (by rwa [slice_slot_card]) hd hdN
      hx hxN hs hz hl hu hy hb he
  have ht : ‖gridHit K w δ z p - (if ((∏ i, p i : ℕ):ℝ) ∈ Set.Ioc x (x*Real.exp (δ*w))
      then (1:ℂ) else 0)‖ ≤ 1 := by
    unfold gridHit Mellin.segment
    split_ifs <;> simp
  apply ht.trans
  rcases hem with h|h <;> rw [ite_eq_left h] <;> split <;> norm_num

end BilateralAnchor.Cost

open Finset
namespace BilateralAnchor.Cost
open Mellin

variable {N a b c K q w : ℕ} [NeZero K] {x δ : ℝ} {z : ZMod K}
  (hN : 1 ≤ N) (χ : DirichletCharacter ℂ q)

theorem prime_grid_window (hj : a+b+c ≤ 10) (hd : 0 < δ) (hdN : δ*N ≤ 1/100)
    (hx : 2 ≤ x) (hxN : x*Real.exp (δ*w) + 2 ≤ N) (hs : Real.exp (δ*w) ≤ 2)
    (hz : z.val+w ≤ K) (hl : Real.log x ≤ δ*z.val) (hu : δ*z.val < Real.log (x+1))
    (hk : ∑ i : Slots a b c, bucket δ (atomUpper N i) < K) (t : ℝ) :
    ‖atomFactor N a b c * primeSlide χ a b c N K δ t w z -
      atomRange hN χ a b c t (Ioc ⌊x⌋₊ ⌊x*Real.exp (δ*w)⌋₊)‖ ≤
      Real.log N * (6*10^10) := by
  let y := x * Real.exp (δ*w)
  have hx' : 0 < x := by linarith
  have hxy : x ≤ y := le_mul_of_one_le_right hx'.le (Real.one_le_exp_iff.mpr (by positivity))
  have hy : y+2 ≤ N := hxN
  rw [atomRange_eq,← mul_sub,norm_mul,primeSlide_eq hN,← sum_sub_distrib]
  refine mul_le_mul (atomFactor_norm ..) ((norm_sum_le ..).trans ?_) (norm_nonneg _)
    (Real.log_natCast_nonneg _)
  have H := add_le_add (edge_bound hN hj hx (by linarith : x + 2 ≤ N))
    (edge_bound hN hj (hx.trans hxy) hy)
  rw [← sum_add_distrib] at H
  refine (sum_le_sum ?_).trans (H.trans_eq (by ring))
  intro p hp
  have h := grid_disagree hN hj hd hdN hx' (by linarith) hs hz hl hu hk hp
  let A : ℂ := if ∏ i, p i ∈ Ioc ⌊x⌋₊ ⌊y⌋₊ then 1 else 0
  refine le_trans (b := ‖(gridHit K w δ z p - A) * twist χ t (∏ i, p i)‖) ?_ ?_
  · apply le_of_eq
    rw [sub_mul]
    unfold A gridHit y
    simp only [ite_mul,one_mul,zero_mul]
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (twist_bound χ _ _)).trans h

end BilateralAnchor.Cost

open Finset MeasureTheory
open scoped Classical
namespace BilateralAnchor.Cost
open Mellin

variable {N a b c K q w : ℕ} [NeZero K] {x δ : ℝ} {z : ZMod K}
    (hN : 1 ≤ N) (χ : DirichletCharacter ℂ q)

noncomputable def continuousSlide (a b c N K : ℕ) [NeZero K] (δ t : ℝ) (w : ℕ) (z : ZMod K) :=
  slide (bundle (fun i : Slots a b c =>
    mainGrid χ K δ t (atomLower N i) (atomUpper N i))) (Mellin.segment K w 0) z

noncomputable def atomModel (N a b c : ℕ) (t l u : ℝ) : ℂ :=
  if χ = 1 then ∫ n in Set.Ioc l u, phase t n * (sliceNorm a b c N n:ℂ) else 0

noncomputable def atomError (a b c : ℕ) (t l u : ℝ) :=
  atomRange hN χ a b c t (Ioc ⌊l⌋₊ ⌊u⌋₊) - atomModel χ N a b c t l u

theorem continuous_grid_window (hj : a+b+c ∈ Icc 1 10) (hN' : 1 < (N:ℝ))
    (hd : 0 < δ) (hdN : δ*N ≤ 1/100) (hx : 1 ≤ x) (hxN : x ≤ N)
    (hs : Real.exp (δ*w) ≤ 2) (hz : z.val+w ≤ K)
    (hl : Real.log x ≤ δ*z.val) (hu : δ*z.val < Real.log (x+1))
    (hk : ∑ i : Slots a b c, bucket δ (atomUpper N i) < K) (t : ℝ) :
    ‖atomFactor N a b c * continuousSlide χ a b c N K δ t w z -
      atomModel χ N a b c t x (x*Real.exp (δ*w))‖ ≤ 6 * sliceCap := by
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  by_cases hχ : χ = 1
  · have he (l u : ℝ) : mainGrid χ K δ t l u = modelGrid K δ t l u := by
      funext r
      simp only [mainGrid,ite_eq_left hχ]
    simp only [continuousSlide,atomModel,he,ite_eq_left hχ]
    exact slice_grid_window a b c hj₁ hj₂ hN' hd hdN hx hxN hs hz hl hu hk t
  · have hn : Nonempty (Slots a b c) := Fintype.card_pos_iff.mp (by rwa [slice_slot_card])
    have hz₀ : (∏ _ : Slots a b c, (0:ℂ)) = 0 :=
      prod_eq_zero (mem_univ (Classical.choice hn)) rfl
    simp only [continuousSlide,atomModel,slide,bundle,mainGrid,ite_eq_right hχ,
      hz₀,ite_self,sum_const_zero,mul_zero,sub_zero,norm_zero]
    unfold sliceCap
    positivity

theorem atomWindow_bound (hj : a+b+c ∈ Icc 1 10) (hN' : 1 < (N:ℝ))
    (hd : 0 < δ) (hdN : δ*N ≤ 1/100)
    (hx : 2 ≤ x) (hxN : x*Real.exp (δ*w) + 2 ≤ N) (hs : Real.exp (δ*w) ≤ 2)
    (hz : z.val+w ≤ K) (hl : Real.log x ≤ δ*z.val) (hu : δ*z.val < Real.log (x+1))
    (hk : ∑ i : Slots a b c, bucket δ (atomUpper N i) < K) (t : ℝ) :
    ‖atomError hN χ a b c t x (x*Real.exp (δ*w))‖ ≤
      Real.log N * (6*10^10 +
        ‖primeSlide χ a b c N K δ t w z - continuousSlide χ a b c N K δ t w z‖)
        + 6 * sliceCap := by
  have hxy : x ≤ x*Real.exp (δ*w) :=
    le_mul_of_one_le_right (by linarith) (Real.one_le_exp_iff.mpr (by positivity))
  have hp := prime_grid_window hN χ (mem_Icc.mp hj).2 hd hdN hx hxN hs hz hl hu hk t
  have hm := continuous_grid_window χ hj hN' hd hdN (by linarith) (by linarith) hs hz hl hu hk t
  let P := primeSlide χ a b c N K δ t w z
  let M := continuousSlide χ a b c N K δ t w z
  let C := atomFactor N a b c
  rw [norm_sub_rev] at hp
  rw [atomError,mul_add]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (C*M) _).trans (add_le_add ?_ hm)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (C*P) _).trans (add_le_add hp ?_)
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (atomFactor_norm N a b c) (norm_nonneg _)

end BilateralAnchor.Cost

open MeasureTheory Finset

namespace BilateralAnchor.Cost

open Mellin

variable {a b c : ℕ} {N l u t : ℝ}

theorem slice_phase_deriv (t : ℝ) {n : ℝ} (hn : 0 < n) :
    HasDerivAt (fun y : ℝ => (y:ℂ) * phase t y)
      ((1 + (t:ℂ) * Complex.I) * phase t n) n := by
  have h := (((Real.hasDerivAt_log hn.ne').const_mul t).ofReal_comp.mul_const Complex.I).cexp
  have hd := ((hasDerivAt_id' n).ofReal_comp).fun_mul h
  have hn' : (n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  convert hd using 1 <;> first | rfl | (unfold phase; push_cast; field_simp)

theorem slice_phase_continuous (hl : 0 < l) (t : ℝ) : ContinuousOn (phase t) (Set.Icc l u) := by
  intro y hy
  have hp : 0 < y := hl.trans_le hy.1
  apply ContinuousAt.continuousWithinAt
  unfold phase
  fun_prop (disch := positivity)

theorem slice_phase_pure (hl : 0 < l) (hlu : l ≤ u) (ht : t ≠ 0) :
    ‖∫ n in Set.Ioc l u, phase t n‖ ≤ (u+l)/|t| := by
  let d : ℂ := 1 + (t:ℂ) * Complex.I
  have hder : ∀ y ∈ Set.Icc l u, HasDerivAt (fun z : ℝ => (z:ℂ) * phase t z)
      (d * phase t y) y := fun y hy => slice_phase_deriv _ (hl.trans_le hy.1)
  have hc : ContinuousOn (fun y => d * phase t y) (Set.Icc l u) :=
    continuousOn_const.mul (slice_phase_continuous hl _)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z : ℝ => (z:ℂ) * phase t z) (f' := fun z => d * phase t z) (a:=l) (b:=u)
    (by rw [Set.uIcc_of_le hlu]; exact hder)
    (by apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hlu])
  rw [intervalIntegral.integral_of_le hlu, integral_const_mul] at hi
  have ht' : |t| ≤ ‖d‖ := by simpa [d] using Complex.abs_im_le_norm d
  rw [le_div_iff₀ (abs_pos.mpr ht), mul_comm]
  refine (mul_le_mul_of_nonneg_right ht' (norm_nonneg _)).trans ?_
  rw [← norm_mul, hi]
  refine (norm_sub_le _ _).trans_eq ?_
  simp only [norm_mul, wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hl, abs_of_pos (hl.trans_le hlu)]

theorem sliceNorm_measurable (a b c : ℕ) (N : ℝ) : Measurable (sliceNorm a b c N) := by
  have h := sliceConv_measurable (sliceBands_wide a b c) univ.toList
  unfold sliceNorm sliceDensity
  fun_prop

theorem sliceNorm_integrable (hj : a+b+c ≤ 10) (N t : ℝ) (hl : 0 < l) :
    IntegrableOn (fun n => phase t n * (sliceNorm a b c N n : ℂ)) (Set.Ioc l u) := by
  have h : Integrable (phase t) (volume.restrict (Set.Ioc l u)) :=
    (slice_phase_continuous hl _).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  apply h.mul_bdd (c:=sliceCap)
  · have hm := sliceNorm_measurable a b c N
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · refine ae_of_all _ fun n => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sliceNorm_nonneg _ _ _ _ _)]
    exact sliceNorm_cap hj _ _

theorem slice_phase_const (hj : a+b+c ≤ 10) (N t : ℝ) (hl : 0 < l) (hlu : l ≤ u)
    (d E : ℝ) (he : ∀ n ∈ Set.Ioc l u, |sliceNorm a b c N n - d| ≤ E) :
    ‖(∫ n in Set.Ioc l u, phase t n * (sliceNorm a b c N n : ℂ)) -
      (∫ n in Set.Ioc l u, phase t n) * (d:ℂ)‖ ≤ E * (u-l) := by
  have h : Integrable (phase t) (volume.restrict (Set.Ioc l u)) :=
    (slice_phase_continuous hl _).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [← integral_mul_const, ← integral_sub (sliceNorm_integrable hj N t hl) (h.mul_const _)]
  refine (norm_setIntegral_le_of_norm_le_const (C:=E) measure_Ioc_lt_top ?_).trans_eq ?_
  · intro n hn
    rw [← mul_sub, norm_mul, wave_norm, one_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact he n hn
  · rw [Real.volume_real_Ioc_of_le hlu]

end BilateralAnchor.Cost

open MeasureTheory

namespace BilateralAnchor.Cost

open Mellin

variable {a b c : ℕ} {N l u t : ℝ}

theorem slice_phase_zero (hj : a+b+c ≤ 10) (hN : 0 < N) (h : 4 * Real.log 8 ≤ Real.log N)
    (hl : N/8 ≤ l) (hu : u ≤ 2*N) (hlu : l ≤ u) :
    ‖(∫ n in Set.Ioc l u, phase 0 n * (sliceNorm a b c N n : ℂ)) -
      ((u-l : ℝ) : ℂ) * (sliceLambda a b c : ℂ)‖ ≤
      (sliceLip * (1000 * Real.log 8) / Real.log N) * (u-l) := by
  have hl' : 0 < l := lt_of_lt_of_le (by positivity) hl
  have hi : (∫ n in Set.Ioc l u, phase 0 n) = ((u-l : ℝ) : ℂ) := by
    simp only [phase, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
      setIntegral_const, Real.volume_real_Ioc_of_le hlu, Complex.real_smul, mul_one]
  rw [← hi]
  exact slice_phase_const hj N 0 hl' hlu _ _ fun n hn =>
    sliceNorm_bound hj hN h ⟨hl.trans hn.1.le, hn.2.trans hu⟩

theorem slice_phase_freeze (hj : a+b+c ≤ 10) (hN : 0 < N) (h : 4 * Real.log 8 ≤ Real.log N)
    (hl : N/8 ≤ l) (hu : u ≤ 2*N) (hlu : l ≤ u) (t : ℝ) :
    ‖(∫ n in Set.Ioc l u, phase t n * (sliceNorm a b c N n : ℂ)) -
      (∫ n in Set.Ioc l u, phase t n) * (sliceNorm a b c N l : ℂ)‖ ≤
      (8000 * sliceLip / (N * Real.log N)) * (u-l)^2 := by
  have hl' : 0 < l := lt_of_lt_of_le (by positivity) hl
  rw [pow_two, ← mul_assoc]
  refine slice_phase_const hj N t hl' hlu _ _ fun n hn => ?_
  have hp := sliceLip_pos
  have hx := slice_log_pos h
  refine (sliceNorm_lipschitz hj hN h ⟨hl.trans hn.1.le,hn.2.trans hu⟩
    ⟨hl,hlu.trans hu⟩).trans ?_
  rw [abs_of_pos (sub_pos.mpr hn.1)]
  exact mul_le_mul_of_nonneg_left (by linarith [hn.2]) (by positivity)

/-- Isolating the constant part saves a full inverse frequency.
The remaining error is quadratic in the window length. -/
theorem slice_phase_decay (hj : a+b+c ≤ 10) (hN : 0 < N) (h : 4 * Real.log 8 ≤ Real.log N)
    (hl : N/8 ≤ l) (hu : u ≤ 2*N) (hlu : l ≤ u) (ht : t ≠ 0) :
    ‖∫ n in Set.Ioc l u, phase t n * (sliceNorm a b c N n : ℂ)‖ ≤
      (4 * sliceCap) * N / |t| + (8000 * sliceLip / (N * Real.log N)) * (u-l)^2 := by
  have hl' : 0 < l := lt_of_lt_of_le (by positivity) hl
  have he := slice_phase_freeze hj hN h hl hu hlu t
  have hu' : 0 < u := hl'.trans_le hlu
  rw [add_comm]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add he ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sliceNorm_nonneg a b c N l)]
  refine (mul_le_mul (slice_phase_pure hl' hlu ht) (sliceNorm_cap hj N l)
    (sliceNorm_nonneg _ _ _ _ _) (by positivity)).trans ?_
  have hp : 0 ≤ sliceCap := by unfold sliceCap; positivity
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (by linarith : u+l ≤ 4*N) hp).trans_eq (by ring))
    (abs_nonneg _)

end BilateralAnchor.Cost
