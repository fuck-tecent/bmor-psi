import Conjectures.Goldbach.OaildGoldRough.FI.MoveRows
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/MoveExpansion.lean, Apache-2.0. -/

/-!
# Variance expansion for a moving reduced residue

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 011,
012, 017 and 018 (Apache-2.0), revision
ff8607e35d06ec684a7780f05b7d294d93a72f90.

The two row kernels use the same congruence, so their difference is
independent of the target. The condition on the right coefficient supplies
coprimality for the third factor whenever the summand is nonzero.
-/

noncomputable section
namespace FIGold
open Finset Filter Goldbach.Dyadic2k.HighModulus

theorem move_row_cancel (H L N R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (w : R4Row) :
    moveRight H L N R A ell w - moveRight5 H L N R A ell w =
      r4Right H N R A ell w - r5Right H N R A ell w := by
  unfold moveRight moveRight5 r4Right r5Right moveInner moveInner5 r4Inner r5Inner
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun n _ => sum_congr rfl fun r _ => ?_
  split_ifs <;> try rfl
  have hx (x y d : ℕ) : (if x ≡ y [MOD d] then (1:ℂ) else 0) =
      (if x % d = y % d then 1 else 0) := by
    split_ifs <;> first | rfl | contradiction
  simp only [← mul_sub, r5Kernel, ablDispersionRowDiscrepancy, hx, sub_sub_sub_cancel_left]

theorem move_split (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    moveVariance H L M N Q D R A ell ≤
      2*moveVariance5 H L M N Q D R A ell + 2*r5VarianceError H M N Q D R A ell := by
  unfold moveVariance moveVariance5 r5VarianceError
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (move_outer_sub H L M N Q D) (fun i _ _ => sq_nonneg _))
    (by norm_num)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  rw [← move_row_cancel]
  let x := moveRight H L N R A ell w
  let y := moveRight5 H L N R A ell w
  have h : ‖x‖ ≤ ‖y‖ + ‖x-y‖ := by
    calc
      _ = ‖y+(x-y)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  exact (pow_le_pow_left₀ (norm_nonneg x) h 2).trans (by nlinarith [sq_nonneg (‖y‖-‖x-y‖)])

def moveZeroMain (H L N Q D R : ℕ) (ell : ℕ → ℕ → ℂ) (a : ℕ → ℂ) : ℝ :=
  moveSum H L N Q D fun q d e =>
    (r4ZeroPair (q*d) e (Ioc N (2*N)) (r4ZeroU H R ell a q d e)).re / ((q:ℝ)*d)

def moveZeroSum (H L N Q D R : ℕ) (ell : ℕ → ℕ → ℂ) (a : ℕ → ℂ) : ℝ :=
  moveSum H L N Q D fun q d e =>
    hbClassVar (q*d*e) (Ioc N (2*N)) (r4ZeroU H R ell a q d e) / ((q:ℝ)*d)

theorem move_zero_main_le_move (H L N Q D R : ℕ) (ell : ℕ → ℕ → ℂ) (a : ℕ → ℂ) :
    moveZeroMain H L N Q D R ell a ≤ moveZeroSum H L N Q D R ell a := by
  unfold moveZeroMain moveZeroSum moveSum
  refine sum_le_sum fun q hq => sum_le_sum fun d hd => sum_le_sum fun e he => ?_
  have hq₀ := (mem_filter.mp (mem_filter.mp hq).1).2.1.pos
  have hd₀ := (mem_filter.mp (mem_filter.mp (mem_filter.mp hd).1).1).2.1.pos
  obtain ⟨he,hc⟩ := mem_filter.mp he
  exact div_le_div_of_nonneg_right
    (r4_zero_pair_le (Nat.mul_pos hq₀ hd₀) (r4_aux_pos he) hc _ _) (by positivity)

theorem move_zero_sum_le (H L N Q D R : ℕ) (ell : ℕ → ℕ → ℂ) (a : ℕ → ℂ) :
    moveZeroSum H L N Q D R ell a ≤ r4ZeroSum H N Q D R ell a := by
  unfold moveZeroSum moveSum r4ZeroSum
  have hn (q d : ℕ) : 0 ≤
      ∑ e ∈ (r4Aux H N).filter (fun e => (q*d).Coprime e),
        hbClassVar (q*d*e) (Ioc N (2*N)) (r4ZeroU H R ell a q d e) / ((q:ℝ)*d) :=
    sum_nonneg fun _ _ => div_nonneg (r4_hb_variance_nonneg _ _ _) (by positivity)
  have hq : qBand L Q ⊆ r4Band Q := filter_subset _ _
  have hd : dBand H L D ⊆ r4Ds H D := filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hq (fun _ _ _ => sum_nonneg fun _ _ => hn _ _))
  exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => hn _ _)

theorem move_zero_main_le (H L N Q D R : ℕ) (ell : ℕ → ℕ → ℂ) (a : ℕ → ℂ) :
    moveZeroMain H L N Q D R ell a ≤ r4ZeroSum H N Q D R ell a :=
  (move_zero_main_le_move H L N Q D R ell a).trans (move_zero_sum_le H L N Q D R ell a)

def moveSmoothBlock (H L M N R q d e : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  ∑ m ∈ r5MS M, r5Weight M m * ∑ u ∈ range e, ‖moveInner5 H L N R A ell e u m q d‖^2

def moveSmooth (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  moveSum H L N Q D (fun q d e => moveSmoothBlock H L M N R q d e A ell)

theorem move_smooth (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    moveVariance5 H L M N Q D R A ell ≤ moveSmooth H L M N Q D R A ell := by
  simp only [moveVariance5,moveOuter,sum_product,sum_sigma,moveRight5,moveSmooth,moveSum,sum_filter]
  simp_rw [sum_comm (s := r4MS M) (t := qBand L Q),sum_comm (s := r4MS M) (t := dBand H L D),
    sum_comm (s := range _) (t := qBand L Q),sum_comm (s := range _) (t := dBand H L D)]
  rw [sum_comm (s := r4Aux H N)]
  refine sum_le_sum fun q _ => ?_
  rw [sum_comm (s := r4Aux H N)]
  refine sum_le_sum fun d _ => sum_le_sum fun e _ => ?_
  split
  · rw [sum_comm]
    have hs : r4MS M ⊆ r5MS M := fun m hm => by
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hm).1
      exact mem_Ioc.mpr ⟨by omega,by omega⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (f := fun m => r5Weight M m *
      ∑ u ∈ range e, ‖moveInner5 H L N R A ell e u m q d‖^2)
      (fun m _ _ => mul_nonneg (r5_weight_nonneg M m) (sum_nonneg fun _ _ => sq_nonneg _)))
    exact le_of_eq (sum_congr rfl fun m hm => by rw [r5_weight_one hm,one_mul])
  · rename_i hn
    have h (r : ℕ) : ¬(q*d*r).Coprime e := fun hc => hn (Nat.coprime_mul_iff_left.mp hc).1
    simp [moveInner5,h]

def moveRemainder (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :=
  moveSmooth H L M N Q D R A ell -
    r5Integral * M * moveZeroMain H L N Q D R ell (fun n => (A n:ℂ))

theorem move_inner_coords (H L N R q d m e u : ℕ)
    (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (hl : Nat.Coprime L (q*d)) (hright : RightUnits L ell) :
    moveInner5 H L N R A ell e u m q d =
      ∑ x ∈ r4ZeroCoords H N R q d e,
        if x.1 % e=u then r4ZeroTerm ell (fun n => (A n:ℂ)) d x *
          (r5S L (q*d) m x - r5P (q*d) m) else 0 := by
  unfold moveInner5 r4ZeroCoords
  rw [sum_filter,sum_product]
  refine sum_congr rfl fun n _ => sum_congr rfl fun r hr => ?_
  by_cases h : ell d r = 0
  · simp [r4ZeroTerm, h]
  have hh : Nat.Coprime L (q*d*r) := Nat.coprime_mul_iff_right.mpr ⟨hl, hright d r h⟩
  simp only [r5_single (r4_zero_r_range hr).1 hh,r4ZeroTerm]
  split_ifs <;> first | rfl | tauto

theorem move_gram (H L M N R q d e : ℕ) (he : 0 < e)
    (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (hl : Nat.Coprime L (q*d)) (hright : RightUnits L ell) :
    (moveSmoothBlock H L M N R q d e A ell:ℂ) =
    r5Pairs H N R q d e A ell (r5Gram L M (q*d)) := by
  unfold moveSmoothBlock
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,move_inner_coords H L N R q d _ e _ A ell hl hright]
  unfold r5Pairs r5Gram
  simp_rw [r5_range_square (r4ZeroCoords H N R q d e) e he (fun x => x.1)]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : x.1 % e=y.1 % e
  · simp only [h,ite_true,star_mul]
    exact sum_congr rfl (fun _ _ => by ring)
  · simp [h]

theorem move_expand_block (H L M N R q d e : ℕ) (hq : Odd q) (hd : Odd d) (he : 0 < e)
    (hc : (q*d).Coprime e) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ)
    (hl : Nat.Coprime L (q*d)) (hright : RightUnits L ell) :
    let F := r5Pairs H N R q d e A ell
    moveSmoothBlock H L M N R q d e A ell - r5Integral * M *
      ((r4ZeroPair (q*d) e (Ioc N (2*N)) (r4ZeroU H R ell (fun n => (A n:ℂ)) q d e)).re /
        ((q:ℝ)*d)) =
    (F (r5GoodJJ L M (q*d))).re + (F (r5BadJJ L M (q*d))).re +
      2 * (F (fun x _ => r5Mixed L M (q*d) x)).re +
      (F (fun _ _ => (r5PPerr M (q*d):ℂ))).re := by
  let F := r5Pairs H N R q d e A ell
  let G := r5Mixed L M (q*d)
  have hEq : F (r5Gram L M (q*d)) - F (r5Mean M (q*d)) =
      F (r5GoodJJ L M (q*d)) + F (r5BadJJ L M (q*d)) +
      F (fun x _ => G x) + star (F (fun x _ => G x)) +
      F (fun _ _ => (r5PPerr M (q*d):ℂ)) := by
    dsimp only [F,G]
    rw [r5_pairs_sub,← r5_pairs_adj]
    simp only [r5_identity (Nat.mul_pos hq.pos hd.pos),r5_pairs_add]
  unfold F at hEq
  rw [← move_gram H L M N R q d e he A ell hl hright,← r5_mean H M N R q d e hc] at hEq
  have ha := congrArg Complex.re hEq
  rw [← Complex.ofReal_natCast M,← Complex.ofReal_natCast q,← Complex.ofReal_natCast d,
    ← Complex.ofReal_mul,← Complex.ofReal_mul] at ha
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.add_re,Complex.star_def,
    Complex.conj_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.div_ofReal_re] at ha
  dsimp only [G] at ha
  dsimp only [F,G]
  linarith only [ha]

theorem move_expansion (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ)
    (hright : RightUnits L ell) :
    moveRemainder H L M N Q D R A ell =
      goodCost H L M N Q D R A ell + badCost H L M N Q D R A ell +
      2 * mixedCost H L M N Q D R A ell + ppCost H L M N Q D R A ell := by
  simp only [moveRemainder,moveSmooth,goodCost,badCost,mixedCost,ppCost,
    moveZeroMain,moveSum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun q hq => sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
  exact move_expand_block H L M N R q d e (mem_filter.mp (mem_filter.mp hq).1).2.1
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hd).1).1).2.1 (r4_aux_pos (mem_filter.mp he).1)
    (mem_filter.mp he).2 A ell
    (Nat.coprime_mul_iff_right.mpr ⟨(mem_filter.mp hq).2, (mem_filter.mp hd).2⟩) hright

theorem move_bound_of_four (hj : MoveBound goodCost) (hb : MoveBound badCost)
    (hm : MoveBound mixedCost) (hp : MoveBound ppCost) : MoveBound moveRemainder := by
  intro J P a
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [hj J P (a+1),hb J P (a+1),hm J P (a+1),hp J P (a+1),
    hlog.eventually_ge_atTop 5] with k h₁ h₂ h₃ h₄ hl
  dsimp only
  intro L hL hH hLH M N B A hw hA Q D R hs hr ell he hright
  have hl' : 5 ≤ Real.log ((2^k:ℕ):ℝ) := hl
  have ht' := r5_pay M N Q D a hl' (by linarith)
  rw [move_expansion _ _ _ _ _ _ _ _ _ hright]
  linarith only [h₁ L hL hH hLH M N B A hw hA Q D R hs hr ell he hright,
    h₂ L hL hH hLH M N B A hw hA Q D R hs hr ell he hright,
    h₃ L hL hH hLH M N B A hw hA Q D R hs hr ell he hright,
    h₄ L hL hH hLH M N B A hw hA Q D R hs hr ell he hright, ht']

end FIGold
