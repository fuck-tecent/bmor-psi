import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/- Use the sum of the first two coordinate vectors as one negative direction.
   Two exact certificates handle the complementary forms, with four Gram
   columns at the left endpoint and one at the right. -/
namespace TfcInertia

private def coeffs : List ℤ := [12011956785, 9061696900, 3253350907, -992253503, -2360438595, -1660371648, -350811088, 525860507, 682260472, 371451576, -10813580, -212776167, -200683853, -77956473, 35399961, 78301100, 57087437, 12085532, -20373787, -27000515, -15135376, 402264, 9055766, 8768043, 3521364, -1537865, -3561363, -2664141, -600816, 941454, 1288820, 742652, -5276, -436859, -434406, -180885, 71813, 177483, 136124, 32950, -46469, -65927, -39031, -622, 22236, 22718, 9806, -3463, -9239, -7264, -1884, 2372, 3496, 2125, 84, -1166, -1224, -547, 169, 493, 398, 110, -123, -189, -118, -7, 62, 67, 31, -8, -27, -22, -7, 7, 10, 7, 1, -3, -4, -2, 0, 1, 1, 0, 0, -1]

private def raw (e i j : ℕ) : ℤ :=
  (if i = j then (if e = 0 then 8559000000000 else 10461000000000) *
    ((i : ℤ) + 1) + (if e = 0 then -1445009510000 else 9510000) else 0) -
    (coeffs.getD (i - j + (j - i)) 0 - coeffs.getD (i + j + 2) 0) * 951

private def pivot (e : ℕ) : ℤ :=
  -(raw e 0 0 + raw e 1 0 + (raw e 0 1 + raw e 1 1))

private def col (e i : ℕ) : ℤ := raw e 0 (i+1) + raw e 1 (i+1)

private def block (e i j : ℕ) : ℤ :=
  pivot e * raw e (i+1) (j+1) + col e i * col e j

private def rows (e : ℕ) : List (List ℤ) :=
  if e = 0 then
    [[9209307874416, 0, 0, 0],
     [-7551637367832, 20099359962849, 0, 0],
     [-3489590048629, -5575007726043, 19179098117572, 0],
     [121301096561, -4777768567169, -9977368716367, 20695027557008],
     [1680146077779, -2029378123208, -4304944183611, -9561149044390],
     [1455013741021, 331946798613, 452357021246, -2151211376962],
     [498858560183, 1306705617855, 2396551646659, 2253038272532],
     [-281181937196, 1076969609323, 1988834726437, 3006822232541],
     [-526711292891, 356788997721, 654544874091, 1639608487157],
     [-351969812853, -223444142748, -407057860526, -685410484],
     [-53773065626, -407562000159, -733043580942, -852116953146],
     [139708182812, -276102990394, -487725342313, -810376498023],
     [164933152923, -47313822281, -75845809624, -320309494958],
     [83281186481, 105569783019, 192211367208, 130136172182],
     [-10399227123, 129962876862, 229135944269, 301323767167],
     [-56741714845, 69186174465, 117839372733, 221640116243],
     [-49874448013, -4492459538, -11904298786, 49418361279],
     [-17089497687, -43347801859, -77620891717, -75179753271],
     [11368126164, -40381505160, -69813888102, -101547657081],
     [20928665882, -15483061239, -25156744257, -57676427777],
     [14234402952, 7572195977, 14630454417, 458141874],
     [2159502800, 16345264723, 28773156705, 33138608643],
     [-5999229280, 11935819484, 20208829794, 32539919768],
     [-7195658156, 2529531033, 3646255697, 13366529997],
     [-3708563393, -4324508919, -7935049617, -5324617275],
     [448969191, -5766511276, -9985989108, -12943292962],
     [2584070707, -3266399977, -5388747869, -9818465181],
     [2316772024, 61946018, 373386643, -2335335473],
     [817882870, 1947688507, 3477622314, 3325847137],
     [-524064656, 1911822495, 3256187646, 4663135226],
     [-997318112, 785412102, 1243093450, 2732952492],
     [-692911053, -321724955, -641575245, 32784787],
     [-113951940, -777880976, -1361814289, -1549505828],
     [288665645, -592564306, -990634946, -1568277787],
     [355279870, -141779731, -201154608, -669789953],
     [187785775, 202611064, 374224875, 240537875],
     [-18849715, 285820350, 492018463, 630303734],
     [-128400984, 168744123, 275381128, 491505354],
     [-117767764, 2687364, -10507731, 125526949],
     [-43165019, -95798223, -171125691, -160633528],
     [25500461, -97799610, -165616894, -234355480],
     [50841859, -42276832, -66341551, -141394572],
     [36136202, 14706204, 30152991, -5031130],
     [6537724, 39523994, 69082928, 77599401],
     [-14597804, 31134299, 51778335, 80887501],
     [-18504657, 8162604, 11604621, 35856942],
     [-10043366, -10035517, -18659383, -11327887],
     [754304, -14885507, -25567181, -32396150],
     [6653145, -9097035, -14778565, -25936766],
     [6250546, -420528, 127747, -7087656],
     [2382851, 4919860, 8803040, 8087887],
     [-1274858, 5202167, 8786509, 12299047],
     [-2684679, 2347820, 3674200, 7629138],
     [-1952910, -694169, -1463409, 454582],
     [-388424, -2079071, -3633107, -4026409],
     [759254, -1685755, -2798484, -4321194],
     [993531, -476589, -682231, -1983842],
     [552457, 511352, 958812, 543486],
     [-26094, 796901, 1368300, 1716164],
     [-352426, 502907, 815312, 1409193],
     [-340921, 37264, 15724, 409811],
     [-134106, -259518, -464532, -416612],
     [63861, -283072, -478225, -661782]]
  else
    [[8180001601689],
     [-7755482329584],
     [-2933951830967],
     [772201838355],
     [2041722888165],
     [1477903108019],
     [335103079660],
     [-452090161661],
     [-605938680817],
     [-337252188449],
     [3751116300],
     [188092817984],
     [180738289999],
     [71958046946],
     [-30412831046],
     [-70176948803],
     [-51898919013],
     [-11496970579],
     [18069375807],
     [24406403990],
     [13870993965],
     [-191165788],
     [-8133671407],
     [-7974802207],
     [-3258496270],
     [1347370742],
     [3222220368],
     [2435783215],
     [567743058],
     [-843394971],
     [-1172060693],
     [-682608360],
     [-2080508],
     [394853664],
     [396672736],
     [167452991],
     [-63396287],
     [-161268593],
     [-124769473],
     [-30993959],
     [41826784],
     [60133683],
     [35922916],
     [880509],
     [-20163937],
     [-20788637],
     [-9077858],
     [3067058],
     [8415196],
     [6666729],
     [1766168],
     [-2140725],
     [-3194165],
     [-1957119],
     [-92633],
     [1059313],
     [1122050],
     [506068],
     [-149478],
     [-449330],
     [-365497],
     [-102403],
     [110975]]

private def B (e i k : ℕ) : ℤ := ((rows e).getD i []).getD k 0

private def total (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  ((List.range n).map f).sum

private def R (e i j : ℕ) : ℤ := block e i j - total 4 (fun k => B e i k * B e j k)

private def margin (e i : ℕ) : ℤ :=
  2 * R e i i - total 63 (fun j => (R e i j).natAbs)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private theorem certificate : ∀ e : Fin 2, 0 < pivot e.val ∧
    ∀ i : Fin 63, 0 < margin e.val i.val := by
  decide +kernel

private theorem real_total (n : ℕ) (f : ℕ → ℤ) :
    (total n f : ℝ) = ∑ i : Fin n, (f i.val : ℝ) := by
  unfold total
  rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range,
    Finset.sum_range, Int.cast_sum]

private theorem symmRaw (e i j : ℕ) : raw e i j = raw e j i := by
  by_cases hij : i = j
  · subst j
    rfl
  unfold raw
  rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), Nat.add_comm i j, Nat.add_comm (i - j)]

private theorem symmR (e i j : ℕ) : R e i j = R e j i := by
  have he : (fun k => B e i k * B e j k) = (fun k => B e j k * B e i k) :=
    funext fun _ => mul_comm _ _
  unfold R block
  rw [he, symmRaw e (i+1) (j+1), mul_comm (col e i)]

private theorem row_bound (e : Fin 2) (i : Fin 63) :
    0 < 2 * (R e i i : ℝ) - ∑ j : Fin 63, |(R e i j : ℝ)| := by
  have h : 0 < (margin e.val i.val : ℝ) := Int.cast_pos.mpr ((certificate e).2 i)
  unfold margin at h
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, real_total,
    Int.natCast_natAbs, Int.cast_abs] at h
  exact h

private theorem dominant_pos {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hs : ∀ i j, A i j = A j i)
    (hd : ∀ i, 0 < 2 * A i i - ∑ j, |A i j|) (z : Fin n → ℝ) (hz : z ≠ 0) :
    0 < ∑ i, ∑ j, z i * A i j * z j := by
  have hpos : 0 < ∑ i, (2 * A i i - ∑ j, |A i j|) * z i ^ 2 := by
    apply Finset.sum_pos' (fun i _ => mul_nonneg (hd i).le (sq_nonneg _))
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! hn
      exact hz (funext hn)
    exact ⟨i, Finset.mem_univ _, mul_pos (hd i) (sq_pos_of_ne_zero hi)⟩
  have hp (i j : Fin n) :
      (if i = j then 2 * A i i * z i ^ 2 else 0) -
        |A i j| * z i ^ 2 / 2 - |A j i| * z j ^ 2 / 2 ≤ z i * A i j * z j := by
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl]
      nlinarith only [mul_le_mul_of_nonneg_right (le_abs_self (A i i)) (sq_nonneg (z i))]
    rw [ite_eq_right he, hs j i]
    have hb := neg_abs_le (z i * A i j * z j)
    rw [abs_mul, abs_mul] at hb
    have hc := mul_nonneg (abs_nonneg (A i j)) (sq_nonneg (|z i| - |z j|))
    rw [sub_sq, sq_abs, sq_abs] at hc
    nlinarith only [hb, hc]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hp i j
  have he : (∑ i, ∑ j, |A j i| * z j ^ 2 / 2) =
      ∑ i, ∑ j, |A i j| * z i ^ 2 / 2 := Finset.sum_comm
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  rw [he] at h
  apply lt_of_lt_of_le _ h
  simp only [sub_mul, Finset.sum_sub_distrib] at hpos
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  linarith only [hpos]


private theorem gram_nonneg {n m : ℕ} (C : Fin n → Fin m → ℝ) (z : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, z i * (∑ k, C i k * C j k) * z j := by
  have h : 0 ≤ ∑ k, (∑ i, z i * C i k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_le_of_eq h
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

set_option maxRecDepth 4000 in
private theorem block_pos (e : Fin 2) (z : Fin 63 → ℝ) (hz : z ≠ 0) :
    0 < ∑ i : Fin 63, ∑ j : Fin 63, z i * (block e i j : ℝ) * z j := by
  have hr := dominant_pos (fun i j : Fin 63 => (R e i j : ℝ))
    (fun i j => congrArg (fun y : ℤ => (y : ℝ)) (symmR e i j)) (row_bound e) z hz
  have hg := gram_nonneg (fun (i : Fin 63) (k : Fin 4) => (B e i k : ℝ)) z
  simp only [R, Int.cast_sub, real_total, Int.cast_mul, mul_sub, sub_mul,
    Finset.sum_sub_distrib] at hr
  exact lt_of_le_of_lt hg (sub_pos.mp hr)

private noncomputable def bil {n : ℕ} (A : Fin n → Fin n → ℝ) (x y : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * y j

private theorem square_rep {n : ℕ} (A : Fin n → Fin n → ℝ)
    (h : ∀ z : Fin n → ℝ, z ≠ 0 → 0 < bil A z z) :
    ∃ F : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ), ∀ z, bil A z z = ∑ i, (F z i)^2 := by
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of A
  let Q := C.toQuadraticForm'
  have hq (x : Fin n → ℝ) : Q x = bil A x x := Matrix.toBilin'_apply C x x
  have hdiag := Q.equivalent_one_zero_neg_one_weighted_sum_squared
  rw [Module.finrank_pi, Fintype.card_fin] at hdiag
  obtain ⟨w, hw, ⟨E⟩⟩ := hdiag
  have hmap (x : Fin n → ℝ) :
      (∑ i, w i * (E x i * E x i)) = bil A x x := by
    simpa only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, hq] using E.map_app x
  have hw1 (i : Fin n) : w i = 1 := by
    obtain ⟨x, hx⟩ := E.surjective (Pi.single i 1)
    have hx0 : x ≠ 0 := by
      intro h0
      have he := congrFun hx i
      simp [h0] at he
    change E x = Pi.single i 1 at hx
    have hi := h x hx0
    rw [← hmap, hx] at hi
    simp [Pi.single_apply] at hi
    rcases hw i with hh|hh|hh <;> linarith
  refine ⟨E.toLinearEquiv, fun x => ?_⟩
  rw [← hmap]
  exact Finset.sum_congr rfl fun i _ => by rw [hw1 i, one_mul, sq]; rfl

private theorem cross {n : ℕ} (A : Fin n → Fin n → ℝ) (hs : ∀ i j, A i j = A j i)
    (z v : Fin n → ℝ) (u : ℝ) :
    let w := fun i => z i - u * v i
    bil A z z = u^2 * bil A v v + 2*u*bil A v w + bil A w w := by
  intro w
  have he : bil A w v = bil A v w := by
    unfold bil
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs j i]
    ring
  trans u^2 * bil A v v + u * bil A v w + u * bil A w v + bil A w w
  · unfold bil
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [w]
    ring
  · rw [he]
    ring

private theorem cut_head {n : ℕ} (A : Fin (n+1) → Fin (n+1) → ℝ)
    (w : Fin (n+1) → ℝ) (h0 : w 0 = 0) :
    bil A w w = bil (fun i j : Fin n => A i.succ j.succ) (fun i => w i.succ)
      (fun i => w i.succ) := by
  unfold bil
  rw [Fin.sum_univ_succ]
  simp only [h0, zero_mul, Finset.sum_const_zero, zero_add]
  exact Finset.sum_congr rfl fun i _ => by rw [Fin.sum_univ_succ, h0, mul_zero, zero_add]

private theorem schur_form {n : ℕ} (A : Fin n → Fin n → ℝ) (b y : Fin n → ℝ) (c : ℝ) :
    bil (fun i j => c * A i j + b i * b j) y y =
      c * bil A y y + (∑ i, b i * y i)^2 := by
  unfold bil
  rw [sq]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private noncomputable def tailMap {n : ℕ} (v : Fin (n+1) → ℝ) :
    (Fin (n+1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun z i := z i.succ - z 0 * v i.succ
  map_add' x y := by ext i; simp only [Pi.add_apply]; ring
  map_smul' r x := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private theorem coord_change {n : ℕ} (v : Fin (n+1) → ℝ) (b : Fin n → ℝ)
    (c s : ℝ) (hc : 0 < c) (hs : s ≠ 0) (E : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    ∃ J : (Fin (n+1) → ℝ) ≃ₗ[ℝ] (Fin (n+1) → ℝ), ∀ z,
      J z 0 = s * (c * z 0 - ∑ i, b i * tailMap v z i) ∧
      ∀ i : Fin n, J z i.succ = s * E (tailMap v z) i := by
  let Y := tailMap v
  let F : (Fin (n+1) → ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ) :=
    { toFun := fun z => Fin.cons (α := fun _ => ℝ)
        (s * (c * z 0 - ∑ i, b i * Y z i)) (fun i => s * E (Y z) i)
      map_add' := by
        intro x y
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp only [Pi.add_apply, Fin.cons_zero, map_add, mul_add, Finset.sum_add_distrib]
          ring
        · simp only [Pi.add_apply, Fin.cons_succ, map_add, mul_add]
      map_smul' := by
        intro r x
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · have ha : (∑ i, b i * (r * Y x i)) = r * (∑ i, b i * Y x i) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
          simp only [Pi.smul_apply, smul_eq_mul, Fin.cons_zero, map_smul, RingHom.id_apply, ha]
          ring
        · simp only [Pi.smul_apply, smul_eq_mul, Fin.cons_succ, map_smul, RingHom.id_apply]
          ring }
  have f0 (x) : F x 0 = s * (c * x 0 - ∑ i, b i * Y x i) := by simp [F]
  have fs (x) (i : Fin n) : F x i.succ = s * E (Y x) i := by simp [F]
  have hin : Function.Injective F := by
    intro x y he
    have hy : Y x = Y y := by
      apply E.injective
      funext i
      have h := congrFun he i.succ
      rw [fs, fs] at h
      exact mul_left_cancel₀ hs h
    have h : x 0 = y 0 := by
      have ht := congrFun he 0
      rw [f0, f0, hy] at ht
      exact mul_left_cancel₀ hc.ne' (sub_left_inj.mp (mul_left_cancel₀ hs ht))
    funext j
    refine Fin.cases h (fun i => ?_) j
    have hi : x i.succ - x 0 * v i.succ = y i.succ - y 0 * v i.succ := congrFun hy i
    rw [h] at hi
    exact sub_left_inj.mp hi
  exact ⟨LinearEquiv.ofInjectiveEndo F hin, fun z => ⟨f0 z, fs z⟩⟩

set_option maxHeartbeats 1200000 in
private theorem one_negative {n : ℕ} (A : Fin (n+1) → Fin (n+1) → ℝ)
    (v : Fin (n+1) → ℝ) (b : Fin n → ℝ) (c S : ℝ)
    (hs : ∀ i j, A i j = A j i) (hv : v 0 = 1)
    (hc : 0 < c) (hS : 0 < S) (hneg : bil A v v = -c)
    (hb : ∀ w : Fin (n+1) → ℝ, w 0 = 0 → bil A v w = ∑ i : Fin n, b i * w i.succ)
    (hd : ∀ y : Fin n → ℝ, y ≠ 0 →
      0 < bil (fun i j : Fin n => c * A i.succ j.succ + b i * b j) y y) :
    ∃ J : (Fin (n+1) → ℝ) ≃ₗ[ℝ] (Fin (n+1) → ℝ), ∀ z,
      bil A z z / S = -((J z 0)^2) + ∑ i : Fin n, (J z i.succ)^2 := by
  let D := fun i j : Fin n => c * A i.succ j.succ + b i * b j
  obtain ⟨E,hE⟩ := square_rep D hd
  let s := (Real.sqrt (c*S))⁻¹
  have hp := mul_pos hc hS
  have hsn : s ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hp).ne'
  have ss : s^2 = (c*S)⁻¹ := by unfold s; rw [inv_pow, Real.sq_sqrt hp.le]
  obtain ⟨J,hJ⟩ := coord_change v b c s hc hsn E
  refine ⟨J, fun z => ?_⟩
  let w := fun i => z i - z 0 * v i
  let y := tailMap v z
  have hw : w 0 = 0 := by simp [w, hv]
  have eq := cross A hs z v (z 0)
  change bil A z z = z 0 ^ 2 * bil A v v + 2 * z 0 * bil A v w + bil A w w at eq
  rw [hneg, hb w hw, cut_head A w hw] at eq
  let T := fun i j : Fin n => A i.succ j.succ
  let m := ∑ i, b i * y i
  change bil A z z = z 0 ^ 2 * -c + 2 * z 0 * m + bil T y y at eq
  have heq : ∑ i : Fin n, (J z i.succ)^2 = s^2 * (c * bil T y y + m^2) := by
    rw [← show bil D y y = c * bil T y y + m^2 from schur_form T b y c, hE, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(hJ z).2 i, mul_pow]
  rw [eq, heq, (hJ z).1, mul_pow, ss]
  change _ = -((c*S)⁻¹ * (c * z 0 - m)^2) + _
  field_simp
  ring

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
private theorem endpoint (e : Fin 2) :
    ∃ J : (Fin 64 → ℝ) ≃ₗ[ℝ] (Fin 64 → ℝ), ∀ z,
      bil (fun i j : Fin 64 => (raw e i j : ℝ)) z z / 9510000000000 =
        -((J z 0)^2) + ∑ i : Fin 63, (J z i.succ)^2 := by
  let A := fun i j : Fin 64 => (raw e i j : ℝ)
  let v := fun i : Fin 64 => (if i = 0 then (1:ℝ) else 0) + (if i = 1 then 1 else 0)
  let b := fun i : Fin 63 => (col e i : ℝ)
  let c := (pivot e : ℝ)
  have hv : v 0 = 1 := by norm_num [v]
  have hc : 0 < c := Int.cast_pos.mpr (certificate e).1
  have hs (i j) : A i j = A j i :=
    congrArg (fun y : ℤ => (y : ℝ)) (symmRaw e i j)
  have first (w : Fin 64 → ℝ) :
      bil A v w = ∑ j, (A 0 j + A 1 j) * w j := by
    unfold bil
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [v, add_mul, ite_mul, Finset.sum_add_distrib]
  have hn : bil A v v = -c := by
    rw [first]
    simp only [v, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [c, pivot, Int.cast_neg, neg_neg, Int.cast_add]
    rfl
  have hb (w : Fin 64 → ℝ) (hw : w 0 = 0) :
      bil A v w = ∑ i : Fin 63, b i * w i.succ := by
    rw [first, Fin.sum_univ_succ, hw, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [b, col, Int.cast_add]
    rfl
  apply one_negative (n := 63) A v b c 9510000000000 hs hv hc (by norm_num) hn hb
  intro y hy
  have h := block_pos e y hy
  simp only [block, Int.cast_add, Int.cast_mul] at h
  exact h

end TfcInertia

open TfcInertia

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
theorem Conjectures.Tfc.Q4ReferenceInertiaEndpoints : (by
  classical
  exact
    let c : List ℤ := [12011956785, 9061696900, 3253350907, -992253503, -2360438595, -1660371648, -350811088, 525860507, 682260472, 371451576, -10813580, -212776167, -200683853, -77956473, 35399961, 78301100, 57087437, 12085532, -20373787, -27000515, -15135376, 402264, 9055766, 8768043, 3521364, -1537865, -3561363, -2664141, -600816, 941454, 1288820, 742652, -5276, -436859, -434406, -180885, 71813, 177483, 136124, 32950, -46469, -65927, -39031, -622, 22236, 22718, 9806, -3463, -9239, -7264, -1884, 2372, 3496, 2125, 84, -1166, -1224, -547, 169, 493, 398, 110, -123, -189, -118, -7, 62, 67, 31, -8, -27, -22, -7, 7, 10, 7, 1, -3, -4, -2, 0, 1, 1, 0, 0, -1]
    let f : ℕ → ℝ := fun d => (c.getD d 0 : ℝ) / (10:ℝ)^10
    let M : Fin 64 → Fin 64 → ℝ := fun i j =>
      f (i.val-j.val+(j.val-i.val)) - f (i.val+j.val+2)
    let q : ℝ → ℝ → (Fin 64 → ℝ) → ℝ := fun r e z =>
      Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
        z i * ((if i=j then r*((i.val : ℝ)+1)+e else 0)-M i j) * z j))
    ∀ re : Fin 2,
      let r : ℝ := if re=0 then 9/10 else 11/10
      let e : ℝ := if re=0 then -1/(10:ℝ)^6-289/1902 else 1/(10:ℝ)^6
      ∃ L : (Fin 64 → ℝ) ≃ₗ[ℝ] (Fin 64 → ℝ),
        ∀ z, q r e z = -((L z 0)^2) + Finset.univ.sum (fun i : Fin 63 => (L z i.succ)^2)) := by
  classical
  intro c f M q re r e
  obtain ⟨J,hJ⟩ := endpoint re
  refine ⟨J, fun z => ?_⟩
  have hf (d : ℕ) : (coeffs.getD d 0 : ℝ) = 10^10 * f d := by
    change (coeffs.getD d 0 : ℝ) = 10^10 * ((coeffs.getD d 0 : ℝ) / 10^10)
    ring
  have hdiag (i : Fin 64) :
      (((if re.val = 0 then 8559000000000 else 10461000000000) *
         ((i.val : ℤ) + 1) + (if re.val = 0 then -1445009510000 else 9510000) : ℤ) : ℝ) =
        9510000000000 * (r * ((i.val : ℝ) + 1) + e) := by
    by_cases h : re = 0
    · have h' : re.val = 0 := congrArg Fin.val h
      rw [h']
      simp only [r,e,h,ite_true,Int.cast_add,Int.cast_mul,Int.cast_natCast,
        Int.cast_one,Int.cast_neg,Int.cast_ofNat]
      ring
    · have h' : re.val ≠ 0 := fun hn => h (Fin.ext hn)
      simp only [r,e,h,h',ite_false,Int.cast_add,Int.cast_mul,Int.cast_natCast,
        Int.cast_one,Int.cast_ofNat]
      ring
  have hscale (i j : Fin 64) : (raw re i j : ℝ) =
      9510000000000 * ((if i=j then r*((i.val : ℝ)+1)+e else 0)-M i j) := by
    unfold raw
    rw [Int.cast_sub, Int.cast_mul, Int.cast_sub (coeffs.getD _ _) (coeffs.getD _ _),
      hf, hf, Int.cast_ofNat]
    dsimp only [M]
    by_cases h : i = j
    · rw [ite_eq_left (congrArg Fin.val h), ite_eq_left h, hdiag]
      ring
    · rw [ite_eq_right (mt Fin.ext h), ite_eq_right h, Int.cast_zero]
      ring
  rw [← hJ z, eq_div_iff (by norm_num : (9510000000000 : ℝ) ≠ 0)]
  dsimp only [q, bil]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hscale]
  ring
