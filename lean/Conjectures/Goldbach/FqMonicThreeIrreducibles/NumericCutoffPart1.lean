import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section

namespace FqMonicThreeCutoff

structure Row where
  q : ℕ
  n : ℕ
  central : ℕ
  approximation : ℕ
  complexRootUpper : ℚ
  mixedRootUpper : ℚ
  centralRootUpper : ℚ
  marginNumerator : ℕ

def Row.m (r : Row) : ℕ := r.n - 1

def Row.halfUpper (r : Row) (k : ℕ) : ℚ :=
  (if Nat.mod k 2 = 0 then 1 else r.complexRootUpper) / (r.q : ℚ) ^ (k / 2)

def Row.bound (r : Row) (d l k : ℕ) : ℚ :=
  (d + l - 1 : ℕ) * r.halfUpper (r.m - d - l + k) + (2 * d : ℕ) / (r.q : ℚ) ^ r.m

def Row.lowTip (r : Row) (d : ℕ) : ℕ :=
  max 1 (r.m - r.approximation - d + 1)

def Row.highTip (r : Row) (d : ℕ) : ℕ :=
  r.m - r.approximation - d

def Row.lambda (r : Row) : ℚ :=
  ((List.range (r.central + 1)).flatMap fun d =>
      let l := r.lowTip d
      [r.bound d 1 0, r.bound d l (min 2 (l-1))]).foldl max 0

def Row.nu (r : Row) : ℚ :=
  ((List.range (r.approximation - r.central)).map fun i =>
      let d := r.central + 1 + i
      let l := r.highTip d
      r.bound d l (if 1 ≤ l then 1 else 0) + 1 / ((r.q : ℚ) - 1) ^ d).foldl max 0

def Row.z (r : Row) : ℚ :=
  1 / (1 - (r.q : ℚ) / ((r.q : ℚ) - 1)^2)

def singularLower (q : ℕ) : ℚ :=
  (1 - 1 / ((q : ℚ) - 1)^2)^q *
    (1 - (q : ℚ)^3 / (2*((q : ℚ)^2-1)^2*((q : ℚ)-1)))

def Row.centreErrors (r : Row) : List ℚ :=
  (List.range r.central).map fun i =>
    let d := i + 1
    (d - 1 : ℕ) * r.halfUpper (r.m - d) + (2*d : ℕ) / (r.q : ℚ)^r.m

def Row.squareSum (r : Row) : ℚ :=
  (r.centreErrors.map fun z => z*z).sum

def Row.firstError (r : Row) : ℚ :=
  let l := r.lambda
  let v := r.nu
  if 4 * (r.m : ℚ) * l^2 ≤ (r.n : ℚ) * v^2 then
    v * r.mixedRootUpper
  else
    (r.m : ℚ) * l + (r.n : ℚ) * v^2 / (4*l)

def Row.powerError (r : Row) : ℚ :=
  3/2 * (r.m : ℚ) * r.halfUpper (r.n-2) + 3 * (r.n : ℚ) * r.halfUpper r.m

def Row.tailError (r : Row) : ℚ :=
  9 / (4 * ((r.q : ℚ) - 1) * (r.q : ℚ)^r.central)

def Row.margin (r : Row) : ℚ :=
  singularLower r.q - r.firstError - r.centralRootUpper -
    r.z * r.centreErrors.sum - r.tailError - r.powerError

def Row.Sound (r : Row) : Prop :=
  5 ≤ r.q ∧ 2 ≤ r.n ∧
  r.central ≤ r.m / 2 ∧ max 1 r.central ≤ r.approximation ∧ r.approximation ≤ r.m - 1 ∧
  0 ≤ r.complexRootUpper ∧ 1 / (r.q : ℚ) ≤ r.complexRootUpper^2 ∧
  0 ≤ r.mixedRootUpper ∧ (r.n : ℚ) * (r.m : ℚ) ≤ r.mixedRootUpper^2 ∧
  0 ≤ r.centralRootUpper ∧ (r.m : ℚ) * r.z * r.squareSum ≤ r.centralRootUpper^2 ∧
  0 < r.lambda ∧ 0 ≤ r.nu ∧
  (r.marginNumerator : ℚ) / 1000 < r.margin

instance (r : Row) : Decidable r.Sound := by unfold Row.Sound; infer_instance

end FqMonicThreeCutoff

end

section

namespace FqMonicThreeCutoff

private theorem sqrt_le_of_rat_square (x y : ℚ) (hy : 0 ≤ y) (hxy : x ≤ y ^ 2) :
    Real.sqrt (x : ℝ) ≤ (y : ℝ) := by
  refine Real.sqrt_le_iff.mpr ⟨Rat.cast_nonneg.mpr hy, ?_⟩
  exact_mod_cast hxy

theorem Row.upperMixedRoot {r : Row} (h : r.Sound) :
    Real.sqrt (((r.n : ℚ) * (r.m : ℚ) : ℚ) : ℝ) ≤ (r.mixedRootUpper : ℝ) := by
  rcases h with ⟨_, _, _, _, _, _, _, hn, hs, _, _, _, _, _⟩
  exact sqrt_le_of_rat_square _ _ hn hs

theorem Row.upperCentralRoot {r : Row} (h : r.Sound) :
    Real.sqrt (((r.m : ℚ) * r.z * r.squareSum : ℚ) : ℝ) ≤ (r.centralRootUpper : ℝ) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, hn, hs, _, _, _⟩
  exact sqrt_le_of_rat_square _ _ hn hs

theorem Row.upperHalfPower {r : Row} (h : r.Sound) (k : ℕ) :
    Real.sqrt (1 / (r.q : ℝ)^k) ≤ (r.halfUpper k : ℝ) := by
  rcases h with ⟨hq, _, _, _, _, hroot, hsq, _, _, _, _, _, _, _⟩
  let q : ℝ := r.q
  let t : ℕ := k/2
  have qp : 0 < q := by
    dsimp [q]
    exact_mod_cast (show 0 < r.q by omega)
  have ht : Nat.mod k 2 + 2*t = k := Nat.mod_add_div k 2
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · change Nat.mod k 2 = 0 at hk
    rw [hk] at ht
    rw [Row.halfUpper, ite_eq_left hk, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast]
    change Real.sqrt (1/q^k) ≤ 1/q^t
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have he : k = t*2 := by omega
    have hp : q^k = (q^t)^2 := (congrArg (q^·) he).trans (pow_mul q t 2)
    rw [hp, div_pow, one_pow]
  · change Nat.mod k 2 = 1 at hk
    rw [hk] at ht
    have hne : Nat.mod k 2 ≠ 0 := fun hz => Nat.zero_ne_one (hz.symm.trans hk)
    rw [Row.halfUpper, ite_eq_right hne, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]
    change Real.sqrt (1/q^k) ≤ (r.complexRootUpper : ℝ)/q^t
    refine Real.sqrt_le_iff.mpr ⟨div_nonneg (Rat.cast_nonneg.mpr hroot) (by positivity), ?_⟩
    have he : k = 1+t*2 := by omega
    have hp : q^k = q*(q^t)^2 := by
      calc
        q^k = q^(1+t*2) := congrArg (q^·) he
        _ = _ := by rw [pow_add, pow_one, pow_mul]
    have hr : 1 / q ≤ (r.complexRootUpper : ℝ)^2 := by
      dsimp [q]
      have hx : ((1/(r.q : ℚ) : ℚ) : ℝ) ≤ ((r.complexRootUpper^2 : ℚ) : ℝ) :=
        Rat.cast_le.mpr hsq
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Rat.cast_pow] using hx
    calc
      1 / q^k = (1/q) / (q^t)^2 := by rw [div_div, hp]
      _ ≤ (r.complexRootUpper : ℝ)^2 / (q^t)^2 :=
        div_le_div_of_nonneg_right hr (sq_nonneg _)
      _ = _ := (div_pow _ _ 2).symm

theorem Row.upperHalfPowerForLargerBase {r : Row} (h : r.Sound)
    (q k : ℕ) (hq : r.q ≤ q) :
    Real.sqrt (1 / (q : ℝ)^k) ≤ (r.halfUpper k : ℝ) := by
  have qp : 0 < (r.q : ℝ) := by
    exact_mod_cast (show 0 < r.q from Nat.lt_of_lt_of_le (by decide : 0 < 5) h.1)
  have hh : (r.q : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hp : (r.q : ℝ)^k ≤ (q : ℝ)^k := pow_le_pow_left₀ qp.le hh k
  exact (Real.sqrt_le_sqrt (one_div_le_one_div_of_le (pow_pos qp k) hp)).trans (r.upperHalfPower h k)

theorem Row.realMarginPositive {r : Row} (h : r.Sound) : 0 < (r.margin : ℝ) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hm⟩
  apply Rat.cast_pos.mpr
  have hz : 0 ≤ (r.marginNumerator : ℚ) / 1000 := by positivity
  exact hz.trans_lt hm

end FqMonicThreeCutoff

end

section

namespace FqMonicThreeCutoff

def row8 : Row := ⟨7,8,2,3,(377964473010:ℚ)/1000000000000,
  (7483314773548:ℚ)/1000000000000,(22752523558:ℚ)/1000000000000,36⟩

theorem row8_sound : row8.Sound := by decide +kernel

def row9 : Row := ⟨7,9,2,4,(377964473010:ℚ)/1000000000000,
  (8485281374239:ℚ)/1000000000000,(9189808808:ℚ)/1000000000000,239⟩

theorem row9_sound : row9.Sound := by decide +kernel

def row10 : Row := ⟨7,10,2,4,(377964473010:ℚ)/1000000000000,
  (9486832980506:ℚ)/1000000000000,(3683574276:ℚ)/1000000000000,359⟩

theorem row10_sound : row10.Sound := by decide +kernel

def row11 : Row := ⟨7,11,2,5,(377964473010:ℚ)/1000000000000,
  (10488088481702:ℚ)/1000000000000,(1467489009:ℚ)/1000000000000,471⟩

theorem row11_sound : row11.Sound := by decide +kernel

def row12 : Row := ⟨5,12,3,5,(447213595500:ℚ)/1000000000000,
  (11489125293077:ℚ)/1000000000000,(13116648164:ℚ)/1000000000000,22⟩

theorem row12_sound : row12.Sound := by decide +kernel

def row13 : Row := ⟨5,13,3,6,(447213595500:ℚ)/1000000000000,
  (12489995996797:ℚ)/1000000000000,(6126635729:ℚ)/1000000000000,183⟩

theorem row13_sound : row13.Sound := by decide +kernel

def row14 : Row := ⟨5,14,4,6,(447213595500:ℚ)/1000000000000,
  (13490737563233:ℚ)/1000000000000,(9760439615:ℚ)/1000000000000,291⟩

theorem row14_sound : row14.Sound := by decide +kernel

def row15 : Row := ⟨5,15,3,7,(447213595500:ℚ)/1000000000000,
  (14491376746190:ℚ)/1000000000000,(1323484686:ℚ)/1000000000000,385⟩

theorem row15_sound : row15.Sound := by decide +kernel

def row16 : Row := ⟨5,16,5,7,(447213595500:ℚ)/1000000000000,
  (15491933384830:ℚ)/1000000000000,(6335913777:ℚ)/1000000000000,461⟩

theorem row16_sound : row16.Sound := by decide +kernel

def row17 : Row := ⟨5,17,4,8,(447213595500:ℚ)/1000000000000,
  (16492422502471:ℚ)/1000000000000,(968503735:ℚ)/1000000000000,517⟩

theorem row17_sound : row17.Sound := by decide +kernel

def row18 : Row := ⟨5,18,5,8,(447213595500:ℚ)/1000000000000,
  (17492855684536:ℚ)/1000000000000,(1349018730:ℚ)/1000000000000,567⟩

theorem row18_sound : row18.Sound := by decide +kernel

def row19 : Row := ⟨5,19,5,9,(447213595500:ℚ)/1000000000000,
  (18493242008907:ℚ)/1000000000000,(620790060:ℚ)/1000000000000,597⟩

theorem row19_sound : row19.Sound := by decide +kernel

def row20 : Row := ⟨5,20,6,9,(447213595500:ℚ)/1000000000000,
  (19493588689618:ℚ)/1000000000000,(804581129:ℚ)/1000000000000,629⟩

theorem row20_sound : row20.Sound := by decide +kernel

def row21 : Row := ⟨5,21,5,10,(447213595500:ℚ)/1000000000000,
  (20493901531920:ℚ)/1000000000000,(130874034:ℚ)/1000000000000,645⟩

theorem row21_sound : row21.Sound := by decide +kernel

def row22 : Row := ⟨5,22,7,10,(447213595500:ℚ)/1000000000000,
  (21494185260205:ℚ)/1000000000000,(456929033:ℚ)/1000000000000,663⟩

theorem row22_sound : row22.Sound := by decide +kernel

def certifiedRows : List Row := [row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22]

theorem sound_on_certifiedRows {r : Row} (h : r ∈ certifiedRows) : r.Sound := by
  simp only [certifiedRows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row8_sound
  · exact row9_sound
  · exact row10_sound
  · exact row11_sound
  · exact row12_sound
  · exact row13_sound
  · exact row14_sound
  · exact row15_sound
  · exact row16_sound
  · exact row17_sound
  · exact row18_sound
  · exact row19_sound
  · exact row20_sound
  · exact row21_sound
  · exact row22_sound

theorem certified_n {n : ℕ} (hlo : 8 ≤ n) (hhi : n ≤ 22) :
    ∃ r ∈ certifiedRows, r.n = n ∧ r.q = (if n < 12 then 7 else 5) ∧ r.Sound := by
  have hn : n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨row8, by simp [certifiedRows], rfl, rfl, row8_sound⟩
  · exact ⟨row9, by simp [certifiedRows], rfl, rfl, row9_sound⟩
  · exact ⟨row10, by simp [certifiedRows], rfl, rfl, row10_sound⟩
  · exact ⟨row11, by simp [certifiedRows], rfl, rfl, row11_sound⟩
  · exact ⟨row12, by simp [certifiedRows], rfl, rfl, row12_sound⟩
  · exact ⟨row13, by simp [certifiedRows], rfl, rfl, row13_sound⟩
  · exact ⟨row14, by simp [certifiedRows], rfl, rfl, row14_sound⟩
  · exact ⟨row15, by simp [certifiedRows], rfl, rfl, row15_sound⟩
  · exact ⟨row16, by simp [certifiedRows], rfl, rfl, row16_sound⟩
  · exact ⟨row17, by simp [certifiedRows], rfl, rfl, row17_sound⟩
  · exact ⟨row18, by simp [certifiedRows], rfl, rfl, row18_sound⟩
  · exact ⟨row19, by simp [certifiedRows], rfl, rfl, row19_sound⟩
  · exact ⟨row20, by simp [certifiedRows], rfl, rfl, row20_sound⟩
  · exact ⟨row21, by simp [certifiedRows], rfl, rfl, row21_sound⟩
  · exact ⟨row22, by simp [certifiedRows], rfl, rfl, row22_sound⟩

end FqMonicThreeCutoff

end

section

namespace FqMonicThreeCutoff

theorem evenBase :
    (4 * 22 * (12 - 1) : ℚ) / 5^5 = 968/3125 ∧ 968/3125 < (36/100 : ℚ) := by
  decide +kernel

theorem oddBase :
    (4 * 23 * (13 - 1) : ℚ) / 5^5 = 1104/3125 ∧ 1104/3125 < (36/100 : ℚ) := by
  decide +kernel

theorem smallTailBases :
    (70/100 : ℚ) < singularLower 5 ∧
    (8 * 22 * 12 : ℚ) / 5^22 < 1/1000 ∧
    (9 : ℚ) / (16 * 5^11) < 1/1000 ∧
    (3/2 : ℚ) * 22 * (447213595500/1000000000000) / 5^10 + 3 * 23 / 5^11 < 1/1000 := by
  decide +kernel

theorem upwardSqrtFive :
    (0 : ℚ) ≤ 447213595500/1000000000000 ∧
    (1/5 : ℚ) ≤ (447213595500/1000000000000)^2 := by
  decide +kernel

theorem tailRatios :
    (((24*12)/(22*11))^2 : ℚ) < 5 ∧
    ((23/22)*(13/12)/5 : ℚ) < 1 ∧
    ((24/22)^2 : ℚ) < 5 := by
  decide +kernel

theorem residualTailSafety :
    (36/100 : ℚ) + 3*(1/1000) < 70/100 := by
  decide +kernel

end FqMonicThreeCutoff

end

section

namespace FqMonicThreeCutoff

theorem interiorPayment {n m x l v : ℝ}
    (hn : 0 ≤ n) (hx : 0 ≤ x) (hl : 0 < l) :
    l * (m - x) + v * Real.sqrt (n * x) ≤ m*l + n*v^2/(4*l) := by
  have hls : 0 < 4 * l := by positivity
  apply (mul_le_mul_iff_of_pos_left hls).mp
  have hs : 0 ≤ (2*l*Real.sqrt x - v*Real.sqrt n)^2 := sq_nonneg _
  have he : (2*l*Real.sqrt x - v*Real.sqrt n)^2 =
      4*l*(m*l) + n*v^2 - 4*l*(l*(m-x) + v*Real.sqrt (n*x)) := by
    rw [Real.sqrt_mul hn]
    calc
      _ = 4*l^2*(Real.sqrt x)^2 - 4*l*v*Real.sqrt n*Real.sqrt x + v^2*(Real.sqrt n)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hx, Real.sq_sqrt hn]; ring
  rw [he] at hs
  have hr : (4*l)*(m*l + n*v^2/(4*l)) = 4*l*(m*l) + n*v^2 := by
    field_simp [hl.ne']
  rw [hr]
  linarith

theorem endpointPayment {n m x l v : ℝ}
    (hn : 0 < n) (hx : 0 ≤ x) (hm : x ≤ m)
    (hl : 0 ≤ l) (hv : 0 ≤ v) (hbranch : 4*m*l^2 ≤ n*v^2) :
    l * (m - x) + v * Real.sqrt (n * x) ≤ v * Real.sqrt (n * m) := by
  let A := Real.sqrt (n*x)
  let B := Real.sqrt (n*m)
  have hA : A^2 = n*x := Real.sq_sqrt (mul_nonneg hn.le hx)
  have hB : B^2 = n*m := Real.sq_sqrt (mul_nonneg hn.le (hx.trans hm))
  have hAB : A ≤ B := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hm hn.le)
  have hcoef : 2*l*B ≤ n*v := by
    apply (sq_le_sq₀ (mul_nonneg (mul_nonneg (by norm_num) hl) (Real.sqrt_nonneg _))
      (mul_nonneg hn.le hv)).mp
    calc
      _ = 4*l^2*B^2 := by ring
      _ = n*(4*m*l^2) := by rw [hB]; ring
      _ ≤ n*(n*v^2) := mul_le_mul_of_nonneg_left hbranch hn.le
      _ = _ := by ring
  have hsum : l*(B+A) ≤ n*v := by
    calc
      _ ≤ l*(B+B) := mul_le_mul_of_nonneg_left (by linarith only [hAB]) hl
      _ = 2*l*B := by ring
      _ ≤ _ := hcoef
  have hp : (B+A)*(B-A) = n*(m-x) := by
    calc
      _ = B^2-A^2 := by ring
      _ = _ := by rw [hA,hB]; ring
  have hb : n*(l*(m-x)) ≤ n*(v*(B-A)) := by
    calc
      _ = l*((B+A)*(B-A)) := by rw [hp]; ring
      _ = (l*(B+A))*(B-A) := by ring
      _ ≤ (n*v)*(B-A) := mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hAB)
      _ = _ := by ring
  have hh := (mul_le_mul_iff_of_pos_left hn).mp hb
  change l*(m-x)+v*A ≤ v*B
  rw [mul_sub] at hh
  linarith

theorem Row.firstErrorDominates {r : Row} (h : r.Sound) {x : ℝ}
    (hx : 0 ≤ x) (hm : x ≤ (r.m : ℝ)) :
    (r.lambda : ℝ) * ((r.m : ℝ) - x) + (r.nu : ℝ) * Real.sqrt ((r.n : ℝ) * x) ≤
      (r.firstError : ℝ) := by
  have hkeep := h
  obtain ⟨_, hn, _, _, _, _, _, _, _, _, _, hl, hv, _⟩ := h
  have hnR : 0 < (r.n : ℝ) := by exact_mod_cast (show 0 < r.n by omega)
  have hlR : 0 < (r.lambda : ℝ) := Rat.cast_pos.mpr hl
  have hvR : 0 ≤ (r.nu : ℝ) := Rat.cast_nonneg.mpr hv
  unfold Row.firstError
  dsimp only
  split_ifs with hb
  · rw [Rat.cast_mul]
    have hR : 4*(r.m : ℝ)*(r.lambda : ℝ)^2 ≤ (r.n : ℝ)*(r.nu : ℝ)^2 := by
      have hc : ((4 * (r.m : ℚ) * r.lambda^2 : ℚ) : ℝ) ≤
          (((r.n : ℚ) * r.nu^2 : ℚ) : ℝ) := Rat.cast_le.mpr hb
      push_cast at hc
      exact hc
    have hr : Real.sqrt ((r.n : ℝ)*(r.m : ℝ)) ≤ (r.mixedRootUpper : ℝ) := by
      simpa only [Rat.cast_mul, Rat.cast_natCast] using r.upperMixedRoot hkeep
    exact (endpointPayment hnR hx hm hlR.le hvR hR).trans
      (mul_le_mul_of_nonneg_left hr hvR)
  · push_cast
    exact interiorPayment hnR.le hx hlR

theorem Row.firstErrorDominatesBounds {r : Row} (h : r.Sound) {x l v : ℝ}
    (hx : 0 ≤ x) (hm : x ≤ (r.m : ℝ))
    (hl : l ≤ (r.lambda : ℝ)) (hv : v ≤ (r.nu : ℝ)) :
    l * ((r.m : ℝ) - x) + v * Real.sqrt ((r.n : ℝ) * x) ≤
      (r.firstError : ℝ) := by
  exact (add_le_add (mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hm))
    (mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg _))).trans (r.firstErrorDominates h hx hm)

theorem Row.boundDominates {r : Row} (h : r.Sound) (q d l k : ℕ)
    (hq : r.q ≤ q) (hk : k ≤ d+l) (hd : d+l ≤ r.m) :
    ((d+l-1 : ℕ) : ℝ) * Real.sqrt ((q : ℝ)^(d+l-k)/(q : ℝ)^r.m) +
        ((2*d : ℕ) : ℝ)/(q : ℝ)^r.m ≤
      (r.bound d l k : ℝ) := by
  have hq0 : 0 < (r.q : ℝ) := by exact_mod_cast (show 0 < r.q from (by omega : 0 < 5) |>.trans_le h.1)
  have hqq : (r.q : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have qp : 0 < (q : ℝ) := hq0.trans_le hqq
  have hpow : (q : ℝ)^r.m = (q : ℝ)^(d+l-k) * (q : ℝ)^(r.m-d-l+k) := by
    have he : r.m = (d+l-k)+(r.m-d-l+k) := by omega
    exact (congrArg ((q : ℝ)^·) he).trans (pow_add _ _ _)
  have hratio : (q : ℝ)^(d+l-k)/(q : ℝ)^r.m = 1/(q : ℝ)^(r.m-d-l+k) := by
    rw [hpow, ← div_div, div_self (pow_ne_zero _ qp.ne')]
  simp only [Row.bound, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]
  rw [hratio]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (r.upperHalfPowerForLargerBase h q _ hq) (by positivity)
  · exact div_le_div_of_nonneg_left (by positivity) (pow_pos hq0 r.m)
      (pow_le_pow_left₀ hq0.le hqq r.m)

end FqMonicThreeCutoff

end

section

namespace FqMonicThreeCutoff

def tailJ (m : ℕ) : ℕ := m - m/2 + 1

noncomputable def leadingTail (m : ℕ) : ℝ :=
  4*(m : ℝ)*((tailJ m - 1 : ℕ) : ℝ) * Real.sqrt (1/(5 : ℝ)^(m-tailJ m))

private theorem fiveSqrtStep (e : ℕ) :
    Real.sqrt (1/(5 : ℝ)^(e+1)) = Real.sqrt (1/(5 : ℝ)^e) / Real.sqrt 5 := by
  rw [pow_succ, ← div_div, Real.sqrt_div (by positivity)]

private theorem leadingRatio {m t : ℝ} (hm : 22 ≤ m) (ht : 11 ≤ t) :
    (m+2)*(t+1) / Real.sqrt 5 ≤ m*t := by
  have hm' : 0 ≤ m := by linarith
  have ht' : 0 ≤ t := by linarith
  have hm2 : m+2 ≤ 24*m/22 := by linarith
  have ht2 : t+1 ≤ 12*t/11 := by linarith
  have hpSq : (((24*12)/(22*11))^2 : ℝ) ≤ 5 := by
    have hc : ((((24*12)/(22*11))^2 : ℚ) : ℝ) ≤ ((5 : ℚ) : ℝ) :=
      Rat.cast_le.mpr tailRatios.1.le
    push_cast at hc
    exact hc
  have hp : ((24*12)/(22*11) : ℝ) ≤ Real.sqrt 5 := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    exact hpSq
  apply (div_le_iff₀ (Real.sqrt_pos.2 (by positivity))).2
  calc
    (m+2)*(t+1) ≤ (24*m/22)*(12*t/11) :=
      mul_le_mul hm2 ht2 (by positivity) (by positivity)
    _ = ((24*12)/(22*11))*(m*t) := by ring
    _ ≤ Real.sqrt 5*(m*t) := mul_le_mul_of_nonneg_right hp (mul_nonneg hm' ht')
    _ = _ := by ring

theorem leadingTailStep {m : ℕ} (hm : 22 ≤ m) : leadingTail (m+2) ≤ leadingTail m := by
  have ht : 11 ≤ tailJ m - 1 := by unfold tailJ; omega
  have hj : tailJ (m+2) = tailJ m+1 := by unfold tailJ; omega
  have hcoeff : tailJ (m+2)-1 = (tailJ m-1)+1 := by omega
  have he : (m+2) - tailJ (m+2) = (m-tailJ m)+1 := by
    have hjm : tailJ m ≤ m := by unfold tailJ; omega
    omega
  unfold leadingTail
  rw [hcoeff, he, fiveSqrtStep]
  push_cast
  let t : ℝ := ((tailJ m - 1 : ℕ) : ℝ)
  let R := Real.sqrt (1/(5 : ℝ)^(m-tailJ m))
  have htR : (11 : ℝ) ≤ t := by
    change (11 : ℝ) ≤ ((tailJ m - 1 : ℕ) : ℝ)
    exact_mod_cast ht
  have hmR : (22 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  change 4*((m : ℝ)+2)*(t+1)*(R/Real.sqrt 5) ≤ 4*(m : ℝ)*t*R
  calc
    _ = (4*R)*(((m : ℝ)+2)*(t+1)/Real.sqrt 5) := by ring
    _ ≤ (4*R)*((m : ℝ)*t) := mul_le_mul_of_nonneg_left (leadingRatio hmR htR) (by
      dsimp [R]
      positivity)
    _ = _ := by ring

theorem leadingTailEvenBase : leadingTail 22 < (36/100 : ℝ) := by
  have hp : (1/(5 : ℝ)^10) = (1/3125 : ℝ)^2 := by norm_num
  have hs : Real.sqrt (1/(5 : ℝ)^10) = (1/3125 : ℝ) := by
    rw [hp, Real.sqrt_sq (by positivity)]
  simp only [leadingTail, tailJ, show 22/2 = 11 by decide,
    show 22-(22-11+1)=10 by decide, show 22-11+1-1=11 by decide, hs]
  have h : (4*22*11 : ℚ) * (1/3125) < 36/100 := by
    rw [show (4*22*11 : ℚ) * (1/3125) = 968/3125 by norm_num]
    exact evenBase.2
  have hc : (((4*22*11 : ℚ) * (1/3125) : ℚ) : ℝ) < ((36/100 : ℚ) : ℝ) :=
    Rat.cast_lt.mpr h
  push_cast at hc
  exact hc

theorem leadingTailOddBase : leadingTail 23 < (36/100 : ℝ) := by
  have hp : (1/(5 : ℝ)^10) = (1/3125 : ℝ)^2 := by norm_num
  have hs : Real.sqrt (1/(5 : ℝ)^10) = (1/3125 : ℝ) := by
    rw [hp, Real.sqrt_sq (by positivity)]
  simp only [leadingTail, tailJ, show 23/2 = 11 by decide,
    show 23-(23-11+1)=10 by decide, show 23-11+1-1=12 by decide, hs]
  have h : (4*23*12 : ℚ) * (1/3125) < 36/100 := by
    rw [show (4*23*12 : ℚ) * (1/3125) = 1104/3125 by norm_num]
    exact oddBase.2
  have hc : (((4*23*12 : ℚ) * (1/3125) : ℚ) : ℝ) < ((36/100 : ℚ) : ℝ) :=
    Rat.cast_lt.mpr h
  push_cast at hc
  exact hc

theorem leadingTailBound (m : ℕ) (hm : 22 ≤ m) : leadingTail m < (36/100 : ℝ) := by
  induction m using Nat.strong_induction_on with | _ m ih =>
  by_cases h22 : m = 22
  · subst m
    exact leadingTailEvenBase
  by_cases h23 : m = 23
  · subst m
    exact leadingTailOddBase
  have hge : 22 ≤ m-2 := by omega
  have hlt : m-2 < m := by omega
  have he : m-2+2 = m := by omega
  rw [← he]
  exact (leadingTailStep hge).trans_lt (ih (m-2) hlt hge)

end FqMonicThreeCutoff

end

section

namespace FqMonicThreeCutoff

noncomputable def bulkError (m q : ℕ) : ℝ :=
  4*(m : ℝ)*((tailJ m - 1 : ℕ) : ℝ)*Real.sqrt (1/(q : ℝ)^(m-tailJ m)) +
    8*(m : ℝ)*(tailJ m : ℝ)/(q : ℝ)^m

noncomputable def omittedCentres (m q : ℕ) : ℝ :=
  9/(4*((q : ℝ)-1)*(q : ℝ)^(m/2))

noncomputable def powerError (m q : ℕ) : ℝ :=
  (3/2)*(m : ℝ)*Real.sqrt (1/(q : ℝ)^(m-1)) +
    3*((m : ℝ)+1)*Real.sqrt (1/(q : ℝ)^m)

private theorem reciprocalPowMono {q : ℕ} (hq : 5 ≤ q) (e : ℕ) :
    1/(q : ℝ)^e ≤ 1/(5 : ℝ)^e := by
  have hqR : (5 : ℝ) ≤ q := by exact_mod_cast hq
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hqR e)

private noncomputable def exceptionalFive (m : ℕ) : ℝ :=
  8*(m : ℝ)*(tailJ m : ℝ)/(5 : ℝ)^m

private theorem exceptionalFiveStep (m : ℕ) (hm : 22 ≤ m) :
    exceptionalFive (m+1) ≤ exceptionalFive m := by
  have hJ : tailJ (m+1) ≤ tailJ m + 1 := by unfold tailJ; omega
  have hJpos : 1 ≤ tailJ m := by unfold tailJ; omega
  have hJR : (tailJ (m+1) : ℝ) ≤ 2 * (tailJ m : ℝ) := by
    have hnat : tailJ (m+1) ≤ 2*tailJ m := by omega
    exact_mod_cast hnat
  have hmR : (m : ℝ)+1 ≤ 2*(m : ℝ) := by
    have hh : (m+1 : ℕ) ≤ 2*m := by omega
    exact_mod_cast hh
  unfold exceptionalFive
  rw [pow_succ]
  push_cast
  rw [div_mul_eq_div_div]
  calc
    _ ≤ (8*(2*(m : ℝ))*(2*(tailJ m : ℝ))/(5 : ℝ)^m)/5 := by
      gcongr
    _ ≤ _ := by
      have hn : 0 ≤ ((m : ℝ)*(tailJ m : ℝ))/(5 : ℝ)^m := by positivity
      calc
        _ = (32/5) * (((m : ℝ)*(tailJ m : ℝ))/(5 : ℝ)^m) := by ring
        _ ≤ 8 * (((m : ℝ)*(tailJ m : ℝ))/(5 : ℝ)^m) :=
          mul_le_mul_of_nonneg_right (by norm_num) hn
        _ = _ := by ring

private theorem exceptionalFiveBound (m : ℕ) (hm : 22 ≤ m) :
    exceptionalFive m < 1/1000 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
      by_cases he : m = 22
      · subst m
        have hc : (((8*22*12 : ℚ)/5^22 : ℚ) : ℝ) < ((1/1000 : ℚ) : ℝ) :=
          Rat.cast_lt.mpr smallTailBases.2.1
        push_cast at hc
        change (8*(22 : ℝ)*((tailJ 22 : ℕ) : ℝ))/(5 : ℝ)^22 < 1/1000
        rw [show tailJ 22 = 12 by decide]
        exact hc
      · have hge : 22 ≤ m-1 := by omega
        have hlt : m-1 < m := by omega
        have hh : m-1+1=m := by omega
        rw [← hh]
        exact (exceptionalFiveStep (m-1) hge).trans_lt (ih (m-1) hlt hge)

theorem bulkErrorBound (m q : ℕ) (hm : 22 ≤ m) (hq : 5 ≤ q) :
    bulkError m q < 361/1000 := by
  have hroot := Real.sqrt_le_sqrt (reciprocalPowMono hq (m-tailJ m))
  have hlead :
      4*(m : ℝ)*((tailJ m-1 : ℕ) : ℝ)*Real.sqrt (1/(q : ℝ)^(m-tailJ m)) ≤
        leadingTail m := mul_le_mul_of_nonneg_left hroot (by positivity)
  have hrest : 8*(m : ℝ)*(tailJ m : ℝ)/(q : ℝ)^m ≤ exceptionalFive m := by
    unfold exceptionalFive
    simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left (reciprocalPowMono hq m)
        (show 0 ≤ 8*(m : ℝ)*(tailJ m : ℝ) by positivity)
  unfold bulkError
  linarith only [hlead, hrest, leadingTailBound m hm, exceptionalFiveBound m hm]

theorem omittedCentresBound (m q : ℕ) (hm : 22 ≤ m) (hq : 5 ≤ q) :
    omittedCentres m q < 1/1000 := by
  have hqR : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have hpow : (5 : ℝ)^11 ≤ (q : ℝ)^(m/2) :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (show 11 ≤ m/2 by omega)).trans
      (pow_le_pow_left₀ (by positivity) hqR _)
  have hd : (16 : ℝ)*5^11 ≤ 4*((q : ℝ)-1)*(q : ℝ)^(m/2) :=
    mul_le_mul (by linarith) hpow (by positivity) (by linarith)
  have hc : (((9 : ℚ)/(16*5^11) : ℚ) : ℝ) < ((1/1000 : ℚ) : ℝ) :=
    Rat.cast_lt.mpr smallTailBases.2.2.1
  push_cast at hc
  unfold omittedCentres
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hd).trans_lt hc

private theorem scaledSqrtFiveStep {x y : ℝ} (hx : 0 ≤ x) (hxy : y ≤ 2*x) (k : ℕ) :
    y*Real.sqrt (1/(5 : ℝ)^(k+1)) ≤ x*Real.sqrt (1/(5 : ℝ)^k) := by
  have h2 : (2 : ℝ) ≤ Real.sqrt 5 := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    norm_num
  rw [pow_succ, ← div_div, Real.sqrt_div (by positivity)]
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (Real.sqrt_pos.2 (by positivity))).2
  calc
    _ ≤ (2*x)*Real.sqrt (1/(5 : ℝ)^k) := mul_le_mul_of_nonneg_right hxy (Real.sqrt_nonneg _)
    _ = (x*Real.sqrt (1/(5 : ℝ)^k))*2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

private theorem powerErrorFiveStep (m : ℕ) (hm : 22 ≤ m) :
    powerError (m+1) 5 ≤ powerError m 5 := by
  have hfirst : (m+1)-1 = (m-1)+1 := by omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  unfold powerError
  rw [hfirst]
  push_cast
  have h1 := scaledSqrtFiveStep (x := (m : ℝ)) (y := (m : ℝ)+1)
    (by positivity) (by linarith) (m-1)
  have h2 := scaledSqrtFiveStep (x := (m : ℝ)+1) (y := (m : ℝ)+1+1)
    (by positivity) (by linarith) m
  simpa only [mul_assoc] using add_le_add
    (mul_le_mul_of_nonneg_left h1 (show 0 ≤ (3/2 : ℝ) by positivity))
    (mul_le_mul_of_nonneg_left h2 (show 0 ≤ (3 : ℝ) by positivity))

private theorem powerErrorFiveBase : powerError 22 5 < 1/1000 := by
  have hr21 := Row.upperHalfPower row12_sound 21
  have hr22 := Row.upperHalfPower row12_sound 22
  have hh21 : row12.halfUpper 21 = (447213595500/1000000000000 : ℚ)/5^10 := by decide +kernel
  have hh22 : row12.halfUpper 22 = (1 : ℚ)/5^11 := by decide +kernel
  rw [hh21] at hr21
  rw [hh22] at hr22
  change Real.sqrt (1/(5 : ℝ)^21) ≤ (((447213595500/1000000000000 : ℚ)/5^10 : ℚ) : ℝ) at hr21
  change Real.sqrt (1/(5 : ℝ)^22) ≤ (((1 : ℚ)/5^11 : ℚ) : ℝ) at hr22
  have hc : ((((3/2 : ℚ)*22*(447213595500/1000000000000)/5^10+3*23/5^11 : ℚ)) : ℝ) <
      ((1/1000 : ℚ) : ℝ) := Rat.cast_lt.mpr smallTailBases.2.2.2
  push_cast at hr21 hr22 hc
  change (3/2)*(22 : ℝ)*Real.sqrt (1/(5 : ℝ)^21)+3*(22+1)*Real.sqrt (1/(5 : ℝ)^22) <
    1/1000
  linarith only [hr21, hr22, hc]

private theorem powerErrorFiveBound (m : ℕ) (hm : 22 ≤ m) : powerError m 5 < 1/1000 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
      by_cases he : m = 22
      · subst m
        exact powerErrorFiveBase
      · have hge : 22 ≤ m-1 := by omega
        have hlt : m-1 < m := by omega
        have hh : m-1+1=m := by omega
        rw [← hh]
        exact (powerErrorFiveStep (m-1) hge).trans_lt (ih (m-1) hlt hge)

theorem powerErrorBound (m q : ℕ) (hm : 22 ≤ m) (hq : 5 ≤ q) :
    powerError m q < 1/1000 := by
  apply lt_of_le_of_lt _ (powerErrorFiveBound m hm)
  unfold powerError
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (reciprocalPowMono hq (m-1))) (by positivity))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (reciprocalPowMono hq m)) (by positivity))

end FqMonicThreeCutoff

end

section

namespace FqMonicThreeCutoff

theorem singularLowerUniform (q : ℕ) (hq : 5 ≤ q) :
    (70/100 : ℝ) < (singularLower q : ℝ) := by
  by_cases he : q = 5
  · subst q
    have hc : ((70/100 : ℚ) : ℝ) < (singularLower 5 : ℝ) :=
      Rat.cast_lt.mpr smallTailBases.1
    push_cast at hc
    exact hc
  let x : ℝ := q
  have hx : 6 ≤ x := by
    change (6 : ℝ) ≤ (q : ℝ)
    exact_mod_cast (show 6 ≤ q by omega)
  have hxsub : 0 < x-1 := by linarith
  have hxs : 0 < (x-1)^2 := pow_pos hxsub 2
  have hden : 0 < 2*(x^2-1)^2*(x-1) := by
    have hh : 0 < x^2-1 := by nlinarith [sq_nonneg (x-6)]
    exact mul_pos (mul_pos (by norm_num) (pow_pos hh 2)) hxsub
  have hfrac : x/(x-1)^2 ≤ 6/25 := by
    apply (div_le_iff₀ hxs).2
    nlinarith [mul_nonneg (show 0 ≤ x-6 by linarith) (show 0 ≤ 6*x-1 by linarith)]
  have hxinv : 1/(x-1)^2 ≤ 1/25 := by
    apply (div_le_iff₀ hxs).2
    nlinarith [sq_nonneg (x-6)]
  have hfirst : 19/25 ≤ (1-1/(x-1)^2)^q := by
    have hb := one_add_mul_le_pow (a := -(1/(x-1)^2)) (by linarith only [hxinv]) q
    change 1+x*(-(1/(x-1)^2)) ≤ (1+(-(1/(x-1)^2)))^q at hb
    rw [← sub_eq_add_neg] at hb
    have hh : 1 + x * -(1 / (x-1)^2) = 1-x/(x-1)^2 := by ring
    rw [hh] at hb
    exact (show (19/25 : ℝ) ≤ 1-x/(x-1)^2 by linarith only [hfrac]).trans hb
  have hnd : x^3 ≤ (x^2-1)^2/(x-1) := by
    apply (le_div_iff₀ (show 0 < x-1 by linarith)).2
    have ht : 0 ≤ x^2-x-1 := by nlinarith [sq_nonneg (x-6)]
    nlinarith [mul_nonneg ht (sq_nonneg (x-1))]
  have hsmall : x^3/(2*(x^2-1)^2*(x-1)) ≤ 1/50 := by
    have hpositive : 0 < (x - 1) := by linarith
    have hb : x^3*(x-1) ≤ (x^2-1)^2 := (le_div_iff₀ hpositive).mp hnd
    have hc := mul_le_mul_of_nonneg_right hb (show 0 ≤ x-1 by linarith)
    have hSq : (25 : ℝ) ≤ (x-1)^2 := by nlinarith [sq_nonneg (x-6)]
    have hd := mul_le_mul_of_nonneg_left hSq (show 0 ≤ x^3 by positivity)
    apply (div_le_iff₀ hden).2
    nlinarith
  have hsecond : 49/50 ≤ 1-x^3/(2*(x^2-1)^2*(x-1)) := by linarith only [hsmall]
  unfold singularLower
  push_cast
  change (70/100 : ℝ) < (1-1/(x-1)^2)^q * (1-x^3/(2*(x^2-1)^2*(x-1)))
  exact (show (70/100 : ℝ) < (19/25)*(49/50) by norm_num).trans_le
    (mul_le_mul hfirst hsecond (by norm_num) (by linarith only [hfirst]))

theorem completeTailMargin (m q : ℕ) (hm : 22 ≤ m) (hq : 5 ≤ q) :
    (337/1000 : ℝ) <
      (singularLower q : ℝ) - bulkError m q - omittedCentres m q - powerError m q := by
  linarith only [singularLowerUniform q hq, bulkErrorBound m q hm hq,
    omittedCentresBound m q hm hq, powerErrorBound m q hm hq]

end FqMonicThreeCutoff

end

section

namespace FqMonicThreeCutoff

noncomputable def tailEta (m q : ℕ) : ℝ :=
  ((tailJ m - 1 : ℕ) : ℝ)*Real.sqrt (1/(q : ℝ)^(m-tailJ m)) +
    2*(tailJ m : ℝ)/(q : ℝ)^m

theorem bulkErrorEq (m q : ℕ) : bulkError m q = 4*(m : ℝ)*tailEta m q := by
  unfold bulkError tailEta
  ring

theorem localErrorLeTailEta (m q d l k : ℕ) (hm : 22 ≤ m) (hq : 5 ≤ q)
    (hJ : d+l ≤ tailJ m) :
    ((d+l-1 : ℕ) : ℝ)*Real.sqrt ((q : ℝ)^(d+l-k)/(q : ℝ)^m) +
      2*(d : ℝ)/(q : ℝ)^m ≤ tailEta m q := by
  have hqm : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : ∀ e : ℕ, 0 < (q : ℝ)^e := fun e => pow_pos (by linarith) e
  have hJm : tailJ m ≤ m := by unfold tailJ; omega
  have he : tailJ m + (m-tailJ m) = m := by omega
  have hr : (q : ℝ)^(d+l-k)/(q : ℝ)^m ≤ 1/(q : ℝ)^(m-tailJ m) := by
    calc
      _ ≤ (q : ℝ)^(tailJ m)/(q : ℝ)^m := by
        apply div_le_div_of_nonneg_right _ (hp m).le
        exact pow_le_pow_right₀ (show (1 : ℝ) ≤ q by linarith) (by omega)
      _ = _ := by
        have hfactor : (q : ℝ)^m = (q : ℝ)^(tailJ m)*(q : ℝ)^(m-tailJ m) :=
          (congrArg (fun e : ℕ => (q : ℝ)^e) he.symm).trans (pow_add _ _ _)
        rw [hfactor]
        field_simp [ne_of_gt (hp (tailJ m))]
  have hcoef : ((d+l-1 : ℕ) : ℝ) ≤ ((tailJ m - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show d+l-1 ≤ tailJ m - 1 by omega)
  have hd : (d : ℝ) ≤ tailJ m := by exact_mod_cast (show d ≤ tailJ m by omega)
  unfold tailEta
  exact add_le_add (mul_le_mul hcoef (Real.sqrt_le_sqrt hr) (by positivity) (by positivity))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity))

theorem tailCentresMassBound (m q : ℕ) (hm : 22 ≤ m) (hq : 5 ≤ q) :
    ((m/2+1 : ℕ) : ℝ) / (1 - (q : ℝ)/((q : ℝ)-1)^2) ≤ m := by
  have hqm : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < ((q : ℝ)-1)^2 := pow_pos (by linarith) _
  have hfrac : (q : ℝ)/((q : ℝ)-1)^2 ≤ 5/16 := by
    apply (div_le_iff₀ hp).2
    nlinarith only [mul_nonneg (show 0 ≤ (q : ℝ)-5 by linarith)
      (show 0 ≤ 5*(q : ℝ)-1 by linarith)]
  have hmR : (22 : ℝ) ≤ m := by exact_mod_cast hm
  have hmid : 2*(((m/2 : ℕ) : ℝ)) ≤ m := by
    exact_mod_cast (show 2*(m/2) ≤ m by omega)
  apply (div_le_iff₀ (by linarith only [hfrac])).2
  push_cast
  have hmul := mul_le_mul_of_nonneg_left hfrac (show (0 : ℝ) ≤ m by positivity)
  nlinarith only [hmR, hmid, hmul]

end FqMonicThreeCutoff

end
