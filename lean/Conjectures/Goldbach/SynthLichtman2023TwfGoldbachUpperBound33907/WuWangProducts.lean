import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Termination
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Geometry
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Sieve

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Apache-2.0,
PortWangSieveS2SecondCutoffBaseLower/Products.lean at acd786e73c02e7cfeba4e7cda998230a839c7413.
Rebased on the common S1 lemmas for the switched and unswitched sums.
The repeated modules of the other Wang packages are avoided, and the
wider spectral ranges have their own namespaces.
-/

section

/-!
The large-prime factors following a fixed mark have the parity of the
upper Rosser sieve. The fixed mark is always charged to the left factor.
-/
noncomputable section
namespace WangS4.Pack
open Finset WangSieve Dyadic2k.RI WangS1.Split
open WangS1 (bin finalPair finalPair_unique)
open scoped Classical

structure Frame (k D : ℕ) (P : Finset ℕ) : Prop where
  level₂ : 2 ≤ D
  level_cap : D ≤ 2^k
  prime : ∀ p ∈ P, p.Prime
  odd : ∀ p ∈ P, Odd p
  cap : ∀ p ∈ P, (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ)
  cap' : ∀ p ∈ P, p ≤ 2^k

variable {ι : Type*} {v : ι → ℝ} {xs : List ι} {m A : ℝ}
  {e : Bool} {k D r : ℕ} {P : Finset ℕ} {j x : Fin r → ℕ}

structure UpperData (A : ℝ) (v : ι → ℝ) (xs : List ι) : Prop where
  pos : ∀ j : ℕ, 0 ≤ term v xs j
  cap : ∀ j : ℕ, term v xs j ≤ 9/100
  mono : Antitone (term v xs)
  cube : ∀ j : ℕ, Even j → acc v xs j + 3*term v xs j ≤ A
  total : mass v xs ≤ A

theorem UpperData.square (h : UpperData A v xs) (j : ℕ) :
    acc v xs j + 2*term v xs j ≤ A := by
  by_cases he : Even j
  · linarith [h.cube j he,h.pos j]
  cases j with
  | zero => exact False.elim (he (by decide))
  | succ j =>
    have hj : Even j := by rw [Nat.even_add_one] at he; exact of_not_not he
    rw [acc_succ]
    linarith [h.cube j hj,h.mono (Nat.le_succ j)]

theorem UpperData.room (h : UpperData A v xs) : Room v A xs :=
  room_of_prefix h.square

theorem UpperData.of_cube {v : Fin r → ℝ} (hA : 0 ≤ A)
    (hp : ∀ j, 0 ≤ term v (List.finRange r) j)
    (hu : ∀ j, term v (List.finRange r) j ≤ 9/100)
    (hm : Antitone (term v (List.finRange r)))
    (hc : ∀ j, j < r → Even j →
      acc v (List.finRange r) j + 3*term v (List.finRange r) j ≤ A) :
    UpperData A v (List.finRange r) := by
  have hs (j : ℕ) : acc v (List.finRange r) j + 2*term v (List.finRange r) j ≤ A := by
    induction j with
    | zero =>
      rw [acc_zero]
      by_cases h : 0 < r
      · have hh := hc 0 h (by decide)
        rw [acc_zero] at hh
        linarith [hp 0]
      rw [term_out (le_of_not_gt h)]
      simpa
    | succ j ih =>
      by_cases hj : j+1 < r
      · by_cases h : Even (j+1)
        · linarith [hc _ hj h,hp (j+1)]
        have he : Even j := by rw [Nat.even_add_one] at h; exact of_not_not h
        rw [acc_succ]
        linarith [hc _ (by omega) he,hm (Nat.le_succ j)]
      rw [term_out (le_of_not_gt hj),acc_succ]
      linarith [hp j]
  refine ⟨hp,hu,hm,?_,?_⟩
  · intro j he
    by_cases hj : j < r
    · exact hc _ hj he
    have hh := hs j
    rw [term_out (le_of_not_gt hj)] at hh ⊢
    linarith
  have hh := hs r
  rw [term_out le_rfl,acc,List.take_of_length_le (by simp)] at hh
  simpa using hh

theorem weight_eq (hx : x ∈ Fintype.piFinset (fun t => primeBin P (j t))) :
    (fun t => bin k (x t)) = (fun t => tagWeight k (j t)) := by
  funext t
  have hh := (mem_filter.mp (Fintype.mem_piFinset.mp hx t)).2
  rw [bin,tagWeight,hh]

theorem upper_data (hk : (r+2)*100000 ≤ k) (hp : ∀ t, 0 < x t)
    (hA : 0 ≤ A) (hD : (D:ℝ) ≤ (2^k:ℝ)^A) (h : tupleRosserCut D true x) :
    UpperData (A+1/100000) (fun t => bin k (x t)) (List.finRange r) := by
  have hpos (a : ℕ) : 0 ≤ term (fun t => bin k (x t)) (List.finRange r) a := by
    by_cases ha : a < r
    · rw [term_fin ha]; exact bin_nonneg _ _
    rw [term_out (le_of_not_gt ha)]
  refine UpperData.of_cube (by linarith) hpos ?_ ?_ ?_
  · intro a
    by_cases ha : a < r
    · rw [term_fin ha]; exact bin_le _ _
    rw [term_out (le_of_not_gt ha)]; norm_num
  · intro a b hab
    by_cases hb : b < r
    · rw [term_fin hb,term_fin (hab.trans_lt hb)]
      exact WangS1.Split.bin_mono _ (h.1.antitone hab)
    rw [term_out (le_of_not_gt hb)]
    exact hpos a
  intro a ha he
  let t : Fin r := ⟨a,ha⟩
  have ht := h.2.2 t (by simpa [t,Nat.even_add_one])
  have hs : Iic t = initial r (a+1) := by
    ext u
    rw [mem_Iic,mem_initial]
    exact (Nat.lt_succ_iff (m := u.val) (n := a)).symm
  rw [hs] at ht
  have hh := prefix_log_bound hk hp hD _ _ ht
  rw [← acc_fin (show a+1 ≤ r by omega),acc_succ,term_fin ha] at hh
  rw [term_fin ha]
  change acc _ _ _ + 3 * bin k (x t) ≤ _
  linarith

theorem box_data (hk : (r+2)*100000 ≤ k) (hP : ∀ p ∈ P, p.Prime)
    (hA : 0 ≤ A) (hD : (D:ℝ) ≤ (2^k:ℝ)^A)
    (hj : j ∈ boxProfiles P (2^k) r D true) :
    UpperData (A+1/100000) (fun t => tagWeight k (j t)) (List.finRange r) := by
  obtain ⟨x,hx,ht⟩ := (mem_filter.mp hj).2
  rw [← weight_eq hx]
  exact upper_data hk (fun t => (hP _ (mem_filter.mp (Fintype.mem_piFinset.mp hx t)).1).pos)
    hA hD ht

end WangS4.Pack

end
end

section

noncomputable section
namespace WangS4.Pack
open WangS1 WangS1.Split
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

def Bounded (J : ℕ) (f : ArithmeticFunction ℂ) : Prop :=
  ∀ n, ‖f n‖ ≤ (n.divisors.card : ℝ)^J

def Length (k : ℕ) (x : ℝ) (f : ArithmeticFunction ℂ) : Prop :=
  ∀ n, f n ≠ 0 → (n : ℝ) ≤ (2^k:ℝ)^x

def Rough (k : ℕ) (f : ArithmeticFunction ℂ) : Prop :=
  ∀ n, f n ≠ 0 → PrimeSupport (2^k) n

variable {k J K m n : ℕ} {f g : ArithmeticFunction ℂ} {x y : ℝ}

theorem split_mul (h : (f*g) n ≠ 0) :
    ∃ a b, n = a*b ∧ f a ≠ 0 ∧ g b ≠ 0 := by
  rw [convolution_apply] at h
  obtain ⟨a,ha,he⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨a,n/a,(Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)).symm,
    left_ne_zero_of_mul he,right_ne_zero_of_mul he⟩

theorem Bounded.mono (h : Bounded J f) (hle : J ≤ K) : Bounded K f := by
  intro n
  by_cases hn : n = 0
  · subst n; simp
  have hcard : (1 : ℝ) ≤ n.divisors.card := by
    exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr ⟨1, by simp [hn]⟩)
  exact (h n).trans (pow_le_pow_right₀ hcard hle)

theorem Length.mono (h : Length k x f) (hle : x ≤ y) : Length k y f := by
  intro n hn
  exact (h n hn).trans (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hle)

theorem size_mul (ha : (m : ℝ) ≤ (2^k:ℝ)^x) (hb : (n : ℝ) ≤ (2^k:ℝ)^y) :
    ((m*n : ℕ) : ℝ) ≤ (2^k:ℝ)^(x+y) := by
  rw [Nat.cast_mul,Real.rpow_add (by positivity)]
  gcongr

theorem Length.mul (hf : Length k x f) (hg : Length k y g) : Length k (x+y) (f*g) := by
  intro n hn
  obtain ⟨a,b,rfl,ha,hb⟩ := split_mul hn
  exact size_mul (hf a ha) (hg b hb)

theorem support_iff :
    PrimeSupport (2^k) n ↔ 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∉ r3Primes (2^k) := by
  unfold PrimeSupport
  rw [roughMask_apply]
  by_cases hn : n = 0
  · simp [hn]
  simp [hn]

theorem Rough.mul (hf : Rough k f) (hg : Rough k g) : Rough k (f*g) := by
  intro n hn
  obtain ⟨a,b,rfl,ha,hb⟩ := split_mul hn
  obtain ⟨ha',ea⟩ := support_iff.mp (hf a ha)
  obtain ⟨hb',eb⟩ := support_iff.mp (hg b hb)
  apply support_iff.mpr
  exact ⟨Nat.mul_pos ha' hb',fun p hp h => (hp.dvd_mul.mp h).elim (ea p hp) (eb p hp)⟩

theorem one_value (h : (1 : ArithmeticFunction ℂ) n ≠ 0) : n = 1 := by
  by_contra hn
  exact h (ArithmeticFunction.one_apply_ne hn)

theorem length_one (k : ℕ) : Length k 0 1 := by
  intro n hn
  simp [one_value hn]

theorem rough_one (k : ℕ) : Rough k 1 := by
  intro n hn
  rw [one_value hn,support_iff]
  exact ⟨by decide,fun p hp he => False.elim (hp.not_dvd_one he)⟩

variable {r D : ℕ} {P : Finset ℕ} {j : Fin r → ℕ}

structure Rows {ι : Type*} (k : ℕ) (v : ι → ℝ) (g : ι → ArithmeticFunction ℂ) : Prop where
  bounded : ∀ i n, ‖g i n‖ ≤ 1
  size : ∀ i, Length k (v i) (g i)
  rough : ∀ i, Rough k (g i)

theorem rows_of_bin (f : Frame k D P) (hk : 0 < k)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k)) {g : Fin r → ArithmeticFunction ℂ}
    (hg : ∀ i n, ‖g i n‖ ≤ 1 ∧ (g i n ≠ 0 → n ∈ primeBin P (j i))) :
    Rows k (fun i => tagWeight k (j i)) g := by
  refine ⟨fun i n => (hg i n).1,?_,?_⟩
  · intro i n hn
    obtain ⟨hp,he⟩ := mem_filter.mp ((hg i n).2 hn)
    have hh := bin_covers hk (f.cap n hp)
    rw [bin,he] at hh
    exact hh
  intro i n hn
  have hm := (mem_filter.mp ((hg i n).2 hn)).1
  have hp := f.prime _ hm
  refine support_iff.mpr ⟨hp.pos,?_⟩
  intro a ha h
  rw [(Nat.prime_dvd_prime_iff_eq ha hp).mp h]
  exact hrough _ hm

namespace Rows
variable {ι : Type*} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ}
variable (hrows : Rows k v g)
include hrows

theorem rough_list (l : List ι) : Rough k (l.map g).prod := by
  induction l with
  | nil => exact rough_one k
  | cons i l ih => exact (hrows.rough i).mul ih

theorem length_list (l : List ι) : Length k (mass v l) (l.map g).prod := by
  induction l with
  | nil => simpa using length_one k
  | cons i l ih => simpa using (hrows.size i).mul ih

theorem bound_list (l : List ι) : Bounded l.length (l.map g).prod :=
  convolution_box_norm_le_divisors_pow l g hrows.bounded

end Rows
end WangS4.Pack

end
end

section

/-! A whole prime can enter the main factor, enter either side of the
auxiliary pair, or contribute one half of its exponent to each side. -/

noncomputable section
namespace WangS3.Geometry
open WangS1.Split WangS4.Pack
variable {α : Type*} {v : α → ℝ} {xs : List α} {m ν : ℝ}

def Packed (v : α → ℝ) (xs : List α) (m ν : ℝ) : Prop :=
  ∃ q w t u : List α, xs.Perm (q ++ (w ++ (t ++ u))) ∧
    m + mass v q ≤ ν - 135/1000000 ∧
    mass v u + mass v t / 2 ≤ 8305/100000 ∧
    mass v w + mass v t / 2 ≤ max 0 (49997/100000 - ν)

end WangS3.Geometry
end
end

section

noncomputable section
namespace WangS4.Pack
open WangS1 WangS1.Split
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

abbrev Choice := Bool × Bool × Bool

def comp (i : Bool) (z : ℂ) : ℝ := if i then z.im else z.re

def unit (i : Bool) : ℂ := if i then Complex.I else 1

def signed (v : Choice) (z : ℂ) :=
  (z * unit v.1 * unit v.2.1 * unit v.2.2).re

theorem comp_le (i : Bool) (z : ℂ) : |comp i z| ≤ ‖z‖ := by
  cases i
  · exact Complex.abs_re_le_norm _
  exact Complex.abs_im_le_norm _

theorem signed_le (v : Choice) (z : ℂ) : |signed v z| ≤ ‖z‖ := by
  have hu (i : Bool) : ‖unit i‖ = 1 := by cases i <;> simp [unit]
  exact (Complex.abs_re_le_norm _).trans_eq (by simp [hu])

theorem real_triple (z a b c : ℂ) :
    (z * (a * (b*c))).re =
      ∑ v : Choice, signed v z * (comp v.1 a * (comp v.2.1 b * comp v.2.2 c)) := by
  simp only [Choice,Fintype.sum_prod_type,Fintype.sum_bool,signed,unit,comp,ite_true,
    Bool.false_eq_true,ite_false,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im]
  ring

variable {M : ℕ} {f g h : ArithmeticFunction ℂ}

def coord (i : Bool) (f : ArithmeticFunction ℂ) : ArithmeticFunction ℝ where
  toFun n := comp i (f n)
  map_zero' := by cases i <;> simp [comp]

theorem coord_zero (i : Bool) {n : ℕ} (h : coord i f n ≠ 0) : f n ≠ 0 := by
  intro he
  exact h (by cases i <;> simp [coord,comp,he])

theorem coord_le (i : Bool) (hf : Bounded M f) (n : ℕ) :
    |coord i f n| ≤ (n.divisors.card:ℝ)^M := (comp_le i _).trans (hf n)

theorem conv_apply_real (g h : ArithmeticFunction ℝ) (n : ℕ) :
    divisorConvolution g h n = (g*h) n := (convolution_apply _ _ _).symm

end WangS4.Pack
end
end

section

/-!
A trilinear extension of the prime-box Fourier argument used in
FouvryIwaniec1983GoldbachUpperBound34over9.SieveRegions, from
logtrusoul's Dyadic2kLitRiNarrowStripSieve (Apache-2.0). The prime
factors are kept separate until the plan has selected the three lists.
-/

noncomputable section
namespace WangS4.Pack
open WangS1 WangS1.Split
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open scoped Classical

private def point (n : ℕ) (z : ℂ) : ArithmeticFunction ℂ where
  toFun d := if d = n ∧ d ≠ 0 then z else 0
  map_zero' := by simp

private theorem point_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (z w : ℂ) :
    point m z * point n w = point (m*n) (z*w) := by
  ext d
  rw [convolution_apply]
  by_cases hd : d = m*n
  · subst d
    have hm' : m ∈ (m*n).divisors := Nat.mem_divisors.mpr
      ⟨dvd_mul_right _ _, (Nat.mul_pos hm hn).ne'⟩
    rw [sum_eq_single_of_mem m hm' (fun a _ ha => by simp [point,ha])]
    simp [Nat.mul_div_cancel_left _ hm,point,hm.ne',hn.ne']
  refine Eq.trans (sum_eq_zero ?_) (by simp [point,hd])
  intro a ha
  by_cases he : a = m
  · subst a
    have h : d/m ≠ n := fun e => hd (by rw [←e,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)])
    simp [point,h]
  simp [point,he]

private theorem point_prod {ι : Type*} (S : Finset ι) (x : ι → ℕ) (z : ι → ℂ)
    (hx : ∀ i ∈ S, 0 < x i) :
    ∏ i ∈ S, point (x i) (z i) = point (∏ i ∈ S, x i) (∏ i ∈ S, z i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    ext d
    simp only [ArithmeticFunction.one_apply,point]
    split <;> simp_all
  | insert i S hi ih =>
    have h := fun j (hj : j ∈ S) => hx j (mem_insert_of_mem hj)
    rw [prod_insert hi,prod_insert hi,prod_insert hi,ih h,point_mul
      (hx i (mem_insert_self ..)) (prod_pos h)]

private theorem sum_eval {ι : Type*} (S : Finset ι) (f : ι → ArithmeticFunction ℂ) (n : ℕ) :
    (∑ i ∈ S, f i) n = ∑ i ∈ S, f i n := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [sum_insert hi,sum_insert hi,add_apply,ih]

private def row (S : Finset ℕ) (c : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ∑ p ∈ S, point p (c p)

private theorem row_apply (S : Finset ℕ) (c : ℕ → ℂ) (n : ℕ) :
    row S c n = if n ∈ S ∧ n ≠ 0 then c n else 0 := by
  rw [row,sum_eval]
  by_cases hn : n ∈ S
  · rw [sum_eq_single_of_mem n hn (fun p _ hp => by simp [point,Ne.symm hp])]
    simp [point,hn]
  rw [sum_eq_zero (fun p hp => by simp [point,show n ≠ p from fun h => hn (h ▸ hp)])]
  simp [hn]

private theorem row_prod {r : ℕ} (S : Fin r → Finset ℕ) (c : Fin r → ℕ → ℂ)
    (hp : ∀ i p, p ∈ S i → 0 < p) (n : ℕ) :
    (∏ i, row (S i) (c i)) n =
      ∑ x ∈ Fintype.piFinset S, (∏ i, c i (x i)) * (if n = ∏ i, x i then 1 else 0) := by
  unfold row
  rw [prod_univ_sum,sum_eval]
  refine sum_congr rfl fun x hx => ?_
  have h (i : Fin r) (_ : i ∈ univ) : 0 < x i := hp i _ (Fintype.mem_piFinset.mp hx i)
  rw [point_prod univ x (fun i => c i (x i)) h]
  by_cases hn : n = ∏ i, x i
  · simp [point,hn,(prod_pos h).ne']
  simp [point,hn]

variable {r k D : ℕ} {P : Finset ℕ} {j : Fin r → ℕ}

abbrev Grid (k r : ℕ) := RosserRow r → ZMod (rosserGridModulus (2^k) r)

theorem fourier_tuple (h₂ : 2 ≤ D) (hD : D ≤ 2^k) (hP : ∀ p ∈ P, p.Prime)
    (hP' : ∀ p ∈ P, p ≤ 2^k) (t : Bool) (j : Fin r → ℕ) :
    ∃ (w : Grid k r → ℂ) (g : Grid k r → Fin r → ArithmeticFunction ℂ),
      (∑ a, ‖w a‖) ≤ (3 + 2 * Real.log (rosserGridModulus (2^k) r)) ^ Fintype.card (RosserRow r) ∧
      (∀ a i n, ‖g a i n‖ ≤ 1 ∧ (g a i n ≠ 0 → n ∈ primeBin P (j i))) ∧
      ∀ d, rosserBoxCount P j D t d = ∑ a, w a * (∏ i, g a i) d := by
  let H := 2^k
  let U := rosserGridScale H r
  let T := rowCutoff H D U (r := r)
  let v := rowCoordinate H U t (r := r)
  let S (i : Fin r) := primeBin P (j i)
  have hp (i p) (hm : p ∈ S i) : 0 < p ∧ p ≤ H :=
    ⟨(hP _ (mem_filter.mp hm).1).pos,hP' _ (mem_filter.mp hm).1⟩
  obtain ⟨ht,hv⟩ := rosser_grid_size (r := r) (h₂.trans hD)
    h₂ hD t
  obtain ⟨w,hw,hw'⟩ := multiple_box_cuts (ι := Fin r) T ht
  let c (a : Grid k r) (i : Fin r) (p : ℕ) := ∏ t, boxPhase (a t) (v t i p)
  let g (a : Grid k r) (i : Fin r) := row (S i) (c a i)
  refine ⟨w,g,hw,?_,?_⟩
  · intro a i n
    rw [show g a i = row (S i) (c a i) from rfl,row_apply]
    split
    · rename_i h
      exact ⟨by simp [c,norm_prod,boxPhase,ZMod.stdAddChar_apply],fun _ => h.1⟩
    exact ⟨by simp,fun h => False.elim (h rfl)⟩
  intro d
  rw [rosserBoxCount_eq_mask t P j h₂ hD
    (fun p hp => ⟨hP p hp,hP' p hp⟩)]
  unfold maskedPrimeBox
  calc
    _ = ∑ x ∈ Fintype.piFinset S,
        (∑ a, w a * ∏ i, c a i (x i)) * (if d = ∏ i, x i then 1 else 0) := by
      refine sum_congr rfl fun x hx => ?_
      rw [hw' (fun t i => v t i (x i))
        (hv x (fun i => hp i _ (Fintype.mem_piFinset.mp hx i)))]
    _ = _ := by
      simp_rw [g,row_prod S _ (fun i p hm => (hp i p hm).1)]
      simp only [sum_mul,mul_sum,mul_assoc]
      rw [sum_comm]

def Series (k r : ℕ) (A : (Fin r → ℝ) → Prop) (f : ℕ → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℂ)
    (v : ι → Fin r → ℝ) (g : ι → Fin r → ArithmeticFunction ℂ),
    (∑ a, ‖w a‖) ≤ rosserExpansionCost (2^k) r ∧
    (∀ a, Rows k (v a) (g a) ∧ A (v a)) ∧
    ∀ d, f d = ∑ a, w a * (∏ j, g a j) d

variable {E : ℕ} {t : Bool}
  {B : Finset (Fin r → ℕ)} {A : (Fin r → ℝ) → Prop}

theorem expansion_nonneg (k r : ℕ) : 0 ≤ rosserExpansionCost (2^k) r := by
  have hlog : 0 ≤ Real.log (rosserGridModulus (2^k) r) :=
    Real.log_nonneg (by exact_mod_cast NeZero.pos (rosserGridModulus (2^k) r))
  unfold rosserExpansionCost
  positivity

theorem series_of_boxes (f : Frame k D P) (hk : 0 < k)
    (h₂ : 2 ≤ E) (hE : E ≤ 2^k)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hB : B ⊆ boxProfiles P (2^k) r E t)
    (hA : ∀ j ∈ B, A (fun a => tagWeight k (j a))) :
    Series k r A (fun d => ∑ j ∈ B, rosserBoxCount P j E t d) := by
  choose w g hw hg he using fourier_tuple (r := r) h₂ hE f.prime f.cap' t
  let F := ↥B × Grid k r
  refine ⟨F,inferInstance,fun a => w a.1.val a.2,
    fun a b => tagWeight k (a.1.val b),fun a => g a.1.val a.2,?_,?_,?_⟩
  · have hcnt : B.card ≤ (Nat.log 2 (2^k)+1)^r := by
      refine (card_le_card hB).trans ((card_le_card (filter_subset ..)).trans_eq ?_)
      simp [Fintype.card_piFinset,prod_const]
    have hlog : 0 ≤ Real.log (rosserGridModulus (2^k) r) :=
      Real.log_nonneg (by exact_mod_cast NeZero.pos (rosserGridModulus (2^k) r))
    unfold F
    rw [Fintype.sum_prod_type]
    refine (sum_le_sum (fun j _ => hw j.val)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,rosserExpansionCost]
    refine mul_le_mul (by exact_mod_cast hcnt) ?_ (by positivity) (by positivity)
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · exact fun a => ⟨rows_of_bin f hk hrough (hg a.1.val a.2),hA _ a.1.property⟩
  intro d
  dsimp only
  unfold F
  rw [Fintype.sum_prod_type,← sum_attach B]
  exact sum_congr rfl fun j _ => he j.val d

theorem boxes_real (B : Finset (Fin r → ℕ)) (P : Finset ℕ) (D d : ℕ) (t : Bool) :
    (∑ j ∈ B, rosserBoxCount P j D t d).im = 0 := by
  rw [Complex.im_sum]
  apply sum_eq_zero
  intro j _
  rw [rosserBoxCount,Complex.im_sum]
  apply sum_eq_zero
  intro x _
  split <;> simp

end WangS4.Pack

end
end

section

/-! Repair at the first obstructed position. A small extra factor can
be taken as a single bundle, or absorbed on the marked side. -/
noncomputable section
namespace WangS3.Geometry
open WangS1.Split

variable {α : Type*} {v : α → ℝ} {xs ys : List α} {m ν : ℝ} {x : α}

def Flexible (v : α → ℝ) (xs : List α) (m ν : ℝ) : Prop :=
  ∃ q w t u : List α, xs.Perm (q ++ (w ++ (t ++ u))) ∧
    m + mass v q ≤ ν - 135/1000000 ∧
    mass v w + mass v t/2 ≤ max 0 (49997/100000 - ν) ∧
    (mass v u + mass v t/2 ≤ 8305/100000 ∨
      (mass v u + mass v t/2 ≤ 12400/100000 ∧
        mass v w + mass v t + mass v u ≤ 582635/1000000-ν ∧
        mass v u + mass v t/2 + 2*(m+mass v xs) - 1 +
        3/2*(ν-(m+mass v q)) ≤ 24882/100000))

theorem Packed.flexible (hp : Packed v xs m ν) : Flexible v xs m ν := by
  obtain ⟨q,w,t,u,hp,hq,he,hc⟩ := hp
  exact ⟨q,w,t,u,hp,hq,hc,Or.inl he⟩

end WangS3.Geometry
end
end

section

noncomputable section
namespace WangS4.Pack
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

theorem block_half {L k : ℕ} (h2 : 2 ≤ L) (hl : 2^k ≤ 2*L)
    {x : ℝ} (hx : 0 ≤ x) : ((2^k:ℕ) : ℝ)^(x/2) ≤ (L:ℝ)^x := by
  have hs : 2^k ≤ L^2 := hl.trans (by rw [sq]; exact Nat.mul_le_mul_right _ h2)
  refine (Real.rpow_le_rpow (by positivity) (show ((2^k:ℕ):ℝ) ≤ (L:ℝ)^2 by
    exact_mod_cast hs) (show 0 ≤ x/2 by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast_mul (by positivity)]
  congr 1
  push_cast
  ring

theorem rough_cut {x : ℝ} (hx : 0 < x) :
    ∀ᶠ k : ℕ in atTop, (ablRoughPrimeBound ((2^k:ℕ) : ℝ) : ℝ) ≤ ((2^k:ℕ) : ℝ)^x := by
  have hd : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd)
  have hh := Real.tendsto_log_atTop.comp hlog
  filter_upwards [hh.eventually_ge_atTop 1,hh.eventually_ge_atTop (1/x)] with k h1 h2
  let H := ((2^k:ℕ):ℝ)
  change 1 ≤ Real.log (Real.log H) at h1
  change 1/x ≤ Real.log (Real.log H) at h2
  have hH : 1 ≤ H := by unfold H; exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := k))
  refine (Nat.floor_le (show 0 ≤ ablRoughCutoff H by unfold ablRoughCutoff; positivity)).trans ?_
  change ablRoughCutoff H ≤ H^x
  rw [ablRoughCutoff,Real.rpow_def_of_pos (zero_lt_one.trans_le hH),Real.exp_le_exp,
    div_le_iff₀ (pow_pos (zero_lt_one.trans_le h1) 2),mul_assoc]
  refine le_mul_of_one_le_right (Real.log_nonneg hH) ?_
  rw [mul_comm]
  exact (div_le_iff₀ hx).mp (h2.trans (by nlinarith))

theorem block_cost (R : ℕ) :
    ∃ J : ℕ, 4+R+2+(4+R+2)+1 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
      8 * (∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J := by
  obtain ⟨C,_,hc⟩ := rosserWholeCost_dyadic R
  let m := (R+1)^2
  refine ⟨max (4+R+2+(4+R+2)+1) (m+1),le_max_left _ _,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (8*C)] with k hk
  calc
    _ ≤ 8 * (C * (1+(k:ℝ))^m) := mul_le_mul_of_nonneg_left (hc k) (by norm_num)
    _ ≤ (1+(k:ℝ))^(m+1) := by
      rw [← mul_assoc,pow_succ']
      exact mul_le_mul_of_nonneg_right (hk.trans (le_add_of_nonneg_left zero_le_one)) (by positivity)
    _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (le_max_right _ _)

def liftSeed (s : ArithmeticFunction ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => (s n : ℂ), by simp⟩

theorem lift_mul (s w : ArithmeticFunction ℝ) :
    liftSeed (w*s) = liftSeed w * liftSeed s := by
  ext n
  change ((w*s) n : ℂ) = _
  rw [convolution_apply,convolution_apply,Complex.ofReal_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [Complex.ofReal_mul]
  rfl

theorem lift_bound {s : ArithmeticFunction ℝ} (h : ∀ n, |s n| ≤ 1) :
    Bounded 0 (liftSeed s) := by
  intro n
  change ‖(s n:ℂ)‖ ≤ _
  simpa using h n

end WangS4.Pack
end
end

section

/-! A variable correction level. The corrected initial segment need not fit the
initial smaller auxiliary budget. Both inequalities below are preserved
when an additional prime is assigned using its square bound. -/

noncomputable section
namespace WangS3.Geometry
open WangS1.Split WangS4.Pack

variable {α : Type*} {v : α → ℝ} {xs ys : List α} {m ν d H : ℝ}

def Elastic (v : α → ℝ) (xs : List α) (m ν H : ℝ) : Prop :=
  ∃ q w t u : List α, xs.Perm (q ++ (w ++ (t ++ u))) ∧
    m + mass v q ≤ ν - 135/1000000 ∧
    mass v w + mass v t/2 ≤ max 0 (49997/100000 - ν) ∧
    (mass v u + mass v t/2 ≤ 8305/100000 ∨
      (mass v w + mass v t + mass v u ≤ 582635/1000000-ν ∧
        mass v u + mass v t/2 ≤ 124/1000 ∧
        mass v u + mass v t/2 + 2*H ≤ 1248617/1000000 ∧
        mass v u + mass v t/2 + H/2 +
          3/2*(ν + (mass v w + mass v t + mass v u)) ≤ 124882/100000))

theorem Packed.elastic (hp : Packed v xs m ν) (H : ℝ) : Elastic v xs m ν H := by
  obtain ⟨q,w,t,u,hp,hq,hg,hc⟩ := hp
  exact ⟨q,w,t,u,hp,hq,hc,Or.inl hg⟩

theorem Elastic.flexible (hw : Elastic v xs m ν H) (h : m + mass v xs ≤ H) :
    Flexible v xs m ν := by
  obtain ⟨q,w,t,u,hp,hq,hc,hg⟩ := hw
  refine ⟨q,w,t,u,hp,hq,hc,?_⟩
  rcases hg with hg|⟨hr,he,_,hf⟩
  · exact Or.inl hg
  have hsum : mass v xs = mass v q + (mass v w + (mass v t + mass v u)) := by
    have h' : mass v xs = mass v (q ++ (w ++ (t ++ u))) := (hp.map v).sum_eq
    simpa only [mass_append] using h'
  exact Or.inr ⟨by linarith only [he],hr,by linarith only [h,hsum,hf]⟩

theorem elastic_insert {x : α} {q w t u : List α}
    (hp : (xs ++ [x]).Perm (q ++ (w ++ (t ++ u))))
    (hq : m + mass v q ≤ ν - 135/1000000)
    (hc : mass v w + mass v t/2 ≤ max 0 (49997/100000 - ν))
    (hr : ν + (mass v w + mass v t + mass v u) ≤ H + 135/1000000)
    (hH : H ≤ 5825/10000)
    (hx : v x ≤ 5/100)
    (hh : 3*H + v x/2 ≤ 174845/100000)
    (he : mass v u + mass v t/2 ≤ H - 499835/1000000 + v x/2) :
    Elastic v (xs ++ [x]) m ν H :=
  ⟨q,w,t,u,hp,hq,hc,Or.inr ⟨by linarith only [hH,hr],
    by linarith only [hH,he,hx],by linarith only [hh,he],
    by linarith only [he,hh,hr]⟩⟩

theorem Elastic.step {x : α} (hw : Elastic v xs m ν H)
    (hs : m + mass v xs + 2*v x ≤ H)
    (hH : H ≤ 5825/10000)
    (hx : v x ≤ 5/100)
    (hh : 3*H + v x/2 ≤ 174845/100000) :
    Elastic v (xs ++ [x]) m ν H := by
  obtain ⟨q,w,t,u,hp,hq,hc,hg⟩ := hw
  have hsum : mass v xs = mass v q + (mass v w + (mass v t + mass v u)) := by
    have he : mass v xs = mass v (q ++ (w ++ (t ++ u))) := (hp.map v).sum_eq
    simpa only [mass_append] using he
  have hp' : (xs ++ [x]).Perm (x :: (q ++ (w ++ (t ++ u)))) :=
    List.perm_append_comm.trans (hp.append_left [x])
  by_cases ha : m + mass v q + v x ≤ ν - 135/1000000
  · exact ⟨x::q,w,t,u,hp',by rw [mass_cons]; linarith only [ha],hc,hg⟩
  have hr : ν + (mass v w + mass v t + mass v u + v x) ≤ H + 135/1000000 :=
    by linarith only [hs,hsum,ha]
  by_cases hb : mass v w + mass v t/2 + v x ≤ max 0 (49997/100000 - ν)
  · refine ⟨q,x::w,t,u,hp'.trans List.perm_middle.symm,hq,
      by rw [mass_cons]; linarith only [hb],?_⟩
    rcases hg with hg|⟨_,he,hh',_⟩
    · exact Or.inl hg
    refine Or.inr ⟨?_,he,hh',?_⟩
    · rw [mass_cons]
      linarith only [hr,hH]
    rw [mass_cons]
    linarith only [hr,hh']
  have hC := le_max_right 0 (49997/100000 - ν)
  by_cases ht : mass v w + mass v t/2 + v x/2 ≤ max 0 (49997/100000 - ν)
  · refine elastic_insert (q:=q) (w:=w) (t:=x::t) (u:=u) ?_ hq
      (by rw [mass_cons]; linarith only [ht]) ?_ hH hx hh ?_
    · apply hp'.trans
      simpa only [List.append_assoc,List.cons_append] using
        (List.perm_middle (a:=x) (l₁:=q++w) (l₂:=t++u)).symm
    · rw [mass_cons]
      linarith only [hr]
    rw [mass_cons]
    linarith only [hb,hr,hC]
  refine elastic_insert (q:=q) (w:=w) (t:=t) (u:=x::u) ?_ hq hc ?_ hH hx hh ?_
  · apply hp'.trans
    simpa only [List.append_assoc,List.cons_append] using
      (List.perm_middle (a:=x) (l₁:=q++w++t) (l₂:=u)).symm
  · rw [mass_cons]
    linarith only [hr]
  rw [mass_cons]
  linarith only [ht,hr,hC]

theorem Elastic.complete (hw : Elastic v xs m ν H) (hr : Room v d ys)
    (hH : H ≤ 5825/10000) (h : m + mass v xs + d ≤ H)
    (hb : ∀ y ∈ ys, v y ≤ 5/100)
    (hc : ∀ y ∈ ys, 3*H + v y/2 ≤ 174845/100000) :
    Elastic v (xs ++ ys) m ν H := by
  induction ys generalizing xs d with
  | nil => simpa
  | cons y ys ih =>
    rw [Room] at hr
    have hg := hw.step (x:=y) (by linarith only [h,hr.1]) hH
      (hb y List.mem_cons_self) (hc y List.mem_cons_self)
    simpa only [List.append_assoc,List.singleton_append] using
      ih hg hr.2 (by rw [mass_append,mass_cons,mass_nil]; linarith only [h])
        (fun z hz => hb z (List.mem_cons_of_mem _ hz))
        (fun z hz => hc z (List.mem_cons_of_mem _ hz))

theorem Elastic.attach (hw : Elastic v xs m ν H) (hr : UpperData d v ys)
    (hH : H ≤ 5825/10000) (h : m + mass v xs + d ≤ H)
    (hb : ∀ y ∈ ys, v y ≤ 5/100)
    (hc : 3*H + d/6 ≤ 174845/100000) :
    Flexible v (xs ++ ys) m ν := by
  have he (y : α) (hy : y ∈ ys) : 3*H + v y/2 ≤ 174845/100000 := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hy
    have ht := hr.mono (Nat.zero_le i)
    rw [term_eq hi] at ht
    have h₀ := hr.cube 0 (by decide)
    rw [acc_zero] at h₀
    linarith only [ht,h₀,hc]
  apply (hw.complete hr.room hH h hb he).flexible
  rw [mass_append]
  linarith only [h,hr.total]

end WangS3.Geometry

end
end
