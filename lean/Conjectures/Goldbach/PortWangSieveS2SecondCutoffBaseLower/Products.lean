import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Packing
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Sieve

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

def limit (e : Bool) : ℝ := if e then 54522/100000 else 52/100

def stopAt (e : Bool) (k : ℕ) (m : ℝ) : Fin 4 → Finset ℕ → Prop :=
  if e then fun _ => bad k m else fun _ _ => False

structure Region (e : Bool) (m : ℝ) : Prop where
  lo : 25/128 ≤ m
  hi : m ≤ 29/100
  first : e = true → m ≤ 1/4

theorem limit_max (e : Bool) : limit e ≤ 54522/100000 := by
  cases e <;> norm_num [limit]

structure Frame (k D : ℕ) (P : Finset ℕ) : Prop where
  level₂ : 2 ≤ D
  level_cap : D ≤ 2^k
  prime : ∀ p ∈ P, p.Prime
  odd : ∀ p ∈ P, Odd p
  cap : ∀ p ∈ P, (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ)
  cap' : ∀ p ∈ P, p ≤ 2^k

variable {ι : Type*} {v : ι → ℝ} {xs : List ι} {m A : ℝ}
  {e : Bool} {k D r : ℕ} {P : Finset ℕ} {j x : Fin r → ℕ}

def Fault (m : ℝ) (v : ι → ℝ) (xs : List ι) : Prop :=
  607/10000 ≤ term v xs 3 ∧
  9994/10000 ≤ 2*(m + acc v xs 4) + term v xs 3 ∧
  m + acc v xs 3 + 2*term v xs 2 ≤ 54523/100000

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

/-! Uniformity in the cell, the fixed mark weight, and the two sieve levels. -/
noncomputable section
namespace WangS4
open Finset Filter WangSieve Dyadic2k.RI
open WangS1 (FlexSplit)

def Splittings (η : ℝ) : Prop :=
  ∃ J : ℕ, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
    ∀ L : ℕ, 2 ≤ L → 2^k ≤ 2*L → L ≤ 2^k →
    ∀ Q : Finset ℕ, Q ⊆ largeQ η L →
    ∀ seed : ArithmeticFunction ℝ, (∀ n, smallLevel L < n → seed n = 0) →
    (∀ n, |seed n| ≤ 1) →
    ∀ m : ℝ, 25/128 ≤ m → m ≤ 29/100 →
    ∀ w : ArithmeticFunction ℝ, (∀ n, w n ≠ 0 → (n:ℝ) ≤ (L:ℝ)^m) →
    (∀ n, |w n| ≤ 1) →
      (∀ D : ℕ, 2 ≤ D → (D:ℝ) ≤ (L:ℝ)^(54522/100000-m) → m ≤ 1/4 →
        FlexSplit J k (↑(w * (seed * goodUpper (fun _ => bad k m) Q D)) : ℕ → ℝ)) ∧
      (∀ D : ℕ, 2 ≤ D → (D:ℝ) ≤ (L:ℝ)^(52/100-m) → 1/4 ≤ m →
        FlexSplit J k (↑(w * (seed * rosserArithmeticWeight Q D true)) : ℕ → ℝ)) ∧
      (∀ D : ℕ, 2 ≤ D → (D:ℝ) ≤ (L:ℝ)^upperExp → m ≤ 1/4 →
        ∀ Q' : Finset ℕ, Q' ⊆ band η upperCut L →
        FlexSplit J k (↑(w * (seed *
          (marked (fun _ => bad k m) 0 Q * rosserArithmeticWeight Q' D true))) : ℕ → ℝ))

end WangS4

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

def Prepared (J k : ℕ) (ν : ℝ) (f g h : ArithmeticFunction ℂ) : Prop :=
  Bounded J f ∧ Bounded J g ∧ Bounded J h ∧ Length k (hbSplit ν) f ∧
  Rough k g ∧ Rough k h ∧
  ∃ p : Plan ν, Length k p.w g ∧ Length k p.t h ∧
    ∀ a b, g a ≠ 0 → h b ≠ 0 → HasPart (2^k) p.u (span ν-p.u) (a*b)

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

theorem divide_right (hm : 0 < m) (hn : 0 < n) (ha : (m : ℝ) ≤ (2^k:ℝ)^x)
    (hb : (n : ℝ) ≤ (2^k:ℝ)^y) : HasPart (2^k) x y (m*n) := by
  refine ⟨m,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(Nat.mul_pos hm hn).ne'⟩,?_,?_⟩
  · simpa using ha
  · simpa [Nat.mul_div_cancel_left _ hm] using hb

theorem direct_divisor {ν : ℝ} (p : Plan ν) (hu : p.u = 0 ∨ p.u = p.w)
    (hm : 0 < m) (hn : 0 < n)
    (ha : (m : ℝ) ≤ (2^k:ℝ)^p.w) (hb : (n : ℝ) ≤ (2^k:ℝ)^p.t) :
    HasPart (2^k) p.u (span ν - p.u) (m*n) := by
  rcases hu with hu | hu
  · have hh := size_mul ha hb
    rw [p.split] at hh
    rw [hu,sub_zero]
    exact ⟨1,by simp [(Nat.mul_pos hm hn).ne'],by simp,by simpa using hh⟩
  rw [hu,show span ν - p.w = p.t by linarith [p.split]]
  exact divide_right hm hn ha hb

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

def Obstruction (v : α → ℝ) (xs : List α) (m : ℝ) (i : ℕ) : Prop :=
  582885/1000000 < m + acc v xs i + 5/2 * term v xs i

theorem excluded (h : ¬ Packed v xs m ν)
    (q w t u : List α) (hp : xs.Perm (q ++ (w ++ (t ++ u))))
    (hq : m + mass v q ≤ ν - 135/1000000)
    (hg : mass v u + mass v t/2 ≤ 8305/100000)
    (hc : mass v w + mass v t/2 ≤ 49997/100000 - ν ∨ w=[] ∧ t=[]) : False := by
  refine h ⟨q,w,t,u,hp,hq,hg,?_⟩
  rcases hc with hc|⟨rfl,rfl⟩
  · exact hc.trans (le_max_right _ _)
  simpa only [mass_nil,zero_div,zero_add] using (le_max_left 0 (49997/100000 - ν))

theorem Packed.step {z : α} (h : Packed v xs m ν)
    (hy : m + mass v xs + 5/2 * v z ≤ 582885/1000000) :
    Packed v (xs ++ [z]) m ν := by
  obtain ⟨q,w,t,u,hp,hq,hg,hc⟩ := h
  have hsum : mass v xs = mass v q + (mass v w + (mass v t + mass v u)) := by
    have he : mass v xs = mass v (q ++ (w ++ (t ++ u))) := (hp.map v).sum_eq
    simpa only [mass_append] using he
  have hp' : (xs ++ [z]).Perm (z :: (q ++ (w ++ (t ++ u)))) :=
    (List.perm_append_comm.trans (hp.append_left [z]))
  have hx := le_max_right 0 (49997/100000 - ν)
  by_cases ha : m + mass v q + v z ≤ ν - 135/1000000
  · exact ⟨z::q,w,t,u,hp',by rw [mass_cons]; linarith only [ha],hg,hc⟩
  by_cases hb : mass v u + mass v t/2 + v z ≤ 8305/100000
  · refine ⟨q,w,t,z::u,?_,hq,by rw [mass_cons]; linarith only [hb],hc⟩
    apply hp'.trans
    simpa only [List.append_assoc] using
      (List.perm_middle (a:=z) (l₁:=q++w++t) (l₂:=u)).symm
  by_cases hd : mass v u + mass v t/2 + v z/2 ≤ 8305/100000
  · refine ⟨q,w,z::t,u,?_,hq,by rw [mass_cons]; linarith only [hd],?_⟩
    · apply hp'.trans
      simpa only [List.append_assoc,List.cons_append] using
        (List.perm_middle (a:=z) (l₁:=q++w) (l₂:=t++u)).symm
    rw [mass_cons]
    linarith only [hy,hsum,hx,ha,hb]
  exact ⟨q,z::w,t,u,hp'.trans List.perm_middle.symm,hq,hg,
    by rw [mass_cons]; linarith only [hy,hsum,hx,ha,hd]⟩

theorem pack_of_steps (hm : m ≤ 25/128) (hn : 333/1000 ≤ ν)
    (h : UpperData (5825/10000-m) v xs)
    (cover : ∀ i < xs.length, 3 ≤ i → Odd i → Obstruction v xs m i →
      Packed v (xs.take (i+1)) m ν) : Packed v xs m ν := by
  suffices hall : ∀ i ≤ xs.length, Packed v (xs.take i) m ν by
    simpa using hall xs.length le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    rw [List.take_zero]
    exact ⟨[],[],[],[],List.Perm.nil,by rw [mass_nil]; linarith only [hm,hn],
      by rw [mass_nil]; norm_num,by simp⟩
  | succ i ih =>
    intro hi
    have hi' : i < xs.length := hi
    by_cases hz : Obstruction v xs m i
    · refine cover i hi' ?_ ?_ hz
      · by_contra! hn
        unfold Obstruction at hz
        have h₂ := h.cube 2 (by decide)
        simp only [acc_succ,acc_zero] at h₂
        interval_cases i <;> simp only [acc_succ,acc_zero] at hz <;>
          linarith only [hz,hm,h.cap 0,h.cap 1,h.cap 2,h₂,h.pos 2]
      rw [← Nat.not_even_iff_odd]
      intro he
      unfold Obstruction at hz
      linarith only [hz,h.cube i he,h.pos i]
    rw [List.take_succ_eq_append_getElem hi']
    apply (ih hi'.le).step
    unfold Obstruction acc at hz
    rw [term_eq hi'] at hz
    exact le_of_not_gt hz

theorem last_lower (h : UpperData (5825/10000-m) v xs)
    {i : ℕ} (hi : Obstruction v xs m i) :
    77/100000 < term v xs i := by
  unfold Obstruction at hi
  linarith only [hi,h.square i]

end WangS3.Geometry

end
end

section

/-!
Exponents used for the three pieces of a descending upper-sieve box.
The seed and the prime mark are reserved on the left. On the right we can use the first
factor as a divisor, or leave the divisor equal to one.
-/
noncomputable section

namespace WangS4.Pack
open Goldbach.Dyadic2k.HighModulus
open WangS1

def left (ν : ℝ) : ℝ := hbSplit ν - 1/100000

def quota (m ν : ℝ) : ℝ := left ν - m

theorem split_cost (ν : ℝ) :
    ν - 1/8000 ≤ hbSplit ν ∧ hbSplit ν ≤ ν := by
  unfold hbSplit
  split <;> constructor <;> linarith

theorem level_cost (ν : ℝ) : left ν + span ν = 54524 / 100000 := by
  unfold left span level
  ring

theorem long_values {ν : ℝ} (h : 454425/1000000 ≤ ν) :
    left ν = ν - 135/1000000 ∧ span ν = 545375/1000000 - ν ∧
    freq ν = 90625/1000000 := by
  have hs : hbSplit ν = ν - 1/8000 := ite_eq_right (by linarith)
  unfold left freq span level
  rw [hs]
  constructor
  · ring
  constructor <;> ring

def Direct (ν y : ℝ) : Prop :=
  ∃ p : Plan ν, (p.u = 0 ∨ p.u = p.w) ∧ (y = p.w ∨ y = p.t)

theorem Direct.flip {ν y : ℝ} (h : Direct ν y) : Direct ν (span ν - y) := by
  obtain ⟨p,hp,he⟩ := h
  refine ⟨p,hp,?_⟩
  rcases he with rfl | rfl
  · right; linarith [p.split]
  · left; linarith [p.split]

theorem wholeRight {ν u : ℝ} (_hν : 333/1000 ≤ ν)
    (hu : 0 ≤ u) (hu' : u ≤ 9/100)
    (hl : 4 * freq ν + 2 * (ν - hbSplit ν) + 2 * slack - ν ≤ u)
    (hh : u + span ν ≤ 1 - 2 * ν - slack)
    (he : u ≤ span ν) :
    ∃ p : Plan ν, p.u = u ∧ p.w = span ν ∧ p.t = 0 := by
  exact ⟨⟨u,span ν,0,hu,hu.trans he,le_rfl,add_zero _,hu',he,
    Or.inl ⟨hh,by linarith⟩⟩,rfl,rfl,rfl⟩

theorem shortPlan {ν u : ℝ} (hν : 333/1000 ≤ ν) (hν' : ν ≤ 372/1000)
    (h : (ν ≤ 363/1000 ∧ 39/1000 ≤ u ∧ u ≤ 9/100) ∨
         (363/1000 ≤ ν ∧ 1/100 ≤ u ∧ u ≤ 8/100)) :
    ∃ p : Plan ν, p.u = u ∧ p.w = span ν ∧ p.t = 0 := by
  have hs : hbSplit ν = ν - 1/100000 := ite_eq_left (by linarith)
  have hu : 0 ≤ u := by rcases h with ⟨_,h,_⟩ | ⟨_,h,_⟩ <;> linarith
  have hu' : u ≤ 9/100 := by rcases h with ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> linarith
  apply wholeRight hν hu hu'
  all_goals
    simp only [freq,span,level,slack,hs]
    rcases h with ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> linarith

theorem mediumPlan {ν : ℝ} (hν : 372/1000 ≤ ν) (hν' : ν ≤ 454425/1000000) :
    Direct ν 0 := by
  have hb := (split_cost ν).1
  have hp : ∃ p : Plan ν, p.u = 0 ∧ p.w = span ν ∧ p.t = 0 := by
    apply wholeRight (by linarith : 333/1000 ≤ ν) le_rfl (by norm_num)
    all_goals
      simp only [freq,span,level,slack]
      linarith [(split_cost ν).2]
  obtain ⟨p,hp,_,ht⟩ := hp
  exact ⟨p,Or.inl hp,Or.inr ht.symm⟩

theorem directW {ν y : ℝ} (hn : 454425/1000000 ≤ ν)
    (hy : 0 ≤ y) (hs : y ≤ span ν)
    (hl : 72695/100000 - 3*ν/2 ≤ y)
    (hh : y ≤ 9998/10000 - 2*ν) : Direct ν y := by
  obtain ⟨hl',hs',hf⟩ := long_values hn
  unfold left at hl'
  have hw : 0 + y ≤ 1 - 2*ν - slack := by unfold slack; linarith
  have hq : 2*freq ν + span ν - ν/2 + (ν - hbSplit ν) + slack ≤ 0/2 + y := by
    unfold slack
    linarith
  exact ⟨⟨0,y,span ν - y,le_rfl,hy,sub_nonneg.mpr hs,by ring,by norm_num,
    hy.trans hs,Or.inl ⟨hw,hq⟩⟩,Or.inl rfl,Or.inl rfl⟩

theorem directT {ν y : ℝ} (hn : 454425/1000000 ≤ ν)
    (hy : 0 ≤ y) (hs : y ≤ span ν)
    (hl : ν - 454425/1000000 ≤ y)
    (hh : y ≤ ν/2 - 181575/1000000) : Direct ν y := by
  have hv := (long_values hn).2.1
  have he := directW hn (sub_nonneg.mpr hs) (sub_le_self _ hy)
    (by linarith) (by linarith)
  simpa using he.flip

theorem symmetricW {ν y : ℝ} (hn : 454425/1000000 ≤ ν)
    (hy : 0 ≤ y) (hs : y ≤ span ν)
    (hl : 14539/30000 - ν ≤ y)
    (hh : y ≤ 4999/10000 - ν) : Direct ν y := by
  obtain ⟨hl',hs',hf⟩ := long_values hn
  unfold left at hl'
  have hw : y + y ≤ 1 - 2*ν - slack := by unfold slack; linarith
  have hq : 2*freq ν + span ν - ν/2 + (ν - hbSplit ν) + slack ≤ y/2 + y := by
    unfold slack
    linarith
  exact ⟨⟨y,y,span ν - y,hy,hy,sub_nonneg.mpr hs,by ring,by linarith,hs,
    Or.inl ⟨hw,hq⟩⟩,Or.inr rfl,Or.inl rfl⟩

theorem endPlan {ν : ℝ} (hn : 14539/30000 ≤ ν) (hn' : ν ≤ 1/2) : Direct ν 0 := by
  by_cases h : 492/1000 ≤ ν
  · have hs := span_nonneg hn'
    exact ⟨⟨0,0,span ν,le_rfl,le_rfl,hs,zero_add _,by norm_num,hs,
      Or.inr ⟨h,rfl,rfl⟩⟩,Or.inl rfl,Or.inl rfl⟩
  · exact directW (by linarith) le_rfl (span_nonneg hn') (by linarith) (by linarith)

theorem direct_range {ν y : ℝ} (hn : 454425/1000000 ≤ ν)
    (hn' : ν ≤ 14539/30000)
    (hl : min (ν-454425/1000000) (14539/30000-ν) ≤ y)
    (hh : y ≤ span ν - min (ν-454425/1000000) (14539/30000-ν)) : Direct ν y := by
  let a : ℝ := min (ν-454425/1000000) (14539/30000-ν)
  have h0 : 0 ≤ a := le_min (by linarith) (by linarith)
  have hs := (long_values hn).2.1
  have temp (z : ℝ) (hz : a ≤ z) (hz' : z ≤ span ν/2) : Direct ν z := by
    have hz0 := h0.trans hz
    have hz1 : z ≤ span ν := by linarith
    by_cases h : z < ν - 454425/1000000
    · have hw := (min_le_iff.mp hz).resolve_left (not_le.mpr h)
      by_cases hsmall : z ≤ 4999/10000 - ν
      · exact symmetricW hn hz0 hz1 hw hsmall
      exact directW hn hz0 hz1 (by linarith) (by linarith)
    by_cases h' : z ≤ ν/2 - 181575/1000000
    · exact directT hn hz0 hz1 (le_of_not_gt h) h'
    exact directW hn hz0 hz1 (by linarith) (by linarith)
  rcases le_total y (span ν/2) with h | h
  · exact temp _ hl h
  have hy : a ≤ span ν-y := by unfold a; linarith
  simpa using (temp _ hy (by linarith)).flip

end WangS4.Pack

end
end

section

noncomputable section
namespace WangS4.Pack
open WangS1.Split

variable {α : Type*} {v : α → ℝ} {xs ys : List α} {A m : ℝ} {e : Bool}

theorem room_append {A : ℝ} (h : Room v A xs) (hy : Room v (A - mass v xs) ys) :
    Room v A (xs ++ ys) := by
  induction xs generalizing A with
  | nil => simpa using hy
  | cons x xs ih =>
    rw [Room] at h
    rw [List.cons_append,Room]
    exact ⟨h.1,ih h.2 (hy.mono (by rw [mass_cons]; linarith))⟩

theorem perm_mass (h : xs.Perm ys) : mass v xs = mass v ys := (h.map v).sum_eq

theorem mass_last {n : ℕ} (hn : xs.length = n) : acc v xs n = mass v xs := by
  rw [← hn,acc,List.take_length]

theorem Region.positive (h : Region e m) : 0 ≤ limit e - m := by
  have h1 := h.hi
  cases e <;> norm_num [limit] <;> linarith

namespace UpperData
variable (p : UpperData A v xs)
include p

theorem ordered : xs.Pairwise (fun x y => v y ≤ v x) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa only [term_eq hi,term_eq hj] using p.mono hij.le

theorem after (i : ℕ) : ∀ x ∈ xs.drop i, 0 ≤ v x ∧ v x ≤ term v xs i := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
  have h : i+j < xs.length := by rw [List.length_drop] at hj; omega
  rw [List.getElem_drop, ← term_eq (v := v) h]
  exact ⟨p.pos _,p.mono (by omega)⟩

theorem acc_mono : Monotone (acc v xs) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [acc_succ]
  exact le_add_of_nonneg_right (p.pos i)

theorem acc_cap (i : ℕ) : acc v xs i ≤ i * (9/100 : ℝ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [acc_succ,Nat.cast_succ]
    linarith [p.cap i]

theorem acc_min {i j : ℕ} (h : i ≤ j) : (i : ℝ) * term v xs j ≤ acc v xs i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [acc_succ,Nat.cast_succ]
    linarith [p.mono (show i ≤ j by omega),ih (by omega)]

end UpperData

end WangS4.Pack

end
end

section

/-! Selection depends only on the fixed mark endpoint and the four
largest prime-bin labels. -/
noncomputable section
namespace WangS4.Pack
open Finset WangSieve Dyadic2k.RI WangS1.Split
open WangS1 (bin finalPair finalPair_unique)
open scoped Classical

variable {r k D R : ℕ} {e : Bool} {m η : ℝ} {x j : Fin r → ℕ} {P : Finset ℕ}

theorem fault_iff (ha : StrictAnti x) (hr : 3 < r) :
    Fault m (fun t => bin k (x t)) (List.finRange r) ↔ bad k m (topSet x 4) := by
  have h2 : 2 < r := by omega
  have hpair := top_pair (i := 2) ha hr
  constructor
  · rintro ⟨hlo,ha',hb⟩
    refine ⟨top_card ha hr,?_,_,_,hpair,?_,?_⟩
    · apply (forall_top (k := k) (P := fun v => 607/10000 ≤ v) hr).mpr
      intro t ht
      rw [term_fin (ht.trans_le hr)]
      rw [term_fin hr] at hlo
      exact hlo.trans (WangS1.Split.bin_mono k (ha.antitone (show t ≤ 3 by omega)))
    · rw [top_sum ha hr]
      rwa [term_fin hr] at ha'
    rw [top_erase ha hr,top_sum ha h2]
    rwa [term_fin h2] at hb
  rintro ⟨_,hlo,p,q,hpq,ha',hb⟩
  obtain ⟨rfl,rfl⟩ := finalPair_unique hpair hpq
  rw [top_erase ha hr,top_sum ha h2] at hb
  rw [top_sum ha hr] at ha'
  unfold Fault
  rw [term_fin hr,term_fin h2]
  exact ⟨hlo _ (top_min ha hr).1,ha',hb⟩

theorem fault_top (ha : StrictAnti x) :
    (e = true ∧ Fault m (fun t => bin k (x t)) (List.finRange r)) ↔
      Covered (stopAt e k m) (tuplePrimes x) := by
  constructor
  · rintro ⟨rfl,h⟩
    have hr : 3 < r := by
      by_contra! h3
      have ht := h.1
      rw [term_out h3] at ht
      norm_num at ht
    refine ⟨x ⟨3,hr⟩,mem_image.mpr ⟨_,mem_univ _,rfl⟩,0,?_⟩
    have hb := (fault_iff ha hr).mp h
    rw [top_eq_filter ha hr] at hb
    exact hb
  rintro ⟨p,hp,i,hb⟩
  cases e with
  | false => exact False.elim hb
  | true =>
    obtain ⟨t,_,rfl⟩ := mem_image.mp hp
    change bad k m ((univ.image x).filter (fun p => x t ≤ p)) at hb
    rw [← top_eq_filter ha t.isLt] at hb
    have hc := hb.1
    rw [top_card ha t.isLt] at hc
    change t.val + 1 = 4 at hc
    rw [hc] at hb
    exact ⟨rfl,(fault_iff ha (by omega)).mpr hb⟩

def safeBoxes (k D r : ℕ) (P : Finset ℕ) (e : Bool) (m : ℝ) :=
  (boxProfiles P (2^k) r D true).filter fun j =>
    ¬(e = true ∧ Fault m (fun t => tagWeight k (j t)) (List.finRange r))

def selected (k D r : ℕ) (P : Finset ℕ) (e : Bool) (m : ℝ) (d : ℕ) :=
  ∑ j ∈ safeBoxes k D r P e m, rosserBoxCount P j D true d

theorem box_flag (f : Frame k D P) {d : ℕ}
    (hne : rosserBoxCount P j D true d ≠ 0) :
    (e = true ∧ Fault m (fun t => tagWeight k (j t)) (List.finRange r)) ↔
      Covered (stopAt e k m) d.primeFactors := by
  unfold rosserBoxCount at hne
  obtain ⟨x,hx,hn⟩ := exists_ne_zero_of_sum_ne_zero hne
  have ht : tupleRosserCut D true x ∧ (∏ t,x t) = d := by
    by_contra h
    exact hn (ite_eq_right h)
  have hm (t : Fin r) : x t ∈ P := (mem_filter.mp (Fintype.mem_piFinset.mp hx t)).1
  have hs := (tuple_primes_facts ht.1.1 (fun t => f.prime _ (hm t))).1
  rw [ht.2] at hs
  rw [hs,← weight_eq hx]
  exact fault_top ht.1.1

theorem selected_eq (f : Frame k D P) (d : ℕ) :
    selected k D r P e m d = if Covered (stopAt e k m) d.primeFactors then 0
      else rosserDegreeCount P r D true d := by
  rw [selected,safeBoxes,sum_filter,rosserDegreeCount,rosser_group_by_bins P (2^k) r D d true f.cap']
  by_cases hc : Covered (stopAt e k m) d.primeFactors
  · rw [ite_eq_left hc]
    apply sum_eq_zero
    intro j _
    by_cases he : rosserBoxCount P j D true d = 0
    · simp [he]
    exact ite_eq_right (fun h => h ((box_flag f he).mpr hc))
  rw [ite_eq_right hc]
  apply sum_congr rfl
  intro j _
  by_cases he : rosserBoxCount P j D true d = 0
  · simp [he]
  exact ite_eq_left (fun h => hc ((box_flag f he).mp h))

theorem rank_expansion (f : Frame k D P)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k:ℕ):ℝ)^η ≤ p) (d : ℕ) :
    goodUpper (stopAt e k m) P D d =
      ∑ r : Fin (R+1), (-1:ℝ)^r.val * (selected k D r.val P e m d).re := by
  rw [goodUpper_apply]
  simp_rw [selected_eq f d]
  by_cases hc : Covered (stopAt e k m) d.primeFactors
  · simp [hc]
  simp only [ite_eq_right hc]
  simp_rw [← rosser_degree_eq_count P D _ d true f.prime]
  change mainRosser P D true d = _
  by_cases hd : rosserPermitted P D true d
  · obtain ⟨x,hx,ht,_⟩ := permitted_tuple_exists f.prime hd rfl
    have hr := (rosser_tuple_rank_le hη (f.level₂.trans f.level_cap)
      f.level_cap (fun i => hp _ (hx i)) ht).trans hR
    let i : Fin (R+1) := ⟨d.primeFactors.card,by omega⟩
    rw [sum_eq_single i]
    · exact (ite_eq_left (show d.primeFactors.card = i.val from rfl)).symm
    · intro j _ hj
      exact ite_eq_right (fun h => hj (Fin.ext h.symm))
    exact fun h => False.elim (h (mem_univ i))
  simp [rosser_signed_indicator,hd]

end WangS4.Pack

end
end

section

noncomputable section
namespace WangS4.Pack
open WangS1 WangS1.Split
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

def FlexExpansion (k J : ℕ) (ν : ℝ) (c : ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
    (∑ i, |b i|) ≤ C ∧
    (∀ i, APFactor J k ν (α i) (β i) ∧ (Shape (2^k) J ν (β i) ∨ LeanRight (2^k) ν (α i) (β i))) ∧
    ∀ r, c r = ∑ i, b i * divisorConvolution (α i) (β i) r

variable {k J : ℕ} {ν C C' : ℝ} {c c' : ℕ → ℝ}

theorem FlexExpansion.mk {ι : Type*} [Fintype ι] (b : ι → ℝ) (α β : ι → ℕ → ℝ)
    (h : (∑ i, |b i|) ≤ C)
    (hf : ∀ i, APFactor J k ν (α i) (β i) ∧ (Shape (2^k) J ν (β i) ∨ LeanRight (2^k) ν (α i) (β i)))
    (he : ∀ r, c r = ∑ i, b i * divisorConvolution (α i) (β i) r) :
    FlexExpansion k J ν c C := by
  classical
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,b ∘ e,α ∘ e,β ∘ e,?_,fun i => hf (e i),?_⟩
  · change (∑ i, |b (e i)|) ≤ _
    rwa [e.sum_comp (fun i => |b i|)]
  intro r
  exact (he r).trans (e.sum_comp (fun i => b i * divisorConvolution (α i) (β i) r)).symm

theorem FlexExpansion.sum {ι : Type*} [Fintype ι] (a : ι → ℕ → ℝ) (d : ι → ℝ)
    (h : ∀ i, FlexExpansion k J ν (a i) (d i)) :
    FlexExpansion k J ν (fun n => ∑ i, a i n) (∑ i, d i) := by
  classical
  choose N b A B hb hf he using h
  apply FlexExpansion.mk (fun i : Σ j, Fin (N j) => b i.1 i.2)
    (fun i => A i.1 i.2) (fun i => B i.1 i.2)
  · rw [Fintype.sum_sigma]
    exact sum_le_sum fun i _ => hb i
  · exact fun i => hf i.1 i.2
  intro r
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => he i r

theorem FlexExpansion.transfer (h : FlexExpansion k J ν c C) (hle : C ≤ C')
    (he : ∀ n, c' n = c n) : FlexExpansion k J ν c' C' := by
  obtain ⟨N,b,A,B,hb,hf,heq⟩ := h
  exact ⟨N,b,A,B,hb.trans hle,hf,fun n => (he n).trans (heq n)⟩

theorem FlexExpansion.scale (h : FlexExpansion k J ν c C) (s : ℝ) (hs : |s| = 1) :
    FlexExpansion k J ν (fun n => s * c n) C := by
  obtain ⟨N,b,A,B,hb,hf,heq⟩ := h
  refine ⟨N,fun i => s*b i,A,B,?_,hf,?_⟩
  · simpa only [abs_mul,hs,one_mul]
  intro r
  simp only [heq,mul_sum,mul_assoc]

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

def output (v : Choice) (g h : ArithmeticFunction ℂ) : ℕ → ℝ :=
  divisorConvolution (coord v.2.1 g) (coord v.2.2 h)

theorem conv_coord (v : Choice) (z : ℂ) (n : ℕ) :
    signed v z * divisorConvolution (coord v.1 f) (output v g h) n =
    ∑ a ∈ n.divisors, ∑ b ∈ (n/a).divisors,
      signed v z * (comp v.1 (f a) * (comp v.2.1 (g b) * comp v.2.2 (h (n/a/b)))) := by
  simp only [divisorConvolution,output,coord,mul_sum]
  rfl

theorem expand_coord (z : ℂ) (n : ℕ) :
    (z * (f*(g*h)) n).re =
      ∑ v : Choice, signed v z * divisorConvolution (coord v.1 f) (output v g h) n := by
  simp_rw [conv_coord]
  rw [convolution_apply,mul_sum,Complex.re_sum,sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [convolution_apply,mul_sum,mul_sum,Complex.re_sum,sum_comm]
  exact sum_congr rfl fun b _ => real_triple _ _ _ _

theorem prepared_real (hp : Prepared M k ν f g h) (hJ : M+M+1 ≤ J) (v : Choice) :
    APFactor J k ν (coord v.1 f) (output v g h) ∧ Shape (2^k) J ν (output v g h) := by
  obtain ⟨hf,hg,hh,hl,hr,ht,p,hw,hu,hd⟩ := hp
  have hJ' : M ≤ J := by omega
  have hβ (n : ℕ) : |output v g h n| ≤ (n.divisors.card:ℝ)^J := by
    rw [output,conv_apply_real]
    have hb := convolution_abs_le_divisors_pow (coord_le v.2.1 hg) (coord_le v.2.2 hh) n
    by_cases hn : n = 0
    · subst n; simp
    have hc : (1:ℝ) ≤ n.divisors.card := by
      exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr ⟨1, by simp [hn]⟩)
    exact hb.trans (pow_le_pow_right₀ hc hJ)
  constructor
  · refine ⟨fun n => ⟨coord_le v.1 (hf.mono hJ') n,hβ n⟩,?_⟩
    intro n
    constructor
    · intro he
      by_contra hn
      apply he.not_ge
      exact Nat.le_floor (by simpa using hl n (coord_zero v.1 hn))
    intro he
    by_contra hn
    unfold output divisorConvolution at hn
    obtain ⟨a,ha,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
    have hx := size_mul (hw _ (coord_zero v.2.1 (left_ne_zero_of_mul hne)))
      (hu _ (coord_zero v.2.2 (right_ne_zero_of_mul hne)))
    rw [p.split,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)] at hx
    exact he.not_ge (Nat.le_floor (by simpa using hx))
  refine ⟨p,coord v.2.1 g,coord v.2.2 h,fun n =>
    ⟨coord_le _ (hg.mono hJ') n,coord_le _ (hh.mono hJ') n⟩,?_,?_,?_,rfl⟩
  · intro n hn
    have he := coord_zero v.2.1 hn
    exact ⟨hr n he,by simpa using hw n he⟩
  · intro n hn
    have he := coord_zero v.2.2 hn
    exact ⟨ht n he,by simpa using hu n he⟩
  intro a b ha hb
  exact hd _ _ (coord_zero v.2.1 ha) (coord_zero v.2.2 hb)

theorem packet (hp : Prepared M k ν f g h) (hJ : M+M+1 ≤ J) (z : ℂ) :
    FlexExpansion k J ν (fun n => (z * (f*(g*h)) n).re) (8*‖z‖) := by
  refine FlexExpansion.mk (fun v : Choice => signed v z) (fun v => coord v.1 f)
    (fun v => output v g h) ?_ (fun i => ⟨(prepared_real hp hJ i).1,Or.inl (prepared_real hp hJ i).2⟩) (fun n => expand_coord z n)
  refine (sum_le_sum (fun i _ => signed_le i z)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  norm_num [Choice,Fintype.card_prod]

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

theorem Packed.bundle (hp : Packed v xs m ν)
    (hy : m + mass v xs + 5/2 * mass v ys ≤ 582885/1000000) :
    Packed v (xs ++ ys) m ν := by
  obtain ⟨q,w,t,u,hp,hq,hg,hc⟩ := hp
  have hsum : mass v xs = mass v q + (mass v w + (mass v t + mass v u)) := by
    have he : mass v xs = mass v (q ++ (w ++ (t ++ u))) := (hp.map v).sum_eq
    simpa only [mass_append] using he
  have hb := le_max_right 0 (49997/100000 - ν)
  by_cases hA : m + mass v q + mass v ys ≤ ν - 135/1000000
  · refine ⟨q++ys,w,t,u,?_,by rw [mass_append]; linarith only [hA],hg,hc⟩
    have h₁ := (List.perm_append_comm (l₁:=w ++ (t ++ u)) (l₂:=ys)).append_left q
    apply (hp.append_right ys).trans
    simpa only [List.append_assoc] using h₁
  by_cases hG : mass v u + mass v t/2 + mass v ys ≤ 8305/100000
  · refine ⟨q,w,t,u++ys,?_,hq,by rw [mass_append]; linarith only [hG],hc⟩
    simpa only [List.append_assoc] using hp.append_right ys
  by_cases hT : mass v u + mass v t/2 + mass v ys/2 ≤ 8305/100000
  · refine ⟨q,w,t++ys,u,?_,hq,by rw [mass_append]; linarith only [hT],?_⟩
    · have h₁ := (((List.perm_append_comm (l₁:=u) (l₂:=ys)).append_left t).append_left w).append_left q
      apply (hp.append_right ys).trans
      simpa only [List.append_assoc] using h₁
    rw [mass_append]
    linarith only [hy,hsum,hb,hA,hG]
  refine ⟨q,w++ys,t,u,?_,hq,hg,by rw [mass_append]; linarith only [hy,hsum,hb,hA,hT]⟩
  have h₁ := ((List.perm_append_comm (l₁:=t ++ u) (l₂:=ys)).append_left w).append_left q
  apply (hp.append_right ys).trans
  simpa only [List.append_assoc] using h₁

theorem repair_with_slack (hp : Packed v xs m ν)
    (hs : m + mass v xs + 2*v x ≤ 5825/10000)
    (hx : v x ≤ 82665/1000000)
    (ha : mass v ys ≤ 19/10000 + 6 * (5825/10000 - (m + mass v xs + 2*v x)))
    (hy : m + mass v xs + v x + 5/2*mass v ys ≤ 582885/1000000) :
    Flexible v ((xs ++ [x]) ++ ys) m ν := by
  by_cases h : Packed v (xs ++ [x]) m ν
  · apply Packed.flexible
    apply h.bundle
    rw [mass_append,mass_cons,mass_nil]
    linarith only [hs,hy]
  obtain ⟨q,w,t,u,hp,hq,hg,hc⟩ := hp
  have hsum : mass v xs = mass v q + (mass v w + (mass v t + mass v u)) := by
    have he : mass v xs = mass v (q ++ (w ++ (t ++ u))) := (hp.map v).sum_eq
    simpa only [mass_append] using he
  have hp' : (xs ++ [x]).Perm (x :: (q ++ (w ++ (t ++ u)))) :=
    List.perm_append_comm.trans (hp.append_left [x])
  have hb := le_max_right 0 (49997/100000 - ν)
  have hA : ν - 135/1000000 < m + mass v q + v x := by
    by_contra! hh
    exact h ⟨x::q,w,t,u,hp',by rw [mass_cons]; linarith only [hh],hg,hc⟩
  have hG : 8305/100000 < mass v u + mass v t/2 + v x := by
    by_contra! hh
    refine h ⟨q,w,t,x::u,?_,hq,by rw [mass_cons]; linarith only [hh],hc⟩
    apply hp'.trans
    simpa only [List.append_assoc] using
      (List.perm_middle (a:=x) (l₁:=q++w++t) (l₂:=u)).symm
  have hC : max 0 (49997/100000 - ν) < mass v w + mass v t/2 + v x := by
    by_contra! hh
    exact h ⟨q,x::w,t,u,hp'.trans List.perm_middle.symm,hq,hg,
      by rw [mass_cons]; linarith only [hh]⟩
  have join (b c : List α) (he : (xs ++ [x]).Perm (q ++ (w ++ (b ++ c)))) :
      ((xs ++ [x]) ++ ys).Perm ((q++ys) ++ (w ++ (b ++ c))) := by
    apply (he.append_right ys).trans
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁:=w ++ (b ++ c)) (l₂:=ys)).append_left q
  by_cases hT : mass v w + mass v t/2 + v x/2 ≤ max 0 (49997/100000 - ν)
  · have ht : (xs ++ [x]).Perm (q ++ (w ++ ((x::t) ++ u))) := by
      apply hp'.trans
      simpa only [List.append_assoc,List.cons_append] using
        (List.perm_middle (a:=x) (l₁:=q++w) (l₂:=t++u)).symm
    have hB : 8305/100000 < mass v u + mass v t/2 + v x/2 := by
      by_contra! hh
      exact h ⟨q,w,x::t,u,ht,hq,by rw [mass_cons]; linarith only [hh],
        by rw [mass_cons]; linarith only [hT]⟩
    refine ⟨q++ys,w,x::t,u,join _ _ ht,?_,by rw [mass_cons]; linarith only [hT],
      Or.inr ⟨?_,?_,?_⟩⟩
    · rw [mass_append]
      linarith only [hs,hy,hsum,hB,hC,hb,hg]
    · rw [mass_cons]
      linarith only [hs,hsum,hA,hC,hb,hx]
    · rw [mass_cons]
      linarith only [hs,hsum,hA]
    simp only [mass_append,mass_cons,mass_nil]
    linarith only [hs,hsum,hA,hC,hb,ha]
  have ht : (xs ++ [x]).Perm (q ++ (w ++ (t ++ (x::u)))) := by
    apply hp'.trans
    simpa only [List.append_assoc] using
      (List.perm_middle (a:=x) (l₁:=q++w++t) (l₂:=u)).symm
  refine ⟨q++ys,w,t,x::u,join _ _ ht,?_,hc,Or.inr ⟨?_,?_,?_⟩⟩
  · rw [mass_append]
    linarith only [hs,hy,hsum,hG,hT,hb,hg]
  · rw [mass_cons]
    linarith only [hs,hsum,hA,hT,hb,hx]
  · rw [mass_cons]
    linarith only [hs,hsum,hA]
  simp only [mass_append,mass_cons,mass_nil]
  linarith only [hs,hsum,hA,hT,hb,ha]

theorem repair (hp : Packed v xs m ν)
    (hs : m + mass v xs + 2*v x ≤ 5825/10000)
    (hx : v x ≤ 82665/1000000)
    (ha : mass v ys ≤ 19/10000)
    (hy : 5/2*mass v ys ≤ v x + 385/1000000) :
    Flexible v ((xs ++ [x]) ++ ys) m ν :=
  repair_with_slack hp hs hx (by linarith only [ha,hs]) (by linarith only [hs,hy])

end WangS3.Geometry

end
end

section

noncomputable section
namespace WangS4.Pack
open WangS1 WangS1.Split

variable {α : Type*} {v : α → ℝ} {xs ys : List α} {m ν y a b : ℝ}

/-- The second mode uses the entire right side as W, while retaining a
divisor of prescribed size inside it. -/
def Packed (v : α → ℝ) (m ν : ℝ) (xs : List α) : Prop :=
  ∃ (p : Plan ν) (l s t : List α),
    xs.Perm (l ++ s ++ t) ∧ mass v l ≤ quota m ν ∧
      ((mass v s ≤ p.w ∧ mass v t ≤ p.t ∧ (p.u = 0 ∨ p.u = p.w)) ∨
       (mass v s ≤ p.u ∧ mass v t ≤ p.w - p.u ∧ p.t = 0))

def Put (v : α → ℝ) (m ν y : ℝ) (xs : List α) : Prop :=
  ∃ l s t : List α, xs.Perm (l ++ s ++ t) ∧ mass v l ≤ quota m ν ∧
    mass v s ≤ y ∧ mass v t ≤ span ν - y

theorem Put.direct (h : Put v m ν y xs) (hy : Direct ν y) : Packed v m ν xs := by
  obtain ⟨l,s,t,hp,hl,hs,ht⟩ := h
  obtain ⟨p,hu,h⟩ := hy
  rcases h with rfl | rfl
  · exact ⟨p,l,s,t,hp,hl,Or.inl ⟨hs,by linarith [p.split],hu⟩⟩
  refine ⟨p,l,t,s,hp.trans ?_,hl,Or.inl ⟨by linarith [p.split],hs,hu⟩⟩
  simpa only [List.append_assoc] using List.perm_append_comm.append_left l

theorem Put.hidden (h : Put v m ν y xs)
    (hy : ∃ p : Plan ν, p.u = y ∧ p.w = span ν ∧ p.t = 0) : Packed v m ν xs := by
  obtain ⟨l,s,t,hp,hl,hs,ht⟩ := h
  obtain ⟨p,hu,hw,he⟩ := hy
  exact ⟨p,l,s,t,hp,hl,Or.inr ⟨hu ▸ hs,by rw [hw,hu]; exact ht,he⟩⟩

theorem reserve {l z s t : List α} (h : Room v (quota m ν + span ν) (l ++ z ++ s ++ t))
    (hl : mass v l ≤ quota m ν) (hz : mass v z ≤ span ν - y) (hs : mass v s ≤ y)
    (he : y ≤ mass v s ∨ t = []) : Put v m ν y (l ++ z ++ s ++ t) := by
  have aux : ∃ l' z' : List α, t.Perm (l' ++ z') ∧
      mass v l' ≤ quota m ν - mass v l ∧ mass v z' ≤ span ν - y - mass v z := by
    rcases he with he | rfl
    · refine Room.pack (h.tail.mono ?_) (by linarith) (by linarith)
      rw [mass_append,mass_append]
      linarith
    exact ⟨[],[],List.Perm.nil,by rw [mass_nil]; linarith,by rw [mass_nil]; linarith⟩
  obtain ⟨l',z',hp,hl',hz'⟩ := aux
  refine ⟨l ++ l',s,z ++ z',?_,by rw [mass_append]; linarith,hs,by rw [mass_append]; linarith⟩
  simp only [List.append_assoc]
  apply List.Perm.append_left
  refine ((hp.append_left s).append_left z).trans ?_
  have h1 := (List.perm_append_comm_assoc (z ++ s) l' z')
  have h2 := (List.perm_append_comm_assoc z s z').append_left l'
  simp only [List.append_assoc] at h1
  exact h1.trans h2

theorem reserve_prefix {l z t : List α}
    (h : Room v (quota m ν + span ν) (l ++ z ++ t))
    (hl : mass v l ≤ quota m ν) (hz : mass v z ≤ span ν - b)
    (ha : 0 ≤ a) (hb : 2 * a ≤ b)
    (ht : ∀ x ∈ t, 0 ≤ v x ∧ v x ≤ b)
    (hd : t.Pairwise (fun x y => v y ≤ v x)) :
    ∃ y : ℝ, a ≤ y ∧ y ≤ b ∧ Put v m ν y (l ++ z ++ t) := by
  obtain ⟨s,t',rfl,hs,he⟩ := small_prefix ha hb ht hd
  let y := max a (mass v s)
  have hy : y ≤ b := max_le (by linarith) hs
  refine ⟨y,le_max_left _ _,hy,?_⟩
  rw [← List.append_assoc] at h ⊢
  exact reserve h hl (by linarith) (le_max_right _ _)
    (he.imp_left (fun e => max_le e le_rfl))

theorem reserve_sub {l s t : List α} (h : Room v (quota m ν + span ν) (l ++ s ++ t))
    (hl : mass v l ≤ quota m ν) (hd : Direct ν (mass v s)) : Packed v m ν (l ++ s ++ t) := by
  have hu : mass v s ≤ span ν := by
    obtain ⟨p,_,he⟩ := hd
    rcases he with he | he <;> linarith [p.split,p.w₀,p.t₀]
  have hh := reserve (m := m) (ν := ν) (l := l) (z := []) (s := s) (t := t)
    (by simpa using h) hl (by rw [mass_nil]; linarith) le_rfl (Or.inl le_rfl)
  simpa using hh.direct hd

theorem reserve_zero (h : Room v (quota m ν + span ν) xs)
    (hl : 0 ≤ quota m ν) (hd : Direct ν 0) : Packed v m ν xs := by
  have h' : Direct ν (mass v ([] : List α)) := by simpa
  simpa using reserve_sub (v := v) (l := []) (s := []) (t := xs)
    (by simpa) (by simpa) h'

def Slender (v : α → ℝ) (m ν : ℝ) (xs : List α) : Prop :=
  4399/10000 ≤ ν ∧ ∃ l r : List α, xs.Perm (l++r) ∧
    mass v l ≤ quota m ν ∧ mass v r ≤ span ν ∧
    m + mass v l + 1/100000 + 5*mass v r ≤ 19998/10000 - 5*ν/2

def Flexible (v : α → ℝ) (m ν : ℝ) (xs : List α) : Prop :=
  Packed v m ν xs ∨ Slender v m ν xs

theorem cut_one (xs : List α) (i : ℕ) :
    xs.take i ++ (xs.drop i).take 1 ++ xs.drop (i+1) = xs := by
  rw [List.append_assoc,← List.drop_drop,List.take_append_drop,List.take_append_drop]

theorem weight_one (i : ℕ) : mass v ((xs.drop i).take 1) = term v xs i := by
  by_cases hi : i < xs.length
  · rw [List.drop_eq_getElem_cons hi,term_eq hi]
    simp only [List.take_succ_cons,List.take_zero,mass_cons,mass_nil,add_zero]
  rw [List.drop_eq_nil_of_le (le_of_not_gt hi),term_nil (le_of_not_gt hi)]
  simp

end WangS4.Pack

end
end

section

/-! The cost of the first four primes is controlled by the third-prime
test. The repaired tail uses a lower upper-sieve level. -/
noncomputable section
namespace WangS4.Pack
open Finset Dyadic2k.RI WangS1.Split
open WangS1 (bin)

variable {α β : Type*} {v : α → ℝ} {xs ys : List α} {m : ℝ}
  {f : α → β} {g : β → ℝ} {k : ℕ}

structure Head (m : ℝ) (v : α → ℝ) (xs : List α) : Prop where
  len : xs.length = 4
  cap : ∀ j, term v xs j ≤ 9/100
  mono : Antitone (term v xs)
  fault : Fault m v xs

def tailBudget : ℝ := upperExp + 1/100000

def Tail (v : α → ℝ) (xs : List α) : Prop :=
  Room v tailBudget xs ∧ mass v xs ≤ tailBudget

theorem head_of_bad {x : Fin 4 → ℕ} (hx : StrictAnti x) (hb : bad k m (tuplePrimes x)) :
    Head m (fun j => bin k (x j)) (List.finRange 4) := by
  have he : initial 4 4 = univ := by ext t; simp [mem_initial]
  refine ⟨by simp,?_,?_,(fault_iff hx (by decide)).mpr (by rw [topSet,he]; exact hb)⟩
  · intro j
    by_cases hj : j < 4
    · rw [term_fin hj]; exact bin_le _ _
    rw [term_out (le_of_not_gt hj)]; norm_num
  intro a b hab
  by_cases hb : b < 4
  · rw [term_fin hb,term_fin (hab.trans_lt hb)]
    exact WangS1.Split.bin_mono _ (hx.antitone hab)
  rw [term_out (le_of_not_gt hb)]
  by_cases ha : a < 4
  · rw [term_fin ha]; exact bin_nonneg _ _
  rw [term_out (le_of_not_gt ha)]

theorem term_map (he : g ∘ f = v) (j : ℕ) :
    term g (xs.map f) j = term v xs j := by
  subst v
  simp [term]

theorem Head.map (h : Head m v xs) (he : g ∘ f = v) :
    Head m g (xs.map f) := by
  refine ⟨by simpa using h.len,?_,?_,?_⟩
  · simp only [term_map he]; exact h.cap
  · intro a b hab
    rw [term_map he,term_map he]
    exact h.mono hab
  simpa [Fault,term_map he,acc,mass,he] using h.fault

theorem room_map {A : ℝ} (h : Room v A xs) (he : g ∘ f = v) :
    Room g A (xs.map f) := by
  subst v
  induction xs generalizing A with
  | nil => trivial
  | cons a xs ih =>
    rw [Room] at h
    rw [List.map_cons,Room]
    exact ⟨h.1,ih h.2⟩

theorem Tail.map (h : Tail v xs) (he : g ∘ f = v) : Tail g (xs.map f) :=
  ⟨room_map h.1 he,by simpa [mass,he] using h.2⟩

namespace Head
variable (h : Head m v xs)
include h

theorem low {j : ℕ} (hj : j ≤ 3) : 607/10000 ≤ term v xs j :=
  h.fault.1.trans (h.mono hj)

theorem cost : m + mass v xs + term v xs 3 ≤ 54523/100000 := by
  have ht := mass_last (v := v) h.len
  rw [acc_succ] at ht
  linarith [h.fault.2.2,h.mono (show 2 ≤ (3:ℕ) by decide)]

theorem cost' : m + mass v xs ≤ 48453/100000 := by
  linarith [h.cost,h.fault.1]

theorem third (hm : 25/128 ≤ m) : term v xs 2 ≤ 7/100 := by
  have hc := h.fault.2.2
  rw [acc_succ,acc_succ,acc_succ,acc_zero] at hc
  linarith [h.mono (show 0 ≤ (2:ℕ) by decide),h.mono (show 1 ≤ (2:ℕ) by decide)]

theorem room (hm : m ≤ 1/4) : Room v (54523/100000-m) xs := by
  apply room_of_prefix
  intro j
  have hlen := h.len
  by_cases hj : 4 ≤ j
  · rw [term_nil (by omega : xs.length ≤ j),acc,List.take_of_length_le (by omega)]
    linarith [h.cost']
  interval_cases j
  · rw [acc_zero]; linarith [h.cap 0]
  · rw [acc_succ,acc_zero]; linarith [h.cap 0,h.cap 1]
  · have hc := h.fault.2.2
    rw [acc_succ] at hc
    linarith [h.low (by decide : 2 ≤ 3)]
  have hc := h.fault.2.2
  linarith [h.mono (show 2 ≤ (3:ℕ) by decide)]

end Head
end WangS4.Pack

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

theorem price (R : ℕ) (hR : 4 ≤ R) :
    ∃ J : ℕ, 4+R+2+(4+R+2)+1 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
      (∑ r : Fin (R+1), 8 * rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J ∧
      (∑ r : Fin (R+1), 8 * rosserExpansionCost (2^k) 4 *
        rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J := by
  obtain ⟨j,hj,hc⟩ := block_cost R
  refine ⟨j+j,by omega,?_⟩
  filter_upwards [hc] with k hk
  let C (r : Fin (R+1)) := rosserExpansionCost (2^k) r.val
  have hc' (r : Fin (R+1)) (_ : r ∈ univ) : 0 ≤ C r := expansion_nonneg k r.val
  have hs : 0 ≤ ∑ r, C r := sum_nonneg hc'
  let d : Fin (R+1) := ⟨4,Nat.lt_succ_of_le hR⟩
  have hl : C d ≤ ∑ r, C r := single_le_sum hc' (mem_univ d)
  have hv : C d ≤ (1+(k:ℝ))^j := hl.trans
    ((le_mul_of_one_le_left hs (by norm_num : (1:ℝ) ≤ 8)).trans hk)
  constructor
  · rw [← mul_sum]
    exact hk.trans (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by omega))
  rw [← mul_sum, mul_right_comm, pow_add]
  exact mul_le_mul hk hv (expansion_nonneg k 4) (by positivity)

variable {k L D : ℕ} {P : Finset ℕ} {η x m : ℝ}

theorem make_frame (hL : 2 ≤ L) (hu : L ≤ 2^k) (hP : P ⊆ largeQ η L)
    (h₂ : 2 ≤ D) (hD : (D:ℝ) ≤ (L:ℝ)^x) (hx : x ≤ 1) :
    Frame k D P := by
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hs {a : ℝ} (ha : a ≤ 1) : (L:ℝ)^a ≤ L :=
    (Real.rpow_le_rpow_of_exponent_le h1 ha).trans_eq (Real.rpow_one _)
  have hdn : D ≤ L := by exact_mod_cast hD.trans (hs hx)
  refine ⟨h₂,hdn.trans hu,fun p h => (band_info (hP h)).1,
    fun p h => (band_info (hP h)).2,?_,?_⟩
  · exact fun p h => (band_mem.mp (hP h)).2.2.2.2.trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num))
  intro p hp
  exact (Nat.cast_le (α := ℝ) |>.mp
    ((band_mem.mp (hP hp)).2.2.2.2.trans (hs (by norm_num)))).trans hu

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

theorem seed_bounds (hu : L ≤ 2^k) (hm : 25/128 ≤ m)
    (s w : ArithmeticFunction ℝ)
    (hs : ∀ n, smallLevel L < n → s n = 0) (hb : ∀ n, |s n| ≤ 1)
    (hw : ∀ n, w n ≠ 0 → (n:ℝ) ≤ (L:ℝ)^m) (hb' : ∀ n, |w n| ≤ 1) :
    Bounded 1 (liftSeed (w*s)) ∧ Length k (m+1/100000) (liftSeed (w*s)) := by
  have hl : Length k (1/100000) (liftSeed s) := by
    intro n hn
    have he : n ≤ smallLevel L := le_of_not_gt (fun h => hn (by simp [liftSeed,hs _ h]))
    exact (Nat.cast_le.mpr he).trans
      ((Nat.floor_le (by positivity : 0 ≤ (L:ℝ)^(1/100000:ℝ))).trans
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)))
  have hl' : Length k m (liftSeed w) := by
    intro n hn
    have hw' : w n ≠ 0 := fun h => hn (by simp [liftSeed,h])
    exact (hw n hw').trans (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hu) (by linarith))
  rw [lift_mul]
  exact ⟨convolution_norm_le_divisors_pow (lift_bound hb') (lift_bound hb),hl'.mul hl⟩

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

section

noncomputable section
namespace WangS4.Pack
open WangS1 WangS1.Split
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

variable {k : ℕ} {m ν : ℝ}
  {seed : ArithmeticFunction ℂ}

theorem prepare_list {ι : Type*} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ}
    {xs : List ι} (hg : Rows k v g) (hs : Bounded 1 seed) (hl : Length k (m + 1/100000) seed)
    (hp : Packed v m ν xs) :
    ∃ f W T : ArithmeticFunction ℂ, Prepared (xs.length+2) k ν f W T ∧
      f * (W*T) = seed * (xs.map g).prod := by
  obtain ⟨p,l,s,t,he,ha,hw⟩ := hp
  let f := seed * (l.map g).prod
  let A := (s.map g).prod
  let B := (t.map g).prod
  have hlen : l.length + s.length + t.length = xs.length := by
    simpa [Nat.add_assoc] using he.length_eq.symm
  have hf : Bounded (xs.length+2) f := by
    have ht : Bounded (1+l.length+1) f :=
      convolution_norm_le_divisors_pow hs (hg.bound_list l)
    exact ht.mono (by omega)
  have hf' : Length k (hbSplit ν) f :=
    (hl.mul (hg.length_list l)).mono (by unfold quota left at ha; linarith)
  have hmul : f * (A*B) = seed * (xs.map g).prod := by
    have hh := (he.map g).prod_eq
    rw [List.map_append,List.map_append,List.prod_append,List.prod_append] at hh
    unfold f A B
    rw [hh]
    ac_rfl
  rcases hw with ⟨h₁,h₂,hu⟩ | ⟨h₁,h₂,ht⟩
  · have hA : Length k p.w A := (hg.length_list s).mono h₁
    have hB : Length k p.t B := (hg.length_list t).mono h₂
    refine ⟨f,A,B,⟨hf,(hg.bound_list s).mono (by omega),(hg.bound_list t).mono (by omega),
      hf',hg.rough_list s,hg.rough_list t,p,hA,hB,?_⟩,hmul⟩
    intro a b ha hb
    exact direct_divisor p hu (hg.rough_list s a ha).1 (hg.rough_list t b hb).1
      (hA a ha) (hB b hb)
  have hAB : A*B = ((s++t).map g).prod := by simp [A,B]
  have hab : Bounded (xs.length+2) (A*B) := by
    rw [hAB]
    exact (hg.bound_list _).mono (by rw [List.length_append]; omega)
  have hone : Bounded (xs.length+2) 1 := by
    simpa using (hg.bound_list []).mono (by simp : ([] : List ι).length ≤ xs.length+2)
  have hA : Length k p.u A := (hg.length_list s).mono h₁
  have hB : Length k (p.w-p.u) B := (hg.length_list t).mono h₂
  have hB' : Length k (span ν-p.u) B := hB.mono (by linarith [p.split])
  refine ⟨f,A*B,1,⟨hf,hab,hone,hf',(hg.rough_list s).mul (hg.rough_list t),rough_one k,
    p,(hA.mul hB).mono (by linarith),by rw [ht]; exact length_one k,?_⟩,
    by rw [mul_one,hmul]⟩
  intro a b ha hb
  obtain ⟨i,j,rfl,hi,hj⟩ := split_mul ha
  rw [one_value hb,mul_one]
  exact divide_right (hg.rough_list s i hi).1 (hg.rough_list t j hj).1
    (hA i hi) (hB' j hj)

end WangS4.Pack

end
end

section

/-! Fixed mark on the left and the upper Rosser prime list on both
sides. The three-factor case fails only at the fourth prime. -/
noncomputable section
namespace WangS4.Pack
open WangS1 WangS1.Split

variable {α : Type*} {v : α → ℝ} {xs : List α} {m ν : ℝ} {e : Bool}

theorem quota_pos (h : Region e m) (hn : 333/1000 ≤ ν) : 0 ≤ quota m ν := by
  unfold quota left
  linarith [h.hi,(split_cost ν).1]

theorem early_pack (h : Region e m) (p : UpperData (limit e-m+1/100000) v xs)
    (hn : 333/1000 ≤ ν) (hn' : ν ≤ 372/1000) : Packed v m ν xs := by
  have hr : Room v (quota m ν + span ν) xs :=
    p.room.mono (by unfold quota; linarith [level_cost ν,limit_max e])
  have hl : mass v ([] : List α) ≤ quota m ν := by simpa using quota_pos h hn
  have hh : 9/100 ≤ span ν - 8/100 := by
    unfold span level
    linarith [(split_cost ν).2]
  rcases le_total ν (363/1000) with he | he
  · obtain ⟨u,hu,hu',hs⟩ := reserve_prefix (v := v) (l := []) (z := []) (t := xs)
      (by simpa using hr) hl (by rw [mass_nil]; linarith)
      (by norm_num : (0:ℝ) ≤ 39/1000) (by norm_num : (2:ℝ)*(39/1000) ≤ 9/100)
      (fun x hx => let r := p.after 0 x (by simpa); ⟨r.1,r.2.trans (p.cap 0)⟩) p.ordered
    simpa using hs.hidden (shortPlan hn hn' (Or.inl ⟨he,hu,hu'⟩))
  by_cases h₁ : term v xs 0 ≤ 8/100
  · obtain ⟨u,hu,hu',hs⟩ := reserve_prefix (v := v) (l := []) (z := []) (t := xs)
      (by simpa using hr) hl (by rw [mass_nil]; linarith)
      (by norm_num : (0:ℝ) ≤ 1/100) (by norm_num : (2:ℝ)*(1/100) ≤ 8/100)
      (fun x hx => let r := p.after 0 x (by simpa); ⟨r.1,r.2.trans h₁⟩) p.ordered
    simpa using hs.hidden (shortPlan hn hn' (Or.inr ⟨he,hu,hu'⟩))
  have hm : mass v (xs.take 1) ≤ quota m ν := by
    change acc v xs 1 ≤ _
    rw [acc_succ,acc_zero]
    unfold quota left
    cases e with
    | true => linarith [h.first rfl,p.cap 0,(split_cost ν).1]
    | false =>
      have hs := p.cube 0 (by decide)
      rw [acc_zero] at hs
      norm_num [limit] at hs
      linarith [(split_cost ν).1]
  have h₂ : mass v ((xs.drop 1).take 1) ≤ span ν - 8/100 := by
    rw [weight_one]
    exact (p.cap 1).trans hh
  have h₃ : term v xs 2 ≤ 8/100 := by
    have ha := p.acc_min (i := 2) (j := 2) le_rfl
    norm_num at ha
    linarith [p.cube 2 (by decide),h.lo,limit_max e]
  rw [← cut_one xs 1] at hr ⊢
  obtain ⟨u,hu,hu',hs⟩ := reserve_prefix hr hm h₂
    (by norm_num : (0:ℝ) ≤ 1/100) (by norm_num)
    (fun x hx => ⟨(p.after 2 x hx).1,(p.after 2 x hx).2.trans h₃⟩) p.ordered.drop
  exact hs.hidden (shortPlan hn hn' (Or.inr ⟨he,hu,hu'⟩))

theorem light_pack (p : UpperData (limit false-m+1/100000) v xs)
    (hn : 454425/1000000 ≤ ν) (hn' : ν ≤ 1/2) (hm : m ≤ 29/100) :
    Flexible v m ν xs := by
  let B := (19998/10000 - 5*ν/2 - 52002/100000)/4
  have hx := (long_values hn).1
  have he : limit false - m + 1/100000 ≤ quota m ν + min (span ν) B := by
    rcases min_choice (span ν) B with h | h <;> rw [h] <;>
      unfold quota <;> norm_num [limit,B] <;> linarith [level_cost ν]
  obtain ⟨l,r,hp,hl,hr⟩ := (p.room.mono he).pack
    (by unfold quota; linarith) (le_min (span_nonneg hn') (by unfold B; linarith))
  have ht := p.total
  rw [perm_mass hp,mass_append] at ht
  norm_num [limit] at ht
  have hb := hr.trans (min_le_right _ _)
  unfold B at hb
  exact Or.inr ⟨by linarith,l,r,hp,hl,hr.trans (min_le_left _ _),by linarith⟩

theorem first_index (hl : 0 ≤ quota m ν) (hh : ¬ mass v xs ≤ quota m ν) :
    ∃ j : ℕ, acc v xs j ≤ quota m ν ∧ quota m ν < acc v xs (j+1) := by
  have he : ∃ j : ℕ, quota m ν < acc v xs (j+1) := by
    use xs.length
    simpa [acc,List.take_of_length_le (show xs.length ≤ xs.length+1 by omega)] using
      (lt_of_not_ge hh)
  let j := Nat.find he
  refine ⟨j,?_,Nat.find_spec he⟩
  by_cases h₀ : j = 0
  · simpa [h₀]
  exact le_of_not_gt fun hg => Nat.find_min he (show j-1 < j by omega)
    (by rwa [Nat.sub_add_cancel (show 1 ≤ j by omega)])

theorem tight_pack (h : Region true m) (p : UpperData (limit true-m+1/100000) v xs)
    (hc : ¬Fault m v xs) (hn : 454425/1000000 ≤ ν) (hn' : ν ≤ 14539/30000) :
    Packed v m ν xs := by
  let a := min (ν-454425/1000000) (14539/30000-ν)
  have hx := (long_values hn).1
  have hs := (long_values hn).2.1
  have ha : 0 ≤ a := le_min (by linarith) (by linarith)
  have hb : a ≤ ν-454425/1000000 := min_le_left _ _
  have hb' : a ≤ 14539/30000-ν := min_le_right _ _
  have ht : 2*a ≤ span ν/2 := by linarith
  have hd (y : ℝ) (hy : a ≤ y) (hy' : y ≤ span ν-a) := direct_range hn hn' hy hy'
  have hr : Room v (quota m ν + span ν) xs :=
    p.room.mono (by unfold quota; linarith [level_cost ν,limit_max true])
  by_cases hm : mass v xs ≤ quota m ν
  · exact (show Put v m ν a xs from
      ⟨xs,[],[],by simp,hm,by simpa,by rw [mass_nil]; linarith⟩).direct
      (hd a le_rfl (by linarith))
  obtain ⟨j,hj,hj'⟩ := first_index (quota_pos h (by linarith : 333/1000 ≤ ν)) hm
  have hsmall : term v xs j ≤ span ν-a := by
    by_contra! he
    have hv : 607/10000 ≤ term v xs j := by linarith
    have hlim : limit true = 54522/100000 := rfl
    unfold quota at hj'
    have hj₂ : 2 ≤ j := by
      by_contra! hj₂
      linarith [p.acc_mono (show j+1 ≤ 2 by omega),p.acc_cap 2,h.first rfl]
    have hj₃ : j ≤ 3 := by
      by_contra! hj₃
      have h4 := p.acc_min (j := j) (show 4 ≤ j by omega)
      norm_num at h4
      linarith [p.acc_mono (show 4 ≤ j by omega),p.square j,h.lo]
    have h3 : j = 3 := by
      by_contra! h3
      have h2 : j = 2 := by omega
      subst j
      rw [acc_succ] at hj'
      linarith [p.cube 2 (by decide)]
    subst j
    apply hc
    refine ⟨hv,by linarith,?_⟩
    rw [acc_succ]
    linarith [p.cube 2 (by decide)]
  by_cases ht' : term v xs j ≤ span ν/2
  · have he : Room v (quota m ν + span ν) (xs.take j ++ [] ++ xs.drop j) := by
      simpa using hr
    obtain ⟨y,hy,hy',hh⟩ := reserve_prefix he hj (by rw [mass_nil]; linarith)
      ha ht (fun t ht => ⟨(p.after j t ht).1,(p.after j t ht).2.trans ht'⟩) p.ordered.drop
    simpa using hh.direct (hd _ hy (by linarith))
  rw [← cut_one xs j] at hr ⊢
  exact reserve_sub hr hj (by rw [weight_one]; exact hd _ (by linarith) hsmall)

theorem main_pack (h : Region e m) (p : UpperData (limit e-m+1/100000) v xs)
    (hc : ¬ (e = true ∧ Fault m v xs))
    (hn : 333/1000 ≤ ν) (hn' : ν ≤ 1/2) : Flexible v m ν xs := by
  have hl := quota_pos h hn
  have hr : Room v (quota m ν + span ν) xs :=
    p.room.mono (by unfold quota; linarith [level_cost ν,limit_max e])
  rcases le_total ν (372/1000) with h1 | h1
  · exact Or.inl (early_pack h p hn h1)
  rcases le_total ν (454425/1000000) with h2 | h2
  · exact Or.inl (reserve_zero hr hl (mediumPlan h1 h2))
  cases e with
  | false => exact light_pack p h2 hn' h.hi
  | true =>
    rcases le_total ν (14539/30000) with h3 | h3
    · exact Or.inl (tight_pack h p (fun he => hc ⟨rfl,he⟩) h2 h3)
    exact Or.inl (reserve_zero hr hl (endPlan h3 hn'))

end WangS4.Pack

end
end

section

noncomputable section
namespace WangS4.Pack
open WangS1 WangS1.Split
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

variable {J M k : ℕ} {m x y ν : ℝ} {f g s : ArithmeticFunction ℂ}

def sign2 (v : Bool × Bool) (z : ℂ) := signed (v.1,v.2,false) z

theorem real_pair (z a b : ℂ) :
    (z*(a*b)).re = ∑ v : Bool × Bool, sign2 v z * (comp v.1 a * comp v.2 b) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,sign2,signed,unit,comp,
    ite_true,Bool.false_eq_true,ite_false,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im]
  ring

theorem size_fifth {q r : ℕ} (hq : (q : ℝ) ≤ (2^k:ℝ)^x) (hr : (r:ℝ) ≤ (2^k:ℝ)^y)
    (he : x + 5*y ≤ 19998/10000 - 5*ν/2) :
    (q:ℝ) * (r:ℝ)^5 ≤ ((2^k:ℕ):ℝ)^(19998/10000 - 5*ν/2) := by
  rw [Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) he)
  rw [Real.rpow_add (by positivity),mul_comm 5,Real.rpow_mul (by positivity),
    show (5 : ℝ) = ↑(5:ℕ) by norm_num, Real.rpow_natCast]
  exact mul_le_mul hq (pow_le_pow_left₀ (by positivity) hr _) (by positivity) (by positivity)

theorem pair_packet (hf : Bounded J f) (hg : Bounded J g)
    (hl : Length k x f) (hr : Length k y g) (hr' : Rough k g)
    (hx : x ≤ hbSplit ν) (hy : y ≤ span ν)
    (hn : 4399/10000 ≤ ν) (he : x+5*y ≤ 19998/10000 - 5*ν/2) (z : ℂ) :
    FlexExpansion k J ν (fun n => (z*(f*g) n).re) (8*‖z‖) := by
  refine FlexExpansion.mk (fun v : Bool × Bool => sign2 v z)
    (fun v => coord v.1 f) (fun v => coord v.2 g) ?_ ?_ ?_
  · refine (sum_le_sum (fun i _ => signed_le (i.1,i.2,false) z)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ]
    exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
  · intro v
    refine ⟨⟨fun n => ⟨coord_le _ hf n,coord_le _ hg n⟩,?_⟩,Or.inr ?_⟩
    · intro n
      constructor
      · intro h
        by_contra h'
        exact h.not_ge (Nat.le_floor (by simpa using hl.mono hx n (coord_zero v.1 h')))
      intro h
      by_contra h'
      exact h.not_ge (Nat.le_floor (by simpa using hr.mono hy n (coord_zero v.2 h')))
    exact ⟨hn,fun n h => hr' n (coord_zero _ h),fun q r hq hrr =>
      size_fifth (hl q (coord_zero _ hq)) (hr r (coord_zero _ hrr)) he⟩
  intro n
  rw [convolution_apply,mul_sum,Complex.re_sum]
  simp only [divisorConvolution,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun a _ => real_pair _ _ _)

theorem flex_packet {ι : Type*} {v : ι → ℝ} {a : ι → ArithmeticFunction ℂ} {xs : List ι}
    (ha : Rows k v a) (hs : Bounded 1 s) (hl : Length k (m+1/100000) s)
    (hp : Flexible v m ν xs) (hJ : xs.length+2+(xs.length+2)+1 ≤ J) (z : ℂ) :
    FlexExpansion k J ν (fun n => (z * (s * (xs.map a).prod) n).re) (8*‖z‖) := by
  rcases hp with hp | ⟨hn,l,r,hperm,hx,hy,he⟩
  · obtain ⟨f,g,h,ht,hh⟩ := prepare_list ha hs hl hp
    rw [← hh]
    exact packet ht hJ z
  have hlen : xs.length = l.length + r.length := by simpa using hperm.length_eq
  have hmul : s * (xs.map a).prod = (s * (l.map a).prod) * (r.map a).prod := by
    rw [(hperm.map a).prod_eq,List.map_append,List.prod_append,mul_assoc]
  have hf : Bounded (1+l.length+1) (s * (l.map a).prod) :=
    convolution_norm_le_divisors_pow hs (ha.bound_list l)
  rw [hmul]
  exact pair_packet (hf.mono (by omega)) ((ha.bound_list r).mono (by omega))
    (hl.mul (ha.length_list l)) (ha.length_list r) (ha.rough_list r)
    (by unfold quota left at hx; linarith) hy hn (by linarith) z

end WangS4.Pack

end
end

section

/-! For the repair, the last exceptional prime can be sent to the
right by itself. The remaining upper sieve can be split freely. -/
noncomputable section
namespace WangS4.Pack
open WangS1 WangS1.Split

namespace Head
variable {α : Type*} {v : α → ℝ} {xs ys : List α} {m ν : ℝ}
variable (h : Head m v xs) (hy : Tail v ys) (hm : Region true m)
include h hy hm

theorem combined_room (ν : ℝ) : Room v (quota m ν + span ν) (xs ++ ys) := by
  apply room_append
  · exact (h.room (hm.first rfl)).mono (by unfold quota; linarith [level_cost ν])
  apply hy.1.mono
  unfold quota tailBudget upperExp
  linarith [h.cost',level_cost ν]

theorem short (hn : 333/1000 ≤ ν) (hn' : ν ≤ 372/1000) :
    Packed v m ν (xs ++ ys) := by
  have hr := h.combined_room hy hm ν
  have hs := (split_cost ν).2
  rcases le_total ν (363/1000) with he | he
  · have hx : [] ++ [] ++ xs.take 1 ++ (xs.drop 1 ++ ys) = xs ++ ys := by
      rw [List.nil_append,List.nil_append,← List.append_assoc,List.take_append_drop]
    rw [← hx] at hr ⊢
    have hh : mass v (xs.take 1) = term v xs 0 := by
      change acc v xs 1 = _
      rw [acc_succ,acc_zero,zero_add]
    have h0 := h.cap 0
    have hu := h.low (by decide : 0 ≤ 3)
    have hh' := reserve (m := m) (ν := ν) hr (by simpa using quota_pos hm hn)
      (by rw [mass_nil]; unfold span level; linarith) hh.le (Or.inl hh.ge)
    exact hh'.hidden (shortPlan hn hn' (Or.inl ⟨he,by linarith,h0⟩))
  have ha : mass v (xs.take 1) ≤ quota m ν := by
    change acc v xs 1 ≤ _
    rw [acc_succ,acc_zero]
    unfold quota left
    linarith [hm.first rfl,h.cap 0,(split_cost ν).1]
  have hb : mass v ((xs.drop 1).take 1) ≤ span ν - term v xs 2 := by
    rw [weight_one]
    unfold span level
    linarith [h.cap 1,h.third hm.lo]
  have hx : xs.take 1 ++ (xs.drop 1).take 1 ++ (xs.drop 2).take 1 ++
      (xs.drop 3 ++ ys) = xs ++ ys := by
    rw [← List.append_assoc,List.append_assoc (xs.take 1 ++ _),← List.drop_drop
      (i := 1) (j := 2),List.take_append_drop,cut_one xs 1]
  rw [← hx] at hr ⊢
  have hh := reserve hr ha hb (weight_one (v := v) (xs := xs) 2).le
    (Or.inl (weight_one _).ge)
  exact hh.hidden (shortPlan hn hn' (Or.inr ⟨he,
    by linarith [h.low (by decide : 2 ≤ 3)],by linarith [h.third hm.lo]⟩))

omit hm in
theorem place {l r : List α} (hn : 454425/1000000 ≤ ν) (_hn' : ν ≤ 1/2)
    (hp : xs.Perm (l++r)) (hl : mass v l ≤ quota m ν) (hr : mass v r ≤ span ν)
    (he : m + mass v xs + tailBudget + 1/100000 + 4*mass v r ≤
      19998/10000 - 5*ν/2) : Flexible v m ν (xs ++ ys) := by
  let U := (19998/10000 - 5*ν/2 - (m + mass v xs + tailBudget + 1/100000))/4
  let B := min (span ν) U
  have ha := perm_mass (v := v) hp
  rw [mass_append] at ha
  have hR : mass v r ≤ B := le_min hr (by unfold U; linarith)
  have ht : tailBudget ≤ (quota m ν - mass v l) + (B - mass v r) := by
    have hx := (long_values hn).1
    have hb : tailBudget + mass v xs - quota m ν ≤ B := by
      apply le_min
      · unfold quota tailBudget upperExp; linarith [level_cost ν,h.cost']
      unfold U quota tailBudget upperExp
      linarith [h.cost']
    linarith
  obtain ⟨a,b,hp',hL',hR'⟩ := (hy.1.mono ht).pack (sub_nonneg.mpr hl) (sub_nonneg.mpr hR)
  have hh : (xs ++ ys).Perm ((l++a) ++ (r++b)) := by
    refine (hp.append hp').trans ?_
    simpa only [List.append_assoc] using (List.perm_append_comm_assoc r a b).append_left l
  right
  refine ⟨by linarith,l++a,r++b,hh,by rw [mass_append]; linarith,?_,?_⟩
  · rw [mass_append]
    linarith [show B ≤ span ν from min_le_left _ _]
  have hb : mass v r + mass v b ≤ U :=
    (show mass v r + mass v b ≤ B by linarith).trans (min_le_right _ _)
  have he' := perm_mass (v := v) hp'
  rw [mass_append] at he'
  rw [mass_append,mass_append]
  unfold U at hb
  linarith [hy.2]

theorem late (hn : 454425/1000000 ≤ ν) (hn' : ν ≤ 1/2) :
    Flexible v m ν (xs ++ ys) := by
  by_cases ha : mass v xs ≤ quota m ν
  · exact h.place hy hn hn' (l := xs) (r := []) (by simp) ha
      (by simpa using span_nonneg hn') (by
        rw [mass_nil]; unfold tailBudget upperExp; linarith [h.cost'])
  have hx := (long_values hn).1
  have hl := h.low (by decide : 3 ≤ 3)
  have hh := h.mono (by decide : 2 ≤ (3:ℕ))
  have ht : term v xs 3 ≤ 7/100 := hh.trans (h.third hm.lo)
  have hr : mass v (xs.drop 3) = term v xs 3 := by
    have he : (xs.drop 3).take 1 = xs.drop 3 := List.take_of_length_le (by simp [h.len])
    rw [← he,weight_one]
  have he : mass v xs = mass v (xs.take 3) + mass v (xs.drop 3) :=
    by rw [← mass_append,List.take_append_drop]
  unfold quota at ha
  refine h.place hy hn hn' (l := xs.take 3) (r := xs.drop 3)
    (by rw [List.take_append_drop]) ?_ ?_ ?_
  · unfold quota; linarith [h.cost']
  · linarith [h.cost,level_cost ν]
  unfold tailBudget upperExp
  linarith [h.cost]

theorem repair_pack (hn : 333/1000 ≤ ν) (hn' : ν ≤ 1/2) :
    Flexible v m ν (xs ++ ys) := by
  rcases le_total ν (372/1000) with ha | ha
  · exact Or.inl (h.short hy hm hn ha)
  rcases le_total ν (454425/1000000) with hb | hb
  · exact Or.inl (reserve_zero (h.combined_room hy hm ν)
      (quota_pos hm hn) (mediumPlan ha hb))
  exact h.late hy hm hb hn'

end Head
end WangS4.Pack

end
end

section

noncomputable section
namespace WangS4.Pack
open WangS1 WangS1.Split
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

variable {k J r t : ℕ} {m ν : ℝ} {s : ArithmeticFunction ℂ}
  {v : Fin r → ℝ} {u : Fin t → ℝ}
  {g : Fin r → ArithmeticFunction ℂ} {h : Fin t → ArithmeticFunction ℂ}

theorem joined_packet (hg : Rows k v g) (hh : Rows k u h)
    (hv : Head m v (List.finRange r)) (hu : Tail u (List.finRange t))
    (hm : Region true m) (hs : Bounded 1 s) (hl : Length k (m+1/100000) s)
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2)
    (hJ : r+t+2+(r+t+2)+1 ≤ J) (z : ℂ) :
    FlexExpansion k J ν (fun n => (z * (s * ((∏ a, g a) * ∏ b, h b)) n).re) (8*‖z‖) := by
  let xs := (List.finRange r).map (Sum.inl : Fin r → Fin r ⊕ Fin t)
  let ys := (List.finRange t).map (Sum.inr : Fin t → Fin r ⊕ Fin t)
  let V := Sum.elim v u
  let G := Sum.elim g h
  have hG : Rows k V G := by
    constructor
    · rintro (a|b)
      · exact hg.bounded a
      exact hh.bounded b
    · rintro (a|b)
      · exact hg.size a
      exact hh.size b
    rintro (a|b)
    · exact hg.rough a
    exact hh.rough b
  have hx : Head m V xs := hv.map rfl
  have hy : Tail V ys := hu.map rfl
  have hpack := hx.repair_pack hy hm hν hν'
  have hw := flex_packet hG hs hl hpack (J := J) (by simpa [xs,ys]) z
  have he : ((xs++ys).map G).prod = (∏ a, g a) * ∏ b, h b := by
    simp only [xs,ys,List.map_append,List.prod_append,List.map_map,Fin.prod_univ_def]
    rfl
  rwa [he] at hw

def combine (s : ArithmeticFunction ℂ) (a b : ℕ → ℂ) (n : ℕ) :=
  (∑ d ∈ n.divisors, s d * ∑ e ∈ (n/d).divisors, a e * b (n/d/e)).re

theorem combine_sum {ι κ : Type*} [Fintype ι] [Fintype κ] {a b : ℕ → ℂ}
    {w : ι → ℂ} {z : κ → ℂ} {f : ι → ArithmeticFunction ℂ} {g : κ → ArithmeticFunction ℂ}
    (ha : ∀ d, a d = ∑ j, w j * f j d) (hb : ∀ d, b d = ∑ j, z j * g j d) (n : ℕ) :
    combine s a b n =
      ∑ c : ι × κ, (w c.1 * z c.2 * (s * (f c.1 * g c.2)) n).re := by
  have hh (d m : ℕ) : a d * b m =
      ∑ c : ι × κ, w c.1 * z c.2 * (f c.1 d * g c.2 m) := by
    rw [ha,hb,Fintype.sum_prod_type,sum_mul]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by ring
  rw [combine,← Complex.re_sum]
  apply congrArg Complex.re
  symm
  simp_rw [convolution_apply,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [hh,mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem combine_series {a b : ℕ → ℂ}
    (ha : Series k r (fun v => Head m v (List.finRange r)) a)
    (hb : Series k t (fun u => Tail u (List.finRange t)) b)
    (hm : Region true m) (hs : Bounded 1 s) (hl : Length k (m+1/100000) s)
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2)
    (hJ : r+t+2+(r+t+2)+1 ≤ J) :
    FlexExpansion k J ν (combine s a b)
      (8 * rosserExpansionCost (2^k) r * rosserExpansionCost (2^k) t) := by
  obtain ⟨ι,hι,w,v,g,hw,hg,he⟩ := ha
  obtain ⟨κ,hκ,z,u,h,hz,hh,hd⟩ := hb
  have hp (c : ι × κ) := joined_packet (hg c.1).1 (hh c.2).1 (hg c.1).2 (hh c.2).2
    hm hs hl hν hν' hJ (w c.1 * z c.2)
  apply (FlexExpansion.sum _ _ hp).transfer
  · rw [Fintype.sum_prod_type,mul_assoc]
    simp_rw [norm_mul,← mul_sum,← sum_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hw hz (by positivity) (expansion_nonneg k r))
      (by norm_num)
  exact combine_sum (f := fun j => ∏ b, g j b) (g := fun l => ∏ b, h l b) he hd

end WangS4.Pack

end
end

section

noncomputable section
namespace WangS4.Pack
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split

variable {k L D E J R : ℕ} {m η ν : ℝ} {P Q : Finset ℕ}

theorem combine_ranks {M U : ArithmeticFunction ℝ} {a : ℕ → ℂ} {b : Fin (R+1) → ℕ → ℂ}
    (s : ArithmeticFunction ℝ) (ha : ∀ d, M d = (a d).re)
    (ha' : ∀ d, (a d).im = 0)
    (hb : ∀ d, U d = ∑ r : Fin (R+1), (-1:ℝ)^r.val * (b r d).re) (n : ℕ) :
    (s * (M * U)) n =
      ∑ r : Fin (R+1), (-1:ℝ)^r.val * combine (liftSeed s) a (b r) n := by
  simp only [convolution_apply,ha,hb,combine,mul_sum,Complex.re_sum]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro r _
  rw [show liftSeed s d = (s d : ℂ) from rfl]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,ha',zero_mul,sub_zero]
  ring

theorem plain_rank (f : Frame k D P) (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R)
    (hp : ∀ p ∈ P, ((2^k:ℕ):ℝ)^η ≤ p) (d : ℕ) :
    rosserArithmeticWeight P D true d =
      ∑ r : Fin (R+1), (-1:ℝ)^r.val *
        (∑ j ∈ boxProfiles P (2^k) r.val D true, rosserBoxCount P j D true d).re := by
  have h := rank_expansion (e := false) (m := 0) f hη hR hp d
  simpa [stopAt,goodUpper_empty,selected,safeBoxes] using h

theorem repair_expansion (f : Frame k E P) (g : Frame k D Q)
    (hm : Region true m) (hD : (D:ℝ) ≤ (2^k:ℝ)^upperExp)
    (hk : (R+2)*100000 ≤ k) (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R)
    (hp : ∀ p ∈ Q, ((2^k:ℕ):ℝ)^η ≤ p)
    (hr : ∀ p ∈ P, p ∉ r3Primes (2^k)) (hr' : ∀ p ∈ Q, p ∉ r3Primes (2^k))
    (hJ : 4+R+2+(4+R+2)+1 ≤ J)
    (s : ArithmeticFunction ℝ) (hs : Bounded 1 (liftSeed s))
    (hl : Length k (m+1/100000) (liftSeed s)) (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) :
    FlexExpansion k J ν (↑(s * (marked (fun _ => bad k m) 0 P *
      rosserArithmeticWeight Q D true)) : ℕ → ℝ)
      (∑ r : Fin (R+1), 8 * rosserExpansionCost (2^k) 4 *
        rosserExpansionCost (2^k) r.val) := by
  let a (d : ℕ) := ∑ j ∈ chosen k P m, rosserBoxCount P j (2^k) false d
  let b (r : Fin (R+1)) (d : ℕ) :=
    ∑ j ∈ boxProfiles Q (2^k) r.val D true, rosserBoxCount Q j D true d
  have hk' : 0 < k := by omega
  have ha : Series k 4 (fun v => Head m v (List.finRange 4)) a := by
    refine series_of_boxes f hk' (f.level₂.trans f.level_cap) le_rfl hr chosen_sub ?_
    intro j hj
    obtain ⟨x,hx,ht,hb⟩ := chosen_mem j hj
    rw [← weight_eq hx]
    exact head_of_bad ht hb
  have hb (r : Fin (R+1)) :
      Series k r.val (fun u => Tail u (List.finRange _)) (b r) := by
    refine series_of_boxes g hk' g.level₂ g.level_cap hr' (Subset.refl _) ?_
    have hk'' : (r.val + 2)*100000 ≤ k :=
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_of_lt_succ r.isLt) _)).trans hk
    intro j hj
    have hd := box_data hk'' g.prime (by norm_num [upperExp] : 0 ≤ upperExp) hD hj
    exact ⟨hd.room,hd.total⟩
  let c (r : Fin (R+1)) (n : ℕ) := (-1:ℝ)^r.val * combine (liftSeed s) a (b r) n
  have he (r : Fin (R+1)) : FlexExpansion k J ν (c r)
      (8 * rosserExpansionCost (2^k) 4 * rosserExpansionCost (2^k) r.val) :=
    (combine_series ha (hb r) hm hs hl hν hν' (show 4+r.val+2+(4+r.val+2)+1 ≤ J by omega)).scale _
      (by simp [abs_pow])
  apply (FlexExpansion.sum c _ he).transfer le_rfl
  intro n
  exact combine_ranks (M := marked (fun _ => bad k m) 0 P) (U := rosserArithmeticWeight Q D true)
    (a := a) (b := b) s
    (chosen_eq hk' hm.lo (fun p h => ⟨f.prime p h,f.odd p h⟩) f.cap)
    (fun d => boxes_real _ _ _ d _)
    (plain_rank g hη hR hp) n

end WangS4.Pack

end
end
