import Mathlib
import Conjectures.Goldbach.RefinedChenCount17693.WangBaseDensity
import Conjectures.Goldbach.RefinedChenCount17693.WangBaseNineFactors

/- SPDX-License-Identifier: Apache-2.0
Adapted by Tazocin from nnzphy, Goldbach-Proofs.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/acd786e73c02e7cfeba4e7cda998230a839c7413/lean/Conjectures/Goldbach/PortWangSieveS1BaseCountLowerPremise/Simplex.lean
Use the compatible Suzuki lemmas alongside the required Chen G3 proof.
-/


section

/-! A count of ordered tuples of nonnegative integers whose sum belongs
to a closed interval. We use the exact difference of two simplex counts
before taking an upper bound. -/
noncomputable section
namespace WangSieve.Volume
open Finset

def below (n l : ℕ) : ℕ := if l = 0 then 0 else (l-1+n).choose n

def count (n l u : ℕ) : ℝ := ((u+n).choose n : ℝ) - (below n l : ℝ)

theorem sum_shift (n u : ℕ) :
    ∑ i ∈ range (u+1), ((u-i+n).choose n : ℝ) = ((u+(n+1)).choose (n+1) : ℝ) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero,ih]
    rw [show u+1+(n+1) = (u+1+n)+1 by omega,Nat.choose_succ_succ',Nat.cast_add,
      show u+1+n = u+(n+1) by omega,add_comm]

theorem sum_below (n l u : ℕ) (h : l ≤ u) :
    ∑ i ∈ range (u+1), (below n (l-i) : ℝ) = below (n+1) l := by
  induction l generalizing u with
  | zero => simp [below]
  | succ l ih =>
    obtain _|u := u
    · omega
    have e : (∑ i ∈ range (u+1+1), (below n (l+1-i) : ℝ)) =
        ∑ i ∈ range (l+1), ((l-i+n).choose n : ℝ) := by
      rw [← sum_subset (range_mono (show l+1 ≤ u+1+1 by omega))
        (f := fun i => (below n (l+1-i) : ℝ)) (by
          intro i _ hi
          simp only [mem_range] at hi
          rw [Nat.sub_eq_zero_of_le (by omega : l+1 ≤ i)]
          simp [below])]
      refine sum_congr rfl fun i hi => ?_
      simp only [mem_range] at hi
      rw [below,ite_eq_right (by omega : l+1-i ≠ 0),show l+1-i-1 = l-i by omega]
    rw [e,sum_shift,below,ite_eq_right (by omega : l+1 ≠ 0),Nat.add_sub_cancel]

theorem count_succ (n l u : ℕ) (h : l ≤ u) :
    (∑ i ∈ range (u+1), count n (l-i) (u-i)) = count (n+1) l u := by
  simp only [count,sum_sub_distrib,sum_below n l u h,sum_shift]

theorem count_nonneg (n : ℕ) {l u : ℕ} (h : l ≤ u) : 0 ≤ count n l u := by
  unfold count below
  refine sub_nonneg.mpr (Nat.cast_le.mpr ?_)
  split
  · exact Nat.zero_le _
  · exact Nat.choose_le_choose n (by omega)

theorem five (l u : ℕ) :
    count 5 l u * 120 ≤ ((u:ℝ)+5)^5 - (l:ℝ)^5 := by
  have asc (m : ℕ) : (((m+5).choose 5:ℕ):ℝ)*120 =
      ((m:ℝ)+1)*((m:ℝ)+2)*((m:ℝ)+3)*((m:ℝ)+4)*((m:ℝ)+5) := by
    have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.ascFactorial_eq_factorial_mul_choose m 5)
    norm_num [Nat.ascFactorial,Nat.factorial] at he
    linarith only [he]
  unfold count
  rw [sub_mul,asc]
  apply sub_le_sub
  · rw [show ((u:ℝ)+5)^5 = ((u:ℝ)+5)*((u:ℝ)+5)*((u:ℝ)+5)*((u:ℝ)+5)*((u:ℝ)+5) by ring]
    gcongr <;> norm_num
  · cases l with
    | zero => norm_num [below]
    | succ l =>
      rw [below,ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one,asc,Nat.cast_succ,
        show ((l:ℝ)+1)^5 = ((l:ℝ)+1)*((l:ℝ)+1)*((l:ℝ)+1)*((l:ℝ)+1)*((l:ℝ)+1) by ring]
      gcongr <;> norm_num

end WangSieve.Volume

end
end

section

/-! Symmetrisation of distinct prime factors in a slab. The weights of
each unit bin are bounded separately, so the integer count is independent
of the primes and of the dyadic exponent. -/
noncomputable section
namespace WangSieve.Volume
open Finset

def shell (Q : Finset ℕ) (d : ℕ → ℕ) (n l u : ℕ) : Finset (Finset ℕ) :=
  (Q.powersetCard n).filter fun s => l ≤ (∑ r ∈ s, d r) ∧ (∑ r ∈ s, d r) ≤ u

abbrev Pair := Σ _ : ℕ, Finset ℕ

def allPairs (Q : Finset ℕ) (d : ℕ → ℕ) (n l u : ℕ) : Finset Pair :=
  (Q.filter (fun p => d p ≤ u)).sigma fun p => shell Q d n (l-d p) (u-d p)

def join (x : Pair) := insert x.1 x.2
def val (g : ℕ → ℝ) (x : Pair) := g x.1 * ∏ r ∈ x.2, g r
def pull (s : Finset ℕ) (p : ℕ) : Pair := ⟨p,s.erase p⟩

variable {Q s : Finset ℕ} {d : ℕ → ℕ} {n l u p : ℕ} {g : ℕ → ℝ}

theorem pair_nn (hg : ∀ p ∈ Q, 0 ≤ g p) {x : Pair} (hx : x ∈ allPairs Q d n l u) :
    0 ≤ val g x := by
  obtain ⟨hp,hr⟩ := mem_sigma.mp hx
  have hsub := (mem_powersetCard.mp (mem_filter.mp hr).1).1
  exact mul_nonneg (hg _ (mem_filter.mp hp).1) (prod_nonneg fun _ hm => hg _ (hsub hm))

theorem pull_good (hs : s ∈ shell Q d (n+1) l u) (hp : p ∈ s) :
    pull s p ∈ (allPairs Q d n l u).filter (fun x => join x = s) := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hs
  obtain ⟨hQ,hc⟩ := mem_powersetCard.mp h₁
  rw [← add_sum_erase _ _ hp] at h₂ h₃
  unfold pull
  refine mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_filter.mpr ⟨hQ hp,?_⟩,
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset p s).trans hQ,?_⟩,?_,?_⟩⟩,
    insert_erase hp⟩
  · change d p ≤ u
    omega
  · change (s.erase p).card = n
    rw [card_erase_of_mem hp,hc,Nat.add_sub_cancel]
  · change l-d p ≤ ∑ r ∈ s.erase p, d r
    omega
  · change (∑ r ∈ s.erase p, d r) ≤ u-d p
    omega

theorem fiber_bound (hg : ∀ p ∈ Q, 0 ≤ g p) (hs : s ∈ shell Q d (n+1) l u) :
    ((n:ℝ)+1) * (∏ r ∈ s, g r) ≤
      ∑ x ∈ (allPairs Q d n l u).filter (fun x => join x = s), val g x := by
  have hi : Set.InjOn (pull s) (s : Set ℕ) := fun _ _ _ _ h => congrArg Sigma.fst h
  have hsub : s.image (pull s) ⊆ (allPairs Q d n l u).filter (fun x => join x = s) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact pull_good hs hp
  calc
    _ = ∑ _ ∈ s, ∏ r ∈ s, g r := by
      rw [sum_const,(mem_powersetCard.mp (mem_filter.mp hs).1).2,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    _ = ∑ x ∈ s.image (pull s), val g x := by
      rw [sum_image hi]
      exact sum_congr rfl fun p hp => (mul_prod_erase _ _ hp).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ hx _ => pair_nn hg (mem_filter.mp hx).1

theorem reduce (hg : ∀ p ∈ Q, 0 ≤ g p) (d : ℕ → ℕ) (n l u : ℕ) :
    ((n:ℝ)+1) * (∑ s ∈ shell Q d (n+1) l u, ∏ r ∈ s, g r) ≤
      ∑ p ∈ Q.filter (fun p => d p ≤ u),
        g p * ∑ s ∈ shell Q d n (l-d p) (u-d p), ∏ r ∈ s, g r := by
  rw [mul_sum]
  refine (sum_le_sum fun s hs => fiber_bound hg hs).trans ?_
  refine (sum_fiberwise_le_sum_of_sum_fiber_nonneg
    (fun _ _ => sum_nonneg fun _ hz => pair_nn hg (mem_filter.mp hz).1)).trans ?_
  rw [allPairs,sum_sigma]
  apply le_of_eq
  simp only [val,mul_sum]

theorem aggregate (h : l ≤ u) {C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ i ≤ u, (∑ p ∈ Q.filter (fun p => d p = i), g p) ≤ C) (n : ℕ) :
    (∑ p ∈ Q.filter (fun p => d p ≤ u), g p * (C^n * count n (l-d p) (u-d p))) ≤
      C^(n+1) * count (n+1) l u := by
  let A := Q.filter (fun p => d p ≤ u)
  have hA : ∀ p ∈ A, d p ∈ range (u+1) :=
    fun _ hp => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
  rw [← sum_fiberwise_of_maps_to hA,← count_succ n l u h,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' : i ≤ u := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have he : A.filter (fun p => d p = i) = Q.filter (fun p => d p = i) := by
    ext p
    simp only [A,mem_filter]
    grind
  rw [he]
  have hn := count_nonneg n (show l-i ≤ u-i by omega)
  calc
    _ = (∑ p ∈ Q.filter (fun p => d p = i), g p) * (C^n * count n (l-i) (u-i)) := by
      rw [sum_mul]
      exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    _ ≤ C * (C^n * count n (l-i) (u-i)) :=
      mul_le_mul_of_nonneg_right (hm i hi') (by positivity)
    _ = _ := by rw [pow_succ',mul_assoc]

theorem shell_bound (hg : ∀ p ∈ Q, 0 ≤ g p) {C : ℝ} (hc : 0 ≤ C)
    (n l u : ℕ) (h : l ≤ u)
    (hm : ∀ i ≤ u, (∑ p ∈ Q.filter (fun p => d p = i), g p) ≤ C) :
    (n.factorial:ℝ) * (∑ s ∈ shell Q d n l u, ∏ r ∈ s, g r) ≤ C^n * count n l u := by
  induction n generalizing l u with
  | zero =>
    by_cases hl : l = 0
    · subst l; simp [shell,count,below,sum_filter]
    · simp [shell,count,below,hl,sum_filter]
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_comm _ (n.factorial:ℝ),mul_assoc]
    refine (mul_le_mul_of_nonneg_left (reduce hg d n l u) (by positivity)).trans ?_
    rw [mul_sum]
    refine le_trans ?_ (aggregate (Q := Q) h hc hm n)
    refine sum_le_sum fun p hp => ?_
    have hs := mem_filter.mp hp
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ih _ _ (Nat.sub_le_sub_right h (d p))
      (fun i hi => hm i (hi.trans (Nat.sub_le _ _)))) (hg _ hs.1)

end WangSieve.Volume

end
end

section

/-! A certificate for the outer 127 strips. The typical coordinate is
measured in units of one millionth of the dyadic exponent. All divisions
in the certificate are rounded upwards, strip by strip. -/
noncomputable section
namespace WangSieve.Volume
open Finset

def a (i : ℕ) := 58150 + 80*i
def b (i : ℕ) := a i + 80
def lo (i : ℕ) := 499695 - (436725 + 600*i)
def hi (i : ℕ) := 546330 - 8*a i
def inflate : ℝ := 1001/1000

theorem inflate_pos : 0 < inflate := by norm_num [inflate]
theorem a_min (i : ℕ) : 58150 ≤ a i := by unfold a; omega
theorem a_pos (i : ℕ) : 0 < a i := Nat.lt_of_lt_of_le (by decide) (a_min i)

theorem limits {i : ℕ} (hi' : i < 127) :
    lo i ≤ hi i ∧ a i + hi i + 1 ≤ 150000 ∧ b i ≤ 100000 := by
  unfold lo hi b a
  omega

def num (i : ℕ) : ℕ := 80*(b i-58150)*1001^7*((hi i+5)^5-(lo i)^5)
def den (i : ℕ) : ℕ := 58150*(a i)^5*(a i+lo i)*1000^7*14400
def roundUp (i : ℕ) : ℕ := num i * 10^15 / den i + 1

def total : ℕ → ℕ
  | 0 => 0
  | n+1 => total n + roundUp n

theorem total_sum (n : ℕ) : total n = ∑ i ∈ range n, roundUp i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem certificate : total 127 = 102795409 := by decide +kernel

def outer (i : ℕ) : ℝ :=
  (inflate * (((b i:ℝ)-58150)/58150)) * (inflate * (80/(a i:ℝ))) *
    (inflate^5 * (((hi i:ℝ)+5)^5 - (lo i:ℝ)^5) /
      (14400*(a i:ℝ)^4*((a i:ℝ)+lo i)))

theorem outer_eq {i : ℕ} (hi' : i < 127) : outer i = (num i:ℝ) / den i := by
  have h₀ := a_pos i
  have h₁ := (limits hi').1
  have h₂ : 58150 ≤ b i := by unfold b; have := a_min i; omega
  have h₃ : (lo i)^5 ≤ (hi i+5)^5 := Nat.pow_le_pow_left (by omega) 5
  unfold outer inflate num den
  rw [Nat.cast_mul,Nat.cast_sub h₃]
  push_cast [Nat.cast_sub h₂]
  field_simp
  ring

theorem outer_bound {i : ℕ} (hi' : i < 127) :
    outer i ≤ (roundUp i:ℝ)/10^15 := by
  rw [outer_eq hi']
  have hd : 0 < den i := by have := a_pos i; unfold den; positivity
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hd) (by norm_num)]
  have hu : num i * 10^15 < roundUp i * den i :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  exact_mod_cast hu.le

theorem grid_bound : (∑ i ∈ range 127, outer i) ≤ 105/1000000000 := by
  refine (sum_le_sum (fun i hi => outer_bound (mem_range.mp hi))).trans ?_
  rw [← sum_div,← Nat.cast_sum,← total_sum,certificate]
  norm_num

end WangSieve.Volume

end
end

section

/-! Uniform bounds on the harmonic mass in a strip and on the tilted
mass in any single unit cell. -/
noncomputable section
namespace WangSieve.Volume
open Finset Filter WangS1

def coord (k p : ℕ) : ℝ := 1000000 * bin k p
def admitted (k p : ℕ) := (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ)

def Regular (k : ℕ) (Q : Finset ℕ) : Prop :=
  (∀ p ∈ Q, p.Prime ∧ 2 < p) ∧
  ∀ S ⊆ Q, ∀ c d : ℕ, 58150 ≤ c → c < d → d ≤ 150000 →
    (∀ p ∈ S, (c:ℝ) ≤ coord k p ∧ coord k p ≤ d ∧ admitted k p) →
    (∑ p ∈ S, phiWeight p) ≤ inflate * (((d:ℝ)-c)/c)

theorem eventually_regular :
    ∀ᶠ k : ℕ in atTop, ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ Odd p) → Regular k Q := by
  filter_upwards [prime_harmonic (1/1000000000) (1/20) (by norm_num) (by norm_num)]
    with k h Q hQ
  have hp (p : ℕ) (hq : p ∈ Q) : p.Prime ∧ 2 < p := by
    obtain ⟨hp,ho⟩ := hQ p hq
    refine ⟨hp,lt_of_le_of_ne hp.two_le ?_⟩
    rintro rfl
    norm_num [Nat.odd_iff] at ho
  refine ⟨hp,?_⟩
  intro S hs c d hc hcd hd hi
  have hc' : (58150:ℝ) ≤ c := by exact_mod_cast hc
  have hd' : (d:ℝ) ≤ 150000 := by exact_mod_cast hd
  have hcd' : (c:ℝ) + 1 ≤ d := by exact_mod_cast hcd
  have hpos : (0:ℝ) < c := by linarith
  have hpos' : (0:ℝ) < d := by linarith
  refine (h S (fun p ha => hp p (hs ha)) ((c:ℝ)/1000000) ((d:ℝ)/1000000)
    (by linarith) (by linarith) (by linarith) ?_).trans ?_
  swap
  · have he := Real.log_le_sub_one_of_pos (show (0:ℝ)<(d:ℝ)/c by positivity)
    rw [div_div_div_cancel_right₀ (by norm_num : (1000000:ℝ) ≠ 0)]
    unfold inflate
    refine (add_le_add_left he _).trans ?_
    field_simp
    <;> linarith
  · intro p ha
    obtain ⟨h₁,h₂,h₃⟩ := hi p ha
    unfold coord at *
    exact ⟨by linarith,by linarith,h₃⟩

def interval (k : ℕ) (Q : Finset ℕ) (c d : ℕ) : Finset ℕ :=
  Q.filter fun p => (c:ℝ) ≤ coord k p ∧ coord k p ≤ d ∧
    (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ)

def rest (k : ℕ) (Q : Finset ℕ) (i : ℕ) := interval k Q (a i) 90000
def shift (k i p : ℕ) := ⌊coord k p⌋₊ - a i
def tilted (k i p : ℕ) := ((a i:ℝ) + shift k i p) * phiWeight p

variable {k p i : ℕ} {Q : Finset ℕ}

theorem Regular.mass (h : Regular k Q) {c d : ℕ} (hc : 58150 ≤ c) (hcd : c < d)
    (hd : d ≤ 150000) :
    (∑ p ∈ interval k Q c d, phiWeight p) ≤ inflate * (((d:ℝ)-c)/c) :=
  h.2 _ (filter_subset _ _) c d hc hcd hd (fun _ hp => (mem_filter.mp hp).2)

theorem Regular.pos (h : Regular k Q) (hp : p ∈ Q) : 0 ≤ phiWeight p :=
  (phiWeight_bounds (h.1 p hp).2).1

theorem shift_bounds (hp : (a i:ℝ) ≤ coord k p) :
    (a i:ℝ) + shift k i p ≤ coord k p ∧ coord k p < (a i:ℝ) + shift k i p + 1 := by
  rw [← Nat.cast_add,shift,Nat.add_sub_of_le (Nat.le_floor hp)]
  exact ⟨Nat.floor_le ((Nat.cast_nonneg _).trans hp),Nat.lt_floor_add_one _⟩

theorem Regular.cell (h : Regular k Q) (hi' : i < 127) {j : ℕ} (hj : j ≤ hi i) :
    (∑ p ∈ (rest k Q i).filter (fun p => shift k i p = j), tilted k i p) ≤ inflate := by
  let S := (rest k Q i).filter (fun p => shift k i p = j)
  have hsub : S ⊆ Q := (filter_subset _ _).trans (filter_subset _ _)
  have ha := a_min i
  have he (p : ℕ) (hp : p ∈ S) : ((a i+j:ℕ):ℝ) ≤ coord k p ∧
      coord k p ≤ ((a i+j+1:ℕ):ℝ) ∧ admitted k p := by
    obtain ⟨hm,hp'⟩ := mem_filter.mp hp
    obtain ⟨_,hl,_,hh⟩ := mem_filter.mp hm
    obtain ⟨hx,hy⟩ := shift_bounds hl
    rw [hp'] at hx hy
    push_cast
    exact ⟨hx,hy.le,hh⟩
  have hh := (limits hi').2.1
  have hb := h.2 S hsub (a i+j) (a i+j+1) (by omega) (by omega) (by omega) he
  have hx : (0:ℝ) < ((a i+j:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < a i+j)
  rw [Nat.cast_add _ 1,Nat.cast_one,add_sub_cancel_left] at hb
  calc
    _ = ((a i+j:ℕ):ℝ) * ∑ p ∈ S, phiWeight p := by
      rw [mul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [tilted,(mem_filter.mp hp).2,Nat.cast_add]
    _ ≤ ((a i+j:ℕ):ℝ) * (inflate * (1/((a i+j:ℕ):ℝ))) :=
      mul_le_mul_of_nonneg_left hb hx.le
    _ = _ := by field_simp

end WangSieve.Volume

end
end

section

/-! Turning the integer shell count back into a weighted bound. -/
noncomputable section
namespace WangSieve.Volume
open Finset

theorem product_linear (c : ℝ) (hc : 0 ≤ c) (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p)
    (s : Finset ℕ) :
    c^s.card * (c + ∑ p ∈ s, g p) ≤ c * ∏ p ∈ s, (c + g p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [card_insert_of_notMem hp, pow_succ,sum_insert hp,prod_insert hp]
    have hs : 0 ≤ ∑ p ∈ s, g p := sum_nonneg fun i _ => hg i
    calc
      _ ≤ (c^s.card * (c + ∑ p ∈ s, g p)) * (c + g p) := by
        linarith only [mul_nonneg (mul_nonneg (pow_nonneg hc s.card) hs) (hg p)]
      _ ≤ _ := by
        rw [mul_left_comm c,← mul_comm (c + g p)]
        exact mul_le_mul_of_nonneg_left ih (add_nonneg hc (hg p))

def top (k : ℕ) (Q : Finset ℕ) (i : ℕ) :=
  shell (rest k Q i) (shift k i) 5 (lo i) (hi i)

def topLimit (i : ℕ) : ℝ :=
  inflate^5 * (((hi i:ℝ)+5)^5 - (lo i:ℝ)^5) /
    (14400*(a i:ℝ)^4*((a i:ℝ)+lo i))

variable {k i : ℕ} {Q s : Finset ℕ}

theorem sub_top (hs : s ∈ top k Q i) : s ⊆ Q :=
  (mem_powersetCard.mp (mem_filter.mp hs).1).1.trans (filter_subset _ _)

theorem tilted_le (h : Regular k Q) (hs : s ∈ top k Q i) :
    (a i:ℝ)^4*((a i:ℝ)+lo i) * (∏ p ∈ s, phiWeight p) ≤ ∏ p ∈ s, tilted k i p := by
  obtain ⟨hc,hl,_⟩ := mem_filter.mp hs
  have ha : 0 < (a i:ℝ) := Nat.cast_pos.mpr (a_pos i)
  have he := product_linear (a i) ha.le (fun p => (shift k i p:ℝ))
    (fun _ => Nat.cast_nonneg _) s
  rw [(mem_powersetCard.mp hc).2,← Nat.cast_sum] at he
  unfold tilted
  rw [prod_mul_distrib]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun p hp => h.pos (sub_top hs hp))
  calc
    _ ≤ (a i:ℝ)^4*((a i:ℝ)+((∑ p ∈ s, shift k i p : ℕ):ℝ)) := by gcongr
    _ ≤ _ := by
      apply le_of_mul_le_mul_left _ ha
      rw [← mul_assoc,← pow_succ']
      exact he

theorem top_limit_nn (hi' : i < 127) : 0 ≤ topLimit i := by
  have h₁ := (limits hi').1
  have h₂ : (lo i:ℝ) ≤ (hi i:ℝ)+5 :=
    (Nat.cast_le.mpr h₁).trans (le_add_of_nonneg_right (by norm_num))
  have h₃ := sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg _) h₂ 5)
  have hp := inflate_pos
  unfold topLimit
  positivity

theorem Regular.top_bound (h : Regular k Q) (hi' : i < 127) :
    (∑ s ∈ top k Q i, ∏ p ∈ s, phiWeight p) ≤ topLimit i := by
  have h₁ := (limits hi').1
  have ha : 0 < (a i:ℝ) := Nat.cast_pos.mpr (a_pos i)
  have hp := inflate_pos
  have hg (p : ℕ) (hm : p ∈ rest k Q i) : 0 ≤ tilted k i p :=
    mul_nonneg (by positivity) (h.pos (mem_filter.mp hm).1)
  have h₂ := shell_bound hg hp.le 5 (lo i) (hi i) h₁ (fun _ hj => h.cell hi' hj)
  have hc : (Nat.factorial 5:ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hc] at h₂
  have he := sum_le_sum (fun s (hs : s ∈ top k Q i) => tilted_le h hs)
  rw [← mul_sum] at he
  unfold topLimit
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = 120*(120*((a i:ℝ)^4*((a i:ℝ)+lo i)*(∑ s ∈ top k Q i, ∏ p ∈ s, phiWeight p))) := by ring
    _ ≤ 120*(inflate^5*count 5 (lo i) (hi i)) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 120)).trans h₂)
        (by norm_num)
    _ = inflate^5 * (count 5 (lo i) (hi i)*120) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (five _ _) (by positivity)

end WangSieve.Volume

end
end

section

/-! Indexing a descending seven-element set by the strip containing
its second-smallest factor. Only upper dyadic coordinates are used. -/
noncomputable section
namespace WangSieve.Volume
open Finset WangS1

theorem which {y : ℝ} (h : 58150 ≤ y) (hl : 8*y ≤ 546330) :
    ∃ i ∈ range 127, (a i:ℝ) ≤ y ∧ y ≤ b i := by
  let i := ⌊(y-58150)/80⌋₊
  have hu : (i:ℝ) ≤ (y-58150)/80 := Nat.floor_le (by linarith)
  have hv : (y-58150)/80 < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hi : (i:ℝ) < 127 := by linarith
  refine ⟨i,mem_range.mpr (by exact_mod_cast hi),?_⟩
  unfold b a
  push_cast
  constructor <;> linarith

variable {s t Q : Finset ℕ} {p q k i : ℕ}

theorem interval_of_bad (hb : bad k 0 s) (hpq : finalPair s p q)
    (hcut : (∑ r ∈ s.erase p, bin k r) + 2*bin k q ≤ 54633/100000) :
    ∃ i ∈ range 127, (a i:ℝ) ≤ coord k q ∧ coord k q ≤ b i := by
  have hc : (s.erase p).card = 6 := by
    rw [card_erase_of_mem hpq.1,hb.1]
    rfl
  have hl := (show largeSeven k s from by simpa using hb.2.2.2) q (mem_erase.mp hpq.2.1).2
  have hle : (∑ _ ∈ s.erase p, bin k q) ≤ ∑ r ∈ s.erase p, bin k r :=
    sum_le_sum fun r hr => bin_mono _ (hpq.2.2.2 r hr)
  rw [sum_const,hc,nsmul_eq_mul,Nat.cast_ofNat] at hle
  apply which <;> unfold coord <;> linarith only [hle,hl.1,hcut]

theorem coord_bounds (hb : bad k 0 s) (hpq : finalPair s p q)
    (hcut : (∑ r ∈ s.erase p, bin k r) + 2*bin k q ≤ 54633/100000)
    (ht : t = (s.erase p).erase q) :
    (999400 ≤ 2*(∑ r ∈ t, coord k r)+2*coord k q+3*coord k p) ∧
    ((∑ r ∈ t, coord k r)+3*coord k q ≤ 546330) := by
  have hr := (show largeSeven k s from by simpa using hb.2.2.2) p hpq.1
  rw [← add_sum_erase _ _ hpq.1, ← add_sum_erase _ _ hpq.2.1,← ht] at hr
  rw [← add_sum_erase _ _ hpq.2.1,← ht] at hcut
  unfold coord
  rw [← mul_sum]
  constructor <;> linarith only [hr.2,hcut]

theorem sum_shift_bounds (hc : t.card = 5) (hw : ∀ r ∈ t, (a i:ℝ) ≤ coord k r) :
    let d := ∑ r ∈ t, shift k i r
    5*(a i:ℝ) + d ≤ (∑ r ∈ t, coord k r) ∧
    (∑ r ∈ t, coord k r) ≤ 5*(a i:ℝ) + d + 5 := by
  have h₁ := sum_le_sum (s := t) fun r hr => (shift_bounds (hw r hr)).1
  have h₂ := sum_le_sum (s := t) fun r hr => (shift_bounds (hw r hr)).2.le
  simp only [sum_add_distrib,sum_const,hc,nsmul_eq_mul,Nat.cast_ofNat,mul_one,
    ← Nat.cast_sum] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem in_shell {d : ℕ} {x y z : ℝ} (hx : 5*(a i:ℝ) + d ≤ x)
    (hx' : x ≤ 5*(a i:ℝ) + d + 5) (hy : (a i:ℝ) ≤ y) (hy' : y ≤ b i)
    (hz : z ≤ y) (h₁ : 999400 ≤ 2*x+2*y+3*z) (h₂ : x+3*y ≤ 546330) :
    lo i ≤ d ∧ d ≤ hi i := by
  constructor
  · have he : (499695:ℝ) ≤ (d:ℝ)+(436725+600*i) := by
      unfold b a at *
      push_cast at *
      linarith
    unfold lo
    exact Nat.sub_le_iff_le_add.mpr (by exact_mod_cast he)
  · have he : (d:ℝ) + 8*(a i:ℝ) ≤ 546330 := by linarith
    have h : d + 8*a i ≤ 546330 := by exact_mod_cast he
    unfold hi
    omega

end WangSieve.Volume

end
end

section

/-! The product of the masses of two end primes and one five-prime
slab covers all exceptional seven-prime prefixes of the first kind. -/
noncomputable section
namespace WangSieve.Volume
open Finset Filter WangS1

abbrev Point := ℕ × ℕ × Finset ℕ
def strip (k : ℕ) (Q : Finset ℕ) (i : ℕ) : Finset Point :=
  interval k Q 58150 (b i) ×ˢ interval k Q (a i) (b i) ×ˢ top k Q i

def decode (x : Point) := insert x.1 (insert x.2.1 x.2.2)
def value (x : Point) := phiWeight x.1 * (phiWeight x.2.1 * ∏ r ∈ x.2.2, phiWeight r)

variable {k i : ℕ} {Q s : Finset ℕ}

theorem Regular.value_nn {x : Point} (h : Regular k Q) (hx : x ∈ strip k Q i) :
    0 ≤ value x := by
  obtain ⟨hp,ht⟩ := mem_product.mp hx
  obtain ⟨hq,hs⟩ := mem_product.mp ht
  exact mul_nonneg (h.pos (mem_filter.mp hp).1) (mul_nonneg (h.pos (mem_filter.mp hq).1)
    (prod_nonneg fun _ hm => h.pos (sub_top hs hm)))

theorem cover (hs : s ∈ badSets (bad k) 0 Q) :
    ∃ i ∈ range 127, ∃ x ∈ strip k Q i, decode x = s ∧ value x = ∏ p ∈ s, phiWeight p := by
  obtain ⟨hsQ,hb⟩ := mem_badSets.mp hs
  obtain ⟨p,q,hpq,hcut⟩ := hb.2.2.1
  obtain ⟨i,hi,hy,hy'⟩ := interval_of_bad hb hpq hcut
  let t := (s.erase p).erase q
  have hp := hpq.1
  have hq := hpq.2.1
  have hqs := (mem_erase.mp hq).2
  have hz : coord k p ≤ coord k q :=
    mul_le_mul_of_nonneg_left (bin_mono _ (hpq.2.2.1 _ hqs)) (by norm_num)
  have hlow := (show largeSeven k s from by simpa using hb.2.2.2) p hp
  have hp' : p ∈ interval k Q 58150 (b i) :=
    mem_filter.mpr ⟨hsQ hp,by unfold coord; push_cast; linarith only [hlow.1],hz.trans hy',hb.2.1 p hp⟩
  have hq' : q ∈ interval k Q (a i) (b i) :=
    mem_filter.mpr ⟨hsQ hqs,hy,hy',hb.2.1 q hqs⟩
  have hcard : t.card = 5 := by
    unfold t
    rw [card_erase_of_mem hq,card_erase_of_mem hp,hb.1]
    rfl
  have hl (r : ℕ) (hr : r ∈ t) : (a i:ℝ) ≤ coord k r :=
    hy.trans (mul_le_mul_of_nonneg_left (bin_mono _ (hpq.2.2.2 _ (mem_erase.mp hr).2))
      (by norm_num))
  have hsub : t ⊆ rest k Q i := by
    intro r hr
    have hr' := (mem_erase.mp (mem_erase.mp hr).2).2
    refine mem_filter.mpr ⟨hsQ hr',hl r hr,?_,hb.2.1 _ hr'⟩
    have hu : bin k r ≤ 9/100 := min_le_left _ _
    unfold coord
    push_cast
    linarith
  obtain ⟨h₁,h₂⟩ := coord_bounds hb hpq hcut (show t = _ from rfl)
  obtain ⟨hx,hx'⟩ := sum_shift_bounds hcard hl
  have ht : t ∈ top k Q i := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub,hcard⟩,
    in_shell hx hx' hy hy' hz h₁ h₂⟩
  refine ⟨i,hi,(p,q,t),mem_product.mpr ⟨hp',mem_product.mpr ⟨hq',ht⟩⟩,?_,?_⟩
  · simp only [decode,t,insert_erase hq,insert_erase hp]
  · rw [← mul_prod_erase _ _ hp,← mul_prod_erase _ _ hq]
    rfl

theorem cover_by_rows (S : Finset (Finset ℕ)) (I : Finset ℕ) (A : ℕ → Finset Point)
    (hg : ∀ i ∈ I, ∀ x ∈ A i, 0 ≤ value x)
    (hc : ∀ s ∈ S, ∃ i ∈ I, ∃ x ∈ A i, decode x = s ∧ value x = ∏ p ∈ s, phiWeight p) :
    (∑ s ∈ S, ∏ p ∈ s, phiWeight p) ≤ ∑ i ∈ I, ∑ x ∈ A i, value x := by
  let T := I.sigma A
  let f : (Σ _ : ℕ, Point) → Finset ℕ := fun z => decode z.2
  let w : (Σ _ : ℕ, Point) → ℝ := fun z => value z.2
  have hw : ∀ z ∈ T, 0 ≤ w z := fun z hz =>
    hg z.1 (mem_sigma.mp hz).1 z.2 (mem_sigma.mp hz).2
  have hT : (∑ z ∈ T, w z) = ∑ i ∈ I, ∑ x ∈ A i, value x := by
    unfold T
    rw [sum_sigma]
  rw [← hT]
  have hh : (∑ s ∈ S, ∑ z ∈ T.filter (fun z => f z = s), w z) ≤ ∑ z ∈ T, w z :=
    sum_fiberwise_le_sum_of_sum_fiber_nonneg
      (fun _ _ => sum_nonneg fun _ hz => hw _ (mem_filter.mp hz).1)
  refine le_trans (sum_le_sum fun s hs => ?_) hh
  obtain ⟨i,hi,x,hx,he,he'⟩ := hc s hs
  let z : (Σ _ : ℕ, Point) := ⟨i,x⟩
  have hz : z ∈ T.filter (fun z => f z = s) :=
    mem_filter.mpr ⟨mem_sigma.mpr ⟨hi,hx⟩,he⟩
  have he' : w z = ∏ p ∈ s, phiWeight p := he'
  rw [← he']
  exact single_le_sum (f := w) (fun _ hz => hw _ (mem_filter.mp hz).1) hz

theorem Regular.all_bound (h : Regular k Q) :
    (∑ s ∈ badSets (bad k) 0 Q, ∏ p ∈ s, phiWeight p) ≤
      ∑ i ∈ range 127, ∑ x ∈ strip k Q i, value x :=
  cover_by_rows _ _ (strip k Q) (fun _ _ _ hx => h.value_nn hx) (fun _ hs => cover hs)

theorem Regular.strip_bound (h : Regular k Q) (hi' : i < 127) :
    (∑ x ∈ strip k Q i, value x) ≤ outer i := by
  have ha := a_min i
  have hab : a i < b i := by unfold b;omega
  have hb := (limits hi').2.2
  have hp := h.mass (le_refl _) (ha.trans_lt hab) (by omega : b i ≤ 150000)
  have hq := h.mass ha hab (by omega : b i ≤ 150000)
  rw [show (b i:ℝ)-(a i:ℝ) = 80 by unfold b;push_cast;ring] at hq
  have ht := h.top_bound hi'
  have hn (c : ℕ) : 0 ≤ ∑ p ∈ interval k Q c (b i), phiWeight p :=
    sum_nonneg fun _ hx => h.pos (mem_filter.mp hx).1
  have hn' : 0 ≤ ∑ s ∈ top k Q i, ∏ p ∈ s, phiWeight p :=
    sum_nonneg fun _ hs => prod_nonneg fun _ hp => h.pos (sub_top hs hp)
  have hu := inflate_pos
  rw [strip,sum_product]
  simp only [sum_product,value,← mul_sum,← sum_mul]
  rw [outer,mul_assoc]
  exact mul_le_mul hp (mul_le_mul hq ht hn' (by positivity)) (mul_nonneg (hn _) hn')
    ((hn _).trans hp)

end WangSieve.Volume

end
end

section

/-! Summation over the four exceptional families. -/
noncomputable section
namespace WangSieve
open Filter Finset

theorem mark_large :
    ∀ᶠ k : ℕ in atTop, ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ Odd p) →
    (∑ s ∈ badSets (WangS1.bad k) 0 Q, ∏ p ∈ s, phiWeight p) ≤ badLimit 0 := by
  filter_upwards [Volume.eventually_regular] with k hk Q hQ
  have h := hk Q hQ
  refine h.all_bound.trans ((sum_le_sum fun i hi => h.strip_bound (mem_range.mp hi)).trans ?_)
  exact Volume.grid_bound

theorem all_marks : MarkEstimate := by
  intro ε he
  filter_upwards [mark_large,mark_left,mark_nine,mark_eleven] with k h₁ h₂ h₃ h₄ i Q hQ
  refine le_trans ?_ (le_add_of_nonneg_right he.le)
  fin_cases i
  · exact h₁ Q hQ
  · exact h₂ Q hQ
  · exact h₃ Q hQ
  · exact h₄ Q hQ

end WangSieve

end
end
