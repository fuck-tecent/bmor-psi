import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Potential
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Settlement
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Majorants
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Harmonic
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Weights

section

/-! A nonnegative quadratic on the positive half-line certifies an affine majorant of each reciprocal expression. All tests use integer arithmetic. -/
noncomputable section
namespace WangS3.Kernel
open Finset

def quad (a b c v r : ℕ) : Bool :=
  let d := a*c+b*v
  decide (4*r ≤ d) || decide (16*r*r + d*d ≤ 8*r*d + 4*a*v*b*c)

theorem real_quad {a b c v r t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hv : 0 ≤ v) (ht : 0 ≤ t)
    (h : 4*r ≤ a*c+b*v ∨
      16*r*r+(a*c+b*v)*(a*c+b*v) ≤ 8*r*(a*c+b*v)+4*a*v*b*c) :
    4*r*t ≤ (a*t+b)*(c+v*t) := by
  have hy : 0 ≤ a*v*t^2+b*c := by positivity
  suffices (4*r-(a*c+b*v))*t ≤ a*v*t^2+b*c by linarith only [this]
  rcases h with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ht).trans hy
  apply le_of_sq_le_sq _ hy
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg t),sq_nonneg (a*v*t^2-b*c)]

theorem nat_quad {a b c v r : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (h : quad a b c v r) :
    4*(r:ℝ)*t ≤ (a*t+b)*(c+v*t) := by
  simp only [quad,Bool.or_eq_true,decide_eq_true_eq] at h
  apply real_quad (by positivity) (by positivity) (by positivity) (by positivity) ht
  rcases h with h|h
  · left; exact_mod_cast h
  right; exact_mod_cast h

structure Limits where
  credit : ℕ
  floor : ℕ
  base : ℕ
  shift : ℕ
  endpt : ℕ
  slope : ℕ

def Limits.c (d : Limits) : ℝ := (d.credit:ℝ)/1000000
def Limits.minFee (d : Limits) : ℝ := (d.floor:ℝ)/1000000
def Limits.entry (d : Limits) (N j : ℕ) (u v : ℕ) : Bool :=
  let c := 10000000000*d.credit+u
  let r := 1000000*j*scale
  decide (10000000000*d.floor ≤ u) &&
  quad (6000000*(j-N)) (d.base*j) c v r &&
  quad (750000*j+750000*(j-N)) (d.shift*j) c v r &&
  quad (d.slope*j) (d.endpt*j) c v r

def Limits.check (d : Limits) (N : ℕ) (g h : List ℕ) :=
  sweep (fun j => d.entry N j (g.getD j 0) (h.getD j 0)) N ((N+1)/2)

def residual (N j : ℕ) (t : ℝ) := (1-(N:ℝ)/j)*t

structure Major (d : Limits) (N j : ℕ) (t u v : ℝ) : Prop where
  floor : d.minFee ≤ u
  base : 4*t ≤ (6*residual N j t + d.base/1000000)*(d.c+u+v*t)
  shift : 4*t ≤ (3/4*t+3/4*residual N j t + d.shift/1000000)*(d.c+u+v*t)
  endpt : 4*t ≤ ((d.slope:ℝ)/1000000*t + d.endpt/1000000)*(d.c+u+v*t)

end WangS3.Kernel
end

end

section

/-! A checked pair of arrays gives simultaneous bounds for the three depth schedules. -/
noncomputable section
namespace WangS3.Kernel
open Finset

variable {d : Limits} {N j : ℕ} {g h : List ℕ} {t x : ℝ}

theorem entry_major (hj : 0 < j) (hl : N ≤ j) (ht : 0 < t)
    (he : d.entry N j (g.getD j 0) (h.getD j 0)) :
    Major d N j t (fee g j) (fee h j) := by
  simp only [Limits.entry,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨hc,ha⟩,hb⟩,hd⟩ := he
  have hab := nat_quad ht.le ha
  have hbb := nat_quad ht.le hb
  have hdb := nat_quad ht.le hd
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hsc : (scale:ℝ) = 10000000000000000 := by norm_num [scale]
  have hc' : 10000000000*(d.floor:ℝ) ≤ g.getD j 0 := by exact_mod_cast hc
  push_cast [Nat.cast_sub hl] at hab hbb hdb
  rw [hsc] at hab hbb hdb
  constructor
  · unfold Limits.minFee fee
    rw [hsc]
    linarith only [hc']
  · unfold Limits.c residual fee
    rw [hsc]
    field_simp
    linarith only [hab]
  · unfold Limits.c residual fee
    rw [hsc]
    field_simp
    linarith only [hbb]
  unfold Limits.c fee
  rw [hsc]
  apply le_of_mul_le_mul_left _ hj'
  linarith only [hdb]

theorem cap_index_mem (hn : 0 < N) (hx : 0 < x) (hr : x ≤ t) (hu : t < 3/2*x) :
    ⌊t/x*N⌋₊ ∈ Ico N (N+(N+1)/2) := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have ht := hx.trans_le hr
  refine mem_Ico.mpr ⟨Nat.le_floor ?_,?_⟩
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right ((one_le_div hx).mpr hr) hn'.le
  have hk : (⌊t/x*N⌋₊:ℝ) < 3/2*N :=
    (Nat.floor_le (by positivity : 0 ≤ t/x*N)).trans_lt
      (mul_lt_mul_of_pos_right ((div_lt_iff₀ hx).mpr hu) hn')
  have hk' : 2*⌊t/x*N⌋₊ < 3*N := by
    exact_mod_cast (show 2*(⌊t/x*N⌋₊:ℝ) < 3*N by linarith only [hk])
  omega

theorem checked (hn : 0 < N) (hc : d.check N g h)
    (hx : 0 < x) (hr : x ≤ t) (hu : t < 3/2*x) :
    Major d N ⌊t/x*N⌋₊ t (fee g ⌊t/x*N⌋₊) (fee h ⌊t/x*N⌋₊) := by
  have hi := cap_index_mem hn hx hr hu
  have hl := (mem_Ico.mp hi).1
  exact entry_major (hn.trans_le hl) hl (hx.trans_le hr) (sweep_sound hc _ hi)

theorem residual_bounds (hn : 0 < N) (hx : 0 < x) (hr : x ≤ t) :
    0 ≤ residual N ⌊t/x*N⌋₊ t ∧ residual N ⌊t/x*N⌋₊ t ≤ t-x := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have ht := hx.trans_le hr
  have hN : N ≤ ⌊t/x*N⌋₊ :=
    Nat.le_floor (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ((one_le_div hx).mpr hr) hn'.le)
  have hN' : (N:ℝ) ≤ ⌊t/x*N⌋₊ := by exact_mod_cast hN
  have hj := hn'.trans_le hN'
  have hj' := Nat.floor_le (by positivity : 0 ≤ t/x*N)
  have hmul := (le_div_iff₀ hx).mp (hj'.trans_eq (div_mul_eq_mul_div t x (N:ℝ)))
  unfold residual
  constructor
  · exact mul_nonneg (sub_nonneg.mpr ((div_le_one hj).mpr hN')) ht.le
  rw [sub_mul,one_mul,div_mul_eq_mul_div,sub_le_sub_iff_left]
  exact (le_div_iff₀ hj).mpr (by linarith only [hmul])

end WangS3.Kernel
end

end

section

/-! Specialization for odd lengths at the second cutoff. -/
noncomputable section
namespace WangS3.Kernel
open Finset

open WangS2.Tail (B J)

def oddLimits : Limits := ⟨3989800,10200,2440,610,380,947300⟩

theorem odd_cap {N : ℕ} {g h : List ℕ} {r x : ℝ} (hn : 0 < N)
    (hc : oddLimits.check N g h) (hx : 0 < x) (hr : x ≤ r) (ht : r < 3/2*x) :
    J (399/100) r x ≤ fee g ⌊r/x*N⌋₊ / r + fee h ⌊r/x*N⌋₊ := by
  let j := ⌊r/x*N⌋₊
  let u := fee g j
  let v := fee h j
  let q := 39898/10000 + u + v*r
  have rp := hx.trans_le hr
  have hv : 0 ≤ v := by unfold v fee; positivity
  have hh : Major oddLimits N j r u v := checked hn hc hx hr ht
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hh
  norm_num only [Limits.minFee,Limits.c,oddLimits,Nat.cast_ofNat] at h₁ h₂ h₃ h₄
  have hq : 4 ≤ q := by
    unfold q
    linarith only [h₁,mul_nonneg hv rp.le]
  have hq' : 0 < q := by linarith
  have hs : residual N j r ≤ r-x := (residual_bounds hn hx hr).2
  have h₅ : 4*r ≤ (6*residual N j r+244/100000)*q := by
    unfold q; linarith only [h₂]
  have h₆ : 4*r ≤ (3/4*r+3/4*residual N j r+61/100000)*q := by
    unfold q; linarith only [h₃]
  have he : 4*r ≤ B r x*q := by
    rw [← div_le_iff₀ hq',B]
    refine le_min ?_ (le_min ?_ (le_min ?_ ?_))
    · rw [div_le_iff₀ hq']
      exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hq rp.le)
    · rw [div_le_iff₀ hq']
      unfold q
      linarith only [h₄]
    · refine ((div_le_iff₀ hq').mpr h₆).trans ?_
      linarith only [hs]
    refine ((div_le_iff₀ hq').mpr h₅).trans ?_
    linarith only [hs]
  have hb : 0 < B r x := by
    unfold B
    refine lt_min rp (lt_min (by positivity) (lt_min ?_ ?_)) <;> linarith only [hx,hr]
  have hw : 4 / B r x ≤ q/r := (div_le_div_iff₀ hb rp).mpr
    (he.trans_eq (mul_comm _ _))
  change 4 / B r x - (399/100-2/10000)/r ≤ u/r + v
  apply sub_le_iff_le_add.mpr
  apply hw.trans_eq
  unfold q
  field_simp
  ring

end WangS3.Kernel
end

end

section

/-! Checks for the terminal envelope and the initial column. -/
namespace WangS2.Grid
open WangS3.Kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem endCheck : oddLimits.check 288 g h := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2000000 in
theorem initCheck : 10000000 * (100000 * u 1 794 + 58241 * v 1 794) ≤
    53746 * 58241 * scale := by decide +kernel

end WangS2.Grid

end

section

/-! Legal trajectories start at level one for the lower sieve.
The failure of the ordinary obstruction test places the terminal ratio
inside the interval for the reciprocal majorant. -/
noncomputable section
namespace WangS2.Tail
open Finset WangS3.Kernel WangS1.Split
open WangS2.Kernel (Path Step toll state)
open WangS2.Repair (row_mass)

variable {n M : ℕ} {g h : List ℕ} {v : Fin n → ℝ}

theorem terminal (hn : 7 ≤ n) (hv : Hard v) :
    0 < last v ∧ last v ≤ R (total v) ∧ R (total v) < 3/2*last v := by
  cases n with
  | zero => omega
  | succ n =>
    have hp := hv.2.1 (Fin.last n)
    rw [← last_eq v] at hp
    have h₁ := hard_gap hv
    have h₂ := hv.2.2
    unfold R D at *
    constructor
    · linarith only [hp]
    constructor <;> linarith only [h₁,h₂]

theorem legal (hn : 7 ≤ n) (ho : Odd n) (hv : Hard v) (hm : 0 < M)
    (hc : oddLimits.check M g h) :
    Path M (fee g) (fee h) 1 D z ((List.finRange n).map v)
      (J (399/100) (R (total v)) (last v)) := by
  let ys := List.finRange n
  let prev (i : ℕ) := if i = 0 then z else term v ys (i-1)
  let u := J (399/100) (R (total v)) (last v)
  have hlen : ys.length = n := by simp [ys]
  have aux (i : ℕ) (hi : i ≤ n) :
      Path M (fee g) (fee h) (i+1) (D-acc v ys i) (prev i) ((ys.drop i).map v) u := by
    induction hi using Nat.decreasingInduction with
    | self =>
      have hs : stop (n+1) := by
        refine ⟨by omega,?_⟩
        rw [Nat.even_iff]
        rw [Nat.odd_iff] at ho
        omega
      have ht : acc v ys n = total v := by
        rw [acc,List.take_of_length_le hlen.le]
        exact row_mass _
      obtain ⟨hx,hr,ht'⟩ := terminal hn hv
      rw [List.drop_eq_nil_of_le hlen.le,List.map_nil,WangS2.Kernel.Path,ht]
      refine ⟨hs,?_⟩
      simpa only [toll,ite_eq_left hs,prev,ite_eq_right (show n ≠ 0 by omega),state,
        u,ys,R,last] using odd_cap hm hc hx hr ht'
    | of_succ i hi ih =>
      have hi' : i < n := hi
      have hi'' : i < ys.length := by omega
      have hm' : 77/100000 ≤ term v ys i := by
        rw [show ys = List.finRange n from rfl,term_fin hi']
        exact (by norm_num : (77:ℝ)/100000 ≤ 244/100000).trans (hv.2.1 _).le
      have hp : term v ys i ≤ prev i := by
        unfold prev
        split
        · exact hv.1.cap i
        · exact hv.1.mono (by omega)
      have ha : Step (i+1) (D-acc v ys i) (prev i) (term v ys i) := by
        refine ⟨hm',hp,?_⟩
        split
        · next he =>
          have hodd : Odd i := by rw [Nat.even_iff] at he; rw [Nat.odd_iff]; omega
          exact le_sub_iff_add_le'.mpr (hv.1.cube i hodd)
        · exact le_sub_iff_add_le'.mpr (hv.1.square i)
      rw [List.drop_eq_getElem_cons hi'',List.map_cons,WangS2.Kernel.Path,
        ← show term v ys i = v ys[i] from term_eq hi'']
      refine ⟨ha,?_⟩
      rw [acc_succ,← sub_sub,show prev (i+1) = term v ys i by simp [prev]] at ih
      exact ih
  simpa [prev,ys,u] using aux 0 (Nat.zero_le _)

end WangS2.Tail
end

end

section

/-! Partition exceptional tuples by the underlying set of primes.
Strict descent makes this partition lossless even at coincident bin labels. -/
noncomputable section
namespace WangS2.Tail
open Finset Filter Dyadic2k.RI WangSieve
open WangS3.Kernel (labels labels_of pay Potential oddLimits fee)
open WangS1.Split (term)
open scoped Classical

variable {n M k N : ℕ} {η : ℝ} {s : Finset ℕ}
    {p : Fin n → ℕ} {g h : List ℕ} {U V : ℕ → ℕ → ℝ}

def layer (n k N : ℕ) (η : ℝ) := (tuples n k N η).image tuplePrimes
def allSets (k N : ℕ) (η : ℝ) := lengths.biUnion fun n => layer n k N η
def priceSet (k : ℕ) (s : Finset ℕ) : ℝ :=
  let xs := labels (Bins.bin k) s
  J (399/100) (R xs.sum) (term id xs (xs.length-1))

theorem member (hp : p ∈ tuples n k N η) :
    StrictAnti p ∧ Hard (tags k p) ∧ ∀ j, p j ∈ Q η N := by
  obtain ⟨ha,hb,hc⟩ := mem_filter.mp hp
  exact ⟨hb,hc,Fintype.mem_piFinset.mp ha⟩

theorem tuple_size (hp : StrictAnti p) : (tuplePrimes p).card = n := by
  simp [tuplePrimes,card_image_of_injective _ hp.injective]

theorem tuple_order (hp : StrictAnti p) (hc : (tuplePrimes p).card = n) :
    p = descendingTuple (tuplePrimes p) hc :=
  descending_tuple_unique hp hc (fun _ => mem_image_of_mem _ (mem_univ _))

theorem layer_size (hs : s ∈ layer n k N η) : s.card = n := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
  exact tuple_size (member hp).1

theorem labels_tuple (hp : StrictAnti p) (k : ℕ) :
    labels (Bins.bin k) (tuplePrimes p) = (List.finRange n).map (tags k p) := by
  rw [labels_of _ (tuple_size hp),← tuple_order hp (tuple_size hp)]
  rfl

theorem price_tuple (hp : StrictAnti p) (k : ℕ) :
    priceSet k (tuplePrimes p) = J (399/100) (R (total (tags k p))) (last (tags k p)) := by
  rw [priceSet, labels_tuple hp]
  have he : id ∘ tags k p = tags k p := rfl
  simp only [List.length_map, List.length_finRange, WangS4.Pack.term_map he, last, total,
    ← WangS2.Repair.row_mass, WangS1.Split.mass]

theorem cost_eq (k N : ℕ) (η : ℝ) :
    (∑ n ∈ lengths, cost (399/100) n k N η) = pay phiWeight (priceSet k) (allSets k N η) := by
  have hd : (↑lengths : Set ℕ).PairwiseDisjoint (fun n => layer n k N η) := by
    intro i _ j _ hne
    exact disjoint_left.mpr fun _ hi hj => hne ((layer_size hi).symm.trans (layer_size hj))
  rw [pay, allSets, sum_biUnion hd]
  refine sum_congr rfl fun n _ => ?_
  have hinj : Set.InjOn (@tuplePrimes n) (↑(tuples n k N η) : Set (Fin n → ℕ)) := by
    intro p hp q hq he
    have h₁ := (member hp).1
    have h₂ := (member hq).1
    refine (tuple_order h₁ (tuple_size h₁)).trans (descending_tuple_unique h₂ (tuple_size h₁) ?_).symm
    intro i
    rw [he]
    exact mem_image_of_mem _ (mem_univ _)
  rw [layer,sum_image hinj]
  refine sum_congr rfl fun p hp => ?_
  have ht := (member hp).1
  rw [price_tuple ht,tuplePrimes,prod_image ht.injective.injOn]

theorem uniform (hp : Potential M U V (fee g) (fee h)) (hc : oddLimits.check M g h) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, N ≤ 2^k → ∀ η : ℝ,
    (∑ n ∈ lengths, cost (399/100) n k N η) ≤
        U 1 ⌊D/z*M⌋₊ / D + V 1 ⌊D/z*M⌋₊ := by
  filter_upwards [WangS2.Repair.regular_general (ε := 1/10^14) (a := 1/1000)
    (by norm_num) (by norm_num)] with k hk N hN η
  rw [cost_eq]
  have hs : ∀ s ∈ allSets k N η, s ⊆ (Q η N).filter fun p => 1/1000 ≤ Bins.bin k p := by
    intro s hs
    obtain ⟨n,_,hn⟩ := mem_biUnion.mp hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨_,hv,hq⟩ := member hp
    intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨hq j,(by norm_num : (1:ℝ)/1000 ≤ 244/100000).trans (hv.2.1 j).le⟩
  refine WangS2.Kernel.account_paths (F := priceSet k) (l := 1) (B := D) (a := z)
    (hk N hN η) le_rfl hp (by norm_num [z]) (by norm_num [z,D]) (by norm_num [D])
    hs ?_ 237 ?_
  · intro s hs'
    obtain ⟨n,hl,hn⟩ := mem_biUnion.mp hs'
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hn
    obtain ⟨ha,hv,_⟩ := member hp'
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hl
    rw [labels_tuple ha, price_tuple ha]
    exact legal (mem_Icc.mp h₁).1 h₂ hv hp.pos hc
  · intro s hs'
    obtain ⟨n,hl,hn⟩ := mem_biUnion.mp hs'
    rw [layer_size hn]
    exact (mem_Icc.mp (mem_filter.mp hl).1).2

end WangS2.Tail
end

end

section

/-! Initial value of the two alternating estimates at the second cutoff. -/
noncomputable section
namespace WangS2.Tail
open Filter WangS3.Kernel
open WangS2.Grid (U V g h u v)

theorem first_bound :
    U 1 ⌊D/z*288⌋₊ / D + V 1 ⌊D/z*288⌋₊ ≤ 53746/10000000 := by
  have hx : ⌊D/z*288⌋₊ = 1082 := by norm_num [D,z]
  have hs : start 288 1 1082 = 794 := by decide
  have hu : U 1 1082 = (u 1 794 : ℝ) / scale := by
    simp only [U,value,show (1:ℕ) ≠ 8 by decide,ite_false,zero_add,hs,tail,
      ite_eq_left (show 794 < 3168 from by decide)]
  have hv : V 1 1082 = (v 1 794 : ℝ) / scale := by
    simp only [V,value,show (1:ℕ) ≠ 8 by decide,ite_false,zero_add,hs,tail,
      ite_eq_left (show 794 < 3168 from by decide)]
  have hc : 10000000 * (100000 * (u 1 794:ℝ) + 58241 * (v 1 794:ℝ)) ≤
      53746 * 58241 * (scale:ℝ) := by exact_mod_cast Grid.initCheck
  rw [hx,hu,hv]
  have hscale : 0 < (scale:ℝ) := by norm_num [scale]
  unfold D
  field_simp
  linarith only [hc]

theorem proved : Prices (399/100) := by
  intro δ hδ
  filter_upwards [uniform Grid.cert Grid.endCheck] with k hk N _ hN η _
  exact (hk N hN η).trans (first_bound.trans (le_add_of_nonneg_right hδ.le))

end WangS2.Tail
end

end
