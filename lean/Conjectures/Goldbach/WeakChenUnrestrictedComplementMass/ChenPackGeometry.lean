import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenCommon
import Conjectures.Goldbach.PortWangSieveS7ThirdBandSingleMarkUpper.Split

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 tazocin and Goldbach-Proofs contributors.
Adapted from CGandGameEngineLearner/goldbach-proofs at
c6a5a42cd0b842eec733443a0beacaa839792dba, under lean/Conjectures/Goldbach/
  PortWangSieveS7ThirdBandSingleMarkUpper/Split.lean,
  PortWangSieveS1BaseCountLowerPremise/Allocation.lean and Termination.lean.
The first source adapts WeakChenLi2026S1SieveLower.Distribution.Split
at commit 0d0371e43 (Apache-2.0).
Changes: variable prime cutoff, separate level and mark parameters,
an initial segment of length at most two in the middle allocation range,
and a second allocation with an empty middle block for switching.
-/

/-!
# Packing the single-mark upper sieve

The upper Rosser stopping test bounds even initial segments. At index two its
cubic inequality charges at least five times the third largest weight.
When the cutoff exceeds 9/100, the level restriction forces that third
weight below 9/100. We can reserve the two largest weights on the left.
-/

noncomputable section
namespace ChenMass.Pack

open Finset Dyadic2k.RI
open WangS1 (Plan565 span565 span_nonneg565 level565)
open WangS1.Split (term acc mass mass_nil term_eq acc_succ acc_zero term_out term_fin
  acc_fin initial mem_initial Room left split_cost room_of_prefix)
open WangS1.Mark565 (Packed Put reserve_prefix boxes)
open scoped Classical

variable {z a μ d τ ν : ℝ}
variable {α : Type*} {v : α → ℝ} {xs : List α}

/-- In the middle range, either small primes can be reached by removing
two leading weights, or a shorter level pays for an empty middle block. -/
structure Budget (z μ d ν : ℝ) : Prop where
  pos : 0 ≤ z
  level_pos : 0 ≤ d
  mark_cap : μ ≤ 3328/10000
  cost : μ + d ≤ 56495/100000
  middle : 4348/10000 ≤ ν → ν < 448/1000 →
    (z ≤ 9/100 ∨ (μ + 2*z ≤ 4345/10000 ∧ d ≤ 4499/10000)) ∨
      μ + d ≤ 53495/100000

/-- The error of the upper dyadic endpoints is kept inside the level. -/
structure Profile (z d : ℝ) (v : α → ℝ) (xs : List α) : Prop where
  pos : ∀ i : ℕ, 0 ≤ term v xs i
  cap : ∀ i : ℕ, term v xs i ≤ z
  mono : Antitone (term v xs)
  square : ∀ i : ℕ, acc v xs i + 2 * term v xs i ≤ d + 1/100000
  cube : ∀ i : ℕ, Even i → acc v xs i + 3 * term v xs i ≤ d + 1/100000

namespace Profile

variable (p : Profile z d v xs)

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

/-- The even stopping test at the third prime pays for two earlier primes. -/
theorem third_le (hd : d ≤ 4499/10000) : term v xs 2 ≤ 9/100 := by
  have hc := p.cube 2 (by decide)
  rw [acc_succ 1, acc_succ 0, acc_zero] at hc
  linarith only [hd,hc,p.mono (show 0 ≤ (2:ℕ) by decide),p.mono (show 1 ≤ (2:ℕ) by decide)]

/-- After reserving an initial segment on the left, the tail has the standard cap.
The use of take and drop includes the empty and one-prime profiles. -/
theorem cut (hc : z ≤ 9/100 ∨ (μ + 2*z ≤ 4345/10000 ∧ d ≤ 4499/10000))
    (hμ : μ ≤ 3328/10000) (hν : 4348/10000 ≤ ν) :
    ∃ i : ℕ, mass v (xs.take i) ≤ left ν - μ ∧
      ∀ x ∈ xs.drop i, 0 ≤ v x ∧ v x ≤ 9/100 := by
  have h : left ν ≥ ν - 1/8000 - 1/100000 := by
    unfold left
    linarith only [(split_cost ν).1]
  rcases hc with hz | ⟨hz,hd⟩
  · refine ⟨0,by rw [List.take_zero, mass_nil]; linarith only [h,hμ,hν],?_⟩
    intro x hx
    obtain ⟨h₁,h₂⟩ := p.after 0 x hx
    exact ⟨h₁,h₂.trans ((p.cap 0).trans hz)⟩
  · refine ⟨2,?_,?_⟩
    · change acc v xs 2 ≤ _
      rw [acc_succ 1, acc_succ 0, acc_zero]
      linarith only [h,hν,hz,p.cap 0,p.cap 1]
    intro x hx
    obtain ⟨h₁,h₂⟩ := p.after 2 x hx
    exact ⟨h₁,h₂.trans (p.third_le hd)⟩

end Profile

theorem pack (hc : Budget z μ d ν)
    (p : Profile z d v xs) (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) :
    Packed μ v ν xs := by
  have hl : 0 ≤ left ν - μ := by unfold left; linarith only [(split_cost ν).1,hc.mark_cap,hν]
  have hr := span_nonneg565 hν'
  have room : Room v ((left ν - μ) + span565 ν) xs := by
    apply room_of_prefix
    intro i
    unfold left span565 level565
    linarith only [p.square i, hc.cost]
  have simple := Room.pack room hl hr
  by_cases h₁ : ν < 4348/10000
  · obtain ⟨l,s,h,hl',hs⟩ := simple
    let plan : Plan565 ν := ⟨0,span565 ν,0,le_rfl,hr,le_rfl,add_zero _,by norm_num,
      hr,rfl,Or.inl ⟨h₁,rfl⟩⟩
    exact ⟨plan,l,s,[],by simpa only [List.append_nil] using h,hl',
      Or.inl ⟨hs,by simp [plan],Or.inl rfl⟩⟩
  by_cases h₂ : ν < 448/1000
  · have hr' : 9/100 ≤ span565 ν := by
      unfold span565 level565
      linarith only [(split_cost ν).2,h₂]
    obtain ⟨y,hy,hy',hp⟩ : ∃ y : ℝ, 3/100 ≤ y ∧ y ≤ 9/100 ∧ Put μ v ν y xs := by
      rcases hc.middle (le_of_not_gt h₁) h₂ with hcut|hshort
      · obtain ⟨i,hle,ht⟩ := p.cut hcut hc.mark_cap (le_of_not_gt h₁)
        have hord : (xs.drop i).Pairwise (fun x y => v y ≤ v x) :=
          p.ordered.sublist (List.drop_sublist _ _)
        have h := reserve_prefix (μ := μ) (v := v) (ν := ν) (l := xs.take i)
          (z := []) (t := xs.drop i) (a := 3/100) (b := 9/100)
          (by simpa only [List.append_nil,List.take_append_drop] using room) hle
          (by rw [mass_nil]; linarith only [hr']) (by norm_num) (by norm_num) ht hord
        simpa only [List.append_nil,List.take_append_drop] using h
      · have room' : Room v ((left ν - μ) + (span565 ν - 3/100)) xs := by
          apply room_of_prefix
          intro i
          unfold left span565 level565
          linarith only [p.square i,hshort]
        obtain ⟨l,t,h,hl',ht⟩ := Room.pack room' hl (by linarith only [hr'])
        exact ⟨3/100,le_rfl,by norm_num,l,[],t,by simpa only [List.append_nil] using h,hl',
          by rw [mass_nil]; norm_num,ht⟩
    obtain ⟨l,s,t,h,hl',hs,ht'⟩ := hp
    let plan : Plan565 ν := ⟨0,y,span565 ν-y,le_rfl,by linarith,by linarith,
      by ring,by norm_num,hr,rfl,Or.inr (Or.inl ⟨le_of_not_gt h₁,h₂,hy,hy'⟩)⟩
    exact ⟨plan,l,s,t,h,hl',Or.inl ⟨hs,ht',Or.inl rfl⟩⟩
  obtain ⟨l,t,h,hl',ht⟩ := simple
  let plan : Plan565 ν := ⟨0,0,span565 ν,le_rfl,le_rfl,hr,zero_add _,by norm_num,
    hr,rfl,Or.inr (Or.inr ⟨le_of_not_gt h₂,rfl⟩)⟩
  exact ⟨plan,l,[],t,by simpa only [List.append_nil] using h,hl',
    Or.inl ⟨by simp [plan],ht,Or.inl rfl⟩⟩

/-- Tag every dyadic bin by its upper endpoint clipped at the actual cutoff. -/
def tag (z : ℝ) (k j : ℕ) : ℝ := min z (((j+1 : ℕ) : ℝ) / (k : ℝ))

def bin (z : ℝ) (k p : ℕ) : ℝ := tag z k (Nat.log 2 p)

variable {r k D : ℕ} {x j : Fin r → ℕ} {P : Finset ℕ}

theorem bin_mono (z : ℝ) (k : ℕ) : Monotone (bin z k) := by
  intro p q hp
  exact min_le_min le_rfl (div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right hp)) (by positivity))

theorem bin_covers {p : ℕ} (hk : 0 < k) (hp : (p:ℝ) ≤ (2^k : ℝ) ^ z) :
    (p:ℝ) ≤ (2^k : ℝ) ^ bin z k p := by
  unfold bin tag
  rcases min_choice z (((Nat.log 2 p + 1 : ℕ) : ℝ) / k) with h | h
  · rwa [h]
  rw [h,← Real.rpow_natCast_mul (by norm_num),mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),
    Real.rpow_natCast]
  exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < (2:ℕ)) p).le

theorem bin_log (z : ℝ) {p : ℕ} (hk : 0 < k) (hp : 0 < p) :
    bin z k p * Real.log (2^k : ℝ) ≤ Real.log (p:ℝ) + Real.log 2 := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hs := Real.log_le_log (by positivity : (0:ℝ) < 2 ^ Nat.log 2 p)
    (by exact_mod_cast Nat.pow_log_le_self 2 hp.ne' : (2:ℝ)^Nat.log 2 p ≤ p)
  rw [Real.log_pow] at hs ⊢
  have h := mul_le_mul_of_nonneg_right
    (min_le_right z (((Nat.log 2 p + 1 : ℕ) : ℝ) / (k:ℝ)))
    (by positivity : (0:ℝ) ≤ k)
  rw [div_mul_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),Nat.cast_add,Nat.cast_one] at h
  rw [← mul_assoc,bin,tag,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_right h h2.le).trans ?_
  linarith

theorem prefix_log_bound (z : ℝ) (hk : (r+2)*100000 ≤ k) (hp : ∀ j, 0 < x j)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^d)
    (I : Finset (Fin r)) (j : Fin r) (he : (∏ i ∈ I, x i) * x j ^ 2 < D) :
    (∑ i ∈ I, bin z k (x i)) + 2 * bin z k (x j) ≤ d + 1/100000 := by
  have hk0 : 0 < k := by omega
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hL : 0 < Real.log (2^k : ℝ) := by rw [Real.log_pow]; positivity
  have hc : I.card ≤ r := (card_le_univ I).trans_eq (Fintype.card_fin r)
  have hδ : ((I.card:ℝ)+2) * Real.log 2 ≤ (1/100000:ℝ) * Real.log (2^k:ℝ) := by
    have h₀ := (Nat.mul_le_mul_right 100000 (Nat.add_le_add_right hc 2)).trans hk
    have h' : ((I.card:ℝ)+2)*100000 ≤ (k:ℝ) := by exact_mod_cast h₀
    rw [Real.log_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) h2.le
  have hprod : 0 < (∏ i∈I,x i)*x j^2 :=
    Nat.mul_pos (prod_pos (fun i _ => hp i)) (pow_pos (hp j) 2)
  have h := Real.log_le_log (by exact_mod_cast hprod :
      (0 : ℝ) < (((∏ i∈I,x i)*x j^2:ℕ):ℝ)) ((Nat.cast_le.mpr he.le).trans hD)
  rw [Nat.cast_mul,Nat.cast_prod,Nat.cast_pow,
    Real.log_mul (by exact_mod_cast (prod_pos fun i (_ : i ∈ I) => hp i).ne')
      (by have := hp j; positivity),
    Real.log_prod (fun i _ => by exact_mod_cast (hp i).ne'),Real.log_pow,Real.log_rpow
      (by positivity)] at h
  have hh := sum_le_sum (fun i (_ : i ∈ I) => bin_log z hk0 (hp i))
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_right _ hL
  push_cast at h
  linarith only [h,hh,hδ,bin_log z hk0 (hp j)]

theorem mk_profile {w : Fin r → ℝ} (hd : 0 ≤ d)
    (hpos : ∀ i : ℕ, 0 ≤ term w (List.finRange r) i)
    (hcap : ∀ i : ℕ, term w (List.finRange r) i ≤ z)
    (hm : Antitone (term w (List.finRange r)))
    (hc : ∀ i : ℕ, i < r → Even i →
      acc w (List.finRange r) i + 3 * term w (List.finRange r) i ≤ d + 1/100000) :
    Profile z d w (List.finRange r) := by
  have hs (i : ℕ) :
      acc w (List.finRange r) i + 2 * term w (List.finRange r) i ≤ d + 1/100000 := by
    induction i with
    | zero =>
      by_cases h : 0 < r
      · linarith [hc 0 h (by simp),hpos 0]
      · rw [term_out (le_of_not_gt h),acc_zero]; linarith
    | succ i ih =>
      by_cases h : i+1 < r
      · by_cases he : Even (i+1)
        · linarith [hc _ h he,hpos (i+1)]
        have ho : Even i := by rw [Nat.even_add_one] at he; exact of_not_not he
        rw [acc_succ]
        linarith [hc i (by omega) ho,hm (Nat.le_succ i)]
      rw [term_out (le_of_not_gt h),acc_succ]
      linarith [hpos i]
  refine ⟨hpos,hcap,hm,hs,?_⟩
  intro i ho
  by_cases h : i < r
  · exact hc i h ho
  have hh := hs i
  rw [term_out (le_of_not_gt h)] at hh ⊢
  linarith

theorem bin_profile (hc : Budget z μ d ν) (hk : (r+2)*100000 ≤ k) (hp : ∀ j, 0 < x j)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^d) (h : tupleRosserCut D true x) :
    Profile z d (fun j => bin z k (x j)) (List.finRange r) := by
  have hz := hc.pos
  have hd := hc.level_pos
  have hpos (i : ℕ) : 0 ≤ term (fun j => bin z k (x j)) (List.finRange r) i := by
    by_cases hi : i < r
    · rw [term_fin hi]; exact le_min hz (by positivity)
    rw [term_out (le_of_not_gt hi)]
  apply mk_profile hd hpos
  · intro i
    by_cases hi : i < r
    · rw [term_fin hi]; exact min_le_left _ _
    rw [term_out (le_of_not_gt hi)]; exact hz
  · intro i j hij
    by_cases hj : j < r
    · rw [term_fin hj,term_fin (hij.trans_lt hj)]
      exact bin_mono _ _ (h.1.antitone hij)
    rw [term_out (le_of_not_gt hj)]
    exact hpos i
  · intro i hi ho
    let j : Fin r := ⟨i,hi⟩
    have hj := h.2.2 j (by simpa [j,Nat.even_add_one] using ho)
    have he : Iic j = initial r (i+1) := by
      ext u
      rw [mem_Iic,mem_initial]
      exact (Nat.lt_succ_iff (m := u.val) (n := i)).symm
    rw [he] at hj
    have h₀ := prefix_log_bound z hk hp hD _ _ hj
    rw [← acc_fin (show i+1 ≤ r by omega),acc_succ,term_fin hi] at h₀
    rw [term_fin hi]
    change acc _ _ _ + 3 * bin z k (x j) ≤ _
    linarith

/-- Conditions on the actual dyadic block, before choosing a splitting point. -/
structure Frame (z a μ d τ : ℝ) (k Pₗ : ℕ) (P : Finset ℕ) : Prop where
  cell : Cell z a μ d τ
  mark_cap : μ ≤ 3328/10000
  level₂ : 2 ≤ Pₗ
  cost : (Pₗ : ℝ) ≤ (2^k:ℝ)^d
  level_cap : Pₗ ≤ 2^k
  prime : ∀ p ∈ P, p.Prime
  cap : ∀ p ∈ P, (p : ℝ) ≤ (2^k : ℝ)^z
  cap' : ∀ p ∈ P, p ≤ 2^k

/-- The switched sums are split for one fixed ν. -/
structure SwitchFrame (z d ν : ℝ) (k Pₗ : ℕ) (P : Finset ℕ) : Prop where
  pos : 0 ≤ z
  level_pos : 0 ≤ d
  cost_cap : d ≤ 56495/100000
  middle : 4348/10000 ≤ ν → ν < 448/1000 → d ≤ 53495/100000
  level₂ : 2 ≤ Pₗ
  cost : (Pₗ : ℝ) ≤ (2^k:ℝ)^d
  level_cap : Pₗ ≤ 2^k
  prime : ∀ p ∈ P, p.Prime
  cap : ∀ p ∈ P, (p : ℝ) ≤ (2^k : ℝ)^z
  cap' : ∀ p ∈ P, p ≤ 2^k

/-- Common data for the two upper-weight decompositions. -/
structure Ready (z μ d ν : ℝ) (k Pₗ : ℕ) (P : Finset ℕ) : Prop where
  budget : Budget z μ d ν
  level₂ : 2 ≤ Pₗ
  cost : (Pₗ : ℝ) ≤ (2^k:ℝ)^d
  level_cap : Pₗ ≤ 2^k
  prime : ∀ p ∈ P, p.Prime
  cap : ∀ p ∈ P, (p : ℝ) ≤ (2^k : ℝ)^z
  cap' : ∀ p ∈ P, p ≤ 2^k

theorem Frame.ready (f : Frame z a μ d τ k D P) (ν : ℝ) : Ready z μ d ν k D P := by
  have hz : 0 ≤ z := by linarith only [f.cell.pos]
  have hd : 0 ≤ d :=
    (mul_nonneg hz (by linarith only [f.cell.min_s] : 0 ≤ τ)).trans f.cell.gap.le
  exact ⟨⟨hz,hd,f.mark_cap,f.cell.cost,fun _ _ => Or.inl f.cell.room⟩,
    f.level₂,f.cost,f.level_cap,f.prime,f.cap,f.cap'⟩

theorem SwitchFrame.ready (f : SwitchFrame z d ν k D P) : Ready z 0 d ν k D P := by
  refine ⟨⟨f.pos,f.level_pos,by norm_num,by simpa only [zero_add] using f.cost_cap,?_⟩,
    f.level₂,f.cost,f.level_cap,f.prime,f.cap,f.cap'⟩
  intro hν hν'
  exact Or.inr (by simpa only [zero_add] using f.middle hν hν')

theorem weight_eq (z : ℝ) (k : ℕ) (hx : x ∈ Fintype.piFinset (fun i => primeBin P (j i))) :
    (fun i => bin z k (x i)) = (fun i => tag z k (j i)) := by
  funext i
  have hh := (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).2
  rw [bin,hh]

theorem pack_box (f : Ready z μ d ν k D P) (hk : (r+2)*100000 ≤ k)
    (hj : j ∈ boxes k D r P) (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) :
    Packed μ (fun i => tag z k (j i)) ν (List.finRange r) := by
  obtain ⟨x,hx,ht⟩ := (mem_filter.mp hj).2
  rw [← weight_eq z k hx]
  exact pack f.budget (bin_profile f.budget hk (fun i =>
    (f.prime _ (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1).pos) f.cost ht) hν hν'

end ChenMass.Pack
end
