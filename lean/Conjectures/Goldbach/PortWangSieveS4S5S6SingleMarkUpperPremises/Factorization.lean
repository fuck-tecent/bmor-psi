import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Allocation
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Selection
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Sieve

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
open scoped Classical
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split
open WangS1 (FlexSplit)

variable {J k r R D : ℕ} {P : Finset ℕ} {e : Bool} {m ν η : ℝ} {s : ArithmeticFunction ℂ}

theorem series_main {a : ℕ → ℂ}
    (h : Series k r (fun v => Flexible v m ν (List.finRange r)) a)
    (hs : Bounded 1 s) (hl : Length k (m+1/100000) s)
    (hJ : r+2+(r+2)+1 ≤ J) :
    FlexExpansion k J ν (fun n => (∑ d ∈ n.divisors, s d * a (n/d)).re)
      (8 * rosserExpansionCost (2^k) r) := by
  obtain ⟨ι,hι,w,v,g,hw,hg,he⟩ := h
  let piece (i : ι) (n : ℕ) := (w i * (s * ∏ j, g i j) n).re
  have hp (i : ι) : FlexExpansion k J ν (piece i) (8 * ‖w i‖) := by
    simpa [piece,Fin.prod_univ_def] using flex_packet (hg i).1 hs hl (hg i).2
      (J := J) (by simpa) (w i)
  apply (FlexExpansion.sum piece _ hp).transfer
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hw (by norm_num)
  intro n
  simp_rw [he,mul_sum]
  rw [sum_comm,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [show piece i n = (w i * (s * ∏ j, g i j) n).re from rfl,
    convolution_apply,mul_sum]
  exact congrArg Complex.re (sum_congr rfl fun d _ => by ring)

theorem main_expansion (f : Frame k D P)
    (hreg : Region e m) (hD : (D:ℝ) ≤ (2^k:ℝ)^(limit e-m))
    (hk : (R+2)*100000 ≤ k) (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R)
    (hp : ∀ p ∈ P, ((2^k:ℕ):ℝ)^η ≤ p) (hr : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : 4+R+2+(4+R+2)+1 ≤ J)
    (s : ArithmeticFunction ℝ) (hs : Bounded 1 (liftSeed s))
    (hl : Length k (m+1/100000) (liftSeed s)) (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) :
    FlexExpansion k J ν (↑(s * goodUpper (stopAt e k m) P D) : ℕ → ℝ)
      (∑ r : Fin (R+1), 8 * rosserExpansionCost (2^k) r.val) := by
  let c (r : Fin (R+1)) (n : ℕ) :=
    (-1:ℝ)^r.val * (∑ d ∈ n.divisors, liftSeed s d * selected k D r.val P e m (n/d)).re
  have hx (r : Fin (R+1)) :
      Series k r.val (fun v => Flexible v m ν (List.finRange _)) (selected k D r.val P e m) := by
    have he : (r.val+2)*100000 ≤ k :=
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_of_lt_succ r.isLt) _)).trans hk
    refine series_of_boxes f (by omega) f.level₂ f.level_cap hr
      (show safeBoxes k D r.val P e m ⊆ boxProfiles P (2^k) r.val D true from
        filter_subset _ _) ?_
    intro j hj
    obtain ⟨hj,hclear⟩ := mem_filter.mp hj
    exact main_pack hreg (box_data he f.prime hreg.positive hD hj) hclear hν hν'
  have he (r : Fin (R+1)) : FlexExpansion k J ν (c r)
      (8 * rosserExpansionCost (2^k) r.val) :=
    (series_main (hx r) hs hl (show r.val+2+(r.val+2)+1 ≤ J by omega)).scale _
      (by simp [abs_pow])
  apply (FlexExpansion.sum c _ he).transfer le_rfl
  intro n
  rw [convolution_apply]
  simp_rw [rank_expansion f hη hR hp,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp only [c,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [show liftSeed s d = (s d : ℂ) from rfl,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem split_of_expansion {c : ℕ → ℝ} {C : ℝ} (hc : C ≤ (1+(k:ℝ))^J)
    (he : ∀ ν, 333/1000 ≤ ν → ν ≤ 1/2 → FlexExpansion k J ν c C) : FlexSplit J k c := by
  intro ν hν hν'
  obtain ⟨n,b,α,β,hb,ht,hh⟩ := he ν hν hν'
  exact ⟨n,b,α,β,hb.trans hc,ht,fun r _ => hh r⟩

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

/-! Fourier box indicator for the four-prime exceptional initial segment.
The loose Rosser cutoff at 2^k is automatic on these products. -/
noncomputable section
namespace WangS4.Pack
open Finset WangSieve Dyadic2k.RI WangS1.Split
open WangS1 (bin finalPair_unique)
open scoped Classical

variable {k : ℕ} {P : Finset ℕ} {m : ℝ}

def chosen (k : ℕ) (P : Finset ℕ) (m : ℝ) : Finset (Fin 4 → ℕ) :=
  (boxProfiles P (2^k) 4 (2^k) false).filter fun j =>
    ∃ x ∈ Fintype.piFinset (fun s => primeBin P (j s)), StrictAnti x ∧ bad k m (tuplePrimes x)

theorem chosen_sub : chosen k P m ⊆ boxProfiles P (2^k) 4 (2^k) false :=
  filter_subset _ _

theorem chosen_mem : ∀ j ∈ chosen k P m,
    ∃ x ∈ Fintype.piFinset (fun s => primeBin P (j s)), StrictAnti x ∧ bad k m (tuplePrimes x) :=
  fun _ hj => (mem_filter.mp hj).2

namespace MarkBox

theorem tuple_top (x : Fin 4 → ℕ) : tuplePrimes x = topSet x 4 := by
  have h : initial 4 4 = univ := by ext j; simp [mem_initial]
  rw [tuplePrimes,topSet,h]

theorem same_bad {x y : Fin 4 → ℕ} (hx : StrictAnti x) (hy : StrictAnti y)
    (he : (fun j => bin k (x j)) = (fun j => bin k (y j)))
    (h : bad k m (tuplePrimes x)) : bad k m (tuplePrimes y) := by
  rw [tuple_top] at h ⊢
  obtain ⟨_,ha,p,q,hpq,hlo,hhi⟩ := h
  have hn : 2+1 < 4 := by decide
  obtain ⟨rfl,rfl⟩ := finalPair_unique (top_pair (i := 2) hx hn) hpq
  refine ⟨top_card hy le_rfl,?_,_,_,top_pair (i := 2) hy hn,?_,?_⟩
  · intro r hr
    obtain ⟨j,hj,rfl⟩ := mem_top.mp hr
    have hv : bin k (x j) = bin k (y j) := congrFun he j
    rw [← hv]
    exact ha _ (mem_top.mpr ⟨j,hj,rfl⟩)
  · rw [top_sum hx le_rfl,he] at hlo
    rw [top_sum hy le_rfl]
    have hv : bin k (x ⟨2+1,hn⟩) = bin k (y ⟨2+1,hn⟩) := congrFun he _
    rwa [hv] at hlo
  · rw [top_erase hx hn,top_sum hx hn.le,he] at hhi
    rw [top_erase hy hn,top_sum hy hn.le]
    have hv : bin k (x ⟨2,by decide⟩) = bin k (y ⟨2,by decide⟩) := congrFun he _
    rwa [hv] at hhi

theorem level_lt {s : Finset ℕ} {a : ℕ} (hk : 0 < k) (hm : 25/128 ≤ m) (hb : bad k m s)
    (hcap : ∀ p ∈ s, (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ))
    (ha : (a:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ)) : s.prod id * a^2 < 2^k := by
  let H : ℝ := ((2^k:ℕ):ℝ)
  have hH : 1 < H := by
    unfold H
    exact_mod_cast one_lt_pow₀ (by decide : 1 < (2:ℕ)) hk.ne'
  have hs : ((s.prod id:ℕ):ℝ) ≤ H^(3/10:ℝ) := by
    rw [Nat.cast_prod]
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      (fun p hp => cast_le_pow_bin hk (hcap p hp))) ?_
    rw [← Real.rpow_sum_of_pos (zero_lt_one.trans hH)]
    exact Real.rpow_le_rpow_of_exponent_le hH.le (by simp only [id_eq]; linarith only [bad_total hb,hm])
  have ha' : (a:ℝ) ≤ H^(9/100:ℝ) := by simpa [H] using ha
  have hex : 3/10 + 9/100 * (2:ℕ) < (1:ℝ) := by norm_num
  have h : ((s.prod id:ℕ):ℝ) * (a:ℝ)^2 < H := by
    refine lt_of_le_of_lt (mul_le_mul hs (pow_le_pow_left₀ (Nat.cast_nonneg _) ha' 2)
      (by positivity) (by positivity)) ?_
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_add (by positivity)]
    exact (Real.rpow_lt_rpow_of_exponent_lt hH hex).trans_eq (Real.rpow_one _)
  unfold H at h
  exact_mod_cast h

theorem permitted {d : ℕ} (hk : 0 < k) (hmark : 25/128 ≤ m)
    (hcap : ∀ p ∈ P, (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ))
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p)
    (hm : marked (fun _ => bad k m) 0 P d ≠ 0) :
    rosserPermitted P (2^k) false d ∧ d.primeFactors.card = 4 := by
  obtain ⟨s,hs,rfl⟩ := marked_support hm
  obtain ⟨hsub,hb⟩ := mem_badSets.mp hs
  have hb' : bad k m s := hb
  have hcap' (p : ℕ) (hp : p ∈ s) := hcap _ (hsub hp)
  have hp (p : ℕ) (hp : p ∈ s) := (hP _ (hsub hp)).1
  have hpf := primeSet_factors hp
  have hpos := primeSet_prod_pos hp
  have ha : ((1:ℕ):ℝ) ≤ (2^k:ℝ)^(9/100:ℝ) := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by norm_num)
  refine ⟨⟨(marked_nonzero hP hm).1,by simpa using level_lt hk hmark hb' hcap' ha,?_⟩,by rw [hpf]; exact hb'.1⟩
  change LowerRosserAdmissibleSet (2^k) (s.prod id).primeFactors
  rw [hpf]
  intro p hp' _
  have hd : (s.filter fun q => p ≤ q).prod id ∣ s.prod id :=
    prod_dvd_prod_of_subset _ _ id (filter_subset _ _)
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_dvd hpos hd)) (level_lt hk hmark hb' hcap' (hcap' p hp'))

theorem flag {d : ℕ} {j : Fin 4 → ℕ} (hP : ∀ p ∈ P, p.Prime ∧ Odd p)
    (hn : rosserBoxCount P j (2^k) false d ≠ 0) :
    (∃ x ∈ Fintype.piFinset (fun s => primeBin P (j s)), StrictAnti x ∧ bad k m (tuplePrimes x)) ↔
      marked (fun _ => bad k m) 0 P d ≠ 0 := by
  unfold rosserBoxCount at hn
  obtain ⟨x,hx,h⟩ := exists_ne_zero_of_sum_ne_zero hn
  have ht : tupleRosserCut (2^k) false x ∧ (∏ a,x a) = d := by
    by_contra hn
    exact h (ite_eq_right hn)
  have hm (a : Fin 4) : x a ∈ P := (mem_filter.mp (Fintype.mem_piFinset.mp hx a)).1
  have hsub : tuplePrimes x ⊆ P := by
    intro p hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    exact hm _
  have he : d = (tuplePrimes x).prod id := by
    rw [← ht.2,tuplePrimes,prod_image ht.1.1.injective.injOn]
    rfl
  rw [he,marked_prod (fun p hp => (hP p hp).1) hsub]
  constructor
  · rintro ⟨y,hy,hay,hb⟩
    have heq : (fun t => bin k (y t)) = (fun t => bin k (x t)) := by
      funext t
      have h₁ := (mem_filter.mp (Fintype.mem_piFinset.mp hx t)).2
      have h₂ := (mem_filter.mp (Fintype.mem_piFinset.mp hy t)).2
      rw [bin,bin,h₁,h₂]
    have hb' := same_bad hay ht.1.1 heq hb
    rw [ite_eq_left hb']
    exact one_ne_zero
  · intro hne
    exact ⟨x,hx,ht.1.1,Classical.byContradiction fun hn => hne (ite_eq_right hn)⟩

end MarkBox

theorem chosen_eq (hk : 0 < k) (hm : 25/128 ≤ m) (hP : ∀ p ∈ P, p.Prime ∧ Odd p)
    (hcap : ∀ p ∈ P, (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ)) (d : ℕ) :
    marked (fun _ => bad k m) 0 P d =
      (∑ j ∈ chosen k P m, rosserBoxCount P j (2^k) false d).re := by
  have hcap' (p : ℕ) (hp : p ∈ P) : p ≤ 2^k := by
    have h := (hcap p hp).trans ((Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (by norm_num : (9/100:ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _))
    exact_mod_cast h
  rw [chosen,sum_filter]
  by_cases hzero : marked (fun _ => bad k m) 0 P d = 0
  · rw [hzero,sum_eq_zero,Complex.zero_re]
    intro j _
    by_cases he : rosserBoxCount P j (2^k) false d = 0
    · simp [he]
    exact ite_eq_right (fun h => (MarkBox.flag (m := m) hP he).mp h hzero)
  have hcount := rosser_degree_eq_count P (2^k) 4 d false (fun p hp => (hP p hp).1)
  obtain ⟨hperm,hcard⟩ := MarkBox.permitted hk hm hcap hP hzero
  rw [ite_eq_left hcard,rosser_signed_indicator,ite_eq_left hperm,hcard] at hcount
  have ht : (rosserDegreeCount P 4 (2^k) false d).re = 1 :=
    mul_left_cancel₀ (show (-1:ℝ)^4 ≠ 0 by simp) (hcount.symm.trans (mul_one _).symm)
  rw [(marked_nonzero hP hzero).2.2.2.2,← ht,rosserDegreeCount,
    rosser_group_by_bins P (2^k) 4 (2^k) d false hcap']
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases he : rosserBoxCount P j (2^k) false d = 0
  · simp [he]
  exact (ite_eq_left ((MarkBox.flag (m := m) hP he).mpr hzero)).symm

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

section

/-! Uniform Fourier factorization with the prime mark kept on the left.
The same coefficient budget works for all three ranges and for the repair. -/
noncomputable section
namespace WangS4
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus Pack
open WangS1 (FlexSplit)

theorem mark_splits {η : ℝ} (hη : 0 < η) : Splittings η := by
  let R := max 4 ⌈1/(η/2)⌉₊
  have hR : ⌈1/(η/2)⌉₊ ≤ R := le_max_right _ _
  obtain ⟨J,hJ,hcost⟩ := price R (le_max_left _ _)
  refine ⟨J,by omega,?_⟩
  have hη' := half_pos hη
  filter_upwards [hcost,rough_cut hη',eventually_ge_atTop ((R+2)*100000)] with k hc hr hk
  intro L h2 hl hu Q hQ seed hs hb m hm hhi w hw hbw
  have hp (p : ℕ) (h : p ∈ largeQ η L) : ((2^k:ℕ):ℝ)^(η/2) < p :=
    (block_half h2 hl hη.le).trans_lt (band_mem.mp h).2.2.2.1
  have hrough (p : ℕ) (h : p ∈ largeQ η L) (he : p ∈ r3Primes (2^k)) : False :=
    (hr.trans_lt (hp p h)).not_ge (Nat.cast_le.mpr (Nat.mem_primesLE.mp he).1)
  obtain ⟨hs',hl'⟩ := seed_bounds hu hm seed w hs hb hw hbw
  have hbase (e : Bool) (hreg : Region e m) (D : ℕ) (hD : 2 ≤ D)
      (hD' : (D:ℝ) ≤ (L:ℝ)^(limit e-m)) :
      FlexSplit J k (↑(w * (seed * goodUpper (stopAt e k m) Q D)) : ℕ → ℝ) := by
    have f := make_frame h2 hu hQ hD hD' (by linarith [limit_max e])
    have hd := hD'.trans (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hu : (L:ℝ) ≤ (2^k:ℝ)) hreg.positive)
    rw [← mul_assoc]
    exact split_of_expansion hc.1 (fun ν => main_expansion (ν := ν) f hreg hd hk hη' hR
      (fun p h => (hp p (hQ h)).le) (fun p h => hrough p (hQ h)) hJ
      (w*seed) hs' hl')
  refine ⟨fun D hD hd hm' => hbase true ⟨hm,hhi,fun _ => hm'⟩ D hD hd,?_,?_⟩
  · intro D hD hd _
    have ha := hbase false ⟨hm,hhi,by simp⟩ D hD hd
    simpa [stopAt,goodUpper_empty] using ha
  intro D hD hd hm' Q' hQ'
  have hsub : Q' ⊆ largeQ η L := by
    intro p h
    obtain ⟨hpr,ho,hn,hlo,hup⟩ := band_mem.mp (hQ' h)
    have h1 : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    exact band_mem.mpr ⟨hpr,ho,hn,hlo,hup.trans (Real.rpow_le_rpow_of_exponent_le
      h1 (by norm_num [upperCut]))⟩
  have f := make_frame h2 hu hQ h2
    (show (L:ℝ) ≤ (L:ℝ)^(1:ℝ) by simp) le_rfl
  have g := make_frame h2 hu hsub hD hd (by norm_num [upperExp])
  have hd' := hd.trans (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast hu : (L:ℝ) ≤ (2^k:ℝ)) (by norm_num [upperExp]))
  rw [← mul_assoc]
  exact split_of_expansion hc.2 (fun ν => repair_expansion (ν := ν) f g ⟨hm,hhi,fun _ => hm'⟩
    hd' hk hη' hR (fun p h => (hp p (hsub h)).le) (fun p h => hrough p (hQ h))
    (fun p h => hrough p (hsub h)) hJ (w*seed) hs' hl')

end WangS4

end
end
