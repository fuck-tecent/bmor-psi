import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.AllocFin
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MarkFourier
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.PackExpansion
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutBoxes
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutReady

/- MarkLimits -/
section

/-! Account for the change of normalization of the two mark exponents
between the stopping test and the dyadic factorization. -/

open Finset
open WangS1.Split (mass acc)
noncomputable section
namespace BB.Mark

variable {r : ℕ} {s t ν δ : ℝ}

def labels (s t : ℝ) (x : Fin r → ℝ) : Fin (r+2) → ℝ := Fin.cons s (Fin.cons t x)

private lemma total (x : Fin r → ℝ) :
    mass (labels s t x) (List.finRange (r+2)) = s+t+∑ i, x i := by
  rw [mass,← Fin.sum_univ_def, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [labels,add_assoc]

private lemma labels_le (hδ : 0 ≤ δ) (x : Fin r → ℝ) (l : List (Fin (r+2))) :
    mass (labels (s-δ) (t-δ) x) l ≤ mass (labels s t x) l := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [WangS1.Split.mass_cons,WangS1.Split.mass_cons]
    refine add_le_add ?_ ih
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun i => ?_) j) i <;>
      simp [labels,hδ]

theorem limits_adjust (x : Fin r → ℝ) (hδ : 0 ≤ δ) (hmδ : δ ≤ 0.00001)
    (hlo : 0.024 ≤ ν) (hhi : ν ≤ 0.4045)
    (hs : 0.155 ≤ s) (hst : s ≤ t) (ht : t ≤ 0.19532)
    (hp : ∀ i, 0 ≤ x i) (hc : ∀ i, x i ≤ 0.09001)
    (hm : Antitone x)
    (hcube : ∀ i : Fin r, Even (i.val + 1) →
      acc x (List.finRange r) i.val + 3 * x i ≤ 0.59495 - s - t)
    (hg : ∀ i : Fin r, Even (i.val + 1) → Fee.pass s t ((Iic i).val.map x))
    (htotal : 0.495 ≤ s + t + ∑ i, x i) :
    let v := labels (s-δ) (t-δ) x
    ∃ l w d : List (Fin (r+2)), (List.finRange (r+2)).Perm (l ++ w ++ d) ∧
      Pack.Limits ν (mass v l) (mass v w) (mass v d) := by
  let u := labels s t x
  have hz : u 0 = s := by simp [u,labels]
  have ho : u 1 = t := by
    have h1 : (0 : Fin (r+1)).succ = 1 := by ext; simp
    rw [← h1]
    simp [u,labels]
  have hu : (fun j : Fin r => u j.succ.succ) = x := by funext; simp [u,labels]
  obtain ⟨l,w,d,hperm,hl,hr,hd,hx⟩ := Alloc.allocate_fin_sharp u ν hlo hhi
    (by rwa [hz]) (by rwa [hz,ho]) (by rwa [ho]) (by simpa [u,labels] using hp)
    (by simpa [u,labels] using hc) (by rwa [hu])
    (by simpa [hu,hz,ho,u,labels] using hcube)
    (by rwa [hu,hz,ho]) (by rwa [show u = labels s t x from rfl,total])
  intro v
  have h1 : mass v l ≤ mass u l := labels_le hδ x l
  have h2 : mass v w ≤ mass u w := labels_le hδ x w
  have h3 : mass v d ≤ mass u d := labels_le hδ x d
  have h4 : mass u (List.finRange (r+2)) = mass v (List.finRange (r+2)) + 2 * δ := by
    rw [show u = labels s t x from rfl,show v = labels (s-δ) (t-δ) x from rfl,total,total]
    ring
  rw [Alloc.perm_mass hperm u,Alloc.perm_mass hperm v] at h4
  simp only [WangS1.Split.mass_append] at h4
  exact ⟨l,w,d,hperm,⟨by linarith,by linarith,by linarith,by linarith⟩⟩

end BB.Mark
end

end

/- MarkProfile -/
section

/-! The admissible marked boxes give the three-block partition.
Adapted from WeakChenLi2026S2SieveLower/RosserAllocation.lean
(goldbach-proofs af9cab63c3166acd61386b8627e2019becb05e4d, Apache-2.0). -/

open Finset Dyadic2k.RI
open scoped Classical
open WangS1.Split (mass acc acc_fin acc_succ initial mem_initial term_fin)
noncomputable section
namespace BB.Mark
variable {r k D : ℕ} {s t ν : ℝ} {A B P : Finset ℕ}

private lemma ordinary_cap (f : Data k D s t A B P) (hk : 100000 ≤ k)
    {p : ℕ} (hp : p ∈ P) : Wang2.Sort.bin k p ≤ 0.09001 := by
  have hp0 := (f.f.prime p hp).pos
  have hk0 : 0 < k := by omega
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < Real.log (2^k:ℝ) := by rw [Real.log_pow]; positivity
  have hc := Real.log_le_log (by exact_mod_cast hp0 : (0:ℝ)<p) (f.cap p hp)
  rw [Real.log_rpow (by positivity)] at hc
  have he : 100000 * Real.log 2 ≤ Real.log (2^k:ℝ) := by
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) h2.le
  apply le_of_mul_le_mul_right _ hL
  unfold Wang2.Sort.bin
  linarith only [he,hc,JointTenth.Sort.bin_log hk0 hp0]

theorem profile (f : Data k D s t A B P) (hk : (r+4)*100000 ≤ k)
    (hν : 0.024 ≤ ν) (hν' : ν ≤ 0.4045)
    {j : Fin r → ℕ} (hj : j ∈ Wang2.Sort.boxes (Fee.pass s t) false k D r P)
    (hf : 0.495 ≤ s + t + ∑ i, Wang2.Sort.tagWeight k (j i)) :
    let v := labels (s-1/(k:ℝ)) (t-1/(k:ℝ)) (fun i => Wang2.Sort.tagWeight k (j i))
    ∃ l w d : List (Fin (r+2)), (List.finRange (r+2)).Perm (l ++ w ++ d) ∧
      Pack.Limits ν (mass v l) (mass v w) (mass v d) := by
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hmδ : 1/(k:ℝ) ≤ 0.00001 := by
    rw [div_le_iff₀ hk0]
    linarith only [show (100000:ℝ) ≤ k by exact_mod_cast (show 100000 ≤ k by omega)]
  have hg := (mem_filter.mp hj).2.resolve_left (by decide)
  obtain ⟨x,hx,ht⟩ := (mem_filter.mp (mem_filter.mp hj).1).2
  have hp (i : Fin r) := (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
  have hpos (i : Fin r) := (f.f.prime (x i) (hp i)).pos
  refine limits_adjust (fun i => Wang2.Sort.tagWeight k (j i)) (by positivity)
    hmδ hν hν' f.lo f.st f.hi ?_ ?_ ?_ ?_ hg hf
  · intro i
    exact le_min (by norm_num) (by positivity)
  · intro i
    have hw := congrFun (JointTenth.Sort.weight_eq (k:=k) hx) i
    exact hw.symm.trans_le (ordinary_cap f (by omega) (hp i))
  · rw [← JointTenth.Sort.weight_eq (k:=k) hx]
    exact fun _ _ hij => JointTenth.Sort.bin_mono k (ht.1.antitone hij)
  · intro i ho
    have hj := ht.2.2 i ho
    have he : Iic i = initial r (i.val+1) := by
      ext z
      rw [mem_Iic,mem_initial]
      exact (Nat.lt_succ_iff (m:=z.val) (n:=i.val)).symm
    rw [he] at hj
    have h₀ := JointTenth.Sort.prefix_log_bound
      (Nat.le_trans (Nat.mul_le_mul_right 100000 (show r+2 ≤ r+4 by omega)) hk) hpos f.f.cost _ _ hj
    rw [← acc_fin (show i.val+1 ≤ r from i.isLt),acc_succ,term_fin i.isLt] at h₀
    have hw := JointTenth.Sort.weight_eq (k:=k) hx
    rw [hw, show JointTenth.Sort.bin k (x i) = _ from congrFun hw i] at h₀
    linarith only [h₀]
end BB.Mark
end

end

/- MarkCombineRank -/
section

/-!
Rank expansion of a marked weight on the upper part of the modulus range

Adapted from WeakChenLi2026S2SieveLower/CutBoxes.lean, goldbach-proofs
af9cab63c3166acd61386b8627e2019becb05e4d, Apache-2.0. The box argument
uses RoughSemiprimeJointTenth/RosserAllocation.lean and
PortWangSieveS1BaseCountLowerPremise/SieveLayers.lean from
535756d182695a46dcc52db63def774131db933d (Apache-2.0) and logtrusoul's
Rosser construction in Dyadic2kLitRiNarrowStripSieve.
-/

open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open Wang2.Sort (boxes selected tagWeight outer rank_expansion)
open scoped Classical
noncomputable section
namespace BB.Mark

private theorem mark_mul (p : ℕ) (w : ArithmeticFunction ℝ) (n : ℕ) :
    (mark p * w) n = if p ∣ n then w (n/p) else 0 := by
  by_cases hn : n = 0
  · subst n
    simp
  rw [convolution_apply]
  have h (d : ℕ) (hd : d ∈ n.divisors) :
      mark p d * w (n/d) = if d = p then w (n/d) else 0 := by
    have hp := (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hn)).ne'
    simp [WangSieve.mark_apply,hp,ite_mul]
  rw [sum_congr rfl h,sum_ite_eq']
  simp [Nat.mem_divisors,hn]

theorem tags_mul (A : Finset ℕ) (w : ArithmeticFunction ℝ) (n : ℕ) :
    (tags A * w) n = ∑ p ∈ A, if p ∣ n then w (n/p) else 0 := by
  rw [tags,sum_mul,arith_sum_apply]
  exact sum_congr rfl fun p _ => mark_mul p w n

theorem tags_pair (A B : Finset ℕ) (w : ArithmeticFunction ℝ) (n : ℕ) :
    ((tags A * tags B) * w) n =
      ∑ p ∈ A, ∑ q ∈ B, if p*q ∣ n then w (n/(p*q)) else 0 := by
  rw [mul_assoc,tags_mul]
  apply sum_congr rfl
  intro p _
  by_cases h : p ∣ n
  · rw [ite_eq_left h,tags_mul]
    simp_rw [Nat.dvd_div_iff_mul_dvd h,Nat.div_div_eq_div_mul]
  rw [ite_eq_right h]
  symm
  exact sum_eq_zero fun q _ => ite_eq_right (fun hpq => h ((dvd_mul_right p q).trans hpq))

def highBoxes (k D r : ℕ) (s t : ℝ) (P : Finset ℕ) : Finset (Fin r → ℕ) :=
  (boxes (Fee.pass s t) false k D r P).filter (fun j =>
    0.495 ≤ s + t + ∑ i, tagWeight k (j i))

def bundle (k D r : ℕ) (s t : ℝ) (A B P : Finset ℕ) (n : ℕ) : ℂ :=
  ∑ j ∈ highBoxes k D r s t P, count A B P j D n

variable {k D r R : ℕ} {s t η : ℝ} {A B P : Finset ℕ}

private theorem large_iff (f : Data k D s t A B P) {j : Fin r → ℕ} {n : ℕ}
    (hn : rosserBoxCount P j D false n ≠ 0) :
    large k s t n ↔ 0.495 ≤ s + t + ∑ i, tagWeight k (j i) := by
  obtain ⟨x,hx,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hh : tupleRosserCut D false x ∧ (∏ i, x i) = n := by
    by_contra h
    exact hne (ite_eq_right h)
  have hp (i : Fin r) := f.f.prime _ (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
  have he := (tuple_primes_facts hh.1.1 hp).1
  have hw := JointTenth.Sort.weight_eq (k:=k) hx
  rw [large,← hh.2,he,tuplePrimes,image_val_of_injOn hh.1.1.injective.injOn,Multiset.map_map]
  change (0.495 ≤ s + t + ∑ i, JointTenth.Sort.bin k (x i)) ↔ _
  rw [hw]

private theorem high_selected (f : Data k D s t A B P) (r n : ℕ) :
    (if large k s t n then selected (Fee.pass s t) false k D r P n else 0) =
      ∑ j ∈ highBoxes k D r s t P, rosserBoxCount P j D false n := by
  rw [selected,highBoxes,sum_filter,ite_sum_zero]
  apply sum_congr rfl
  intro j _
  by_cases hn : rosserBoxCount P j D false n = 0
  · simp [hn]
  simp only [large_iff f hn]

private theorem rank_sift (f : Data k D s t A B P)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k : ℕ) : ℝ)^η ≤ p) (n : ℕ) :
    sift true k D s t P n = ∑ r : Fin (R+1), (-1:ℝ)^r.val *
      (∑ j ∈ highBoxes k D r.val s t P, rosserBoxCount P j D false n).re := by
  change (if large k s t n ↔ true = true then outer (Fee.pass s t) false k D P n else 0) = _
  simp only [iff_true,rank_expansion f.f hη hR hp,← high_selected f]
  by_cases h : large k s t n <;> simp [h]

private theorem bundle_eq (k D r : ℕ) (s t : ℝ) (A B P : Finset ℕ) (n : ℕ) :
    bundle k D r s t A B P n = ∑ p ∈ A, ∑ q ∈ B, if p*q ∣ n then
      ∑ j ∈ highBoxes k D r s t P, rosserBoxCount P j D false (n/(p*q)) else 0 := by
  unfold bundle count
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  simp_rw [ite_sum_zero]

theorem rank_line (f : Data k D s t A B P)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k : ℕ) : ℝ)^η ≤ p) (n : ℕ) :
    ((tags A * tags B) * sift true k D s t P) n =
      ∑ r : Fin (R+1), (-1:ℝ)^r.val * (bundle k D r.val s t A B P n).re := by
  rw [tags_pair]
  simp only [bundle_eq,Complex.re_sum,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro p _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro q _
  by_cases h : p*q ∣ n
  · simp only [ite_eq_left h]
    exact rank_sift f hη hR hp _
  simp [h]

end BB.Mark
end

end

/- MarkPiece -/
section

/-! One marked, filtered dyadic box. -/
open Finset
open WangS1.Split (Bounded Length cost)
namespace BB.Mark

theorem piece {r k D J : ℕ} {s t ν : ℝ} {A B P : Finset ℕ} {seed : ArithmeticFunction ℂ}
    (f : Data k D s t A B P) (hk : (r+4)*100000 ≤ k)
    (hJ : r+3 ≤ J) (hν : 0.024 ≤ ν) (hν' : ν ≤ 0.4045)
    (hs : Bounded 0 seed) (hl : Length k (1/100000) seed)
    {j : Fin r → ℕ} (hj : j ∈ Wang2.Sort.boxes (Fee.pass s t) false k D r P)
    (hf : 0.495 ≤ s + t + ∑ i, Wang2.Sort.tagWeight k (j i)) :
    Pack.Expansion k J ν
      (fun n => (∑ d ∈ n.divisors, seed d * count A B P j D (n/d)).re)
      (cost k r) := by
  obtain ⟨w,g,hw,hg,hsq,hc⟩ := fourier f.f j
    (fun p hp => (f.left p hp).1) (fun p hp => (f.right p hp).1) f.ab f.ap f.bp
  obtain ⟨l,b,d,he,hz⟩ := profile f hk hν hν' hj hf
  exact (Pack.box_expansion w g hk hJ he hz hs hl (support f (by omega) j)
    hg hsq hc).transfer hw (fun _ => rfl)

end BB.Mark

end

/- MarkCombine -/
section

/-!
Summing the high-modulus packets for a fixed pair of marked bins

Adapted from WeakChenLi2026S2SieveLower/CutExpansion.lean and CutReady.lean,
goldbach-proofs af9cab63c3166acd61386b8627e2019becb05e4d (Apache-2.0).
Based on logtrusoul's RoughSemiprimeJointTenth/WeightedDistribution.lean
at 535756d182695a46dcc52db63def774131db933d (Apache-2.0), and on
WangS1.Split and WangS1.Split565 in PortWangSieveS1BaseCountLowerPremise
and WeakChenLi2026S1SieveLower at d4e785c37e7733e64e175f86b07156eb324f7f0f
(Apache-2.0).
-/

open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (cost liftSeed Length Bounded block_half block_cost)
open Wang2.Pack (Weight Small Capped)
open scoped Classical
noncomputable section
namespace BB.Mark

variable {k D r R J : ℕ} {s t ν η : ℝ} {A B P : Finset ℕ}

private theorem degree {seed : ArithmeticFunction ℂ}
    (f : Data k D s t A B P) (hk : (r+4)*100000 ≤ k)
    (hJ : r+3 ≤ J) (hν : 0.024 ≤ ν) (hν' : ν ≤ 0.4045)
    (hs : Bounded 0 seed) (hl : Length k (1/100000) seed) :
    Pack.Expansion k J ν
      (fun n => (∑ d ∈ n.divisors, seed d * bundle k D r s t A B P (n/d)).re)
      (2 * rosserExpansionCost (2^k) r) := by
  let F := highBoxes k D r s t P
  let c (j : F) (n : ℕ) := (∑ d ∈ n.divisors,
    seed d * count A B P j.val D (n/d)).re
  have hc (j : F) : Pack.Expansion k J ν (c j) (cost k r) :=
    piece f hk hJ hν hν' hs hl (mem_filter.mp j.property).1 (mem_filter.mp j.property).2
  apply (Pack.Expansion.sum c (fun _ => cost k r) hc).transfer
  · have hcnt : F.card ≤ (Nat.log 2 (2^k) + 1)^r := by
      unfold F highBoxes Wang2.Sort.boxes boxProfiles
      refine (card_filter_le ..).trans ((card_filter_le ..).trans ((card_filter_le ..).trans_eq ?_))
      simp [Fintype.card_piFinset,prod_const]
    have hcost : 0 ≤ cost k r := by
      have hlog : 0 ≤ Real.log (rosserGridModulus (2^k) r) :=
        Real.log_nonneg (by exact_mod_cast NeZero.pos (rosserGridModulus (2^k) r))
      unfold cost
      positivity
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcnt) hcost).trans_eq ?_
    rw [Nat.cast_pow,rosserExpansionCost,cost]
    ring
  intro n
  simp only [bundle,mul_sum]
  rw [sum_comm,Complex.re_sum,← sum_attach F]
  rfl

private theorem raw (f : Data k D s t A B P) (hk : (R+4)*100000 ≤ k)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k:ℕ) : ℝ)^η ≤ p)
    (hJ : R+3 ≤ J)
    (hcost : 2 * (∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J)
    (w : ArithmeticFunction ℝ) (hs : Bounded 0 (liftSeed w))
    (hl : Length k (1/100000) (liftSeed w)) :
    ∀ ν : ℝ, 0.024 ≤ ν → ν ≤ 0.4045 →
      Pack.Expansion k J ν (↑(line true k D s t A B P w) : ℕ → ℝ) ((1+(k:ℝ))^J) := by
  intro ν hν hν'
  let c (r : Fin (R+1)) (n : ℕ) :=
    (-1:ℝ)^r.val * (∑ d ∈ n.divisors, liftSeed w d * bundle k D r.val s t A B P (n/d)).re
  have hh (r : Fin (R+1)) : Pack.Expansion k J ν (c r) (2*rosserExpansionCost (2^k) r.val) := by
    have he := (Nat.mul_le_mul_right _ (Nat.add_le_add_right (show r.val ≤ R by omega) 4)).trans hk
    exact (degree f he (by omega) hν hν' hs hl).scale _ (by simp [abs_pow])
  apply (Pack.Expansion.sum c _ hh).transfer
  · rwa [← mul_sum]
  intro n
  rw [line,convolution_apply]
  simp_rw [rank_line f hη hR hp,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp only [c,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [show liftSeed w d = (w d : ℂ) from rfl, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  ring

theorem expands (η : ℝ) (hη : 0 < η) :
  ∃ J : ℕ, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
    ∀ {D : ℕ} {s t : ℝ} {A B P : Finset ℕ} {seed : ArithmeticFunction ℝ},
      Data k D s t A B P → (∀ p ∈ P, (2^k:ℝ)^η ≤ p) →
      Bounded 0 (liftSeed seed) → Length k (1/100000) (liftSeed seed) →
      ∀ ν : ℝ, 0.024 ≤ ν → ν ≤ 0.4045 →
      BB.Pack.Expansion k J ν (↑(line true k D s t A B P seed) : ℕ→ℝ) ((1+(k:ℝ))^J) := by
  let R := ⌈1/η⌉₊
  obtain ⟨J,hJ,hcost⟩ := block_cost R
  refine ⟨J,by omega,?_⟩
  filter_upwards [hcost,eventually_ge_atTop ((R+4)*100000)] with k hc hk D s t A B P seed f hp hs hl
  exact raw f hk hη (le_refl R) (by simpa using hp) (by omega) hc seed hs hl

theorem combine (η : ℝ) (hη : 0 < η) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
      ∀ {L D : ℕ} {s t : ℝ} {A B P : Finset ℕ} {seed : Weight},
        2 ≤ L → 2^k ≤ 2*L → L ≤ 2^k →
        Data k D s t A B P → (∀ p ∈ P, (L:ℝ)^η ≤ p) → Seed η L seed →
        let w := line true k D s t A B P seed
        Wang2.Pack.Unit L w → Small 1 w → Capped (2^k) 0.595 w →
          BB.Pack.Ready k L J w := by
  obtain ⟨J,hJ,he⟩ := expands (η/2) (half_pos hη)
  refine ⟨J,hJ,?_⟩
  filter_upwards [he] with k hx L D s t A B P seed h2 hl hu f hp hs
  intro w hunit hsmall hlevel
  refine ⟨hunit,hsmall,hlevel,hx f ?_ ?_ ?_⟩
  · intro p hm
    have hh := (block_half h2 hl hη.le).trans (hp p hm)
    simpa using hh
  · intro n
    change ‖(seed n:ℂ)‖ ≤ _
    simpa using hs.bounded n
  intro n hn
  have hle : n ≤ smallLevel L := le_of_not_gt (fun h => hn
    (by simp [liftSeed,hs.support n (by omega)]))
  exact (Nat.cast_le.mpr hle).trans
    ((Nat.floor_le (by positivity : 0 ≤ (L:ℝ)^(1/100000:ℝ))).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)))

end BB.Mark
end

end
