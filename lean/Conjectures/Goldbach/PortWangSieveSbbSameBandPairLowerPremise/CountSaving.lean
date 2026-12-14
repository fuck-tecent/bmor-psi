import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.WindowRect
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MarkFourier
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.HBTheta
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MarkReady
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.HBLow
import Mathlib

/- CountDefs -/
section

/-!
The prime pool uses the shorter right endpoint of BB.Blocks. Adapted from
WeakChenLi2026S2SieveLower/CountTarget.lean and CentralCount.lean,
Goldbach-Proofs 64cc7901a8629e7d3865e45143b165b6924d9e6c, Apache-2.0.
-/
open Finset WangSieve Dyadic2k.RI
open scoped Classical
noncomputable section
namespace BB.Count
open Wang2.Pack (Weight)
open BB.Blocks

def pool (N : ℕ) : Finset ℕ :=
  (Ioc (lo N) (hi N)).filter (fun n => n.Prime ∧ N.Coprime n)

def volume (N : ℕ) : ℝ := ∑ p ∈ pool N, Real.log p

def revenue (N : ℕ) (w : Weight) : ℝ :=
  ∑ p ∈ pool N, Real.log p * divisorSum w (N-p)

def Price (k : ℕ) (w : Weight) := oddTotientMass (2^k) w

def paired (η : ℝ) (k N : ℕ) (seed : Weight) (p q : ℕ) : Weight :=
  let s := Mark.up k p
  let t := Mark.up k q
  let D := ⌊(N:ℝ)^(0.59490-s-t)⌋₊
  let P := band η (9/100) N
  seed * ((mark p * mark q) * Wang2.Sort.outer (Fee.pass s t) false k D P)

def full (η : ℝ) (k N : ℕ) (seed : Weight) : Weight :=
  let M := WangS4.marks N (31/200) (25/128)
  ∑ p ∈ M, ∑ q ∈ M with p < q, paired η k N seed p q

lemma mem_pool {N p : ℕ} : p ∈ pool N ↔
    (N < 100000*p ∧ 1000*p ≤ 999*N) ∧ p.Prime ∧ N.Coprime p := by
  rw [pool,mem_filter,core_mem]

lemma pool_lt {N p : ℕ} (hp : p ∈ pool N) : p < N := by
  have := (mem_pool.mp hp).1
  omega

lemma pool_subset (N : ℕ) : pool N ⊆ primeInputs N := by
  intro p hp
  obtain ⟨_,hpr,hcp⟩ := mem_pool.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr (pool_lt hp),hpr,hpr.coprime_iff_not_dvd.mp hcp.symm⟩

end BB.Count
end

end

/- CountKernel -/
section

/-!
Prime reflection at level 0.595, with a fixed upper cutoff.
Adapted from WeakChenLi2026S2SieveLower/CentralCount.lean at Goldbach-Proofs
64cc7901a8629e7d3865e45143b165b6924d9e6c (Apache-2.0), in turn from
logtrusoul's RoughSemiprimeJointTenth/CentralCount.lean at Goldbach-Proofs
535756d182695a46dcc52db63def774131db933d (Apache-2.0).
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter WangSieve Dyadic2k.RI
open scoped Classical
noncomputable section
namespace BB.Count
open Wang2.Pack (Weight Capped assess save clean clean_apply)
open BB.Blocks

variable {k L n d p : ℕ} {w : Weight}

private lemma price_sum (h : Site k L) (hw : Wang2.Pack.Unit L w) :
    Price k w = ∑ d ∈ Icc 1 (2^k), w d / d.totient := by
  refine sum_subset (filter_subset Odd (Icc 1 (2^k : ℕ))) fun d hd hn => ?_
  have he : w d = 0 := by
    by_contra hh
    exact hn (mem_filter.mpr ⟨hd,hw.odd h.even d hh⟩)
  rw [he,zero_div]

private lemma pool_unit [R6Large (2^k)] (s : Site k L) (hw : Capped (2^k) 0.595 w)
    (hp : p ∈ pool L) (hd : w d ≠ 0) : p.Coprime d := by
  have h₀ := r6_cst (H:=2^k) (by norm_num : (0:ℝ) ≤ 64) le_rfl
  have he := ((h₀.times h₀).times h₀).times (hw d hd)
  have hu : 64*64*64*d ≤ 2^k := by
    exact_mod_cast (he.raise (b:=1) (by norm_num [r6ι])).le.trans_eq (Real.rpow_one _)
  obtain ⟨hh,ht,_⟩ := mem_pool.mp hp
  have := s.low
  exact ht.coprime_iff_not_dvd.mpr (fun hv => by
    have := Nat.le_of_dvd (Wang2.Pack.pos hd) hv
    omega)

private lemma kernel_reflection (h : Site k L) (hw : Wang2.Pack.Unit L w) (hn : n < L)
    (hu : ∀ d, w d ≠ 0 → n.Coprime d) :
    assess (2^k) w (fun d => hbKernel L d n) = divisorSum w (L-n) - Price k w := by
  unfold assess hbKernel
  simp only [mul_sub,sum_sub_distrib]
  rw [Wang2.Count.residue (k:=k) ⟨h.even,h.low,h.high,h.big⟩ w hn,price_sum h hw]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : w d = 0
  · simp [hd]
  rw [ite_eq_left (hu d hd),div_eq_mul_inv]

private lemma pool_sum (s : Site k L) (d : ℕ) :
    hbCentered L d (core L (clean L thetaWeight)) =
      ∑ p ∈ pool L, Real.log p * hbKernel L d p := by
  have he : pool L ⊆ (Ico 1 L).filter Odd := by
    intro p hp
    obtain ⟨_,hh,hu⟩ := mem_pool.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hh.pos,pool_lt hp⟩,
      Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_right (even_iff_two_dvd.mp s.even) hu.symm)⟩
  have ht (n : ℕ) :
      core L (clean L thetaWeight) n = if n ∈ pool L then Real.log n else 0 := by
    simp only [core,cut_apply,clean_apply,theta_apply,pool,lo,hi,mem_filter]
    split_ifs <;> tauto
  have hf : ((Ico 1 L).filter Odd).filter (· ∈ pool L) = pool L := by
    ext n;rw [mem_filter,and_iff_right_iff_imp];exact fun h => he h
  simp only [hbCentered,ht,ite_mul,zero_mul,← sum_filter,hf]

lemma pool_price [R6Large (2^k)] (s : Site k L) (hw : Wang2.Pack.Unit L w)
    (hc : Capped (2^k) 0.595 w) :
    probe (2^k) L w (clean L thetaWeight) = revenue L w - volume L * Price k w := by
  simp only [probe,action,assess,pool_sum s,mul_sum]
  rw [sum_comm,revenue,volume,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← mul_sub,← kernel_reflection s hw (pool_lt hp) (fun d hd => pool_unit s hc hp hd),
    assess,mul_sum]
  exact sum_congr rfl fun d _ => by ring

theorem full_scope {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/10^10) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Site k N → ∀ seed : Weight, Seed η N seed →
      Wang2.Pack.Unit N (full η k N seed) ∧ Capped (2^k) 0.595 (full η k N seed) := by
  obtain ⟨J,_,hr⟩ := Mark.both_ready hη hη'
  filter_upwards [hr,Mark.up_range] with k hready hrange N h seed hseed
  have hn : 2 ≤ N := by have := h.big; omega
  have h0 := hrange N hn h.low h.high
  have hv (d : ℕ) (hd : full η k N seed d ≠ 0) :
      N.Coprime d ∧ R6Up (2^k) d 0.595 := by
    simp only [full, arith_sum_apply] at hd
    obtain ⟨p,hp,hne⟩ := exists_ne_zero_of_sum_ne_zero hd
    obtain ⟨q,hq,hne⟩ := exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨hq,hpq⟩ := mem_filter.mp hq
    let s := Mark.up k p
    let t := Mark.up k q
    let D := ⌊(N:ℝ)^(0.59490-s-t)⌋₊
    let P := band η (9/100) N
    have hr' := hready N hn h.low h.high s t {p} {q} seed
      (h0 p hp).1 (Mark.up_mono k hpq.le) (h0 q hq).2
      (by simp [hp,s])
      (by simp [hq,t])
      (by simp [hpq.ne]) hseed
    have he : Mark.line true k D s t {p} {q} P seed +
        Mark.line false k D s t {p} {q} P seed = paired η k N seed p q := by
      rw [Mark.line_eq]
      simp [Mark.tags,paired,D,P,s,t]
    rw [← he,add_apply] at hne
    by_cases hl : Mark.line true k D s t {p} {q} P seed d = 0
    · rw [hl,zero_add] at hne
      have hb := hr'.2.2.2 d hne
      have h1 : (1:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast h.scale.le
      exact ⟨hr'.2.1 d hne, hb.nn, hb.le.trans
        (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))⟩
    · exact ⟨hr'.1.unit d hl,hr'.1.level d hl⟩
  exact ⟨fun d hd => (hv d hd).1, fun d hd => (hv d hd).2⟩

end BB.Count
end

end

/- HBLine -/
section

/-!
Assemble the two dyadic branches at a fixed pair of label bins.
The normalization and triangle inequality follow the approach in
WeakChenLi2026S2SieveLower.CentralCount (local alias
PortWangSieveS2SecondCutoffBaseLower.CentralCount), Goldbach-Proofs
64cc7901a8629e7d3865e45143b165b6924d9e6c, Apache-2.0.
-/

open Filter Finset Goldbach.Dyadic2k.HighModulus WangSieve
open Wang2.Pack (Weight assess clean Small Capped save)
open BB.Blocks BB.Mark
open scoped Classical
noncomputable section
namespace BB.Count

theorem theta_split (hgrh : DirichletGRH) (hGood : BB.Move.GoodPay BB.Rates.Contract)
    (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Site k N → ∀ hi lo : Weight,
      BB.Pack.Ready k N J hi → Wang2.Pack.Unit N lo → Small 1 lo →
      Capped (2^k) 0.49501 lo →
      |probe (2^k) N (hi+lo) (clean N thetaWeight)| ≤ save (2^k) a := by
  filter_upwards [theta_saving hgrh hGood J (a+1),theta_low hgrh (a+1),
    logs.eventually_ge_atTop 2] with k hh hl he N h x y hx hu hs hc
  have hadd : probe (2^k) N (x+y) (clean N thetaWeight) =
      probe (2^k) N x (clean N thetaWeight) + probe (2^k) N y (clean N thetaWeight) := by
    simp only [probe,action,assess,add_apply,add_mul,sum_add_distrib]
  rw [hadd]
  exact (abs_add_le ..).trans ((add_le_add (hh N h x hx) (hl N h y hu hs hc)).trans
    (save_join he a))

theorem line_saving (hgrh : DirichletGRH) (hGood : BB.Move.GoodPay BB.Rates.Contract)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/10^10) (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Site k N →
      ∀ (s t : ℝ) (A B : Finset ℕ) (seed : ArithmeticFunction ℝ),
      0.155 ≤ s → s ≤ t → t ≤ 0.19532 →
      (∀ p ∈ A, p ∈ WangS4.marks N (31/200) (25/128) ∧ up k p = s) →
      (∀ p ∈ B, p ∈ WangS4.marks N (31/200) (25/128) ∧ up k p = t) →
      Disjoint A B → WangSieve.Seed η N seed →
      let D := ⌊(N:ℝ)^(0.59490-s-t)⌋₊
      let P := band η (9/100) N
      let w := seed * ((tags A * tags B) * Wang2.Sort.outer (BB.Fee.pass s t) false k D P)
      |probe (2^k) N w (clean N thetaWeight)| ≤ save (2^k) a := by
  obtain ⟨J,_,hr⟩ := both_ready hη hη'
  filter_upwards [hr,theta_split hgrh hGood J a] with k hk he
  intro N hn s t A B seed hs hst ht hA hB hab hseed D P w
  have h := hk N (by have := hn.big;omega) hn.low hn.high s t A B seed
    hs hst ht hA hB hab hseed
  dsimp only [w]
  rw [← line_eq]
  exact he N hn _ _ h.1 h.2.1 h.2.2.1 h.2.2.2

end BB.Count
end

end

/- CountPairs -/
section

/-! Averaging over all bipartitions of one bin. Each ordered pair of
distinct elements appears in exactly one fourth of the directed cuts.
For a symmetric kernel, the unordered sum is twice the mean cut sum. -/

open Finset
open scoped Classical
noncomputable section
namespace BB.Count

private lemma cut_entry {A : Finset ℕ} {p q : ℕ} (hp : p ∈ A) (hq : q ∈ A) (c : ℝ) :
    4 * (∑ S ∈ A.powerset, if p ∈ S ∧ q ∉ S then c else 0) =
      (A.powerset.card:ℝ) * (if p = q then 0 else c) := by
  by_cases he : p = q
  · simp [he]
  let B := (A.erase p).erase q
  have hq' : q ∉ B := notMem_erase _ _
  have hp' : p ∉ B := notMem_mono (erase_subset _ _) (notMem_erase _ _)
  have hp'' : p ∉ insert q B := by simp [he,hp']
  have hA : A = insert p (insert q B) := by
    unfold B
    rw [insert_erase (mem_erase.mpr ⟨Ne.symm he,hq⟩),insert_erase hp]
  rw [hA,sum_powerset_insert hp'',sum_powerset_insert hq',sum_powerset_insert hq',
    card_powerset,card_insert_of_notMem hp'',card_insert_of_notMem hq',ite_eq_right he]
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  have hmul : (↑(2^(B.card+1+1) : ℕ):ℝ) * c = 4 * ∑ _ ∈ B.powerset, c := by
    rw [sum_const,nsmul_eq_mul,card_powerset]
    push_cast
    ring
  rw [hmul]
  congr 1
  refine sum_congr rfl fun S hS => ?_
  have hs := mem_powerset.mp hS
  simp [notMem_mono hs hp',notMem_mono hs hq',he,Ne.symm he]

private lemma cut_form {A S : Finset ℕ} (hS : S ⊆ A) (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ S, ∑ q ∈ A \ S, f p q) =
      ∑ p ∈ A, ∑ q ∈ A, if p ∈ S ∧ q ∉ S then f p q else 0 := by
  symm
  rw [← sum_subset hS]
  · refine sum_congr rfl fun p hp => ?_
    simp only [hp,true_and, ← sum_filter,filter_notMem_eq_sdiff]
  · intro p _ hp
    simp [hp]

private lemma triangle (A : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hs : ∀ p ∈ A, ∀ q ∈ A, f p q = f q p) :
    (∑ p ∈ A, ∑ q ∈ A, if p = q then 0 else f p q) =
      2 * ∑ p ∈ A, ∑ q ∈ A, if p < q then f p q else 0 := by
  rw [two_mul]
  conv_rhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  rcases lt_trichotomy p q with h|h|h
  · simp [h,h.ne,not_lt.mpr h.le]
  · simp [h]
  · simp [h,Ne.symm h.ne,not_lt.mpr h.le,hs p hp q hq]

private lemma cut_total (A : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hs : ∀ p ∈ A, ∀ q ∈ A, f p q = f q p) :
    4 * (∑ S ∈ A.powerset, ∑ p ∈ S, ∑ q ∈ A \ S, f p q) =
      (A.powerset.card:ℝ) * (2 * ∑ p ∈ A, ∑ q ∈ A, if p < q then f p q else 0) := by
  rw [← triangle A f hs, sum_congr rfl (fun S hS => cut_form (mem_powerset.mp hS) f),
    sum_comm]
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm,mul_sum,mul_sum]
  exact sum_congr rfl fun q hq => cut_entry hp hq (f p q)

private lemma abs_lump {α : Type*} (A : Finset α) (f : α → ℝ) (E : ℝ)
    (h : ∀ i ∈ A, |f i| ≤ E) : |∑ i ∈ A, f i| ≤ (A.card:ℝ) * E := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul A (fun i => |f i|) E h

private lemma same_bound (A : Finset ℕ) (f : ℕ → ℕ → ℝ) (E : ℝ)
    (hs : ∀ p ∈ A, ∀ q ∈ A, f p q = f q p)
    (h : ∀ S ⊆ A, |∑ p ∈ S, ∑ q ∈ A \ S, f p q| ≤ E) :
    |∑ p ∈ A, ∑ q ∈ A, if p < q then f p q else 0| ≤ 2 * E := by
  have h' := abs_lump A.powerset (fun S => ∑ p ∈ S, ∑ q ∈ A \ S, f p q) E
    (fun S hS => h S (mem_powerset.mp hS))
  have ha := congrArg (fun x : ℝ => |x|) (cut_total A f hs)
  simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg A.powerset.card : (0:ℝ) ≤ _),abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by norm_num : (0:ℝ) < 4)] at ha
  have hp : 0 < (A.powerset.card:ℝ) := by rw [card_powerset]; positivity
  apply le_of_mul_le_mul_left _ hp
  linarith only [ha,h']

private lemma fiber_sum (M : Finset ℕ) (x : ℕ → ℝ) (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ M, ∑ q ∈ M, f p q) =
    ∑ s ∈ M.image x, ∑ t ∈ M.image x, ∑ p ∈ M with x p = s, ∑ q ∈ M with x q = t, f p q := by
  have h : ∀ i ∈ M, x i ∈ M.image x := fun i hi => mem_image_of_mem x hi
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm (s := M.image x)]
  exact sum_congr rfl fun p _ => (sum_fiberwise_of_maps_to h (f p)).symm

/-- A bound for disjoint rectangles in monotone bins implies a bound for
all unordered pairs, including pairs with coincident labels. -/
theorem pair_bound (M : Finset ℕ) (x : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (E : ℝ)
    (hE : 0 ≤ E) (hm : Monotone x)
    (hsym : ∀ p q, x p = x q → f p q = f q p)
    (h : ∀ s ∈ M.image x, ∀ t ∈ M.image x, s ≤ t →
      ∀ A B : Finset ℕ, A ⊆ M.filter (fun p => x p = s) →
      B ⊆ M.filter (fun q => x q = t) → Disjoint A B →
      |∑ p ∈ A, ∑ q ∈ B, f p q| ≤ E) :
    |∑ p ∈ M, ∑ q ∈ M with p < q, f p q| ≤
      (M.image x).card * ((M.image x).card * (2 * E)) := by
  simp only [sum_filter]
  rw [fiber_sum M x (fun p q => if p < q then f p q else 0)]
  refine abs_lump _ _ _ fun s hs => abs_lump _ _ _ fun t ht => ?_
  rcases lt_trichotomy s t with hst|hst|hst
  · have hd : Disjoint (M.filter (fun p => x p = s)) (M.filter (fun q => x q = t)) := by
      refine disjoint_left.mpr fun p hp hp' => ?_
      exact hst.ne ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hp').2)
    refine le_trans (le_of_eq (congrArg (fun y : ℝ => |y|) ?_))
      ((h s hs t ht hst.le _ _ Subset.rfl Subset.rfl hd).trans (by linarith))
    refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
    have hh : x p < x q := by rw [(mem_filter.mp hp).2,(mem_filter.mp hq).2]; exact hst
    exact ite_eq_left (hm.reflect_lt hh)
  · subst t
    refine same_bound _ f E (fun p hp q hq => hsym p q
      ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)) ?_
    intro S hS
    exact h s hs s hs le_rfl _ _ hS sdiff_subset disjoint_sdiff
  · have he : (∑ p ∈ M with x p = s, ∑ q ∈ M with x q = t,
        if p < q then f p q else 0) = 0 := by
      refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
      refine ite_eq_right (fun hpq => hst.not_ge ?_)
      rw [← (mem_filter.mp hp).2,← (mem_filter.mp hq).2]
      exact hm hpq.le
    rw [he,abs_zero]
    positivity

end BB.Count
end

end

/- CountSaving -/
section

/-! Sum the error over the two mark labels and remove the labels from the answer.
The cost of the partition uses Wang2.Pack.k_log. -/

open Goldbach.Dyadic2k.HighModulus Finset Filter WangSieve
open Wang2.Pack (Weight assess save clean)
open BB.Blocks BB.Mark
open scoped Classical
noncomputable section
namespace BB.Count

variable {k N : ℕ} {η : ℝ}

private lemma probe_sum (H L : ℕ) (w : ℕ → Weight) (S : Finset ℕ) (g : Weight) :
    probe H L (∑ p ∈ S, w p) g = ∑ p ∈ S, probe H L (w p) g := by
  simp only [probe,action,assess,arith_sum_apply,sum_mul]
  rw [sum_comm]

private lemma probe_rect (k N : ℕ) (η s t : ℝ) (seed g : Weight)
    (A B : Finset ℕ) (hA : ∀ p ∈ A, up k p = s) (hB : ∀ q ∈ B, up k q = t) :
    (∑ p ∈ A, ∑ q ∈ B, probe (2^k) N (paired η k N seed p q) g) =
      probe (2^k) N (seed * ((tags A * tags B) *
        Wang2.Sort.outer (Fee.pass s t) false k ⌊(N:ℝ)^(0.59490-s-t)⌋₊
          (band η (9/100) N))) g := by
  simp only [tags,sum_mul,mul_sum,probe_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => sum_congr rfl fun p hp => ?_
  simp only [paired,hA p hp,hB q hq]

private lemma card_bound (h : Site k N) :
    ((WangS4.marks N (31/200) (25/128)).image (up k)).card ≤ k+1 := by
  let lab (j : ℕ) := Wang2.Sort.tagWeight k j + 1 / (k : ℝ)
  refine le_trans (card_le_card (t := (range (k+1)).image lab) ?_)
    (card_image_le.trans_eq (card_range _))
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨Nat.log 2 p,mem_range.mpr (Nat.lt_succ_of_le ?_),rfl⟩
  exact (Nat.log_mono_right ((WangS4.mem_marks.mp hp).1.trans h.high)).trans_eq
    (Nat.log_pow (by decide : 1 < (2:ℕ)) k)

private lemma save_bins (a k n : ℕ) (hn : n ≤ k+1)
    (hk : (k:ℝ)*4+1 ≤ Real.log ((2^k:ℕ):ℝ)^2)
    (hl : 2 ≤ Real.log ((2^k:ℕ):ℝ)) :
    (n:ℝ)*((n:ℝ)*(2*save (2^k) (a+5))) ≤ save (2^k) a := by
  let t := Real.log ((2^k:ℕ):ℝ)
  have ht : (n:ℝ) ≤ t^2 := by
    have : (n:ℝ) ≤ k+1 := by exact_mod_cast hn
    unfold t
    linarith
  have hp := save_nonneg (2^k) (a+5)
  calc
    _ ≤ t^2 * (t^2 * (t * save (2^k) (a+5))) := by
      have hl' : 2 ≤ t := hl
      gcongr
    _ = t^5 * save (2^k) (a+5) := by ring
    _ = _ := save_scale (by linarith) a 5

theorem full_saving (hgrh : DirichletGRH) (hGood : BB.Move.GoodPay BB.Rates.Contract)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/10^10) (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Site k N → ∀ seed : Weight, Seed η N seed →
      |probe (2^k) N (full η k N seed) (clean N thetaWeight)| ≤ save (2^k) a := by
  filter_upwards [line_saving hgrh hGood hη hη' (a+5),Mark.up_range,Wang2.Pack.k_log,
    logs.eventually_ge_atTop 2] with k hrect hrange hk hl N hn seed hseed
  let M := WangS4.marks N (31/200) (25/128)
  let g := clean N thetaWeight
  let f (p q : ℕ) := probe (2^k) N (paired η k N seed p q) g
  have hsym : ∀ p q, up k p = up k q → f p q = f q p := by
    intro p q he
    simp only [f,paired,he,mul_comm (mark p) (mark q)]
  have h0 := hrange N (by have := hn.big; omega) hn.low hn.high
  simp only [full,probe_sum]
  refine le_trans (pair_bound M (up k) f _ (save_nonneg _ _) (up_mono k) hsym ?_)
    (save_bins a k _ (card_bound hn) hk hl)
  intro s hs t ht hst A B hA hB hd
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
  obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
  unfold f
  rw [probe_rect k N η (up k p) (up k q) seed g A B
    (fun i hi => (mem_filter.mp (hA hi)).2) (fun i hi => (mem_filter.mp (hB hi)).2)]
  exact hrect N hn _ _ A B seed (h0 p hp).1 hst (h0 q hq).2
    (fun _ hi => mem_filter.mp (hA hi)) (fun _ hi => mem_filter.mp (hB hi)) hd hseed

theorem total_saving (hgrh : DirichletGRH) (hGood : BB.Move.GoodPay BB.Rates.Contract)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/10^10) (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Site k N → ∀ seed : Weight, Seed η N seed →
      |revenue N (full η k N seed) - volume N * Price k (full η k N seed)| ≤ save (2^k) a := by
  filter_upwards [full_saving hgrh hGood hη hη' a,full_scope hη hη',
    dyadic.eventually r6_large] with k hsave hcap hlarge N hn seed hseed
  have : R6Large (2^k) := hlarge
  obtain ⟨hu,hc⟩ := hcap N hn seed hseed
  rw [← pool_price hn hu hc]
  exact hsave N hn seed hseed

end BB.Count
end

end
