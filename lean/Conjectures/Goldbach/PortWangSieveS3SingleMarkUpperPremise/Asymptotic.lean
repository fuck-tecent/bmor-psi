import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Selection
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Sieve
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Parameters
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Packets
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Reimbursement
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Tiles
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Distribution
import Main

section

/- Adapted from Wang S4 base4.Count, base4.Compare, and base4.Frozen
(Goldbach-Proofs, subfish-zhou/goldbach-lean, Apache-2.0). With the
new lower endpoint an input has at most eleven distinct marked factors.
We only remove primes at most N^(1-10^(-7)). -/
noncomputable section
namespace WangS3.Normalize
open Finset Filter WangSieve Dyadic2k.RI
open WangS4 (targetSum targetSum_add markWeight markWeight_apply mem_marks)
open WangS4.Compare (score source source_nn interval survives divisor_lower odd_prime)
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)
open scoped Classical

theorem targetSum_initial {N : ℕ} (hN : 1 ≤ N) (r : ℕ) :
    targetSum N (a 0) (a r) = ∑ j ∈ range r, targetSum N (a j) (b j) := by
  induction r with
  | zero =>
    have hz (q : ℕ) : markWeight N (a 0) (a 0) q = 0 := by
      rw [markWeight_apply,ite_eq_right]
      intro h
      have ht := (mem_marks.mp h).2.2.2.2
      exact not_lt_of_ge ht.1 ht.2
    simp [targetSum,divisorSum,hz]
  | succ r ih =>
    have hx : a 0 ≤ a r := by unfold a; push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
    have hy : a r ≤ b r := by unfold a b; linarith
    rw [sum_range_succ,← ih,← b_next, targetSum_add hN hx hy]

theorem grid {N : ℕ} (hN : 1 ≤ N) :
    targetSum N (9/100) (25/128) =
      ∑ j ∈ range nGrid, targetSum N (a j) (b j) := by
  rw [← a_zero,← a_end]
  exact targetSum_initial hN _

def exponent : ℝ := 9999999/10000000

variable {N p : ℕ} {x y : ℝ}

theorem card_bound (hN : 1 < N) (hp : p < N) (hx : 9/100 ≤ x) :
    (interval N (N-p) x y).card ≤ 11 := by
  let S := interval N (N-p) x y
  have hs : S ⊆ (N-p).primeFactors := filter_subset _ _
  have hd : S.prod id ∣ N-p :=
    (prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd _)
  have hu : S.prod id ≤ N := (Nat.le_of_dvd (Nat.sub_pos_of_lt hp) hd).trans (Nat.sub_le _ _)
  have h1 : (1:ℝ) < N := by exact_mod_cast hN
  have h0 := zero_lt_one.trans h1
  have he : (N:ℝ)^(x*(S.card:ℝ)) ≤ N := by
    rw [Real.rpow_mul_natCast h0.le,← prod_const]
    refine le_trans (prod_le_prod₀ (fun _ _ => by positivity)
      (fun q hq => (mem_filter.mp hq).2.1)) ?_
    rw [← Nat.cast_prod]
    exact_mod_cast hu
  have hle : x*(S.card:ℝ) ≤ 1 := by
    by_contra! hh
    exact not_lt_of_ge he ((Real.rpow_one (N:ℝ)).symm.trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt h1 hh))
  by_contra! h
  have hh : (12:ℝ) ≤ S.card := by exact_mod_cast (show 12 ≤ S.card from h)
  linarith only [hle,mul_le_mul hx hh (by norm_num) (by linarith : 0 ≤ x)]

theorem single (hN : 1 < N) (he : Even N) (hp : p ∈ range N) (hx : 9/100 ≤ x) :
    exponent * Real.log N * score N p x y ≤
      (if p ∈ (Ico 1 N).filter Odd then source N p x y else 0) +
      if (p:ℝ) ≤ (N:ℝ)^exponent then exponent * Real.log N * 11 else 0 := by
  have hm : 0 ≤ exponent * Real.log N :=
    mul_nonneg (by norm_num [exponent]) (Real.log_natCast_nonneg _)
  have ht : 0 ≤ if p ∈ (Ico 1 N).filter Odd then source N p x y else 0 :=
    by split; exact source_nn _ _ _ _; exact le_rfl
  have hs : 0 ≤ if (p:ℝ) ≤ (N:ℝ)^exponent then exponent * Real.log N * 11 else 0 :=
    by split; exact mul_nonneg hm (by norm_num); exact le_rfl
  unfold score
  split
  next h =>
    by_cases hsmall : (p:ℝ) ≤ (N:ℝ)^exponent
    · rw [ite_eq_left hsmall]
      exact le_add_of_nonneg_of_le ht (mul_le_mul_of_nonneg_left
        (by exact_mod_cast (card_bound (y := y) hN (mem_range.mp hp) hx)) hm)
    obtain ⟨_,hpr,hd⟩ := mem_filter.mp h.1
    have hm' : p ∈ (Ico 1 N).filter Odd :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨hpr.pos,mem_range.mp hp⟩,odd_prime he hpr hd⟩
    rw [ite_eq_left hm',ite_eq_right hsmall,add_zero,source,
      vonMangoldt_apply_prime hpr,survives hN h.2,mul_one]
    have h0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hl : exponent * Real.log N ≤ Real.log p := by
      rw [← Real.log_rpow h0]
      exact Real.log_le_log (by positivity) (le_of_not_ge hsmall)
    exact mul_le_mul hl (divisor_lower he h.1) (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  next => rw [mul_zero]; exact add_nonneg ht hs

def smallCost (N : ℕ) :=
  2*(N:ℝ)^exponent * (exponent * Real.log N * 11)

theorem small_bound {N : ℕ} (hN : 1 < N) :
    (∑ p ∈ range N, if (p:ℝ) ≤ (N:ℝ)^exponent then exponent * Real.log N * 11 else 0)
      ≤ smallCost N := by
  let S : Finset ℕ := (range N).filter fun (p : ℕ) => (p:ℝ) ≤ (N:ℝ)^exponent
  have hsub : S ⊆ range (⌊(N:ℝ)^exponent⌋₊+1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (mem_filter.mp hp).2))
  have h1 : (1:ℝ) ≤ (N:ℝ)^exponent :=
    Real.one_le_rpow (by exact_mod_cast hN.le) (by norm_num [exponent])
  have hc : (S.card:ℝ) ≤ 2 * (N:ℝ)^exponent := by
    have h := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)
    rw [card_range,Nat.cast_add,Nat.cast_one] at h
    linarith only [h,h1,Nat.floor_le (by positivity : (0:ℝ) ≤ (N:ℝ)^exponent)]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg _
  have he : 0 < exponent := by norm_num [exponent]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem compare_sum {N : ℕ} (hN : 1 < N) (he : Even N) {x y : ℝ} (hx : 9/100 ≤ x) :
    exponent * Real.log N * (∑ p ∈ range N, score N p x y) ≤
      targetSum N x y + smallCost N := by
  have hs := sum_le_sum (s := range N) (fun p hp => single (y := y) hN he hp hx)
  rw [← mul_sum,sum_add_distrib] at hs
  refine hs.trans (add_le_add ?_ (small_bound hN))
  have hsub : (Ico 1 N).filter Odd ⊆ range N :=
    fun _ h => mem_range.mpr (mem_Ico.mp (mem_filter.mp h).1).2
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub]
  exact le_rfl

theorem cost_small :
    ∀ᶠ N : ℕ in atTop, smallCost N ≤ 1/1000000 * base N := by
  have ho := (isLittleO_log_rpow_rpow_atTop 2
    (by norm_num : (0:ℝ) < 1/10000000)).bound (by norm_num : (0:ℝ) < 1/100000000)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ho,eventually_gt_atTop 1] with N hn hN
  simp only [Real.rpow_two, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) ((1:ℝ)/10000000))] at hn
  have hsq : Real.log N ^ 2 ≤ 1/100000000 * (N:ℝ)^(1/10000000:ℝ) :=
    (le_abs_self _).trans hn
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have he : 0 < exponent := by norm_num [exponent]
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [smallCost,base,← mul_div_assoc,le_div_iff₀ hl]
  calc
    _ = 22 * exponent * (N:ℝ)^exponent * Real.log N^2 := by ring
    _ ≤ 22 * exponent * (N:ℝ)^exponent * (1/100000000 * (N:ℝ)^(1/10000000:ℝ)) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 22 * exponent * (1/100000000) * ((N:ℝ)^exponent * (N:ℝ)^(1/10000000:ℝ)) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add hpos,show exponent+1/10000000 = 1 by norm_num [exponent],
        Real.rpow_one,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by unfold exponent; linarith only [sing_half N]) hpos.le

def upper (x y D : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
    (∑ p ∈ range N, score N p x y) / H N ≤ D + ε

theorem from_target {x y C D : ℝ} (hx : 9/100 ≤ x)
    (hg : C + 1/1000000 ≤ exponent * D)
    (ht : ∀ᶠ N : ℕ in atTop, Even N → targetSum N x y ≤ C * base N) :
    upper x y D := by
  intro ε hε
  apply eventually_atTop.mp
  filter_upwards [ht,cost_small,eventually_gt_atTop 1] with N hn hcost hN he
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have he0 : 0 < exponent := by norm_num [exponent]
  have hb := base_pos universal_half hN
  have hH : 0 < H N := by
    have h := hb
    rw [base_eq hN] at h
    exact pos_of_mul_pos_right h hl.le
  refine le_trans ?_ (le_add_of_nonneg_right hε.le)
  rw [div_le_iff₀ hH]
  apply le_of_mul_le_mul_left _ (mul_pos he0 hl)
  refine (compare_sum hN he hx).trans ((add_le_add (hn he) hcost).trans ?_)
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right hg hb.le).trans_eq ?_
  rw [base_eq hN]
  ring

end WangS3.Normalize
end

end

section

/- As in Wang S2 hbase.RowAP, apply the lower estimate to the negative
of each weight. This permits arbitrary fixed slack, even for a large
finite family of repairs. The larger common AP level does not change
the totient mass of these shorter weights. -/
noncomputable section
namespace WangS3.Settlement
open Finset Filter WangSieve Dyadic2k.RI
open FIGold (upperSum)
open WangS7 (FlexSplit FourChoice hybridShape hbMax LowerAt SmallDivisors)
open WangS3.Packets

variable {k N J j : ℕ} {η δ : ℝ} {seed w : ArithmeticFunction ℝ}
    {ι : Type} {T : ι → Tariff} {B : BadFamily} {l : ι}

theorem negative
    (hf : FlexSplit (FourChoice hybridShape) J k (↑w : ℕ → ℝ)) :
    FlexSplit (FourChoice hybridShape) J k (↑(-w) : ℕ → ℝ) := by
  intro ν hν hν'
  obtain ⟨n,b,α,β,hb,hα,he⟩ := hf ν hν hν'
  refine ⟨n,fun i => -b i,α,β,by simpa only [abs_neg],hα,?_⟩
  intro r hr
  simp only [neg_apply,he _ hr,neg_mul,Finset.sum_neg_distrib]

def payment (δ : ℝ) (k N : ℕ) (w : ArithmeticFunction ℝ) : Prop :=
  upperSum N w ≤ (N:ℝ)*oddTotientMass (totalLevel k) w + δ*base N

theorem upper_at (h : LowerAt (FourChoice hybridShape) J k δ)
    (hev : Even N) (hl : 2^k ≤ 2*N) (hu : N ≤ 2^k)
    (hs : Supported (totalLevel k) w) (hc : ∀ r, w r ≠ 0 → N.Coprime r)
    (hb : SmallDivisors w)
    (hf : FlexSplit (FourChoice hybridShape) J k (↑w : ℕ → ℝ)) :
    payment δ k N w := by
  have hle : totalLevel k ≤ hbMax k := by
    apply Nat.floor_mono
    apply Real.rpow_le_rpow_of_exponent_le _ (by norm_num [WangS7.limit])
    exact_mod_cast (show 1 ≤ (2 : ℕ) ^ k from one_le_pow₀ (by decide))
  have hs' : Supported (hbMax k) (-w) := by
    intro n hn
    rw [neg_apply,hs n (fun hh => hn ⟨hh.1,hh.2.trans hle⟩),neg_zero]
  have hc' : ∀ r, (-w) r ≠ 0 → N.Coprime r := by
    intro r hr
    rw [neg_apply,neg_ne_zero] at hr
    exact hc r hr
  have hb' : SmallDivisors (-w) := by
    obtain ⟨j,hj,h⟩ := hb
    exact ⟨j,hj,fun n => by rw [neg_apply,abs_neg]; exact h n⟩
  have hneg := h N hev hl hu (-w) hs' hc' hb' (negative hf)
  have hm : oddTotientMass (hbMax k) (-w) = - oddTotientMass (hbMax k) w := by
    simp only [oddTotientMass,neg_apply,neg_div,Finset.sum_neg_distrib]
  have hsum : upperSum N (-w) = -upperSum N w := by
    simp only [upperSum,divisorSum,neg_apply,mul_neg,Finset.sum_neg_distrib]
  rw [hm,hsum,oddMass_extend hle hs] at hneg
  unfold payment
  linarith only [hneg]

structure Charges (T : ι → Tariff) (B : BadFamily) (δ η : ℝ)
    (k N : ℕ) (seed : ArithmeticFunction ℝ) : Prop where
  ordinary : ∀ j < nGrid, payment δ k N (selected B η k N seed j)
  repaired : ∀ i, ∀ j < nGrid, payment δ k N (restored T B i η k N seed j)

theorem pay (h : LowerAt (FourChoice hybridShape) J k δ)
    (ht : ∀ l, (T l).Valid) (hv : ∀ l, (T l).Fits η k N)
    (hev : Even N) (hl : 2^k ≤ 2*N) (hu : N ≤ 2^k)
    (hN : 1 ≤ N) (hη : η < 1/100000) (hs : Seed η N seed)
    (hf : ∀ j < nGrid,
      FlexSplit (FourChoice hybridShape) J k (↑(selected B η k N seed j) : ℕ → ℝ) ∧
      ∀ l, FlexSplit (FourChoice hybridShape) J k (↑(restored T B l η k N seed j) : ℕ → ℝ)) :
    Charges T B δ η k N seed := by
  have hz : η ≤ 9/100 := by linarith
  constructor
  · intro j hj
    exact upper_at h hev hl hu (selected_support hs hu hj)
      (fun _ hr => selected_coprime hs hz hN hr)
      ⟨2,by decide,selected_size hs⟩ (hf j hj).1
  intro i j hj
  exact upper_at h hev hl hu (restored_support (ht i) (hv i) hj hs hu)
    (fun _ hr => restored_coprime (ht i) hs hz hN hr)
    ⟨3,by decide,restored_size hs⟩ ((hf j hj).2 i)

end WangS3.Settlement
end

end

section

/- Uniformly divide a single tolerance among all primary and restoration
terms. No cardinality bound on the finite tariff index is required. -/
noncomputable section
namespace WangS3.Settlement
open Finset Filter WangSieve Dyadic2k.RI
open FIGold (upperSum)
open WangS4 (targetSum)
open WangS7 (FlexSplit FourChoice hybridShape hbMax LowerAt)
open WangS3.Packets

variable {ι : Type} [Fintype ι] {T : ι → Tariff} {B : BadFamily}
    {k N : ℕ} {η δ c : ℝ} {seed : ArithmeticFunction ℝ}

def slice (ι : Type) [Fintype ι] : ℝ :=
  (1/1000000) / ((1+(Fintype.card ι:ℝ))*nGrid)

theorem slice_pos (ι : Type) [Fintype ι] : 0 < slice ι := by
  unfold slice nGrid
  positivity

theorem sum_slice (ι : Type) [Fintype ι] (x : ℝ) :
    nGrid * (slice ι * x) + (Fintype.card ι:ℝ) * (nGrid * (slice ι * x)) =
      1/1000000 * x := by
  have h1 : 0 < 1+(Fintype.card ι:ℝ) := by positivity
  unfold slice nGrid
  push_cast
  field_simp

theorem sum_payments {w : ℕ → ArithmeticFunction ℝ}
    (h : ∀ j < nGrid, payment δ k N (w j)) :
    (∑ j ∈ range nGrid, upperSum N (w j)) ≤
      (∑ j ∈ range nGrid, (N:ℝ)*oddTotientMass (totalLevel k) (w j)) +
        nGrid * (δ * base N) := by
  refine (sum_le_sum (s := range nGrid) fun j hj => (show upperSum N (w j) ≤
    (N:ℝ)*oddTotientMass (totalLevel k) (w j) + δ*base N from h j (mem_range.mp hj))).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]

theorem from_charges (hN : 1 ≤ N) (h : Bounds T B c η k N seed)
    (hp : Charges T B (slice ι) η k N seed) :
    targetSum N (9/100) (25/128) ≤ (c + bill T η k N + 1/1000000) * base N := by
  rw [Normalize.grid hN]
  refine (sum_le_sum (s := range nGrid) fun j hj => h.point j (mem_range.mp hj)).trans ?_
  rw [sum_add_distrib,sum_comm (s := range nGrid) (t := univ)]
  have h₀ := sum_payments hp.ordinary
  have h₁ := sum_le_sum (s := univ) (fun i _ => sum_payments (hp.repaired i))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] at h₁
  refine (add_le_add h₀ h₁).trans ?_
  rw [add_add_add_comm,sum_slice,add_mul]
  exact add_le_add h.mass le_rfl

def Regions (T : ι → Tariff) (B : BadFamily) (k : ℕ) : Prop :=
  StableAt T B k ∧ Retained B k ∧ Repaired T B k ∧ EvenCells B k ∧
    NonemptyCells B k ∧ Covers B T k

def Fitness (T : ι → Tariff) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 1 < N → N ≤ 2^k → ∀ η : ℝ, ∀ l, (T l).Fits η k N

def Sharpness (T : ι → Tariff) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 1 < N → N ≤ 2^k → ∀ η : ℝ, ∀ l, (T l).Sharp η k N

def Billing (T : ι → Tariff) (d : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/100000 → ∀ᶠ N : ℕ in atTop, ∀ k : ℕ,
    2^k ≤ 2*N → N ≤ 2^k → bill T η k N ≤ d

def Distribution : Prop :=
  ∀ (J : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ k : ℕ in atTop, LowerAt (FourChoice hybridShape) J k δ

theorem counts {d : ℝ} (hdist : Distribution)
    (ht : ∀ l, (T l).Valid) (hd : ∀ l, (T l).d ≤ 14999/100000)
    (hgeo : ∀ k, Regions T B k) (hfit : Fitness T) (hsharp : Sharpness T)
    (hbill : Billing T d) (hb : Available T c) :
    ∀ᶠ N : ℕ in atTop, Even N →
      targetSum N (9/100) (25/128) ≤ (c + d + 1/1000000) * base N := by
  obtain ⟨e,u,he,hu',he'⟩ := hb
  obtain ⟨η,hη,hη',hsmall,hseed⟩ := small_seed_pair he hu'
  have hmain := he' e he le_rfl η hη hη' hsmall
  obtain ⟨J,_,hsplit⟩ := splittable (B := B) ht hd hη
  apply eventually_of_block
  filter_upwards [eventually_on_block hseed,eventually_on_block hmain,
    eventually_on_block (hbill η hη hη'),eventually_on_block (eventually_gt_atTop 1),
    hdist J (slice ι) (slice_pos ι),hsplit,hfit,hsharp] with k hs hm hc hn hAP hsp hf hsh N hl hu hev
  have hN : 1 < N := hn N hl
  obtain ⟨hi,hg,hg',heven,hne,hcov⟩ := hgeo k
  have hv := hf N hN hu η
  obtain ⟨aL,seed,hpair⟩ := hs N hl
  have htar := hm N hl k hu B heven hne hcov hv (hsh N hN hu η) aL seed hpair
  have hsplit' := hsp hi hg hg' heven N hN hl hu hv seed hpair.upper
  have hpaid := pay hAP ht hv hev hl hu hN.le hη' hpair.upper hsplit'
  refine (from_charges hN.le htar hpaid).trans ?_
  exact mul_le_mul_of_nonneg_right
    (by linarith only [hc N hl k hl hu]) (base_pos universal_half hN).le

end WangS3.Settlement
end

end

section

/- The final constants are 9.69438 for the ordinary term, 0.00108 for
repairs and 10^(-6) each for the distribution and small input terms.
The common prime progression input is LFunction_eq_zero_re from Main. -/
noncomputable section
namespace WangS3
open Filter Packets

theorem close {ι : Type} [Fintype ι] {T : ι → Tariff} {B : BadFamily}
    (ht : ∀ l, (T l).Valid) (hd : ∀ l, (T l).d ≤ 14999/100000)
    (hgeo : ∀ k, StableAt T B k ∧ Retained B k ∧ Repaired T B k ∧ EvenCells B k ∧
      NonemptyCells B k ∧ Covers B T k)
    (hfit : ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 1 < N → N ≤ 2^k → ∀ η : ℝ, ∀ l, (T l).Fits η k N)
    (hsharp : ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 1 < N → N ≤ 2^k → ∀ η : ℝ, ∀ l, (T l).Sharp η k N)
    (hbill : ∀ η : ℝ, 0 < η → η < 1/100000 → ∀ᶠ N : ℕ in atTop, ∀ k : ℕ,
      2^k ≤ 2*N → N ≤ 2^k → bill T η k N ≤ 108/100000) : (by
  classical
  exact
    let defect : ℕ → ℝ := fun p =>
        if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
    let universal : ℝ := ∏' p : ℕ, (1 - defect p)
    let divisors : ℕ → ℝ := fun N =>
      ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let H : ℕ → ℝ := fun N =>
      universal * divisors N * (N : ℝ) / Real.log (N : ℝ) ^ 2
    let primeInputs : ℕ → Finset ℕ := fun N =>
      (Finset.range N).filter (fun p => p.Prime ∧ ¬ p ∣ N)
    let allowed : ℕ → Finset ℕ := fun N =>
      (Finset.range (N + 1)).filter (fun q => q.Prime ∧ 2 < q ∧ ¬ q ∣ N)
    let hasSurvived : ℕ → ℕ → Prop := fun N m =>
      ∀ q ∈ allowed N, (q : ℝ) < (N : ℝ) ^ (9 / 100 : ℝ) → ¬ q ∣ m
    let interval : ℕ → ℕ → ℝ → ℝ → Finset ℕ := fun N m a b =>
      m.primeFactors.filter (fun q => (N : ℝ) ^ a ≤ (q : ℝ) ∧ (q : ℝ) < (N : ℝ) ^ b)
    let normalizedSieve : ℕ → ℝ := fun N =>
      (∑ p ∈ Finset.range N, (@ite ℝ (p ∈ primeInputs N ∧ hasSurvived N (N - p))
      (@instDecidableAnd _ _ (Finset.decidableMem p (primeInputs N))
        (Classical.propDecidable (hasSurvived N (N - p))))
        ((interval N (N - p) (9 / 100) (25 / 128)).card : ℝ) 0)) / H N
    show Prop from
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
        normalizedSieve N ≤ (4849867909025793 / 500000000000000 - 4271466465703 / 1000000000000000 : ℝ) + ε) := by
  change Normalize.upper (9/100) (25/128)
    (4849867909025793 / 500000000000000 - 4271466465703 / 1000000000000000)
  have hu : Settlement.Distribution := WangS7.hybrid_lower LFunction_eq_zero_re
  have hc := Settlement.counts (B := B) (d := 108/100000) hu ht hd hgeo hfit hsharp hbill
    (final_bounds ht)
  exact Normalize.from_target le_rfl (by norm_num [Normalize.exponent]) hc

end WangS3
end

end
