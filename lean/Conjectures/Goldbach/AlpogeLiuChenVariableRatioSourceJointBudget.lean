import Mathlib
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh
import Conjectures.TwinPrimes.CofactorTwoLinearSieve

-- Uses the registered finite Goldbach Selberg denominator and the weighted Montgomery–Vaughan sieve.

open Finset
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337
open AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.SieveMethods

namespace RatioSieve

private noncomputable def forbidden (N r p : ℕ) : Finset ℕ :=
  {0, ((N : ZMod p) * (r : ZMod p)⁻¹).val}

private theorem cast_nz {p t : ℕ} (hp : p.Prime) (ht : t.Prime) (hpt : p < t) :
    (t : ZMod p) ≠ 0 := by
  intro h
  exact hpt.ne ((Nat.prime_dvd_prime_iff_eq hp ht).mp ((ZMod.natCast_eq_zero_iff t p).mp h))

private theorem residue_card {N r p : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p < r) :
    (forbidden N r p).card = if p ∣ N then 1 else 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hr' := cast_nz hp hr hpr
  by_cases h : p ∣ N
  · have hN : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    simp [forbidden, h, hN]
  · have hN : (N : ZMod p) ≠ 0 := fun h' => h ((ZMod.natCast_eq_zero_iff _ _).mp h')
    have hnz : ((N : ZMod p) * (r : ZMod p)⁻¹).val ≠ 0 :=
      fun e => (mul_ne_zero hN (inv_ne_zero hr')) ((ZMod.val_eq_zero _).mp e)
    simp [forbidden, h, hnz.symm]

private theorem residue_ok {N r p : ℕ} (hN : 2 ∣ N) (hp : p.Prime) (hr : r.Prime)
    (hpr : p < r) : forbidden N r p ⊆ range p ∧ (forbidden N r p).card < p := by
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · intro a ha
    rcases mem_insert.mp ha with rfl | h
    · exact mem_range.mpr hp.pos
    · rw [mem_singleton.mp h]
      exact mem_range.mpr (ZMod.val_lt _)
  · rw [residue_card hp hr hpr]
    split_ifs with h
    · exact hp.one_lt
    · have : p ≠ 2 := fun e => h (e ▸ hN)
      have := hp.two_le
      omega

private theorem avoids {N r p q : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p < r)
    (hq : q.Prime) (hpq : p < q) (hs : (N - r*q).Prime)
    (hps : p < N - r*q) (hle : r*q ≤ N) : q % p ∉ forbidden N r p := by
  let : Fact p.Prime := ⟨hp⟩
  intro h
  rcases mem_insert.mp h with h | h
  · exact (cast_nz hp hq hpq) ((ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h))
  · have hv := mem_singleton.mp h
    have hq' : (q : ZMod p) = N * (r : ZMod p)⁻¹ := by
      apply ZMod.val_injective
      simpa only [ZMod.val_natCast] using hv
    apply cast_nz hp hs hps
    rw [Nat.cast_sub hle, Nat.cast_mul, hq']
    field_simp [cast_nz hp hr hpr]
    ring

private theorem density_factors {N d : ℕ} (hs : Squarefree d) :
    goldbachSieveDensity N d = ∏ p ∈ d.primeFactors, goldbachSieveDensity N p := by
  classical
  have hD : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]
  rw [goldbachSieveDensity_apply, goldbachSieveRootCount_squarefree N d hs, Nat.cast_prod,
    hD, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [goldbachSieveDensity_prime N p (Nat.mem_primeFactors.mp hp).1]
  by_cases h : p ∣ N <;> simp [h]

private theorem same_weight {N r d Q : ℕ} (hN : 2 ∣ N) (hr : r.Prime) (hrQ : Q < r)
    (hd : d ≤ Q) (hs : Squarefree d) :
    goldbachSieveDensity N d * (∏ p ∈ d.primeFactors, (1 - goldbachSieveDensity N p)⁻¹)
      = sieveWeight (forbidden N r) d := by
  rw [density_factors hs, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hP := (Nat.mem_primeFactors.mp hp).1
  have hpr := (Nat.le_of_mem_primeFactors hp).trans_lt (hd.trans_lt hrQ)
  have hpos : (0 : ℝ) < p := by exact_mod_cast hP.pos
  rw [residue_card hP hr hpr, goldbachSieveDensity_prime N p hP]
  by_cases h : p ∣ N
  · simp only [ite_eq_left h, Nat.cast_one]
    have h1 : (1 : ℝ) < p := by exact_mod_cast hP.one_lt
    field_simp
  · simp only [ite_eq_right h, Nat.cast_ofNat]
    have h2 : 2 < p := by have := hP.two_le; by_contra! hh; exact h ((show p=2 by omega) ▸ hN)
    have h2' : (2 : ℝ) < p := by exact_mod_cast h2
    field_simp

theorem row_bound (N r y Q M H : ℕ) (hN : 2 ∣ N) (hr : r.Prime) (hrQ : Q < r)
    (hQ : 1 ≤ Q) (T : Finset ℕ) (hT : T ⊆ Finset.Ioc M (M+H))
    (hprime : ∀ q ∈ T, q.Prime ∧ Q < q ∧ (N-r*q).Prime ∧ Q < N-r*q ∧ r*q ≤ N) :
    (T.card : ℝ) * GoldbachSelberg.denominator N (primorial y) Q ≤ H + 2*(Q:ℝ)^2 := by
  classical
  let Ω := forbidden N r
  let U := (Icc 1 Q).filter Squarefree
  let V := (primorial y).divisors.filter (fun d => d ≤ Q)
  have hVU : V ⊆ U := by
    intro d hd
    obtain ⟨hdv,hdQ⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdv,hdQ⟩,
      (squarefree_primorial y).squarefree_of_dvd (Nat.dvd_of_mem_divisors hdv)⟩
  have hpos (d : ℕ) (hd : d ∈ U) : 0 ≤ sieveWeight Ω d := by
    apply sieveWeight_nonneg
    intro p hp
    exact (residue_ok hN (Nat.mem_primeFactors.mp hp).1 hr
      ((Nat.le_of_mem_primeFactors hp).trans_lt ((mem_Icc.mp (mem_filter.mp hd).1).2.trans_lt hrQ))).2.le
  have hden : GoldbachSelberg.denominator N (primorial y) Q ≤ ∑ d ∈ U, sieveWeight Ω d := by
    rw [GoldbachSelberg.denominator, ← Finset.sum_filter]
    calc
      _ = ∑ d ∈ V, sieveWeight Ω d := by
        apply sum_congr rfl; intro d hd
        exact same_weight hN hr hrQ (mem_filter.mp hd).2 (mem_filter.mp (hVU hd)).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hVU (fun d hd _ => hpos d hd)
  have hLS := weighted_arithmetic_large_sieve_card Ω hQ T hT
    (fun p hp hpQ => residue_ok hN hp hr (hpQ.trans_lt hrQ)) (by
      intro p hp hpQ q hq
      obtain ⟨hq',hQq,hs,hQs,hle⟩ := hprime q hq
      exact avoids hp hr (hpQ.trans_lt hrQ) hq' (hpQ.trans_lt hQq) hs (hpQ.trans_lt hQs) hle)
  let B : ℝ := H + 2*(Q:ℝ)^2
  have hK : 0 < weightedHilbertConstant/Real.pi := div_pos weightedHilbertConstant_pos Real.pi_pos
  have hK2 : weightedHilbertConstant/Real.pi ≤ 2 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith [weightedHilbertConstant_lt, Real.pi_gt_three]
  have hBQ : 0 ≤ B := by dsimp [B]; positivity
  have hcost (d : ℕ) (hd : d ∈ U) : 0 < fareySieveCost H Q d ∧ fareySieveCost H Q d ≤ B := by
    obtain ⟨hd1,hdQ⟩ := mem_Icc.mp (mem_filter.mp hd).1
    have hQpos : 0 < (Q:ℝ) := by exact_mod_cast hQ
    have hdpos : 0 < (d:ℝ) := by exact_mod_cast hd1
    have hle : (d:ℝ) ≤ Q := by exact_mod_cast hdQ
    constructor
    · exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg H) (mul_pos (mul_pos hK hdpos) hQpos)
    · dsimp only [fareySieveCost, B]; rw [sq, ← mul_assoc]; gcongr
  have hsum : (∑ d ∈ U, sieveWeight Ω d) ≤ B * ∑ d ∈ U, sieveWeight Ω d / fareySieveCost H Q d := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro d hd
    calc
      _ = fareySieveCost H Q d * (sieveWeight Ω d / fareySieveCost H Q d) := by
        field_simp [(hcost d hd).1.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcost d hd).2 (div_nonneg (hpos d hd) (hcost d hd).1.le)
  calc
    _ ≤ (T.card:ℝ)*(B*_) := mul_le_mul_of_nonneg_left (hden.trans hsum) (by positivity)
    _ = B * ((∑ d ∈ U, sieveWeight Ω d / fareySieveCost H Q d) * (T.card:ℝ)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hLS hBQ).trans_eq (mul_one B)

end RatioSieve

namespace VariableRatio
open Finset
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337
noncomputable section

def root (N : ℕ) := (N:ℝ)^(1/50:ℝ)
def cut (N : ℕ) : ℕ := ⌊root N⌋₊
def level (N : ℕ) : ℕ := (cut N)^8
def den (N : ℕ) := GoldbachSelberg.denominator N (primorial (cut N)) (level N)

theorem root_identity {N : ℕ} : (root N)^50 = (N:ℝ) := by
  rw [root, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem root_six {N : ℕ} (hn : 10^40 ≤ N) : 6 ≤ root N := by
  apply le_of_pow_le_pow_left₀ (n := 50) (by decide) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  change (6:ℝ)^50 ≤ (root N)^50
  rw [root_identity]
  exact_mod_cast (show 6^50 ≤ N from le_trans (by decide +kernel) hn)

theorem cut_log {N : ℕ} (hn : 10^40 ≤ N) :
    Real.log (N:ℝ) ≤ 50*Real.log ((cut N:ℝ)+1) := by
  have ht := root_six hn
  have h := Real.log_le_log (by linarith : 0 < root N) (Nat.lt_floor_add_one (root N)).le
  rw [← root_identity (N:=N), Real.log_pow]
  norm_num
  exact h

theorem den_one {N : ℕ} (hn : 10^40 ≤ N) (he : Even N) : 1 ≤ den N := by
  have hy : 2 ≤ cut N := (Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg _) _)).2
    (by change (2:ℝ) ≤ root N; linarith [root_six hn])
  have hz : 1 ≤ level N := Nat.one_le_pow _ _ (by omega : 0 < cut N)
  rw [den, CentralSelberg.denominator_as_sum]
  have hnn (t : Finset ℕ) (ht : t∈(cut N).primesLE.powerset) :
      0 ≤ (if CentralSelberg.index t ≤ level N then CentralSelberg.weight N t else 0) := by
    split
    · apply Finset.prod_nonneg
      intro p hp
      exact (CentralSelberg.wgt_pos N (even_iff_two_dvd.mp he) p
        (Nat.prime_of_mem_primesLE ((Finset.mem_powerset.mp ht) hp))).le
    · rfl
  have h := Finset.single_le_sum hnn (show (∅:Finset ℕ)∈(cut N).primesLE.powerset by simp)
  simpa only [CentralSelberg.index, CentralSelberg.weight, prod_empty, hz, ↓reduceIte] using h

theorem den_log {N : ℕ} (hn : 10^40 ≤ N) (he : Even N) :
    (Real.log (N:ℝ))^2 ≤ 10000*CentralSelberg.singular N*den N := by
  have hy : 2 ≤ cut N := (Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg _) _)).2
    (by change (2:ℝ) ≤ root N; linarith [root_six hn])
  have H := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) (cut_log hn) 2
  have A := CentralSelberg.euler_mass N (cut N) (even_iff_two_dvd.mp he) (by omega)
  have C := CentralSelberg.retained N (cut N) (even_iff_two_dvd.mp he) hy
  change _ ≤ 2*CentralSelberg.singular N*CentralSelberg.mass N (cut N) at A
  change CentralSelberg.mass N (cut N) ≤ 2*den N at C
  have Cs := mul_le_mul_of_nonneg_left C (a := CentralSelberg.singular N)
    (by linarith [CentralSelberg.singular_one_le N])
  nlinarith only [H,A,Cs]

theorem singular_eq (N : ℕ) : CentralSelberg.singular N =
    ∏ p ∈ N.primeFactors.filter (fun p => 2<p), ((p:ℝ)-1)/((p:ℝ)-2) := by
  apply Finset.prod_congr rfl
  intro p hp
  have h : (2:ℝ)<p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  field_simp
  ring

def rows (N : ℕ) := (Icc 2 ⌊Real.sqrt (N:ℝ)⌋₊).filter (fun r => r.Prime ∧ level N<r)

theorem rows_le_sqrt (N : ℕ) : ((rows N).card:ℝ) ≤ Real.sqrt N := by
  have h : (rows N).card ≤ ⌊Real.sqrt (N:ℝ)⌋₊ := by
    refine (Finset.card_filter_le ..).trans ?_
    simp only [Nat.card_Icc]; omega
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (Real.sqrt_nonneg _))

theorem rows_le_bt {N : ℕ} (hn : 10^40 ≤ N) :
    ((rows N).card:ℝ) ≤ 4*Real.sqrt N/Real.log N := by
  classical
  let X := Real.sqrt (N:ℝ)
  have hx : 1<X := (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).2 (by simp; exact_mod_cast (show 1<N by omega))
  have h := Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh X 1 0 (by decide)
    (by simpa using hx) (by decide)
  simp only [Nat.mod_one, and_true, Nat.totient_one, Nat.cast_one, one_mul, div_one] at h
  have sub : rows N ⊆ (Icc 2 ⌊X⌋₊).filter Nat.Prime :=
    fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.1⟩
  have hl : Real.log X = Real.log N / 2 := Real.log_sqrt (Nat.cast_nonneg _)
  calc _ ≤ _ := (Nat.cast_le.mpr (card_le_card sub)).trans h
       _ = _ := by rw [hl]; ring

theorem scales_error {N : ℕ} (hn : 10^40 ≤ N) :
    (level N:ℝ)+2*(level N:ℝ)^2+2 + Real.sqrt N*(1+1000*(level N:ℝ)^2)
       ≤ (N:ℝ)^(9/10:ℝ) := by
  let u := root N
  have hu : 6 ≤ u := root_six hn
  have hu1 : 1 ≤ u := by linarith
  have qu : (level N:ℝ) ≤ u^8 := by
    simp only [level,Nat.cast_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith : 0 ≤ u)) _
  have qu2 := pow_le_pow_left₀ (Nat.cast_nonneg _) qu 2
  have hX : Real.sqrt (N:ℝ)=u^25 := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity : 0≤u^25)).mp
    rw [Real.sq_sqrt (Nat.cast_nonneg _), ← root_identity (N:=N)]
    change u^50=(u^25)^2; ring
  have hE : (N:ℝ)^(9/10:ℝ) = u^45 := by
    dsimp [u,root]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hu4 : 1006 ≤ u^4 := by
    exact (by norm_num : (1006:ℝ) ≤ 6^4).trans (pow_le_pow_left₀ (by norm_num) hu _)
  have hbig := mul_le_mul_of_nonneg_right hu4 (show 0 ≤ u^41 by positivity)
  have h1 : 1 ≤ u^41 := one_le_pow₀ hu1
  have h8 : u^8 ≤ u^41 := pow_le_pow_right₀ hu1 (by decide)
  have h16 : u^16 ≤ u^41 := pow_le_pow_right₀ hu1 (by decide)
  have h25 : u^25 ≤ u^41 := pow_le_pow_right₀ hu1 (by decide)
  have hmul := mul_le_mul_of_nonneg_left qu2 (show 0≤u^25 by positivity)
  rw [hX,hE]
  nlinarith only [h1,h8,h16,h25,hbig,qu,qu2,hmul]

end
end VariableRatio

namespace VariableRatio
open Finset
noncomputable section

def width (N d : ℕ) := ⌊Real.sqrt (N:ℝ)⌋₊ / d + 1

def fiber (N d r : ℕ) : Finset ℕ :=
  (Ioc (r-1) (r-1+width N d)).filter fun q =>
    q.Prime ∧ level N<q ∧ (N-r*q).Prime ∧ level N<N-r*q ∧ r*q≤N

def sources (N d : ℕ) : Finset ℕ := by
  classical
  exact (Ico 2 N).filter fun p =>
    p.Prime ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ p+r*q = N ∧ d*q ≤ (d+1)*r

theorem coverage {N d : ℕ} (hd : 100≤d) :
    (sources N d).card ≤ level N+1 + (2*(level N)^2+1) +
      ∑ r ∈ rows N, (fiber N d r).card := by
  classical
  let Q := level N
  let A := range (Q+1)
  let B := (range (2*Q^2+1)).image (fun k => N-k)
  let C := (rows N).biUnion fun r => (fiber N d r).image (fun q => N-r*q)
  have sub : sources N d ⊆ (A ∪ B) ∪ C := by
    intro p hp
    obtain ⟨_, hp, r,q,hr, hq,hrq,heq,hclose⟩ := mem_filter.mp hp
    by_cases hpQ : p ≤ Q
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega)))
    have hdelta : q-r ≤ r/d := by
      apply (Nat.le_div_iff_mul_le (by omega : 0<d)).2
      rw [Nat.sub_mul]
      have hmul : q*d ≤ r*d+r := by simpa only [Nat.add_mul,Nat.one_mul,Nat.mul_comm d] using hclose
      omega
    have hq2 : q ≤ 2*r := by have := Nat.div_le_self r d; omega
    have hN : r*q≤N := by omega
    have hsub : N-r*q=p := by omega
    by_cases hrQ : r≤Q
    · apply mem_union_left _ (mem_union_right _ ?_)
      apply mem_image.mpr
      refine ⟨r*q,mem_range.mpr ?_,hsub⟩
      have hmul := Nat.mul_le_mul hrQ (Nat.le_trans hq2 (Nat.mul_le_mul_left 2 hrQ))
      change r*q < 2*Q^2+1
      nlinarith only [hmul]
    have hrsq : (r:ℝ)^2 ≤ N := by exact_mod_cast (show r^2 ≤ N by
      calc r^2 = r*r := sq _
           _ ≤ r*q := Nat.mul_le_mul_left _ hrq
           _ ≤ N := hN)
    have hrX : r ≤ ⌊Real.sqrt (N:ℝ)⌋₊ := (Nat.le_floor_iff (Real.sqrt_nonneg _)).2
      ((Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).2 hrsq)
    have hrow : r ∈ rows N :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.two_le,hrX⟩,hr,by omega⟩
    apply mem_union_right _
    apply mem_biUnion.mpr
    refine ⟨r,hrow,mem_image.mpr ⟨q,?_,hsub⟩⟩
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨by have := hr.pos; omega,?_⟩,hq,by omega, hsub ▸ hp,by omega,hN⟩
    have h := hdelta.trans (Nat.div_le_div_right (c:=d) hrX)
    dsimp only [width]
    have := hr.pos
    omega
  have hC : C.card ≤ ∑ r ∈ rows N, (fiber N d r).card :=
    (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
  have hB : B.card ≤ 2*Q^2+1 := by
    simpa only [Finset.card_range] using
      (Finset.card_image_le (s:=range (2*Q^2+1)) (f:=fun k => N-k))
  have hA : A.card=Q+1 := Finset.card_range _
  calc _ ≤ ((A∪B)∪C).card := card_le_card sub
       _ ≤ (A∪B).card+C.card := card_union_le _ _
       _ ≤ (A.card+B.card)+C.card := by gcongr; exact card_union_le _ _
       _ ≤ _ := by rw [hA]; dsimp only [Q] at *; omega

end
end VariableRatio

namespace VariableRatio
open Finset
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux
noncomputable section

theorem combine {N d : ℕ} (hn : 10^40 ≤ N) (he : Even N) (hd : 100 ≤ d)
    (hrow : ∀ r ∈ rows N, ((fiber N d r).card:ℝ)*den N ≤
      (width N d:ℝ)+2*(level N:ℝ)^2) :
    ((sources N d).card:ℝ) ≤ 100000*CentralSelberg.singular N*(N:ℝ) /
      ((d:ℝ)*(Real.log (N:ℝ))^3)+(N:ℝ)^(9/10:ℝ) := by
  let X := Real.sqrt (N:ℝ)
  let L := Real.log (N:ℝ)
  let S := CentralSelberg.singular N
  let Q : ℝ := level N
  let D := den N
  let A := X/(d:ℝ)*(10000*S/L^2)
  let E := 1+1000*Q^2
  have hX : 0≤X := Real.sqrt_nonneg _
  have hd0 : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hS : 0≤S := by have := CentralSelberg.singular_one_le N; dsimp [S]; linarith
  have hD : 1≤D := den_one hn he
  have hDp : 0<D := by linarith
  have hDen : L^2 ≤ 10000*S*D := den_log hn he
  have hA : 0≤A := by dsimp [A]; positivity
  have hE : 0≤E := by dsimp [E]; positivity
  have hwidth : (width N d:ℝ) ≤ X/(d:ℝ)+1 := by
    simp only [width,Nat.cast_add,Nat.cast_one]
    gcongr
    rw [le_div_iff₀ hd0, ← Nat.cast_mul]
    exact (Nat.cast_le.mpr (Nat.div_mul_le_self _ _)).trans (Nat.floor_le hX)
  have hcoef : 1 ≤ (10000*S/L^2)*D := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0<L^2),one_mul]
    exact hDen
  have hrows (r : ℕ) (hr : r∈rows N) : ((fiber N d r).card:ℝ) ≤ A+E := by
    apply le_of_mul_le_mul_right (a:=D) _ hDp
    have hmain := mul_le_mul_of_nonneg_left hcoef (a:=X/(d:ℝ)) (by positivity)
    have herr := mul_le_mul_of_nonneg_left hD (a:=E) hE
    have h := hrow r hr
    change _*D ≤ (width N d:ℝ)+2*Q^2 at h
    change (fiber N d r).card*D ≤ (X/(d:ℝ)*(10000*S/L^2)+E)*D
    rw [add_mul,mul_assoc]
    have herr' : 1+2*Q^2 ≤ E := by dsimp [E]; nlinarith [sq_nonneg Q]
    linarith only [h,hwidth,hmain,herr,herr']
  have hsum := Finset.sum_le_sum hrows
  rw [Finset.sum_const,nsmul_eq_mul,mul_add] at hsum
  have hprime : ((rows N).card:ℝ) ≤ 4*X/L := rows_le_bt hn
  have htriv : ((rows N).card:ℝ) ≤ X := rows_le_sqrt _
  have hsum' := hsum.trans (add_le_add (mul_le_mul_of_nonneg_right hprime hA)
    (mul_le_mul_of_nonneg_right htriv hE))
  have hcov : ((sources N d).card:ℝ) ≤ Q+1+(2*Q^2+1)+
      ∑ r ∈ rows N, ((fiber N d r).card:ℝ) := by dsimp only [Q]; exact_mod_cast (coverage (N:=N) hd)
  have hmain : 4*X/L*A = 40000*S*(N:ℝ)/((d:ℝ)*L^3) := by
    have hx2 : X^2 = (N:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    dsimp only [A]
    rw [←hx2]; ring
  have herr : Q+2*Q^2+2+X*E ≤ (N:ℝ)^(9/10:ℝ) := scales_error hn
  have hconst : 40000*S*(N:ℝ)/((d:ℝ)*L^3) ≤ 100000*S*(N:ℝ)/((d:ℝ)*L^3) := by
    gcongr; norm_num
  change _ ≤ 100000*S*(N:ℝ)/((d:ℝ)*L^3)+_
  linarith only [hcov,hsum',hmain,herr,hconst]

end
end VariableRatio

theorem Conjectures.Goldbach.AlpogeLiuChenVariableRatioSourceJointBudget : (by
  classical
  exact
    ∀ (N d : ℕ), 10^40 ≤ N → Even N → 100 ≤ d →
      let S := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
      let bad := (Finset.Ico 2 N).filter fun p =>
        p.Prime ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ p+r*q = N ∧ d*q ≤ (d+1)*r
      (bad.card : ℝ) ≤ 100000*S*(N : ℝ)/((d : ℝ)*(Real.log (N : ℝ))^3) +
        (N : ℝ)^(9/10 : ℝ)) := by
  classical
  intro N d hn he hd
  have hcut : 2 ≤ VariableRatio.cut N :=
    (Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg _) _)).2
      (by change (2:ℝ) ≤ VariableRatio.root N; linarith [VariableRatio.root_six hn])
  have hz : 1 ≤ VariableRatio.level N := Nat.one_le_pow _ _ (by omega : 0 < VariableRatio.cut N)
  have h := VariableRatio.combine hn he hd (fun r hr =>
    RatioSieve.row_bound N r (VariableRatio.cut N) (VariableRatio.level N) (r-1)
      (VariableRatio.width N d) (even_iff_two_dvd.mp he) (Finset.mem_filter.mp hr).2.1
      (Finset.mem_filter.mp hr).2.2 hz _ (fun _ hq => (Finset.mem_filter.mp hq).1)
      (fun _ hq => (Finset.mem_filter.mp hq).2))
  rw [VariableRatio.singular_eq] at h
  exact h
