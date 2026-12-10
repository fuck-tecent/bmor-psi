import Conjectures.Goldbach.KcShiftThm115RTupleAverage.RoughTupleMean
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.CoordinateSum
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.PrimePowers
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.LogRemoval
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.LocalRoots
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.EulerFactors

open Finset Filter

namespace KcShiftTuple

noncomputable def tupleSet (r k : ℕ) (B Q : ℝ) : Finset (Fin r → ℕ) :=
  @Finset.filter _ Function.Injective (Classical.decPred _) (Fintype.piFinset (fun _ => multiplierSet k B Q))

noncomputable def primeTotal (Q : ℝ) : ℕ := ((range (⌊Q⌋₊+1)).filter Nat.Prime).card

noncomputable def primeDelta (Q : ℝ) : ℝ := (primeTotal (2*Q):ℝ)-primeTotal Q

noncomputable def primeInterval (Q : ℝ) : Finset ℕ := (Ioc ⌊Q⌋₊ ⌊2*Q⌋₊).filter Nat.Prime

noncomputable def shiftedCount {r : ℕ} (N : ℤ) (a : Fin r → ℕ) (Q : ℝ) :=
  @Finset.filter ℕ (fun q => q.Prime ∧ Q < (q:ℝ) ∧ (q:ℝ) ≤ 2*Q ∧
    ∀ i, Nat.Prime (((a i:ℤ)*q+N).toNat)) (Classical.decPred _) (Icc (⌊Q⌋₊+1) ⌊2*Q⌋₊)

noncomputable def weightedMean {r : ℕ} (N : ℤ) (a : Fin r → ℕ) (Q : ℝ) : ℝ :=
  1/primeDelta Q * ∑ q ∈ (Icc (⌊Q⌋₊+1) ⌊2*Q⌋₊).filter Nat.Prime,
    if ∀ i, Nat.Prime (((a i:ℤ)*q+N).toNat) then ∏ i, Real.log ((a i:ℝ)*q+N) else 0

theorem prime_delta_card {Q : ℝ} (hQ : 0 ≤ Q) : primeDelta Q = ((primeInterval Q).card:ℝ) := by
  let A := (range (⌊Q⌋₊+1)).filter Nat.Prime
  let B := (range (⌊2*Q⌋₊+1)).filter Nat.Prime
  have sub : A ⊆ B := filter_subset_filter _ (range_subset_range.mpr
    (Nat.succ_le_succ (Nat.floor_mono (show Q ≤ 2*Q by linarith))))
  have diff : B \ A = primeInterval Q := by
    ext q
    simp only [A,B,primeInterval,mem_filter,mem_Ioc]
    by_cases hp : q.Prime <;> simp [hp]; omega
  rw [←diff,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
  rfl

private theorem cutoff_sets {Q : ℝ} (hQ : 0 ≤ Q) {r : ℕ} (N : ℤ) (a : Fin r → ℕ) :
    let K := (primeInterval Q).filter (fun q : ℕ => ∀ i, Nat.Prime (((a i:ℤ)*q+N).toNat))
    shiftedCount N a Q = K ∧ weightedMean N a Q =
      (∑ q ∈ K, ∏ i, Real.log ((a i:ℝ)*q+N))/(primeInterval Q).card := by
  classical
  intro K
  have hI : Icc (⌊Q⌋₊+1) ⌊2*Q⌋₊ = Ioc ⌊Q⌋₊ ⌊2*Q⌋₊ := by ext; simp
  constructor
  · ext q
    simp only [shiftedCount,K,primeInterval,hI,mem_filter,mem_Ioc]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2.2.2⟩,
      fun h => ⟨h.1.1,h.1.2,(Nat.floor_lt hQ).mp h.1.1.1,
        (Nat.le_floor_iff (by linarith : 0 ≤ 2*Q)).mp h.1.1.2,h.2⟩⟩
  · simp only [weightedMean,hI,K,primeInterval,prime_delta_card hQ,sum_filter]
    ring

theorem multiplier_members {k : ℕ} {B : ℝ} (hB : 2 ≤ B) (N : ℤ) (hN : N ≠ 0) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ Q : ℝ in atTop, ∀ a ∈ multiplierSet k B Q,
      0 < a ∧ (a:ℝ) ≤ (Real.log Q)^b ∧ a.Coprime N.natAbs := by
  classical
  let e := ((7:ℝ)^k-1)*B/6
  have he : 0 ≤ e := by
    have h := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 7) (n:=k); dsimp [e]; positivity
  refine ⟨e+1,by positivity,?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop
    (max (max 1 ((4:ℝ)^k)) (N.natAbs:ℝ)))] with Q hQ
  intro a ha
  have hL1 : 1 ≤ Real.log Q := ((le_max_left _ _).trans (le_max_left _ _)).trans hQ
  have hL0 := zero_lt_one.trans_le hL1
  have h4 := ((le_max_right _ _).trans (le_max_left _ _)).trans hQ
  obtain ⟨hap,hah⟩ := multiplier_height_mem ha hL0
  refine ⟨hap,hah.trans ?_,?_⟩
  · dsimp only [multiplierHeight]; rw [Real.rpow_add hL0,Real.rpow_one,mul_comm]
    exact mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hL0.le _)
  · obtain ⟨f,hp,hf,rfl⟩ := (mem_filter.mp ha).2
    apply Nat.Coprime.prod_left
    intro i _
    apply (hp i).coprime_iff_not_dvd.mpr
    intro hd
    have hn : (f i:ℝ) ≤ N.natAbs := by exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hN) hd
    have hle : Real.log Q ≤ (Real.log Q)^((7:ℝ)^(i:ℕ)*B) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1
        (show 1 ≤ (7:ℝ)^(i:ℕ)*B by nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 7) (n:=(i:ℕ))])
    linarith [(hf i).1,(le_max_right _ _).trans hQ]

/-- The mean estimate implies the counting assertion, with one constant for
both conjuncts and the actual dyadic prime-count denominator. -/
theorem count_from_mean (r k : ℕ) {B γ : ℝ} (hB : 2 ≤ B) {N : ℤ} (hN : N ≠ 0)
    {A : ℝ} (hA : 0 < A)
    (havg : ∀ᶠ Q : ℝ in atTop, 1/((multiplierSet k B Q).card:ℝ)^r *
      (∑ a ∈ tupleSet r k B Q, |weightedMean N a Q-∏' p, tupleFactor N a p|) ≤ A*(Real.log Q)^(-γ)) :
    ∃ C : ℝ, 0 < C ∧ ∃ Q₀ : ℝ, 3 ≤ Q₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q →
      (1/((multiplierSet k B Q).card:ℝ)^r *
        (∑ a ∈ tupleSet r k B Q, |weightedMean N a Q-∏' p, tupleFactor N a p|) ≤ C*(Real.log Q)^(-γ)) ∧
      (γ ≤ 1 → ∃ E : Finset (Fin r → ℕ), E ⊆ tupleSet r k B Q ∧
        ((E.card:ℝ) ≤ C*((multiplierSet k B Q).card:ℝ)^r*(Real.log Q)^(-(γ/2))) ∧
        ∀ a ∈ tupleSet r k B Q, a ∉ E →
          |((shiftedCount N a Q).card:ℝ)-(∏' p, tupleFactor N a p)*primeDelta Q/(Real.log Q)^r| ≤
            C*(Real.log Q)^(-(γ/2))*primeDelta Q/(Real.log Q)^r) := by
  classical
  obtain ⟨b,hb,hm⟩ := multiplier_members (k:=k) hB N hN
  obtain ⟨K,hK,hrm⟩ := remove_prime_logs r hb hN
  obtain ⟨Z,hZ,hD⟩ := multiplier_family_card k hB
  let C := max A (K+1)
  have hC := lt_of_lt_of_le hA (le_max_left A (K+1))
  refine ⟨C,hC,?_⟩
  suffices h : ∀ᶠ Q : ℝ in atTop, 3 ≤ Q ∧ _ from by
    obtain ⟨Q₀,hQ₀⟩ := eventually_atTop.mp h
    exact ⟨Q₀,(hQ₀ _ le_rfl).1,fun Q hQ => (hQ₀ Q hQ).2⟩
  filter_upwards [havg,hm,hrm,hD,prime_interval_lower,eventually_ge_atTop (3:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),Real.tendsto_log_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1/2)).bound zero_lt_one)] with Q hav hm hrm hD hp hQ hL hsmall
  let L := Real.log Q
  let d := ((multiplierSet k B Q).card:ℝ)^r
  let p := primeDelta Q
  let t := L^(-(γ/2))
  have hL0 := zero_lt_one.trans_le hL
  have ht : 0 < t := Real.rpow_pos_of_pos hL0 _
  have hq0 : 0 ≤ Q := by linarith
  have hd0 : (0:ℝ) < (multiplierSet k B Q).card := by
    by_contra! hn
    have hz : ((multiplierSet k B Q).card:ℝ) = 0 := le_antisymm hn (by positivity)
    rw [hz,mul_zero] at hD; exact (Real.rpow_pos_of_pos hL0 _).not_ge hD
  have hd : 0 < d := pow_pos hd0 _
  have hP : 0 < p := by
    rw [show p = primeDelta Q from rfl,prime_delta_card hq0]
    change Q ≤ 4*((primeInterval Q).card:ℝ)*L at hp
    by_contra! hn; have hz := le_antisymm hn (Nat.cast_nonneg (primeInterval Q).card); rw [hz] at hp; linarith
  refine ⟨hQ,hav.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hL0.le _)),?_⟩
  intro hγ
  let err := fun a : Fin r → ℕ => weightedMean N a Q-∏' l, tupleFactor N a l
  have hts : L^(-γ) = t^2 := by
    dsimp only [t]; rw [←Real.rpow_mul_natCast hL0.le]; congr 1; push_cast; ring
  change 1/d*(∑ a ∈ tupleSet r k B Q, |err a|) ≤ A*L^(-γ) at hav
  rw [one_div,mul_comm,←div_eq_mul_inv,div_le_iff₀ hd,hts] at hav
  obtain ⟨E,hE,hcard,hout⟩ := exceptional_tuples _ err ht (hav.trans_eq
    (show A*t^2*d = A*d*t^2 by ring))
  refine ⟨E,hE,hcard.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le) ht.le),?_⟩
  intro a ha he
  have ha₀ := ha
  simp only [tupleSet,mem_filter] at ha
  obtain ⟨hmem,hinj⟩ := ha
  have hs := hrm a hinj (fun i => ⟨(hm _ (Fintype.mem_piFinset.mp hmem i)).1,
    (hm _ (Fintype.mem_piFinset.mp hmem i)).2.1⟩)
  obtain ⟨hsK,hsW⟩ := cutoff_sets hq0 N a
  let S := (primeInterval Q).filter (fun q : ℕ => ∀ i, Nat.Prime (((a i:ℤ)*q+N).toNat))
  change |(S.card:ℝ)*L^r/(primeInterval Q).card-(∑ q ∈ S, ∏ i, Real.log ((a i:ℝ)*q+N))/(primeInterval Q).card| ≤ K*(Real.log L)^2/L at hs
  change shiftedCount N a Q = S at hsK
  change weightedMean N a Q = (∑ q ∈ S, ∏ i, Real.log ((a i:ℝ)*q+N))/(primeInterval Q).card at hsW
  rw [←hsW,←hsK,←prime_delta_card hq0] at hs
  have hs' : (Real.log L)^2 ≤ L^(1/2:ℝ) := by
    change ‖(Real.log L)^(2:ℝ)‖ ≤ 1*‖L^(1/2:ℝ)‖ at hsmall
    have hLpos : 0 ≤ L := hL0.le
    simpa only [one_mul,Real.norm_eq_abs,Real.rpow_two,abs_of_nonneg (sq_nonneg (Real.log L)),abs_of_nonneg (Real.rpow_nonneg hLpos (1/2:ℝ))] using hsmall
  have hv : (Real.log L)^2/L ≤ t := by
    apply (div_le_iff₀ hL0).mpr
    refine hs'.trans ?_
    rw [show t*L = L^(-(γ/2)+1) by dsimp [t]; rw [Real.rpow_add hL0,Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hdiff := (abs_sub_le (((shiftedCount N a Q).card:ℝ)*L^r/p) (weightedMean N a Q)
    (∏' l, tupleFactor N a l)).trans (add_le_add (hs.trans (by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hv hK.le :
      K*(Real.log L)^2/L ≤ K*t)) (hout a ha₀ he))
  have hbnd : |((shiftedCount N a Q).card:ℝ)*L^r/p-(∏' l, tupleFactor N a l)| ≤ C*t :=
    hdiff.trans ((show K*t+t = (K+1)*t by ring).le.trans
      (mul_le_mul_of_nonneg_right (le_max_right A (K+1)) ht.le))
  let Z := (∏' l, tupleFactor N a l)
  change |((shiftedCount N a Q).card:ℝ)-Z*p/L^r| ≤ C*t*p/L^r
  have hLpos : 0 < L := hL0
  have heq : ((shiftedCount N a Q).card:ℝ)-Z*p/L^r =
      (((shiftedCount N a Q).card:ℝ)*L^r/p-Z)*(p/L^r) := by field_simp [hP.ne',hLpos.ne']
  rw [heq,abs_mul,abs_of_nonneg (div_nonneg hP.le (pow_pos hLpos r).le),mul_div_assoc (C*t) p]
  exact mul_le_mul_of_nonneg_right hbnd (div_nonneg hP.le (pow_pos hLpos r).le)


theorem prime_mean_product {r : ℕ} (N : ℤ) (a : Fin r → ℕ) {Q : ℝ} (hQ : 0 ≤ Q)
    (hv : ∀ q ∈ primeInterval Q, ∀ i, 0 < (a i:ℤ)*q+N) :
    weightedMean N a Q = (∑ q ∈ primeInterval Q, ∏ i, primeLog (((a i:ℤ)*q+N).toNat))/(primeInterval Q).card := by
  classical
  rw [(cutoff_sets hQ N a).2,sum_filter]
  congr 1
  apply sum_congr rfl; intro q hq
  split_ifs with hp
  · apply prod_congr rfl; intro i _
    have hh : ((((a i:ℤ)*q+N).toNat:ℕ):ℝ)=(a i:ℝ)*q+N := by exact_mod_cast Int.toNat_of_nonneg (hv q hq i).le
    simp only [primeLog,hp i,↓reduceIte,hh]
  · obtain ⟨i,hi⟩ := not_forall.mp hp
    exact (prod_eq_zero (mem_univ i) (show primeLog (((a i:ℤ)*q+N).toNat)=0 by simp [primeLog,hi])).symm

set_option maxHeartbeats 1200000 in
/-- Convert the uniform signed coordinate estimate to the first assertion
of the theorem using the singular series for the same tuple. -/
theorem first_mean_from_columns (n k : ℕ) {B γ κ : ℝ} (hB : 2 ≤ B) (hκ : 0 < κ)
    (hγκ : γ+(n+1:ℕ) ≤ κ) {N : ℤ} (hN : N ≠ 0)
    {A : ℝ} (hA : 0 < A) (hcol : ∀ᶠ Q : ℝ in atTop,
      let D := multiplierSet k B Q
      let S := primeInterval Q
      let L := Real.log Q
      let w := L^κ
      let v := fun t q : ℕ => ((t:ℤ)*q+N).toNat
      let f := fun t q => primeLog (v t q)
      let g := fun t q => smallNormalizer w*KcShiftP71.Rz w (v t q)
      ∀ j : Fin (n+1), ∀ b ∈ Fintype.piFinset (fun _ : Fin n => D), Function.Injective b →
        ∀ u : ℕ → ℝ, (∀ t ∈ D, |u t| ≤ 1) →
          |∑ q ∈ S, 1/(S.card:ℝ)*crossWeight j b f g q*(∑ t ∈ D, u t*(f t q-g t q))| ≤
            A*(D.card:ℝ)*L^(-γ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop,
      1/((multiplierSet k B Q).card:ℝ)^(n+1) *
        (∑ a ∈ tupleSet (n+1) k B Q, |weightedMean N a Q-∏' p, tupleFactor N a p|) ≤ C*(Real.log Q)^(-γ) := by
  classical
  obtain ⟨b₀,hb₀,hm⟩ := multiplier_members (k:=k) hB N hN
  obtain ⟨Z,hZ,hrough⟩ := rough_mean_series (n+1) hN 1 b₀ κ (by norm_num) hb₀ hκ
  refine ⟨(n+1:ℕ)*A+Z,by positivity,?_⟩
  filter_upwards [hcol,hm,hrough,dyadic_cutoffs k (by linarith : 0 ≤ B) hκ (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (1/2:ℝ)<1) hb₀ N] with Q hcol hm hrough hg
  let S := primeInterval Q
  let D := multiplierSet k B Q
  let T := tupleSet (n+1) k B Q
  let L := Real.log Q
  let w := L^κ
  let v := fun t q : ℕ => ((t:ℤ)*q+N).toNat
  let f := fun t q => primeLog (v t q)
  let g := fun t q => smallNormalizer w*KcShiftP71.Rz w (v t q)
  obtain ⟨hQ,_,_,hL,_,_,hw,_,_,_,_,_,_,hv⟩ := hg
  have hL0 := zero_lt_one.trans_le hL
  have hR := Real.rpow_pos_of_pos hL0 (-γ)
  have heT : T = (Fintype.piFinset (fun _ : Fin (n+1) => D)).filter Function.Injective := by
    ext a; simp only [T,tupleSet,D,mem_filter]
  have hT (a) (ha : a ∈ T) : Function.Injective a ∧ ∀ i, a i ∈ D := by
    rw [heT] at ha
    exact ⟨(mem_filter.mp ha).2,Fintype.mem_piFinset.mp (mem_filter.mp ha).1⟩
  have bound (a) (ha : a ∈ T) : |roughTupleMean N a Q w - ∏' p, tupleFactor N a p| ≤ Z*L^(-γ) := by
    obtain ⟨hi,hmem⟩ := hT _ ha
    have h := hrough a hi (fun i => (hm _ (hmem i)).2.2) (by
      intro i; refine ⟨(hm _ (hmem i)).1,?_⟩; rw [one_mul]; exact_mod_cast ((hm _ (hmem i)).2.1.trans (Nat.le_ceil _)))
    apply h.trans
    have hlog := pow_le_pow_left₀ (Real.log_nonneg hL) (Real.log_le_self hL0.le) (n+1)
    have ht : L^(n+1)/L^κ ≤ L^(-γ) := by
      rw [←Real.rpow_natCast,←Real.rpow_sub hL0]
      apply Real.rpow_le_rpow_of_exponent_le hL; linarith
    exact (mul_le_mul_of_nonneg_left ht hZ.le).trans' (by
      calc Z/L^κ*(Real.log L)^(n+1) ≤ Z/L^κ*L^(n+1) := mul_le_mul_of_nonneg_left hlog (div_nonneg hZ.le (Real.rpow_nonneg hL0.le _))
           _ = _ := by ring)
  have hrep := tuple_replacement D S (fun _ => 1/(S.card:ℝ)) f g
    (by positivity : 0 ≤ A*(D.card:ℝ)*L^(-γ)) hcol
  dsimp only at hrep
  rw [←heT] at hrep
  have he (a) (ha : a ∈ T) : weightedMean N a Q-roughTupleMean N a Q w =
      ∑ q ∈ S, 1/(S.card:ℝ)*((∏ i, f (a i) q)-(∏ i, g (a i) q)) := by
    have hpos (q) (hq : q ∈ S) (i) := (hv q (mem_filter.mp hq).1 _ ((hT a ha).2 i)).1
    rw [prime_mean_product N a (by linarith) hpos,rough_mean_product N a Q w (by linarith) hpos]
    change (∑ q ∈ S, ∏ i, f (a i) q)/(S.card:ℝ)-(∑ q ∈ S, ∏ i, g (a i) q)/(S.card:ℝ) = _
    rw [←sub_div,←sum_sub_distrib,←mul_sum]; ring
  have htcard : T.card ≤ D.card^(n+1) := by
    rw [heT]; exact (card_filter_le _ _).trans_eq (by simp [Fintype.card_piFinset])
  have hs : (∑ a ∈ T, |weightedMean N a Q - ∏' p, tupleFactor N a p|) ≤
      (D.card:ℝ)^(n+1)*(((n+1:ℕ):ℝ)*A+Z)*L^(-γ) := by
    have htriangle (a) (ha : a ∈ T) := (abs_sub_le (weightedMean N a Q) (roughTupleMean N a Q w) (∏' p,tupleFactor N a p)).trans
      (add_le_add (le_refl _) (bound a ha))
    have h := sum_le_sum htriangle
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
    have h₁ : (∑ a ∈ T, |weightedMean N a Q-roughTupleMean N a Q w|) ≤ _ := (sum_congr rfl (fun a ha => congrArg abs (he a ha))).le.trans hrep
    have hc : (T.card:ℝ) ≤ (D.card:ℝ)^(n+1) := by exact_mod_cast htcard
    have hh := add_le_add h₁ (mul_le_mul_of_nonneg_right hc (mul_nonneg hZ.le hR.le))
    exact (h.trans hh).trans_eq (by push_cast; ring)
  by_cases hD : D.card=0
  · change 1/(D.card:ℝ)^(n+1)*_ ≤ _
    simp [hD]; positivity
  · have hp : 0 < (D.card:ℝ)^(n+1) := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hD) _
    change 1/(D.card:ℝ)^(n+1)*_ ≤ _
    rw [one_div,inv_mul_le_iff₀ hp]
    exact hs.trans_eq (by ring)

end KcShiftTuple
