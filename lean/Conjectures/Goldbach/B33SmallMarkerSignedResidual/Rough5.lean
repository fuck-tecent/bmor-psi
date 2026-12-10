import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Rough1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Rough4
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared14
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared15
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared19
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared25
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared26
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared4
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared5
import Mathlib

section

namespace B33SieveErrorBudget
open Finset B33WeightedBonferroni B33InverseTiltExpansion
open scoped Classical
noncomputable section

private theorem sum_powerset_insert_split {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {p : ι} (hp : p ∉ s) (f : Finset ι → ℝ) :
    (∑ t ∈ (insert p s).powerset, f t) =
      (∑ t ∈ s.powerset, f t) + ∑ t ∈ s.powerset, f (insert p t) := by
  have hdis : Disjoint s.powerset (s.powerset.image (insert p)) := by
    refine Finset.disjoint_left.mpr fun t ht hIm => ?_
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hIm
    exact hp (Finset.mem_powerset.mp ht (Finset.mem_insert_self _ _))
  rw [Finset.powerset_insert, Finset.sum_union hdis, Finset.sum_image]
  intro x hx y hy he
  have hx' := Finset.notMem_of_mem_powerset_of_notMem hx hp
  have hy' := Finset.notMem_of_mem_powerset_of_notMem hy hp
  simpa only [Finset.erase_insert hx', Finset.erase_insert hy'] using
    congrArg (fun t : Finset ι => t.erase p) he

private theorem weightedLayer_zero {ι : Type*} (w : ι → ℝ) (s : Finset ι) :
    weightedLayer w s 0 = 1 := by
  unfold weightedLayer
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset _)]
  · simp
  · intro t _ ht
    simp [Finset.card_eq_zero, ht]

private theorem weightedLayer_insert_succ {ι : Type*} [DecidableEq ι] (w : ι → ℝ)
    {s : Finset ι} {p : ι} (hp : p ∉ s) (k : ℕ) :
    weightedLayer w (insert p s) (k + 1) = weightedLayer w s (k + 1) + w p * weightedLayer w s k := by
  unfold weightedLayer
  rw [sum_powerset_insert_split hp, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hpt := Finset.notMem_of_mem_powerset_of_notMem ht hp
  simp only [Finset.card_insert_of_notMem hpt, Nat.succ.injEq, Finset.prod_insert hpt]
  by_cases hk : t.card = k <;> simp [hk]

private theorem binomial_linear_le (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (k : ℕ) :
    A ^ (k + 1) + (k + 1 : ℕ) * B * A ^ k ≤ (A + B) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hterm : 0 ≤ (k + 1 : ℕ) * B ^ 2 * A ^ k := by positivity
    calc
      _ ≤ (A ^ (k + 1) + (k + 1 : ℕ) * B * A ^ k) * (A + B) := by
        have he :
            (A ^ (k + 1) + (k + 1 : ℕ) * B * A ^ k) * (A + B) =
              (A ^ ((k + 1) + 1) + ((k + 1) + 1 : ℕ) * B * A ^ (k + 1)) +
                (k + 1 : ℕ) * B ^ 2 * A ^ k := by
          push_cast
          simp only [pow_succ]
          ring
        rw [he]
        exact le_add_of_nonneg_right hterm
      _ ≤ (A + B) ^ (k + 1) * (A + B) := mul_le_mul_of_nonneg_right ih (add_nonneg hA hB)
      _ = _ := (pow_succ _ _).symm

theorem factorial_layer_bound {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ p ∈ s, 0 ≤ w p) (k : ℕ) :
    (k.factorial : ℝ) * weightedLayer w s k ≤ (∑ p ∈ s, w p) ^ k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [weightedLayer_zero]
    | succ k => simp [weightedLayer]
  | insert p s hp ih =>
    cases k with
    | zero => simp [weightedLayer_zero]
    | succ k =>
      let A := ∑ i ∈ s, w i
      have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw i (mem_insert_of_mem hi)
      have hwp : 0 ≤ w p := hw p (mem_insert_self _ _)
      have hA : 0 ≤ A := sum_nonneg hws
      rw [weightedLayer_insert_succ w hp k, sum_insert hp]
      calc
        _ = ((k + 1).factorial : ℝ) * weightedLayer w s (k + 1) +
            ((k + 1 : ℕ) * w p) * ((k.factorial : ℝ) * weightedLayer w s k) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          ring
        _ ≤ A ^ (k + 1) + ((k + 1 : ℕ) * w p) * A ^ k :=
          (add_le_add) (ih hws (k + 1))
            (mul_le_mul_of_nonneg_left (ih hws k) (by positivity))
        _ ≤ (A + w p) ^ (k + 1) := binomial_linear_le A (w p) hA hwp k
        _ = _ := by rw [add_comm]

theorem powersetCard_weight_bound {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ p ∈ s, 0 ≤ w p) (k : ℕ) :
    (∑ t ∈ s.powersetCard k, ∏ p ∈ t, w p) ≤ (∑ p ∈ s, w p) ^ k / k.factorial := by
  have hE : weightedLayer w s k = ∑ t ∈ s.powersetCard k, ∏ p ∈ t, w p := by
    unfold weightedLayer
    rw [← Finset.sum_filter]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  rw [← hE]
  apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).2
  rw [mul_comm]
  exact factorial_layer_bound s w hw k

theorem factorial_log_cost {L X C J : ℝ} (hL : 1 ≤ L) (hX : 0 ≤ X)
    (hC : 0 ≤ C) (hXL : X ≤ C*Real.log L) (j : ℕ)
    (hj : (2*C+J)*Real.log L ≤ (j:ℝ)*Real.log 2) :
    X^j/(j.factorial:ℝ) ≤ L^(-J) := by
  have h₂ : (0:ℝ) < 2^j := by positivity
  have ha := Real.pow_div_factorial_le_exp (2*X) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hX) j
  have hb : (2:ℝ)^j = Real.exp ((j:ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hm : (2:ℝ)^j * (X^j/(j.factorial:ℝ)) = (2*X)^j/(j.factorial:ℝ) := by
    rw [mul_pow]
    ring
  calc
    _ ≤ Real.exp (2*X)/(2^j) := (le_div_iff₀ h₂).mpr (by rw [mul_comm,hm]; exact ha)
    _ = Real.exp (2*X - (j:ℝ)*Real.log 2) := by rw [hb,Real.exp_sub]
    _ ≤ Real.exp (Real.log L * (-J)) := Real.exp_le_exp.mpr (by nlinarith)
    _ = _ := (Real.rpow_def_of_pos (zero_lt_one.trans_le hL) _).symm

theorem divisor_le_power (S T : Finset ℕ) (hT : T ⊆ S) {K : ℕ}
    (hK : 1 ≤ K) (hSK : ∀ p ∈ S, p ≤ K) {k : ℕ} (hk : T.card ≤ k) :
    divisor T ≤ K^k := by
  calc
    _ ≤ ∏ _p ∈ T, K := prod_le_prod fun p hp => hSK p (hT hp)
    _ = K^T.card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right hK hk

theorem prefix_period_sum (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {K : ℕ}
    (hK : 1 ≤ K) (hSK : ∀ p ∈ S, p ≤ K) (k : ℕ) :
    (∑ T ∈ S.powerset.filter (fun T => T.card ≤ k), (divisor T : ℝ)) ≤
      (K : ℝ)^(2*k) := by
  let A := S.powerset.filter (fun T => T.card ≤ k)
  have hpoint (T : Finset ℕ) (hT : T ∈ A) : divisor T ≤ K^k :=
    divisor_le_power S T (mem_powerset.mp (mem_filter.mp hT).1) hK hSK (mem_filter.mp hT).2
  have hsub : A ⊆ S.powerset.filter (fun T => divisor T ≤ K^k) := by
    intro T hT
    exact mem_filter.mpr ⟨(mem_filter.mp hT).1,hpoint T hT⟩
  have hcard : A.card ≤ K^k :=
    (card_le_card hsub).trans (small_products_card S hS (K^k))
  have hcardR : (A.card : ℝ) ≤ (K : ℝ)^k := by exact_mod_cast hcard
  calc
    _ ≤ ∑ _T ∈ A, ((K^k : ℕ) : ℝ) := sum_le_sum fun T hT => by exact_mod_cast hpoint T hT
    _ = (A.card : ℝ)*(K : ℝ)^k := by simp
    _ ≤ ((K : ℝ)^k)*((K : ℝ)^k) := mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

theorem layer_period_sum (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {K : ℕ}
    (hK : 1 ≤ K) (hSK : ∀ p ∈ S, p ≤ K) (k : ℕ) :
    (∑ T ∈ S.powersetCard k, (divisor T : ℝ)) ≤ (K : ℝ)^(2*k) := by
  apply le_trans _ (prefix_period_sum S hS hK hSK k)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro T hT
  exact mem_filter.mpr ⟨mem_powerset.mpr (mem_powersetCard.mp hT).1,
    (mem_powersetCard.mp hT).2.le⟩

end
end B33SieveErrorBudget

end

section

namespace B33ConditionalSieveBudget
open Finset B33SieveErrorBudget B33InverseTiltExpansion B33CRTWeightedSieve
  B33SieveInterval B33ActualAffineWeight B33AffineProgression B33AffineSquare
open scoped Classical
noncomputable section

theorem sieve_error_bound (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {K : ℕ} (hK : 1 ≤ K) (hSK : ∀ p ∈ S, p ≤ K)
    (f : ∀ p : ℕ, ZMod p → ℝ)
    (hf : ∀ p ∈ S, ∀ x, 0 ≤ f p x ∧ f p x ≤ 1)
    (B k : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hmass : (∑ p ∈ S, (1-localMean p (f p))) ≤ M) :
    sieveError S f B k ≤
      2*(B : ℝ)*(M^(k+1)/((k+1).factorial : ℝ))+2*(K : ℝ)^(2*(k+1)) := by
  have hloss (p : ℕ) (hp : p ∈ S) : 0 ≤ 1-localMean p (f p) :=
    sub_nonneg.mpr (localMean_bounds (hS p hp).pos (f p) (hf p hp)).2
  have htail : (∑ T ∈ S.powersetCard (k+1), ∏ p ∈ T, (1-localMean p (f p))) ≤
      M^(k+1)/((k+1).factorial : ℝ) :=
    (powersetCard_weight_bound S _ hloss (k+1)).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg hloss) hmass (k+1)) (by positivity))
  have hpref : (∑ T ∈ S.powerset.filter (fun T => T.card ≤ k), (divisor T : ℝ)) ≤
      (K : ℝ)^(2*(k+1)) := (prefix_period_sum S hS hK hSK k).trans
        (pow_le_pow_right₀ (by exact_mod_cast hK : (1 : ℝ) ≤ K) (by omega))
  have hlayer := layer_period_sum S hS hK hSK (k+1)
  simp only [sieveError,Nat.cast_sum]
  calc
    _ ≤ 2*(B : ℝ)*(M^(k+1)/((k+1).factorial : ℝ))+
        (K : ℝ)^(2*(k+1))+(K : ℝ)^(2*(k+1)) := add_le_add (add_le_add (mul_le_mul_of_nonneg_left htail (by positivity)) hpref) hlayer
    _ = _ := by ring

theorem actual_loss_mass (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {v : ℝ} (hv : 0 ≤ v) (N q l : ℕ) :
    (∑ p ∈ S.filter (fun p => ¬p ∣ l), (1-localMean p (pulled v N q l p))) ≤
      ∑ p ∈ S, (2 : ℝ)/(p : ℝ) := by
  calc
    _ ≤ ∑ p ∈ S.filter (fun p => ¬p ∣ l), (2 : ℝ)/(p : ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpS,hpl⟩ := mem_filter.mp hp
      change 1-localMean p (fun x : ZMod p => factor v N q p ((l : ZMod p)*x)) ≤ _
      rw [factor_mean_rescale (hS p hpS) hpl,factor_mean (hS p hpS)]
      have he : (if p ∣ N*q then 1-v else 2-v) ≤ (2 : ℝ) := by split_ifs <;> linarith
      have hh := div_le_div_of_nonneg_right he (Nat.cast_nonneg p : (0 : ℝ) ≤ p)
      linarith only [hh]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

theorem actual_progression_error (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {K : ℕ} (hK : 1 ≤ K) (hSK : ∀ p ∈ S, p ≤ K)
    {v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1) (N q B l k : ℕ) (hl : 0 < l) :
    progressionError S v N q B l k ≤ forced S v l*
      (2*((B : ℝ)/(l : ℝ))*
        ((∑ p ∈ S, (2 : ℝ)/(p : ℝ))^(k+1)/((k+1).factorial : ℝ))+
        2*(K : ℝ)^(2*(k+1))+2) := by
  let T := S.filter (fun p => ¬p ∣ l)
  let M := ∑ p ∈ S, (2 : ℝ)/(p : ℝ)
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime := hS p (mem_filter.mp hp).1
  have hTK (p : ℕ) (hp : p ∈ T) : p ≤ K := hSK p (mem_filter.mp hp).1
  have hf (p : ℕ) (hp : p ∈ T) (x : ZMod p) :
      0 ≤ pulled v N q l p x ∧ pulled v N q l p x ≤ 1 := factor_bounds hv hv1 N q p _
  have hBdiv : ((B/l : ℕ) : ℝ) ≤ (B : ℝ)/(l : ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast hl : (0 : ℝ) < l)).mpr
    exact_mod_cast Nat.div_mul_le_self B l
  have hh := sieve_error_bound T hT hK hTK (pulled v N q l) hf (B/l) k
    (show 0 ≤ M by positivity) (actual_loss_mass S hS hv N q l)
  have hstep : sieveError T (pulled v N q l) (B/l) k+2 ≤
      2*((B : ℝ)/(l : ℝ))*(M^(k+1)/((k+1).factorial : ℝ))+
        2*(K : ℝ)^(2*(k+1))+2 := by
    calc
      _ ≤ (2*((B/l : ℕ) : ℝ)*(M^(k+1)/((k+1).factorial : ℝ))+
          2*(K : ℝ)^(2*(k+1)))+2 := add_le_add hh le_rfl
      _ ≤ _ := by gcongr
  unfold progressionError
  exact mul_le_mul_of_nonneg_left hstep (forced_bounds S hv hv1 l).1

end
end B33ConditionalSieveBudget

end

section

namespace B33UniformSieveBudget
open Finset Filter B33PrimeMertens B33ConditionalSieveBudget B33SieveErrorBudget
  B33AffineProgression B33AffineSquare
open scoped Classical
noncomputable section

theorem eventual_period_bound {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ K k : ℕ, 1 ≤ K →
      Real.log K ≤ L^(99/100 : ℝ) → (k : ℝ) ≤ C*Real.log L →
      (K : ℝ)^(2*(k+1)) ≤ Real.exp (ε*L) := by
  have hsmall := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/100)).const_mul_left
    (2*(C+1))).bound hε
  filter_upwards [hsmall,Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℝ)] with L hs ht hL
  intro K k hK hKup hk
  have hL0 : 0 < L := by linarith
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := zero_lt_one.trans_le hKR
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hKR
  have hsmall' : 2*(C+1)*Real.log L ≤ ε*L^(1/100 : ℝ) :=
    (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hL0 _)] using hs)
  have hdegree : ((2*(k+1) : ℕ) : ℝ) ≤ 2*(C+1)*Real.log L := by
    push_cast
    nlinarith only [hk,ht]
  have hexp : ((2*(k+1) : ℕ) : ℝ)*Real.log K ≤ ε*L := by
    calc
      _ ≤ (2*(C+1)*Real.log L)*L^(99/100 : ℝ) :=
        mul_le_mul hdegree hKup hlogK (by positivity)
      _ ≤ (ε*L^(1/100 : ℝ))*L^(99/100 : ℝ) :=
        mul_le_mul_of_nonneg_right hsmall' (by positivity)
      _ = ε*L := by rw [mul_assoc,← Real.rpow_add hL0]; norm_num
  calc
    _ = Real.exp (((2*(k+1) : ℕ) : ℝ)*Real.log K) := by
      rw [Real.exp_nat_mul,Real.exp_log hK0]
    _ ≤ _ := Real.exp_le_exp.mpr hexp

theorem eventual_progression_error (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∃ k : ℕ, ∀ K : ℕ,
      2 ≤ K → Real.log K ≤ L^(99/100 : ℝ) →
      ∀ S ⊆ upto K, ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ∀ N q B l : ℕ, 0 < l →
      progressionError S v N q B l k ≤ forced S v l*
        (2*((B : ℝ)/(l : ℝ))*L^(-A)+4*Real.exp (ε*L)) := by
  obtain ⟨M,hM,hmertens⟩ := reciprocal_error
  let C := 2*(1+M)
  let c := (2*C+A+1)/Real.log 2
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  filter_upwards [eventual_period_bound (C := c+1) (by positivity) hε,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_ge_atTop (1 : ℝ)]
      with L hperiod hlogL hL
  let k : ℕ := ⌈c*Real.log L⌉₊
  have hL0 : 0 < L := by linarith
  have hklo : c*Real.log L ≤ (k : ℝ) := Nat.le_ceil _
  have hkhi : (k : ℝ) < c*Real.log L+1 := Nat.ceil_lt_add_one (by positivity)
  have hkC : (k : ℝ) ≤ (c+1)*Real.log L := by nlinarith only [hkhi,hlogL]
  have hcost : (2*C+A)*Real.log L ≤ ((k+1 : ℕ) : ℝ)*Real.log 2 := by
    have hh := mul_le_mul_of_nonneg_right hklo hlog2.le
    have he : c*Real.log L*Real.log 2 = (2*C+A+1)*Real.log L := by
      dsimp only [c]
      field_simp
    rw [he] at hh
    push_cast
    nlinarith only [hh,hlogL,hlog2]
  refine ⟨k,?_⟩
  intro K hK hKup S hS v hv hv1 N q B l hl
  have hSK (p : ℕ) (hp : p ∈ S) : p ≤ K := (mem_Ioc.mp (mem_filter.mp (hS hp)).1).2
  have hprime (p : ℕ) (hp : p ∈ S) : p.Prime := (mem_filter.mp (hS hp)).2
  have hK0 : (1 : ℝ) < K := by exact_mod_cast (show 1 < K by omega)
  have hlogK : 0 < Real.log K := Real.log_pos hK0
  have hloglog : Real.log (Real.log (K : ℝ)) ≤ Real.log L :=
    Real.log_le_log hlogK (hKup.trans (Real.rpow_le_self_of_one_le hL (by norm_num)))
  let mass := ∑ p ∈ S, (2 : ℝ)/(p : ℝ)
  have hmass0 : 0 ≤ mass := sum_nonneg fun p hp => by positivity
  have hrecip : (∑ p ∈ S, (1 : ℝ)/(p : ℝ)) ≤ Real.log (Real.log (K : ℝ))+M := by
    apply (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)).trans
    have hh := (abs_le.mp (hmertens K hK)).2
    linarith only [hh]
  have hmass : mass ≤ C*Real.log L := by
    have he : mass = 2*(∑ p ∈ S, (1 : ℝ)/(p : ℝ)) := by
      simp only [mass,mul_sum]
      apply sum_congr rfl
      intro p hp
      ring
    rw [he]
    dsimp only [C]
    nlinarith only [hrecip,hloglog,mul_le_mul_of_nonneg_left hlogL hM.le]
  have hfactor := factorial_log_cost hL hmass0 hC.le hmass (k+1) hcost
  have hper := hperiod K k (by omega) hKup hkC
  have hexp1 : 1 ≤ Real.exp (ε*L) := by
    simpa using Real.exp_le_exp.mpr (show (0 : ℝ) ≤ ε*L by positivity)
  apply (actual_progression_error S hprime (by omega : 1 ≤ K) hSK hv hv1 N q B l k hl).trans
  apply mul_le_mul_of_nonneg_left _ (forced_bounds S hv hv1 l).1
  calc
    _ ≤ 2*((B : ℝ)/(l : ℝ))*L^(-A)+2*Real.exp (ε*L)+2 := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hfactor (by positivity))
        (mul_le_mul_of_nonneg_left hper (by norm_num))) le_rfl
    _ ≤ _ := by linarith only [hexp1]

end
end B33UniformSieveBudget

end

section

namespace B33AffineSquareError
open Finset Filter B33CopiedB22DiagonalInner B33CopiedB22TiltedSieveError
  B33CopiedB22Aux B33AffineSquare B33AffineProgression B33UniformSieveBudget B33PrimeMertens
open scoped Classical
noncomputable section
variable [hRHFact : Fact RiemannHypothesis]
include hRHFact

theorem square_errors (S : Finset ℕ) (Z D N q B k : ℕ) {R E : ℝ}
    (hR : 0 ≤ R) (hE : 0 ≤ E)
    (herr : ∀ l : ℕ, 0 < l →
      progressionError S (3/4) N q B l k ≤ 2*((B : ℝ)/(l : ℝ))*R+E) :
    (∑ d ∈ roughSquarefrees Z D, ∑ e ∈ roughSquarefrees Z D,
      |(ArithmeticFunction.moebius d : ℝ)*(ArithmeticFunction.moebius e : ℝ)| *
        progressionError S (3/4) N q B (d.lcm e) k) ≤
      2*(B : ℝ)*R*(logScale D)^3+E*(D : ℝ)^2 := by
  let T := roughSquarefrees Z D
  let F := fun d e : ℕ => 2*(B : ℝ)*R*((1 : ℝ)/(d.lcm e : ℝ))+E
  have hsub : T ⊆ Ioc 0 D := filter_subset _ _
  have hF (d e : ℕ) : 0 ≤ F d e := by dsimp only [F]; positivity
  have hpoint (d : ℕ) (hd : d ∈ T) (e : ℕ) (he : e ∈ T) :
      |(ArithmeticFunction.moebius d : ℝ)*(ArithmeticFunction.moebius e : ℝ)| *
        progressionError S (3/4) N q B (d.lcm e) k ≤ F d e := by
    have hdSq := (mem_filter.mp hd).2.1
    have heSq := (mem_filter.mp he).2.1
    have hμd : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hdSq
    have hμe : |(ArithmeticFunction.moebius e : ℝ)| = 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree heSq
    rw [abs_mul,hμd,hμe,one_mul,one_mul]
    have hh := herr (d.lcm e) (Nat.lcm_pos (mem_Ioc.mp (hsub hd)).1 (mem_Ioc.mp (hsub he)).1)
    exact hh.trans_eq (by dsimp only [F]; ring)
  have hin (d : ℕ) : (∑ e ∈ T, F d e) ≤ ∑ e ∈ Ioc 0 D, F d e :=
    sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hF d e)
  have hout : (∑ d ∈ T, ∑ e ∈ Ioc 0 D, F d e) ≤
      ∑ d ∈ Ioc 0 D, ∑ e ∈ Ioc 0 D, F d e :=
    sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => sum_nonneg fun e _ => hF d e)
  calc
    _ ≤ ∑ d ∈ T, ∑ e ∈ T, F d e := sum_le_sum fun d hd => sum_le_sum fun e he => hpoint d hd e he
    _ ≤ ∑ d ∈ T, ∑ e ∈ Ioc 0 D, F d e := sum_le_sum fun d hd => hin d
    _ ≤ ∑ d ∈ Ioc 0 D, ∑ e ∈ Ioc 0 D, F d e := hout
    _ = 2*(B : ℝ)*R*(∑ d ∈ Ioc 0 D, ∑ e ∈ Ioc 0 D, (1 : ℝ)/(d.lcm e : ℝ))+E*(D : ℝ)^2 := by
      simp only [F,sum_add_distrib,← mul_sum,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (reciprocal_lcm_double_sum D) (by positivity)) le_rfl

theorem eventual_square_errors (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∃ k : ℕ, ∀ K : ℕ,
      2 ≤ K → Real.log K ≤ L^(99/100 : ℝ) → ∀ S ⊆ upto K, ∀ Z D N q B : ℕ,
      (∑ d ∈ roughSquarefrees Z D, ∑ e ∈ roughSquarefrees Z D,
        |(ArithmeticFunction.moebius d : ℝ)*(ArithmeticFunction.moebius e : ℝ)| *
          progressionError S (3/4) N q B (d.lcm e) k) ≤
        2*(B : ℝ)*L^(-A)*(logScale D)^3+4*Real.exp (ε*L)*(D : ℝ)^2 := by
  filter_upwards [eventual_progression_error A ε hA hε,eventually_ge_atTop (1 : ℝ)] with L hL hL1
  obtain ⟨k,hk⟩ := hL
  refine ⟨k,?_⟩
  intro K hK hKup S hS Z D N q B
  apply square_errors S Z D N q B k (by positivity) (by positivity)
  intro l hl
  have hh := hk K hK hKup S hS (3/4) (by norm_num) (by norm_num) N q B l hl
  apply hh.trans
  have hforce := (forced_bounds S (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num) l).2
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hforce
      (show 0 ≤ 2*((B : ℝ)/(l : ℝ))*L^(-A)+4*Real.exp (ε*L) by positivity)

end
end B33AffineSquareError

end

section

namespace B33AffineRoughSquare
open Finset Filter B33AffineRoughKernel B33AffineSquareError B33PrimeMertens
  B33PrimeDensity B33AffineNormalizedKernel B33CopiedB22DiagonalInner
  B33CopiedB22RoughMoment B33CopiedB22TiltedMainBound B33CopiedB22Aux
open scoped Classical
noncomputable section
variable [hRHFact : Fact RiemannHypothesis]
include hRHFact

def cutoff (Z D b : ℕ) : ℝ :=
  ∑ d ∈ (roughSquarefrees Z D).filter (fun d => d ∣ b), (ArithmeticFunction.moebius d : ℝ)

def moment (Z K D N q B : ℕ) : ℝ :=
  ∑ b ∈ Ioc 0 B, B33AffineProgression.weight (band Z K) (3/4) N q b*(cutoff Z D b)^2

theorem rough_square_upper (α σ A ε : ℝ) (hα : 0 < α) (hσ : 0 < σ)
    (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ Z K D N q B : ℕ,
      1000 ≤ Z → Z ≤ K → K ≤ D → L^α ≤ Real.log Z →
      Real.log Z ≤ L → Real.log D ≤ L → Real.log K ≤ Real.log D/2 →
      Real.log K ≤ L^(99/100 : ℝ) →
      (∑ p ∈ (band Z K).filter (fun p => p ∣ N*q), (1 : ℝ)/(p : ℝ)) ≤ 1 →
      moment Z K D N q B ≤
        C*(B : ℝ)*L^(4*σ)*(Real.log (K : ℝ)/Real.log (Z : ℝ))^(-(1499/1000) : ℝ)+
        (2*(B : ℝ)*L^(-A)*(logScale D)^3+4*Real.exp (ε*L)*(D : ℝ)^2) := by
  obtain ⟨C₁,hC₁,hmain⟩ := tilted_lcm_main_bound hα hσ (by norm_num : (1/2 : ℝ) < 3/4)
    (by norm_num : (3/4 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 751/1000)
  obtain ⟨C₂,hC₂,hdensity⟩ := band_density_bound
  refine ⟨C₁*C₂,mul_pos hC₁ hC₂,?_⟩
  filter_upwards [hmain,eventual_square_errors A ε hA hε,eventually_gt_atTop (0 : ℝ)]
      with L hm herr hL0
  intro Z K D N q B hZ hZK hKD hZlo hZhi hDhi hKhalf hKup hbad
  let S := band Z K
  let T := roughSquarefrees Z D
  let r := Real.log (K : ℝ)/Real.log (Z : ℝ)
  let Q := ∑ d ∈ T, ∑ e ∈ T,
    (ArithmeticFunction.moebius d : ℝ)*(ArithmeticFunction.moebius e : ℝ)*
      supportWeight (fun p => kernel Z K N q p/(p : ℝ)) (d.lcm e).primeFactors
  have hZ2 : 2 ≤ Z := by omega
  have hK2 : 2 ≤ K := hZ2.trans hZK
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime := (mem_filter.mp hp).2
  have hSsub : S ⊆ B33PrimeMertens.upto K := by
    intro p hp
    obtain ⟨hpI,hprime⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hprime.pos,(mem_Ioc.mp hpI).2⟩,hprime⟩
  have hTr (d : ℕ) (hd : d ∈ T) : Squarefree d := (mem_filter.mp hd).2.1
  have hkb := kernel_bounds (K := K) hZ N q
  have hQ : Q ≤ C₁*L^(4*σ)*r^(-(249/1000) : ℝ) := by
    have hh := hm Z K D hZ2 hZK hKD hZlo hZhi hDhi hKhalf
      (kernel Z K N q) hkb.1 hkb.2
    simpa only [show (751/1000 : ℝ)-1 = -(249/1000) by norm_num] using hh
  have hZlog : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hKlog : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hr0 : 0 < r := div_pos hKlog hZlog
  have hden : density S N q ≤ C₂*r^(-(5/4) : ℝ) := by
    have he : density S N q = ∏ p ∈ S, B33PrimeDensity.localDensity (5/4) (N*q) p := by
      unfold density
      apply prod_congr rfl
      intro p hp
      rw [B33ActualAffineWeight.factor_mean (hS p hp)]
      dsimp only [B33PrimeDensity.localDensity]
      split_ifs <;> ring
    rw [he]
    exact hdensity Z K (N*q) hZ2 hZK (5/4) (by norm_num) (by norm_num) hbad
  have hden0 : 0 ≤ density S N q := by
    unfold density
    apply prod_nonneg
    intro p hp
    exact (mean_pos (hS p hp) N q).le
  have hmainpay : ((B : ℝ)*density S N q)*Q ≤
      (C₁*C₂)*(B : ℝ)*L^(4*σ)*r^(-(1499/1000) : ℝ) := by
    calc
      _ ≤ ((B : ℝ)*density S N q)*(C₁*L^(4*σ)*r^(-(249/1000) : ℝ)) :=
        mul_le_mul_of_nonneg_left hQ (mul_nonneg (Nat.cast_nonneg B) hden0)
      _ ≤ ((B : ℝ)*(C₂*r^(-(5/4) : ℝ)))*(C₁*L^(4*σ)*r^(-(249/1000) : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg B)) (by positivity)
      _ = _ := by
        rw [show (-(1499/1000) : ℝ) = -(5/4)+(-(249/1000)) by norm_num,Real.rpow_add hr0]
        ring
  obtain ⟨k,hk⟩ := herr
  have herrors := hk K hK2 hKup S hSsub Z D N q B
  have hraw := affine_square_normalized S T hS N q B k
    (fun d => (ArithmeticFunction.moebius d : ℝ)) hTr
  have hprod (l : ℕ) : (∏ p ∈ l.primeFactors, normalized S N q p/(p : ℝ)) =
      supportWeight (fun p => kernel Z K N q p/(p : ℝ)) l.primeFactors := prime_product_eq Z K N q l
  simp_rw [hprod] at hraw
  have hdiff : |moment Z K D N q B-((B : ℝ)*density S N q)*Q| ≤
      2*(B : ℝ)*L^(-A)*(logScale D)^3+4*Real.exp (ε*L)*(D : ℝ)^2 := hraw.trans herrors
  have hh := (abs_le.mp hdiff).2
  exact (by linarith only [hh] : moment Z K D N q B ≤
    ((B : ℝ)*density S N q)*Q+
      (2*(B : ℝ)*L^(-A)*(logScale D)^3+4*Real.exp (ε*L)*(D : ℝ)^2)).trans
        (by linarith only [hmainpay])

end
end B33AffineRoughSquare

end

section

open Finset ArithmeticFunction
open scoped Classical

namespace B33SmoothRoughSplit

noncomputable section

theorem smooth_rough_factorization (Z : ℕ) {a : ℕ} (ha : 0 < a) :
    ∃ f y : ℕ, 0 < f ∧ 0 < y ∧ a=f*y ∧
      (∀ p ∈ f.primeFactors, p ≤ Z) ∧ (∀ p ∈ y.primeFactors, Z < p) := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases h : a=1
    · subst a
      exact ⟨1,1,by decide,by decide,by decide,by simp,by simp⟩
    · obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd h
      obtain ⟨m,hm⟩ := hpa
      have hm₀ : 0 < m := by
        by_contra! h
        simp [Nat.eq_zero_of_le_zero h] at hm
        omega
      have hml : m<a := by
        rw [hm]
        exact (one_mul m).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp.one_lt hm₀)
      obtain ⟨f,y,hf,hy,hfy,hSmall,hLarge⟩ := ih m hml hm₀
      by_cases hpZ : p ≤ Z
      · refine ⟨p*f,y,Nat.mul_pos hp.pos hf,hy,by rw [hm,hfy,mul_assoc],?_ ,hLarge⟩
        intro r hr
        rw [Nat.primeFactors_mul hp.ne_zero hf.ne',hp.primeFactors] at hr
        exact (mem_union.mp hr).elim (fun hr => mem_singleton.mp hr ▸ hpZ) (hSmall r)
      · refine ⟨f,p*y,hf,Nat.mul_pos hp.pos hy,by rw [hm,hfy,mul_left_comm],hSmall,?_⟩
        intro r hr
        rw [Nat.primeFactors_mul hp.ne_zero hy.ne',hp.primeFactors] at hr
        exact (mem_union.mp hr).elim (fun hr => mem_singleton.mp hr ▸ (not_le.mp hpZ)) (hLarge r)

theorem smooth_rough_components_coprime {Z f y : ℕ} (hf : 0 < f) (hy : 0 < y)
    (hF : ∀ p ∈ f.primeFactors, p ≤ Z) (hY : ∀ p ∈ y.primeFactors, Z < p) :
    f.Coprime y := by
  by_contra h
  obtain ⟨p,hp,hpD⟩ := Nat.exists_prime_and_dvd (show f.gcd y ≠ 1 from h)
  have hfp := hF p (Nat.mem_primeFactors.mpr ⟨hp,hpD.trans (Nat.gcd_dvd_left _ _),hf.ne'⟩)
  have hyp := hY p (Nat.mem_primeFactors.mpr ⟨hp,hpD.trans (Nat.gcd_dvd_right _ _),hy.ne'⟩)
  exact hyp.not_ge hfp

end
end B33SmoothRoughSplit

namespace B33SmoothRoughSplit
open B33AffineRoughSquare B33CopiedB22DiagonalInner
noncomputable section

theorem trunc_eq_divisors {n : ℕ} (hn : 0 < n) (U : ℕ) :
    B33TrueShift.trunc U (n : ℤ) =
      ∑ d ∈ n.divisors.filter (fun d => d ≤ U), (ArithmeticFunction.moebius d : ℝ) := by
  have hset : (Ioc 0 U).filter (fun d => d ∣ n) = n.divisors.filter (fun d => d ≤ U) := by
    ext d
    constructor
    · intro hd
      obtain ⟨hdI,hdiv⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv,hn.ne'⟩,(mem_Ioc.mp hdI).2⟩
    · intro hd
      obtain ⟨hdn,hdU⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hdn,hdU⟩,Nat.dvd_of_mem_divisors hdn⟩
  simp only [B33TrueShift.trunc,Int.natCast_dvd_natCast,← sum_filter]
  rw [hset]

theorem cutoff_of_rough {Z n : ℕ} (hn : 0 < n)
    (hr : ∀ p ∈ n.primeFactors, Z < p) (D : ℕ) :
    B33TrueShift.trunc D (n : ℤ) = cutoff Z D n := by
  have hset : (roughSquarefrees Z D).filter (fun d => d ∣ n) =
      (n.divisors.filter (fun d => d ≤ D)).filter Squarefree := by
    ext d
    constructor
    · intro hd
      obtain ⟨hdR,hdn⟩ := mem_filter.mp hd
      obtain ⟨hdI,hdSq,_⟩ := mem_filter.mp hdR
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdn,hn.ne'⟩,(mem_Ioc.mp hdI).2⟩,hdSq⟩
    · intro hd
      obtain ⟨hdB,hdSq⟩ := mem_filter.mp hd
      obtain ⟨hdn,hdD⟩ := mem_filter.mp hdB
      have hdiv := Nat.dvd_of_mem_divisors hdn
      have hsub := Nat.primeFactors_mono hdiv hn.ne'
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hdn,hdD⟩,
        hdSq,fun p hp => hr p (hsub hp)⟩,hdiv⟩
  rw [trunc_eq_divisors hn]
  unfold cutoff
  rw [hset]
  simp only [sum_filter]
  apply sum_congr rfl
  intro d hd
  by_cases hs : Squarefree d
  · simp only [hs,ite_true]
  · simp [hs,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

theorem trunc_coprime_rough_mul {Z s n : ℕ} (hs : 0 < s) (hn : 0 < n)
    (hcop : s.Coprime n) (hr : ∀ p ∈ n.primeFactors, Z < p) (U : ℕ) :
    B33TrueShift.trunc U ((s*n : ℕ) : ℤ) =
      ∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℝ)*cutoff Z (U/d) n := by
  rw [B33ShortFactorSplit.trunc_mul hs hn]
  apply sum_congr rfl
  intro b hb
  have hb0 := Nat.pos_of_mem_divisors hb
  have hinner : (∑ d ∈ n.divisors,
      if d.Coprime s ∧ b*d ≤ U then (ArithmeticFunction.moebius d : ℝ) else 0) =
        B33TrueShift.trunc (U/b) (n : ℤ) := by
    rw [trunc_eq_divisors hn,sum_filter]
    apply sum_congr rfl
    intro d hd
    have hcd : d.Coprime s := hcop.symm.of_dvd_left (Nat.dvd_of_mem_divisors hd)
    have hle : b*d ≤ U ↔ d ≤ U/b := by rw [Nat.le_div_iff_mul_le hb0,mul_comm]
    by_cases hbound : b*d ≤ U
    · rw [if_pos ⟨hcd,hbound⟩,if_pos (hle.mp hbound)]
    · rw [if_neg (fun h => hbound h.2),if_neg (fun h => hbound (hle.mpr h))]
  rw [hinner,cutoff_of_rough hn hr]

theorem trunc_square_split {Z s n : ℕ} (hs : 0 < s) (hn : 0 < n)
    (hcop : s.Coprime n) (hr : ∀ p ∈ n.primeFactors, Z < p) (U : ℕ) :
    (B33TrueShift.trunc U ((s*n : ℕ) : ℤ))^2 ≤
      (s.divisors.card : ℝ)*(∑ d ∈ s.divisors, (cutoff Z (U/d) n)^2) := by
  rw [trunc_coprime_rough_mul hs hn hcop hr]
  have hmu (d : ℕ) : (ArithmeticFunction.moebius d : ℝ)^2 ≤ 1 := by
    have ha : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hc : (∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℝ)*cutoff Z (U/d) n)^2 ≤
      (∑ d ∈ s.divisors, (cutoff Z (U/d) n)^2)*(∑ _d ∈ s.divisors, (1 : ℝ)) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul s.divisors
    · intro d hd
      exact sq_nonneg _
    · intro d hd
      norm_num
    · intro d hd
      rw [mul_pow,mul_one]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hmu d) (sq_nonneg (cutoff Z (U/d) n))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hc
  exact hc.trans_eq (mul_comm _ _)

end
end B33SmoothRoughSplit

end

section

namespace B33AffineSmoothSource
open Finset B33PrimeMertens B33ActualAffineWeight B33AffineProgression
  B33AffineRoughSquare B33SmoothRoughSplit
open scoped Classical
noncomputable section

def smoothSet (Z S : ℕ) : Finset ℕ :=
  (Ioc 0 S).filter (fun s => ∀ p ∈ s.primeFactors, p ≤ Z)

def roughSet (Z X : ℕ) : Finset ℕ :=
  (Ioc 0 X).filter (fun n => ∀ p ∈ n.primeFactors, Z < p)

def goodSet (Z S B : ℕ) : Finset ℕ :=
  (Ioc 0 B).filter (fun b => ∃ s ∈ smoothSet Z S, ∃ n ∈ roughSet Z (B/s), b=s*n)

theorem positive_factor_cover (A F : Finset ℕ) (R : ℕ → Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ b, 0 ≤ f b) (hrep : ∀ b ∈ A, ∃ s ∈ F, ∃ n ∈ R s, b=s*n) :
    (∑ b ∈ A, f b) ≤ ∑ s ∈ F, ∑ n ∈ R s, f (s*n) := by
  let z (b : ℕ) : Σ _ : ℕ, ℕ :=
    if hb : b ∈ A then ⟨(hrep b hb).choose,((hrep b hb).choose_spec.2).choose⟩ else ⟨0,0⟩
  let T := F.sigma R
  have hz (b : ℕ) (hb : b ∈ A) : z b ∈ T ∧ b=(z b).1*(z b).2 := by
    dsimp only [z]
    rw [dite_eq_left hb]
    have h := (hrep b hb).choose_spec
    exact ⟨mem_sigma.mpr ⟨h.1,h.2.choose_spec.1⟩,h.2.choose_spec.2⟩
  have hinj : Set.InjOn z A := by
    intro a ha b hb heq
    rw [(hz a ha).2,(hz b hb).2,heq]
  have him : A.image z ⊆ T := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact (hz b hb).1
  calc
    _ = ∑ b ∈ A, f ((z b).1*(z b).2) := sum_congr rfl fun b hb => congrArg f (hz b hb).2
    _ = ∑ x ∈ A.image z, f (x.1*x.2) := by rw [sum_image hinj]
    _ ≤ ∑ x ∈ T, f (x.1*x.2) := sum_le_sum_of_subset_of_nonneg him (fun x _ _ => hf _)
    _ = _ := sum_sigma F R _

theorem factor_smooth_rescale {p s : ℕ} (hp : p.Prime) (hps : ¬p ∣ s)
    (v : ℝ) (N q : ℕ) (x : ZMod p) :
    factor v N q p ((s : ZMod p)*x) = factor v N (q*s) p x := by
  letI : Fact p.Prime := ⟨hp⟩
  have hs0 : (s : ZMod p) ≠ 0 := fun h => hps ((ZMod.natCast_eq_zero_iff s p).mp h)
  have hz : (s : ZMod p)*x=0 ↔ x=0 := by rw [mul_eq_zero]; simp only [hs0,false_or]
  have hbad : p ∣ N*(q*s) ↔ p ∣ N*q := by rw [← mul_assoc,hp.dvd_mul]; simp only [hps,or_false]
  simp only [factor,hz,hbad,Nat.cast_mul,mul_assoc]

theorem weight_smooth_rescale {Z s : ℕ} (hs : 0 < s)
    (hsmall : ∀ p ∈ s.primeFactors, p ≤ Z) (K : ℕ) (v : ℝ) (N q n : ℕ) :
    weight (band Z K) v N q (s*n) = weight (band Z K) v N (q*s) n := by
  unfold weight
  apply prod_congr rfl
  intro p hp
  obtain ⟨hpI,hprime⟩ := mem_filter.mp hp
  have hps : ¬p ∣ s := by
    intro hdiv
    exact (mem_Ioc.mp hpI).1.not_ge
      (hsmall p ((Nat.mem_primeFactors_of_ne_zero hs.ne').mpr ⟨hprime,hdiv⟩))
  rw [Nat.cast_mul]
  exact factor_smooth_rescale hprime hps v N q _

theorem good_square_moment (Z K S U N q B : ℕ) :
    (∑ b ∈ goodSet Z S B, weight (band Z K) (3/4) N q b*
      (B33TrueShift.trunc U (b : ℤ))^2) ≤
      ∑ s ∈ smoothSet Z S, (s.divisors.card : ℝ)*
        (∑ d ∈ s.divisors, moment Z K (U/d) N (q*s) (B/s)) := by
  let W := fun q' b => weight (band Z K) (3/4) N q' b
  let f := fun b => W q b*(B33TrueShift.trunc U (b : ℤ))^2
  have hw (q' b : ℕ) : 0 ≤ W q' b :=
    prod_nonneg fun p hp => (factor_bounds (by norm_num : (0 : ℝ) ≤ 3/4)
      (by norm_num) N q' p _).1
  have hf (b : ℕ) : 0 ≤ f b := mul_nonneg (hw q b) (sq_nonneg _)
  have hrep (b : ℕ) (hb : b ∈ goodSet Z S B) :
      ∃ s ∈ smoothSet Z S, ∃ n ∈ roughSet Z (B/s), b=s*n := (mem_filter.mp hb).2
  apply (positive_factor_cover (goodSet Z S B) (smoothSet Z S)
    (fun s => roughSet Z (B/s)) f hf hrep).trans
  apply sum_le_sum
  intro s hs
  obtain ⟨hsI,hsmall⟩ := mem_filter.mp hs
  have hs0 := (mem_Ioc.mp hsI).1
  have hpoint (n : ℕ) (hn : n ∈ roughSet Z (B/s)) :
      f (s*n) ≤ (s.divisors.card : ℝ)*
        (∑ d ∈ s.divisors, W (q*s) n*(cutoff Z (U/d) n)^2) := by
    obtain ⟨hnI,hrough⟩ := mem_filter.mp hn
    have hn0 := (mem_Ioc.mp hnI).1
    have hcop := smooth_rough_components_coprime hs0 hn0 hsmall hrough
    have hsq := trunc_square_split hs0 hn0 hcop hrough U
    have he : f (s*n) = W (q*s) n*(B33TrueShift.trunc U ((s*n : ℕ) : ℤ))^2 := by
      dsimp only [f,W]
      rw [weight_smooth_rescale hs0 hsmall]
    rw [he]
    apply (mul_le_mul_of_nonneg_left hsq (hw (q*s) n)).trans_eq
    rw [← mul_sum]
    ring
  calc
    _ ≤ ∑ n ∈ roughSet Z (B/s), (s.divisors.card : ℝ)*
        (∑ d ∈ s.divisors, W (q*s) n*(cutoff Z (U/d) n)^2) := sum_le_sum hpoint
    _ = (s.divisors.card : ℝ)*
        (∑ d ∈ s.divisors, ∑ n ∈ roughSet Z (B/s), W (q*s) n*(cutoff Z (U/d) n)^2) := by
      rw [← mul_sum,sum_comm]
    _ ≤ (s.divisors.card : ℝ)*
        (∑ d ∈ s.divisors, ∑ n ∈ Ioc 0 (B/s), W (q*s) n*(cutoff Z (U/d) n)^2) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro d hd
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ =>
        mul_nonneg (hw (q*s) n) (sq_nonneg _))
    _ = _ := rfl

end
end B33AffineSmoothSource

end

section

namespace B33SmoothTailScale
open Filter B33SmoothRankin
noncomputable section

theorem eventual_exponent (α δ A : ℝ) (hα : 0 < α) (hδ : 2*α < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ u v : ℝ, L^δ ≤ u → 2 ≤ v → v ≤ 2*L^α →
      -u/v+4*Real.exp 1*(1+v) ≤ -A*Real.log L := by
  let η := δ-α
  have hη : 0 < η := by dsimp only [η]; linarith
  have hgap : 0 < η-α := by dsimp only [η]; linarith
  have hconst := (tendsto_rpow_atTop hη).eventually_ge_atTop (32*Real.exp 1)
  have hpower := (tendsto_rpow_atTop hgap).eventually_ge_atTop (64*Real.exp 1)
  have hlog := ((isLittleO_log_rpow_atTop hη).const_mul_left A).bound
    (by norm_num : (0 : ℝ) < 1/16)
  filter_upwards [hconst,hpower,hlog,eventually_ge_atTop (1 : ℝ)] with L hc hp hl hL
  intro u v hu hv hvup
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hv0 : 0 < v := by linarith
  have hlog' : A*Real.log L ≤ (1/16 : ℝ)*L^η :=
    (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hL0 _)] using hl)
  have hpoly : 64*Real.exp 1*L^α ≤ L^η := by
    have hh := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hL0.le α)
    rw [← Real.rpow_add hL0,show (η-α)+α=η by ring] at hh
    exact hh
  have hratio : L^η/2 ≤ u/v := by
    apply (le_div_iff₀ hv0).mpr
    calc
      _ ≤ (L^η/2)*(2*L^α) := mul_le_mul_of_nonneg_left hvup (by positivity)
      _ = L^δ := by
        calc
          _ = L^η*L^α := by ring
          _ = L^δ := by rw [← Real.rpow_add hL0]; dsimp only [η]; congr 1; ring
      _ ≤ u := hu
  have hpositive : 4*Real.exp 1*(1+v) ≤ L^η/4 := by
    nlinarith only [hc,hpoly,mul_le_mul_of_nonneg_left hvup (show 0 ≤ 4*Real.exp 1 by positivity)]
  rw [neg_div]
  nlinarith only [hratio,hpositive,hlog',Real.rpow_nonneg hL0.le η]

theorem actual_smooth_tail_log_saving (α δ A : ℝ) (hα : 0 < α) (hδ : 2*α < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ S Z B : ℕ, 0 < S →
      L^δ ≤ Real.log S → 2 ≤ Real.log Z → Real.log Z ≤ 2*L^α →
      smoothTail S B Z ≤ L^(-A) := by
  filter_upwards [eventual_exponent α δ A hα hδ,eventually_ge_atTop (1 : ℝ)] with L hb hL
  intro S Z B hS hSlo hZlo hZhi
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  calc
    _ ≤ Real.exp (-Real.log S/Real.log Z+4*Real.exp 1*(1+Real.log Z)) :=
      smooth_tail_bound S B Z hS hZlo
    _ ≤ Real.exp (-A*Real.log L) := Real.exp_le_exp.mpr (hb (Real.log S) (Real.log Z) hSlo hZlo hZhi)
    _ = _ := by rw [Real.rpow_def_of_pos hL0]; congr 1; ring

end
end B33SmoothTailScale

end

section

namespace B33LargeSmoothBad
open Finset B33AffineSmoothSource B33SmoothRoughSplit B33SmoothRankin
  B33ActualAffineWeight B33AffineProgression B33PrimeMertens
open scoped Classical
noncomputable section

def badSet (Z S B : ℕ) : Finset ℕ := (Ioc 0 B).filter (fun b => b ∉ goodSet Z S B)

theorem smooth_mem_factored {Z s : ℕ} (hs : 0 < s)
    (hsmall : ∀ p ∈ s.primeFactors, p ≤ Z) : s ∈ Nat.factoredNumbers (generatorPrimes Z) := by
  refine ⟨hs.ne',?_⟩
  intro p hp
  have hp' : p ∈ s.primeFactors := by simpa using hp
  have hprime := Nat.prime_of_mem_primeFactors hp'
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.two_le,hsmall p hp'⟩,hprime⟩

theorem bad_card_bound (Z S B : ℕ) : (badSet Z S B).card ≤
    (B : ℝ)*smoothTail S B Z := by
  let F := (Ioc S B).filter (fun s => s ∈ Nat.factoredNumbers (generatorPrimes Z))
  have hrep (b : ℕ) (hb : b ∈ badSet Z S B) :
      ∃ s ∈ F, ∃ n ∈ Ioc 0 (B/s), b=s*n := by
    obtain ⟨hbI,hbBad⟩ := mem_filter.mp hb
    obtain ⟨hb0,hbB⟩ := mem_Ioc.mp hbI
    obtain ⟨s,n,hs,hn,hprod,hsmall,hrough⟩ := smooth_rough_factorization Z hb0
    have hnB : n ≤ B/s := (Nat.le_div_iff_mul_le hs).mpr (by rw [mul_comm,← hprod]; exact hbB)
    have hsB : s ≤ B := by nlinarith only [hprod,hs,hn,hbB]
    have hsS : S < s := by
      by_contra! h
      apply hbBad
      exact mem_filter.mpr ⟨hbI,s,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hs,h⟩,hsmall⟩,
        n,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn,hnB⟩,hrough⟩,hprod⟩
    exact ⟨s,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hsS,hsB⟩,smooth_mem_factored hs hsmall⟩,
      n,mem_Ioc.mpr ⟨hn,hnB⟩,hprod⟩
  calc
    ((badSet Z S B).card : ℝ) = ∑ _b ∈ badSet Z S B, (1 : ℝ) := by simp
    _ ≤ ∑ s ∈ F, ∑ _n ∈ Ioc 0 (B/s), (1 : ℝ) :=
      positive_factor_cover (badSet Z S B) F (fun s => Ioc 0 (B/s)) (fun _ => (1 : ℝ))
        (fun _ => by norm_num) hrep
    _ = ∑ s ∈ F, ((B/s : ℕ) : ℝ) := by simp
    _ ≤ ∑ s ∈ F, (B : ℝ)/(s : ℝ) := sum_le_sum fun s hs => Nat.cast_div_le
    _ = (B : ℝ)*smoothTail S B Z := by
      simp only [smoothTail,mul_sum]
      apply sum_congr rfl
      intro s hs
      ring

theorem bad_square_moment (Z S B : ℕ) (f : ℕ → ℝ)
    (hf : ∀ b ∈ badSet Z S B, 0 ≤ f b)
    (hbound : ∀ b ∈ badSet Z S B, f b ≤ (b.divisors.card : ℝ)^2) :
    (∑ b ∈ badSet Z S B, f b)^2 ≤
      (B : ℝ)^2*smoothTail S B Z*(harmonic B : ℝ)^15 := by
  let A := badSet Z S B
  have hsub : A ⊆ Ioc 0 B := filter_subset _ _
  have hCS : (∑ b ∈ A, (b.divisors.card : ℝ)^2)^2 ≤
      (∑ b ∈ A, (b.divisors.card : ℝ)^4)*(∑ _b ∈ A, (1 : ℝ)) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul A
    · intro b hb
      positivity
    · intro b hb
      norm_num
    · intro b hb
      rw [← pow_mul]
      norm_num
  have hfourth : (∑ b ∈ A, (b.divisors.card : ℝ)^4) ≤
      (B : ℝ)*(harmonic B : ℝ)^15 :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (B33DivisorMoment.sum_divisor_fourth_power_le B)
  have hharm : 0 ≤ (harmonic B : ℝ) := B33DivisorMoment.real_harmonic_nonneg B
  calc
    _ ≤ (∑ b ∈ A, (b.divisors.card : ℝ)^2)^2 :=
      pow_le_pow_left₀ (sum_nonneg hf) (sum_le_sum hbound) 2
    _ ≤ (∑ b ∈ A, (b.divisors.card : ℝ)^4)*(∑ _b ∈ A, (1 : ℝ)) := hCS
    _ = (∑ b ∈ A, (b.divisors.card : ℝ)^4)*(A.card : ℝ) := by simp
    _ ≤ ((B : ℝ)*(harmonic B : ℝ)^15)*((B : ℝ)*smoothTail S B Z) :=
      mul_le_mul hfourth (bad_card_bound Z S B) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

theorem actual_bad_weighted_square (Z K S U N q B : ℕ) :
    (∑ b ∈ badSet Z S B, weight (band Z K) (3/4) N q b*
      (B33TrueShift.trunc U (b : ℤ))^2)^2 ≤
      (B : ℝ)^2*smoothTail S B Z*(harmonic B : ℝ)^15 := by
  apply bad_square_moment Z S B
  · intro b hb
    apply mul_nonneg _ (sq_nonneg _)
    exact prod_nonneg fun p hp => (factor_bounds (by norm_num : (0 : ℝ) ≤ 3/4)
      (by norm_num) N q p _).1
  · intro b hb
    have hb0 := (mem_Ioc.mp (mem_filter.mp hb).1).1
    have ht := B33ShiftEnergy.trunc_bound (U := U) (show b ∣ b from dvd_rfl) hb0
    have hsq : (B33TrueShift.trunc U (b : ℤ))^2 ≤ (b.divisors.card : ℝ)^2 := by
      simpa only [sq_abs,B33ShiftEnergy.tau] using pow_le_pow_left₀ (abs_nonneg _) ht 2
    have hw : weight (band Z K) (3/4) N q b ≤ 1 :=
      prod_le_one₀ (fun p hp => (factor_bounds (by norm_num : (0 : ℝ) ≤ 3/4)
        (by norm_num) N q p _).1) (fun p hp => (factor_bounds (by norm_num : (0 : ℝ) ≤ 3/4)
          (by norm_num) N q p _).2)
    exact (mul_le_of_le_one_left (sq_nonneg _) hw).trans hsq

end
end B33LargeSmoothBad

end

section

namespace B33AffineFirstMoment
open Finset B33PrimeMertens B33ActualAffineWeight B33AffineProgression B33InverseTiltExpansion
open scoped Classical
noncomputable section

def shiftedRough (N q U b : ℕ) : Prop :=
  q*b < N ∧ ∀ p : ℕ, p.Prime → p ≤ U → ¬p ∣ N-q*b

def firstMoment (N q U B : ℕ) : ℝ :=
  ∑ b ∈ (Ioc 0 B).filter (shiftedRough N q U), |B33TrueShift.trunc U (b : ℤ)|

theorem weight_nonneg {v : ℝ} (hv : 0 ≤ v) (S : Finset ℕ) (N q b : ℕ) :
    0 ≤ weight S v N q b := by
  apply prod_nonneg
  intro p hp
  unfold factor
  split_ifs <;> positivity

theorem rough_weight_one {Z K N q U b : ℕ} (hKU : K ≤ U) (hb : shiftedRough N q U b) :
    weight (band Z K) 1 N q b = 1 := by
  apply prod_eq_one
  intro p hp
  obtain ⟨hpI,hprime⟩ := mem_filter.mp hp
  have hpU : p ≤ U := (mem_Ioc.mp hpI).2.trans hKU
  have hn : ((N-q*b : ℕ) : ZMod p) ≠ 0 :=
    fun h => hb.2 p hprime hpU ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hz : (N : ZMod p)-(q : ZMod p)*(b : ZMod p) ≠ 0 := by
    simpa only [Nat.cast_sub hb.1.le,Nat.cast_mul] using hn
  simp only [factor,ite_self,one_mul,if_neg hz]

theorem first_le_mask {Z K N q U B : ℕ} (hKU : K ≤ U) :
    firstMoment N q U B ≤
      ∑ b ∈ Ioc 0 B, |B33TrueShift.trunc U (b : ℤ)| * weight (band Z K) 1 N q b := by
  unfold firstMoment
  rw [sum_filter]
  apply sum_le_sum
  intro b hb
  by_cases hrough : shiftedRough N q U b
  · rw [if_pos hrough,rough_weight_one hKU hrough,mul_one]
  · rw [if_neg hrough]
    exact mul_nonneg (abs_nonneg _) (weight_nonneg (by norm_num) _ _ _ _)

theorem inverse_weight_identity (S : Finset ℕ) (N q b : ℕ) :
    weight S (3/4) N q b*weight S (4/3) N q b = (weight S 1 N q b)^2 := by
  rw [weight_factorization S (3/4),weight_factorization S (4/3)]
  calc
    _ = (((3/4 : ℝ)*(4/3 : ℝ))^(omega S b))*(weight S 1 N q b)^2 := by
      rw [mul_pow]
      ring
    _ = _ := by norm_num

theorem actual_first_cauchy (Z K N q U B : ℕ) (hKU : K ≤ U) :
    (firstMoment N q U B)^2 ≤
      (∑ b ∈ Ioc 0 B, weight (band Z K) (3/4) N q b*(B33TrueShift.trunc U (b : ℤ))^2)*
        (∑ b ∈ Ioc 0 B, weight (band Z K) (4/3) N q b) := by
  have hnonneg : 0 ≤ firstMoment N q U B := sum_nonneg fun b hb => abs_nonneg _
  apply (pow_le_pow_left₀ hnonneg (first_le_mask (Z := Z) (K := K) hKU) 2).trans
  have hc : (∑ b ∈ Ioc 0 B, |B33TrueShift.trunc U (b : ℤ)| * weight (band Z K) 1 N q b)^2 ≤
      (∑ b ∈ Ioc 0 B, (B33TrueShift.trunc U (b : ℤ))^2*weight (band Z K) (3/4) N q b)*
        (∑ b ∈ Ioc 0 B, weight (band Z K) (4/3) N q b) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul (Ioc 0 B)
    · intro b hb
      exact mul_nonneg (sq_nonneg _) (weight_nonneg (by norm_num) _ _ _ _)
    · intro b hb
      exact weight_nonneg (by norm_num) _ _ _ _
    · intro b hb
      rw [mul_pow,sq_abs,mul_assoc,inverse_weight_identity]
  apply hc.trans_eq
  congr 1
  apply sum_congr rfl
  intro b hb
  ring

end
end B33AffineFirstMoment

end

section

namespace B33SmoothMomentAggregation
open Finset B33AffineSmoothSource B33AffineProgression B33PrimeMertens B33AffineRoughSquare
open scoped Classical
noncomputable section

theorem small_smooth_harmonic (Z S : ℕ) :
    (∑ s ∈ smoothSet Z S, (s.divisors.card : ℝ)^2/(s : ℝ)) ≤ (harmonic S : ℝ)^16 := by
  have hsub : smoothSet Z S ⊆ Ioc 0 S := filter_subset _ _
  have hpoint (s : ℕ) (hs : s ∈ smoothSet Z S) :
      (s.divisors.card : ℝ)^2/(s : ℝ) ≤ (s.divisors.card : ℝ)^4/(s : ℝ) := by
    have hs0 := (mem_Ioc.mp (hsub hs)).1
    have hτ : (1 : ℝ) ≤ s.divisors.card := by
      have hh : 0 < s.divisors.card := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd s,hs0.ne'⟩⟩
      exact_mod_cast hh
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hτ (by norm_num : 2 ≤ 4)) (Nat.cast_nonneg s)
  exact ((sum_le_sum hpoint).trans
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))).trans
      (B33SharedZero.harmonic_divisor_fourth S)

theorem small_smooth_count (Z S : ℕ) :
    (∑ s ∈ smoothSet Z S, (s.divisors.card : ℝ)^2) ≤ (S : ℝ)^3 := by
  have hsub : smoothSet Z S ⊆ Ioc 0 S := filter_subset _ _
  have hcount : (smoothSet Z S).card ≤ S := (card_le_card hsub).trans_eq (by simp)
  have hpoint (s : ℕ) (hs : s ∈ smoothSet Z S) : (s.divisors.card : ℝ) ≤ S := by
    have hdiv : s.divisors ⊆ Ioc 0 S := by
      intro d hd
      exact mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd,
        (Nat.le_of_dvd (mem_Ioc.mp (hsub hs)).1 (Nat.dvd_of_mem_divisors hd)).trans (mem_Ioc.mp (hsub hs)).2⟩
    exact_mod_cast (card_le_card hdiv).trans_eq (by simp : (Ioc 0 S).card = S)
  calc
    _ ≤ ∑ _s ∈ smoothSet Z S, (S : ℝ)^2 :=
      sum_le_sum fun s hs => pow_le_pow_left₀ (Nat.cast_nonneg _) (hpoint s hs) 2
    _ = ((smoothSet Z S).card : ℝ)*(S : ℝ)^2 := by simp
    _ ≤ (S : ℝ)*(S : ℝ)^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (sq_nonneg _)
    _ = _ := by ring

theorem aggregate_good_moments (Z K S U N q B : ℕ) {T E : ℝ}
    (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hmom : ∀ s ∈ smoothSet Z S, ∀ d ∈ s.divisors,
      moment Z K (U/d) N (q*s) (B/s) ≤ ((B : ℝ)/(s : ℝ))*T+E) :
    (∑ b ∈ goodSet Z S B, weight (band Z K) (3/4) N q b*
      (B33TrueShift.trunc U (b : ℤ))^2) ≤
        (B : ℝ)*T*(harmonic S : ℝ)^16+E*(S : ℝ)^3 := by
  apply (good_square_moment Z K S U N q B).trans
  calc
    _ ≤ ∑ s ∈ smoothSet Z S, (s.divisors.card : ℝ)*
        (∑ _d ∈ s.divisors, (((B : ℝ)/(s : ℝ))*T+E)) := by
      apply sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact sum_le_sum fun d hd => hmom s hs d hd
    _ = (B : ℝ)*T*(∑ s ∈ smoothSet Z S, (s.divisors.card : ℝ)^2/(s : ℝ))+
        E*(∑ s ∈ smoothSet Z S, (s.divisors.card : ℝ)^2) := by
      simp only [sum_const,nsmul_eq_mul,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro s hs
      ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (small_smooth_harmonic Z S) (by positivity))
      (mul_le_mul_of_nonneg_left (small_smooth_count Z S) hE)

end
end B33SmoothMomentAggregation

end

section

namespace B33ExponentialBudget
open Filter
noncomputable section

theorem eventual_exp_error (C A γ β : ℝ) (hC : 0 < C) (hgap : γ < β) :
    ∀ᶠ L : ℝ in atTop, C*Real.exp (γ*L) ≤ Real.exp (β*L)*L^(-A) := by
  have hg : 0 < β-γ := sub_pos.mpr hgap
  have hlog := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).const_mul_left A).bound
    (half_pos hg)
  filter_upwards [hlog,eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2*Real.log C/(β-γ))] with L hl hL hc
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hlog' : A*Real.log L ≤ ((β-γ)/2)*L :=
    (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs,Real.rpow_one,abs_of_pos hL0] using hl)
  have hconst : Real.log C ≤ ((β-γ)/2)*L := by
    have hh := (div_le_iff₀ hg).mp hc
    nlinarith only [hh]
  calc
    _ = Real.exp (Real.log C+γ*L) := by rw [Real.exp_add,Real.exp_log hC]
    _ ≤ Real.exp (β*L+Real.log L*(-A)) := Real.exp_le_exp.mpr (by nlinarith only [hlog',hconst])
    _ = _ := by rw [Real.exp_add,Real.rpow_def_of_pos hL0]

end
end B33ExponentialBudget

end

section

namespace B33TvScalarBudget
open Finset Filter
noncomputable section

theorem harmonic_small {L δ : ℝ} (hL : 1 ≤ L) (hδ : 0 ≤ δ) {S : ℕ}
    (hS : Real.log S ≤ 2*L^δ) :
    (harmonic S : ℝ)^16 ≤ (3 : ℝ)^16*L^(16*δ) := by
  have hH0 := B33DivisorMoment.real_harmonic_nonneg S
  have hH : (harmonic S : ℝ) ≤ 3*L^δ :=
    (harmonic_le_one_add_log S).trans (by nlinarith only [hS,Real.one_le_rpow hL hδ])
  apply (pow_le_pow_left₀ hH0 hH 16).trans_eq
  rw [mul_pow,← Real.rpow_mul_natCast (zero_le_one.trans hL)]
  congr 2
  norm_num
  ring

theorem logscale_cube {L : ℝ} (hL : 1 ≤ L) {D : ℕ} (hD : Real.log D ≤ L) :
    (1+Real.log D)^3 ≤ 8*L^3 := by
  have h0 : 0 ≤ 1+Real.log D := by linarith [Real.log_natCast_nonneg D]
  have hb : 1+Real.log D ≤ 2*L := by linarith only [hL,hD]
  apply (pow_le_pow_left₀ h0 hb 3).trans_eq
  ring

theorem cutoff_relative_error {L : ℝ} (hL : 1 ≤ L) {D : ℕ} (hD : Real.log D ≤ L) :
    2*L^(-20 : ℝ)*(1+Real.log D)^3 ≤ 16*L^(-17 : ℝ) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hp : L^(-20 : ℝ)*L^3 = L^(-17 : ℝ) := by
    calc
      _ = L^(-20 : ℝ)*L^(3 : ℝ) := by norm_num
      _ = _ := by rw [← Real.rpow_add hL0]; norm_num
  calc
    _ ≤ 2*L^(-20 : ℝ)*(8*L^3) := mul_le_mul_of_nonneg_left (logscale_cube hL hD) (by positivity)
    _ = 16*(L^(-20 : ℝ)*L^3) := by ring
    _ = _ := by rw [hp]

theorem bad_from_square {L B V H : ℝ} (hL : 1 ≤ L) (hB : 0 ≤ B)
    (hV : 0 ≤ V) (hH : 0 ≤ H) (hHup : H ≤ 2*L)
    (hsq : V^2 ≤ B^2*L^(-100 : ℝ)*H^15) : V ≤ 256*B*L^(-16 : ℝ) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hprod : L^(-100 : ℝ)*L^15 = L^(-85 : ℝ) := by
    calc
      _ = L^(-100 : ℝ)*L^(15 : ℝ) := by norm_num
      _ = _ := by rw [← Real.rpow_add hL0]; norm_num
  have hsquare : V^2 ≤ (256*B*L^(-16 : ℝ))^2 := by
    calc
      _ ≤ B^2*L^(-100 : ℝ)*H^15 := hsq
      _ ≤ B^2*L^(-100 : ℝ)*(2*L)^15 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH hHup 15) (by positivity)
      _ = (2 : ℝ)^15*B^2*L^(-85 : ℝ) := by rw [mul_pow]; rw [← hprod]; ring
      _ ≤ (2 : ℝ)^15*B^2*L^(-32 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by positivity)
      _ ≤ (256 : ℝ)^2*B^2*L^(-32 : ℝ) := by
        have hh : (2 : ℝ)^15 ≤ 256^2 := by norm_num
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (sq_nonneg B)) (by positivity)
      _ = _ := by
        rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hL0.le]
        norm_num
  exact (sq_le_sq₀ hV (by positivity)).mp hsquare

theorem negligible_le_main {L r β : ℝ} (hL : 1 ≤ L) (hr : 1 ≤ r) (hrL : r ≤ L) (hβ : 0 ≤ β) :
    L^(-16 : ℝ) ≤ L^β*r^(-(1499/1000) : ℝ) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  calc
    _ ≤ L^(-(1499/1000) : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    _ ≤ r^(-(1499/1000) : ℝ) := Real.rpow_le_rpow_of_nonpos hr0 hrL (by norm_num)
    _ = 1*r^(-(1499/1000) : ℝ) := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.one_le_rpow hL hβ) (by positivity)

theorem smooth_absolute_error {L : ℝ} {U S : ℕ}
    (hU : (U : ℝ) ≤ Real.exp (L/16)) (hS : (S : ℝ) ≤ Real.exp (L/1024)) :
    4*Real.exp (L/64)*(U : ℝ)^2*(S : ℝ)^3 ≤ 4*Real.exp ((147/1024 : ℝ)*L) := by
  have hU2 : (Real.exp (L/16))^2 = Real.exp (L/8) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hS3 : (Real.exp (L/1024))^3 = Real.exp ((3/1024 : ℝ)*L) := by rw [← Real.exp_nat_mul]; congr 1; ring
  calc
    _ ≤ 4*Real.exp (L/64)*(Real.exp (L/16))^2*(Real.exp (L/1024))^3 := by gcongr
    _ = _ := by
      rw [hU2,hS3,mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
      congr 2
      ring

end
end B33TvScalarBudget

end

section

namespace B33AffineTvAssembly
open Finset Filter B33PrimeMertens B33AffineProgression B33AffineRoughSquare
  B33AffineSmoothSource B33LargeSmoothBad B33SmoothMomentAggregation
  B33TvScalarBudget B33DensityScale B33SmoothTailScale B33ExponentialBudget
open scoped Classical
noncomputable section
variable [hRHFact : Fact RiemannHypothesis]
include hRHFact

structure Geometry (L : ℝ) (Z K S U N q B : ℕ) : Prop where
  zLarge : 1000 ≤ Z
  zK : Z ≤ K
  kU : K ≤ U
  zLower : L^(1/100000 : ℝ) ≤ Real.log Z
  zUpper : Real.log Z ≤ 2*L^(1/100000 : ℝ)
  zLogLarge : 2 ≤ Real.log Z
  zLogHi : Real.log Z ≤ L
  kUpper : Real.log K ≤ L^(99/100 : ℝ)
  sLower : L^(1/1000 : ℝ) ≤ Real.log S
  sUpper : Real.log S ≤ 2*L^(1/1000 : ℝ)
  sTiny : (S : ℝ) ≤ Real.exp (L/1024)
  uUpper : (U : ℝ) ≤ Real.exp (L/16)
  bLower : Real.exp (L/2) ≤ (B : ℝ)
  bUpper : (B : ℝ) ≤ Real.exp L
  nqpos : 0 < N*q
  nqlog : Real.log (N*q : ℕ) ≤ 2*L
  ratioOne : 1 ≤ Real.log (K : ℝ)/Real.log (Z : ℝ)
  ratioHi : Real.log (K : ℝ)/Real.log (Z : ℝ) ≤ L
  ratioLo : L^(98999/100000 : ℝ)/4 ≤ Real.log (K : ℝ)/Real.log (Z : ℝ)
  quotients : ∀ s ∈ smoothSet Z S, ∀ d ∈ s.divisors,
    K ≤ U/d ∧ Real.log (U/d : ℕ) ≤ L ∧ Real.log K ≤ Real.log (U/d : ℕ)/2 ∧
      0 < N*(q*s) ∧ Real.log (N*(q*s) : ℕ) ≤ 2*L

def originalTv (Z K U N q B : ℕ) : ℝ :=
  ∑ b ∈ Ioc 0 B, weight (band Z K) (3/4) N q b*(B33TrueShift.trunc U (b : ℤ))^2

theorem good_bad_split (Z K S U N q B : ℕ) : originalTv Z K U N q B =
    (∑ b ∈ goodSet Z S B, weight (band Z K) (3/4) N q b*(B33TrueShift.trunc U (b : ℤ))^2)+
      (∑ b ∈ badSet Z S B, weight (band Z K) (3/4) N q b*(B33TrueShift.trunc U (b : ℤ))^2) := by
  have hfilter : (Ioc 0 B).filter (fun b => b ∈ goodSet Z S B) = goodSet Z S B := by
    ext b
    constructor
    · exact fun hb => (mem_filter.mp hb).2
    · exact fun hb => mem_filter.mpr ⟨(mem_filter.mp hb).1,hb⟩
  have hh := sum_filter_add_sum_filter_not (Ioc 0 B) (fun b => b ∈ goodSet Z S B)
    (fun b => weight (band Z K) (3/4) N q b*(B33TrueShift.trunc U (b : ℤ))^2)
  rw [hfilter] at hh
  exact hh.symm

theorem original_tv_uniform : ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
    ∀ Z K S U N q B : ℕ, Geometry L Z K S U N q B →
      originalTv Z K U N q B ≤
        C*(B : ℝ)*L^(401/25000 : ℝ)*
          (Real.log (K : ℝ)/Real.log (Z : ℝ))^(-(1499/1000) : ℝ) := by
  obtain ⟨C,hC,hrough⟩ := rough_square_upper (1/100000) (1/100000) 20 (1/64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C*(3 : ℝ)^16+16*(3 : ℝ)^16+257,by positivity,?_⟩
  filter_upwards [hrough,eventual_bad_mass (1/100000) 2 (by norm_num),
    actual_smooth_tail_log_saving (1/100000) (1/1000) 100 (by norm_num) (by norm_num),
    eventual_exp_error 4 16 (147/1024) (1/2) (by norm_num) (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with L hm hbad htail habs hL
  intro Z K S U N q B g
  let r := Real.log (K : ℝ)/Real.log (Z : ℝ)
  let main := L^(401/25000 : ℝ)*r^(-(1499/1000) : ℝ)
  let T := C*L^(1/25000 : ℝ)*r^(-(1499/1000) : ℝ)+16*L^(-17 : ℝ)
  let E := 4*Real.exp (L/64)*(U : ℝ)^2
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hr0 : 0 < r := zero_lt_one.trans_le g.ratioOne
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hpoint (s : ℕ) (hs : s ∈ smoothSet Z S) (d : ℕ) (hd : d ∈ s.divisors) :
      moment Z K (U/d) N (q*s) (B/s) ≤ ((B : ℝ)/(s : ℝ))*T+E := by
    obtain ⟨hKD,hDhi,hKhalf,hNqs,hNqslog⟩ := g.quotients s hs d hd
    have hZhalf : L^(1/100000 : ℝ)/2 ≤ Real.log Z := by
      nlinarith only [g.zLower,Real.rpow_nonneg hL0.le (1/100000)]
    have hbad' := hbad Z K (N*(q*s)) (by have hz := g.zLarge; omega) hNqs hZhalf hNqslog
    have hh := hm Z K (U/d) N (q*s) (B/s) g.zLarge g.zK hKD
      g.zLower g.zLogHi hDhi hKhalf g.kUpper hbad'
    have hDU : U/d ≤ U := Nat.div_le_self _ _
    have hDUr : (U/d : ℕ) ≤ (U : ℝ) := by exact_mod_cast hDU
    have hrel : 2*((B/s : ℕ) : ℝ)*L^(-20 : ℝ)*
        (B33CopiedB22Aux.logScale (U/d))^3 ≤ ((B/s : ℕ) : ℝ)*(16*L^(-17 : ℝ)) := by
      have hx := mul_le_mul_of_nonneg_left (cutoff_relative_error hL hDhi) (Nat.cast_nonneg (B/s) : (0 : ℝ) ≤ (B/s : ℕ))
      simpa only [B33CopiedB22Aux.logScale,mul_assoc,mul_left_comm,mul_comm] using hx
    have hraw : moment Z K (U/d) N (q*s) (B/s) ≤ ((B/s : ℕ) : ℝ)*T+E := by
      apply hh.trans
      change _ ≤ ((B/s : ℕ) : ℝ)*T+E
      have habs' : 4*Real.exp ((1/64 : ℝ)*L)*((U/d : ℕ) : ℝ)^2 ≤ E := by
        dsimp only [E]
        have he : (1/64 : ℝ)*L = L/64 := by ring
        rw [he]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hDUr 2) (by positivity)
      dsimp only [T]
      have hexp : (4 : ℝ)*(1/100000) = 1/25000 := by norm_num
      rw [hexp]
      nlinarith only [hrel,habs']
    apply hraw.trans
    have hh := mul_le_mul_of_nonneg_right (Nat.cast_div_le : ((B/s : ℕ) : ℝ) ≤ (B : ℝ)/(s : ℝ)) hT
    linarith only [hh]
  have hgood := aggregate_good_moments Z K S U N q B hT hE hpoint
  have hH := harmonic_small hL (by norm_num : (0 : ℝ) ≤ 1/1000) g.sUpper
  have hgood' : (B : ℝ)*T*(harmonic S : ℝ)^16 ≤
      C*(3 : ℝ)^16*(B : ℝ)*main+16*(3 : ℝ)^16*(B : ℝ)*L^(-16 : ℝ) := by
    calc
      _ ≤ (B : ℝ)*T*((3 : ℝ)^16*L^(16*(1/1000 : ℝ))) :=
        mul_le_mul_of_nonneg_left hH (mul_nonneg (Nat.cast_nonneg B) hT)
      _ = C*(3 : ℝ)^16*(B : ℝ)*main+
          16*(3 : ℝ)^16*(B : ℝ)*L^(-(2123/125) : ℝ) := by
        have h1 : L^(1/25000 : ℝ)*L^(16*(1/1000 : ℝ)) = L^(401/25000 : ℝ) := by
          rw [← Real.rpow_add hL0]; norm_num
        have h2 : L^(-17 : ℝ)*L^(16*(1/1000 : ℝ)) = L^(-(2123/125) : ℝ) := by
          rw [← Real.rpow_add hL0]; norm_num
        dsimp only [T,main]
        rw [mul_add]
        calc
          _ = C*(3 : ℝ)^16*(B : ℝ)*r^(-(1499/1000) : ℝ)*
              (L^(1/25000 : ℝ)*L^(16*(1/1000 : ℝ)))+
              16*(3 : ℝ)^16*(B : ℝ)*(L^(-17 : ℝ)*L^(16*(1/1000 : ℝ))) := by ring
          _ = _ := by rw [h1,h2]; ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by positivity))
  have habsB : E*(S : ℝ)^3 ≤ (B : ℝ)*L^(-16 : ℝ) := by
    have habs0 : 4*Real.exp ((147/1024 : ℝ)*L) ≤ Real.exp (L/2)*L^(-16 : ℝ) := by
      simpa only [show (1/2 : ℝ)*L = L/2 by ring] using habs
    apply ((smooth_absolute_error g.uUpper g.sTiny).trans habs0).trans
    exact mul_le_mul_of_nonneg_right g.bLower (by positivity)
  have hS0 : 0 < S := by
    by_contra! h
    have hh := g.sLower
    simp only [Nat.eq_zero_of_le_zero h,Nat.cast_zero,Real.log_zero] at hh
    exact (not_le_of_gt (Real.rpow_pos_of_pos hL0 _)) hh
  have htail' := htail S Z B hS0 g.sLower g.zLogLarge g.zUpper
  have hB0 : (0 : ℝ) < B := (Real.exp_pos _).trans_le g.bLower
  have hH0 := B33DivisorMoment.real_harmonic_nonneg B
  have hHB : (harmonic B : ℝ) ≤ 2*L := by
    have hlogB := Real.log_le_log hB0 g.bUpper
    rw [Real.log_exp] at hlogB
    exact (harmonic_le_one_add_log B).trans (by linarith only [hlogB,hL])
  let V := ∑ b ∈ badSet Z S B, weight (band Z K) (3/4) N q b*(B33TrueShift.trunc U (b : ℤ))^2
  have hV0 : 0 ≤ V := sum_nonneg fun b hb => mul_nonneg
    (B33AffineFirstMoment.weight_nonneg (by norm_num) _ _ _ _) (sq_nonneg _)
  have hVsq : V^2 ≤ (B : ℝ)^2*L^(-100 : ℝ)*(harmonic B : ℝ)^15 :=
    (actual_bad_weighted_square Z K S U N q B).trans (by gcongr)
  have hV := bad_from_square hL (Nat.cast_nonneg B) hV0 hH0 hHB hVsq
  have hneglig := negligible_le_main hL g.ratioOne g.ratioHi (by norm_num : (0 : ℝ) ≤ 401/25000)
  rw [good_bad_split Z K S U N q B]
  calc
    _ ≤ ((B : ℝ)*T*(harmonic S : ℝ)^16+E*(S : ℝ)^3)+256*(B : ℝ)*L^(-16 : ℝ) := add_le_add hgood hV
    _ ≤ (C*(3 : ℝ)^16*(B : ℝ)*main+16*(3 : ℝ)^16*(B : ℝ)*L^(-16 : ℝ)+
        (B : ℝ)*L^(-16 : ℝ))+256*(B : ℝ)*L^(-16 : ℝ) := add_le_add (add_le_add hgood' habsB) le_rfl
    _ ≤ (C*(3 : ℝ)^16*(B : ℝ)*main+16*(3 : ℝ)^16*(B : ℝ)*main+
        (B : ℝ)*main)+256*(B : ℝ)*main := by gcongr
    _ = _ := by dsimp only [main,r]; ring

end
end B33AffineTvAssembly

end

section

namespace B33HighPrimeWindowGRH

open Finset Filter ArithmeticFunction B33GridPrimeWindow B33DyadicPrimeWindow
open B33MovingBoundaryGrid B33RHKernelMain
open scoped Classical
noncomputable section

theorem character_bound (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ (n q A H k P c : ℕ) [NeZero c],1 ≤ n →
      0 < left A H k → 16 ≤ max (start n q A H k) P →
      c ≤ max (start n q A H k) P →
      ∀ χ : DirichletCharacter ℂ c,χ ≠ 1 →
      ‖∑ p ∈ primes n q A H k P,(vonMangoldt p:ℂ)*χ (p:ZMod c)‖ ≤
        K*(L n)^2*Real.sqrt ((2*P:ℕ):ℝ) := by
  obtain ⟨K,hK,hwindow⟩ := B33PrimeWindowGRH.window_bound hGRH
  refine ⟨K,hK,?_⟩
  intro n q A H k P c inst hn hleft hlo hc χ hχ
  rw [primes_eq_window n q A H k P hleft]
  let lo := max (start n q A H k) P
  let hi := min (stop n q A H k) (2*P)
  by_cases hI : lo ≤ hi
  · have hb := hwindow n lo hi c hn hlo hc hI
      ((min_le_left _ _).trans (stop_le n q A H k)) χ hχ
    exact hb.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (by exact_mod_cast (min_le_right (stop n q A H k) (2*P)))) (by positivity))
  · change ‖∑ p ∈ B33PrimeWindowGRH.primeWindow n lo hi,
        (vonMangoldt p:ℂ)*χ (p:ZMod c)‖ ≤ _
    simp only [B33PrimeWindowGRH.primeWindow,Ico_eq_empty (not_lt_of_ge (le_of_not_ge hI)),
      filter_empty,sum_empty,norm_zero]
    positivity

end
end B33HighPrimeWindowGRH

end

section

namespace B33HighPrimeRectangleGRH

open Finset Filter ArithmeticFunction B33FrozenData B33CenteredMixed B33MixedConductorForm
open B33FrozenGridReduction B33MovingBoundaryGrid B33FineAtCommonRectangle B33HighPrimeWindowGRH
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def rectangle (n q e H j k P : ℕ) (X : Finset ℕ) (x : ℕ → ℂ) : ℂ :=
  B33RectangleEnergy.rectangle (q*e) n X (B33DyadicPrimeWindow.primes n q (2^j) H k P)
    x (fun p => (vonMangoldt p:ℂ))

theorem rectangle_bound (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ (n q e H j k P t : ℕ) (X : Finset ℕ) (x : ℕ → ℂ),
      1 ≤ n → q ∈ smallPrimes n → e ∈ Ioc 0 (U n) → e.Coprime n →
      16 ≤ P → q*e ≤ P → X ⊆ cofactorBox n 1 H j k → X ⊆ Ioc 0 t →
      ‖rectangle n q e H j k P X x‖ ≤
        (K*(L n)^2*Real.sqrt ((2*P:ℕ):ℝ))*
          Real.sqrt (((1+t/(q*e):ℕ):ℝ)*(∑ a ∈ X,‖x a‖^2)) := by
  obtain ⟨K,hK,hchar⟩ := character_bound hGRH
  refine ⟨K,hK,?_⟩
  intro n q e H j k P t X x hn hq he heN hP hC hX hXt
  have hqP := (small_specs hq).1
  have he₀ := (mem_Ioc.mp he).1
  letI : NeZero (q*e) := ⟨(Nat.mul_pos hqP.pos he₀).ne'⟩
  have htarget : IsUnit (n:ZMod (q*e)) :=
    (ZMod.isUnit_iff_coprime n (q*e)).mpr
      (((small_specs hq).2.2.2.symm).mul_right heN.symm)
  have hprimes (p : ℕ) (hp : p ∈ B33DyadicPrimeWindow.primes n q (2^j) H k P) :
      IsUnit (p:ZMod (q*e)) :=
    (ZMod.isUnit_iff_coprime p (q*e)).mpr
      (large_coprime hn (mem_filter.mp (mem_filter.mp hp).1).1 hq he)
  have hK₀ : 0 ≤ K*(L n)^2*Real.sqrt ((2*P:ℕ):ℝ) := by positivity
  by_cases hne : X.Nonempty
  · obtain ⟨a,ha⟩ := hne
    have hbox := hX ha
    have ha₀ : 0 < a := (Nat.zero_le _).trans_lt
      (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hbox).1).1).1
    have hlog := (mem_filter.mp (mem_filter.mp hbox).1).2
    simp only [one_mul] at hlog
    have hAa : 2^j ≤ a := by
      rw [←hlog]
      exact Nat.log2_self_le ha₀.ne'
    have hleft := B33OriginalTruncFreezing.cell_left_positive (2^j) H a (by positivity) hAa
    have hcell := (mem_filter.mp hbox).2
    simp only [one_mul] at hcell
    rw [hcell] at hleft
    exact B33RectangleEnergy.norm_bound X (B33DyadicPrimeWindow.primes n q (2^j) H k P) hXt
      x (fun p => (vonMangoldt p:ℂ)) htarget hprimes _ hK₀
      (hchar n q (2^j) H k P (q*e) hn hleft
        (hP.trans (le_max_right _ _)) (hC.trans (le_max_right _ _)))
  · have hEmpty : X=∅ := not_nonempty_iff_eq_empty.mp hne
    simp only [rectangle,B33RectangleEnergy.rectangle,hEmpty,sum_empty,sum_const_zero,norm_zero]
    positivity

end
end B33HighPrimeRectangleGRH

end

section

namespace B33HighPrimeRectangleBudget

open Finset Filter B33FrozenData B33CenteredMixed B33FineAtCommonRectangle
open B33FrozenGridReduction B33HighPrimeRectangleGRH
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

private theorem root_envelope (P t c N T : ℕ) (hc : 0 < c) (ht : t ≤ T)
    (hPt : (2*P)*t ≤ 4*N) (E : ℝ) (hE : 0 ≤ E) (hEt : E ≤ t) :
    Real.sqrt ((2*P:ℕ):ℝ)*Real.sqrt (((1+t/c:ℕ):ℝ)*E) ≤
      2*Real.sqrt (N:ℝ)*(1+Real.sqrt (T:ℝ)/Real.sqrt (c:ℝ)) := by
  have hcR : (0:ℝ) < c := by exact_mod_cast hc
  have hT : (t:ℝ) ≤ T := by exact_mod_cast ht
  have hJ : ((1+t/c:ℕ):ℝ) ≤ 1+(T:ℝ)/(c:ℝ) := by
    simp only [Nat.cast_add,Nat.cast_one]
    exact add_le_add le_rfl (Nat.cast_div_le.trans (div_le_div_of_nonneg_right hT hcR.le))
  have hPE : ((2*P:ℕ):ℝ)*E ≤ 4*(N:ℝ) :=
    (mul_le_mul_of_nonneg_left hEt (Nat.cast_nonneg (2*P))).trans (by exact_mod_cast hPt)
  let v := Real.sqrt (T:ℝ)/Real.sqrt (c:ℝ)
  have hv : 0 ≤ v := by unfold v; positivity
  have hv2 : v^2=(T:ℝ)/(c:ℝ) := by
    unfold v
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg T),Real.sq_sqrt hcR.le]
  rw [←Real.sqrt_mul (Nat.cast_nonneg (2*P))]
  apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  calc
    _ = ((1+t/c:ℕ):ℝ)*(((2*P:ℕ):ℝ)*E) := by ring
    _ ≤ (1+(T:ℝ)/(c:ℝ))*(4*(N:ℝ)) := mul_le_mul hJ hPE
      (mul_nonneg (Nat.cast_nonneg _) hE) (by positivity)
    _ = (4*(N:ℝ))*(1+v^2) := by rw [hv2]; ring
    _ ≤ (4*(N:ℝ))*(1+v)^2 := mul_le_mul_of_nonneg_left (by nlinarith only [hv]) (by positivity)
    _ = _ := by
      change _ = (2*Real.sqrt (N:ℝ)*(1+v))^2
      rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg N)]
      ring

theorem bounded_rectangle (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ (n q e H j k P t T : ℕ) (X : Finset ℕ) (x : ℕ → ℂ),
      1 ≤ n → q ∈ smallPrimes n → e ∈ Ioc 0 (U n) → e.Coprime n →
      16 ≤ P → q*e ≤ P → X ⊆ cofactorBox n 1 H j k → X ⊆ Ioc 0 t →
      (∀ a ∈ X,‖x a‖ ≤ 1) → t ≤ T → (2*P)*t ≤ 4*n →
      ‖rectangle n q e H j k P X x‖ ≤ (2*K)*(L n)^2*
        (Real.sqrt (n:ℝ)+Real.sqrt (n:ℝ)*Real.sqrt (T:ℝ)/Real.sqrt ((q*e:ℕ):ℝ)) := by
  obtain ⟨K,hK,hrect⟩ := rectangle_bound hGRH
  refine ⟨K,hK,?_⟩
  intro n q e H j k P t T X x hn hq he heN hP hC hX hXt hx ht hPt
  have hE : (∑ a ∈ X,‖x a‖^2) ≤ (t:ℝ) := calc
    _ ≤ ∑ _a ∈ X,(1:ℝ) := sum_le_sum (fun a ha => by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hx a ha) 2)
    _ = (X.card:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one]
    _ ≤ _ := by exact_mod_cast (card_le_card hXt).trans_eq (by simp only [Nat.card_Ioc,Nat.sub_zero])
  have hc : 0 < q*e := Nat.mul_pos (small_specs hq).1.pos (mem_Ioc.mp he).1
  have hb := hrect n q e H j k P t X x hn hq he heN hP hC hX hXt
  apply hb.trans
  calc
    _ = K*(L n)^2*(Real.sqrt ((2*P:ℕ):ℝ)*Real.sqrt (((1+t/(q*e):ℕ):ℝ)*(∑ a ∈ X,‖x a‖^2))) := by ring
    _ ≤ K*(L n)^2*(2*Real.sqrt (n:ℝ)*(1+Real.sqrt (T:ℝ)/Real.sqrt ((q*e:ℕ):ℝ))) :=
      mul_le_mul_of_nonneg_left (root_envelope P t (q*e) n T hc ht hPt _
        (sum_nonneg (fun _ _ => sq_nonneg _)) hE) (by positivity)
    _ = _ := by ring

end
end B33HighPrimeRectangleBudget

end

section

namespace B33HighPrimeGRHAggregation

open Finset Filter Real ArithmeticFunction B33FrozenData B33CenteredMixed B33FrozenGridReduction
open B33HighPrimeRectangleGRH B33HighPrimeRectangleBudget B33LowConductorMass B33DivisorMoment
open B33FineAtCommonRectangle
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def source (n H j k P : ℕ) (S : Finset (ℕ×ℕ)) (X : Finset ℕ) (x : ℕ → ℂ) : ℂ :=
  ∑ z ∈ S,(vonMangoldt z.2:ℂ)*(moebius z.1:ℂ)*rectangle n z.2 z.1 H j k P X x

theorem source_bound (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ (n D H j k P t T : ℕ) (S : Finset (ℕ×ℕ)) (X : Finset ℕ) (x : ℕ → ℂ),
      1 ≤ n → 16 ≤ P → D ≤ P →
      (∀ z ∈ S,z.2 ∈ smallPrimes n ∧ z.1 ∈ Ioc 0 (U n) ∧ z.1.Coprime n ∧ z.2*z.1 ≤ D) →
      X ⊆ cofactorBox n 1 H j k → X ⊆ Ioc 0 t → (∀ a ∈ X,‖x a‖ ≤ 1) →
      t ≤ T → (2*P)*t ≤ 4*n →
      ‖source n H j k P S X x‖ ≤ (2*K)*(L n)^5*
        ((D:ℝ)*Real.sqrt (n:ℝ)+Real.sqrt (n:ℝ)*Real.sqrt (T:ℝ)*Real.sqrt (D:ℝ)) := by
  obtain ⟨K,hK,hrect⟩ := bounded_rectangle hGRH
  refine ⟨K,hK,?_⟩
  intro n D H j k P t T S X x hn hP hDP hS hX hXt hx ht hPt
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hL₀ : 0 ≤ L n := by linarith
  have hsmall : small n ≤ n := Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hnR (by norm_num))
  have hHU : (harmonic (U n):ℝ) ≤ L n :=
    (real_harmonic_mono (B33ScaleLoss.U_le hn)).trans (harmonic_le_one_add_log n)
  have hHQ : (harmonic (small n):ℝ) ≤ L n :=
    (real_harmonic_mono hsmall).trans (harmonic_le_one_add_log n)
  have hsub : S ⊆ productPairs D (small n) (U n) := by
    intro z hz
    obtain ⟨hq,he,_,hD⟩ := hS z hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨he,mem_Ioc.mpr
      ⟨(small_specs hq).1.pos,(small_specs hq).2.2.1⟩⟩,hD⟩
  have hcard : (S.card:ℝ) ≤ (D:ℝ)*L n :=
    (Nat.cast_le.mpr (card_le_card hsub)).trans ((pairs_card D (small n) (U n)).trans
      (mul_le_mul_of_nonneg_left hHU (Nat.cast_nonneg D)))
  have hrecip : (∑ z ∈ S,(Real.sqrt ((z.2:ℝ)*z.1))⁻¹) ≤ Real.sqrt (D:ℝ)*(L n)^2 := by
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    apply (reciprocal_sqrt_mass D (small n) (U n)).trans
    calc
      _ ≤ Real.sqrt ((D:ℝ)*(L n)^4) := by
        apply Real.sqrt_le_sqrt
        have hh := mul_le_mul (mul_le_mul_of_nonneg_left hHU (Nat.cast_nonneg D))
          (mul_le_mul hHU hHQ (real_harmonic_nonneg _) hL₀)
          (mul_nonneg (real_harmonic_nonneg _) (real_harmonic_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) hL₀)
        exact hh.trans ((by ring : ((D:ℝ)*L n)*(L n*L n)=(D:ℝ)*(L n)^3).le.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : (3:ℕ) ≤ 4)) (Nat.cast_nonneg D)))
      _ = _ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg D),show (L n)^4=((L n)^2)^2 by ring,
          Real.sqrt_sq (sq_nonneg _)]
  have hrow (z : ℕ×ℕ) (hz : z ∈ S) :
      ‖(vonMangoldt z.2:ℂ)*(moebius z.1:ℂ)*rectangle n z.2 z.1 H j k P X x‖ ≤
        (2*K)*(L n)^3*(Real.sqrt (n:ℝ)+
          Real.sqrt (n:ℝ)*Real.sqrt (T:ℝ)*(Real.sqrt ((z.2:ℝ)*z.1))⁻¹) := by
    obtain ⟨hq,he,heN,hD⟩ := hS z hz
    have hqN := (small_specs hq).2.2.1.trans hsmall
    have hΛ := B33ActualSourceLoss.mangoldt_norm_le_log (small_specs hq).1.pos hqN
    have hμ : ‖(moebius z.1:ℂ)‖ ≤ 1 := by
      rw [←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
      exact B33Kernel.moebius_abs_le _
    have hc := hrect n z.2 z.1 H j k P t T X x hn hq he heN hP (hD.trans hDP) hX hXt hx ht hPt
    rw [norm_mul,norm_mul]
    exact (mul_le_mul (mul_le_mul hΛ hμ (norm_nonneg _) hL₀) hc (norm_nonneg _)
      (mul_nonneg hL₀ zero_le_one)).trans_eq (by simp only [Nat.cast_mul,div_eq_mul_inv]; ring)
  unfold source
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ z ∈ S,(2*K)*(L n)^3*(Real.sqrt (n:ℝ)+
        Real.sqrt (n:ℝ)*Real.sqrt (T:ℝ)*(Real.sqrt ((z.2:ℝ)*z.1))⁻¹) := sum_le_sum hrow
    _ = (2*K)*(L n)^3*((S.card:ℝ)*Real.sqrt (n:ℝ)+
        Real.sqrt (n:ℝ)*Real.sqrt (T:ℝ)*(∑ z ∈ S,(Real.sqrt ((z.2:ℝ)*z.1))⁻¹)) := by
      rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
    _ ≤ (2*K)*(L n)^3*((D:ℝ)*L n*Real.sqrt (n:ℝ)+
        Real.sqrt (n:ℝ)*Real.sqrt (T:ℝ)*(Real.sqrt (D:ℝ)*(L n)^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hcard (by positivity))
        (mul_le_mul_of_nonneg_left hrecip (by positivity))) (by positivity)
    _ ≤ _ := by
      have hL₂ : L n ≤ (L n)^2 := by nlinarith only [hL]
      calc
        _ ≤ (2*K)*(L n)^3*((D:ℝ)*(L n)^2*Real.sqrt (n:ℝ)+
            Real.sqrt (n:ℝ)*Real.sqrt (T:ℝ)*(Real.sqrt (D:ℝ)*(L n)^2)) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL₂ (Nat.cast_nonneg D)) (by positivity))
            le_rfl) (by positivity)
        _ = _ := by ring

end
end B33HighPrimeGRHAggregation

end
