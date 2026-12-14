import Conjectures.Goldbach.Ogp00ElliottAll.Part06
import Conjectures.Goldbach.Ogp00ElliottAll.Part04
import Conjectures.Goldbach.Ogp00ElliottAll.Part01
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.Ogp00ElliottAll.Part05

-- Adapted and regrouped from OurGoldbachProofs/anon-manuscript, project 00, aeb26a667.
-- Apache-2.0. Local abbreviations expanded and dependencies renamed.

-- AllScalesEPSElliott.Stage2Elliott.TiltedEffectiveMass
namespace AllScalesEPSElliott

open Finset Filter Real
open scoped Topology

noncomputable section

def effectivePaddingWeight (t : Finset ℕ) (r : ℕ → ℝ) : ℝ :=
  ∏ p ∈ t, (4*r p/p)

def effectiveInclusion (p : ℕ) (r : ℕ → ℝ) : ℝ := 4*r p/((p:ℝ)+4*r p)

def effectivePaddingLaw (Q : Finset ℕ) (r : ℕ → ℝ) (t : Finset ℕ) : ℝ :=
  effectivePaddingWeight t r / effectivePaddingMass Q r

theorem effectivePaddingMass_eq_sum (Q : Finset ℕ) (r : ℕ → ℝ) :
    effectivePaddingMass Q r = ∑ t ∈ Q.powerset, effectivePaddingWeight t r :=
  Finset.prod_one_add Q

private theorem mass_pos (Q : Finset ℕ) {r : ℕ → ℝ} (hr : ∀ p, 0 ≤ r p) :
    0 < effectivePaddingMass Q r := by
  apply prod_pos
  intro p _
  have := hr p
  positivity

private theorem weight_nonneg (t : Finset ℕ) {r : ℕ → ℝ} (hr : ∀ p, 0 ≤ r p) :
    0 ≤ effectivePaddingWeight t r := by
  apply prod_nonneg
  intro p _
  have := hr p
  positivity

theorem effectivePaddingLaw_total (Q : Finset ℕ) (r : ℕ → ℝ) (hr : ∀ p, 0 ≤ r p) :
    ∑ t ∈ Q.powerset, effectivePaddingLaw Q r t = 1 := by
  simp only [effectivePaddingLaw, ← sum_div, ← effectivePaddingMass_eq_sum,div_self (mass_pos Q hr).ne']

theorem effectiveInclusion_le {p : ℕ} (hp : 0 < p) (r : ℕ → ℝ)
    (hr : r p ∈ Set.Icc 0 1) : effectiveInclusion p r ≤ 4/((p:ℝ)+4) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hρ := hr.1
  rw [effectiveInclusion,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hr.2 hp'.le]

theorem effectivePaddingLaw_bernoulli (Q t : Finset ℕ) (ht : t ⊆ Q) (r : ℕ → ℝ)
    (hQ : ∀ p ∈ Q, 0 < p) (hr : ∀ p, 0 ≤ r p) :
    effectivePaddingLaw Q r t =
      (∏ p ∈ t, effectiveInclusion p r) * ∏ p ∈ Q \ t, (1-effectiveInclusion p r) := by
  let a (p : ℕ) := 4*r p/(p:ℝ)
  have heq (p : ℕ) (hp : p ∈ Q) :
      effectiveInclusion p r = a p / (1+a p) ∧ 1-effectiveInclusion p r = 1/(1+a p) := by
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hQ p hp
    have hr0 := hr p
    have hd : 0 < (p:ℝ)+4*r p := by positivity
    dsimp [effectiveInclusion,a]
    constructor <;> field_simp
    ring
  rw [effectivePaddingLaw,effectivePaddingMass,effectivePaddingWeight]
  change (∏ p ∈ t, a p) / (∏ p ∈ Q, (1+a p)) = _
  rw [prod_congr rfl (fun p hp => (heq p (ht hp)).1),
    prod_congr rfl (fun p hp => (heq p (mem_sdiff.mp hp).1).2),
    prod_div_distrib (fun p => a p) (fun p => 1+a p),
    prod_div_distrib (fun _ => (1:ℝ)) (fun p => 1+a p),prod_const_one,div_mul_div_comm,mul_one,
    mul_comm (∏ p ∈ t, (1+a p)),prod_sdiff ht]

theorem effectivePaddingMoment (Q : Finset ℕ) (r F : ℕ → ℝ) (hr : ∀ p, 0 ≤ r p)
    (hQ : ∀ p ∈ Q, 0 < p) :
    ∑ t ∈ Q.powerset, effectivePaddingWeight t r * ∑ p ∈ t, F p =
      effectivePaddingMass Q r * ∑ p ∈ Q, effectiveInclusion p r * F p := by
  induction Q using Finset.induction_on with
  | empty => simp [effectivePaddingWeight]
  | @insert a Q ha ih =>
    have hp : 0 < (a:ℝ) := by exact_mod_cast hQ a (mem_insert_self ..)
    have hs : 0 < (a:ℝ)+4*r a := by have := hr a; positivity
    have Hz : 1+4*r a/(a:ℝ) ≠ 0 := by have := hr a; positivity
    have hA : effectiveInclusion a r = (4*r a/a)/(1+4*r a/a) := by
      unfold effectiveInclusion
      field_simp
    rw [sum_powerset_insert ha]
    have e (t : Finset ℕ) (ht : t ∈ Q.powerset) :
        effectivePaddingWeight (insert a t) r * ∑ p ∈ insert a t, F p =
          (4*r a/a)*F a*effectivePaddingWeight t r +
            (4*r a/a)*(effectivePaddingWeight t r * ∑ p ∈ t, F p) := by
      have hh := Finset.notMem_mono (Finset.mem_powerset.mp ht) ha
      simp only [effectivePaddingWeight,prod_insert hh,sum_insert hh]
      ring
    rw [sum_congr rfl e,sum_add_distrib,← mul_sum,← mul_sum,← effectivePaddingMass_eq_sum,
      ih (fun p hp => hQ p (mem_insert_of_mem hp)),sum_insert ha,hA]
    rw [show effectivePaddingMass (insert a Q) r = (1+4*r a/a)*effectivePaddingMass Q r from prod_insert ha]
    field_simp
    ring

set_option maxRecDepth 2048 in

theorem padding_prime_sums_modFive (h : ModFiveThetaInput) :
    ∀ᶠ L : ℝ in atTop, ∀ l : ℕ, let Q := paddingPrimes L 100 l
      (∑ p ∈ Q, 4*log p/(p:ℝ)) ≤ 4*L ∧ (∑ p ∈ Q, 4/(p:ℝ)) ≤ 4*log L := by
  obtain ⟨a₁,h₁⟩ := eventually_atTop.mp (modFive_interval_reciprocal h)
  obtain ⟨a₂,h₂⟩ := eventually_atTop.mp (modFive_interval_log_weight h)
  filter_upwards [(tendsto_pow_atTop (α := ℝ) (by decide : (100:ℕ) ≠ 0)).eventually_ge_atTop
    (max (max a₁ a₂) (exp 1)),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℝ)] with L hcut hlog hL l
  let a : ℝ := L^(100:ℕ)
  let b : ℝ := exp L
  let Q := paddingPrimes L 100 l
  let I := modFiveInterval false a b
  have ha1 : a₁ ≤ a := ((le_max_left _ _).trans (le_max_left _ _)).trans hcut
  have ha2 : a₂ ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans hcut
  have hex : exp 1 ≤ a := (le_max_right _ _).trans hcut
  have hap : 0 < a := (exp_pos 1).trans_le hex
  have hal : 1 ≤ log a := (le_log_iff_exp_le hap).mpr hex
  have haq : Q ⊆ I := by
    intro p hp
    obtain ⟨hp',hpL,hm,_⟩ := mem_filter.mp hp
    obtain ⟨hpp,hpx⟩ := mem_primesTo.mp hp'
    apply mem_filter.mpr
    exact ⟨mem_Ioc.mpr ⟨(Nat.floor_lt hap.le).mpr hpL,Nat.le_floor hpx⟩,hpp,decide_eq_false hm⟩
  by_cases hab : a ≤ b
  · have hrec := (abs_le.mp (h₁ a ha1 b hab false)).2
    have hlogp := (abs_le.mp (h₂ a ha2 b hab false)).2
    simp only [b,log_exp,Bool.false_eq_true,↓reduceIte] at hrec hlogp
    have hl₀ := Real.log_nonneg hal
    have h₁' := primeMass_mono haq
    have h₂' : (∑ p ∈ Q, log p / p) ≤ ∑ p ∈ I, log p / p :=
      sum_le_sum_of_subset_of_nonneg haq fun p _ _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
    change ∑ p ∈ I, log p / p - _ ≤ _ at hlogp
    change primeMass I - _ ≤ _ at hrec
    change (∑ p ∈ Q, 4*log p/(p:ℝ)) ≤ _ ∧ (∑ p ∈ Q, 4/(p:ℝ)) ≤ _
    simp_rw [mul_div_assoc]
    rw [← mul_sum,show (∑ p ∈ Q, 4/(p:ℝ)) = 4*primeMass Q by simp [primeMass,div_eq_mul_inv,mul_sum]]
    constructor <;> linarith only [hL,hlog,hal,hl₀,hlogp,hrec,h₁',h₂']
  · have he : I = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (mem_filter.mp hp).1
      exact (not_lt_of_ge (Nat.floor_mono (le_of_not_ge hab))) (hlo.trans_le hhi)
    have hQ : Q = ∅ := subset_empty.mp (he ▸ haq)
    change (∑ p ∈ Q, _) ≤ _ ∧ (∑ p ∈ Q, _) ≤ _
    simp [hQ,show 0 ≤ L by linarith only [hL],show 0 ≤ log L by linarith only [hlog]]

private theorem retained_ge_half (Q : Finset ℕ) (r : ℕ → ℝ) (hr : ∀ p, 0 ≤ r p) {L : ℝ} (hL : 0 < L) (hlog : 0 < log L)
    (h1 : (∑ t ∈ Q.powerset, effectivePaddingWeight t r * ∑ p ∈ t, log p) ≤ effectivePaddingMass Q r * (4 * L))
    (h2 : (∑ t ∈ Q.powerset, effectivePaddingWeight t r * (t.card : ℝ)) ≤ effectivePaddingMass Q r * (4 * log L)) :
    effectivePaddingMass Q r / 2 ≤ ∑ t ∈ Q.powerset.filter (fun t : Finset ℕ =>
      (∑ p ∈ t, log p) ≤ 98 * L ∧ (t.card : ℝ) ≤ 100 * log L), effectivePaddingWeight t r := by
  let good (t : Finset ℕ) := (∑ p ∈ t, log p) ≤ 98 * L ∧ (t.card : ℝ) ≤ 100 * log L
  have h (t : Finset ℕ) : effectivePaddingWeight t r ≤
      (if good t then effectivePaddingWeight t r else 0) +
      effectivePaddingWeight t r * (∑ p ∈ t, log p) / (98 * L) +
      effectivePaddingWeight t r * t.card / (100 * log L) := by
    have hw := weight_nonneg t hr
    have hsum : 0 ≤ ∑ p ∈ t, log p := Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
    have hc : 0 ≤ effectivePaddingWeight t r * t.card / (100 * log L) := by positivity
    have hs : 0 ≤ effectivePaddingWeight t r * (∑ p ∈ t, log p) / (98 * L) := by positivity
    by_cases hg : good t
    · simp only [hg, ↓reduceIte]; linarith only [hs, hc]
    · simp only [hg, ↓reduceIte, zero_add]
      rcases not_and_or.mp hg with hb | hb
      · have ht : 98 * L ≤ ∑ p ∈ t, log p := (lt_of_not_ge hb).le
        have := (le_div_iff₀ (by positivity : 0 < 98 * L)).mpr
          (mul_le_mul_of_nonneg_left ht hw)
        linarith only [this, hc]
      · have ht : 100 * log L ≤ t.card := (lt_of_not_ge hb).le
        have := (le_div_iff₀ (by positivity : 0 < 100 * log L)).mpr
          (mul_le_mul_of_nonneg_left ht hw)
        linarith only [this, hs]
  have hh := Finset.sum_le_sum (s := Q.powerset) (fun t _ => h t)
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_div,
    ← effectivePaddingMass_eq_sum] at hh
  have h1' := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ 98 * L)
  have h2' := div_le_div_of_nonneg_right h2 (by positivity : 0 ≤ 100 * log L)
  have e1 : effectivePaddingMass Q r * (4 * L) / (98 * L) = (4 / 98 : ℝ) * effectivePaddingMass Q r := by
    field_simp
  have e2 : effectivePaddingMass Q r * (4 * log L) / (100 * log L) = (4 / 100 : ℝ) * effectivePaddingMass Q r := by
    field_simp
  rw [e1] at h1'
  rw [e2] at h2'
  change _ ≤ ∑ t ∈ Q.powerset.filter good, effectivePaddingWeight t r
  linarith only [hh, h1', h2', (mass_pos Q hr).le]

theorem effectivePaddingMass_retained (h : ModFiveThetaInput) :
    ∀ᶠ L : ℝ in atTop, ∀ (l : ℕ) (r : ℕ → ℝ), (∀ p, 0 ≤ r p) →
      let Q := paddingPrimes L 100 l
      (∀ p ∈ Q, r p ≤ 1) →
      effectivePaddingMass Q r / 2 ≤ ∑ t ∈ Q.powerset.filter (fun t : Finset ℕ =>
        (∑ p ∈ t, log p) ≤ 98 * L ∧ (t.card : ℝ) ≤ 100 * log L), effectivePaddingWeight t r := by
  filter_upwards [padding_prime_sums_modFive h,eventually_gt_atTop (1:ℝ)] with L hsum hL
  intro l r hr Q hr1
  have hp (p : ℕ) (ht : p ∈ Q) : 0 < p :=
    (Nat.prime_of_mem_primesLE (mem_filter.mp ht).1).pos
  have H (p : ℕ) (ht : p ∈ Q) : effectiveInclusion p r ≤ 4/(p:ℝ) :=
    (effectiveInclusion_le (hp p ht) r ⟨hr p,hr1 p ht⟩).trans
      (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hp p ht) (by linarith))
  apply retained_ge_half _ _ hr (zero_lt_one.trans hL) (log_pos hL)
  · rw [effectivePaddingMoment Q r _ hr hp]
    apply mul_le_mul_of_nonneg_left _ (mass_pos Q hr).le
    refine (sum_le_sum ?_).trans (hsum l).1
    intro p ht
    simpa only [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right (H p ht) (log_natCast_nonneg p)
  · have hh := effectivePaddingMoment Q r (fun _ => 1) hr hp
    simp only [sum_const,nsmul_eq_mul,mul_one] at hh
    rw [hh]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum H).trans (hsum l).2) (mass_pos Q hr).le

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.Stage2Elliott.TiltedEffectiveMassGraph
namespace AllScalesEPSElliott.Stage2Graph.Data

open DirectedSpectral Finset Real Filter
open scoped Classical
noncomputable section

def fullDivisibilityMass (G : Stage2Graph.Data) (f g : ℕ → ℂ) : ℝ :=
  ∑ j ∈ G.bins, ∑ e ∈ G.binPairs j,
    u e.2 * ‖f (e.1*e.2)*g (e.1*e.2)‖ / ((e.1*e.2 : ℕ) : ℝ)

def tupleWeight (G : Stage2Graph.Data) (r : ℕ → ℝ) (x : G.Tuple) : ℝ :=
  ∏ i, (r (x i) / (x i : ℕ))

theorem tupleWeight_total (G : Stage2Graph.Data) (r : ℕ → ℝ) :
    ∑ x : G.Tuple, tupleWeight G r x = ∏ i, effectiveBandMass (G.bands i) r := by
  unfold tupleWeight
  rw [← Fintype.prod_sum (fun (i : Fin G.J) (p : G.bands i) => r p / (p : ℕ))]
  exact prod_congr rfl fun i _ => sum_coe_sort (G.bands i) (fun p : ℕ => r p / p)

theorem pairWeight (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (f g : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f) (hg : IsOneBoundedMultiplicative g)
    (x : G.Tuple) (t : Finset ℕ) (ht : t ⊆ G.Q) :
    let d := G.tupleProduct x
    let q := paddingProduct t
    let r := fun p => ‖f p*g p‖
    u q * ‖f (d*q)*g (d*q)‖ / ((d*q:ℕ):ℝ) =
      tupleWeight G r x * effectivePaddingWeight t r := by
  intro d q r
  have hP (p : ℕ) (hp : p ∈ t) := (G.q_prime ha (ht hp)).1
  have hd : 0 < d := prod_pos fun i _ => (G.tuple_entry_prime ha x i).pos
  have hq : 0 < q := prod_pos fun p hp => (hP p hp).pos
  have hfun (F : ℕ → ℂ) (hF : IsOneBoundedMultiplicative F) :
      F (d*q) = (∏ i, F (x i))*(∏ p ∈ t, F p) := by
    rw [hF.2.2 d q hd hq (G.tuple_padding_coprime ha x ht),
      show F d = ∏ i, F (x i) from mult_prime_product univ _ (fun i _ => G.tuple_entry_prime ha x i)
        (G.tuple_entry_injective ha x).injOn F hF,
      show F q = ∏ p ∈ t, F p from mult_prime_product t id hP Function.injective_id.injOn F hF]
  rw [hfun f hf,hfun g hg,u,G.q_paddingFactors ha ht]
  simp only [d,q,r,tupleWeight,tupleProduct,paddingProduct,effectivePaddingWeight,norm_mul,
    norm_prod,Nat.cast_mul,Nat.cast_prod,prod_div_distrib,prod_mul_distrib,prod_const]
  ring

def pairFits (G : Stage2Graph.Data) (j d q : ℕ) : Prop :=
  (q.primeFactors.card : ℝ) ≤ 100 * Real.log G.L ∧
    j * G.η ≤ Real.log ((d*q : ℕ):ℝ) ∧ Real.log ((d*q : ℕ):ℝ) < (j+1 : ℕ)*G.η

theorem pair_reindex (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (j : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ e ∈ G.binPairs j, F e.1 e.2) = ∑ x : G.Tuple, ∑ t ∈ G.Q.powerset,
      if pairFits G j (G.tupleProduct x) (paddingProduct t) then F (G.tupleProduct x) (paddingProduct t)
      else 0 := by
  rw [binPairs,sum_filter, sum_product]
  rw [show G.D = univ.image G.tupleProduct from rfl, sum_image (G.tupleProduct_injective ha).injOn]
  apply sum_congr rfl
  intro x _
  rw [sum_image (G.q_paddingProduct_injOn ha)]
  apply sum_congr rfl
  intro t _
  by_cases hh : pairFits G j (G.tupleProduct x) (paddingProduct t) <;>
    simp only [pairFits] at hh ⊢ <;> simp [hh]

theorem fullDivisibilityMass_retained (h : ModFiveThetaInput) :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Stage2Graph.Data) {A : ℝ}, G.L = L → G.Admissible A →
      ∀ f g : ℕ → ℂ, IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      let r := fun p => ‖f p * g p‖
      effectivePaddingMass G.Q r * (∏ i, effectiveBandMass (G.bands i) r) / 2 ≤
        G.fullDivisibilityMass f g := by
  filter_upwards [effectivePaddingMass_retained h] with L hret G A hL ha f g hf hg r
  have hQ : G.Q = paddingPrimes L 100 1 := by
    rw [ha.2.2.2.2.2.2.1, hL]
    unfold paddingPrimes primesTo
    apply filter_congr
    intro p hp
    simp [(Nat.prime_of_mem_primesLE hp).not_dvd_one]
  let T := G.Q.powerset.filter (fun t : Finset ℕ =>
    (∑ p ∈ t, Real.log p) ≤ 98*G.L ∧ (t.card:ℝ) ≤ 100*Real.log G.L)
  have hR : effectivePaddingMass G.Q r / 2 ≤ ∑ t ∈ T, effectivePaddingWeight t r := by
    dsimp only [T]
    rw [hL,hQ]
    apply hret 1 r (fun _ => norm_nonneg _)
    intro p hp
    rw [← hQ] at hp
    have hp' := (G.q_prime ha hp).1.pos
    dsimp [r]
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hg.2.1 p hp')).trans (hf.2.1 p hp')
  let F (x : G.Tuple) (t : Finset ℕ) := tupleWeight G r x * effectivePaddingWeight t r
  have hF (x : G.Tuple) (t : Finset ℕ) : 0 ≤ F x t := by
    dsimp only [F,r,tupleWeight,effectivePaddingWeight]
    apply mul_nonneg <;> apply prod_nonneg <;> intros <;> positivity
  have hη : 0 < G.η := Real.exp_pos _
  have hηbin (x : G.Tuple) {t : Finset ℕ} (ht : t ∈ T) :
      ∃ j ∈ G.bins, pairFits G j (G.tupleProduct x) (paddingProduct t) := by
    obtain ⟨hp,hsize,hdeg⟩ := mem_filter.mp ht
    have htp := mem_powerset.mp hp
    let j := paddingBin G.η (G.tupleProduct x) t
    have hj : j ≤ ⌊100*G.L/G.η⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right
      (by linarith only [G.tuple_log_bound ha x,hsize] :
        Real.log (G.tupleProduct x)+∑ p ∈ t, Real.log p ≤ 100*G.L) hη.le)
    refine ⟨j,mem_Icc.mpr ⟨Nat.zero_le _,hj⟩,?_⟩
    dsimp only [pairFits]
    rw [G.q_paddingFactors ha htp]
    refine ⟨hdeg,?_⟩
    have hd : 0 < G.tupleProduct x := prod_pos fun i _ => (G.tuple_entry_prime ha x i).pos
    simpa [j,paddingProduct] using paddingBin_spec hη hd.ne' t (fun p hp => (G.q_prime ha (htp hp)).1)
  have hbin (x : G.Tuple) (t : Finset ℕ) (ht : t ∈ T) :
      F x t ≤ ∑ j ∈ G.bins, if pairFits G j (G.tupleProduct x) (paddingProduct t) then F x t else 0 := by
    obtain ⟨j,hj,hfit⟩ := hηbin x ht
    simpa only [hfit,↓reduceIte] using single_le_sum (f := fun j =>
      if pairFits G j (G.tupleProduct x) (paddingProduct t) then F x t else 0)
      (fun k _ => by split <;> simp [hF]) hj
  unfold fullDivisibilityMass
  simp_rw [pair_reindex G ha _ (fun d q => u q * ‖f (d*q) * g (d*q)‖ / ((d*q : ℕ) : ℝ))]
  rw [sum_comm]
  rw [← tupleWeight_total]
  calc
    _ = ∑ x : G.Tuple, tupleWeight G r x * (effectivePaddingMass G.Q r / 2) := by rw [← sum_mul]; ring
    _ ≤ ∑ x : G.Tuple, ∑ t ∈ T, F x t := by
      apply sum_le_sum
      intro x _
      change _ ≤ ∑ t ∈ T, tupleWeight G r x * effectivePaddingWeight t r
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hR (prod_nonneg fun i _ => by dsimp [r]; positivity)
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      rw [sum_comm]
      refine (sum_le_sum (fun t ht => hbin x t ht)).trans ?_
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ =>
        sum_nonneg fun j _ => by split <;> simp [hF])).trans ?_
      apply sum_le_sum
      intro t ht
      apply sum_le_sum
      intro j _
      split
      · rw [G.pairWeight ha f g hf hg x t (mem_powerset.mp ht)]
      · rfl

end
end AllScalesEPSElliott.Stage2Graph.Data

-- AllScalesEPSElliott.Stage2Elliott.MovingCenteringFibers
namespace AllScalesEPSElliott.Stage2Graph.Data
open Finset Real DirectedSpectral
open scoped Classical
noncomputable section

def subLabels (G : Stage2Graph.Data) := G.D.biUnion Nat.divisors
def padLabels (G : Stage2Graph.Data) := G.Q.powerset.image paddingProduct
def missingShifts (G : Stage2Graph.Data) (j q d' : ℕ) :=
  G.subLabels.filter fun z => 1 < z ∧ (d'*z,q) ∈ G.binPairs j

theorem partial_divisor_fibers (G : Stage2Graph.Data) (j : ℕ) (F : ℕ → ℕ → ℕ → ℂ) :
    (∑ e ∈ G.binPairs j, ∑ t ∈ e.1.divisors.filter (fun t => t ≠ e.1), F e.2 t (e.1/t)) =
      ∑ q ∈ G.padLabels, ∑ t ∈ G.subLabels, ∑ z ∈ G.missingShifts j q t, F q t z := by
  let S := (G.binPairs j).sigma (fun e => e.1.divisors.filter (fun t => t ≠ e.1))
  let T := (G.padLabels ×ˢ G.subLabels).sigma (fun u => G.missingShifts j u.1 u.2)
  rw [sum_sigma',← sum_product',sum_sigma']
  change (∑ x ∈ S,F x.1.2 x.2 (x.1.1/x.2)) = ∑ y ∈ T,F y.1.1 y.1.2 y.2
  let forward (x : (e : ℕ × ℕ) × ℕ) : (u : ℕ × ℕ) × ℕ := ⟨(x.1.2,x.2),x.1.1/x.2⟩
  let back (y : (u : ℕ × ℕ) × ℕ) : (e : ℕ × ℕ) × ℕ := ⟨(y.1.2*y.2,y.1.1),y.1.2⟩
  have bleft (x : (e : ℕ × ℕ) × ℕ) (hx : x ∈ S) : back (forward x)=x := by
    obtain ⟨⟨d,q⟩,t⟩ := x
    have hh := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hx).2).1
    simp [forward,back,Nat.mul_div_cancel' hh]
  apply sum_bij (fun x _ => forward x)
  · rintro ⟨⟨d,q⟩,t⟩ hx
    obtain ⟨he,ht⟩ := mem_sigma.mp hx
    obtain ⟨ht,hne⟩ := mem_filter.mp ht
    obtain ⟨htd,hd⟩ := Nat.mem_divisors.mp ht
    obtain ⟨hdD,hq⟩ := mem_product.mp (mem_filter.mp he).1
    change t ≠ d at hne
    change t ∣ d at htd
    change t ∈ d.divisors at ht
    change d ≠ 0 at hd
    have htd' : t*(d/t)=d := Nat.mul_div_cancel' htd
    have hz : 1 < d/t := by
      have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) htd) (Nat.pos_of_mem_divisors ht)
      by_contra! hn
      exact hne (by simpa [show d/t=1 by omega] using htd')
    apply mem_sigma.mpr
    refine ⟨mem_product.mpr ⟨hq,mem_biUnion.mpr ⟨d,hdD,ht⟩⟩,mem_filter.mpr ⟨?_,hz,?_⟩⟩
    · apply mem_biUnion.mpr
      exact ⟨d,hdD,Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd htd,hd⟩⟩
    · simpa only [forward,htd'] using he
  · intro x hx y hy h
    exact (bleft x hx).symm.trans ((congrArg back h).trans (bleft y hy))
  · rintro ⟨⟨q,t⟩,z⟩ hy
    obtain ⟨hqt,hz⟩ := mem_sigma.mp hy
    obtain ⟨_,hzpos,he⟩ := mem_filter.mp hz
    change 1 < z at hzpos
    have htpos : 0 < t := by
      obtain ⟨d,_,ht⟩ := mem_biUnion.mp (mem_product.mp hqt).2
      exact Nat.pos_of_mem_divisors ht
    refine ⟨⟨(t*z,q),t⟩,mem_sigma.mpr ⟨he,mem_filter.mpr ⟨?_,?_⟩⟩,?_⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_mul_right ..,(Nat.mul_pos htpos (by omega)).ne'⟩
    · exact ne_of_lt (by simpa using Nat.mul_lt_mul_of_pos_left hzpos htpos)
    · simp [forward,Nat.mul_div_cancel_left _ htpos]
  · intro _ _
    rfl

theorem untilted_bin_mass_upper (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A) :
    (∑ j ∈ G.bins, ∑ e ∈ G.binPairs j, u e.2/((e.1*e.2:ℕ):ℝ)) ≤ G.S*G.V := by
  let f (_ : ℕ) : ℂ := 1
  have hf : IsOneBoundedMultiplicative f := by simp [IsOneBoundedMultiplicative,f]
  let r (_ : ℕ) : ℝ := 1
  let F (x : G.Tuple) (t : Finset ℕ) := tupleWeight G r x*effectivePaddingWeight t r
  have pairEq (x : G.Tuple) (t : Finset ℕ) (ht : t ∈ G.Q.powerset) :
      u (paddingProduct t)/((G.tupleProduct x*paddingProduct t : ℕ):ℝ) = F x t := by
    simpa only [f,one_mul,norm_one,mul_one,F,r] using G.pairWeight ha f f hf hf x t (mem_powerset.mp ht)
  have hu (x : G.Tuple) (t : Finset ℕ) {i j : ℕ} (hi : pairFits G i (G.tupleProduct x) (paddingProduct t))
      (hj : pairFits G j (G.tupleProduct x) (paddingProduct t)) : i=j := by
    have he : 0 < G.η := exp_pos _
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hm := mul_le_mul_of_nonneg_right (by exact_mod_cast h : (↑(i+1):ℝ) ≤ j) he.le
      exact (not_lt_of_ge (hm.trans hj.2.1)) hi.2.2
    · have hm := mul_le_mul_of_nonneg_right (by exact_mod_cast h : (↑(j+1):ℝ) ≤ i) he.le
      exact (not_lt_of_ge (hm.trans hi.2.1)) hj.2.2
  have hmono (x : G.Tuple) (t : Finset ℕ) (ht : t ∈ G.Q.powerset) :
      (∑ j ∈ G.bins, if pairFits G j (G.tupleProduct x) (paddingProduct t) then
        u (paddingProduct t)/((G.tupleProduct x*paddingProduct t:ℕ):ℝ) else 0) ≤ F x t := by
    rw [pairEq x t ht]
    by_cases h : ∃ j ∈ G.bins, pairFits G j (G.tupleProduct x) (paddingProduct t)
    · obtain ⟨j,hj,hfit⟩ := h
      rw [sum_eq_single_of_mem j hj (fun i _ hij => ite_eq_right (fun hi => hij (hu x t hi hfit))),ite_eq_left hfit]
    · rw [sum_eq_zero fun j hj => ite_eq_right fun hj' => h ⟨j,hj,hj'⟩,← pairEq x t ht]
      unfold u
      positivity
  simp_rw [pair_reindex G ha _ (fun d q => u q/((d*q:ℕ):ℝ))]
  rw [sum_comm]
  calc
    _ ≤ ∑ x : G.Tuple, ∑ t ∈ G.Q.powerset, F x t := by
      apply sum_le_sum
      intro x _
      rw [sum_comm]
      exact sum_le_sum (hmono x)
    _ = _ := by
      change (∑ x : G.Tuple, ∑ t ∈ G.Q.powerset, tupleWeight G r x*effectivePaddingWeight t r) = _
      simp_rw [← mul_sum]
      rw [← sum_mul,← effectivePaddingMass_eq_sum,tupleWeight_total,mul_comm]
      simp [effectivePaddingMass,effectiveBandMass,r,S,V,one_div]

end
end AllScalesEPSElliott.Stage2Graph.Data

-- AllScalesEPSElliott.TruncatedPadding.NonCoprimeError
namespace AllScalesEPSElliott

open Finset

private def hit (p m : ℕ) : ℝ := if p ∣ m then 1 else 0

private theorem hit_nonneg (p m : ℕ) : 0 ≤ hit p m := by unfold hit; split <;> norm_num

private theorem shifted_hits (Y p z : ℕ) :
    (∑ i ∈ range Y, hit p (i + 1 + z)) ≤ (Y : ℝ) / p + 1 := by
  let h (j : ℕ) : ℕ := if p ∣ j + 1 then 1 else 0
  have hsum (b : ℕ) : ∑ i ∈ range b, h i = b / p := by
    simpa only [h, ← Finset.card_filter] using Nat.card_multiples b p
  have hshift := Finset.sum_range_add h z Y
  rw [hsum, hsum] at hshift
  have hnat : ∑ i ∈ range Y, h (z + i) ≤ Y / p + 1 := by
    have := Nat.add_div_le_div_add_div_add_one z Y p
    lia
  have hc : (∑ i ∈ range Y, (h (z + i) : ℝ)) ≤ (Y / p : ℕ) + (1 : ℝ) := by
    exact_mod_cast hnat
  calc
    _ = ∑ i ∈ range Y, (h (z + i) : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [h, hit, show z + i + 1 = i + 1 + z by lia]
      split <;> simp
    _ ≤ _ := hc.trans (add_le_add_left Nat.cast_div_le _)

private def hits (r m : ℕ) : ℝ := ∑ p ∈ r.primeFactors, hit p m

private theorem hits_nonneg (r m : ℕ) : 0 ≤ hits r m :=
  Finset.sum_nonneg fun p _ => hit_nonneg p m

private theorem one_le_hits {r m : ℕ} (hr : r ≠ 0) (h : ¬r.Coprime m) : 1 ≤ hits r m := by
  obtain ⟨p, hp, hpr, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have := Finset.single_le_sum (f := fun q => hit q m)
    (fun q _ => hit_nonneg q m) (hp.mem_primeFactors hpr hr)
  simpa [hit, hpm, hits] using this

private def factorDefect (f g : ℕ → ℂ) (r m z : ℕ) : ℂ :=
  f (r * m) * g (r * (m + z)) - (f r * g r) * (f m * g (m + z))

private theorem factor_defect_bound (f g : ℕ → ℂ) {r m z : ℕ} (hr : r ≠ 0)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hmf : ∀ a b, a.Coprime b → f (a * b) = f a * f b)
    (hmg : ∀ a b, a.Coprime b → g (a * b) = g a * g b) :
    ‖factorDefect f g r m z‖ ≤ 2 * (hits r m + hits r (m + z)) := by
  have hb (a b : ℕ) : ‖f a * g b‖ ≤ 1 := by
    simpa only [norm_mul, one_mul] using
      mul_le_mul (hf a) (hg b) (norm_nonneg _) zero_le_one
  have ht : ‖factorDefect f g r m z‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have hu := mul_le_mul (hb r r) (hb m (m + z)) (norm_nonneg _) zero_le_one
    rw [← norm_mul] at hu
    linarith only [hu, hb (r * m) (r * (m + z))]
  by_cases h : r.Coprime m
  · by_cases h' : r.Coprime (m + z)
    · have hz : factorDefect f g r m z = 0 := by
        simp only [factorDefect, hmf _ _ h, hmg _ _ h']
        ring
      rw [hz, norm_zero]
      exact mul_nonneg (by norm_num) (add_nonneg (hits_nonneg ..) (hits_nonneg ..))
    · linarith only [ht, one_le_hits hr h', hits_nonneg r m]
  · linarith only [ht, one_le_hits hr h, hits_nonneg r (m + z)]

noncomputable def nonCoprimeDefect (f g : ℕ → ℂ) (r z Y : ℕ) : ℂ :=
  (∑ i ∈ range Y, factorDefect f g r (i + 1) z) / (Y : ℂ)

theorem nonCoprimeDefect_absolute (f g : ℕ → ℂ) {r Y : ℕ} (z : ℕ) (hr : r ≠ 0) (hY : 0 < Y)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hmf : ∀ a b, a.Coprime b → f (a * b) = f a * f b)
    (hmg : ∀ a b, a.Coprime b → g (a * b) = g a * g b) :
    (∑ i ∈ range Y, ‖f (r*(i+1))*g (r*(i+1+z)) - (f r*g r)*(f (i+1)*g (i+1+z))‖) / Y ≤
      4 * ∑ p ∈ r.primeFactors, (1 / (p : ℝ) + 1 / (Y : ℝ)) := by
  have hshift (s : ℕ) : (∑ i ∈ range Y, hits r (i + 1 + s)) ≤
      ∑ p ∈ r.primeFactors, ((Y : ℝ) / p + 1) := by
    unfold hits
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun p _ => shifted_hits Y p s
  have hnorm := Finset.sum_le_sum (s := range Y)
    fun i _ => factor_defect_bound f g (m := i+1) (z := z) hr hf hg hmf hmg
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hnorm
  have hzero := hshift 0
  simp only [Nat.add_zero] at hzero
  have hu : (∑ i ∈ range Y, ‖factorDefect f g r (i + 1) z‖) ≤
      4 * ∑ p ∈ r.primeFactors, ((Y : ℝ) / p + 1) := by
    linarith only [hnorm, hzero, hshift z]
  have hy : (0 : ℝ) < Y := by exact_mod_cast hY
  rw [div_le_iff₀ hy]
  change (∑ i ∈ range Y, ‖factorDefect f g r (i + 1) z‖) ≤ _
  convert hu using 1
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  field_simp

theorem nonCoprimeDefect_le (f g : ℕ → ℂ) {r Y : ℕ} (z : ℕ) (hr : r ≠ 0) (hY : 0 < Y)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hmf : ∀ a b, a.Coprime b → f (a * b) = f a * f b)
    (hmg : ∀ a b, a.Coprime b → g (a * b) = g a * g b) :
    ‖nonCoprimeDefect f g r z Y‖ ≤
      4 * ∑ p ∈ r.primeFactors, (1 / (p : ℝ) + 1 / (Y : ℝ)) := by
  rw [nonCoprimeDefect,norm_div,Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right (norm_sum_le ..) (Nat.cast_nonneg Y)).trans
    (nonCoprimeDefect_absolute f g z hr hY hf hg hmf hmg)

theorem nonCoprimeDefect_cutoff (f g : ℕ → ℂ) {r Y : ℕ} (z : ℕ) (hr : r ≠ 0) (hY : 0 < Y)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hmf : ∀ a b, a.Coprime b → f (a * b) = f a * f b)
    (hmg : ∀ a b, a.Coprime b → g (a * b) = g a * g b)
    {T : ℝ} (hT : 0 < T) (hTY : T ≤ Y) (hpT : ∀ p ∈ r.primeFactors, T ≤ p) :
    ‖nonCoprimeDefect f g r z Y‖ ≤ 8 * r.primeFactors.card / T := by
  refine (nonCoprimeDefect_le f g z hr hY hf hg hmf hmg).trans ?_
  have hs := Finset.sum_le_sum (s := r.primeFactors) fun p hp =>
    (add_le_add) (one_div_le_one_div_of_le hT (hpT p hp)) (one_div_le_one_div_of_le hT hTY)
  calc
    _ ≤ 4 * ∑ _p ∈ r.primeFactors, (1 / T + 1 / T) := by gcongr
    _ = _ := by simp; ring

theorem nonCoprimeDefect_two_supplies (f g : ℕ → ℂ) {r Y : ℕ} (z : ℕ) (hr : r ≠ 0)
    (hY : 0 < Y) (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hmf : ∀ a b, a.Coprime b → f (a * b) = f a * f b)
    (hmg : ∀ a b, a.Coprime b → g (a * b) = g a * g b)
    (P Q : Finset ℕ) (hPQ : r.primeFactors ⊆ P ∪ Q)
    {T H : ℝ} (hT : 0 < T) (hH : 0 < H)
    (hp : ∀ p ∈ P, H ≤ p) (hq : ∀ p ∈ Q, T ≤ p) :
    ‖nonCoprimeDefect f g r z Y‖ ≤ 4 *
      ((Q.card : ℝ) / T + P.card / H + (Q.card + P.card : ℝ) / Y) := by
  let F (p : ℕ) := 1 / (p : ℝ) + 1 / (Y : ℝ)
  have hF (p : ℕ) : 0 ≤ F p := by dsimp [F]; positivity
  have supply (s : Finset ℕ) {A : ℝ} (hA : 0 < A) (hs : ∀ p ∈ s, A ≤ p) :
      (∑ p ∈ s, F p) ≤ s.card * (1 / A + 1 / Y) := by
    calc
      _ ≤ ∑ _p ∈ s, (1 / A + 1 / Y) := Finset.sum_le_sum fun p hp =>
        (add_le_add) (one_div_le_one_div_of_le hA (hs p hp)) (le_refl (1 / (Y : ℝ)))
      _ = _ := by simp [mul_add]
  have hsub : (∑ p ∈ r.primeFactors, F p) ≤ ∑ p ∈ P ∪ Q, F p :=
    Finset.sum_le_sum_of_subset_of_nonneg hPQ fun p _ _ => hF p
  have hs : (∑ p ∈ P ∪ Q, F p) ≤ (∑ p ∈ P, F p) + ∑ p ∈ Q, F p := by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => hF p)
  refine (nonCoprimeDefect_le f g z hr hY hf hg hmf hmg).trans ?_
  change 4 * (∑ p ∈ r.primeFactors, F p) ≤ _
  calc
    _ ≤ 4 * (P.card * (1 / H + 1 / Y) + Q.card * (1 / T + 1 / Y)) :=
      mul_le_mul_of_nonneg_left (hsub.trans (hs.trans (add_le_add (supply P hH hp)
        (supply Q hT hq)))) (by norm_num)
    _ = _ := by ring

theorem nonCoprimeDefect_padding (f g : ℕ → ℂ) {r Y C : ℕ} (z : ℕ) (hr : r ≠ 0)
    (hY : 0 < Y) (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hmf : ∀ a b, a.Coprime b → f (a * b) = f a * f b)
    (hmg : ∀ a b, a.Coprime b → g (a * b) = g a * g b)
    {L : ℝ} (hL : 0 < L) (hYcut : L ^ C ≤ Y)
    (hcard : (r.primeFactors.card : ℝ) ≤ 101 * Real.log L)
    (hcut : ∀ p ∈ r.primeFactors, L ^ C ≤ p) :
    ‖nonCoprimeDefect f g r z Y‖ ≤ 808 * Real.log L / L ^ C := by
  refine (nonCoprimeDefect_cutoff f g z hr hY hf hg hmf hmg (pow_pos hL C) hYcut hcut).trans ?_
  exact div_le_div_of_nonneg_right (by linarith only [hcard]) (pow_pos hL C).le

private theorem multiplicity_log_bound {L : ℝ} {J : ℕ} (hL : 1 ≤ L)
    (hJ : (J : ℝ) ≤ Real.log L / 4) :
    Real.exp J * (2 : ℝ) ^ J * Real.log L ≤ 2 * L := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ J ≤ Real.exp J := by
    calc
      _ ≤ Real.exp 1 ^ J := pow_le_pow_left₀ (by norm_num) h2 J
      _ = _ := by rw [← Real.exp_nat_mul]; simp
  have he : Real.exp J * (2 : ℝ) ^ J ≤ Real.sqrt L := by
    refine (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.le_log_iff_exp_le (Real.sqrt_pos.mpr hL0),
      Real.log_sqrt hL0.le]
    linarith only [hJ]
  have hl : Real.log L ≤ 2 * Real.sqrt L := by
    linarith only [Real.log_sqrt hL0.le, Real.log_le_self (Real.sqrt_nonneg L)]
  have h := mul_le_mul he hl (Real.log_nonneg hL) (Real.sqrt_nonneg _)
  nlinarith only [h, Real.sq_sqrt hL0.le]

theorem nonCoprimeError_aggregate {ι : Type*} (bins : Finset ι) (J C : ℕ)
    (E : ι → Finset (Fin J) → ℝ) {L M K : ℝ} (hL : 1 ≤ L) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hC : 10 ≤ C) (hJ : (J : ℝ) ≤ Real.log L / 4)
    (hb : (bins.card : ℝ) ≤ K * L * Real.exp J)
    (he : ∀ b ∈ bins, ∀ I ∈ (univ : Finset (Fin J)).powerset,
      E b I ≤ M * Real.log L / L ^ C) :
    (∑ b ∈ bins, ∑ I ∈ (univ : Finset (Fin J)).powerset, E b I) ≤
      2 * K * M / L ^ 8 := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hs : (∑ b ∈ bins, ∑ I ∈ (univ : Finset (Fin J)).powerset, E b I) ≤
      bins.card * (2 ^ J * (M * Real.log L / L ^ C)) := by
    calc
      _ ≤ ∑ _b ∈ bins, ∑ _I ∈ (univ : Finset (Fin J)).powerset, M * Real.log L / L ^ C :=
        Finset.sum_le_sum fun b hb => Finset.sum_le_sum (he b hb)
      _ = _ := by simp
  have hpow := pow_le_pow_right₀ hL hC
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  refine hs.trans ?_
  calc
    _ ≤ (K * L * Real.exp J) * (2 ^ J * (M * Real.log L / L ^ C)) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = (K * M * L) * (Real.exp J * 2 ^ J * Real.log L) / L ^ C := by ring
    _ ≤ (K * M * L) * (2 * L) / L ^ 10 := by
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (multiplicity_log_bound hL hJ) (by positivity))
        (pow_pos hL0 _) hpow
    _ = _ := by field_simp

theorem nonCoprimeDefect_weighted_aggregate {ι κ : Type*} (bins : Finset ι) (J C : ℕ)
    (terms : ι → Finset (Fin J) → Finset κ) (wgt : ι → Finset (Fin J) → κ → ℝ)
    (r z Y : κ → ℕ) (f g : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hmf : ∀ a b, a.Coprime b → f (a * b) = f a * f b)
    (hmg : ∀ a b, a.Coprime b → g (a * b) = g a * g b)
    {L M K : ℝ} (hL : 1 ≤ L) (hM : 0 ≤ M) (hK : 0 ≤ K) (hC : 10 ≤ C)
    (hJ : (J : ℝ) ≤ Real.log L / 4) (hb : (bins.card : ℝ) ≤ K * L * Real.exp J)
    (hw : ∀ b I k, 0 ≤ wgt b I k) (hmass : ∀ b I, ∑ k ∈ terms b I, wgt b I k ≤ M)
    (hr : ∀ k, r k ≠ 0) (hY : ∀ k, 0 < Y k) (hYcut : ∀ k, L ^ C ≤ Y k)
    (hcard : ∀ k, ((r k).primeFactors.card : ℝ) ≤ 101 * Real.log L)
    (hcut : ∀ k, ∀ p ∈ (r k).primeFactors, L ^ C ≤ p) :
    (∑ b ∈ bins, ∑ I ∈ (univ : Finset (Fin J)).powerset, ∑ k ∈ terms b I,
      wgt b I k * ‖nonCoprimeDefect f g (r k) (z k) (Y k)‖) ≤
        1616 * K * M / L ^ 8 := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hnon : 0 ≤ 808 * Real.log L / L ^ C :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hL)) (pow_pos hL0 _).le
  have hterms (b : ι) (I : Finset (Fin J)) :
      (∑ k ∈ terms b I, wgt b I k * ‖nonCoprimeDefect f g (r k) (z k) (Y k)‖) ≤
        (808 * M) * Real.log L / L ^ C := by
    calc
      _ ≤ ∑ k ∈ terms b I, wgt b I k * (808 * Real.log L / L ^ C) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (nonCoprimeDefect_padding f g (z k) (hr k) (hY k) hf hg hmf hmg
            hL0 (hYcut k) (hcard k) (hcut k)) (hw b I k)
      _ ≤ M * (808 * Real.log L / L ^ C) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hmass b I) hnon
      _ = _ := by ring
  refine (nonCoprimeError_aggregate bins J C _ hL (M := 808 * M) (by positivity) hK
    hC hJ hb (fun b _ I _ => hterms b I)).trans_eq ?_
  ring

end AllScalesEPSElliott

-- AllScalesEPSElliott.Stage2Elliott.CaseOneProgression
namespace AllScalesEPSElliott
open Finset
noncomputable section

def elliottProgressionSum (f₁ f₂ : ℕ → ℂ) (X : ℝ) (h l : ℕ) (b : ℤ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊X⌋₊, if (n:ℤ) ≡ b [ZMOD (l:ℤ)] then f₁ n * f₂ (n+h) else 0

private theorem shifted_prefix (g : ℕ → ℂ) (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) (N h : ℕ) :
    (∑ n ∈ Icc 1 N, ‖g (n+h)‖) ≤ (∑ n ∈ Icc 1 N, ‖g n‖) + h := by
  let S := Icc 1 N
  let T := Ioc N (N+h)
  have inj : Set.InjOn (fun n : ℕ => n+h) S := fun _ _ _ _ he => Nat.add_right_cancel he
  have hsub : S.image (· + h) ⊆ S ∪ T := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    have hn' := mem_Icc.mp hn
    by_cases ha : n+h ≤ N
    · exact mem_union_left _ (mem_Icc.mpr ⟨by omega,ha⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,by omega⟩)
  have hdisj : Disjoint S T := disjoint_left.mpr fun _ hs ht =>
    (not_lt_of_ge (mem_Icc.mp hs).2) (mem_Ioc.mp ht).1
  change (∑ n ∈ S, ‖g (n+h)‖) ≤ _
  rw [← sum_image (f:=fun n => ‖g n‖) inj]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => norm_nonneg (g i))).trans ?_
  rw [sum_union hdisj]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _k ∈ T, (1:ℝ) := sum_le_sum fun i hi => hg _ (by have := (mem_Ioc.mp hi).1; omega)
    _ = _ := by simp [T]

theorem elliottProgressionSum_norm_bounds {f₁ f₂ : ℕ → ℂ}
    (hf₁ : IsOneBoundedMultiplicative f₁) (hf₂ : IsOneBoundedMultiplicative f₂)
    (X : ℝ) (h l : ℕ) (b : ℤ) :
    ‖elliottProgressionSum f₁ f₂ X h l b‖ ≤ ∑ n ∈ Icc 1 ⌊X⌋₊, ‖f₁ n‖ ∧
    ‖elliottProgressionSum f₁ f₂ X h l b‖ ≤ (∑ n ∈ Icc 1 ⌊X⌋₊, ‖f₂ n‖) + h := by
  have hbnd := norm_sum_le (Icc 1 ⌊X⌋₊)
    (fun n : ℕ => if (n:ℤ) ≡ b [ZMOD (l:ℤ)] then f₁ n*f₂ (n+h) else 0)
  constructor
  · refine hbnd.trans (sum_le_sum ?_)
    intro n hn
    split
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hf₂.2.1 _ (by have := (mem_Icc.mp hn).1; omega))
    · simpa only [norm_zero] using norm_nonneg (f₁ n)
  · refine hbnd.trans ((sum_le_sum (g:=fun n => ‖f₂ (n+h)‖) ?_).trans (shifted_prefix _ hf₂.2.1 _ _))
    intro n hn
    split
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hf₁.2.1 _ (mem_Icc.mp hn).1)
    · simpa only [norm_zero] using norm_nonneg (f₂ (n+h))

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.Stage2Elliott.GoodBandSelectionGeometry
namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real Filter
noncomputable section

private theorem tuple_primes_lower (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    {d : ℕ} (hd : d ∈ G.D) {p : ℕ} (hp : p ∈ d.primeFactors) :
    exp (G.L^(199/200:ℝ)) ≤ p := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hd
  change p ∈ (G.tupleProduct x).primeFactors at hp
  rw [G.tuple_primeFactors ha] at hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  obtain ⟨_,_,hY⟩ := ha.2.2.2.2.2.2.2.2.2.2.2.2
  exact (le_log_iff_exp_le (by exact_mod_cast (G.tuple_entry_prime ha x i).pos)).mp
    (hY _ _ (x i).2).2.2.1

theorem partial_divisor_geometry (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (hL : 1 < G.L) {d z : ℕ} (hd : d ∈ G.D) (hz : z ∣ d) (hz1 : 1 < z) :
    exp (G.L^(199/200:ℝ)) ≤ z ∧ (z:ℝ) ≤ exp (2*G.L) ∧
      ∀ p ∈ primesTo (exp (G.L^(99/100:ℝ))), ¬p ∣ z := by
  obtain ⟨x,_,hxd⟩ := mem_image.mp hd
  change G.tupleProduct x = d at hxd
  have hdpos : 0 < d := hxd ▸ prod_pos fun i _ => (G.tuple_entry_prime ha x i).pos
  have hmin (p : ℕ) (hpp : p.Prime) (hpz : p ∣ z) :=
    G.tuple_primes_lower ha hd (hpp.mem_primeFactors (hpz.trans hz) hdpos.ne')
  obtain ⟨p,hpp,hpz⟩ := Nat.exists_prime_and_dvd (show z ≠ 1 by omega)
  have hupper := (log_le_iff_le_exp (by exact_mod_cast hdpos)).mp (hxd ▸ (G.tuple_log_bound ha x).le)
  refine ⟨(hmin p hpp hpz).trans (by exact_mod_cast Nat.le_of_dvd (by omega : 0 < z) hpz),
    (by exact_mod_cast Nat.le_of_dvd hdpos hz : (z:ℝ) ≤ d).trans hupper,?_⟩
  intro p hp hpz
  obtain ⟨hpp,hpx⟩ := mem_primesTo.mp hp
  exact (not_le_of_gt (exp_lt_exp.mpr (rpow_lt_rpow_of_exponent_lt hL
    (by norm_num : (99/100:ℝ) < 199/200)))) ((hmin p hpp hpz).trans hpx)

set_option maxRecDepth 2048 in
theorem partial_divisor_support :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Stage2Graph.Data) {A : ℝ}, G.L = L → G.Admissible A → 1 ≤ G.W →
      ∀ (j : ℕ) (e : ℕ × ℕ), e ∈ G.binPairs j → ∀ z : ℕ, z ∣ e.1 →
      let r := e.2 * (e.1 / z)
      (∀ p ∈ r.primeFactors, L^(100:ℕ) < (p:ℝ)) ∧
        (r.primeFactors.card:ℝ) ≤ 101*log L := by
  have ht := (isLittleO_log_rpow_atTop (r:=199/200) (by norm_num)).bound
    (show (0:ℝ)<1/200 by norm_num)
  filter_upwards [ht,eventually_gt_atTop (1:ℝ)] with L ht hL G A hGL ha hW j e he z hz r
  obtain ⟨hep,hdeg,_,_⟩ := mem_filter.mp he
  obtain ⟨hd,hq⟩ := mem_product.mp hep
  obtain ⟨x,_,hxd⟩ := mem_image.mp hd
  change G.tupleProduct x = e.1 at hxd
  have hdpos : 0 < e.1 := hxd ▸ prod_pos fun i _ => (G.tuple_entry_prime ha x i).pos
  have hdz := Nat.div_dvd_of_dvd hz
  obtain ⟨s,hs,hsq⟩ := mem_image.mp hq
  have hsqfac : e.2.primeFactors = s := hsq ▸ G.q_paddingFactors ha (mem_powerset.mp hs)
  have hsplit : r.primeFactors ⊆ e.2.primeFactors ∪ e.1.primeFactors := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    rcases hp'.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with h | h
    · have hqpos : 0 < e.2 := hsq ▸ prod_pos fun p hp => (G.q_prime ha ((mem_powerset.mp hs) hp)).1.pos
      exact mem_union_left _ (hp'.mem_primeFactors h hqpos.ne')
    · exact mem_union_right _ (hp'.mem_primeFactors (h.trans hdz) hdpos.ne')
  have hj : (G.J:ℝ) ≤ log L := by
    have hb := ha.2.2.2.2.2.2.2.2.2.2.1
    rw [hGL] at hb
    exact hb.trans (div_le_self (log_nonneg hL.le) (by linarith only [hW]))
  have hsize : e.1.primeFactors.card ≤ G.J := by
    rw [← hxd,G.tuple_primeFactors ha]
    simpa using card_image_le (f:=fun i => (x i:ℕ)) (s:=univ)
  refine ⟨?_,?_⟩
  · intro p hp
    rcases mem_union.mp (hsplit hp) with h | h
    · rw [hsqfac] at h
      have hpQ := (mem_powerset.mp hs) h
      rw [ha.2.2.2.2.2.2.1,hGL] at hpQ
      exact (mem_filter.mp hpQ).2.1
    · have hlower := G.tuple_primes_lower ha hd h
      rw [hGL] at hlower
      have hLp := zero_lt_one.trans hL
      have hv := rpow_pos_of_pos hLp (199/200:ℝ)
      simp only [Real.norm_eq_abs,abs_of_nonneg (log_nonneg hL.le),abs_of_pos hv] at ht
      refine (lt_of_lt_of_le ?_ hlower)
      rw [← log_lt_iff_lt_exp (pow_pos hLp _),log_pow]
      norm_num
      linarith only [ht,hv]
  · have hc := (card_le_card hsplit).trans (card_union_le ..)
    have ht : (r.primeFactors.card:ℝ) ≤ e.2.primeFactors.card+e.1.primeFactors.card := by exact_mod_cast hc
    rw [hGL] at hdeg
    linarith only [ht,hj,hdeg, (Nat.cast_le.mpr hsize : (e.1.primeFactors.card:ℝ) ≤ G.J)]

end
end AllScalesEPSElliott.Stage2Graph.Data

-- AllScalesEPSElliott.Stage2Elliott.MovingCenteringTerms
namespace AllScalesEPSElliott.Stage2Graph.Data
open Finset Real DirectedSpectral
open scoped Classical
noncomputable section

def signedPhase (f g : ℕ → ℂ) (z : ℕ) := (-1:ℂ)^z.primeFactors.card * extractionPhase f g z

def scalarPrefix (G : Stage2Graph.Data) (f g : ℕ → ℂ) (Y z : ℕ) : ℂ :=
  ∑ v ∈ Icc 1 Y, if (v:ZMod G.l)=(G.b:ZMod G.l)*z then f v*g (v+G.h*z) else 0

def rawTerm (G : Stage2Graph.Data) (f g : ℕ → ℂ) (j q t z : ℕ) : ℂ :=
  (G.T j:ℂ)⁻¹ * (u q:ℂ) * (-1:ℂ)^z.primeFactors.card * (z:ℂ)⁻¹ *
    extractionPhase f g ((t*z)*q) * G.dilationSum f g ⌊G.T j⌋₊ (q*t) z

def mainTerm (G : Stage2Graph.Data) (f g : ℕ → ℂ) (j q t z : ℕ) : ℂ :=
  (G.T j:ℂ)⁻¹ * (u q:ℂ) * (‖f (q*t)*g (q*t)‖:ℂ) * (signedPhase f g z/z) *
    G.scalarPrefix f g (⌊G.T j⌋₊/(q*t)) z

def graphPhase (f g : ℕ → ℂ) (d q : ℕ) := extractionPhase f g (d*q)

theorem binCorrelation_raw_terms (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (f g : ℕ → ℂ) (j : ℕ) :
    G.binCorrelation j (graphPhase f g) f g false =
      ∑ e ∈ G.binPairs j, ∑ t ∈ e.1.divisors, G.rawTerm f g j e.2 t (e.1/t) := by
  simp only [binCorrelation,Bool.false_eq_true,false_and,↓reduceIte]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  rintro ⟨d,q⟩ he
  rw [G.centered_term_expansion ha he]
  simp only [mul_sum]
  apply sum_congr rfl
  intro t ht
  have hdt := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ht)
  dsimp only [rawTerm,graphPhase]
  rw [hdt]
  ring

private def atPos (f : ℕ → ℂ) (n : ℕ) : ℂ := if n=0 then 0 else f n

private theorem atPos_mult (f : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f) :
    (∀ n, ‖atPos f n‖ ≤ 1) ∧
    ∀ a b : ℕ, a.Coprime b → atPos f (a*b)=atPos f a*atPos f b := by
  constructor
  · intro n
    by_cases hn : n=0 <;> simp [atPos,hn,hf.2.1,Nat.pos_of_ne_zero]
  · intro a b h
    by_cases ha : a=0
    · simp [atPos,ha]
    by_cases hb : b=0
    · simp [atPos,hb]
    simp [atPos,ha,hb,hf.2.2 _ _ (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) h]

private theorem gated_defect (G : Stage2Graph.Data) (f g : ℕ → ℂ)
    (hf : IsOneBoundedMultiplicative f) (hg : IsOneBoundedMultiplicative g) (N r z : ℕ)
    (hr : 0 < r) (hY : 0 < N/r) {U : ℝ} (hU : 0 < U) (hYU : U ≤ (↑(N/r):ℝ))
    (hpU : ∀ p ∈ r.primeFactors, U ≤ p) :
    ‖G.dilationSum f g N r z - (f r*g r)*G.scalarPrefix f g (N/r) z‖ ≤
      (N/r:ℕ) * (8*r.primeFactors.card/U) := by
  let Y := N/r
  let w := G.h*z
  let defect (v : ℕ) := f (r*v)*g (r*(v+w)) - (f r*g r)*(f v*g (v+w))
  have he := nonCoprimeDefect_absolute (atPos f) (atPos g) w hr.ne' hY
    (atPos_mult f hf).1 (atPos_mult g hg).1 (atPos_mult f hf).2 (atPos_mult g hg).2
  have hz (i : ℕ) : i+1+w ≠ 0 := by omega
  simp only [atPos,hr.ne',Nat.add_one_ne_zero,mul_eq_zero,
    or_self,↓reduceIte,hz] at he
  change (∑ i ∈ range Y, ‖defect (i+1)‖)/(Y:ℝ) ≤ _ at he
  rw [div_le_iff₀ (by exact_mod_cast hY : 0 < (Y:ℝ))] at he
  have hsum : (∑ v ∈ Icc 1 Y, ‖defect v‖) = ∑ i ∈ range Y, ‖defect (i+1)‖ := by
    rw [← Ico_succ_right_eq_Icc,sum_Ico_eq_sum_range]
    simp [add_comm]
  have hdiff : ‖G.dilationSum f g N r z - (f r*g r)*G.scalarPrefix f g Y z‖ ≤
      ∑ v ∈ Icc 1 Y, ‖defect v‖ := by
    rw [dilationSum,scalarPrefix,mul_sum,← sum_sub_distrib]
    refine (norm_sum_le ..).trans (sum_le_sum ?_)
    intro v _
    by_cases hv : (v:ZMod G.l) = (G.b:ZMod G.l)*z <;> simp [hv,defect,w]
  have hby : (∑ p ∈ r.primeFactors, (1/(p:ℝ)+1/(Y:ℝ))) ≤ r.primeFactors.card*(1/U+1/U) := by
    calc
      _ ≤ ∑ _p ∈ r.primeFactors, (1/U+1/U) := sum_le_sum fun p hp =>
        (add_le_add) (one_div_le_one_div_of_le hU (hpU p hp)) (one_div_le_one_div_of_le hU hYU)
      _ = _ := by simp [mul_add]
  rw [hsum] at hdiff
  apply (hdiff.trans he).trans
  calc
    _ ≤ (4*(r.primeFactors.card*(1/U+1/U)))*(Y:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hby (by norm_num)) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem extraction_error_term (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    {j d q t z : ℕ} (he : (d,q) ∈ G.binPairs j) (htz : t*z=d)
    (f g : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f) (hg : IsOneBoundedMultiplicative g)
    {U E : ℝ} (hU : 0 < U) (hY : U ≤ (↑(⌊G.T j⌋₊/(q*t)):ℝ))
    (hp : ∀ p ∈ (q*t).primeFactors, U ≤ p) (hcard : 8*((q*t).primeFactors.card:ℝ)/U ≤ E) :
    ‖G.rawTerm f g j q t z - G.mainTerm f g j q t z‖ ≤ u q/((d*q:ℕ):ℝ)*E := by
  obtain ⟨hd,hq,hqd,_⟩ := G.binPair_factors ha he
  have ht : t ≠ 0 := fun h => hd.ne_zero (by simpa [h] using htz.symm)
  have hz : z ≠ 0 := fun h => hd.ne_zero (by simpa [h] using htz.symm)
  have hr : 0 < q*t := Nat.mul_pos hq (Nat.pos_of_ne_zero ht)
  have hc : (q*t).Coprime z := Nat.coprime_mul_iff_left.mpr
    ⟨hqd.of_dvd_right (htz ▸ dvd_mul_left ..), Nat.coprime_of_squarefree_mul (htz ▸ hd)⟩
  let Y := ⌊G.T j⌋₊/(q*t)
  have hy : 0 < Y := by exact_mod_cast hU.trans_le hY
  have hden : 0 < G.T j := mul_pos ((exp_pos _).trans_le ha.2.1) (exp_pos _)
  let c := (G.T j:ℂ)⁻¹*(u q:ℂ)*(-1:ℂ)^z.primeFactors.card*(z:ℂ)⁻¹*
    extractionPhase f g ((q*t)*z)
  have hid : G.rawTerm f g j q t z - G.mainTerm f g j q t z =
      c*(G.dilationSum f g ⌊G.T j⌋₊ (q*t) z - (f (q*t)*g (q*t))*G.scalarPrefix f g Y z) := by
    unfold rawTerm mainTerm c signedPhase
    rw [show (t*z)*q=(q*t)*z by ring, mul_sub]
    congr 1
    rw [show _ * (_ * _) = (G.T j:ℂ)⁻¹*(u q:ℂ)*(-1:ℂ)^z.primeFactors.card*(z:ℂ)⁻¹*
      (extractionPhase f g ((q*t)*z)*(f (q*t)*g (q*t)))*G.scalarPrefix f g Y z by ring,
      extractionPhase_split f g hf hg hr (Nat.pos_of_ne_zero hz) hc]
    ring
  have hu : 0 ≤ u q := by unfold u; positivity
  have hcn : ‖c‖ ≤ (G.T j)⁻¹*u q*(z:ℝ)⁻¹ := by
    simp only [c,norm_mul,norm_pow,norm_neg,norm_one,one_pow,mul_one,norm_inv,
      Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hden,abs_of_nonneg hu]
    exact mul_le_of_le_one_right (by positivity) (by rw [extractionPhase,norm_star]; apply norm_sgn0_le_one)
  have hfloor : (Y:ℝ) ≤ G.T j / (q*t:ℕ) :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hden.le) (Nat.cast_nonneg _))
  have hE : 0 ≤ E := le_trans (by positivity) hcard
  rw [hid,norm_mul]
  calc
    _ ≤ ((G.T j)⁻¹*u q*(z:ℝ)⁻¹) * ((Y:ℝ)*E) :=
      mul_le_mul hcn ((gated_defect G f g hf hg _ _ _ hr hy hU hY hp).trans
        (mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg _))) (norm_nonneg _) (by positivity)
    _ ≤ ((G.T j)⁻¹*u q*(z:ℝ)⁻¹) * ((G.T j / (q*t:ℕ))*E) := by gcongr
    _ = _ := by rw [← htz]; push_cast; field_simp

end
end AllScalesEPSElliott.Stage2Graph.Data

-- AllScalesEPSElliott.Stage2Elliott.ElliottScale
namespace AllScalesEPSElliott

open Real Finset Filter
noncomputable section

def elliottMStar (f : ℕ → ℂ) (X : ℝ) : ℝ :=
  sInf {v | ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ (log (2 * X ^ 2)) ^ (1/125 : ℝ) ∧
    ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X ^ 2 ∧
      v = squaredDistance f (twistedChar χ t) (X/2)}

def elliottScaleL (A κ : ℝ) (f : ℕ → ℂ) (X : ℝ) : ℝ :=
  min ((log X) ^ (1/A)) (exp (κ * elliottMStar f X))

private theorem distance_nonneg {f : ℕ → ℂ} (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t x : ℝ) :
    0 ≤ squaredDistance f (twistedChar χ t) x := by
  apply sum_nonneg
  intro p hp
  exact div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans
    ((norm_mul_le ..).trans (by
      rw [norm_star]
      exact (mul_le_mul (hf p (Nat.prime_of_mem_primesLE hp)) (norm_twistedChar_le χ t p)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))))) (Nat.cast_nonneg _)

private theorem one_le_conductor_window {X : ℝ} (hX : 3 ≤ X) :
    1 ≤ (log (2 * X ^ 2)) ^ (1/125 : ℝ) := by
  apply one_le_rpow _ (by norm_num)
  exact (le_log_iff_exp_le (by positivity)).mpr
    (exp_one_lt_three.le.trans (by nlinarith only [hX,sq_nonneg (X-2)]))

theorem elliottMStar_nonneg {f : ℕ → ℂ} {X : ℝ} (hX : 3 ≤ X)
    (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1) : 0 ≤ elliottMStar f X := by
  apply le_csInf
  · exact ⟨_,1,by decide,by simpa using one_le_conductor_window hX,1,0,by simpa only [abs_zero] using sq_nonneg X,rfl⟩
  · rintro v ⟨q,hq,_,χ,t,_,rfl⟩
    let : NeZero q := ⟨hq.ne'⟩
    exact distance_nonneg hf χ t _

theorem elliottMStar_le_distance {f : ℕ → ℂ} {X : ℝ} (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1)
    {q : ℕ} (hq : 0 < q) (hQ : (q : ℝ) ≤ (log (2*X^2))^(1/125 : ℝ))
    (χ : DirichletCharacter ℂ q) (t : ℝ) (ht : |t| ≤ X^2) :
    elliottMStar f X ≤ squaredDistance f (twistedChar χ t) (X/2) := by
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro v ⟨r,hr,_,ψ,s,_,rfl⟩
    let : NeZero r := ⟨hr.ne'⟩
    exact distance_nonneg hf ψ s _
  · exact ⟨q,hq,hQ,χ,t,ht,rfl⟩

theorem elliottMStar_le_primeMass {X : ℝ} {f : ℕ → ℂ} (hX : 3 ≤ X) (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1) :
    elliottMStar f X ≤ 2*primeMass (primesTo X) := by
  let g := twistedChar (q := 1) 1 0
  apply (elliottMStar_le_distance hf (q := 1) (by decide) (by simpa using one_le_conductor_window hX)
    1 0 (by simpa only [abs_zero] using sq_nonneg X)).trans
  have hsub : primesTo (X/2) ⊆ primesTo X := Nat.primesLE_mono (Nat.floor_mono (by linarith : X/2 ≤ X))
  apply le_trans _ (mul_le_mul_of_nonneg_left (primeMass_mono hsub) (by norm_num : (0:ℝ) ≤ 2))
  rw [primeMass,mul_sum]
  apply sum_le_sum
  intro p hp
  have hz := (Complex.abs_re_le_norm (f p * star (g p))).trans
    ((norm_mul_le ..).trans ((mul_le_mul (hf p (Nat.prime_of_mem_primesLE hp))
      (by simpa [g] using norm_twistedChar_le (q:=1) 1 0 p : ‖star (g p)‖ ≤ 1)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))
  change (1-(f p * star (g p)).re)/(p:ℝ) ≤ _
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp hz).1]) (by positivity)

theorem elliott_mrt_distance {f : ℕ → ℂ} {X Y Q : ℝ} (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1)
    (hY : 0 ≤ Y) (hlo : X/2 ≤ Y) (hhi : Y ≤ X^2) (hQ : 1 ≤ Q)
    (hcap : Q ≤ (log (2*X^2))^(1/125 : ℝ)) :
    elliottMStar f X ≤ mrtDistance f Y Q := by
  apply mrt_distance_of_phase_bound hlo hY hQ hf
  intro q hq hqQ χ t ht
  exact elliottMStar_le_distance hf hq (hqQ.trans hcap) χ t (ht.trans hhi)

theorem elliott_scale_absorption {X A κ γ : ℝ} (hX : 1 < X) (hγ : 0 ≤ γ) (f : ℕ → ℂ) :
    (elliottScaleL A κ f X) ^ (-γ) =
      max ((log X)^(-γ / A)) (exp (-κ * γ * elliottMStar f X)) := by
  let u := (log X) ^ (1/A)
  let v := exp (κ * elliottMStar f X)
  have hu : 0 < u := rpow_pos_of_pos (log_pos hX) _
  have hv : 0 < v := exp_pos _
  have h1 : u ^ (-γ) = (log X)^(-γ / A) := by
    dsimp [u]
    rw [← rpow_mul (log_pos hX).le]
    congr 1
    ring
  have h2 : v ^ (-γ) = exp (-κ * γ * elliottMStar f X) := by
    dsimp [v]
    rw [← exp_mul]
    congr 1
    ring
  rw [← h1, ← h2]
  change (min u v) ^ (-γ) = _
  have θ := antitoneOn_rpow_Ioi_of_exponent_nonpos (neg_nonpos.mpr hγ)
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_left (show v ^ (-γ) ≤ u ^ (-γ) from θ hu hv h)]
  · rw [min_eq_right h, max_eq_right (show u ^ (-γ) ≤ v ^ (-γ) from θ hv hu h)]

theorem elliott_scale_rhs {X A κ γ : ℝ} (hX : 1 < X) (hγ : 0 ≤ γ) (f : ℕ → ℂ) :
    (elliottScaleL A κ f X) ^ (-γ) ≤
      exp (-κ * γ * elliottMStar f X) + (log X)^(-γ / A) := by
  rw [elliott_scale_absorption hX hγ]
  exact max_le (le_add_of_nonneg_left (exp_nonneg _))
    (le_add_of_nonneg_right (rpow_nonneg (log_pos hX).le _))

theorem elliott_high_frequency_distance (hM : MertensInput) (hV : ColemanVKPrimeSumInput)
    (hP : ClassicalPNTPrimeSumInput) :
    ∀ᶠ X : ℝ in atTop, ∀ (w α : ℝ) (f : ℕ → ℂ),
      w ≤ log (log X) → (log (log X))^(-(1/4) : ℝ) ≤ |α| → |α| ≤ 1/2 →
      (∀ p, p.Prime → ‖f p‖ ≤ 1) → (∀ p : ℕ, p.Prime → w < p → f p = additiveChar α 1) →
      max (α^2 * log (log X)) (sqrt (log (log X))) / 16 ≤ elliottMStar f X := by
  filter_upwards [three_regime_phase_distance hM hV hP, eventually_ge_atTop (3:ℝ)] with X h hX
  intro w α f hw hα hα' hf hp
  apply le_csInf
  · exact ⟨_,1,by decide,by simpa using one_le_conductor_window hX,1,0,by simpa only [abs_zero] using sq_nonneg X,rfl⟩
  · rintro v ⟨q,hq,hq',χ,t,ht,rfl⟩
    exact h w α f q χ t hw hα hα' hf hp hq hq' ht

end
end AllScalesEPSElliott
