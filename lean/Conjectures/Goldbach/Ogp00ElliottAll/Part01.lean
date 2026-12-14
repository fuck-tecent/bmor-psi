import Conjectures.Goldbach.Ogp00ElliottAll.Part00
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic

-- Adapted and regrouped from OurGoldbachProofs/anon-manuscript, project 00, aeb26a667.
-- Apache-2.0. Local abbreviations expanded and dependencies renamed.

-- AllScalesEPSElliott.Stage2Elliott.DirectedGraphCorrelation
namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real DirectedSpectral
open scoped Classical
noncomputable section

private theorem centered_le_envelope (d : ℕ) (n : ℤ) : |centered d n| ≤ envelope d n := by
  rw [centered, Finset.abs_prod, envelope]
  apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro p _
  have hi : 0 ≤ incidence p n := by unfold incidence; split <;> norm_num
  simpa only [abs_of_nonneg hi, abs_of_nonneg (show (0 : ℝ) ≤ (p : ℝ)⁻¹ by positivity)]
    using abs_sub (incidence p n) (p : ℝ)⁻¹

def summand (G : Stage2Graph.Data) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) (n d q : ℕ) : ℂ :=
  if q ∣ n ∧ G.congruent n d q then
    ((u q * centered d n : ℝ) : ℂ) * a d q * f n * g (G.arrival n d q)
  else 0

def binCorrelation (G : Stage2Graph.Data) (j : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ)
    (cut : Bool) : ℂ :=
  ((G.T j : ℂ))⁻¹ * ∑ n ∈ Icc 1 ⌊G.T j⌋₊, ∑ e ∈ G.binPairs j,
    if cut = true ∧ ¬G.keepPair j n e.1 e.2 then 0 else G.summand a f g n e.1 e.2

theorem complex_deletion_le_envelope (G : Stage2Graph.Data) (j : ℕ)
    (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) (ha : ∀ d q, ‖a d q‖ ≤ 1)
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    (hX : 0 ≤ G.X) :
    ‖G.binCorrelation j a f g false - G.binCorrelation j a f g true‖ ≤ G.deletedEnvelope j := by
  have hT : 0 ≤ G.T j := mul_nonneg hX (exp_nonneg _)
  simp only [binCorrelation, Bool.false_eq_true, false_and, true_and,
    ↓reduceIte, ← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hT, deletedEnvelope]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hT)
  rw [← sum_sub_distrib]
  apply (norm_sum_le ..).trans (sum_le_sum ?_)
  intro n hn
  have hn' : 0 < n := (mem_Icc.mp hn).1
  rw [← sum_sub_distrib]
  apply (norm_sum_le ..).trans (sum_le_sum ?_)
  intro e _
  have hu : 0 ≤ u e.2 := by unfold u; positivity
  by_cases hkeep : G.keepPair j n e.1 e.2
  · simp [hkeep]
  by_cases hdiv : e.2 ∣ n
  · by_cases hcong : G.congruent n e.1 e.2
    · simp only [hkeep, not_false_eq_true, ↓reduceIte, sub_zero, hdiv,
        summand, hcong, and_self, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hu]
      calc
        _ ≤ (u e.2 * |centered e.1 n|) * 1 * 1 * 1 := by
          gcongr
          · exact ha _ _
          · exact hf n hn'
          · exact hg _ (Nat.add_pos_left hn' _)
        _ ≤ _ := by simpa only [mul_one] using
                      mul_le_mul_of_nonneg_left (centered_le_envelope e.1 n) hu
    · have he := (abs_nonneg (centered e.1 n)).trans (centered_le_envelope e.1 n)
      simpa [hkeep, hdiv, hcong, summand] using mul_nonneg hu he
  · simp [hkeep, hdiv, summand]

def phasedNB (G : Stage2Graph.Data) (j t : ℕ) (minus : Bool) (a : G.binPairs j → ℂ) :=
  ∑ e, orientedPhase minus a e • orientedNB (G.label j) (G.forwardEdge j t) e

theorem phased_hs_le_wordMoment (G : Stage2Graph.Data) (j : ℕ) (minus : Bool)
    (a : G.binPairs j → ℂ) (ha : ∀ e, ‖a e‖ ≤ 1) :
    ∑ t ∈ range ⌊G.T j⌋₊, (⌊G.T j⌋₊ : ℝ)⁻¹ *
      hsSquared ((G.phasedNB j t minus a) ^ ⌊G.L⌋₊) ≤ G.wordMoment j :=
  nonbacktracking_hs_word_bound _ _ (fun _ _ => by positivity) _ _ minus a ha _

theorem exceptional_block_mass (G : Stage2Graph.Data) (j : ℕ) (minus : Bool)
    (a : G.binPairs j → ℂ) (ha : ∀ e, ‖a e‖ ≤ 1) {R T : ℝ} (hT : 0 < T)
    (hR : G.wordMoment j ≤ R ^ (2 * ⌊G.L⌋₊)) :
    (∑ _t ∈ (range ⌊G.T j⌋₊).filter (fun t => ∃ z : ℂ, T ≤ ‖z‖ ∧
      ∃ v, v ≠ 0 ∧ (G.phasedNB j t minus a).mulVec v = z • v), (⌊G.T j⌋₊ : ℝ)⁻¹) ≤
      (R / T) ^ (2 * ⌊G.L⌋₊) := by
  rw [div_pow]
  exact large_eigenvalue_origins _ _ (fun _ _ => by positivity) _ _ _ _ hT
    ((G.phased_hs_le_wordMoment j minus a ha).trans hR)

theorem phased_trace_and_deletion (input : OpenAI007WordwiseTraceAndCutInput) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ Ccut > (0 : ℝ),
    ∀ A : ℝ, 1000 ≤ A → C₁ + 20 < A → ∀ W : ℝ, 10 ≤ W →
    ∀ᶠ L : ℝ in Filter.atTop, ∀ G : Stage2Graph.Data, G.L = L → G.W = W → G.Admissible A →
      (∀ j ∈ G.bins, ∀ (minus : Bool) (a : G.binPairs j → ℂ), (∀ e, ‖a e‖ ≤ 1) →
        ∑ t ∈ range ⌊G.T j⌋₊, (⌊G.T j⌋₊ : ℝ)⁻¹ *
          hsSquared ((G.phasedNB j t minus a) ^ ⌊L⌋₊) ≤
            (G.K * (C₂ * sqrt W) ^ G.J) ^ (2 * ⌊L⌋₊)) ∧
      ∀ (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ), (∀ d q, ‖a d q‖ ≤ 1) →
        (∀ n, 0 < n → ‖f n‖ ≤ 1) → (∀ n, 0 < n → ‖g n‖ ≤ 1) →
        (∑ j ∈ G.bins, ‖G.binCorrelation j a f g false - G.binCorrelation j a f g true‖) ≤
          Ccut * G.S * G.V * (2 ^ G.J * (G.K⁻¹ + L ^ (-100 : ℝ) + exp (-2 * W * G.J)) +
            exp (-(L ^ (9/10 : ℝ)))) := by
  obtain ⟨C₁,h₁,C₂,h₂,Ccut,hcut,hinput⟩ := input.estimate
  refine ⟨C₁,h₁,C₂,h₂,Ccut,hcut,?_⟩
  intro A hA hA' W hW
  filter_upwards [hinput A hA hA' W hW] with L hL
  intro G hGL hGW hadm
  obtain ⟨htrace,hdel,_⟩ := hL G hGL hGW hadm
  constructor
  · intro j hj minus a ha
    simpa only [hGL] using (G.phased_hs_le_wordMoment j minus a ha).trans (htrace j hj)
  · intro a f g ha hf hg
    exact (sum_le_sum fun j _ =>
      G.complex_deletion_le_envelope j a f g ha hf hg ((exp_nonneg _).trans hadm.2.1)).trans hdel

end
end AllScalesEPSElliott.Stage2Graph.Data

-- AllScalesEPSElliott.Stage2Elliott.SignZeroAndDefect
namespace AllScalesEPSElliott

noncomputable section

def sgn0 (z : ℂ) : ℂ := if z = 0 then 0 else z / (‖z‖ : ℂ)

@[simp] theorem sgn0_zero : sgn0 0 = 0 := by simp [sgn0]

theorem sgn0_mul (z w : ℂ) : sgn0 (z*w) = sgn0 z * sgn0 w := by
  by_cases hz : z = 0
  · simp [hz]
  by_cases hw : w = 0
  · simp [hw]
  simp [sgn0,hz,hw,div_mul_div_comm]

theorem norm_sgn0_le_one (z : ℂ) : ‖sgn0 z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz]
  simp [sgn0,hz]

theorem star_sgn0_mul_self (z : ℂ) : star (sgn0 z) * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  have hpos : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  simp only [sgn0,hz,↓reduceIte,Complex.star_def,map_div₀,Complex.conj_ofReal]
  rw [div_mul_eq_mul_div,mul_comm _ z,Complex.mul_conj]
  apply (div_eq_iff hpos).mpr
  norm_cast
  rw [← Complex.sq_norm,pow_two]

def IsOneBoundedMultiplicative (f : ℕ → ℂ) : Prop :=
  f 1 = 1 ∧ (∀ n, 0 < n → ‖f n‖ ≤ 1) ∧
    ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → f (a*b) = f a * f b

def amplitudeDefect (f : ℕ → ℂ) (X : ℝ) : ℝ :=
  ∑ p ∈ primesTo X, (1 - ‖f p‖) / p

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.Stage2Elliott.TiltedEffectiveMassLabels
namespace AllScalesEPSElliott.Stage2Graph.Data

open DirectedSpectral Finset
open scoped Classical
noncomputable section

variable (G : Stage2Graph.Data)

abbrev Tuple := (i : Fin G.J) → G.bands i

def tupleProduct (x : G.Tuple) := ∏ i, (x i : ℕ)

theorem tuple_entry_injective {A : ℝ} (ha : G.Admissible A) (x : G.Tuple) :
    Function.Injective (fun i => (x i : ℕ)) := by
  intro i j he
  change (x i : ℕ) = x j at he
  by_contra hn
  exact (disjoint_left.mp (ha.2.2.2.2.2.2.2.2.1 i j hn)) (x i).2 (he.symm ▸ (x j).2)

theorem tuple_entry_prime {A : ℝ} (ha : G.Admissible A) (x : G.Tuple) (i : Fin G.J) :
    (x i : ℕ).Prime := by
  obtain ⟨Y,_,hY⟩ := ha.2.2.2.2.2.2.2.2.2.2.2.2
  exact (hY i _ (x i).2).1

theorem tuple_primeFactors {A : ℝ} (ha : G.Admissible A) (x : G.Tuple) :
    (G.tupleProduct x).primeFactors = univ.image fun i => (x i : ℕ) := by
  let S := univ.image fun i => (x i : ℕ)
  have hs : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact G.tuple_entry_prime ha x i
  have heq : (∏ p ∈ S, p) = G.tupleProduct x := prod_image (G.tuple_entry_injective ha x).injOn
  rw [← heq]
  exact Nat.primeFactors_prod hs

theorem tupleProduct_injective {A : ℝ} (ha : G.Admissible A) : Function.Injective G.tupleProduct := by
  intro x y hxy
  have hf := congrArg Nat.primeFactors hxy
  rw [G.tuple_primeFactors ha,G.tuple_primeFactors ha] at hf
  funext i
  have hm : (x i : ℕ) ∈ univ.image (fun j => (y j : ℕ)) := hf ▸ mem_image_of_mem _ (mem_univ i)
  obtain ⟨j,_,hj⟩ := mem_image.mp hm
  have h : i = j := by
    by_contra hn
    exact disjoint_left.mp (ha.2.2.2.2.2.2.2.2.1 i j hn) (x i).2 (hj ▸ (y j).2)
  subst j
  exact Subtype.ext hj.symm

theorem tuple_log_bound {A : ℝ} (ha : G.Admissible A) (x : G.Tuple) :
    Real.log (G.tupleProduct x) < 2*G.L := by
  obtain ⟨Y,hY,hp⟩ := ha.2.2.2.2.2.2.2.2.2.2.2.2
  unfold tupleProduct
  push_cast
  rw [Real.log_prod (fun i _ => by exact_mod_cast (G.tuple_entry_prime ha x i).ne_zero)]
  exact (sum_le_sum (fun i _ => (hp i _ (x i).2).2.2.2.1)).trans_lt hY

theorem q_prime {A : ℝ} (ha : G.Admissible A) {p : ℕ} (hp : p ∈ G.Q) :
    p.Prime ∧ p % 5 ≠ 1 := by
  rw [ha.2.2.2.2.2.2.1] at hp
  exact ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hp).1,(mem_filter.mp hp).2.2⟩

theorem q_paddingFactors {A : ℝ} (ha : G.Admissible A) {t : Finset ℕ} (ht : t ⊆ G.Q) :
    (paddingProduct t).primeFactors = t := Nat.primeFactors_prod fun _ hp => (G.q_prime ha (ht hp)).1

theorem q_paddingProduct_injOn {A : ℝ} (ha : G.Admissible A) :
    Set.InjOn paddingProduct (G.Q.powerset : Set (Finset ℕ)) := by
  intro t ht s hs h
  exact (G.q_paddingFactors ha (mem_powerset.mp ht)).symm.trans
    ((congrArg Nat.primeFactors h).trans (G.q_paddingFactors ha (mem_powerset.mp hs)))

theorem tuple_padding_coprime {A : ℝ} (ha : G.Admissible A) (x : G.Tuple)
    {t : Finset ℕ} (ht : t ⊆ G.Q) : (G.tupleProduct x).Coprime (paddingProduct t) := by
  obtain ⟨_,_,hY⟩ := ha.2.2.2.2.2.2.2.2.2.2.2.2
  apply Nat.coprime_fintype_prod_left_iff.mpr
  intro i
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  have hpi := G.tuple_entry_prime ha x i
  have hpp := G.q_prime ha (ht hp)
  exact (Nat.coprime_primes hpi hpp.1).mpr (fun he =>
    hpp.2 (he ▸ (hY i _ (x i).2).2.1))

theorem mult_prime_product {ι : Type*} (s : Finset ι) (p : ι → ℕ)
    (hp : ∀ i ∈ s, (p i).Prime) (hi : Set.InjOn p s)
    (f : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f) :
    f (∏ i ∈ s, p i) = ∏ i ∈ s, f (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf.1]
  | @insert i s hs ih =>
    have hpi := hp i (mem_insert_self ..)
    have hps (j : ι) (hj : j ∈ s) := hp j (mem_insert_of_mem hj)
    have hin : Set.InjOn p s := hi.mono (by exact Finset.subset_insert i s)
    rw [prod_insert hs,prod_insert hs, hf.2.2 _ _ hpi.pos (prod_pos fun j hj => (hps j hj).pos) ?_,
      ih hps hin]
    refine Nat.coprime_prod_right_iff.mpr ?_
    intro j hj
    exact (Nat.coprime_primes hpi (hps j hj)).mpr fun he =>
      hs (hi (mem_insert_self ..) (mem_insert_of_mem hj) he ▸ hj)

end
end AllScalesEPSElliott.Stage2Graph.Data

-- AllScalesEPSElliott.Stage2Elliott.GraphRowsDegree
namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real
open scoped Classical
noncomputable section

private theorem atom_bounds (p : ℕ) (hp : p.Prime) (n : ℤ) :
    |incidence p n - (p:ℝ)⁻¹| ≤ 1 ∧
      |incidence p n - (p:ℝ)⁻¹| ≤ incidence p n + (p:ℝ)⁻¹ := by
  have h0 : 0 ≤ (p:ℝ)⁻¹ := by positivity
  have h1 : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le)
  by_cases h : (p:ℤ) ∣ n
  · simp only [incidence,h,↓reduceIte,abs_of_nonneg (sub_nonneg.mpr h1)]
    constructor <;> linarith only [h0]
  · simp [incidence,h,abs_of_nonneg h0,h1]

theorem abs_centered_le_one (d : ℕ) (n : ℤ) : |centered d n| ≤ 1 := by
  rw [centered,Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun p hp =>
    (atom_bounds p (Nat.prime_of_mem_primeFactors hp) n).1)

theorem centered_at_arrival (G : Stage2Graph.Data) (d q n : ℕ) :
    centered d (G.arrival n d q) = centered d n := by
  apply prod_congr rfl
  intro p hp
  have he : p ∣ G.h*q*d := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _
  have H : (p:ℤ) ∣ (G.arrival n d q:ℕ) ↔ (p:ℤ) ∣ (n:ℕ) := by
    norm_cast
    exact (Nat.dvd_add_iff_left he).symm
  simp only [incidence,H]

private theorem band_degree_sum (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A) (n : ℤ) :
    ∑ i, degree (G.bands i) n = degree G.P n := by
  let D (i : Fin G.J) := (G.bands i).filter fun p : ℕ => (p : ℤ) ∣ n
  have hd : ((univ : Finset (Fin G.J)):Set (Fin G.J)).PairwiseDisjoint D := by
    intro i _ j _ hij
    exact (ha.2.2.2.2.2.2.2.2.1 i j hij).mono (filter_subset ..) (filter_subset ..)
  have he : univ.biUnion D = G.P.filter (fun p : ℕ => (p:ℤ) ∣ n) := by
    ext p
    simp [D,P,exists_and_right]
  change ∑ i, (D i).card = _
  rw [← card_biUnion hd,he]
  rfl

private theorem prod_le_mean_pow {J : ℕ} (z : Fin J → ℝ) {c : ℝ} (hc : 0 < c)
    (hz : ∀ i, 0 < z i) (hs : ∑ i, z i ≤ (J:ℝ)*c) : ∏ i, z i ≤ c^J := by
  apply (Real.log_le_log_iff (prod_pos (fun i _ => hz i)) (pow_pos hc _)).mp
  rw [Real.log_prod (fun i _ => (hz i).ne'),Real.log_pow]
  have h := sum_le_sum (s:=univ) (fun i _ => Real.log_le_sub_one_of_pos (div_pos (hz i) hc))
  simp only [fun i => Real.log_div (hz i).ne' hc.ne',sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,← sum_div] at h
  linarith only [h,(div_le_iff₀ hc).mpr hs]

theorem centered_abs_degree (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (hW : 0 < G.W) (n : ℤ) (hn : (degree G.P n:ℝ) ≤ 6*G.W*G.J) :
    ∑ d ∈ G.D, |centered d n| ≤ (8*G.W)^G.J := by
  let a (p : ℕ) := incidence p n + (p:ℝ)⁻¹
  let Z (i : Fin G.J) := (degree (G.bands i) n:ℝ) + ∑ p ∈ G.bands i, (p:ℝ)⁻¹
  have he (i : Fin G.J) : ∑ p ∈ G.bands i, a p = Z i := by
    dsimp only [a,Z]
    rw [sum_add_distrib]
    simp only [degree,incidence,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hmass := ha.2.2.2.2.2.2.2.2.2.2.2.1
  have htot : ∑ i, Z i ≤ G.J*(8*G.W) := by
    dsimp only [Z]
    rw [sum_add_distrib,← Nat.cast_sum,band_degree_sum G ha n]
    have H := sum_le_sum (s:=univ) (fun i _ => (hmass i).2)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
    linarith only [hn,H]
  have hZ (i : Fin G.J) : 0 < Z i := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _)
    (hW.trans_le (hmass i).1)
  calc
    _ = ∑ x : G.Tuple, ∏ i, |incidence (x i) n - ((x i : ℕ):ℝ)⁻¹| := by
      rw [show G.D = univ.image G.tupleProduct from rfl,sum_image (G.tupleProduct_injective ha).injOn]
      apply sum_congr rfl
      intro x _
      rw [centered,G.tuple_primeFactors ha,prod_image (G.tuple_entry_injective ha x).injOn, Finset.abs_prod]
    _ ≤ ∑ x : G.Tuple, ∏ i, a (x i) := by
      apply sum_le_sum
      intro x _
      exact prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => (atom_bounds _ (G.tuple_entry_prime ha x i) n).2)
    _ = ∏ i, Z i := by
      rw [← Fintype.prod_sum (fun (i : Fin G.J) (p : G.bands i) => a p)]
      exact prod_congr rfl fun i _ => (sum_coe_sort (G.bands i) a).trans (he i)
    _ ≤ _ := prod_le_mean_pow Z (by positivity) hZ htot

theorem centered_sq_degree (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (hW : 0 < G.W) (n : ℤ) (hn : (degree G.P n:ℝ) ≤ 6*G.W*G.J) :
    ∑ d ∈ G.D, (centered d n)^2 ≤ (8*G.W)^G.J := by
  refine (sum_le_sum (g := fun d => |centered d n|) ?_).trans (centered_abs_degree G ha hW n hn)
  intro d _
  simpa [sq_abs] using (show |centered d n|^2 ≤ |centered d n| by
    rw [sq]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_centered_le_one _ _))

end
end AllScalesEPSElliott.Stage2Graph.Data

-- AllScalesEPSElliott.Stage2Elliott.GraphRowsPadding
namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real DirectedSpectral
open scoped Classical
noncomputable section

theorem siteWeight_pos (G : Stage2Graph.Data) (n : ℤ) : 0 < G.siteWeight n := by
  unfold siteWeight
  positivity

def rowPadding (G : Stage2Graph.Data) (j d n : ℕ) (e : ℕ × ℕ) : ℝ :=
  if e.1 = d ∧ e.2 ∣ n ∧ G.traceKeep j d n then G.L * u e.2 / G.siteWeight n else 0

theorem rowPadding_nonneg (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (j d n : ℕ) (e : ℕ × ℕ) : 0 ≤ G.rowPadding j d n e := by
  have hL := (zero_lt_one.trans_le ha.1).le
  have hw := (G.siteWeight_pos n).le
  dsimp only [rowPadding,u]
  split <;> positivity

theorem rowPadding_sum (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A) (j d n : ℕ) :
    ∑ e ∈ G.binPairs j, G.rowPadding j d n e ≤ G.K := by
  let E (s : ↥G.Q.powerset) := paddingEdge G.Q (fun _ => 0) (j*G.η) ((j+1:ℕ)*G.η)
    G.L G.K (fun _ _ => 1) d n s
  have hK := exp_nonneg (4*G.J)
  have hL := zero_lt_one.trans_le ha.1
  have H := padding_backward_induction G.Q (fun _ => 0) (j*G.η) ((j+1:ℕ)*G.η)
    G.L G.K hL hK (fun _ _ => 1) (by simp) (fun _ => d) (fun _ => 1) G.h 1 0 n
  have hE : ∑ s, ‖E s‖ ≤ G.K := by
    rw [← (Equiv.funUnique (Fin 1) ↥G.Q.powerset).symm.sum_comp] at H
    simpa [E,paddingWord] using H
  let V (q : ℕ) := ∑ s : ↥G.Q.powerset, if paddingProduct s = q then ‖E s‖ else 0
  have hV (q : ℕ) : 0 ≤ V q := sum_nonneg fun _ _ => by split <;> simp [norm_nonneg]
  have hs (e : ℕ × ℕ) (he : e ∈ G.binPairs j) :
      G.rowPadding j d n e ≤ if e.1 = d then V e.2 else 0 := by
    by_cases h : e.1 = d ∧ e.2 ∣ n ∧ G.traceKeep j d n
    · obtain ⟨hd,hq,hc⟩ := h
      obtain ⟨hep,hdeg,hlo,hhi⟩ := mem_filter.mp he
      obtain ⟨s,hs,hps⟩ := mem_image.mp (mem_product.mp hep).2
      let s' : ↥G.Q.powerset := ⟨s,hs⟩
      have hact (p : ℕ) (hp : p ∈ s) : (p:ℤ) ∣ (n:ℤ) := by
        rw [Int.natCast_dvd_natCast]
        apply (dvd_prod_of_mem id hp).trans
        change paddingProduct s ∣ n
        rwa [hps]
      have hc' := hc.2.1
      change binDensity G.Q (fun _ => 0) (j*G.η) ((j+1:ℕ)*G.η) d n ≤ G.K/G.L at hc'
      have hfac := G.q_paddingFactors ha (mem_powerset.mp hs)
      have hdeg' : (s.card : ℝ) ≤ 100*log G.L := by simpa [← hps,hfac] using hdeg
      have hedge : ‖E s'‖ = G.L*u e.2/G.siteWeight n := by
        have hb : (j:ℝ)*G.η ≤ Real.log ((paddingProduct s*d:ℕ):ℝ) ∧
            Real.log ((paddingProduct s*d:ℕ):ℝ) < (j+1:ℕ)*G.η := by simpa [hps,← hd,Nat.mul_comm] using And.intro hlo hhi
        have hweight : binWeight G.Q (fun _ => 0) (j*G.η) ((j+1:ℕ)*G.η) d n s' =
            u e.2 / G.siteWeight n := by
          have hboth : (∀ p ∈ s, (p : ℤ) ∣ 0+(n:ℤ)) ∧
              (j:ℝ)*G.η ≤ Real.log ((paddingProduct s*d:ℕ):ℝ) ∧
              Real.log ((paddingProduct s*d:ℕ):ℝ) < (j+1:ℕ)*G.η :=
            ⟨by simpa only [zero_add] using hact,hb⟩
          dsimp only [binWeight,s']
          split
          · simp only [siteWeight,degree,u,← hps,hfac,zero_add]
          · exact False.elim (by contradiction)
        simp only [E,paddingEdge,s',hc',hdeg',and_self,↓reduceIte,mul_one,Complex.norm_real,
          Real.norm_eq_abs]
        change |G.L * binWeight _ _ _ _ _ _ s'| = _
        rw [hweight,abs_of_nonneg (mul_nonneg hL.le (div_nonneg (show 0 ≤ u e.2 from pow_nonneg (by norm_num) _)
          (G.siteWeight_pos n).le))]
        ring
      simp only [rowPadding,hd,hq,hc,and_self,↓reduceIte,← hedge]
      simpa only [s',hps,↓reduceIte] using single_le_sum (s:=univ)
        (f:=fun t : ↥G.Q.powerset => if paddingProduct t = e.2 then ‖E t‖ else 0)
        (fun t _ => by split <;> simp [norm_nonneg]) (mem_univ s')
    · simp only [rowPadding,h,↓reduceIte]
      split <;> simp [hV]
  let Qn := G.Q.powerset.image paddingProduct
  calc
    _ ≤ ∑ e ∈ G.binPairs j, if e.1 = d then V e.2 else 0 := sum_le_sum hs
    _ ≤ ∑ e ∈ G.D ×ˢ Qn, if e.1 = d then V e.2 else 0 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun e _ _ => by split <;> simp [hV])
    _ ≤ ∑ q ∈ Qn, V q := by
      rw [sum_product,sum_comm]
      apply sum_le_sum
      intro q _
      by_cases hd : d ∈ G.D <;> simp [hd,hV]
    _ = ∑ t, ‖E t‖ := by
      dsimp only [V]
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      simp [Qn,mem_image_of_mem paddingProduct s.property]
    _ ≤ _ := hE

end
end AllScalesEPSElliott.Stage2Graph.Data

-- AllScalesEPSElliott.Stage2Elliott.GraphRowsEdges
namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real
open scoped Classical
noncomputable section

private theorem sqrt_weight {w v c x : ℝ} (hw : 0 < w) (hv : 0 < v) (hx : 0 ≤ x) :
    |x*c/sqrt (w*v)| * sqrt v = x/w * |c| * sqrt w := by
  have hsw := sqrt_pos.mpr hw
  have hsv := sqrt_pos.mpr hv
  rw [abs_div,abs_mul,abs_of_nonneg hx,abs_of_nonneg (sqrt_nonneg _),sqrt_mul hw.le]
  field_simp
  linear_combination (x * |c|) * (Real.sq_sqrt hw.le).symm

theorem forward_edge_active (G : Stage2Graph.Data) {j t : ℕ} {e : G.binPairs j}
    {i k : Fin G.M} (he : G.forwardEdge j t e i k ≠ 0) :
    blockSite t k.val = G.arrival (blockSite t i.val) e.val.1 e.val.2 ∧
    e.val.2 ∣ blockSite t i.val ∧ G.congruent (blockSite t i.val) e.val.1 e.val.2 ∧
    G.traceKeep j e.val.1 (blockSite t i.val) ∧ G.traceKeep j e.val.1 (blockSite t k.val) := by
  by_contra h
  exact he (by simp [forwardEdge,h])

private theorem forward_edge_both (G : Stage2Graph.Data) {A : ℝ} (hA : G.Admissible A)
    (j t : ℕ) (e : G.binPairs j) (i k : Fin G.M) :
    let n := blockSite t i.val
    let m := blockSite t k.val
    let d := e.val.1
    (‖G.forwardEdge j t e i k‖ * sqrt (G.siteWeight m) ≤
      G.rowPadding j d n e.val * |centered d n| * sqrt (G.siteWeight n)) ∧
    (‖G.forwardEdge j t e i k‖ * sqrt (G.siteWeight n) ≤
      G.rowPadding j d m e.val * |centered d m| * sqrt (G.siteWeight m)) := by
  intro n m d
  let q := e.val.2
  by_cases he : G.forwardEdge j t e i k = 0
  · rw [he,norm_zero,zero_mul,zero_mul]
    exact ⟨mul_nonneg (mul_nonneg (G.rowPadding_nonneg hA ..) (abs_nonneg _)) (sqrt_nonneg _),
      mul_nonneg (mul_nonneg (G.rowPadding_nonneg hA ..) (abs_nonneg _)) (sqrt_nonneg _)⟩
  obtain ⟨harr,hq,hc,hkn,hkm⟩ := G.forward_edge_active he
  change m = G.arrival n d q at harr
  change G.traceKeep j d n at hkn
  change G.traceKeep j d m at hkm
  change q ∣ n at hq
  have hqm : q ∣ m := harr ▸ dvd_add hq (dvd_mul_of_dvd_left (dvd_mul_left q G.h) d)
  have hnm : centered d (m:ℤ) = centered d n := harr ▸ G.centered_at_arrival d q n
  have hval : ‖G.forwardEdge j t e i k‖ = |G.L*u q*centered d n /sqrt (G.siteWeight n*G.siteWeight m)| := by
    change ‖if _ then _ else (0:ℂ)‖ = _
    rw [ite_eq_left_iff.mpr (fun h => False.elim (h ⟨harr,hq,hc,hkn,hkm⟩))]
    simp only [Complex.norm_real,Real.norm_eq_abs]
    rfl
  have hLn := (zero_lt_one.trans_le hA.1).le
  have hu : 0 ≤ G.L*u q := mul_nonneg hLn (pow_nonneg (by norm_num) _)
  have hrn : G.rowPadding j d n e.val = G.L*u q/G.siteWeight n := by
    change (if d = d ∧ q ∣ n ∧ G.traceKeep j d n then _ else _) = _
    simp [hq,hkn]
    rfl
  have hrm : G.rowPadding j d m e.val = G.L*u q/G.siteWeight m := by
    change (if d = d ∧ q ∣ m ∧ G.traceKeep j d m then _ else _) = _
    simp [hqm,hkm]
    rfl
  rw [hval,hrn,hrm,hnm]
  refine ⟨(sqrt_weight (G.siteWeight_pos n) (G.siteWeight_pos m) hu).le,?_⟩
  rw [mul_comm (G.siteWeight n) (G.siteWeight m)]
  exact (sqrt_weight (G.siteWeight_pos m) (G.siteWeight_pos n) hu).le

private theorem one_nonzero_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, v i ≤ B)
    (hu : ∀ i k, v i ≠ 0 → v k ≠ 0 → i=k) : ∑ i, v i ≤ B := by
  by_cases hn : ∃ i, v i ≠ 0
  · obtain ⟨i,hi⟩ := hn
    rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ hji => by_contra (fun hj => hji (hu j i hj hi)))]
    exact h i
  · simp only [not_exists,not_not] at hn
    simpa only [hn,sum_const_zero] using hB

theorem edge_orientation_row (G : Stage2Graph.Data) {A : ℝ} (hA : G.Admissible A)
    (j t : ℕ) (e : G.binPairs j) (i : Fin G.M) (rev : Bool) :
    let n := blockSite t i.val
    ∑ k : Fin G.M, ‖(if rev then G.forwardEdge j t e k i else G.forwardEdge j t e i k)‖ *
        sqrt (G.siteWeight (blockSite t k.val)) ≤
      G.rowPadding j e.val.1 n e.val * |centered e.val.1 n| * sqrt (G.siteWeight n) := by
  intro n
  apply one_nonzero_sum _ (mul_nonneg (mul_nonneg (G.rowPadding_nonneg hA ..) (abs_nonneg _)) (sqrt_nonneg _))
  · intro k
    cases rev
    · exact (G.forward_edge_both hA j t e i k).1
    · exact (G.forward_edge_both hA j t e k i).2
  · intro k k' hk hk'
    have hb (z : ℂ) (v : ℝ) (h : ‖z‖*v ≠ 0) : z ≠ 0 := fun h' => h (by simp [h'])
    have h₁ := hb _ _ hk
    have h₂ := hb _ _ hk'
    cases rev
    · have hh := (G.forward_edge_active h₁).1.trans (G.forward_edge_active h₂).1.symm
      dsimp [blockSite] at hh
      exact Fin.ext (by omega)
    · have hh := (G.forward_edge_active h₁).1.symm.trans (G.forward_edge_active h₂).1
      dsimp [blockSite,arrival] at hh
      exact Fin.ext (by omega)

end
end AllScalesEPSElliott.Stage2Graph.Data

-- AllScalesEPSElliott.DirectedSpectral.WeightedSchurAndBlocks
namespace AllScalesEPSElliott.DirectedSpectral

def stridedBlock (t M h : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).image (fun j => t + j * h)

def edgeOrigins (N M h n r : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun t =>
    n ∈ stridedBlock t M h ∧ n + r * h ∈ stridedBlock t M h)

def edgeMultiplicity (N M h n r : ℕ) : ℕ := (edgeOrigins N M h n r).card

private lemma mem_origins_iff {N M h n r t : ℕ} (hh : 0 < h) :
    t ∈ edgeOrigins N M h n r ↔
    t < N ∧ ∃ j, 1 ≤ j ∧ j + r ≤ M ∧ t + j * h = n := by
  rw [edgeOrigins, Finset.mem_filter]
  simp only [Finset.mem_range, stridedBlock,
    Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨ht, ⟨j, ⟨hj, _⟩, he⟩, k, ⟨_, hk⟩, he'⟩
    have heq : k * h = (j + r) * h := by rw [Nat.add_mul]; omega
    have hkj := Nat.eq_of_mul_eq_mul_right hh heq
    exact ⟨ht, j, hj, by omega, he⟩
  · rintro ⟨ht, j, hj, hjr, rfl⟩
    exact ⟨ht, ⟨j, ⟨hj, by omega⟩, rfl⟩,
      j + r, ⟨by omega, hjr⟩, by rw [Nat.add_mul, Nat.add_assoc]⟩

private def indices (N M h n r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (M-r)).filter (fun j => j * h ≤ n ∧ n - j * h < N)

private lemma origins_card {N M h n r : ℕ} (hh : 0 < h) :
    edgeMultiplicity N M h n r = (indices N M h n r).card := by
  symm
  apply Finset.card_nbij (fun j => n - j * h)
  · intro j hj
    simp only [indices, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj
    exact (mem_origins_iff hh).2 ⟨hj.2.2, j, hj.1.1, by omega, Nat.sub_add_cancel hj.2.1⟩
  · intro j hj k hk he
    simp only [indices, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj hk
    exact Nat.eq_of_mul_eq_mul_right hh (by dsimp at he; omega)
  · intro t ht
    obtain ⟨htN, j, hj, hjr, he⟩ := (mem_origins_iff hh).1 ht
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj, by omega⟩, by omega⟩, by dsimp; omega⟩

theorem edgeMultiplicity_le {N M h n r : ℕ} (hh : 0 < h) :
    edgeMultiplicity N M h n r ≤ M - r := by
  rw [origins_card hh]
  exact (Finset.card_le_card (Finset.filter_subset ..)).trans (by simp)

theorem edgeMultiplicity_interior {N M h n r : ℕ} (hh : 0 < h)
    (hleft : M * h ≤ n) (hright : n ≤ N) :
    edgeMultiplicity N M h n r = M - r := by
  rw [origins_card hh, indices, Finset.filter_true_of_mem]
  · simp
  · intro j hj
    obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hj
    have hprod := Nat.mul_le_mul_right h (show j ≤ M by omega)
    have hs := Nat.mul_pos hpos hh
    omega

theorem edgeMultiplicity_eq_zero_of_gt {N M h n r : ℕ} (hcut : N + M*h ≤ n) :
    edgeMultiplicity N M h n r = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨ht, hmem, _⟩ := Finset.mem_filter.mp ht
  obtain ⟨j, hj, e⟩ := Finset.mem_image.mp hmem
  have hprod := Nat.mul_le_mul_right h (Finset.mem_Icc.mp hj).2
  have htN := Finset.mem_range.mp ht
  omega

open Finset

theorem sum_overlapping_blocks {ι E : Type*} [AddCommMonoid E] (s : Finset ℕ)
    (labels : Finset ι) (r : ι → ℕ) (c : ℕ → ι → E) (N M h : ℕ) :
    ∑ t ∈ range N, ∑ n ∈ s, ∑ i ∈ labels,
        (if n ∈ stridedBlock t M h ∧ n + r i * h ∈ stridedBlock t M h then c n i else 0) =
      ∑ n ∈ s, ∑ i ∈ labels, edgeMultiplicity N M h n (r i) • c n i := by
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  simp [edgeMultiplicity, edgeOrigins]

private theorem abs_row {ι : Type*} (I : Finset ι) (a c : ι → ℝ) {B D : ℝ}
    (hB : 0 ≤ B) (ha : ∀ i ∈ I, |a i| ≤ B) (hc : ∑ i ∈ I, |c i| ≤ D) :
    |∑ i ∈ I, a i * c i| ≤ B * D := by
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i ∈ I, B * |c i| := sum_le_sum fun i hi => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ha i hi) (abs_nonneg _)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hc hB

private theorem abs_range {f : ℕ → ℝ} {B : ℝ} (k : ℕ) (hf : ∀ n < k, |f n| ≤ B) :
    |∑ n ∈ range k, f n| ≤ (k : ℝ) * B := by
  apply (abs_sum_le_sum_abs ..).trans
  simpa using (sum_le_sum (s := range k) (g := fun _ => B) (fun n hn => hf n (mem_range.mp hn)))

theorem prefix_comparison {ι : Type*} (I : Finset ι) (r : ι → ℕ) (c : ℕ → ι → ℝ)
    {N M h R : ℕ} {D T : ℝ} (hh : 0 < h) (hM : 0 < M) (hN : 0 < N)
    (hfit : M*h ≤ N) (hR : ∀ i ∈ I, r i ≤ R) (hD : 0 ≤ D)
    (hrow : ∀ n, ∑ i ∈ I, |c n i| ≤ D) (hT : (N : ℝ) ≤ T) (hfloor : T ≤ N+1) :
    |(∑ k ∈ range (N + M*h), ∑ i ∈ I,
       (edgeMultiplicity N M h (k+1) (r i) : ℝ) * c (k+1) i) / ((M : ℝ) * N) -
     (∑ k ∈ range N, ∑ i ∈ I, c (k+1) i) / T| ≤
       D * ((R : ℝ) / M + 2 * (M*h : ℕ) / N + 1 / T) := by
  let b := M*h
  let W (k : ℕ) := ∑ i ∈ I, (edgeMultiplicity N M h (k+1) (r i) : ℝ) * c (k+1) i
  let F (k : ℕ) := ∑ i ∈ I, c (k+1) i
  let E (k : ℕ) := W k - M * F k
  have eRep (k : ℕ) : E k = ∑ i ∈ I,
      ((edgeMultiplicity N M h (k+1) (r i) : ℝ) - M) * c (k+1) i := by
    simp only [E, W, F, mul_sum, sub_mul, sum_sub_distrib]
  have small (k i : ℕ) : edgeMultiplicity N M h (k+1) i ≤ M :=
    (edgeMultiplicity_le hh).trans (Nat.sub_le ..)
  have wBound (k : ℕ) : |W k| ≤ M * D := by
    apply abs_row I _ _ (Nat.cast_nonneg _) _ (hrow _)
    intro i _
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast small k (r i)
  have eBound (k : ℕ) : |E k| ≤ M * D := by
    rw [eRep]; apply abs_row I _ _ (Nat.cast_nonneg _) _ (hrow _)
    intro i _
    have he : (edgeMultiplicity N M h (k+1) (r i) : ℝ) ≤ M := by exact_mod_cast small k (r i)
    rw [abs_of_nonpos (sub_nonpos.mpr he)]
    linarith only [Nat.cast_nonneg (α := ℝ) (edgeMultiplicity N M h (k+1) (r i))]
  have interior (k : ℕ) (hk : b ≤ k+1) (hkN : k+1 ≤ N) : |E k| ≤ R * D := by
    rw [eRep]; apply abs_row I _ _ (Nat.cast_nonneg _) _ (hrow _)
    intro i hi
    rw [edgeMultiplicity_interior hh hk hkN]
    have ha : ((M-r i : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.sub_le M (r i)
    have hb : (M : ℝ) ≤ (M-r i : ℕ) + (R : ℝ) := by
      exact_mod_cast (show M ≤ M-r i + R by have := hR i hi; omega)
    rw [abs_of_nonpos (sub_nonpos.mpr ha)]
    linarith only [hb]
  have hdecomp : b + (N-b) = N := by dsimp [b]; omega
  have sumE : |∑ k ∈ range N, E k| ≤ (b : ℝ)*(M*D) + N*(R*D) := by
    conv_lhs => rw [← hdecomp, sum_range_add]
    apply (abs_add_le ..).trans
    apply add_le_add (abs_range b (fun k _ => eBound k))
    apply (abs_range (N-b) (fun k hk => interior _ (by omega) (by omega))).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N b) (by positivity)
  let P := ∑ k ∈ range N, F k
  let B := ∑ k ∈ range (N+b), W k
  have raw : |B - M*P| ≤ (b : ℝ)*(M*D) + N*(R*D) + b*(M*D) := by
    have hid : B - M*P = (∑ k ∈ range N, E k) + ∑ k ∈ range b, W (N+k) := by
      simp only [B, P, E, sum_range_add, sum_sub_distrib, mul_sum]
      ring
    rw [hid]
    exact (abs_add_le ..).trans (add_le_add sumE (abs_range b (fun k _ => wBound _)))
  have pBound : |P| ≤ N * D := abs_range N (fun k _ =>
    (abs_sum_le_sum_abs _ I).trans (hrow (k+1)))
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hTp : 0 < T := hNp.trans_le hT
  have hMN := mul_pos hMp hNp
  have hNT := mul_pos hNp hTp
  have hn : |P * (T-N)| ≤ N * D := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hT)]
    calc
      _ ≤ |P| * 1 := mul_le_mul_of_nonneg_left (by linarith only [hfloor]) (abs_nonneg _)
      _ ≤ _ := by simpa using pBound
  change |B / (M * (N : ℝ)) - P/T| ≤ _
  rw [show B / (M * (N : ℝ)) - P/T =
    (B-M*P)/(M*N) + (P*(T-N))/(N*T) by field_simp; ring]
  apply (abs_add_le ..).trans
  rw [abs_div, abs_div, abs_of_pos hMN, abs_of_pos hNT]
  apply (add_le_add (div_le_div_of_nonneg_right raw hMN.le)
    (div_le_div_of_nonneg_right hn hNT.le)).trans_eq
  change _ = D * ((R : ℝ) / M + 2 * (b : ℝ) / N + 1 / T)
  field_simp
  ring

theorem prefix_comparison_norm {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Finset ι) (r : ι → ℕ) (c : ℕ → ι → E)
    {N M h R : ℕ} {D T : ℝ} (hh : 0 < h) (hM : 0 < M) (hN : 0 < N)
    (hfit : M*h ≤ N) (hR : ∀ i ∈ I, r i ≤ R) (hD : 0 ≤ D)
    (hrow : ∀ n, ∑ i ∈ I, ‖c n i‖ ≤ D) (hT : (N : ℝ) ≤ T) (hfloor : T ≤ N+1) :
    ‖((M : ℝ) * N)⁻¹ • (∑ k ∈ range (N + M*h), ∑ i ∈ I,
       (edgeMultiplicity N M h (k+1) (r i) : ℝ) • c (k+1) i) -
      T⁻¹ • (∑ k ∈ range N, ∑ i ∈ I, c (k+1) i)‖ ≤
       D * ((R : ℝ) / M + 2 * (M*h : ℕ) / N + 1 / T) := by
  let x := ((M : ℝ) * N)⁻¹ • (∑ k ∈ range (N + M*h), ∑ i ∈ I,
       (edgeMultiplicity N M h (k+1) (r i) : ℝ) • c (k+1) i) -
      T⁻¹ • (∑ k ∈ range N, ∑ i ∈ I, c (k+1) i)
  change ‖x‖ ≤ _
  obtain ⟨g, hg, hx⟩ := exists_dual_vector'' ℝ x
  have hrow' (n : ℕ) : ∑ i ∈ I, |g (c n i)| ≤ D := by
    refine (sum_le_sum fun i _ => ?_).trans (hrow n)
    exact (g.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hg)
  have hp := prefix_comparison I r (fun n i => g (c n i)) hh hM hN hfit hR hD hrow' hT hfloor
  change g x = ‖x‖ at hx
  rw [← hx]
  apply (le_abs_self _).trans
  simpa only [x, map_sub, map_smul, map_sum, smul_eq_mul, div_eq_inv_mul] using hp

end AllScalesEPSElliott.DirectedSpectral

namespace AllScalesEPSElliott.DirectedSpectral

open Finset

theorem weighted_schur_sq {ι : Type*} (s : Finset ι) (A : ι → ι → ℂ)
    (w b : ι → ℝ) (v : ι → ℂ) (hw : ∀ i ∈ s, 0 < w i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hsym : ∀ i ∈ s, ∀ j ∈ s, ‖A i j‖ = ‖A j i‖)
    (hlevel : ∀ i ∈ s, ∀ j ∈ s, A i j ≠ 0 → b i = b j)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, ‖A i j‖ * w j ≤ b i * w i) :
    ∑ i ∈ s, ‖∑ j ∈ s, A i j * v j‖ ^ 2 ≤ ∑ i ∈ s, (b i) ^ 2 * ‖v i‖ ^ 2 := by
  let g (i j : ι) := ‖A i j‖ * ‖v j‖ ^ 2 / w j
  have hg (i j : ι) (hj : j ∈ s) : 0 ≤ g i j :=
    div_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)) (hw j hj).le
  have hfirst (i : ι) (hi : i ∈ s) :
      ‖∑ j ∈ s, A i j * v j‖ ^ 2 ≤ b i * w i * ∑ j ∈ s, g i j := by
    have htriangle := norm_sum_le s (fun j => A i j * v j)
    simp only [norm_mul] at htriangle
    apply (pow_le_pow_left₀ (norm_nonneg _) htriangle 2).trans
    apply (sum_sq_le_sum_mul_sum_of_sq_le_mul s (f := fun j => ‖A i j‖ * w j)
      (g := g i) (fun j hj => mul_nonneg (norm_nonneg _) (hw j hj).le)
      (fun j hj => hg i j hj) ?_).trans
    · exact mul_le_mul_of_nonneg_right (hrow i hi) (sum_nonneg fun j hj => hg i j hj)
    · intro j hj
      dsimp [g]
      apply le_of_eq
      field_simp [(hw j hj).ne']
  calc
    _ ≤ ∑ i ∈ s, b i * w i * ∑ j ∈ s, g i j := sum_le_sum hfirst
    _ = ∑ j ∈ s, (b j * ‖v j‖ ^ 2 / w j) * ∑ i ∈ s, ‖A j i‖ * w i := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro i hi
      by_cases haz : A i j = 0
      · simp [g, ← hsym i hi j hj, haz]
      · rw [← hsym i hi j hj, hlevel i hi j hj haz]
        dsimp [g]
        ring
    _ ≤ ∑ j ∈ s, (b j * ‖v j‖ ^ 2 / w j) * (b j * w j) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hrow j hj)
        (div_nonneg (mul_nonneg (hb j hj) (sq_nonneg _)) (hw j hj).le)
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      field_simp [(hw j hj).ne']

theorem sum_weighted_schur_sq {ι D : Type*} (sites : Finset ι) (labels : Finset D)
    (A : D → ι → ι → ℂ) (w : ι → ℝ) (b : D → ι → ℝ) (v : ι → ℂ)
    (hw : ∀ i ∈ sites, 0 < w i) (hb : ∀ d ∈ labels, ∀ i ∈ sites, 0 ≤ b d i)
    (hsym : ∀ d ∈ labels, ∀ i ∈ sites, ∀ j ∈ sites, ‖A d i j‖ = ‖A d j i‖)
    (hlevel : ∀ d ∈ labels, ∀ i ∈ sites, ∀ j ∈ sites, A d i j ≠ 0 → b d i = b d j)
    (hrow : ∀ d ∈ labels, ∀ i ∈ sites, ∑ j ∈ sites, ‖A d i j‖ * w j ≤ b d i * w i)
    {B : ℝ} (hdeg : ∀ i ∈ sites, v i ≠ 0 → ∑ d ∈ labels, (b d i) ^ 2 ≤ B) :
    ∑ d ∈ labels, ∑ i ∈ sites, ‖∑ j ∈ sites, A d i j * v j‖ ^ 2 ≤
      B * ∑ i ∈ sites, ‖v i‖ ^ 2 := by
  calc
    _ ≤ ∑ d ∈ labels, ∑ i ∈ sites, (b d i) ^ 2 * ‖v i‖ ^ 2 :=
      sum_le_sum fun d hd => weighted_schur_sq sites (A d) w (b d) v hw
        (hb d hd) (hsym d hd) (hlevel d hd) (hrow d hd)
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      apply sum_le_sum
      intro i hi
      rw [← sum_mul]
      by_cases hv : v i = 0
      · simp [hv]
      · exact mul_le_mul_of_nonneg_right (hdeg i hi hv) (sq_nonneg _)

theorem two_vector_block_test {T E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset T) (A : T → E →L[ℂ] E) (v₁ v₂ : T → E)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ s, ‖A t‖ ≤ K) :
    ‖∑ t ∈ s, inner ℂ (v₁ t) (A t (v₂ t))‖ ≤
      K * (Real.sqrt (∑ t ∈ s, ‖v₁ t‖ ^ 2) * Real.sqrt (∑ t ∈ s, ‖v₂ t‖ ^ 2)) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ t ∈ s, K * (‖v₁ t‖ * ‖v₂ t‖) := by
      apply sum_le_sum
      intro t ht
      apply (norm_inner_le_norm ..).trans
      calc
        _ ≤ ‖v₁ t‖ * (K * ‖v₂ t‖) :=
          mul_le_mul_of_nonneg_left ((A t).le_opNorm _ |>.trans
            (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _))) (norm_nonneg _)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt ..) hK

end AllScalesEPSElliott.DirectedSpectral

-- AllScalesEPSElliott.Stage2Elliott.GraphRows
namespace AllScalesEPSElliott.Stage2Graph.Data

open DirectedSpectral Finset Real
open scoped Classical
noncomputable section

def labelMatrix (G : Stage2Graph.Data) (j t : ℕ) (minus : Bool) (a : G.binPairs j → ℂ)
    (d : G.D) : Matrix (Fin G.M) (Fin G.M) ℂ :=
  ∑ e, if G.label j e = d then
      (if minus then minusPart (a e • G.forwardEdge j t e) else plusPart (a e • G.forwardEdge j t e))
    else 0

def level (G : Stage2Graph.Data) (t : ℕ) (d : G.D) (i : Fin G.M) : ℝ :=
  2*G.K*|centered d (blockSite t i.val)|

def schurWeight (G : Stage2Graph.Data) (t : ℕ) (i : Fin G.M) : ℝ :=
  sqrt (G.siteWeight (blockSite t i.val))

private theorem split_entry_bound {ι : Type*} (U : Matrix ι ι ℂ) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (minus : Bool) (i k : ι) :
    ‖(if minus then minusPart (z • U) else plusPart (z • U)) i k‖ ≤ ‖U i k‖ + ‖U k i‖ := by
  have H : ‖(z • U) i k‖ + ‖(z • U).conjTranspose i k‖ ≤ ‖U i k‖ + ‖U k i‖ := by
    simpa [Matrix.conjTranspose_apply, Matrix.smul_apply,norm_mul] using
      (add_le_add) (mul_le_of_le_one_left (norm_nonneg _) hz : ‖z‖*‖U i k‖ ≤ _)
        (mul_le_of_le_one_left (norm_nonneg _) hz : ‖z‖*‖U k i‖ ≤ _)
  cases minus
  · exact (norm_add_le _ _).trans H
  · simpa only [↓reduceIte,minusPart,Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_I,one_mul,
      Matrix.sub_apply] using (norm_sub_le ((z • U) i k) ((z • U).conjTranspose i k)).trans H

theorem labelMatrix_row (G : Stage2Graph.Data) {A : ℝ} (hA : G.Admissible A)
    (j t : ℕ) (minus : Bool) (a : G.binPairs j → ℂ) (ha : ∀ e, ‖a e‖ ≤ 1)
    (d : G.D) (i : Fin G.M) :
    ∑ k, ‖G.labelMatrix j t minus a d i k‖ * G.schurWeight t k ≤
      G.level t d i * G.schurWeight t i := by
  let B (e : G.binPairs j) := if G.label j e = d then
      (if minus then minusPart (a e • G.forwardEdge j t e) else plusPart (a e • G.forwardEdge j t e))
    else 0
  let n := blockSite t i.val
  have hw (k : Fin G.M) : 0 ≤ G.schurWeight t k := sqrt_nonneg _
  have hW := G.siteWeight_pos n
  have eBound (e : G.binPairs j) : ∑ k, ‖B e i k‖ * G.schurWeight t k ≤
      2*(G.rowPadding j d n e.val * |centered d n| * G.schurWeight t i) := by
    by_cases he : G.label j e = d
    · have hd : e.val.1 = d.val := congrArg Subtype.val he
      simp only [B,he,↓reduceIte]
      calc
        _ ≤ ∑ k, (‖G.forwardEdge j t e i k‖ + ‖G.forwardEdge j t e k i‖) * G.schurWeight t k :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (split_entry_bound _ _ (ha e) minus i k) (hw k)
        _ ≤ _ := by
          simp_rw [add_mul,sum_add_distrib]
          have hf := G.edge_orientation_row hA j t e i false
          have hb := G.edge_orientation_row hA j t e i true
          change (∑ k, ‖G.forwardEdge j t e i k‖*G.schurWeight t k) ≤
            G.rowPadding j e.val.1 n e.val * |centered e.val.1 n| * G.schurWeight t i at hf
          change (∑ k, ‖G.forwardEdge j t e k i‖*G.schurWeight t k) ≤
            G.rowPadding j e.val.1 n e.val * |centered e.val.1 n| * G.schurWeight t i at hb
          rw [hd] at hf hb
          linarith only [hf,hb]
    · have hd : e.val.1 ≠ d.val := fun hh => he (Subtype.ext hh)
      simp [B,he,rowPadding,hd]
  change (∑ k, ‖(∑ e, B e) i k‖ * G.schurWeight t k) ≤ _
  simp only [Matrix.sum_apply]
  calc
    _ ≤ ∑ k, (∑ e, ‖B e i k‖) * G.schurWeight t k :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (norm_sum_le ..) (hw k)
    _ = ∑ e, ∑ k, ‖B e i k‖*G.schurWeight t k := by simp_rw [sum_mul]; rw [sum_comm]
    _ ≤ _ := (sum_le_sum (fun e _ => eBound e)).trans (by
      rw [← mul_sum,← sum_mul,← sum_mul,sum_coe_sort]
      have hp := G.rowPadding_sum hA j d n
      change _ ≤ (2*G.K*|centered d n|) * G.schurWeight t i
      linarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp (abs_nonneg (centered d n))) (hw i)])

theorem labelMatrix_level (G : Stage2Graph.Data) (j t : ℕ) (minus : Bool)
    (a : G.binPairs j → ℂ) (d : G.D) (i k : Fin G.M)
    (h : G.labelMatrix j t minus a d i k ≠ 0) : G.level t d i = G.level t d k := by
  by_contra hh
  apply h
  simp only [labelMatrix,Matrix.sum_apply]
  apply sum_eq_zero
  intro e _
  by_cases he : G.label j e = d
  · have hd : e.val.1 = d.val := congrArg Subtype.val he
    have heq (i k : Fin G.M) (H : G.forwardEdge j t e i k ≠ 0) : G.level t d i = G.level t d k := by
      have he' := (G.forward_edge_active H).1
      unfold level
      rw [he',← hd,G.centered_at_arrival]
    have hf : G.forwardEdge j t e i k = 0 := by_contra fun hn => hh (heq i k hn)
    have hr : G.forwardEdge j t e k i = 0 := by_contra fun hn => hh (heq k i hn).symm
    cases minus <;> simp [he,minusPart,plusPart,Matrix.conjTranspose_apply,hf,hr]
  · simp [he]

theorem level_le (G : Stage2Graph.Data) (t : ℕ) (d : G.D) (i : Fin G.M) :
    G.level t d i ≤ 2*G.K := mul_le_of_le_one_right (by unfold K; positivity) (abs_centered_le_one ..)

theorem level_sum_sq (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (hW : 0 < G.W) (t : ℕ) (i : Fin G.M) (hi : (degree G.P (blockSite t i.val):ℝ) ≤ 6*G.W*G.J) :
    ∑ d : G.D, (G.level t d i)^2 ≤ (2*G.K)^2*(8*G.W)^G.J := by
  simp only [level,mul_pow,sq_abs,← mul_sum]
  rw [sum_coe_sort G.D (fun d => (centered d (blockSite t i.val))^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [mul_pow] using G.centered_sq_degree ha hW _ hi

end
end AllScalesEPSElliott.Stage2Graph.Data
