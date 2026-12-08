import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Harmonic.Bounds

section
namespace Erdos408
open Finset Real
noncomputable section
def roughWeight (x: ℝ) (j e: ℕ): ℝ :=
  1 / (dampedDensity x j * Real.log e)
def sideProd (c₁: ℝ) (F: Finset (Finset ℕ)) (d u: ℕ): ℝ :=
  ∏ g ∈ F, (1 - sideAlpha c₁ g d * ell (primeCount g u))
def freeFactorSum (x γ c₁: ℝ) (j' X: ℕ) (F: Finset (Finset ℕ)): ℝ :=
  ∑ d ∈ (Icc 1 X).filter (· ∈ Nat.factoredNumbers (candidatePrimes x)),
    ∑ e ∈ Fintype.piFinset (fun _ : Fin j' => Icc 1 X),
      (∏ i, coreFactor x γ (j' + 1) (e i)) *
        ∑ a ∈ Ioc ⌊x ^ γ⌋₊ (X / ((∏ i, e i) * d)),
          (if ∀ p ∈ primesIcc 2 (proxyCutoff x), ¬ p ∣ a then roughWeight x (j' + 1) a else 0) *
            sideProd c₁ F d (a * ((∏ i, e i) * d) - 1)
lemma forall_primeFactors_lt_iff {Y: ℝ} {a: ℕ} (ha: a ≠ 0) :
    (∀ p ∈ a.primeFactors, Y < p) ↔ ∀ p ∈ primesIcc 2 Y, ¬ p ∣ a := by
  constructor
  · intro h p hp hpa
    obtain ⟨hpr, -, hpY⟩ := mem_primesIcc.1 hp
    have := h p (Nat.mem_primeFactors.2 ⟨hpr, hpa, ha⟩)
    linarith
  · intro h p hp
    obtain ⟨hpr, hpa, -⟩ := Nat.mem_primeFactors.1 hp
    by_contra hY
    push Not at hY
    exact h p (mem_primesIcc.2 ⟨hpr, by exact_mod_cast hpr.two_le, hY⟩) hpa
lemma primeCount_keepPrimes_of_subset {g P: Finset ℕ} (hgP: g ⊆ P) (hg: ∀ p ∈ g, p.Prime)
    {n : ℕ} (hn : n ≠ 0) : primeCount g (keepPrimes P n) = primeCount g n := by
  unfold primeCount
  congr 1
  refine filter_congr fun p hp => ?_
  rw [(hg p hp).dvd_iff_one_le_factorization (keepPrimes_ne_zero P n),
    (hg p hp).dvd_iff_one_le_factorization hn, factorization_keepPrimes,
    Finsupp.filter_apply_pos _ _ (hgP hp)]
lemma sideAlpha_congr {c₁: ℝ} {g: Finset ℕ} {m n: ℕ} (h: primeCount g m = primeCount g n) :
    sideAlpha c₁ g m = sideAlpha c₁ g n := by
  unfold sideAlpha
  rw [markedWeight_singleton, markedWeight_singleton]
  simp only [id, h]
lemma sideAlpha_mem_of_mass {c₁: ℝ} (hc₁: 0 ≤ c₁) (hc₁' : c₁ ≤ 1 / 4) {g: Finset ℕ}
    (hV : 1 / 2 ≤ harmonicMass g) (d : ℕ) : 0 ≤ sideAlpha c₁ g d ∧ sideAlpha c₁ g d ≤ 1 := by
  obtain ⟨h1, h2⟩ := markedWeight_half_mem hV d
  have hθ := chernoffTheta_pos
  have hθ1 := chernoffTheta_le_one
  unfold sideAlpha
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by linarith)]
  calc chernoffTheta * c₁ * markedWeight {g} (1 / 2) id d ≤ 1 * (1 / 4) * 2 := by gcongr
    _ ≤ harmonicMass g := by linarith
lemma sideProd_nonneg {c₁: ℝ} (hc₁: 0 ≤ c₁) (hc₁' : c₁ ≤ 1 / 4) {F: Finset (Finset ℕ)}
    (hV : ∀ g ∈ F, 1 / 2 ≤ harmonicMass g) (d u : ℕ) : 0 ≤ sideProd c₁ F d u :=
  prod_nonneg fun g hg => by
    obtain ⟨h1, h2⟩ := sideAlpha_mem_of_mass hc₁ hc₁' (hV g hg) d
    have := ell_le_one (primeCount g u)
    nlinarith
lemma sum_piFinset_succ (I: Finset ℕ) (n: ℕ) (f: (Fin (n + 1) → ℕ) → ℝ) :
    ∑ e ∈ Fintype.piFinset (fun _ : Fin (n + 1) => I), f e =
      ∑ a ∈ I, ∑ e' ∈ Fintype.piFinset (fun _ : Fin n => I), f (Fin.cons a e') := by
  have h := Finset.filter_piFinset_eq_map_consEquiv (S := fun _ : Fin (n + 1) => I)
    (fun _ => True)
  rw [filter_true_of_mem (fun _ _ => trivial), filter_true_of_mem (fun _ _ => trivial)] at h
  rw [h, sum_map, sum_product]
  rfl
lemma failureProb_le_sideProd {c₁ c₂ x: ℝ} (hc₁: 0 ≤ c₁) (hc₁' : c₁ ≤ 1 / 4)
    (hV : ∀ g ∈ candidateGroups x, 1 / 2 ≤ harmonicMass g) (w : ℕ) :
    failureProb c₁ c₂ x w ≤ Real.exp (c₂ * logLog x) *
      (sideProd c₁ (smallGroups x) (w + 1) w + sideProd c₁ (bigGroups x) (w + 1) w) := by
  have hs : ∀ g ∈ candidateGroups x, 0 ≤ successCoin c₁ g w ∧ successCoin c₁ g w ≤ 1 :=
    fun g hg => successCoin_mem hc₁ hc₁' (hV g hg) w
  refine (failureProb_le_exp_mul hs).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  have hZ : ∀ F ⊆ candidateGroups x, ∏ g ∈ F, (1 - chernoffTheta * successCoin c₁ g w) ≤
      sideProd c₁ F (w + 1) w := by
    intro F hF
    refine prod_le_prod₀ (fun g hg => ?_) fun g hg => ?_
    · have := (hs g (hF hg)).2
      have := chernoffTheta_le_one
      have := chernoffTheta_pos
      nlinarith [(hs g (hF hg)).1]
    · have hVg := hV g (hF hg)
      exact one_sub_mul_successCoin_le hc₁ (by linarith) w
  exact add_le_add (hZ _ subset_union_left) (hZ _ subset_union_right)
lemma sum_proxyCore_mul_sideProd_le {x γ c₁: ℝ} (hc₁: 0 ≤ c₁) (hc₁' : c₁ ≤ 1 / 4)
    (hγ : 1 ≤ x ^ γ) (hV : ∀ g ∈ candidateGroups x, 1 / 2 ≤ harmonicMass g) {j : ℕ}
    (hj : 1 ≤ j) {F : Finset (Finset ℕ)} (hF : F ⊆ candidateGroups x) (M : ℕ) :
    ∑ w ∈ Icc 1 M, proxyCore x γ j (w + 1) * sideProd c₁ F (w + 1) w ≤
      ∑ d ∈ (Icc 1 (M + 1)).filter (· ∈ Nat.factoredNumbers (candidatePrimes x)),
        ∑ e ∈ Fintype.piFinset (fun _ : Fin j => Icc 1 (M + 1)),
          (∏ i, coreFactor x γ j (e i)) *
            (if d * ∏ i, e i ≤ M + 1 then sideProd c₁ F d (d * ∏ i, e i - 1) else 0) := by
  classical
  set P := candidatePrimes x
  set D := (Icc 1 (M + 1)).filter (· ∈ Nat.factoredNumbers P)
  set I := Icc 1 (M + 1)
  set f : ℕ × (Fin j → ℕ) → ℝ := fun t => (∏ i, coreFactor x γ j (t.2 i)) *
    (if t.1 * ∏ i, t.2 i ≤ M + 1 then sideProd c₁ F t.1 (t.1 * ∏ i, t.2 i - 1) else 0)
  have hFV : ∀ g ∈ F, 1 / 2 ≤ harmonicMass g := fun g hg => hV g (hF hg)
  have hf0 : ∀ t, 0 ≤ f t := fun t => mul_nonneg
    (prod_nonneg fun i _ => coreFactor_nonneg hj hγ _)
    (by split_ifs; exacts [sideProd_nonneg hc₁ hc₁' hFV _ _, le_rfl])
  have hgP : ∀ g ∈ F, g ⊆ P := fun g hg p hp => mem_biUnion.2 ⟨g, hF hg, hp⟩
  have hgpr : ∀ g ∈ F, ∀ p ∈ g, p.Prime := fun g hg p hp =>
    prime_of_mem_candidatePrimes (hgP g hg hp)
  set Sw := (Icc 1 M).sigma fun w => Nat.finMulAntidiag j (stripPrimes P (w + 1))
  have hlhs : ∑ w ∈ Icc 1 M, proxyCore x γ j (w + 1) * sideProd c₁ F (w + 1) w =
      ∑ t ∈ Sw, (∏ i, coreFactor x γ j (t.2 i)) * sideProd c₁ F (t.1 + 1) t.1 := by
    rw [sum_sigma]
    refine sum_congr rfl fun w _ => ?_
    rw [proxyCore, sum_mul]
    rfl
  set φ : (Σ _ : ℕ, Fin j → ℕ) → ℕ × (Fin j → ℕ) := fun t => (keepPrimes P (t.1 + 1), t.2)
  have hφ : ∀ t ∈ Sw, keepPrimes P (t.1 + 1) * ∏ i, t.2 i = t.1 + 1 := by
    intro t ht
    obtain ⟨-, he⟩ := mem_sigma.1 ht
    rw [Nat.prod_eq_of_mem_finMulAntidiag he, mul_comm, stripPrimes_mul_keepPrimes P (by omega)]
  have hinj : Set.InjOn φ Sw := by
    intro t ht t' ht' h
    simp only [φ, Prod.mk.injEq] at h
    have h1 : t.1 + 1 = t'.1 + 1 := by rw [← hφ t ht, ← hφ t' ht', h.1, h.2]
    exact Sigma.ext (by omega) (heq_of_eq h.2)
  have hmaps : ∀ t ∈ Sw, φ t ∈ D ×ˢ Fintype.piFinset (fun _ : Fin j => I) := by
    intro t ht
    obtain ⟨hw, he⟩ := mem_sigma.1 ht
    have hw' := mem_Icc.1 hw
    have hkd : keepPrimes P (t.1 + 1) ∣ t.1 + 1 := ⟨stripPrimes P (t.1 + 1), by
      rw [mul_comm, stripPrimes_mul_keepPrimes P (by omega)]⟩
    have hsd : stripPrimes P (t.1 + 1) ∣ t.1 + 1 := ⟨keepPrimes P (t.1 + 1), by
      rw [stripPrimes_mul_keepPrimes P (by omega)]⟩
    refine mem_product.2 ⟨mem_filter.2 ⟨mem_Icc.2 ⟨Nat.pos_of_ne_zero (keepPrimes_ne_zero _ _),
      (Nat.le_of_dvd (by omega) hkd).trans (by omega)⟩, ?_⟩, Fintype.mem_piFinset.2 fun i => ?_⟩
    · exact Nat.mem_factoredNumbers_of_primeFactors_subset (keepPrimes_ne_zero _ _)
        fun p hp => mem_of_mem_primeFactors_keepPrimes hp
    · exact mem_Icc.2 ⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_finMulAntidiag he i),
        (Nat.le_of_dvd (by omega) ((Nat.dvd_of_mem_finMulAntidiag he i).trans hsd)).trans
          (by omega)⟩
  have hval : ∀ t ∈ Sw, (∏ i, coreFactor x γ j (t.2 i)) * sideProd c₁ F (t.1 + 1) t.1 =
      f (φ t) := by
    intro t ht
    have h1 := hφ t ht
    have hw := (mem_Icc.1 (mem_sigma.1 ht).1).2
    simp only [f, φ, h1, show t.1 + 1 ≤ M + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
    congr 1
    unfold sideProd
    refine prod_congr rfl fun g hg => ?_
    rw [sideAlpha_congr (primeCount_keepPrimes_of_subset (hgP g hg) (hgpr g hg) (by omega))]
  rw [hlhs, sum_congr rfl hval, ← sum_image (f := f) hinj]
  refine (sum_le_sum_of_subset_of_nonneg (t := D ×ˢ Fintype.piFinset (fun _ : Fin j => I))
    (fun s hs => by obtain ⟨t, ht, rfl⟩ := mem_image.1 hs; exact hmaps t ht)
    fun s _ _ => hf0 s).trans (le_of_eq ?_)
  rw [sum_product]
lemma sum_tuples_eq_freeFactorSum {x γ c₁: ℝ} (hγ: 0 ≤ x ^ γ) (j' X: ℕ)
    (F : Finset (Finset ℕ)) :
    ∑ d ∈ (Icc 1 X).filter (· ∈ Nat.factoredNumbers (candidatePrimes x)),
        ∑ e ∈ Fintype.piFinset (fun _ : Fin (j' + 1) => Icc 1 X),
          (∏ i, coreFactor x γ (j' + 1) (e i)) *
            (if d * ∏ i, e i ≤ X then sideProd c₁ F d (d * ∏ i, e i - 1) else 0) =
      freeFactorSum x γ c₁ j' X F := by
  unfold freeFactorSum
  refine sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (mem_Icc.1 (mem_filter.1 hd).1).1
  rw [sum_piFinset_succ, sum_comm]
  refine sum_congr rfl fun e he => ?_
  have hr1 : 1 ≤ ∏ i, e i := by
    rw [Nat.one_le_iff_ne_zero, prod_ne_zero_iff]
    exact fun i _ => by have := (mem_Icc.1 (Fintype.mem_piFinset.1 he i)).1; omega
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  generalize ∏ i, e i = r at hr1 ⊢
  have hrd : 0 < r * d := Nat.mul_pos (by omega) (by omega)
  rw [mul_sum]
  have hsub : Ioc ⌊x ^ γ⌋₊ (X / (r * d)) ⊆ Icc 1 X := by
    intro a ha
    obtain ⟨h1, h2⟩ := mem_Ioc.1 ha
    exact mem_Icc.2 ⟨by omega, h2.trans (Nat.div_le_self _ _)⟩
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun a ha => ?_
    obtain ⟨h1, h2⟩ := mem_Ioc.1 ha
    have hxa : x ^ γ < a := (Nat.floor_lt hγ).1 h1
    have hle : d * (a * r) ≤ X := by
      have := (Nat.le_div_iff_mul_le hrd).1 h2
      calc d * (a * r) = a * (r * d) := by ring
        _ ≤ X := this
    have heq : d * (a * r) - 1 = a * (r * d) - 1 := by ring_nf
    rw [ite_eq_left hle, heq]
    by_cases hr : ∀ p ∈ primesIcc 2 (proxyCutoff x), ¬ p ∣ a
    · have hr' := (forall_primeFactors_lt_iff (Y := proxyCutoff x) (by omega)).2 hr
      rw [coreFactor, ite_eq_left ⟨hxa, hr'⟩, ite_eq_left hr, roughWeight]
      ring
    · have hr' : ¬ (x ^ γ < a ∧ ∀ p ∈ a.primeFactors, proxyCutoff x < p) := fun h =>
        hr ((forall_primeFactors_lt_iff (by omega)).1 h.2)
      rw [coreFactor, ite_eq_right hr', ite_eq_right hr]
      ring
  · intro a ha hna
    rw [mem_Ioc, not_and_or] at hna
    rcases hna with h | h
    · have : ¬ (x ^ γ < a ∧ ∀ p ∈ a.primeFactors, proxyCutoff x < p) := fun h' =>
        h ((Nat.floor_lt hγ).2 h'.1)
      rw [coreFactor, ite_eq_right this]
      ring
    · have : ¬ d * (a * r) ≤ X := by
        intro h'
        apply h
        rw [Nat.le_div_iff_mul_le hrd]
        calc a * (r * d) = d * (a * r) := by ring
          _ ≤ X := h'
      rw [ite_eq_right this]
      ring
theorem sum_proxyCoeff_mul_failureProb_le {x γ c₁ c₂ κ: ℝ} (hc₁: 0 ≤ c₁) (hc₁' : c₁ ≤ 1 / 4)
    (hγ : 1 ≤ x ^ γ) (hV : ∀ g ∈ candidateGroups x, 1 / 2 ≤ harmonicMass g) (j' : ℕ) :
    ∑ w ∈ Icc 1 ⌊κ * x⌋₊ with x / κ ≤ ((w : ℕ) : ℝ),
        proxyCoeff x γ (j' + 1) (w + 1) * failureProb c₁ c₂ x w ≤
      Real.exp (c₂ * logLog x) * (freeFactorSum x γ c₁ j' (⌊κ * x⌋₊ + 1) (smallGroups x) +
        freeFactorSum x γ c₁ j' (⌊κ * x⌋₊ + 1) (bigGroups x)) := by
  set M := ⌊κ * x⌋₊
  have hj : 1 ≤ j' + 1 := by omega
  have hs : ∀ w, ∀ g ∈ candidateGroups x, 0 ≤ successCoin c₁ g w ∧ successCoin c₁ g w ≤ 1 :=
    fun w g hg => successCoin_mem hc₁ hc₁' (hV g hg) w
  have hF0 : ∀ w, 0 ≤ failureProb c₁ c₂ x w := fun w => failureProb_nonneg (hs w)
  have hG0 : ∀ v, 0 ≤ proxyCore x γ (j' + 1) v := proxyCore_nonneg hj hγ
  have hAG : ∀ w, proxyCoeff x γ (j' + 1) (w + 1) ≤ proxyCore x γ (j' + 1) (w + 1) := by
    intro w
    rw [proxyCoeff_eq x γ _ (by omega)]
    exact mul_le_of_le_one_right (hG0 _) (allocationFactor_le_one x hj _)
  have hA0 : ∀ w, 0 ≤ proxyCoeff x γ (j' + 1) (w + 1) := by
    intro w
    rw [proxyCoeff_eq x γ _ (by omega)]
    exact mul_nonneg (hG0 _) (allocationFactor_nonneg x _ _)
  have hFV : ∀ F ⊆ candidateGroups x, ∀ g ∈ F, 1 / 2 ≤ harmonicMass g :=
    fun F hF g hg => hV g (hF hg)
  calc ∑ w ∈ Icc 1 M with x / κ ≤ ((w : ℕ) : ℝ),
        proxyCoeff x γ (j' + 1) (w + 1) * failureProb c₁ c₂ x w
      ≤ ∑ w ∈ Icc 1 M, proxyCoeff x γ (j' + 1) (w + 1) * failureProb c₁ c₂ x w :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ =>
          mul_nonneg (hA0 w) (hF0 w)
    _ ≤ ∑ w ∈ Icc 1 M, proxyCore x γ (j' + 1) (w + 1) * (Real.exp (c₂ * logLog x) *
          (sideProd c₁ (smallGroups x) (w + 1) w + sideProd c₁ (bigGroups x) (w + 1) w)) :=
        sum_le_sum fun w _ => mul_le_mul (hAG w) (failureProb_le_sideProd hc₁ hc₁' hV w)
          (hF0 w) (hG0 _)
    _ = Real.exp (c₂ * logLog x) *
          (∑ w ∈ Icc 1 M, proxyCore x γ (j' + 1) (w + 1) * sideProd c₁ (smallGroups x) (w + 1) w +
            ∑ w ∈ Icc 1 M,
              proxyCore x γ (j' + 1) (w + 1) * sideProd c₁ (bigGroups x) (w + 1) w) := by
        rw [← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun w _ => by ring
    _ ≤ _ := by
        gcongr
        · rw [← sum_tuples_eq_freeFactorSum (by linarith)]
          exact sum_proxyCore_mul_sideProd_le hc₁ hc₁' hγ hV hj subset_union_left M
        · rw [← sum_tuples_eq_freeFactorSum (by linarith)]
          exact sum_proxyCore_mul_sideProd_le hc₁ hc₁' hγ hV hj subset_union_right M
end
end Erdos408
end

section
namespace Erdos408
open Finset Real
noncomputable section
def loneFactor (c₁: ℝ) (F: Finset (Finset ℕ)) (d: ℕ): ℝ :=
  ∏ g ∈ F, (1 - chernoffTheta * c₁ / 5 * (if primeCount g d = 1 then 1 else 0))
lemma prod_model_le_loneFactor {F: Finset (Finset ℕ)} (hF: ∀ g ∈ F, SideGroup g) {c₁: ℝ}
    (hc₁ : 0 ≤ c₁) (hc₁' : c₁ ≤ 1 / 4) {c d : ℕ} (hcd : ∀ g ∈ F, ∀ p ∈ g, p ∣ c ↔ p ∣ d) :
    ∏ g ∈ F, (1 - sideAlpha c₁ g d * (∑ p ∈ g, modelWeight c p -
      ∑ K ∈ g.powersetCard 2, ∏ p ∈ K, modelWeight c p)) ≤ loneFactor c₁ F d :=
  prod_le_prod₀ (fun g hg => ((hF g hg).one_sub_sideAlpha_mul_le hc₁ hc₁' (hcd g hg)).1)
    fun g hg => ((hF g hg).one_sub_sideAlpha_mul_le hc₁ hc₁' (hcd g hg)).2
lemma prod_model_abs_le {F: Finset (Finset ℕ)} (hF: ∀ g ∈ F, SideGroup g) {c₁: ℝ}
    (hc₁ : 0 ≤ c₁) (hc₁' : c₁ ≤ 1 / 4) (d c : ℕ) :
    ∏ g ∈ F, (1 + |sideAlpha c₁ g d| * (∑ p ∈ g, modelWeight c p +
      ∑ K ∈ g.powersetCard 2, ∏ p ∈ K, modelWeight c p)) ≤ (5 / 2) ^ F.card := by
  rw [← prod_const]
  refine prod_le_prod₀ (fun g hg => ?_) fun g hg => ?_
  · have h0 : 0 ≤ sideModelAbs g c := add_nonneg (sum_nonneg ((hF g hg).modelWeight_nonneg _))
      (sum_nonneg fun K hK => prod_nonneg fun p hp =>
        (hF g hg).modelWeight_nonneg _ p ((mem_powersetCard.1 hK).1 hp))
    have := mul_nonneg (abs_nonneg (sideAlpha c₁ g d)) h0
    unfold sideModelAbs at this
    linarith
  · obtain ⟨h1, h2⟩ := (hF g hg).sideAlpha_mem hc₁ hc₁' d
    have h3 : 0 ≤ sideModelAbs g c := add_nonneg (sum_nonneg ((hF g hg).modelWeight_nonneg _))
      (sum_nonneg fun K hK => prod_nonneg fun p hp =>
        (hF g hg).modelWeight_nonneg _ p ((mem_powersetCard.1 hK).1 hp))
    have h5 := mul_le_mul h2 ((hF g hg).sideModelAbs_le c) h3 (by norm_num)
    unfold sideModelAbs at h5
    rw [abs_of_nonneg h1]
    linarith
theorem sum_free_le (S: Finset ℕ) (hS: ∀ p ∈ S, p.Prime) {F: Finset (Finset ℕ)}
    (hF : ∀ g ∈ F, SideGroup g) (hFS : ∀ g ∈ F, g ⊆ S)
    (hdisj : (F : Set (Finset ℕ)).PairwiseDisjoint id) {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hc₁' : c₁ ≤ 1 / 4) {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hrS : ∀ p ∈ S, ¬ p ∣ r) (R : ℕ)
    {A B : ℕ} (hA : 1 ≤ A) {w : ℕ → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw : ∀ e, A < e → w (e + 1) ≤ w e) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ e ∈ Ioc A B, w (A + 1) ≤ K * w e)
    (hδ : 2 * (∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p) * K /
      ∏ p ∈ S, (1 - (1 : ℝ) / p) ≤ 1 / 2) :
    ∑ a ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ a then w a else 0) * sideProd c₁ F d (a * (r * d) - 1) ≤
      (∑ a ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ a then w a else 0)) *
          (loneFactor c₁ F d + 8 * (∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p) * K /
            (∏ p ∈ S, (1 - (1 : ℝ) / p)) * (5 / 2) ^ F.card) +
        4 * ((S.powerset.filter (·.card ≤ R + 1)).card : ℝ) * w (A + 1) *
          ∏ g ∈ F, ((lowSubsets g).card : ℝ) := by
  set ε := ∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p
  set Pi := ∏ p ∈ S, (1 - (1 : ℝ) / p)
  set N := ((S.powerset.filter (·.card ≤ R + 1)).card : ℝ)
  set S0 := ∑ a ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ a then w a else 0)
  have hε0 : 0 ≤ ε := sum_nonneg fun u _ => prod_nonneg fun p _ => by positivity
  have hPi0 : 0 < Pi := prod_pos fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    have : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hS00 : 0 ≤ S0 := sum_nonneg fun a _ => by split_ifs <;> simp [hw0 a]
  have hcard0 : 0 ≤ ∏ g ∈ F, ((lowSubsets g).card : ℝ) := prod_nonneg fun _ _ => by positivity
  have hE0 : 0 ≤ 4 * N * w (A + 1) := mul_nonneg (by positivity) (hw0 _)
  have hδ0 : 0 ≤ 8 * ε * K / Pi := by positivity
  have hloneF0 : 0 ≤ loneFactor c₁ F d := prod_nonneg fun g _ => by
    have := chernoffTheta_le_one
    have := chernoffTheta_pos
    split_ifs <;> nlinarith
  by_cases hAB : A ≤ B
  swap
  · rw [Ioc_eq_empty (by omega), sum_empty]
    positivity
  have hrd : 1 ≤ r * d := one_le_mul hr hd
  have hstar : ∀ U ⊆ S, (∀ p ∈ U, ¬ p ∣ r * d) →
      |∑ e ∈ Ioc A B, (if (∀ p ∈ S, ¬ p ∣ e) ∧ ∀ p ∈ U, e * (r * d) ≡ 1 [MOD p] then w e else 0) -
          S0 / ∏ p ∈ U, ((p : ℝ) - 1)| ≤
        8 * ε * K / Pi * (S0 / ∏ p ∈ U, ((p : ℝ) - 1)) + 4 * N * w (A + 1) := fun U hU hc =>
    abs_weighted_cong_sub_le S U hS hU hc R hAB (fun e _ => hw0 e) hw hK0 hK hδ
  have hF' := sum_rough_mul_prod_le S hS F hFS hdisj (fun g => sideAlpha c₁ g d)
    (fun g hg => by
      obtain ⟨h1, h2⟩ := (hF g hg).sideAlpha_mem hc₁ hc₁' d
      rw [abs_le]
      constructor <;> linarith) hrd hA hw0 hE0 hstar
  simp only [sideProd]
  beta_reduce at hF'
  refine hF'.trans ?_
  have hcd : ∀ g ∈ F, ∀ p ∈ g, p ∣ r * d ↔ p ∣ d := by
    intro g hg p hp
    refine ⟨fun h => ?_, fun h => dvd_mul_of_dvd_right h r⟩
    rcases (Nat.Prime.dvd_mul (hS p (hFS g hg hp))).1 h with h | h
    · exact absurd h (hrS p (hFS g hg hp))
    · exact h
  have hmodel := prod_model_le_loneFactor hF hc₁ hc₁' hcd
  have habs := prod_model_abs_le hF hc₁ hc₁' d (r * d)
  have h1 := mul_le_mul_of_nonneg_left hmodel hS00
  have h2 := mul_le_mul_of_nonneg_left habs (mul_nonneg hδ0 hS00)
  refine (add_le_add (add_le_add h1 h2) le_rfl).trans (le_of_eq ?_)
  ring
lemma sum_rough_weight_le (S: Finset ℕ) (hS: ∀ p ∈ S, p.Prime) (R: ℕ) {A B: ℕ}
    {w : ℕ → ℝ} {W : ℝ} (hwW : ∀ e ∈ Ioc A B, w e ≤ W) (hW : 0 ≤ W) :
    ∑ a ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ a then w a else 0) ≤
      W * ((B : ℝ) * (∏ p ∈ S, (1 - (1 : ℝ) / p) +
          2 * ∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p) +
        ((S.powerset.filter (·.card ≤ R + 1)).card : ℝ)) := by
  by_cases hAB : A ≤ B
  swap
  · rw [Ioc_eq_empty (by omega), sum_empty]
    have : 0 ≤ ∏ p ∈ S, (1 - (1 : ℝ) / p) := prod_nonneg fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
      have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have : 0 ≤ ∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p :=
      sum_nonneg fun u _ => prod_nonneg fun p _ => by positivity
    positivity
  have h := abs_card_rough_cong_sub_le S ∅ hS (empty_subset S) (c := 1) (by simp) R hAB
  simp only [prod_empty, div_one, notMem_empty, IsEmpty.forall_iff, implies_true, and_true] at h
  have hcount := (abs_le.1 h).2
  have hle : ∑ a ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ a then w a else 0) ≤
      W * (((Ioc A B).filter fun e => ∀ p ∈ S, ¬ p ∣ e).card : ℝ) := by
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, mul_sum, sum_filter]
    refine sum_le_sum fun a ha => ?_
    split_ifs
    · rw [mul_one]
      exact hwW a ha
    · exact le_rfl
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ hW)
  have hB : (B : ℝ) - A ≤ B := by linarith [(Nat.cast_nonneg A : (0 : ℝ) ≤ A)]
  have hBA : 0 ≤ (B : ℝ) - A := by
    rw [sub_nonneg]
    exact_mod_cast hAB
  have hPi : 0 ≤ ∏ p ∈ S, (1 - (1 : ℝ) / p) := prod_nonneg fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hε : 0 ≤ ∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p :=
    sum_nonneg fun u _ => prod_nonneg fun p _ => by positivity
  have := mul_le_mul_of_nonneg_right hB (add_nonneg hPi (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε))
  nlinarith
end
end Erdos408
end

section
namespace Erdos408
open Finset Real
noncomputable section
lemma sum_local_le {g: Finset ℕ} (hg: SideGroup g) {X: ℕ} (hgX: ∀ p ∈ g, p ≤ X) {β: ℝ}
    (hβ : 0 ≤ β) :
    ∑ m ∈ (Icc 1 X).filter (· ∈ Nat.factoredNumbers g),
        (1 - β * (if primeCount g m = 1 then 1 else 0)) * (1 / (m : ℝ)) ≤
      (1 - β / 15) * ∏ p ∈ g, (1 - (1 : ℝ) / p)⁻¹ := by
  set Dg := (Icc 1 X).filter (· ∈ Nat.factoredNumbers g)
  have hgf : g.filter Nat.Prime = g := filter_true_of_mem hg.prime
  set Eg := ∏ p ∈ g, (1 - (1 : ℝ) / p)⁻¹
  have hsum : ∑ m ∈ Dg, (1 : ℝ) / m ≤ Eg := by
    have := sum_inv_le_prod_of_factored g Dg fun n hn => (mem_filter.1 hn).2
    rwa [hgf] at this
  have hgD : g ⊆ Dg.filter (fun m => primeCount g m = 1) := by
    intro p hp
    have hpr := hg.prime p hp
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 ⟨hpr.one_lt.le, hgX p hp⟩,
      Nat.mem_factoredNumbers_of_primeFactors_subset hpr.ne_zero (by
        rw [hpr.primeFactors]; exact singleton_subset_iff.2 hp)⟩, ?_⟩
    unfold primeCount
    rw [card_eq_one]
    refine ⟨p, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hp, dvd_rfl⟩, fun q hq => ?_⟩⟩
    obtain ⟨hq, hqp⟩ := mem_filter.1 hq
    exact (Nat.prime_dvd_prime_iff_eq (hg.prime q hq) hpr).1 hqp
  have hlone : harmonicMass g ≤
      ∑ m ∈ Dg, (if primeCount g m = 1 then 1 else 0) * (1 / (m : ℝ)) := by
    have : ∑ m ∈ Dg, (if primeCount g m = 1 then 1 else 0) * (1 / (m : ℝ)) =
        ∑ m ∈ Dg.filter (fun m => primeCount g m = 1), (1 : ℝ) / m := by
      rw [Finset.sum_filter (fun m => primeCount g m = 1) (fun m => (1 : ℝ) / m)]
      exact sum_congr rfl fun m _ => by split_ifs <;> simp
    rw [this]
    exact sum_le_sum_of_subset_of_nonneg hgD fun m _ _ => by positivity
  have hE : Eg ≤ 15 / 2 := by
    have h1 := prod_inv_one_sub_le_exp g
    rw [hgf] at h1
    have h2 : Real.exp (2 * ∑ p ∈ g, (1 : ℝ) / p) ≤ Real.exp 2 := by
      refine exp_le_exp.2 ?_
      have := hg.mass_le
      unfold harmonicMass at this
      linarith
    have h3 : Real.exp 2 < 15 / 2 := by
      have := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      nlinarith [exp_pos 1]
    linarith
  have hV := hg.mass_ge
  calc ∑ m ∈ Dg, (1 - β * (if primeCount g m = 1 then 1 else 0)) * (1 / (m : ℝ))
      = ∑ m ∈ Dg, (1 : ℝ) / m -
          β * ∑ m ∈ Dg, (if primeCount g m = 1 then 1 else 0) * (1 / (m : ℝ)) := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun m _ => by ring
    _ ≤ Eg - β * harmonicMass g := by
        have := mul_le_mul_of_nonneg_left hlone hβ
        linarith
    _ ≤ (1 - β / 15) * Eg := by nlinarith
theorem sum_loneFactor_div_le {x: ℝ} (hx: 1 ≤ Real.log x)
    (hg : ∀ g ∈ candidateGroups x, SideGroup g) {F : Finset (Finset ℕ)}
    (hF : F ⊆ candidateGroups x) {X : ℕ} (hX : ∀ p ∈ candidatePrimes x, p ≤ X) {c₁ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₁' : c₁ ≤ 1 / 4) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∑ d ∈ (Icc 1 X).filter (· ∈ Nat.factoredNumbers (candidatePrimes x)),
        (loneFactor c₁ F d + δ) / d ≤
      (∏ p ∈ candidatePrimes x, (1 - (1 : ℝ) / p)⁻¹) *
        ((1 - chernoffTheta * c₁ / 75) ^ F.card + δ) := by
  classical
  set P := candidatePrimes x
  set 𝒞 := candidateGroups x
  set D := (Icc 1 X).filter (· ∈ Nat.factoredNumbers P)
  set β := chernoffTheta * c₁ / 5
  have hβ : 0 ≤ β := by have := chernoffTheta_pos; positivity
  have hβ1 : β ≤ 1 := by
    have := chernoffTheta_le_one
    simp only [β]
    nlinarith
  have hdisj := pairwiseDisjoint_candidateGroups hx
  have hPf : P.filter Nat.Prime = P :=
    filter_true_of_mem fun p hp => prime_of_mem_candidatePrimes hp
  have hPP : ∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹ = ∏ g ∈ 𝒞, ∏ p ∈ g, (1 - (1 : ℝ) / p)⁻¹ :=
    prod_biUnion hdisj
  have hEP0 : 0 ≤ ∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹ := prod_nonneg fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_candidatePrimes hp).two_le
    have : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    exact inv_nonneg.2 (by linarith)
  have hD : ∀ d ∈ D, d ≠ 0 ∧ ∀ p ∈ d.primeFactors, p ∈ 𝒞.biUnion id := by
    intro d hd
    obtain ⟨hd, hdP⟩ := mem_filter.1 hd
    exact ⟨Nat.ne_zero_of_mem_factoredNumbers hdP, fun p hp =>
      Nat.primeFactors_subset_of_mem_factoredNumbers hdP hp⟩
  set h : Finset ℕ → ℕ → ℝ := fun g m =>
    (if g ∈ F then 1 - β * (if primeCount g m = 1 then 1 else 0) else 1) * (1 / (m : ℝ))
  have hfac : ∀ d ∈ D, loneFactor c₁ F d / d = ∏ g ∈ 𝒞, h g (keepPrimes g d) := by
    intro d hd
    obtain ⟨hd0, hdP⟩ := hD d hd
    simp only [h]
    rw [prod_mul_distrib, prod_ite_mem, inter_eq_right.2 hF]
    have hprod : ∏ g ∈ 𝒞, (1 / (keepPrimes g d : ℝ)) = 1 / d := by
      rw [prod_div_distrib, prod_const_one, ← Nat.cast_prod, prod_keepPrimes_eq hdisj hd0 hdP]
    rw [hprod, loneFactor, div_eq_mul_one_div]
    congr 1
    refine prod_congr rfl fun g hgF => ?_
    have hgpr : ∀ p ∈ g, p.Prime := (hg g (hF hgF)).prime
    rw [primeCount_keepPrimes hgpr hd0]
  set Dg : Finset ℕ → Finset ℕ := fun g => (Icc 1 X).filter (· ∈ Nat.factoredNumbers g)
  have hDg : ∀ d ∈ D, ∀ g ∈ 𝒞, keepPrimes g d ∈ Dg g := by
    intro d hd g _
    obtain ⟨hd0, -⟩ := hD d hd
    have hkd : keepPrimes g d ∣ d := ⟨stripPrimes g d, by
      rw [mul_comm, stripPrimes_mul_keepPrimes g hd0]⟩
    refine mem_filter.2 ⟨mem_Icc.2 ⟨Nat.pos_of_ne_zero (keepPrimes_ne_zero g d),
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hkd).trans (mem_Icc.1 (mem_filter.1 hd).1).2⟩,
      Nat.mem_factoredNumbers_of_primeFactors_subset (keepPrimes_ne_zero g d)
        fun p hp => mem_of_mem_primeFactors_keepPrimes hp⟩
  have hh0 : ∀ g ∈ 𝒞, ∀ m ∈ Dg g, 0 ≤ h g m := by
    intro g _ m _
    simp only [h]
    refine mul_nonneg ?_ (by positivity)
    split_ifs <;> linarith
  have hloc : ∀ g ∈ 𝒞, ∑ m ∈ Dg g, h g m ≤
      (if g ∈ F then 1 - β / 15 else 1) * ∏ p ∈ g, (1 - (1 : ℝ) / p)⁻¹ := by
    intro g hg𝒞
    have hgX : ∀ p ∈ g, p ≤ X := fun p hp => hX p (mem_biUnion.2 ⟨g, hg𝒞, hp⟩)
    by_cases hgF : g ∈ F
    · simp only [h, hgF, ↓reduceIte]
      exact sum_local_le (hg g hg𝒞) hgX hβ
    · simp only [h, hgF, ↓reduceIte, one_mul]
      have := sum_inv_le_prod_of_factored g (Dg g) fun n hn => (mem_filter.1 hn).2
      rwa [filter_true_of_mem (hg g hg𝒞).prime] at this
  have hΦ : ∑ d ∈ D, loneFactor c₁ F d / d ≤
      (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) * (1 - β / 15) ^ F.card := by
    rw [sum_congr rfl hfac]
    refine (sum_prod_keepPrimes_le hdisj hD Dg hDg h hh0).trans ?_
    refine (prod_le_prod₀ (fun g hg𝒞 => sum_nonneg (hh0 g hg𝒞)) hloc).trans (le_of_eq ?_)
    rw [prod_mul_distrib, prod_ite_mem, inter_eq_right.2 hF, prod_const, hPP]
    ring
  have h1 : ∑ d ∈ D, (1 : ℝ) / d ≤ ∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹ := by
    have := sum_inv_le_prod_of_factored P D fun n hn => (mem_filter.1 hn).2
    rwa [hPf] at this
  have hβ15 : β / 15 = chernoffTheta * c₁ / 75 := by simp only [β]; ring
  calc ∑ d ∈ D, (loneFactor c₁ F d + δ) / d
      = ∑ d ∈ D, loneFactor c₁ F d / d + δ * ∑ d ∈ D, (1 : ℝ) / d := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun d _ => by ring
    _ ≤ (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) * (1 - β / 15) ^ F.card +
          δ * ∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹ := add_le_add hΦ (mul_le_mul_of_nonneg_left h1 hδ)
    _ = _ := by rw [hβ15]; ring
lemma card_tuples_le (X A m: ℕ) :
    (((Icc 1 X ×ˢ Fintype.piFinset (fun _ : Fin m => Icc 1 X)).filter
        fun t => (A + 1) * ((∏ i, t.2 i) * t.1) ≤ X).card : ℝ) ≤
      (X : ℝ) / (A + 1) * (1 + Real.log X) ^ (m + 1) := by
  set T := Icc 1 X ×ˢ Fintype.piFinset (fun _ : Fin m => Icc 1 X)
  have hH : ∑ n ∈ Icc 1 X, (1 : ℝ) / n ≤ 1 + Real.log X := by
    have := harmonic_le_one_add_log X
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [one_div] using this
  have hpos : ∀ t ∈ T, (0 : ℝ) < t.1 * ∏ i, (t.2 i : ℝ) := by
    intro t ht
    obtain ⟨h1, h2⟩ := mem_product.1 ht
    have : (1 : ℝ) ≤ t.1 := by exact_mod_cast (mem_Icc.1 h1).1
    exact mul_pos (by linarith) (prod_pos fun i _ => by
      have : (1 : ℝ) ≤ t.2 i := by exact_mod_cast (mem_Icc.1 (Fintype.mem_piFinset.1 h2 i)).1
      linarith)
  calc (((T.filter fun t => (A + 1) * ((∏ i, t.2 i) * t.1) ≤ X).card : ℝ))
      ≤ ∑ t ∈ T.filter (fun t => (A + 1) * ((∏ i, t.2 i) * t.1) ≤ X),
          (X : ℝ) / (A + 1) / (t.1 * ∏ i, (t.2 i : ℝ)) := by
        rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
        refine sum_le_sum fun t ht => ?_
        obtain ⟨ht, hle⟩ := mem_filter.1 ht
        have hp := hpos t ht
        rw [le_div_iff₀ hp, one_mul, le_div_iff₀ (by positivity)]
        have : (((A + 1) * ((∏ i, t.2 i) * t.1) : ℕ) : ℝ) ≤ X := by exact_mod_cast hle
        push_cast at this
        linarith
    _ ≤ ∑ t ∈ T, (X : ℝ) / (A + 1) / (t.1 * ∏ i, (t.2 i : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t ht _ =>
          div_nonneg (by positivity) (hpos t ht).le
    _ = (X : ℝ) / (A + 1) * ((∑ n ∈ Icc 1 X, (1 : ℝ) / n) *
          (∑ n ∈ Icc 1 X, (1 : ℝ) / n) ^ m) := by
        have hpow : (∑ n ∈ Icc 1 X, (1 : ℝ) / n) ^ m =
            ∑ f ∈ Fintype.piFinset (fun _ : Fin m => Icc 1 X), ∏ i, (1 : ℝ) / (f i) := by
          rw [← prod_univ_sum (t := fun _ => Icc 1 X) (f := fun _ n => (1 : ℝ) / n), prod_const,
            card_univ, Fintype.card_fin]
        rw [hpow, sum_mul_sum, mul_sum, sum_product]
        refine sum_congr rfl fun d _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun f _ => ?_
        rw [prod_div_distrib, prod_const_one]
        field_simp
    _ ≤ (X : ℝ) / (A + 1) * (1 + Real.log X) ^ (m + 1) := by
        have h0 : 0 ≤ ∑ n ∈ Icc 1 X, (1 : ℝ) / n := sum_nonneg fun n _ => by positivity
        rw [pow_succ']
        gcongr
lemma loneFactor_mem {c₁: ℝ} (hc₁: 0 ≤ c₁) (hc₁' : c₁ ≤ 1 / 4) (F: Finset (Finset ℕ))
    (d : ℕ) : 0 ≤ loneFactor c₁ F d ∧ loneFactor c₁ F d ≤ 1 := by
  have h0 : 0 ≤ chernoffTheta * c₁ / 5 := by have := chernoffTheta_pos; positivity
  have h1 : chernoffTheta * c₁ / 5 ≤ 1 := by
    have := chernoffTheta_le_one
    nlinarith [chernoffTheta_pos]
  refine ⟨prod_nonneg fun g _ => ?_, prod_le_one₀ (fun g _ => ?_) fun g _ => ?_⟩ <;>
    split_ifs <;> linarith
lemma not_dvd_prod_of_coreFactor_ne_zero {x γ: ℝ} {j m: ℕ} {e: Fin m → ℕ}
    (he : ∏ i, coreFactor x γ j (e i) ≠ 0) :
    ∀ p ∈ primesIcc 2 (proxyCutoff x), ¬ p ∣ ∏ i, e i := by
  intro p hp hpd
  obtain ⟨hpr, -, hpY⟩ := mem_primesIcc.1 hp
  obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).1 hpd
  have hne := prod_ne_zero_iff.1 he i (mem_univ i)
  unfold coreFactor at hne
  split_ifs at hne with h
  · have hei : e i ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, Real.log_zero, mul_zero, div_zero] at hne
      exact hne rfl
    have := h.2 p (Nat.mem_primeFactors.2 ⟨hpr, hi, hei⟩)
    linarith
  · exact hne rfl
lemma term_le_of {Bc inner S0 W N Cnt Pi ε Φ δ wA Xr Bn: ℝ} (hBc0: 0 ≤ Bc) (hBc1: Bc ≤ 1)
    (hinner : inner ≤ S0 * (Φ + δ) + 4 * N * wA * Cnt) (hS0 : S0 ≤ W * (Bn * (Pi + 2 * ε) + N))
    (hBn : Bn ≤ Xr) (hwA : wA ≤ W) (hΦ0 : 0 ≤ Φ) (hΦ1 : Φ ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hW : 0 ≤ W) (hN : 0 ≤ N) (hCnt : 0 ≤ Cnt) (hPi : 0 ≤ Pi) (hε : 0 ≤ ε) :
    Bc * inner ≤ Bc * (W * Xr * (Pi + 2 * ε) * (Φ + δ)) + W * N * (2 + 4 * Cnt) := by
  have hΦδ : 0 ≤ Φ + δ := by linarith
  have h1 : S0 * (Φ + δ) ≤ W * (Bn * (Pi + 2 * ε) + N) * (Φ + δ) :=
    mul_le_mul_of_nonneg_right hS0 hΦδ
  have h2 : W * (Bn * (Pi + 2 * ε)) ≤ W * (Xr * (Pi + 2 * ε)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBn (by linarith)) hW
  have h3 : W * (Bn * (Pi + 2 * ε)) * (Φ + δ) ≤ W * (Xr * (Pi + 2 * ε)) * (Φ + δ) :=
    mul_le_mul_of_nonneg_right h2 hΦδ
  have h4 : W * N * (Φ + δ) ≤ W * N * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hW hN)
  have h5 : 4 * N * wA * Cnt ≤ 4 * N * W * Cnt :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwA (by linarith)) hCnt
  have hin : inner ≤ W * Xr * (Pi + 2 * ε) * (Φ + δ) + W * N * (2 + 4 * Cnt) := by
    have : W * (Bn * (Pi + 2 * ε) + N) * (Φ + δ) =
        W * (Bn * (Pi + 2 * ε)) * (Φ + δ) + W * N * (Φ + δ) := by ring
    have : W * (Xr * (Pi + 2 * ε)) * (Φ + δ) = W * Xr * (Pi + 2 * ε) * (Φ + δ) := by ring
    linarith
  have hE0 : 0 ≤ W * N * (2 + 4 * Cnt) := by positivity
  calc Bc * inner ≤ Bc * (W * Xr * (Pi + 2 * ε) * (Φ + δ) + W * N * (2 + 4 * Cnt)) :=
        mul_le_mul_of_nonneg_left hin hBc0
    _ = Bc * (W * Xr * (Pi + 2 * ε) * (Φ + δ)) + Bc * (W * N * (2 + 4 * Cnt)) := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left hE0 hBc1)
lemma sum_sum_prod_div_mul (D I: Finset ℕ) (m: ℕ) (b: ℕ → ℝ) (c: ℝ) (f: ℕ → ℝ) :
    ∑ d ∈ D, ∑ e ∈ Fintype.piFinset (fun _ : Fin m => I),
        (∏ i, b (e i)) / ((∏ i, (e i : ℝ)) * d) * (c * f d) =
      c * (∑ d ∈ D, f d / d) * (∑ a ∈ I, b a / a) ^ m := by
  have hpow : (∑ a ∈ I, b a / a) ^ m =
      ∑ e ∈ Fintype.piFinset (fun _ : Fin m => I), ∏ i, b (e i) / (e i) := by
    rw [← prod_univ_sum (t := fun _ => I) (f := fun _ a => b a / a), prod_const, card_univ,
      Fintype.card_fin]
  rw [hpow, mul_assoc, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [prod_div_distrib]
  by_cases hd : (d : ℝ) = 0
  · simp [hd]
  by_cases he : ∏ i, (e i : ℝ) = 0
  · simp [he]
  field_simp
lemma sum_sum_ite_le (X A m: ℕ) {D: Finset ℕ} (hD: D ⊆ Icc 1 X) {c: ℝ} (hc: 0 ≤ c) :
    ∑ d ∈ D, ∑ e ∈ Fintype.piFinset (fun _ : Fin m => Icc 1 X),
        (if (A + 1) * ((∏ i, e i) * d) ≤ X then c else 0) ≤
      c * ((X : ℝ) / (A + 1) * (1 + Real.log X) ^ (m + 1)) := by
  have hcount := card_tuples_le X A m
  have h1 : ∑ d ∈ D, ∑ e ∈ Fintype.piFinset (fun _ : Fin m => Icc 1 X),
      (if (A + 1) * ((∏ i, e i) * d) ≤ X then c else 0) ≤
      c * (((Icc 1 X ×ˢ Fintype.piFinset (fun _ : Fin m => Icc 1 X)).filter
        fun t => (A + 1) * ((∏ i, t.2 i) * t.1) ≤ X).card : ℝ) := by
    rw [card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter, sum_product]
    refine (sum_le_sum_of_subset_of_nonneg hD fun d _ _ =>
      sum_nonneg fun e _ => by split_ifs <;> linarith).trans (le_of_eq ?_)
    refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  exact h1.trans (mul_le_mul_of_nonneg_left hcount hc)
structure WeightFacts (x γ : ℝ) (j X : ℕ) (W K : ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ roughWeight x j e
  anti : ∀ e, ⌊x ^ γ⌋₊ < e → roughWeight x j (e + 1) ≤ roughWeight x j e
  le : ∀ e, ⌊x ^ γ⌋₊ < e → roughWeight x j e ≤ W
  ratio : ∀ e, ⌊x ^ γ⌋₊ < e → e ≤ X → roughWeight x j (⌊x ^ γ⌋₊ + 1) ≤ K * roughWeight x j e
lemma free_term_le {x γ c₁: ℝ} {j' X: ℕ} (R: ℕ) {F: Finset (Finset ℕ)}
    (hc₁ : 0 ≤ c₁) (hc₁' : c₁ ≤ 1 / 4) (hF : ∀ g ∈ F, SideGroup g)
    (hFS : ∀ g ∈ F, g ⊆ primesIcc 2 (proxyCutoff x))
    (hdisj : (F : Set (Finset ℕ)).PairwiseDisjoint id) (hγ : 1 ≤ x ^ γ)
    (hb1 : ∀ e, coreFactor x γ (j' + 1) e ≤ 1) {W K : ℝ} (hW : 0 ≤ W) (hK0 : 0 ≤ K)
    (hwf : WeightFacts x γ (j' + 1) X W K)
    (hδ : 2 * (∑ u ∈ (primesIcc 2 (proxyCutoff x)).powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p) *
      K / ∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p) ≤ 1 / 2)
    (hδ' : 8 * (∑ u ∈ (primesIcc 2 (proxyCutoff x)).powersetCard (R + 1),
      ∏ p ∈ u, (1 : ℝ) / p) * K / (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) *
        (5 / 2) ^ F.card ≤ 1)
    {d : ℕ} (hd : 1 ≤ d) {e : Fin j' → ℕ} (he : ∀ i, 1 ≤ e i) :
    (∏ i, coreFactor x γ (j' + 1) (e i)) * ∑ a ∈ Ioc ⌊x ^ γ⌋₊ (X / ((∏ i, e i) * d)),
        (if ∀ p ∈ primesIcc 2 (proxyCutoff x), ¬ p ∣ a then roughWeight x (j' + 1) a else 0) *
          sideProd c₁ F d (a * ((∏ i, e i) * d) - 1) ≤
      (∏ i, coreFactor x γ (j' + 1) (e i)) / ((∏ i, (e i : ℝ)) * d) *
          (X * W * (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p) +
            2 * ∑ u ∈ (primesIcc 2 (proxyCutoff x)).powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p) *
          (loneFactor c₁ F d + 8 * (∑ u ∈ (primesIcc 2 (proxyCutoff x)).powersetCard (R + 1),
            ∏ p ∈ u, (1 : ℝ) / p) * K / (∏ p ∈ primesIcc 2 (proxyCutoff x),
              (1 - (1 : ℝ) / p)) * (5 / 2) ^ F.card)) +
        (if (⌊x ^ γ⌋₊ + 1) * ((∏ i, e i) * d) ≤ X then
          W * (((primesIcc 2 (proxyCutoff x)).powerset.filter (·.card ≤ R + 1)).card : ℝ) *
            (2 + 4 * ∏ g ∈ F, ((lowSubsets g).card : ℝ)) else 0) := by
  set S := primesIcc 2 (proxyCutoff x)
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (mem_primesIcc.1 hp).1
  have hA : 1 ≤ ⌊x ^ γ⌋₊ := Nat.le_floor (by simpa using hγ)
  have hj : 1 ≤ j' + 1 := by omega
  have hB0 : 0 ≤ ∏ i, coreFactor x γ (j' + 1) (e i) :=
    prod_nonneg fun i _ => coreFactor_nonneg hj hγ _
  have hB1 : ∏ i, coreFactor x γ (j' + 1) (e i) ≤ 1 :=
    prod_le_one₀ (fun i _ => coreFactor_nonneg hj hγ _) fun i _ => hb1 _
  have hr1 : 1 ≤ ∏ i, e i := by
    rw [Nat.one_le_iff_ne_zero, prod_ne_zero_iff]
    exact fun i _ => by have := he i; omega
  have hPi0 : 0 ≤ ∏ p ∈ S, (1 - (1 : ℝ) / p) := prod_nonneg fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hε0 : 0 ≤ ∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p :=
    sum_nonneg fun u _ => prod_nonneg fun p _ => by positivity
  have hδ0 : 0 ≤ 8 * (∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p) * K /
      (∏ p ∈ S, (1 - (1 : ℝ) / p)) * (5 / 2) ^ F.card := by positivity
  have hCnt0 : 0 ≤ ∏ g ∈ F, ((lowSubsets g).card : ℝ) := prod_nonneg fun _ _ => by positivity
  have hite0 : 0 ≤ (if (⌊x ^ γ⌋₊ + 1) * ((∏ i, e i) * d) ≤ X then
      W * ((S.powerset.filter (·.card ≤ R + 1)).card : ℝ) *
        (2 + 4 * ∏ g ∈ F, ((lowSubsets g).card : ℝ)) else 0) := by
    split_ifs
    · exact mul_nonneg (mul_nonneg hW (Nat.cast_nonneg _)) (by linarith)
    · exact le_rfl
  have hlone := loneFactor_mem hc₁ hc₁' F d
  have hrd0 : (0 : ℝ) < (∏ i, (e i : ℝ)) * d := by
    have : (1 : ℝ) ≤ ∏ i, (e i : ℝ) := by exact_mod_cast hr1
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  have hmain0 : 0 ≤ (∏ i, coreFactor x γ (j' + 1) (e i)) / ((∏ i, (e i : ℝ)) * d) *
      (X * W * (∏ p ∈ S, (1 - (1 : ℝ) / p) +
        2 * ∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p) *
      (loneFactor c₁ F d + 8 * (∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p) * K /
        (∏ p ∈ S, (1 - (1 : ℝ) / p)) * (5 / 2) ^ F.card)) := by
    have := hlone.1
    positivity
  by_cases hB : ∏ i, coreFactor x γ (j' + 1) (e i) = 0
  · rw [hB, zero_mul, zero_div, zero_mul, zero_add]
    exact hite0
  have hrS := not_dvd_prod_of_coreFactor_ne_zero hB
  by_cases hAB : ⌊x ^ γ⌋₊ < X / ((∏ i, e i) * d)
  swap
  · rw [Ioc_eq_empty (by omega), sum_empty, mul_zero]
    linarith
  have hrdpos : 0 < (∏ i, e i) * d := Nat.mul_pos (by omega) (by omega)
  have hAX : (⌊x ^ γ⌋₊ + 1) * ((∏ i, e i) * d) ≤ X :=
    (Nat.le_div_iff_mul_le hrdpos).1 (show ⌊x ^ γ⌋₊ + 1 ≤ X / ((∏ i, e i) * d) by omega)
  rw [ite_eq_left hAX]
  have hBX : X / ((∏ i, e i) * d) ≤ X := Nat.div_le_self _ _
  have hinner := sum_free_le S hS hF hFS hdisj hc₁ hc₁' hd hr1 hrS R hA hwf.nonneg hwf.anti hK0
    (fun a ha => hwf.ratio a (mem_Ioc.1 ha).1 ((mem_Ioc.1 ha).2.trans hBX)) hδ
  have hS0 := sum_rough_weight_le S hS R (A := ⌊x ^ γ⌋₊) (B := X / ((∏ i, e i) * d))
    (w := roughWeight x (j' + 1)) (fun a ha => hwf.le a (mem_Ioc.1 ha).1) hW
  have hBn : ((X / ((∏ i, e i) * d) : ℕ) : ℝ) ≤ (X : ℝ) / ((∏ i, (e i : ℝ)) * d) := by
    have := Nat.cast_div_le (m := X) (n := (∏ i, e i) * d) (α := ℝ)
    push_cast at this
    exact this
  have h := term_le_of hB0 hB1 hinner hS0 hBn (hwf.le _ (by omega)) hlone.1 hlone.2 hδ0 hδ' hW
    (Nat.cast_nonneg _) hCnt0 hPi0 hε0
  refine h.trans (le_of_eq ?_)
  congr 1
  field_simp
theorem freeFactorSum_le {x γ c₁: ℝ} {j' X: ℕ} (R: ℕ) {F: Finset (Finset ℕ)}
    (hc₁ : 0 ≤ c₁) (hc₁' : c₁ ≤ 1 / 4) (hF : ∀ g ∈ F, SideGroup g)
    (hFS : ∀ g ∈ F, g ⊆ primesIcc 2 (proxyCutoff x))
    (hdisj : (F : Set (Finset ℕ)).PairwiseDisjoint id) (hγ : 1 ≤ x ^ γ)
    (hb1 : ∀ e, coreFactor x γ (j' + 1) e ≤ 1) {W K : ℝ} (hW : 0 ≤ W) (hK0 : 0 ≤ K)
    (hwf : WeightFacts x γ (j' + 1) X W K)
    (hδ : 2 * (∑ u ∈ (primesIcc 2 (proxyCutoff x)).powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p) *
      K / ∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p) ≤ 1 / 2)
    (hδ' : 8 * (∑ u ∈ (primesIcc 2 (proxyCutoff x)).powersetCard (R + 1),
      ∏ p ∈ u, (1 : ℝ) / p) * K / (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) *
        (5 / 2) ^ F.card ≤ 1) :
    freeFactorSum x γ c₁ j' X F ≤
      X * W * (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p) +
          2 * ∑ u ∈ (primesIcc 2 (proxyCutoff x)).powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p) *
        (∑ d ∈ (Icc 1 X).filter (· ∈ Nat.factoredNumbers (candidatePrimes x)),
          (loneFactor c₁ F d + 8 * (∑ u ∈ (primesIcc 2 (proxyCutoff x)).powersetCard (R + 1),
            ∏ p ∈ u, (1 : ℝ) / p) * K / (∏ p ∈ primesIcc 2 (proxyCutoff x),
              (1 - (1 : ℝ) / p)) * (5 / 2) ^ F.card) / d) *
        (∑ a ∈ Icc 1 X, coreFactor x γ (j' + 1) a / a) ^ j' +
      W * (((primesIcc 2 (proxyCutoff x)).powerset.filter (·.card ≤ R + 1)).card : ℝ) *
        (2 + 4 * ∏ g ∈ F, ((lowSubsets g).card : ℝ)) *
        ((X : ℝ) / (⌊x ^ γ⌋₊ + 1) * (1 + Real.log X) ^ (j' + 1)) := by
  unfold freeFactorSum
  refine (sum_le_sum fun d hd => sum_le_sum fun e he => free_term_le R hc₁ hc₁' hF hFS hdisj hγ
    hb1 hW hK0 hwf hδ hδ' (mem_Icc.1 (mem_filter.1 hd).1).1
    fun i => (mem_Icc.1 (Fintype.mem_piFinset.1 he i)).1).trans ?_
  simp only [sum_add_distrib]
  refine add_le_add (le_of_eq ?_) ?_
  · exact sum_sum_prod_div_mul _ _ _ _ _ _
  · have hc : 0 ≤ W * (((primesIcc 2 (proxyCutoff x)).powerset.filter (·.card ≤ R + 1)).card : ℝ) *
        (2 + 4 * ∏ g ∈ F, ((lowSubsets g).card : ℝ)) := by
      have : 0 ≤ ∏ g ∈ F, ((lowSubsets g).card : ℝ) := prod_nonneg fun _ _ => by positivity
      exact mul_nonneg (mul_nonneg hW (Nat.cast_nonneg _)) (by linarith)
    exact sum_sum_ite_le X _ j' (filter_subset _ _) hc
end
end Erdos408
end

section
namespace Erdos408
open Finset Real
noncomputable section
def candKappa (x: ℝ) (j: ℕ): ℝ :=
  ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)
lemma candKappa_pos (x: ℝ) {j: ℕ} (hj: 1 ≤ j): 0 < candKappa x j := by
  have hj1 : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hj)
  refine prod_pos fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_candidatePrimes hp).two_le
  have : (j : ℝ)⁻¹ / p < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith
lemma dampedDensity_eq (x: ℝ) (j: ℕ) :
    dampedDensity x j = (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) / candKappa x j := by
  rw [dampedDensity, candKappa, div_eq_mul_inv, prod_inv_distrib]
lemma candKappa_pow_mul_le (x: ℝ) {j: ℕ} (hj: 1 ≤ j) :
    candKappa x j ^ j * ∏ p ∈ candidatePrimes x, (1 - (1 : ℝ) / p)⁻¹ ≤
      Real.exp (2 * ∑ p ∈ candidatePrimes x, (1 : ℝ) / p ^ 2) := by
  rw [candKappa, ← prod_pow, ← prod_mul_distrib, mul_sum, exp_sum]
  refine prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_candidatePrimes hp).two_le
    have hj1 : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hj)
    have h1 : (j : ℝ)⁻¹ / p < 1 := by rw [div_lt_one (by linarith)]; linarith
    have h2 : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact mul_nonneg (pow_nonneg (by linarith) _) (inv_nonneg.2 (by linarith))
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_candidatePrimes hp).two_le
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have h1 : (1 - (j : ℝ)⁻¹ / p) ^ j ≤ Real.exp (-(1 / p)) := by
      have h0 : 0 ≤ 1 - (j : ℝ)⁻¹ / p := by
        have : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hj)
        have : (j : ℝ)⁻¹ / p ≤ 1 / 2 := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        linarith
      calc (1 - (j : ℝ)⁻¹ / p) ^ j ≤ Real.exp (-((j : ℝ)⁻¹ / p)) ^ j := by
            gcongr
            linarith [add_one_le_exp (-((j : ℝ)⁻¹ / p))]
        _ = Real.exp (-(1 / p)) := by
            rw [← exp_nat_mul]
            congr 1
            field_simp
    have h2 : (1 - (1 : ℝ) / p)⁻¹ ≤ Real.exp (1 / p + 2 * (1 / p ^ 2)) := by
      have hp1 : (0 : ℝ) < p - 1 := by linarith
      have he : (1 - (1 : ℝ) / p)⁻¹ = 1 + 1 / (p - 1) := by
        field_simp
        ring
      rw [he]
      refine (add_comm (1 : ℝ) _ ▸ add_one_le_exp (1 / (p - 1))).trans (exp_le_exp.2 ?_)
      rw [div_le_iff₀ hp1]
      field_simp
      nlinarith
    calc (1 - (j : ℝ)⁻¹ / p) ^ j * (1 - (1 : ℝ) / p)⁻¹
        ≤ Real.exp (-(1 / p)) * Real.exp (1 / p + 2 * (1 / p ^ 2)) := by
          refine mul_le_mul h1 h2 (inv_nonneg.2 ?_) (exp_pos _).le
          have : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
          linarith
      _ = Real.exp (2 * (1 / p ^ 2)) := by rw [← exp_add]; ring_nf
lemma sum_coreFactor_div_le {x γ: ℝ} (hx: 0 < x) (hγL: 0 < γ * Real.log x) {j: ℕ}
    (hj : 1 ≤ j) (X : ℕ) :
    ∑ a ∈ Icc 1 X, coreFactor x γ j a / a ≤ candKappa x j *
      (1 / ((∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (γ * Real.log x)) *
        ∑ a ∈ (Icc 1 X).filter (IsYRough (proxyCutoff x)), (1 : ℝ) / a) := by
  have hD := dampedDensity_pos x hj
  have hκ := candKappa_pos x hj
  have hPi0 : 0 < ∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p) := prod_pos fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesIcc.1 hp).1.two_le
    have : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hW : 1 / (dampedDensity x j * (γ * Real.log x)) = candKappa x j *
      (1 / ((∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (γ * Real.log x))) := by
    rw [dampedDensity_eq]
    field_simp
  rw [← mul_assoc, ← hW, mul_sum, sum_filter]
  refine sum_le_sum fun a ha => ?_
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (mem_Icc.1 ha).1
  unfold coreFactor
  split_ifs with h1 h2
  · have hlog : γ * Real.log x < Real.log a := by
      rw [← Real.log_rpow hx]
      exact Real.log_lt_log (rpow_pos_of_pos hx γ) h1.1
    rw [mul_one_div]
    gcongr
  · exact absurd h1.2 h2
  · rw [zero_div, mul_one_div]
    positivity
  · rw [zero_div]
lemma main_combine {Xr WP Sd Sb κ E Q δ H γL: ℝ} (m: ℕ) (hXr: 0 ≤ Xr) (hWP0: 0 ≤ WP)
    (hWP : WP ≤ 2 * κ / γL) (hSd0 : 0 ≤ Sd) (hSd : Sd ≤ E * (Q + δ)) (hSb0 : 0 ≤ Sb)
    (hSb : Sb ≤ κ * H) (hκ : 0 ≤ κ) (hγL : 0 < γL) :
    Xr * WP * Sd * Sb ^ m ≤ Xr * (2 / γL) * (κ ^ (m + 1) * E) * (Q + δ) * H ^ m := by
  have h1 : Sb ^ m ≤ (κ * H) ^ m := pow_le_pow_left₀ hSb0 hSb m
  have h2 : Xr * WP * Sd * Sb ^ m ≤ Xr * (2 * κ / γL) * (E * (Q + δ)) * (κ * H) ^ m := by
    have hpow0 : 0 ≤ Sb ^ m := pow_nonneg hSb0 m
    have hWP' : 0 ≤ 2 * κ / γL := hWP0.trans hWP
    have hEQ : 0 ≤ E * (Q + δ) := hSd0.trans hSd
    calc Xr * WP * Sd * Sb ^ m ≤ Xr * (2 * κ / γL) * Sd * Sb ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hWP hXr) hSd0) hpow0
      _ ≤ Xr * (2 * κ / γL) * (E * (Q + δ)) * Sb ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSd (by positivity)) hpow0
      _ ≤ Xr * (2 * κ / γL) * (E * (Q + δ)) * (κ * H) ^ m :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  refine h2.trans (le_of_eq ?_)
  rw [mul_pow, pow_succ]
  field_simp
theorem freeFactorSum_le_at {x γ c₁: ℝ} {j' X: ℕ} (R: ℕ) {F: Finset (Finset ℕ)}
    (hx : 0 < x) (hlogx : 1 ≤ Real.log x) (hγL : 0 < γ * Real.log x) (hc₁ : 0 ≤ c₁)
    (hc₁' : c₁ ≤ 1 / 4) (hg : ∀ g ∈ candidateGroups x, SideGroup g)
    (hFC : F ⊆ candidateGroups x) (hFS : ∀ g ∈ F, g ⊆ primesIcc 2 (proxyCutoff x))
    (hPX : ∀ p ∈ candidatePrimes x, p ≤ X) (hγ : 1 ≤ x ^ γ)
    (hb1 : ∀ e, coreFactor x γ (j' + 1) e ≤ 1) {K : ℝ} (hK1 : 1 ≤ K)
    (hwf : WeightFacts x γ (j' + 1) X (1 / (dampedDensity x (j' + 1) * (γ * Real.log x))) K)
    (hδ' : 8 * (∑ u ∈ (primesIcc 2 (proxyCutoff x)).powersetCard (R + 1),
      ∏ p ∈ u, (1 : ℝ) / p) * K / (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) *
        (5 / 2) ^ F.card ≤ 1) :
    freeFactorSum x γ c₁ j' X F ≤
      X * (2 / (γ * Real.log x)) * (candKappa x (j' + 1) ^ (j' + 1) *
          ∏ p ∈ candidatePrimes x, (1 - (1 : ℝ) / p)⁻¹) *
        ((1 - chernoffTheta * c₁ / 75) ^ F.card +
          8 * (∑ u ∈ (primesIcc 2 (proxyCutoff x)).powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p) *
            K / (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (5 / 2) ^ F.card) *
        (1 / ((∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (γ * Real.log x)) *
          ∑ a ∈ (Icc 1 X).filter (IsYRough (proxyCutoff x)), (1 : ℝ) / a) ^ j' +
      1 / (dampedDensity x (j' + 1) * (γ * Real.log x)) *
        (((primesIcc 2 (proxyCutoff x)).powerset.filter (·.card ≤ R + 1)).card : ℝ) *
        (2 + 4 * ∏ g ∈ F, ((lowSubsets g).card : ℝ)) *
        ((X : ℝ) / (⌊x ^ γ⌋₊ + 1) * (1 + Real.log X) ^ (j' + 1)) := by
  set S := primesIcc 2 (proxyCutoff x)
  set Pi := ∏ p ∈ S, (1 - (1 : ℝ) / p)
  set ε := ∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p
  set κ := candKappa x (j' + 1)
  have hj : 1 ≤ j' + 1 := by omega
  have hκ0 := candKappa_pos x hj
  have hD0 := dampedDensity_pos x hj
  have hPi0 : 0 < Pi := prod_pos fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesIcc.1 hp).1.two_le
    have : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hε0 : 0 ≤ ε := sum_nonneg fun u _ => prod_nonneg fun p _ => by positivity
  have hpow1 : (1 : ℝ) ≤ (5 / 2) ^ F.card := one_le_pow₀ (by norm_num)
  have h8 : 8 * ε / Pi ≤ 1 := by
    refine le_trans ?_ hδ'
    have : 0 ≤ 8 * ε / Pi := by positivity
    calc 8 * ε / Pi = 8 * ε / Pi * 1 * 1 := by ring
      _ ≤ 8 * ε / Pi * K * (5 / 2) ^ F.card := by gcongr
      _ = 8 * ε * K / Pi * (5 / 2) ^ F.card := by ring
  have hδ : 2 * ε * K / Pi ≤ 1 / 2 := by
    have : 8 * ε * K / Pi ≤ 1 := by
      refine le_trans ?_ hδ'
      have : 0 ≤ 8 * ε * K / Pi := by have := hε0; positivity
      exact le_mul_of_one_le_right this hpow1
    have : 2 * ε * K / Pi = (8 * ε * K / Pi) / 4 := by ring
    linarith
  have hW0 : 0 ≤ 1 / (dampedDensity x (j' + 1) * (γ * Real.log x)) := by positivity
  have hfree := freeFactorSum_le R hc₁ hc₁' (fun g hgF => hg g (hFC hgF)) hFS
    ((pairwiseDisjoint_candidateGroups hlogx).subset hFC) hγ hb1 hW0 (by linarith) hwf hδ hδ'
  refine hfree.trans (add_le_add ?_ le_rfl)
  have hWP : 1 / (dampedDensity x (j' + 1) * (γ * Real.log x)) * (Pi + 2 * ε) ≤
      2 * κ / (γ * Real.log x) := by
    rw [dampedDensity_eq]
    have hε' : Pi + 2 * ε ≤ 2 * Pi := by
      have : ε ≤ Pi / 8 := by rw [div_le_iff₀ hPi0] at h8; linarith
      linarith
    calc 1 / (Pi / κ * (γ * Real.log x)) * (Pi + 2 * ε)
        ≤ 1 / (Pi / κ * (γ * Real.log x)) * (2 * Pi) := by gcongr
      _ = 2 * κ / (γ * Real.log x) := by field_simp
  have hSd := sum_loneFactor_div_le hlogx hg hFC hPX hc₁ hc₁'
    (δ := 8 * ε * K / Pi * (5 / 2) ^ F.card) (by positivity)
  have hSd0 : 0 ≤ ∑ d ∈ (Icc 1 X).filter (· ∈ Nat.factoredNumbers (candidatePrimes x)),
      (loneFactor c₁ F d + 8 * ε * K / Pi * (5 / 2) ^ F.card) / d :=
    sum_nonneg fun d _ => div_nonneg (add_nonneg (loneFactor_mem hc₁ hc₁' F d).1 (by positivity))
      (Nat.cast_nonneg _)
  have hSb := sum_coreFactor_div_le hx hγL hj X
  have hSb0 : 0 ≤ ∑ a ∈ Icc 1 X, coreFactor x γ (j' + 1) a / a :=
    sum_nonneg fun a _ => div_nonneg (coreFactor_nonneg hj hγ a) (Nat.cast_nonneg _)
  have h := main_combine (Xr := (X : ℝ)) j' (Nat.cast_nonneg X) (by positivity) hWP hSd0 hSd hSb0
    hSb hκ0.le hγL
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · ring
  · ring
end
end Erdos408
end

section
namespace Erdos408
open Finset Filter Real
noncomputable section
lemma exists_sum_one_div_primesIcc_le: ∃ C: ℝ, ∀ Y: ℝ, 2 ≤ Y →
    ∑ p ∈ primesIcc 2 Y, (1 : ℝ) / p ≤ Real.log (Real.log Y) + C := by
  obtain ⟨E, hE, hM⟩ := mertens_second
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨3 / 2 + E / Real.log 2, fun Y hY => ?_⟩
  have hlY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hsplit : primesIcc 2 Y ⊆ insert 2 (primesIoc 2 Y) := by
    intro p hp
    obtain ⟨hpr, h1, h2⟩ := mem_primesIcc.1 hp
    rcases eq_or_lt_of_le (show (2 : ℝ) ≤ p from h1) with h | h
    · rw [show p = 2 by exact_mod_cast h.symm]
      exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_primesIoc.2 ⟨hpr, h, h2⟩)
  have hlog2 : -Real.log (Real.log 2) ≤ 1 := by
    have := Real.add_one_le_exp (-Real.log (Real.log 2))
    rw [Real.exp_neg, Real.exp_log hl2] at this
    have := Real.log_two_gt_d9
    have : (Real.log 2)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hl2 (by norm_num)]
      linarith
    linarith
  calc ∑ p ∈ primesIcc 2 Y, (1 : ℝ) / p ≤ ∑ p ∈ insert 2 (primesIoc 2 Y), (1 : ℝ) / p :=
        sum_le_sum_of_subset_of_nonneg hsplit fun _ _ _ => by positivity
    _ = 1 / 2 + ∑ p ∈ primesIoc 2 Y, (1 : ℝ) / p := by
        rw [sum_insert (by simp [mem_primesIoc])]
        norm_num
    _ ≤ 1 / 2 + (Real.log (Real.log Y / Real.log 2) + E / Real.log 2) := by
        have := (abs_le.1 (hM 2 Y le_rfl hY)).2
        linarith
    _ ≤ _ := by
        rw [Real.log_div hlY.ne' hl2.ne']
        linarith
lemma sum_powersetCard_le_exp (S: Finset ℕ) (R: ℕ) :
    ∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p ≤
      Real.exp (8 * ∑ p ∈ S, (1 : ℝ) / p) / 8 ^ (R + 1) := by
  refine (sum_powersetCard_prod_le S (R + 1) (fun p _ => by positivity) (by norm_num :
    (0 : ℝ) < 8)).trans ?_
  gcongr
  rw [mul_sum, exp_sum]
  exact prod_le_prod₀ (fun p _ => by positivity) fun p _ => by
    rw [add_comm]
    exact add_one_le_exp _
lemma card_primesIcc_le {Y: ℝ} (hY: 0 ≤ Y): ((primesIcc 2 Y).card: ℝ) ≤ Y := by
  have h1 : (primesIcc 2 Y).card ≤ ⌊Y⌋₊ := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Icc]
    have : ⌈(2 : ℝ)⌉₊ = 2 := by norm_num
    omega
  exact (Nat.cast_le.2 h1).trans (Nat.floor_le hY)
lemma card_filter_powerset_primesIcc_le {Y: ℝ} (hY: 0 ≤ Y) (m: ℕ) :
    (((primesIcc 2 Y).powerset.filter (·.card ≤ m)).card : ℝ) ≤ (Y + 1) ^ m := by
  have := card_filter_powerset_card_le (primesIcc 2 Y) m
  calc (((primesIcc 2 Y).powerset.filter (·.card ≤ m)).card : ℝ)
      ≤ (((primesIcc 2 Y).card + 1) ^ m : ℕ) := by exact_mod_cast this
    _ ≤ (Y + 1) ^ m := by
        push_cast
        gcongr
        exact card_primesIcc_le hY
lemma card_lowSubsets_le (g: Finset ℕ): ((lowSubsets g).card: ℝ) ≤ ((g.card: ℝ) + 1) ^ 2 := by
  have := card_filter_powerset_card_le g 2
  exact_mod_cast this
lemma sieveDepth_le {Ch x: ℝ} (hT: 1 ≤ logLog x) :
    4 * (sieveDepth Ch x : ℝ) + 3 ≤ (8 * |Ch| + 11) * logLog x := by
  have hs : logLogLog x ≤ logLog x := by
    have := Real.log_le_sub_one_of_pos (show 0 < logLog x by linarith)
    rw [logLogLog]
    linarith
  have hs0 : 0 ≤ logLogLog x := by rw [logLogLog]; exact Real.log_nonneg hT
  have hh : (sieveDepth Ch x : ℝ) ≤ 2 * (|Ch| * logLog x + 1) := by
    rw [sieveDepth]
    push_cast
    have h1 : (⌈Ch * logLogLog x⌉₊ : ℝ) ≤ |Ch| * logLogLog x + 1 := by
      refine (Nat.cast_le.2 (Nat.ceil_mono (show Ch * logLogLog x ≤ |Ch| * logLogLog x from
        mul_le_mul_of_nonneg_right (le_abs_self _) hs0))).trans ?_
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : |Ch| * logLogLog x ≤ |Ch| * logLog x := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    linarith
  nlinarith [abs_nonneg Ch]
lemma presieveExponent_facts {c Ch x: ℝ} (hc: 0 < c) (hT: 1 ≤ logLog x) :
    0 < presieveExponent c Ch x ∧
      1 / presieveExponent c Ch x ≤ 4 * (8 * |Ch| + 11) / c * logLog x ^ 21 := by
  have hT0 : 0 < logLog x := by linarith
  have hden : 0 < 4 * (sieveDepth Ch x : ℝ) + 3 := by positivity
  have hγ : presieveExponent c Ch x =
      c / (4 * logLog x ^ 20 * (4 * (sieveDepth Ch x : ℝ) + 3)) := by
    rw [presieveExponent]
    field_simp
  refine ⟨by rw [hγ]; positivity, ?_⟩
  rw [hγ, one_div_div, div_le_iff₀ hc]
  have := sieveDepth_le (Ch := Ch) hT
  have h20 : 0 < logLog x ^ 20 := by positivity
  calc 4 * logLog x ^ 20 * (4 * (sieveDepth Ch x : ℝ) + 3)
      ≤ 4 * logLog x ^ 20 * ((8 * |Ch| + 11) * logLog x) := by gcongr
    _ = 4 * (8 * |Ch| + 11) / c * logLog x ^ 21 * c := by field_simp
end
end Erdos408
end

section
namespace Erdos408
open Finset Filter Real
noncomputable section
lemma weightFacts_at {x γ: ℝ} (hx: 1 < x) (hγ0: 0 < γ) (hγ: 1 ≤ x ^ γ) {j: ℕ}
    (hj : 1 ≤ j) (X : ℕ) :
    WeightFacts x γ j X (1 / (dampedDensity x j * (γ * Real.log x)))
      (Real.log X / (γ * Real.log x)) := by
  have hD := dampedDensity_pos x hj
  have hL : 0 < Real.log x := Real.log_pos hx
  have hγL : 0 < γ * Real.log x := mul_pos hγ0 hL
  have hA1 : 1 ≤ ⌊x ^ γ⌋₊ := Nat.le_floor (by simpa using hγ)
  have hx0 : 0 < x := by linarith
  have hlog : ∀ e : ℕ, ⌊x ^ γ⌋₊ < e → γ * Real.log x < Real.log e := by
    intro e he
    have h1 : x ^ γ < e := (Nat.floor_lt (by positivity)).1 he
    rw [← Real.log_rpow hx0]
    exact Real.log_lt_log (rpow_pos_of_pos hx0 γ) h1
  refine ⟨fun e => ?_, fun e he => ?_, fun e he => ?_, fun e he heX => ?_⟩
  · unfold roughWeight
    have : 0 ≤ Real.log (e : ℝ) := Real.log_natCast_nonneg e
    positivity
  · unfold roughWeight
    have h1 := hlog e he
    have h2 : Real.log (e : ℝ) ≤ Real.log ((e + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by have := lt_trans hγL h1; exact_mod_cast (show 0 < e by omega))
        (by push_cast; linarith)
    exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  · unfold roughWeight
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [hlog e he])
  · unfold roughWeight
    have h1 := hlog (⌊x ^ γ⌋₊ + 1) (by omega)
    have h2 := hlog e he
    have h3 : Real.log (e : ℝ) ≤ Real.log X :=
      Real.log_le_log (by exact_mod_cast (show 0 < e by omega)) (by exact_mod_cast heX)
    have hle : 0 < Real.log (e : ℝ) := lt_trans hγL h2
    calc 1 / (dampedDensity x j * Real.log ((⌊x ^ γ⌋₊ + 1 : ℕ) : ℝ))
        ≤ 1 / (dampedDensity x j * (γ * Real.log x)) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
      _ = Real.log (e : ℝ) / (γ * Real.log x) * (1 / (dampedDensity x j * Real.log (e : ℝ))) := by
          field_simp
      _ ≤ Real.log X / (γ * Real.log x) * (1 / (dampedDensity x j * Real.log (e : ℝ))) := by
          gcongr
lemma coreFactor_le_of {x γ: ℝ} (hx: 1 < x) {j: ℕ} (hj: 1 ≤ j) (e: ℕ) :
    coreFactor x γ j e ≤ 1 / (dampedDensity x j * (γ * Real.log x)) ∨ γ ≤ 0 := by
  by_cases hγ0 : γ ≤ 0
  · exact Or.inr hγ0
  left
  push Not at hγ0
  have hD := dampedDensity_pos x hj
  have hL : 0 < Real.log x := Real.log_pos hx
  have hx0 : 0 < x := by linarith
  unfold coreFactor
  split_ifs with h
  · have hlog : γ * Real.log x < Real.log e := by
      rw [← Real.log_rpow hx0]
      exact Real.log_lt_log (rpow_pos_of_pos hx0 γ) h.1
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · positivity
lemma final_combine {X L κE Q δ G Err W e1 e2 e3: ℝ} (hX: 0 ≤ X) (hL: 0 < L)
    (hκE : κE ≤ 2) (hQ0 : 0 ≤ Q) (hQ : Q ≤ e1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ e2) (hG0 : 0 ≤ G)
    (hG : G ≤ e3 / L) (hW : W ≤ 1) (hErr0 : 0 ≤ Err) (hErr : Err ≤ X * e2 / L) :
    X * κE * (Q + δ) * G + W * Err ≤ X / L * (2 * e3 * (e1 + e2) + e2) := by
  have h1 : X * κE * (Q + δ) * G ≤ X * 2 * (e1 + e2) * (e3 / L) := by
    have a1 : X * κE ≤ X * 2 := mul_le_mul_of_nonneg_left hκE hX
    have a2 : Q + δ ≤ e1 + e2 := add_le_add hQ hδ
    have a3 : X * κE * (Q + δ) ≤ X * 2 * (e1 + e2) :=
      mul_le_mul a1 a2 (by linarith) (by positivity)
    exact mul_le_mul a3 hG hG0 (mul_nonneg (by positivity) (by linarith))
  have h2 : W * Err ≤ X * e2 / L := (mul_le_of_le_one_left hErr0 hW).trans hErr
  have h3 : X * 2 * (e1 + e2) * (e3 / L) + X * e2 / L = X / L * (2 * e3 * (e1 + e2) + e2) := by
    field_simp
  linarith
theorem freeFactorSum_le_of_facts {x γ: ℝ} {j' X: ℕ} (R: ℕ) {F: Finset (Finset ℕ)} (a: ℝ)
    (hx : 1 < x) (hlogx : 1 ≤ Real.log x) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hg : ∀ g ∈ candidateGroups x, SideGroup g) (hFC : F ⊆ candidateGroups x)
    (hFS : ∀ g ∈ F, g ⊆ primesIcc 2 (proxyCutoff x)) (hxX : x ≤ X)
    (hPX : ∀ p ∈ candidatePrimes x, p ≤ X)
    (hDγL : 1 ≤ dampedDensity x (j' + 1) * (γ * Real.log x))
    (hκE : candKappa x (j' + 1) ^ (j' + 1) * ∏ p ∈ candidatePrimes x, (1 - (1 : ℝ) / p)⁻¹ ≤ 2)
    (hdecay : (1 - chernoffTheta * (1 / 4) / 75) ^ F.card ≤ Real.exp (-(a * logLog x)))
    (hδ : 8 * (∑ u ∈ (primesIcc 2 (proxyCutoff x)).powersetCard (R + 1),
      ∏ p ∈ u, (1 : ℝ) / p) * (Real.log X / (γ * Real.log x)) /
        (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (5 / 2) ^ F.card ≤
      Real.exp (-logLog x))
    (hH : 2 / (γ * Real.log x) *
      (1 / ((∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (γ * Real.log x)) *
        ∑ a ∈ (Icc 1 X).filter (IsYRough (proxyCutoff x)), (1 : ℝ) / a) ^ j' ≤
      Real.exp (a * logLog x / 4) / Real.log x)
    (herr : (((primesIcc 2 (proxyCutoff x)).powerset.filter (·.card ≤ R + 1)).card : ℝ) *
        (2 + 4 * ∏ g ∈ F, ((lowSubsets g).card : ℝ)) *
        ((X : ℝ) / (⌊x ^ γ⌋₊ + 1) * (1 + Real.log X) ^ (j' + 1)) ≤
      X * Real.exp (-logLog x) / Real.log x) :
    freeFactorSum x γ (1 / 4) j' X F ≤
      X / Real.log x * (2 * Real.exp (a * logLog x / 4) *
        (Real.exp (-(a * logLog x)) + Real.exp (-logLog x)) + Real.exp (-logLog x)) := by
  have hj : 1 ≤ j' + 1 := by omega
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := by linarith
  have hγL : 0 < γ * Real.log x := mul_pos hγ0 hL
  have hγx : 1 ≤ x ^ γ := one_le_rpow hx.le hγ0.le
  have hW1 : 1 / (dampedDensity x (j' + 1) * (γ * Real.log x)) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hDγL
  have hb1 : ∀ e, coreFactor x γ (j' + 1) e ≤ 1 := fun e =>
    ((coreFactor_le_of hx hj e).resolve_right (not_le.2 hγ0)).trans hW1
  have hK1 : 1 ≤ Real.log X / (γ * Real.log x) := by
    rw [le_div_iff₀ hγL, one_mul]
    have h1 : Real.log x ≤ Real.log X := Real.log_le_log hx0 hxX
    nlinarith
  have hwf := weightFacts_at hx hγ0 hγx hj X
  have hδ1 : 8 * (∑ u ∈ (primesIcc 2 (proxyCutoff x)).powersetCard (R + 1),
      ∏ p ∈ u, (1 : ℝ) / p) * (Real.log X / (γ * Real.log x)) /
        (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (5 / 2) ^ F.card ≤ 1 :=
    hδ.trans (by rw [exp_le_one_iff]; linarith [Real.log_nonneg hlogx, show 0 ≤ logLog x from
      Real.log_nonneg hlogx])
  have hmain := freeFactorSum_le_at (c₁ := 1 / 4) R hx0 hlogx hγL (by norm_num) (by norm_num) hg hFC
    hFS hPX
    hγx hb1 hK1 hwf hδ1
  refine hmain.trans ?_
  have hPi0 : 0 < ∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p) := prod_pos fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesIcc.1 hp).1.two_le
    have : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hQ0 : 0 ≤ (1 - chernoffTheta * (1 / 4) / 75) ^ F.card := pow_nonneg (by
    have := chernoffTheta_le_one
    linarith) _
  have hδ0 : 0 ≤ 8 * (∑ u ∈ (primesIcc 2 (proxyCutoff x)).powersetCard (R + 1),
      ∏ p ∈ u, (1 : ℝ) / p) * (Real.log X / (γ * Real.log x)) /
        (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (5 / 2) ^ F.card := by
    have : 0 ≤ ∑ u ∈ (primesIcc 2 (proxyCutoff x)).powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p :=
      sum_nonneg fun u _ => prod_nonneg fun p _ => by positivity
    have : 0 ≤ Real.log X / (γ * Real.log x) := by linarith
    positivity
  have hG0 : 0 ≤ 2 / (γ * Real.log x) *
      (1 / ((∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (γ * Real.log x)) *
        ∑ a ∈ (Icc 1 X).filter (IsYRough (proxyCutoff x)), (1 : ℝ) / a) ^ j' := by
    have : 0 ≤ ∑ a ∈ (Icc 1 X).filter (IsYRough (proxyCutoff x)), (1 : ℝ) / a :=
      sum_nonneg fun a _ => by positivity
    positivity
  have hErr0 : 0 ≤ (((primesIcc 2 (proxyCutoff x)).powerset.filter (·.card ≤ R + 1)).card : ℝ) *
      (2 + 4 * ∏ g ∈ F, ((lowSubsets g).card : ℝ)) *
      ((X : ℝ) / (⌊x ^ γ⌋₊ + 1) * (1 + Real.log X) ^ (j' + 1)) := by
    have : 0 ≤ ∏ g ∈ F, ((lowSubsets g).card : ℝ) := prod_nonneg fun _ _ => by positivity
    have : 0 ≤ 1 + Real.log X := by linarith [Real.log_natCast_nonneg X]
    positivity
  have h := final_combine (X := (X : ℝ)) (Nat.cast_nonneg X) hL hκE hQ0 hdecay hδ0 hδ hG0 hH
    hW1 hErr0 herr
  refine le_trans (le_of_eq ?_) h
  ring
end
end Erdos408
end

section
namespace Erdos408
open Finset Filter Real
noncomputable section
lemma eventually_sideGroup: ∀ᶠ x: ℝ in atTop, ∀ g ∈ candidateGroups x, SideGroup g := by
  have hL : Tendsto (fun x : ℝ => Real.log x ^ (28 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_log_atTop
  filter_upwards [eventually_candidateGroups, eventually_harmonicMass_le,
    hL.eventually_ge_atTop 99] with x hgroups hmass hL99 g hg
  refine ⟨(hgroups.1 g hg).1, hmass g hg, fun p hp => prime_of_mem_candidatePrimes
    (mem_biUnion.2 ⟨g, hg, hp⟩), fun p hp => ?_⟩
  have h1 := hgroups.2.2.2.2.2.2 p (mem_biUnion.2 ⟨g, hg, hp⟩)
  have h2 := add_one_le_exp (Real.log x ^ (28 / 100 : ℝ))
  have : (100 : ℝ) ≤ p := by linarith
  exact_mod_cast this
lemma card_primesIcc_le' {a b: ℝ} (ha: 1 ≤ a) (hb: 0 ≤ b): ((primesIcc a b).card: ℝ) ≤ b := by
  have h1 : (primesIcc a b).card ≤ ⌊b⌋₊ := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Icc]
    have : 1 ≤ ⌈a⌉₊ := Nat.one_le_iff_ne_zero.2 (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; linarith)
    omega
  exact (Nat.cast_le.2 h1).trans (Nat.floor_le hb)
lemma eventually_groups_small (κ: ℝ) (hκ: 1 < κ): ∀ᶠ x: ℝ in atTop,
    (∀ g ∈ candidateGroups x, g ⊆ primesIcc 2 (proxyCutoff x) ∧
      (g.card : ℝ) ≤ Real.exp (Real.log x ^ (46 / 100 : ℝ))) ∧
    (∀ p ∈ candidatePrimes x, p ≤ ⌊κ * x⌋₊ + 1) ∧ x ≤ ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) ∧
    proxyCutoff x ≤ x ∧ 2 ≤ proxyCutoff x := by
  filter_upwards [eventually_candidateGroups, eventually_le_log 1, eventually_le_logLog 1,
    eventually_logLog_rpow_le 25 (show (0 : ℝ) < 54 / 100 by norm_num), eventually_gt_atTop 1]
    with x hgroups hlog hT hT25 hx
  have hL0 : 0 < Real.log x := by linarith
  have hx0 : 0 < x := by linarith
  set L := Real.log x
  set T := logLog x
  have hT25' : T ^ (25 : ℕ) ≤ L ^ (54 / 100 : ℝ) := by
    rw [← rpow_natCast]; exact_mod_cast hT25
  have hY : Real.exp (L ^ (46 / 100 : ℝ)) ≤ proxyCutoff x := by
    refine exp_le_exp.2 ?_
    rw [le_div_iff₀ (by positivity)]
    calc L ^ (46 / 100 : ℝ) * T ^ 25 ≤ L ^ (46 / 100 : ℝ) * L ^ (54 / 100 : ℝ) := by gcongr
      _ = L := by rw [← rpow_add hL0]; norm_num
  have hYx : proxyCutoff x ≤ x := by
    calc proxyCutoff x = Real.exp (L / T ^ 25) := rfl
      _ ≤ Real.exp L := exp_le_exp.2 (div_le_self hL0.le (one_le_pow₀ hT))
      _ = x := exp_log hx0
  have hY2 : 2 ≤ proxyCutoff x := by
    refine le_trans ?_ hY
    have := add_one_le_exp (L ^ (46 / 100 : ℝ))
    have : 1 ≤ L ^ (46 / 100 : ℝ) := one_le_rpow hlog (by norm_num)
    linarith
  have hxX : x ≤ ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    have := Nat.lt_floor_add_one (κ * x)
    nlinarith
  have hsub : ∀ g ∈ candidateGroups x, g ⊆ primesIcc (Real.exp (L ^ (27 / 100 : ℝ)))
      (Real.exp (L ^ (46 / 100 : ℝ))) := by
    intro g hg p hp
    have e27 : (0.27 : ℝ) = 27 / 100 := by norm_num
    have e46 : (0.46 : ℝ) = 46 / 100 := by norm_num
    rcases mem_union.1 hg with hg' | hg'
    · obtain ⟨hpr, h1, h2⟩ := mem_primesIcc.1 (hgroups.2.2.1 g hg' hp)
      rw [e27] at h1
      refine mem_primesIcc.2 ⟨hpr, h1, h2.trans (exp_le_exp.2 ?_)⟩
      exact rpow_le_rpow_of_exponent_le hlog (by norm_num)
    · obtain ⟨hpr, h1, h2⟩ := mem_primesIcc.1 (hgroups.2.2.2.1 g hg' hp)
      rw [e46] at h2
      refine mem_primesIcc.2 ⟨hpr, le_trans (exp_le_exp.2 ?_) h1, h2⟩
      exact rpow_le_rpow_of_exponent_le hlog (by norm_num)
  refine ⟨fun g hg => ⟨fun p hp => ?_, ?_⟩, fun p hp => ?_, hxX, hYx, hY2⟩
  · obtain ⟨hpr, -, h2⟩ := mem_primesIcc.1 (hsub g hg hp)
    exact mem_primesIcc.2 ⟨hpr, by exact_mod_cast hpr.two_le, h2.trans hY⟩
  · exact (Nat.cast_le.2 (card_le_card (hsub g hg))).trans
      (card_primesIcc_le' (one_le_exp (by positivity)) (exp_pos _).le)
  · obtain ⟨g, hg, hpg⟩ := mem_biUnion.1 hp
    obtain ⟨-, -, h2⟩ := mem_primesIcc.1 (hsub g hg hpg)
    have : (p : ℝ) ≤ ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) := h2.trans (hY.trans (hYx.trans hxX))
    exact_mod_cast this
lemma eventually_presieveExponent {c: ℝ} (hc: 0 < c) (Ch: ℝ): ∀ᶠ x: ℝ in atTop,
    0 < presieveExponent c Ch x ∧ presieveExponent c Ch x ≤ 1 ∧
      1 / presieveExponent c Ch x ≤ 4 * (8 * |Ch| + 11) / c * logLog x ^ 21 := by
  filter_upwards [eventually_le_logLog (c + 1)] with x hT
  have hT1 : 1 ≤ logLog x := by linarith
  obtain ⟨h0, h1⟩ := presieveExponent_facts (Ch := Ch) hc hT1
  refine ⟨h0, ?_, h1⟩
  have hden : 1 ≤ 4 * (sieveDepth Ch x : ℝ) + 3 := by
    have : (0 : ℝ) ≤ sieveDepth Ch x := Nat.cast_nonneg _
    linarith
  have hT20 : c ≤ logLog x ^ 20 := by
    have : logLog x ≤ logLog x ^ 20 := le_self_pow₀ hT1 (by norm_num)
    linarith
  rw [presieveExponent, div_div, div_div, div_le_one (by positivity)]
  nlinarith
lemma eventually_one_le_dampedDensity_mul {c: ℝ} (hc: 0 < c) (Ch: ℝ): ∀ᶠ x: ℝ in atTop,
    ∀ j : ℕ, 1 ≤ j → 1 ≤ dampedDensity x j * (presieveExponent c Ch x * Real.log x) := by
  obtain ⟨C₁, hC₁, hprod⟩ := exists_prod_one_sub_ge
  set Cγ := 4 * (8 * |Ch| + 11) / c
  have hCγ : 0 < Cγ := by positivity
  filter_upwards [eventually_presieveExponent hc Ch, eventually_groups_small 2 (by norm_num),
    eventually_le_logLog (Cγ / C₁ + 1), eventually_le_log 1]
    with x hγ hsmall hT hlog j hj
  obtain ⟨hγ0, -, hγC⟩ := hγ
  have hY2 := hsmall.2.2.2.2
  set L := Real.log x
  set T := logLog x
  set γ := presieveExponent c Ch x
  have hT1 : 1 ≤ T := by linarith [div_pos hCγ hC₁]
  have hL0 : 0 < L := by linarith
  have hlogY : Real.log (proxyCutoff x) = L / T ^ 25 := by rw [proxyCutoff, log_exp]
  have hPi : C₁ / (L / T ^ 25) ≤ ∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p) := by
    rw [← hlogY]; exact hprod _ hY2
  have hD : C₁ / (L / T ^ 25) ≤ dampedDensity x j := by
    refine hPi.trans ?_
    rw [dampedDensity]
    refine le_mul_of_one_le_right (le_trans (by positivity) hPi) (one_le_prod_candidate x hj)
  have hγ' : 1 / (Cγ * T ^ 21) ≤ γ := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hγ0] at hγC
    linarith
  calc (1 : ℝ) ≤ C₁ * T ^ 4 / Cγ := by
        rw [le_div_iff₀ hCγ, one_mul]
        have h4 : T ≤ T ^ 4 := le_self_pow₀ hT1 (by norm_num)
        have : Cγ ≤ C₁ * T := by
          have := (div_le_iff₀ hC₁).1 (show Cγ / C₁ ≤ T by linarith)
          linarith
        nlinarith
    _ = C₁ / (L / T ^ 25) * (1 / (Cγ * T ^ 21) * L) := by field_simp
    _ ≤ dampedDensity x j * (γ * L) := by
        gcongr
        exact (dampedDensity_pos x hj).le
lemma eventually_candKappa_pow_mul_le: ∀ᶠ x: ℝ in atTop, ∀ j: ℕ, 1 ≤ j →
    candKappa x j ^ j * ∏ p ∈ candidatePrimes x, (1 - (1 : ℝ) / p)⁻¹ ≤ 2 := by
  filter_upwards [eventually_candidateGroups, eventually_le_log 20,
    eventually_exp_neg_rpow_le (show (0 : ℝ) < 28 / 100 by norm_num) 2] with x hgroups hL hexp j hj
  refine (candKappa_pow_mul_le x hj).trans ?_
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  have h6 := sum_one_div_candidatePrimes_le (by linarith) hgroups
  have hT : logLog x ≤ L := by
    have := Real.log_le_sub_one_of_pos hL0
    simp only [logLog]
    linarith
  have hsq : ∑ p ∈ candidatePrimes x, (1 : ℝ) / p ^ 2 ≤
      Real.exp (-(L ^ (28 / 100 : ℝ))) * ∑ p ∈ candidatePrimes x, (1 : ℝ) / p := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have h1 := hgroups.2.2.2.2.2.2 p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (prime_of_mem_candidatePrimes hp).pos
    have h2 : (1 : ℝ) / p ≤ Real.exp (-(L ^ (28 / 100 : ℝ))) := by
      rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (exp_pos _) h1
    calc (1 : ℝ) / p ^ 2 = 1 / p * (1 / p) := by ring
      _ ≤ Real.exp (-(L ^ (28 / 100 : ℝ))) * (1 / p) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
  have hL2 : L ^ (-(2 : ℝ)) = 1 / L ^ 2 := by
    rw [rpow_neg hL0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, one_div]
  rw [hL2] at hexp
  have hfin : 2 * ∑ p ∈ candidatePrimes x, (1 : ℝ) / p ^ 2 ≤ Real.log 2 := by
    have h1 : ∑ p ∈ candidatePrimes x, (1 : ℝ) / p ^ 2 ≤ 1 / L ^ 2 * (6 * L) := by
      refine hsq.trans ?_
      have h0 : 0 ≤ ∑ p ∈ candidatePrimes x, (1 : ℝ) / p := sum_nonneg fun p _ => by positivity
      calc Real.exp (-(L ^ (28 / 100 : ℝ))) * ∑ p ∈ candidatePrimes x, (1 : ℝ) / p
          ≤ 1 / L ^ 2 * ∑ p ∈ candidatePrimes x, (1 : ℝ) / p :=
            mul_le_mul_of_nonneg_right hexp h0
        _ ≤ 1 / L ^ 2 * (6 * L) := by gcongr; linarith
    have h2 : 1 / L ^ 2 * (6 * L) = 6 / L := by field_simp
    have h3 : 6 / L ≤ 3 / 10 := by rw [div_le_iff₀ hL0]; linarith
    have := Real.log_two_gt_d9
    linarith
  calc Real.exp (2 * ∑ p ∈ candidatePrimes x, (1 : ℝ) / p ^ 2) ≤ Real.exp (Real.log 2) :=
        exp_le_exp.2 hfin
    _ = 2 := exp_log (by norm_num)
lemma exp_logLog {x: ℝ} (hx: 0 < Real.log x): Real.exp (logLog x) = Real.log x := by
  rw [logLog, exp_log hx]
lemma eventually_log_le_two_mul (κ: ℝ) (hκ: 1 < κ): ∀ᶠ x: ℝ in atTop,
    Real.log (((⌊κ * x⌋₊ + 1 : ℕ) : ℝ)) ≤ 2 * Real.log x := by
  filter_upwards [eventually_ge_atTop (κ + 1)] with x hx
  have hx0 : 0 < x := by linarith
  have hX : ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) ≤ x ^ 2 := by
    push_cast
    have := Nat.floor_le (show 0 ≤ κ * x by positivity)
    nlinarith
  have hX0 : (0 : ℝ) < ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) := by positivity
  calc Real.log (((⌊κ * x⌋₊ + 1 : ℕ) : ℝ)) ≤ Real.log (x ^ 2) := Real.log_le_log hX0 hX
    _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
lemma eventually_delta_le {c: ℝ} (hc: 0 < c) (Ch κ: ℝ) (hκ: 1 < κ): ∀ᶠ x: ℝ in atTop,
    ∀ n : ℕ, (n : ℝ) ≤ logLog x →
      8 * (∑ u ∈ (primesIcc 2 (proxyCutoff x)).powersetCard (⌈6 * logLog x⌉₊ + 1),
          ∏ p ∈ u, (1 : ℝ) / p) *
        (Real.log (((⌊κ * x⌋₊ + 1 : ℕ) : ℝ)) / (presieveExponent c Ch x * Real.log x)) /
          (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (5 / 2) ^ n ≤
        Real.exp (-logLog x) := by
  obtain ⟨C₁, hC₁, hprod⟩ := exists_prod_one_sub_ge
  obtain ⟨CS, hCS⟩ := exists_sum_one_div_primesIcc_le
  set Cγ := 4 * (8 * |Ch| + 11) / c
  have hCγ : 0 < Cγ := by positivity
  set K₀ := 16 * Cγ * Real.exp (8 * |CS|) / C₁
  have hK₀ : 0 < K₀ := by positivity
  filter_upwards [eventually_presieveExponent hc Ch, eventually_groups_small κ hκ,
    eventually_log_le_two_mul κ hκ, eventually_le_logLog 1, eventually_le_log (K₀ ^ 2),
    eventually_le_log 1, eventually_logLog_rpow_le 21 (show (0 : ℝ) < 1 / 2 by norm_num)]
    with x hγ hsmall hlogX hT hLK hL1 hT21 n hn
  obtain ⟨hγ0, -, hγC⟩ := hγ
  have hY2 := hsmall.2.2.2.2
  set L := Real.log x
  set T := logLog x
  set γ := presieveExponent c Ch x
  set S := primesIcc 2 (proxyCutoff x)
  set R := ⌈6 * T⌉₊
  have hL0 : 0 < L := by linarith
  have hLT : Real.exp T = L := exp_logLog hL0
  have hT0 : 0 < T := by linarith
  have hlogY : Real.log (proxyCutoff x) = L / T ^ 25 := by rw [proxyCutoff, log_exp]
  have hSsum : ∑ p ∈ S, (1 : ℝ) / p ≤ T + |CS| := by
    refine (hCS _ hY2).trans ?_
    have : Real.log (Real.log (proxyCutoff x)) ≤ T := by
      rw [hlogY]
      exact Real.log_le_log (by positivity) (div_le_self hL0.le (one_le_pow₀ hT))
    linarith [le_abs_self CS]
  have h8 : Real.exp (12 * T) ≤ (8 : ℝ) ^ (R + 1) := by
    have hR : 6 * T ≤ ((R + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil (6 * T)]
    have hlog8 : 2 ≤ Real.log 8 := by
      rw [le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      nlinarith [exp_pos 1]
    calc Real.exp (12 * T) ≤ Real.exp (((R + 1 : ℕ) : ℝ) * Real.log 8) :=
          exp_le_exp.2 (by nlinarith)
      _ = (8 : ℝ) ^ (R + 1) := by rw [Real.exp_nat_mul, exp_log (by norm_num)]
  have hε : ∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p ≤
      Real.exp (8 * (T + |CS|)) / Real.exp (12 * T) :=
    (sum_powersetCard_le_exp S R).trans (div_le_div₀ (exp_pos _).le
      (exp_le_exp.2 (by linarith)) (exp_pos _) h8)
  have hε0 : 0 ≤ ∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p :=
    sum_nonneg fun u _ => prod_nonneg fun p _ => by positivity
  have hγC' : 1 / γ ≤ Cγ * T ^ 21 := hγC
  have hK : Real.log (((⌊κ * x⌋₊ + 1 : ℕ) : ℝ)) / (γ * L) ≤ 2 * Cγ * T ^ 21 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ Cγ * T ^ 21 * γ := by
      rw [div_le_iff₀ hγ0] at hγC'
      linarith
    have h2 : 2 * L * 1 ≤ 2 * L * (Cγ * T ^ 21 * γ) := mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  have hK0 : 0 ≤ Real.log (((⌊κ * x⌋₊ + 1 : ℕ) : ℝ)) / (γ * L) :=
    div_nonneg (Real.log_natCast_nonneg _) (by positivity)
  have hPi : C₁ / (L / T ^ 25) ≤ ∏ p ∈ S, (1 - (1 : ℝ) / p) := by
    rw [← hlogY]; exact hprod _ hY2
  have hPi0 : 0 < ∏ p ∈ S, (1 - (1 : ℝ) / p) := lt_of_lt_of_le (by positivity) hPi
  have hPi' : 1 / ∏ p ∈ S, (1 - (1 : ℝ) / p) ≤ L / C₁ := by
    rw [div_le_div_iff₀ hPi0 hC₁, one_mul]
    have h25 : L / T ^ 25 ≤ L := div_le_self hL0.le (one_le_pow₀ hT)
    have h1 : C₁ ≤ (∏ p ∈ S, (1 - (1 : ℝ) / p)) * (L / T ^ 25) := by
      rw [div_le_iff₀ (by positivity)] at hPi
      linarith
    have h2 : (∏ p ∈ S, (1 - (1 : ℝ) / p)) * (L / T ^ 25) ≤ (∏ p ∈ S, (1 - (1 : ℝ) / p)) * L :=
      mul_le_mul_of_nonneg_left h25 hPi0.le
    linarith
  have h52 : (5 / 2 : ℝ) ^ n ≤ Real.exp T := by
    calc (5 / 2 : ℝ) ^ n ≤ Real.exp 1 ^ n := by
          gcongr
          have := Real.exp_one_gt_d9
          linarith
      _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ Real.exp T := exp_le_exp.2 hn
  have hT21' : T ^ 21 ≤ L ^ (1 / 2 : ℝ) := by
    have := hT21
    rwa [show (21 : ℝ) = ((21 : ℕ) : ℝ) by norm_num, rpow_natCast] at this
  have hKL : K₀ ≤ L ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt hK₀.le hL0.le]
    exact hLK
  have hfin : K₀ * T ^ 21 ≤ L := by
    have := mul_le_mul hKL hT21' (by positivity) (by positivity)
    rwa [← rpow_add hL0, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, rpow_one] at this
  calc 8 * (∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p) *
        (Real.log (((⌊κ * x⌋₊ + 1 : ℕ) : ℝ)) / (γ * L)) / (∏ p ∈ S, (1 - (1 : ℝ) / p)) *
          (5 / 2) ^ n
      = 8 * (∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p) *
        (Real.log (((⌊κ * x⌋₊ + 1 : ℕ) : ℝ)) / (γ * L)) * (1 / ∏ p ∈ S, (1 - (1 : ℝ) / p)) *
          (5 / 2) ^ n := by ring
    _ ≤ 8 * (Real.exp (8 * (T + |CS|)) / Real.exp (12 * T)) * (2 * Cγ * T ^ 21) * (L / C₁) *
          Real.exp T := by
        gcongr
    _ = K₀ * T ^ 21 * (L * Real.exp (8 * T) * Real.exp T / Real.exp (12 * T)) := by
        simp only [K₀]
        rw [mul_add, exp_add]
        field_simp
        norm_num
    _ = K₀ * T ^ 21 * Real.exp (-(2 * T)) := by
        congr 1
        rw [← hLT, ← exp_add, ← exp_add, ← exp_sub]
        ring_nf
    _ ≤ L * Real.exp (-(2 * T)) := by gcongr
    _ = Real.exp (-T) := by
        rw [← hLT, ← exp_add]
        ring_nf
lemma natCast_le_of_le_compositeCutoff {Cj x: ℝ} (hs: 0 ≤ logLogLog x) {j: ℕ}
    (hj : j ≤ compositeCutoff Cj x) : (j : ℝ) ≤ (|Cj| + 1) * (logLogLog x + 1) := by
  have h1 : (j : ℝ) ≤ ⌈Cj * logLogLog x⌉₊ := by exact_mod_cast hj
  have h2 : (⌈Cj * logLogLog x⌉₊ : ℝ) ≤ max (Cj * logLogLog x) 0 + 1 :=
    (Nat.cast_le.2 (Nat.ceil_mono (le_max_left _ 0))).trans
      (Nat.ceil_lt_add_one (le_max_right _ _)).le
  have h3 : max (Cj * logLogLog x) 0 ≤ |Cj| * logLogLog x :=
    max_le ((le_abs_self (Cj * logLogLog x)).trans (by rw [abs_mul, abs_of_nonneg hs]))
      (by positivity)
  nlinarith [abs_nonneg Cj]
lemma pow_le_exp_of_cube {B₀ T a Cj: ℝ} (hB₀: 1 ≤ B₀) (hT: 1 ≤ T) (ha: 0 < a) {j: ℕ}
    (hj : (j : ℝ) ≤ (|Cj| + 1) * (Real.log T + 1))
    (hcube : 4 * (|Cj| + 1) * (Real.log B₀ + 46) / a * (Real.log T + 1) ^ 3 ≤ T) :
    (B₀ * T ^ 46) ^ j ≤ Real.exp (a * T / 4) := by
  set s := Real.log T
  have hs0 : 0 ≤ s := Real.log_nonneg hT
  have hlB : 0 ≤ Real.log B₀ := Real.log_nonneg hB₀
  have hT0 : 0 < T := by linarith
  have hBT : Real.log (B₀ * T ^ 46) ≤ (Real.log B₀ + 46) * (s + 1) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have hl0 : 0 ≤ Real.log (B₀ * T ^ 46) := Real.log_nonneg (by
    have : 1 ≤ T ^ 46 := one_le_pow₀ hT
    nlinarith)
  rw [← exp_log (show 0 < (B₀ * T ^ 46) ^ j by positivity), Real.log_pow]
  refine exp_le_exp.2 ?_
  have h1 : (j : ℝ) * Real.log (B₀ * T ^ 46) ≤
      (|Cj| + 1) * (s + 1) * ((Real.log B₀ + 46) * (s + 1)) :=
    mul_le_mul hj hBT hl0 (by positivity)
  have h3 : (s + 1) ^ 2 ≤ (s + 1) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4 : (|Cj| + 1) * (s + 1) * ((Real.log B₀ + 46) * (s + 1)) =
      a / 4 * (4 * (|Cj| + 1) * (Real.log B₀ + 46) / a * (s + 1) ^ 2) := by
    field_simp
  have hD : 0 ≤ 4 * (|Cj| + 1) * (Real.log B₀ + 46) / a := by positivity
  have h5 : a / 4 * (4 * (|Cj| + 1) * (Real.log B₀ + 46) / a * (s + 1) ^ 2) ≤
      a / 4 * (4 * (|Cj| + 1) * (Real.log B₀ + 46) / a * (s + 1) ^ 3) := by
    gcongr
  have h6 : a / 4 * (4 * (|Cj| + 1) * (Real.log B₀ + 46) / a * (s + 1) ^ 3) ≤ a / 4 * T :=
    mul_le_mul_of_nonneg_left hcube (by positivity)
  linarith
lemma two_div_le_of {γ L T Cγ B₀: ℝ} (hγ0: 0 < γ) (hL0: 0 < L) (hT: 1 ≤ T)
    (hγC : 1 / γ ≤ Cγ * T ^ 21) (hB : 2 * Cγ ≤ B₀) : 2 / (γ * L) ≤ B₀ * T ^ 46 / L := by
  have h1 : 2 / (γ * L) = 2 * (1 / γ) / L := by field_simp
  rw [h1]
  refine div_le_div_of_nonneg_right ?_ hL0.le
  have hCγ : 0 ≤ Cγ := by
    have : 0 < 1 / γ := by positivity
    have : 0 < Cγ * T ^ 21 := by linarith
    by_contra h
    push Not at h
    nlinarith [pow_pos (show 0 < T by linarith) 21]
  calc 2 * (1 / γ) ≤ 2 * (Cγ * T ^ 21) := by gcongr
    _ = 2 * Cγ * T ^ 21 := by ring
    _ ≤ B₀ * T ^ 21 := by gcongr
    _ ≤ B₀ * T ^ 46 := by
        have : T ^ 21 ≤ T ^ 46 := pow_le_pow_right₀ hT (by norm_num)
        have : 0 ≤ B₀ := by linarith
        gcongr
lemma free_factor_le_of {Pi Sr lX lY γ L T C₁ Cγ B₀: ℝ} (hC₁: 0 < C₁) (hγ0: 0 < γ)
    (hL0 : 0 < L) (hT : 1 ≤ T) (hlY : lY = L / T ^ 25) (hPi : C₁ / lY ≤ Pi)
    (hSr : Sr ≤ (lX / lY) ^ 2 * Real.exp 1) (hSr0 : 0 ≤ Sr) (hlX0 : 0 ≤ lX) (hlX : lX ≤ 2 * L)
    (hγC : 1 / γ ≤ Cγ * T ^ 21) (hB : 4 * Real.exp 1 * Cγ / C₁ ≤ B₀) :
    1 / (Pi * (γ * L)) * Sr ≤ B₀ * T ^ 46 := by
  have hlY0 : 0 < lY := by rw [hlY]; positivity
  have hPi0 : 0 < Pi := lt_of_lt_of_le (by positivity) hPi
  have hCγ : 0 ≤ Cγ := by
    have : 0 < 1 / γ := by positivity
    by_contra h
    push Not at h
    nlinarith [pow_pos (show 0 < T by linarith) 21]
  have h1 : 1 / (Pi * (γ * L)) ≤ lY / (C₁ * (γ * L)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    rw [div_le_iff₀ hlY0] at hPi
    nlinarith [mul_pos hγ0 hL0]
  calc 1 / (Pi * (γ * L)) * Sr ≤ lY / (C₁ * (γ * L)) * ((lX / lY) ^ 2 * Real.exp 1) :=
        mul_le_mul h1 hSr hSr0 (by positivity)
    _ = Real.exp 1 * lX ^ 2 * T ^ 25 / (C₁ * L ^ 2) * (1 / γ) := by
        rw [hlY]
        field_simp
    _ ≤ Real.exp 1 * (2 * L) ^ 2 * T ^ 25 / (C₁ * L ^ 2) * (Cγ * T ^ 21) := by
        gcongr
    _ = 4 * Real.exp 1 * Cγ / C₁ * T ^ 46 := by
        field_simp
        ring
    _ ≤ B₀ * T ^ 46 := by gcongr
lemma eventually_free_factors_le {c: ℝ} (hc: 0 < c) (Ch Cj κ: ℝ) (hκ: 1 < κ) {a: ℝ}
    (ha : 0 < a) : ∀ᶠ x : ℝ in atTop, ∀ j' : ℕ, j' + 1 ≤ compositeCutoff Cj x →
      2 / (presieveExponent c Ch x * Real.log x) *
        (1 / ((∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) *
          (presieveExponent c Ch x * Real.log x)) *
          ∑ a ∈ (Icc 1 (⌊κ * x⌋₊ + 1)).filter (IsYRough (proxyCutoff x)), (1 : ℝ) / a) ^ j' ≤
        Real.exp (a * logLog x / 4) / Real.log x := by
  obtain ⟨C₁, hC₁, hprod⟩ := exists_prod_one_sub_ge
  obtain ⟨E, hE, hM⟩ := mertens_second
  obtain ⟨B₀, hB1, hB2, hB₀⟩ : ∃ B₀ : ℝ, 2 * (4 * (8 * |Ch| + 11) / c) ≤ B₀ ∧
      4 * Real.exp 1 * (4 * (8 * |Ch| + 11) / c) / C₁ ≤ B₀ ∧ 1 ≤ B₀ :=
    ⟨max (max _ _) 1, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  filter_upwards [eventually_presieveExponent hc Ch, eventually_groups_small κ hκ,
    eventually_log_le_two_mul κ hκ, eventually_le_logLog 1, eventually_le_log 1,
    eventually_logLog_rpow_le 26 one_pos, eventually_le_logLog (2 * E + 1),
    eventually_mul_logLogLog_cube_le (4 * (|Cj| + 1) * (Real.log B₀ + 46) / a)]
    with x hγ hsmall hlogX hT hL1 hT26 hTE hcube j' hj'
  obtain ⟨hγ0, -, hγC⟩ := hγ
  obtain ⟨-, -, hxX, hYx, hY2⟩ := hsmall
  have hL0 : 0 < Real.log x := by linarith
  have hlogY : Real.log (proxyCutoff x) = Real.log x / logLog x ^ 25 := by
    rw [proxyCutoff, log_exp]
  have hlogY0 : 0 < Real.log (proxyCutoff x) := by rw [hlogY]; positivity
  have hYX : proxyCutoff x ≤ ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) := hYx.trans hxX
  have hT26' : logLog x ^ 26 ≤ Real.log x := by
    have := hT26
    rwa [show (26 : ℝ) = ((26 : ℕ) : ℝ) by norm_num, rpow_natCast, rpow_one] at this
  have hrough := sum_inv_rough_le hM (Z := ⌊κ * x⌋₊ + 1) hY2 hYX
  have hEY : 2 * E / Real.log (proxyCutoff x) ≤ 1 := by
    rw [div_le_one hlogY0, hlogY, le_div_iff₀ (by positivity)]
    have h1 : 2 * E * logLog x ^ 25 ≤ logLog x * logLog x ^ 25 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : logLog x * logLog x ^ 25 = logLog x ^ 26 := by ring
    exact h1.trans (le_of_eq_of_le h2 hT26')
  have hSr : ∑ a ∈ (Icc 1 (⌊κ * x⌋₊ + 1)).filter (IsYRough (proxyCutoff x)), (1 : ℝ) / a ≤
      (Real.log ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) / Real.log (proxyCutoff x)) ^ 2 * Real.exp 1 := by
    have heq : Real.exp (2 * (Real.log (Real.log ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) /
        Real.log (proxyCutoff x)) + E / Real.log (proxyCutoff x))) =
        (Real.log ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) / Real.log (proxyCutoff x)) ^ 2 *
          Real.exp (2 * E / Real.log (proxyCutoff x)) := by
      rw [mul_add, exp_add, show 2 * Real.log (Real.log ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) /
        Real.log (proxyCutoff x)) = ((2 : ℕ) : ℝ) * Real.log (Real.log ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) /
          Real.log (proxyCutoff x)) by norm_num, Real.exp_nat_mul,
        exp_log (div_pos (by linarith [Real.log_le_log (by linarith) hYX]) hlogY0)]
      ring_nf
    refine hrough.trans (heq.le.trans ?_)
    gcongr
  have hH := free_factor_le_of hC₁ hγ0 hL0 hT hlogY (hprod _ hY2) hSr
    (sum_nonneg fun _ _ => by positivity) (Real.log_natCast_nonneg _) hlogX hγC
    hB2
  have hpre := two_div_le_of hγ0 hL0 hT hγC hB1
  have hpow := pow_le_exp_of_cube hB₀ hT ha (j := j' + 1)
    (natCast_le_of_le_compositeCutoff (Real.log_nonneg hT) hj') hcube
  have hH0 : 0 ≤ 1 / ((∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) *
      (presieveExponent c Ch x * Real.log x)) *
      ∑ a ∈ (Icc 1 (⌊κ * x⌋₊ + 1)).filter (IsYRough (proxyCutoff x)), (1 : ℝ) / a := by
    have hPi0 : 0 ≤ ∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p) :=
      le_trans (by positivity) (hprod _ hY2)
    have : 0 ≤ ∑ a ∈ (Icc 1 (⌊κ * x⌋₊ + 1)).filter (IsYRough (proxyCutoff x)), (1 : ℝ) / a :=
      sum_nonneg fun _ _ => by positivity
    positivity
  calc _ ≤ B₀ * logLog x ^ 46 / Real.log x * (B₀ * logLog x ^ 46) ^ j' := by
        gcongr
    _ = (B₀ * logLog x ^ 46) ^ (j' + 1) / Real.log x := by ring
    _ ≤ _ := by gcongr
lemma err_le_of {N Cnt Xr A1 lX L T lY M γ Cγ R1: ℝ} {k: ℕ} (hXr: 0 ≤ Xr) (hT: 1 ≤ T)
    (hLT : Real.exp T = L) (hN : N ≤ Real.exp (R1 * (lY + 1)))
    (hCnt0 : 0 ≤ Cnt) (hCnt : Cnt ≤ Real.exp (2 * T * (M + 1))) (hA1 : 0 < A1)
    (hA : Real.exp (γ * L) ≤ A1) (hlX : 0 ≤ lX) (hlog : (1 + lX) ^ k ≤ Real.exp (T * (T + 2)))
    (hlY : lY = L / T ^ 25) (hR1 : R1 ≤ 8 * T) (hCγ : 0 < Cγ)
    (hγ : L / (Cγ * T ^ 21) ≤ γ * L) (h1 : 16 * Cγ ≤ T ^ 3) (h2 : T + 16 ≤ M)
    (h3 : 6 * Cγ * T ^ 22 * M ≤ L) :
    N * (2 + 4 * Cnt) * (Xr / A1 * (1 + lX) ^ k) ≤ Xr * Real.exp (-T) / L := by
  have hL0 : 0 < L := by rw [← hLT]; exact exp_pos T
  have hT0 : 0 < T := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hlY0 : 0 ≤ lY := by rw [hlY]; positivity
  have hC6 : 2 + 4 * Cnt ≤ 6 * Real.exp (2 * T * (M + 1)) := by
    have : 1 ≤ Real.exp (2 * T * (M + 1)) := one_le_exp (by positivity)
    linarith
  have hXA : Xr / A1 ≤ Xr * Real.exp (-(γ * L)) := by
    rw [exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hXr (exp_pos _) hA
  have hprod : N * (2 + 4 * Cnt) * (Xr / A1 * (1 + lX) ^ k) ≤
      Real.exp (R1 * (lY + 1)) * (6 * Real.exp (2 * T * (M + 1))) *
        (Xr * Real.exp (-(γ * L)) * Real.exp (T * (T + 2))) := by
    have hpow0 : 0 ≤ (1 + lX) ^ k := pow_nonneg (by linarith) k
    have hA0 : 0 ≤ Xr / A1 := div_nonneg hXr hA1.le
    gcongr
  refine hprod.trans ?_
  have hexp : R1 * (lY + 1) + 2 * T * (M + 1) + T * (T + 2) - γ * L + 2 + 2 * T ≤ 0 := by
    have e1 : R1 * (lY + 1) ≤ 8 * L / T ^ 24 + 8 * T := by
      rw [hlY]
      have : R1 * (L / T ^ 25) ≤ 8 * T * (L / T ^ 25) :=
        mul_le_mul_of_nonneg_right hR1 (by positivity)
      have h8 : 8 * T * (L / T ^ 25) = 8 * L / T ^ 24 := by field_simp
      nlinarith
    have e2 : T * (T + 2) + 2 * T + 2 + 2 * T + 8 * T ≤ T * M := by nlinarith
    have e3 : 8 * L / T ^ 24 ≤ L / (2 * (Cγ * T ^ 21)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 16 * Cγ * T ^ 21 ≤ T ^ 24 := by
        have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ T ^ 21 by positivity)
        calc 16 * Cγ * T ^ 21 ≤ T ^ 3 * T ^ 21 := this
          _ = T ^ 24 := by ring
      nlinarith
    have e4 : 3 * T * M ≤ L / (2 * (Cγ * T ^ 21)) := by
      rw [le_div_iff₀ (by positivity)]
      have : 6 * Cγ * T ^ 22 * M = 3 * T * M * (2 * (Cγ * T ^ 21)) := by ring
      linarith
    have e5 : L / (2 * (Cγ * T ^ 21)) + L / (2 * (Cγ * T ^ 21)) = L / (Cγ * T ^ 21) := by
      field_simp
      ring
    nlinarith
  have hfin : Real.exp (R1 * (lY + 1)) * (6 * Real.exp (2 * T * (M + 1))) *
      (Xr * Real.exp (-(γ * L)) * Real.exp (T * (T + 2))) =
      Xr * (6 * Real.exp (R1 * (lY + 1) + 2 * T * (M + 1) + T * (T + 2) - γ * L)) := by
    rw [sub_eq_add_neg, exp_add, exp_add, exp_add]
    ring
  rw [hfin]
  have h6 : 6 * Real.exp (R1 * (lY + 1) + 2 * T * (M + 1) + T * (T + 2) - γ * L) ≤
      Real.exp (-T) / L := by
    have hEL : Real.exp (-T) / L = Real.exp (-T - T) := by
      conv_lhs => rw [← hLT]
      rw [← exp_sub]
    rw [hEL]
    have : (6 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp 2
      have h2' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← exp_add]; norm_num
      have := Real.exp_one_gt_d9
      nlinarith
    calc 6 * Real.exp (R1 * (lY + 1) + 2 * T * (M + 1) + T * (T + 2) - γ * L)
        ≤ Real.exp 2 * Real.exp (R1 * (lY + 1) + 2 * T * (M + 1) + T * (T + 2) - γ * L) := by
          gcongr
      _ = Real.exp (R1 * (lY + 1) + 2 * T * (M + 1) + T * (T + 2) - γ * L + 2) := by
          rw [← exp_add]; ring_nf
      _ ≤ Real.exp (-T - T) := exp_le_exp.2 (by linarith)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h6 hXr
lemma eventually_err_le {c: ℝ} (hc: 0 < c) (Ch Cj κ: ℝ) (hκ: 1 < κ): ∀ᶠ x: ℝ in atTop,
    ∀ j' : ℕ, j' + 1 ≤ compositeCutoff Cj x → ∀ F : Finset (Finset ℕ),
      (F.card : ℝ) ≤ logLog x → (∀ g ∈ F, (g.card : ℝ) ≤ Real.exp (Real.log x ^ (46 / 100 : ℝ))) →
      (((primesIcc 2 (proxyCutoff x)).powerset.filter (·.card ≤ ⌈6 * logLog x⌉₊ + 1)).card : ℝ) *
          (2 + 4 * ∏ g ∈ F, ((lowSubsets g).card : ℝ)) *
          ((((⌊κ * x⌋₊ + 1 : ℕ) : ℝ)) / (⌊x ^ presieveExponent c Ch x⌋₊ + 1) *
            (1 + Real.log (((⌊κ * x⌋₊ + 1 : ℕ) : ℝ))) ^ (j' + 1)) ≤
        (((⌊κ * x⌋₊ + 1 : ℕ) : ℝ)) * Real.exp (-logLog x) / Real.log x := by
  obtain ⟨Cγ, hCγdef⟩ : ∃ Cγ : ℝ, Cγ = 4 * (8 * |Ch| + 11) / c := ⟨_, rfl⟩
  have hCγ : 0 < Cγ := by rw [hCγdef]; positivity
  filter_upwards [eventually_presieveExponent hc Ch, eventually_groups_small κ hκ,
    eventually_log_le_two_mul κ hκ, eventually_le_logLog (16 * Cγ + 18), eventually_le_log 1,
    eventually_logLog_rpow_le 2 (show (0 : ℝ) < 46 / 100 by norm_num),
    eventually_logLog_rpow_le 23 (show (0 : ℝ) < 54 / 100 by norm_num),
    eventually_mul_logLogLog_cube_le (|Cj| + 1), eventually_gt_atTop 1]
    with x hγ hsmall hlogX hT hL1 hT2 hT23 hcube hx j' hj' F hF hFg
  obtain ⟨hγ0, -, hγC⟩ := hγ
  rw [← hCγdef] at hγC
  obtain ⟨-, -, hxX, hYx, hY2⟩ := hsmall
  have hL0 : 0 < Real.log x := by linarith
  have hT1 : 1 ≤ logLog x := by linarith
  have hT0 : 0 < logLog x := by linarith
  have hLT : Real.exp (logLog x) = Real.log x := exp_logLog hL0
  have hs0 : 0 ≤ logLogLog x := Real.log_nonneg hT1
  have hlogY : Real.log (proxyCutoff x) = Real.log x / logLog x ^ 25 := by
    rw [proxyCutoff, log_exp]
  have hM0 : 0 ≤ Real.log x ^ (46 / 100 : ℝ) := by positivity
  have hk : ((j' + 1 : ℕ) : ℝ) ≤ logLog x := by
    have h1 := natCast_le_of_le_compositeCutoff hs0 hj'
    have h2 : (logLogLog x + 1) ≤ (logLogLog x + 1) ^ 3 :=
      le_self_pow₀ (by linarith) (by norm_num)
    have : 0 ≤ |Cj| + 1 := by positivity
    nlinarith
  have hN : (((primesIcc 2 (proxyCutoff x)).powerset.filter
      (·.card ≤ ⌈6 * logLog x⌉₊ + 1)).card : ℝ) ≤
      Real.exp (((⌈6 * logLog x⌉₊ + 1 : ℕ) : ℝ) * (Real.log (proxyCutoff x) + 1)) := by
    refine (card_filter_powerset_primesIcc_le (by linarith) _).trans ?_
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by linarith) ?_ _
    rw [exp_add, exp_log (by linarith)]
    have := Real.exp_one_gt_d9
    nlinarith
  have hCnt : ∏ g ∈ F, ((lowSubsets g).card : ℝ) ≤
      Real.exp (2 * logLog x * (Real.log x ^ (46 / 100 : ℝ) + 1)) := by
    have hg : ∀ g ∈ F, ((lowSubsets g).card : ℝ) ≤
        Real.exp (2 * (Real.log x ^ (46 / 100 : ℝ) + 1)) := by
      intro g hg
      refine (card_lowSubsets_le g).trans ?_
      have h1 : (g.card : ℝ) + 1 ≤ Real.exp (Real.log x ^ (46 / 100 : ℝ) + 1) := by
        rw [exp_add]
        have := hFg g hg
        have := one_le_exp hM0
        have := Real.exp_one_gt_d9
        nlinarith
      calc ((g.card : ℝ) + 1) ^ 2 ≤ Real.exp (Real.log x ^ (46 / 100 : ℝ) + 1) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = Real.exp (2 * (Real.log x ^ (46 / 100 : ℝ) + 1)) := by
            rw [← Real.exp_nat_mul]; norm_num
    calc ∏ g ∈ F, ((lowSubsets g).card : ℝ)
        ≤ ∏ _g ∈ F, Real.exp (2 * (Real.log x ^ (46 / 100 : ℝ) + 1)) :=
          prod_le_prod₀ (fun _ _ => by positivity) hg
      _ = Real.exp ((F.card : ℝ) * (2 * (Real.log x ^ (46 / 100 : ℝ) + 1))) := by
          rw [prod_const, Real.exp_nat_mul]
      _ ≤ _ := by
          refine exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_right hF
            (show 0 ≤ 2 * (Real.log x ^ (46 / 100 : ℝ) + 1) by positivity)
          linarith
  have hA : Real.exp (presieveExponent c Ch x * Real.log x) ≤
      (⌊x ^ presieveExponent c Ch x⌋₊ : ℝ) + 1 := by
    have hx0 : 0 < x := by linarith
    rw [mul_comm, ← rpow_def_of_pos hx0]
    exact (Nat.lt_floor_add_one _).le
  have hlog : (1 + Real.log (((⌊κ * x⌋₊ + 1 : ℕ) : ℝ))) ^ (j' + 1) ≤
      Real.exp (logLog x * (logLog x + 2)) := by
    have h1 : 1 + Real.log (((⌊κ * x⌋₊ + 1 : ℕ) : ℝ)) ≤ Real.exp (logLog x + 2) := by
      rw [exp_add, hLT]
      have : (3 : ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp 2
        linarith
      nlinarith
    calc (1 + Real.log (((⌊κ * x⌋₊ + 1 : ℕ) : ℝ))) ^ (j' + 1)
        ≤ Real.exp (logLog x + 2) ^ (j' + 1) :=
          pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg (⌊κ * x⌋₊ + 1)]) h1 _
      _ = Real.exp (((j' + 1 : ℕ) : ℝ) * (logLog x + 2)) := by rw [Real.exp_nat_mul]
      _ ≤ _ := exp_le_exp.2 (by nlinarith)
  have hR1 : (((⌈6 * logLog x⌉₊ + 1 : ℕ) : ℝ)) ≤ 8 * logLog x := by
    push_cast
    have := Nat.ceil_lt_add_one (show 0 ≤ 6 * logLog x by positivity)
    linarith
  have hγ' : Real.log x / (Cγ * logLog x ^ 21) ≤ presieveExponent c Ch x * Real.log x := by
    rw [div_le_iff₀ (by positivity)]
    have h : 1 ≤ Cγ * logLog x ^ 21 * presieveExponent c Ch x := by
      rw [div_le_iff₀ hγ0] at hγC
      linarith
    calc Real.log x = Real.log x * 1 := by ring
      _ ≤ Real.log x * (Cγ * logLog x ^ 21 * presieveExponent c Ch x) :=
          mul_le_mul_of_nonneg_left h hL0.le
      _ = presieveExponent c Ch x * Real.log x * (Cγ * logLog x ^ 21) := by ring
  have h1 : 16 * Cγ ≤ logLog x ^ 3 := by
    have : logLog x ≤ logLog x ^ 3 := le_self_pow₀ hT1 (by norm_num)
    linarith
  have hT2' : logLog x ^ 2 ≤ Real.log x ^ (46 / 100 : ℝ) := by
    have := hT2
    rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast] at this
  have hT23' : logLog x ^ 23 ≤ Real.log x ^ (54 / 100 : ℝ) := by
    have := hT23
    rwa [show (23 : ℝ) = ((23 : ℕ) : ℝ) by norm_num, rpow_natCast] at this
  have h2 : logLog x + 16 ≤ Real.log x ^ (46 / 100 : ℝ) := by
    have hT18 : 18 ≤ logLog x := by linarith only [hT, hCγ]
    have : logLog x + 16 ≤ logLog x ^ 2 := by nlinarith only [hT18]
    linarith only [this, hT2']
  have h3 : 6 * Cγ * logLog x ^ 22 * Real.log x ^ (46 / 100 : ℝ) ≤ Real.log x := by
    have h4 : 6 * Cγ * logLog x ^ 22 ≤ logLog x ^ 23 := by
      have : 6 * Cγ ≤ logLog x := by linarith
      calc 6 * Cγ * logLog x ^ 22 ≤ logLog x * logLog x ^ 22 := by gcongr
        _ = logLog x ^ 23 := by ring
    calc 6 * Cγ * logLog x ^ 22 * Real.log x ^ (46 / 100 : ℝ)
        ≤ Real.log x ^ (54 / 100 : ℝ) * Real.log x ^ (46 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right (h4.trans hT23') hM0
      _ = Real.log x := by rw [← rpow_add hL0]; norm_num
  have hA1 : (0 : ℝ) < (⌊x ^ presieveExponent c Ch x⌋₊ : ℝ) + 1 := by positivity
  have hCnt0 : 0 ≤ ∏ g ∈ F, ((lowSubsets g).card : ℝ) := prod_nonneg fun _ _ => by positivity
  have key := err_le_of (Xr := (((⌊κ * x⌋₊ + 1 : ℕ) : ℝ))) (k := j' + 1) (Nat.cast_nonneg _) hT1
    hLT hN hCnt0 hCnt hA1 hA (Real.log_natCast_nonneg _) hlog hlogY hR1 hCγ hγ' h1 h2 h3
  exact key
end
end Erdos408
end

section
namespace Erdos408
open Finset Filter Real
noncomputable section
def failureDecay: ℝ := chernoffTheta / 4500
lemma failureDecay_pos: 0 < failureDecay := by
  unfold failureDecay
  have := chernoffTheta_pos
  positivity
lemma failureDecay_le_one: failureDecay ≤ 1 := by
  unfold failureDecay
  have := chernoffTheta_le_one
  linarith
lemma one_sub_pow_le_exp {n: ℕ} {T: ℝ} (hn: T / 15 ≤ n) :
    (1 - chernoffTheta * (1 / 4) / 75) ^ n ≤ Real.exp (-(failureDecay * T)) := by
  have hθ := chernoffTheta_pos
  have hθ1 := chernoffTheta_le_one
  have h0 : 0 ≤ 1 - chernoffTheta * (1 / 4) / 75 := by linarith
  calc (1 - chernoffTheta * (1 / 4) / 75) ^ n ≤ Real.exp (-(chernoffTheta * (1 / 4) / 75)) ^ n :=
        pow_le_pow_left₀ h0 (one_sub_le_exp_neg _) n
    _ = Real.exp (-(chernoffTheta * (1 / 4) / 75 * n)) := by
        rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-(failureDecay * T)) := by
        refine exp_le_exp.2 ?_
        unfold failureDecay
        have : chernoffTheta / 4500 * T ≤ chernoffTheta * (1 / 4) / 75 * n := by
          have := mul_le_mul_of_nonneg_left hn (show 0 ≤ chernoffTheta / 300 by positivity)
          linarith
        linarith
theorem eventually_freeFactorSum_le {c: ℝ} (hc: 0 < c) (Ch Cj κ: ℝ) (hκ: 1 < κ) :
    ∀ᶠ x : ℝ in atTop, ∀ j' : ℕ, j' + 1 ≤ compositeCutoff Cj x →
      ∀ F ∈ ({smallGroups x, bigGroups x} : Finset (Finset (Finset ℕ))),
        freeFactorSum x (presieveExponent c Ch x) (1 / 4) j' (⌊κ * x⌋₊ + 1) F ≤
          (⌊κ * x⌋₊ + 1 : ℕ) / Real.log x *
            (2 * Real.exp (failureDecay * logLog x / 4) *
              (Real.exp (-(failureDecay * logLog x)) + Real.exp (-logLog x)) +
                Real.exp (-logLog x)) := by
  filter_upwards [eventually_candidateGroups, eventually_sideGroup, eventually_card_families_ge,
    eventually_groups_small κ hκ, eventually_presieveExponent hc Ch,
    eventually_one_le_dampedDensity_mul hc Ch, eventually_candKappa_pow_mul_le,
    eventually_delta_le hc Ch κ hκ, eventually_free_factors_le hc Ch Cj κ hκ failureDecay_pos,
    eventually_err_le hc Ch Cj κ hκ, eventually_gt_atTop 1, eventually_le_log 1]
    with x hgroups hside hcard hsmall hγ hDγL hκE hδ hH herr hx hlogx j' hj' F hF
  obtain ⟨hγ0, hγ1, -⟩ := hγ
  obtain ⟨hgS, hPX, hxX, -, -⟩ := hsmall
  have hFC : F ⊆ candidateGroups x := by
    rcases mem_insert.1 hF with h | h
    · rw [h]; exact subset_union_left
    · rw [mem_singleton.1 h]; exact subset_union_right
  have hFT : (F.card : ℝ) ≤ logLog x ∧ logLog x / 15 ≤ F.card := by
    rcases mem_insert.1 hF with h | h
    · rw [h]; exact ⟨hgroups.2.2.2.2.1, hcard.1⟩
    · rw [mem_singleton.1 h]; exact ⟨hgroups.2.2.2.2.2.1, hcard.2⟩
  exact freeFactorSum_le_of_facts (⌈6 * logLog x⌉₊) failureDecay hx hlogx hγ0 hγ1 hside hFC
    (fun g hg => (hgS g (hFC hg)).1) hxX hPX (hDγL (j' + 1) (by omega)) (hκE (j' + 1) (by omega))
    (one_sub_pow_le_exp hFT.2) (hδ F.card hFT.1) (hH j' hj')
    (herr j' hj' F hFT.1 fun g hg => (hgS g (hFC hg)).2)
lemma final_le {a T L X x κ S₁ S₂: ℝ} (ha0: 0 < a) (ha1: a ≤ 1) (hT: 0 ≤ T)
    (hLT : Real.exp T = L) (hX0 : 0 ≤ X) (hX : X ≤ 2 * κ * x)
    (hS₁ : S₁ ≤ X / L * (2 * Real.exp (a * T / 4) * (Real.exp (-(a * T)) + Real.exp (-T)) +
      Real.exp (-T)))
    (hS₂ : S₂ ≤ X / L * (2 * Real.exp (a * T / 4) * (Real.exp (-(a * T)) + Real.exp (-T)) +
      Real.exp (-T))) :
    Real.exp (a / 4 * T) * (S₁ + S₂) ≤ 20 * κ * (x / L) * L ^ (-(a / 2)) := by
  have hL0 : 0 < L := by rw [← hLT]; exact exp_pos T
  have hxκ : 0 ≤ 2 * κ * x := hX0.trans hX
  have h1 : Real.exp (-T) ≤ Real.exp (-(a * T)) := exp_le_exp.2 (by nlinarith)
  have h2 : Real.exp (-(a * T)) ≤ Real.exp (-(3 * a * T / 4)) := exp_le_exp.2 (by nlinarith)
  have hB : 2 * Real.exp (a * T / 4) * (Real.exp (-(a * T)) + Real.exp (-T)) + Real.exp (-T) ≤
      5 * Real.exp (-(3 * a * T / 4)) := by
    have h3 : Real.exp (a * T / 4) * Real.exp (-(a * T)) = Real.exp (-(3 * a * T / 4)) := by
      rw [← exp_add]; ring_nf
    have h4 : 0 ≤ Real.exp (a * T / 4) := (exp_pos _).le
    have h5 : Real.exp (a * T / 4) * Real.exp (-T) ≤ Real.exp (a * T / 4) * Real.exp (-(a * T)) :=
      mul_le_mul_of_nonneg_left h1 h4
    nlinarith
  have hXL : 0 ≤ X / L := div_nonneg hX0 hL0.le
  have hsum : S₁ + S₂ ≤ X / L * (10 * Real.exp (-(3 * a * T / 4))) := by
    have := mul_le_mul_of_nonneg_left hB hXL
    linarith
  have hrpow : L ^ (-(a / 2)) = Real.exp (-(a / 2 * T)) := by
    rw [rpow_def_of_pos hL0, ← hLT, log_exp]
    ring_nf
  rw [hrpow]
  calc Real.exp (a / 4 * T) * (S₁ + S₂)
      ≤ Real.exp (a / 4 * T) * (X / L * (10 * Real.exp (-(3 * a * T / 4)))) :=
        mul_le_mul_of_nonneg_left hsum (exp_pos _).le
    _ = 10 * (X / L) * Real.exp (-(a / 2 * T)) := by
        rw [show Real.exp (-(a / 2 * T)) = Real.exp (a / 4 * T) * Real.exp (-(3 * a * T / 4)) by
          rw [← exp_add]; ring_nf]
        ring
    _ ≤ 10 * (2 * κ * x / L) * Real.exp (-(a / 2 * T)) := by
        gcongr
    _ = 20 * κ * (x / L) * Real.exp (-(a / 2 * T)) := by ring
end
end Erdos408
end

section
namespace Erdos408
open Filter
theorem exists_failure_mass_le (c Ch Cj κ: ℝ) (hc: 0 < c) (hκ: 1 < κ) :
    ∃ c₁ c₂ c₃ C : ℝ, 0 < c₁ ∧ c₁ ≤ 1 / 4 ∧ 0 < c₂ ∧ 0 < c₃ ∧ ∀ᶠ x : ℝ in atTop,
      ∀ j : ℕ, 2 ≤ j → j ≤ compositeCutoff Cj x →
        ∑ w ∈ Finset.Icc 1 ⌊κ * x⌋₊ with x / κ ≤ ((w : ℕ) : ℝ),
            proxyCoeff x (presieveExponent c Ch x) j (w + 1) * failureProb c₁ c₂ x w ≤
          C * (x / Real.log x) * Real.log x ^ (-c₃) := by
  refine ⟨1 / 4, failureDecay / 4, failureDecay / 2, 20 * κ, by norm_num, le_rfl,
    by have := failureDecay_pos; positivity, by have := failureDecay_pos; positivity, ?_⟩
  filter_upwards [eventually_freeFactorSum_le hc Ch Cj κ hκ, eventually_candidateGroups,
    eventually_presieveExponent hc Ch, eventually_gt_atTop 1, eventually_le_log 1,
    eventually_le_logLog 1] with x hfree hgroups hγ hx hlog hT j hj hjJ
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hγx : 1 ≤ x ^ presieveExponent c Ch x := Real.one_le_rpow hx.le hγ.1.le
  have hred := sum_proxyCoeff_mul_failureProb_le (c₁ := 1 / 4) (c₂ := failureDecay / 4)
    (κ := κ) (by norm_num) (by norm_num) hγx (fun g hg => (hgroups.1 g hg).1) j'
  refine hred.trans ?_
  have h1 := hfree j' hjJ (smallGroups x) (by simp)
  have h2 := hfree j' hjJ (bigGroups x) (by simp)
  have hX : ((⌊κ * x⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * κ * x := by
    push_cast
    have := Nat.floor_le (show 0 ≤ κ * x by positivity)
    nlinarith
  exact final_le failureDecay_pos failureDecay_le_one (by linarith)
    (exp_logLog (by linarith)) (Nat.cast_nonneg _) hX h1 h2
theorem exists_sum_proxyCore_sq_le (c Ch Cj κ: ℝ) (hc: 0 < c) (hκ: 1 < κ) :
    ∃ C₅ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ j : ℕ, 2 ≤ j → j ≤ compositeCutoff Cj x →
      ∑ w ∈ Finset.Icc 1 ⌊κ * x⌋₊, proxyCore x (presieveExponent c Ch x) j (w + 1) ^ 2 ≤
        x * Real.log x ^ C₅ :=
  ⟨15, eventually_sum_proxyCore_sq_le hc Ch Cj κ hκ⟩
end Erdos408
end

section
namespace Erdos408
open Filter Real
lemma eventually_endpoint_budget (a: ℝ) {c δ: ℝ} (hc: 0 < c) (hδ: 0 < δ) :
    ∀ᶠ x : ℝ in atTop,
      a * ((2 * logLog x ^ 20 / c + 1) ^ 3 + logLog x ^ 3) ≤ Real.log x ^ δ := by
  set β := (2 / c + 1) ^ 3 + 1
  filter_upwards [eventually_logLog_rpow_le 61 hδ, eventually_le_logLog (max 1 (|a| * β))]
    with x hL hT
  set T := logLog x
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  rw [show (61 : ℝ) = ((61 : ℕ) : ℝ) by norm_num, rpow_natCast] at hL
  have h20 : 1 ≤ T ^ 20 := one_le_pow₀ hT1
  have h1 : 2 * T ^ 20 / c + 1 ≤ (2 / c + 1) * T ^ 20 := by
    rw [add_mul, one_mul, mul_comm (2 / c), ← mul_div_assoc, mul_comm (T ^ 20)]
    linarith
  have h2 : (2 * T ^ 20 / c + 1) ^ 3 ≤ (2 / c + 1) ^ 3 * T ^ 60 := by
    calc (2 * T ^ 20 / c + 1) ^ 3 ≤ ((2 / c + 1) * T ^ 20) ^ 3 := by
          gcongr
      _ = (2 / c + 1) ^ 3 * T ^ 60 := by ring
  have h3 : T ^ 3 ≤ T ^ 60 := pow_le_pow_right₀ hT1 (by norm_num)
  have h4 : (2 * T ^ 20 / c + 1) ^ 3 + T ^ 3 ≤ β * T ^ 60 := by
    simp only [β]
    nlinarith
  have h5 : 0 ≤ (2 * T ^ 20 / c + 1) ^ 3 + T ^ 3 := by positivity
  have hβ : |a| * β ≤ T := (le_max_right _ _).trans hT
  calc a * ((2 * T ^ 20 / c + 1) ^ 3 + T ^ 3) ≤ |a| * ((2 * T ^ 20 / c + 1) ^ 3 + T ^ 3) :=
        mul_le_mul_of_nonneg_right (le_abs_self a) h5
    _ ≤ |a| * (β * T ^ 60) := mul_le_mul_of_nonneg_left h4 (abs_nonneg a)
    _ = |a| * β * T ^ 60 := by ring
    _ ≤ T * T ^ 60 := mul_le_mul_of_nonneg_right hβ (by positivity)
    _ = T ^ 61 := by ring
    _ ≤ _ := hL
lemma eventually_terms_budget (K: ℕ) (CN: ℝ): ∀ᶠ x: ℝ in atTop,
    (4 : ℝ) ^ (2 * logLog x) * (2 ^ K * (2 : ℝ) ^ ((K : ℝ) + max CN 0 * logLogLog x)) ≤
      Real.log x ^ (4 : ℝ) := by
  have hl2 := log_two_lt_d9
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  filter_upwards [eventually_le_logLog (4 * K * Real.log 2 * 2 + 1), eventually_le_log 1,
    eventually_mul_logLogLog_le (max CN 0 * Real.log 2) (show (0 : ℝ) < 1 / 2 by norm_num)]
    with x hT hL hs
  set T := logLog x
  have hL0 : 0 < Real.log x := by linarith
  have hLT : Real.log x = Real.exp T := (exp_log hL0).symm
  rw [hLT, ← exp_mul, rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), ← rpow_natCast (2 : ℝ) K,
    rpow_def_of_pos two_pos, rpow_def_of_pos two_pos, ← exp_add, ← exp_add]
  refine exp_le_exp.2 ?_
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  rw [hl4]
  have h1 : Real.log 2 * (2 * T) * 2 ≤ 3 * T := by
    have : 0 ≤ T := by linarith [show (0 : ℝ) ≤ 4 * K * Real.log 2 * 2 by positivity]
    nlinarith
  have h2 : 4 * K * Real.log 2 * 2 ≤ T := by linarith
  nlinarith
lemma eventually_squares_budget (κ D: ℝ): ∀ᶠ x: ℝ in atTop,
    (κ * x + 1) * Real.exp (-(Real.log x ^ (28 / 100 : ℝ))) * (6 * logLog x) ≤
      x * Real.log x ^ (-D) := by
  filter_upwards [eventually_exp_neg_rpow_le (show (0 : ℝ) < 28 / 100 by norm_num) (D + 1),
    eventually_logLog_rpow_le 1 (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_le_log ((6 * (|κ| + 1)) ^ 2), eventually_ge_atTop 1, eventually_le_logLog 0]
    with x he hT hL hx hT0
  have hL0 : 0 < Real.log x := lt_of_lt_of_le (by positivity) hL
  rw [rpow_one] at hT
  have hsq : 6 * (|κ| + 1) ≤ Real.log x ^ (1 / 2 : ℝ) := by
    rw [← sqrt_eq_rpow, le_sqrt (by positivity) hL0.le]
    exact hL
  have hhalf : Real.log x ^ (1 / 2 : ℝ) * Real.log x ^ (1 / 2 : ℝ) = Real.log x := by
    rw [← rpow_add hL0]
    norm_num
  have hDsplit : Real.log x ^ (-(D + 1)) * Real.log x = Real.log x ^ (-D) := by
    rw [← rpow_add_one hL0.ne']
    ring_nf
  have hκx : κ * x + 1 ≤ (|κ| + 1) * x := by
    nlinarith [le_abs_self κ]
  have hep := exp_pos (-(Real.log x ^ (28 / 100 : ℝ)))
  have hLD := rpow_pos_of_pos hL0 (-(D + 1))
  calc (κ * x + 1) * Real.exp (-(Real.log x ^ (28 / 100 : ℝ))) * (6 * logLog x)
      ≤ ((|κ| + 1) * x) * Real.log x ^ (-(D + 1)) * (6 * Real.log x ^ (1 / 2 : ℝ)) := by
        gcongr
    _ = x * Real.log x ^ (-(D + 1)) * (6 * (|κ| + 1) * Real.log x ^ (1 / 2 : ℝ)) := by ring
    _ ≤ x * Real.log x ^ (-(D + 1)) * (Real.log x ^ (1 / 2 : ℝ) * Real.log x ^ (1 / 2 : ℝ)) := by
        gcongr
    _ = x * Real.log x ^ (-D) := by rw [hhalf, mul_assoc, hDsplit]
end Erdos408
end

section
namespace Erdos408
open Filter Real Topology
lemma iteratedDeriv_succ_mul_id {Φ: ℝ → ℝ} (hΦ: ContDiff ℝ ((⊤ : ℕ∞): WithTop ℕ∞) Φ)
    (r : ℕ) : iteratedDeriv (r + 1) (fun y => y * Φ y) =
      fun y => y * iteratedDeriv (r + 1) Φ y + (r + 1) * iteratedDeriv r Φ y := by
  have hd : ∀ k, Differentiable ℝ (iteratedDeriv k Φ) := fun k =>
    hΦ.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _)
  induction r with
  | zero =>
    rw [iteratedDeriv_one, iteratedDeriv_zero, iteratedDeriv_one]
    funext y
    have h : HasDerivAt (fun y => y * Φ y) (1 * Φ y + y * deriv Φ y) y :=
      (hasDerivAt_id' y).mul (hΦ.differentiable (by simp) y).hasDerivAt
    rw [h.deriv]
    push_cast
    ring
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    have h : HasDerivAt (fun y => y * iteratedDeriv (r + 1) Φ y + (r + 1) * iteratedDeriv r Φ y)
        (1 * iteratedDeriv (r + 1) Φ y + y * deriv (iteratedDeriv (r + 1) Φ) y +
          (r + 1) * deriv (iteratedDeriv r Φ) y) y :=
      ((hasDerivAt_id' y).mul ((hd (r + 1)) y).hasDerivAt).add
        (((hd r) y).hasDerivAt.const_mul ((r : ℝ) + 1))
    rw [h.deriv, ← iteratedDeriv_succ, ← iteratedDeriv_succ]
    push_cast
    ring
lemma iteratedDeriv_eq_zero_of_lt {Φ: ℝ → ℝ} {κ: ℝ} (hκ: 1 < κ)
    (hsupp : ∀ y, Φ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) (r : ℕ) {y : ℝ} (hy : κ < |y|) :
    iteratedDeriv r Φ y = 0 := by
  have hκ0 : 0 < κ⁻¹ := inv_pos.2 (by linarith)
  have hopen : IsOpen {z : ℝ | κ < |z|} := isOpen_lt continuous_const continuous_abs
  have hzero : Φ =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    by_contra h
    obtain ⟨h1, h2⟩ := hsupp z h
    have : |z| = z := abs_of_pos (by linarith)
    linarith
  rw [(hzero.iteratedDeriv r).eq_of_nhds]
  simp
lemma abs_mul_iteratedDeriv_le {Φ: ℝ → ℝ} {κ: ℝ} (hκ: 1 < κ)
    (hsupp : ∀ y, Φ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) (r : ℕ) (y : ℝ) :
    |y * iteratedDeriv r Φ y| ≤ κ * |iteratedDeriv r Φ y| := by
  rcases le_or_gt |y| κ with h | h
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  · rw [iteratedDeriv_eq_zero_of_lt hκ hsupp r h]
    simp
theorem isCutoff_mul_id {κ CΦ: ℝ} {M: ℕ → ℝ} {x: ℝ} {Φ: ℝ → ℝ} (hκ: 1 < κ)
    (hT : 1 ≤ logLog x) (hΦ : IsCutoff κ CΦ M x Φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => y * Φ y) ∧
      (∀ y, y * Φ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) ∧
      ∀ (r : ℕ) (y : ℝ), |iteratedDeriv r (fun y => y * Φ y) y| ≤
        (κ * M r + r * M (r - 1)) * Real.log (Real.log x) ^ (max CΦ 0 * r) := by
  obtain ⟨hsmooth, -, hsupp, hder⟩ := hΦ
  have hM : ∀ r, 0 ≤ M r := fun r => by
    have h := (abs_nonneg _).trans (hder r 0)
    exact nonneg_of_mul_nonneg_left h (rpow_pos_of_pos (by linarith) _)
  have hT' : 1 ≤ Real.log (Real.log x) := hT
  have hexp : ∀ (r : ℕ) (a : ℝ), a ≤ max CΦ 0 * r →
      Real.log (Real.log x) ^ a ≤ Real.log (Real.log x) ^ (max CΦ 0 * r) :=
    fun r a h => rpow_le_rpow_of_exponent_le hT' h
  refine ⟨contDiff_id.mul hsmooth, fun y hy => hsupp y (right_ne_zero_of_mul hy), ?_⟩
  intro r y
  cases r with
  | zero =>
    simp only [iteratedDeriv_zero, Nat.cast_zero, zero_mul, add_zero, mul_zero, rpow_zero,
      mul_one]
    have h := abs_mul_iteratedDeriv_le hκ hsupp 0 y
    have h0 := hder 0 y
    simp only [iteratedDeriv_zero, Nat.cast_zero, mul_zero, rpow_zero, mul_one] at h h0
    nlinarith
  | succ r =>
    rw [iteratedDeriv_succ_mul_id hsmooth r]
    have h1 := abs_mul_iteratedDeriv_le hκ hsupp (r + 1) y
    have h2 := hder (r + 1) y
    have h3 := hder r y
    have e1 := hexp (r + 1) (CΦ * ↑(r + 1)) (by gcongr; exact le_max_left _ _)
    have e2 := hexp (r + 1) (CΦ * r) (by
      push_cast
      have : CΦ * r ≤ max CΦ 0 * r := by gcongr; exact le_max_left _ _
      have : 0 ≤ max CΦ 0 := le_max_right _ _
      nlinarith)
    have hκ0 : 0 ≤ κ := by linarith
    have hr : (0 : ℝ) ≤ r + 1 := by positivity
    calc |y * iteratedDeriv (r + 1) Φ y + (↑r + 1) * iteratedDeriv r Φ y|
        ≤ |y * iteratedDeriv (r + 1) Φ y| + (r + 1) * |iteratedDeriv r Φ y| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul ((r : ℝ) + 1), abs_of_nonneg hr]
      _ ≤ κ * (M (r + 1) * Real.log (Real.log x) ^ (CΦ * ↑(r + 1))) +
            (r + 1) * (M r * Real.log (Real.log x) ^ (CΦ * r)) := by
          gcongr
          · exact h1.trans (mul_le_mul_of_nonneg_left h2 hκ0)
          · exact h3
      _ ≤ κ * (M (r + 1) * Real.log (Real.log x) ^ (max CΦ 0 * ↑(r + 1))) +
            (r + 1) * (M r * Real.log (Real.log x) ^ (max CΦ 0 * ↑(r + 1))) := by
          gcongr
          · exact hM _
          · exact hM _
      _ = _ := by
          simp only [Nat.add_sub_cancel]
          push_cast
          ring
end Erdos408
end

section
namespace Erdos408
open Finset Filter Real
noncomputable section
def TwoSidedBody (q q₀ c₀ C₀ vlo vhi alo ahi: ℝ) (K₀: ℕ) (CN c: ℝ) (d: ℕ) (B₀ κ CΨ: ℝ)
    (M : ℕ → ℝ) (A Cstar x : ℝ) : Prop :=
  ∀ (Sg Bg : Finset (Finset ℕ)) (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ)
    (Bc : (Fin d → ℕ) → ℝ) (G : ℕ → ℝ) (Ψ : ℝ → ℝ),
    Disjoint Sg Bg → (Sg ∪ Bg : Set (Finset ℕ)).PairwiseDisjoint id →
    c₀ * Real.log (Real.log x) ≤ Sg.card → (Sg.card : ℝ) ≤ C₀ * Real.log (Real.log x) →
    c₀ * Real.log (Real.log x) ≤ Bg.card → (Bg.card : ℝ) ≤ C₀ * Real.log (Real.log x) →
    (∀ P ∈ Sg ∪ Bg, vlo ≤ harmonicMass P ∧ harmonicMass P ≤ vhi) →
    (∀ P ∈ Sg, P ⊆ primesIcc (Real.exp (Real.log x ^ (0.27 : ℝ)))
      (Real.exp (Real.log x ^ (0.36 : ℝ)))) →
    (∀ P ∈ Bg, P ⊆ primesIcc (Real.exp (Real.log x ^ (0.39 : ℝ)))
      (Real.exp (Real.log x ^ (0.46 : ℝ)))) →
    (∀ P ∈ Bg, ∃ y z : ℝ, P = primesIcc y z) →
    (r : ℝ) ≤ K₀ + CN * Real.log (Real.log (Real.log x)) →
    (∀ i, alo ≤ a i ∧ a i ≤ ahi) →
    (∀ i j, i ≠ j → Disjoint (band x (a i)) (band x (a j))) →
    (∀ i, c / Real.log (Real.log x) ^ 20 ≤ u i) →
    ∑ i, v i ≤ 1 - c / Real.log (Real.log x) ^ 20 →
    (∀ Q, |Bc Q| ≤ 1) →
    (∀ n, G n = G (stripPrimes ((Sg ∪ Bg).biUnion id) n)) →
    (∀ n, 0 ≤ G n ∧ G n ≤ Real.log x ^ B₀) →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ → (∀ y, Ψ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) →
    (∀ (k : ℕ) (y : ℝ), |iteratedDeriv k Ψ y| ≤ M k * Real.log (Real.log x) ^ (CΨ * k)) →
    |∑ w ∈ Finset.Icc 1 ⌊κ * x⌋₊,
        Ψ (w / x) / w *
          (markedWeight Finset.univ q (fun i => band x (a i)) w *
            ((∑ Q ∈ slotTuples x u v with ∏ i, Q i ∣ w, Bc (Fin.init Q)) -
              ∑ Q ∈ slotTuples x u v, Bc (Fin.init Q) / ∏ i, (Q i : ℝ))) *
          G (w + 1) * markedWeight (Sg ∪ Bg) q₀ id w *
          markedWeight (Sg ∪ Bg) q₀ id (w + 1)| ≤
      Cstar * Real.log x ^ (-A)
lemma PrimeTwistBound.mono {x A E Cm κ κ' : ℝ} (h: PrimeTwistBound x A E Cm κ) (hκ: κ ≤ κ')
    (hx : 0 ≤ Real.log x) : PrimeTwistBound x A E Cm κ' :=
  fun H lo hi h1 h2 h3 h4 k hk1 hk2 χ u hu1 hu2 =>
    (h H lo hi h1 h2 h3 h4 k hk1 hk2 χ u hu1 hu2).trans
      (mul_le_mul_of_nonneg_right hκ (rpow_nonneg hx _))
lemma IntegerKernelBound.mono {x Cm κ κ' : ℝ} (h: IntegerKernelBound x Cm κ) (hκ: κ ≤ κ') :
    IntegerKernelBound x Cm κ' :=
  fun H lo hi h1 h2 h3 h4 k a hk1 hk2 u hu1 hu2 =>
    (h H lo hi h1 h2 h3 h4 k a hk1 hk2 u hu1 hu2).trans
      (mul_le_mul_of_nonneg_right hκ (by positivity))
theorem exists_twoSidedBody (h₂: TwoSidedCorrelation) (q q₀ c₀ C₀ vlo vhi alo ahi: ℝ)
    (K₀ : ℕ) (CN c : ℝ) (d : ℕ) (B₀ κ CΨ : ℝ) (M : ℕ → ℝ) (A : ℝ) (hq : 0 < q) (hq₁ : q < 1)
    (hq₀ : 0 < q₀) (hq₀₁ : q₀ < 1) (hc₀ : 0 < c₀) (hvlo : 0 < vlo) (halo : 1 / 10 < alo)
    (hal : alo ≤ ahi) (hahi : ahi < 1 / 5) (hc : 0 < c) (hd : d ≤ 2) (hκ : 1 < κ) :
    ∃ Cstar : ℝ, ∀ᶠ x : ℝ in atTop,
      TwoSidedBody q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN c d B₀ κ CΨ M A Cstar x := by
  obtain ⟨A', Cm, h⟩ := h₂ q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN c d B₀ κ CΨ M A hq hq₁ hq₀ hq₀₁
    hc₀ hvlo halo hal hahi hc hd hκ
  obtain ⟨E, κ₁, hP⟩ := eventually_primeTwistBound A' Cm
  obtain ⟨κ₂, hI⟩ := eventually_integerKernelBound Cm
  obtain ⟨Cstar, hC⟩ := h E (max κ₁ κ₂)
  refine ⟨Cstar, ?_⟩
  filter_upwards [hC, hP, hI, eventually_le_log 0] with x hC hP hI hx
  exact hC (hP.mono (le_max_left _ _) hx) (hI.mono (le_max_right _ _))
def monomialExponents (K: ℕ) (x: ℝ) (S: Finset (ℕ × ℕ)) (i: Fin S.card): ℝ :=
  inertExponent K x (S.equivFin.symm i).1.1 (S.equivFin.symm i).1.2
def twoSidedSum (q: ℝ) (K: ℕ) (x κ: ℝ) (Φ: ℝ → ℝ) (S: Finset (ℕ × ℕ)) {k: ℕ}
    (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) (G : ℕ → ℝ) (Act : Finset (Finset ℕ)) : ℝ :=
  ∑ w ∈ Finset.Icc 1 ⌊κ * x⌋₊,
    (fun y => y * Φ y) (w / x) / w *
      (markedWeight Finset.univ q (fun i => band x (monomialExponents K x S i)) w *
        ((∑ Q ∈ slotTuples x u v with ∏ i, Q i ∣ w, B (Fin.init Q)) -
          ∑ Q ∈ slotTuples x u v, B (Fin.init Q) / ∏ i, (Q i : ℝ))) *
      G (w + 1) * markedWeight Act (1 / 2) id w * markedWeight Act (1 / 2) id (w + 1)
def BandFacts (K: ℕ) (CN x: ℝ): Prop :=
  (∀ p ∈ range K ×ˢ range (inertPerCluster K CN x),
      11 / 100 ≤ inertExponent K x p.1 p.2 ∧ inertExponent K x p.1 p.2 ≤ 39 / 200) ∧
    (∀ p ∈ range K ×ˢ range (inertPerCluster K CN x),
      ∀ p' ∈ range K ×ˢ range (inertPerCluster K CN x), p ≠ p' →
        Disjoint (band x (inertExponent K x p.1 p.2)) (band x (inertExponent K x p'.1 p'.2))) ∧
    ((K * inertPerCluster K CN x : ℕ) : ℝ) ≤ K + max CN 0 * logLogLog x
theorem abs_twoSidedSum_le {q c₂ c B₀ κ CΦ A Cstar x γ CN: ℝ} {K d j: ℕ} {M: ℕ → ℝ}
    (hbody : TwoSidedBody q (1 / 2) c₂ 1 (1 / 2) 3 (11 / 100) (39 / 200) K (max CN 0) c d B₀ κ
      (max CΦ 0) (fun r => κ * M r + r * M (r - 1)) A Cstar x)
    (hgroups : GroupFacts x) (hbands : BandFacts K CN x) (hx : 1 < x) (hT : 1 ≤ logLog x)
    (hγ : 1 ≤ x ^ γ) (hj : 1 ≤ j) (hκ : 1 < κ) {u v : Fin (d + 1) → ℝ}
    (hadm : AdmissibleSlots c x u v) {B : (Fin d → ℕ) → ℝ} (hB : ∀ Q, 0 ≤ B Q ∧ B Q ≤ 1)
    {Φ : ℝ → ℝ} (hΦ : IsCutoff κ CΦ M x Φ) {Act : Finset (Finset ℕ)}
    (hAct : Act ⊆ candidateGroups x) (hS₁ : c₂ * logLog x ≤ (Act ∩ smallGroups x).card)
    (hS₂ : c₂ * logLog x ≤ (Act ∩ bigGroups x).card) {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ range K ×ˢ range (inertPerCluster K CN x)) :
    |twoSidedSum q K x κ Φ S u v B (fun n => min (proxyCore x γ j n) (Real.log x ^ B₀)) Act| ≤
      Cstar * Real.log x ^ (-A) := by
  obtain ⟨hmass, hdisj, hsmall, hbig, hcs, hcb, -⟩ := hgroups
  obtain ⟨hexp, hbdisj, hcount⟩ := hbands
  have hunion : Act ∩ smallGroups x ∪ Act ∩ bigGroups x = Act := by
    rw [← inter_union_distrib_left]
    exact inter_eq_left.2 hAct
  have hsub : Act ∩ smallGroups x ∪ Act ∩ bigGroups x ⊆ candidateGroups x := by
    rw [hunion]
    exact hAct
  have hL : 0 < Real.log x := Real.log_pos hx
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_le_sub_one_of_pos hL
    rw [logLog] at hT
    linarith
  have hcut := isCutoff_mul_id hκ hT hΦ
  have h := hbody (Act ∩ smallGroups x) (Act ∩ bigGroups x) S.card (monomialExponents K x S) u v
    B (fun n => min (proxyCore x γ j n) (Real.log x ^ B₀)) (fun y => y * Φ y)
    (disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right hdisj))
    (by
      exact (pairwiseDisjoint_candidateGroups hL1).subset
        (by rw [← coe_union]; exact coe_subset.2 hsub))
    (by simpa [logLog] using hS₁)
    (by
      have := (card_le_card (inter_subset_right (s₁ := Act) (s₂ := smallGroups x)))
      have : ((Act ∩ smallGroups x).card : ℝ) ≤ (smallGroups x).card := by exact_mod_cast this
      simp only [one_mul]
      exact this.trans hcs)
    (by simpa [logLog] using hS₂)
    (by
      have := (card_le_card (inter_subset_right (s₁ := Act) (s₂ := bigGroups x)))
      have : ((Act ∩ bigGroups x).card : ℝ) ≤ (bigGroups x).card := by exact_mod_cast this
      simp only [one_mul]
      exact this.trans hcb)
    (fun P hP => hmass P (hsub hP))
    (fun P hP => hsmall P (mem_inter.1 hP).2)
    (fun P hP => hbig P (mem_inter.1 hP).2)
    (fun P hP => exists_eq_primesIcc_of_mem_bigGroups (mem_inter.1 hP).2)
    (by
      have h1 : (S.card : ℝ) ≤ ((K * inertPerCluster K CN x : ℕ) : ℝ) := by
        have := card_le_card hS
        rw [card_product, card_range, card_range] at this
        exact_mod_cast this
      exact h1.trans hcount)
    (fun i => hexp _ (hS (S.equivFin.symm i).2))
    (fun i i' hii' => hbdisj _ (hS (S.equivFin.symm i).2) _ (hS (S.equivFin.symm i').2)
      fun h => hii' (S.equivFin.symm.injective (Subtype.ext h)))
    hadm.1 hadm.2 (fun Q => abs_le.2 ⟨by linarith [(hB Q).1], (hB Q).2⟩)
    (fun n => by
      rw [proxyCore_stripPrimes]
      intro p hp
      obtain ⟨g, hg, hpg⟩ := mem_biUnion.1 hp
      exact mem_biUnion.2 ⟨g, hsub hg, hpg⟩)
    (fun n => ⟨le_min (proxyCore_nonneg hj hγ n) (rpow_nonneg hL.le _), min_le_right _ _⟩)
    hcut.1 hcut.2.1 hcut.2.2
  rw [hunion] at h
  exact h
end
end Erdos408
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
