import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealDivisors
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealMertens
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.ProductLatticeIndex
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.HarmanDecomposition
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.ComparisonIdeals
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.PreSieveMass

namespace MaynardEdgeMass

open NumberField Filter Finset MaynardPrimeSupport MaynardPureNorm
  MaynardPrimeLattice MaynardCoefficientMinima MaynardMaximal
open AnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology

variable {a b η : ℝ}

noncomputable def ordinaryBand (a b : ℝ) (X : ℕ) : Finset ℕ :=
  Nat.primesLE ⌊(X:ℝ)^b⌋₊ \ Nat.primesLE ⌊(X:ℝ)^a⌋₊

theorem mem_ordinaryBand {X p : ℕ} (hp : p.Prime) :
    p ∈ ordinaryBand a b X ↔ (X:ℝ)^a < p ∧ (p:ℝ) ≤ (X:ℝ)^b := by
  rw [ordinaryBand, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE,
    and_iff_left hp, and_iff_left hp, Nat.le_floor_iff (by positivity : 0 ≤ (X:ℝ)^b),
    Nat.le_floor_iff (by positivity : 0 ≤ (X:ℝ)^a), not_le, and_comm]

private theorem rpow_top (ha : 0 < a) :
    Tendsto (fun X : ℕ => (X:ℝ)^a) atTop atTop :=
  (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop

private theorem mertens_endpoint (ha : 0 < a) :
    Tendsto (fun X : ℕ => (∑ p ∈ Nat.primesLE ⌊(X:ℝ)^a⌋₊, (p:ℝ)⁻¹) -
      (Real.log (Real.log X) + meisselMertensConstant)) atTop (𝓝 (Real.log a)) := by
  have htop := rpow_top ha
  have herr := (Real.tendsto_log_atTop.comp htop).const_div_atTop (2*mertensOneBound)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ herr
  filter_upwards [eventually_gt_atTop (1:ℕ), htop.eventually (eventually_ge_atTop (2:ℝ))]
    with X hX hpow
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  have hlog := Real.log_pos hx
  have heq : Real.log (Real.log ((X:ℝ)^a)) = Real.log a + Real.log (Real.log X) := by
    rw [Real.log_rpow (zero_lt_one.trans hx), Real.log_mul ha.ne' hlog.ne']
  rw [Real.norm_eq_abs, sub_sub, add_comm (Real.log (Real.log X) + meisselMertensConstant),
    ← add_assoc, ← heq]
  exact abs_mertens_two_sub_le hpow

theorem ordinary_band_limit (ha : 0 < a) (hab : a < b) :
    Tendsto (fun X : ℕ => ∑ p ∈ ordinaryBand a b X, 1/(p:ℝ)) atTop (𝓝 (Real.log (b/a))) := by
  have hb := ha.trans hab
  rw [Real.log_div hb.ne' ha.ne']
  apply ((mertens_endpoint hb).sub (mertens_endpoint ha)).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with X hX
  have hxy := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX : (1:ℝ) ≤ X) hab.le
  simp only [ordinaryBand, Finset.sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono hxy)),
    one_div,sub_sub_sub_cancel_right]

variable {K : Type*} [Field K] [NumberField K]

noncomputable def below (P : Ideal (𝓞 K)) : ℕ := (P.under ℤ).absNorm

def inBand (a b : ℝ) (X : ℕ) (P : Ideal (𝓞 K)) : Prop :=
  P ≠ ⊥ ∧ P.IsPrime ∧ (X:ℝ)^a < P.absNorm ∧ (P.absNorm:ℝ) ≤ (X:ℝ)^b

omit [NumberField K] in
theorem below_prime {P : Ideal (𝓞 K)} (h0 : P ≠ ⊥) (hp : P.IsPrime) : (below P).Prime := by
  let : NeZero P := ⟨h0⟩
  exact Nat.absNorm_under_prime P

theorem norm_le_below_pow {P : Ideal (𝓞 K)} (h0 : P ≠ ⊥) (hp : P.IsPrime) :
    P.absNorm ≤ below P ^ Module.finrank ℚ K := by
  have hspan : Ideal.span {(below P : 𝓞 K)} ≤ P := by
    apply Ideal.span_le.mpr
    exact Set.singleton_subset_iff.mpr (Int.absNorm_under_mem P)
  have hd := Ideal.absNorm_dvd_absNorm_of_le hspan
  rw [Ideal.absNorm_span_natCast,NumberField.RingOfIntegers.rank] at hd
  exact Nat.le_of_dvd (pow_pos (below_prime h0 hp).pos _) hd

theorem below_eq_norm_of_prime {P : Ideal (𝓞 K)} (h0 : P ≠ ⊥) (hp : P.IsPrime)
    (hn : P.absNorm.Prime) : below P = P.absNorm :=
  (Nat.prime_dvd_prime_iff_eq (below_prime h0 hp) hn).mp (Int.absNorm_under_dvd_absNorm P)

private theorem fiber_bound (S : Finset (Ideal (𝓞 K))) (hS : ∀ P ∈ S, P.IsPrime)
    {p : ℕ} (hp : p.Prime) :
    (S.filter (fun P => below P = p)).card ≤ Module.finrank ℚ K := by
  let I := Ideal.span {(p:ℤ)}
  let : I.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
  have hs : ((S.filter (fun P => below P = p) : Finset _) : Set (Ideal (𝓞 K))) ⊆
      I.primesOver (𝓞 K) := by
    intro P hP
    obtain ⟨hmem,h⟩ := mem_filter.mp hP
    refine ⟨hS P hmem,?_⟩
    unfold I
    rw [← h]
    exact Int.liesOver_span_absNorm P
  exact (Set.ncard_coe_finset _).symm.trans_le
    ((Set.ncard_le_ncard hs (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) I)).trans
      (primes_above_card_le K I))

private theorem sum_by_below (S : Finset (Ideal (𝓞 K))) (hS : ∀ P ∈ S, P ≠ ⊥ ∧ P.IsPrime)
    (w : Ideal (𝓞 K) → ℝ) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p)
    (hw : ∀ P ∈ S, w P ≤ f (below P)) :
    ∑ P ∈ S, w P ≤ (Module.finrank ℚ K:ℝ) * ∑ p ∈ S.image below, f p := by
  have hmap : ∀ P ∈ S, below P ∈ S.image below := fun P hP => mem_image_of_mem _ hP
  rw [← sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
  apply sum_le_sum
  intro p hp
  have hpr : p.Prime := by
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hp
    exact below_prime (hS P hP).1 (hS P hP).2
  calc
    _ ≤ ∑ _P ∈ S.filter (fun P => below P = p), f p := by
      apply sum_le_sum
      intro P hP
      obtain ⟨hmem,he⟩ := mem_filter.mp hP
      rw [← he]
      exact hw P hmem
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (fiber_bound S (fun P hP => (hS P hP).2) hpr)) (hf p)

variable (K) in
theorem avoids_finite (ha : 0 < a) (E : Finset ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ P : Ideal (𝓞 K), P ≠ ⊥ → P.IsPrime →
      (X:ℝ)^a < P.absNorm → below P ∉ E := by
  let d := Module.finrank ℚ K
  filter_upwards [(rpow_top ha).eventually (eventually_ge_atTop ((E.sup (fun p => p^d):ℕ):ℝ))]
    with X hX
  intro P h0 hp hlo hbad
  have hle : P.absNorm ≤ E.sup (fun p => p^d) :=
    (norm_le_below_pow h0 hp).trans (Finset.le_sup (f := fun p => p^d) hbad)
  exact (not_le.mpr hlo) ((Nat.cast_le.mpr hle).trans hX)

variable (K) in
theorem edge_prime_mass (ha : 0 < a) (hab : a < b) (hη : 0 < η) (E : Finset ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset (Ideal (𝓞 K)), (∀ P ∈ S, inBand a b X P) →
      ∀ w : Ideal (𝓞 K) → ℝ, (∀ P ∈ S, below P ∉ E →
        (P.absNorm.Prime → w P ≤ 1/(below P:ℝ)) ∧
        (¬P.absNorm.Prime → w P ≤ 1/(below P:ℝ)^2)) →
      ∑ P ∈ S, w P ≤ (Module.finrank ℚ K:ℝ) * (Real.log (b/a) + η) := by
  have he := half_pos hη
  obtain ⟨T,hT⟩ := summable_iff_vanishing_norm.mp
    ((Real.summable_one_div_nat_pow (p:=2)).mpr (by decide)) (η/2) he
  have hlim := (ordinary_band_limit ha hab).eventually
    (gt_mem_nhds (lt_add_of_pos_right (Real.log (b/a)) he))
  filter_upwards [hlim,avoids_finite K ha E,avoids_finite K ha T] with X hX hE hhigh
  intro S hS w hw
  let L := S.filter (fun P => P.absNorm.Prime)
  let H := S.filter (fun P => ¬P.absNorm.Prime)
  have hex (P : Ideal (𝓞 K)) (hP : P ∈ S) : below P ∉ E :=
    hE P (hS P hP).1 (hS P hP).2.1 (hS P hP).2.2.1
  have hL : ∑ P ∈ L, w P ≤ (Module.finrank ℚ K:ℝ) * (Real.log (b/a) + η/2) := by
    have hmaps : L.image below ⊆ ordinaryBand a b X := by
      intro p hp
      obtain ⟨P,hP,rfl⟩ := mem_image.mp hp
      obtain ⟨hs,hpr⟩ := mem_filter.mp hP
      obtain ⟨h0,hi,hlo,hup⟩ := hS P hs
      rw [mem_ordinaryBand (below_prime h0 hi),below_eq_norm_of_prime h0 hi hpr]
      exact ⟨hlo,hup⟩
    apply (sum_by_below L _ w (fun p => 1/(p:ℝ)) (fun _ => by positivity) _).trans
    · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => by positivity)).trans hX.le
    · intro P hP
      have hh := hS P (mem_filter.mp hP).1
      exact ⟨hh.1,hh.2.1⟩
    · intro P hP
      obtain ⟨hs,hpr⟩ := mem_filter.mp hP
      exact (hw P hs (hex P hs)).1 hpr
  have hH : ∑ P ∈ H, w P ≤ (Module.finrank ℚ K:ℝ) * (η/2) := by
    have hdis : Disjoint (H.image below) T := by
      apply Finset.disjoint_left.mpr
      intro p hp
      obtain ⟨P,hP,rfl⟩ := mem_image.mp hp
      obtain ⟨h0,hi,hlo,_⟩ := hS P (mem_filter.mp hP).1
      exact hhigh P h0 hi hlo
    apply (sum_by_below H _ w (fun p => 1/(p:ℝ)^2) (fun _ => by positivity) _).trans
    · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => by positivity))).symm.le.trans
        (hT _ hdis).le
    · intro P hP
      have hh := hS P (mem_filter.mp hP).1
      exact ⟨hh.1,hh.2.1⟩
    · intro P hP
      obtain ⟨hs,hpr⟩ := mem_filter.mp hP
      exact (hw P hs (hex P hs)).2 hpr
  rw [← sum_filter_add_sum_filter_not S (fun P => P.absNorm.Prime) w]
  exact (add_le_add hL hH).trans_eq (by ring)

variable (K) in
theorem ideal_edge_mass (ha : 0 < a) (hab : a < b) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset (Ideal (𝓞 K)), (∀ P ∈ S, inBand a b X P) →
      ∑ P ∈ S, 1/(P.absNorm:ℝ) ≤ (Module.finrank ℚ K:ℝ) * (Real.log (b/a) + η) := by
  filter_upwards [edge_prime_mass K ha hab hη ∅] with X hX
  intro S hS
  apply hX S hS (fun P => 1/(P.absNorm:ℝ))
  intro P hP _
  obtain ⟨h0,hpr,_⟩ := hS P hP
  have hp := below_prime h0 hpr
  let : NeZero P := ⟨h0⟩
  have hpow : below P ^ P.inertiaDeg ℤ = P.absNorm :=
    Ideal.pow_inertiaDeg (P.under ℤ).absNorm P
  constructor
  · intro h
    rw [below_eq_norm_of_prime h0 hpr h]
  · intro h
    have hne : P.inertiaDeg ℤ ≠ 1 := by
      intro he
      rw [he,pow_one] at hpow
      exact h (hpow ▸ hp)
    have hpos := P.inertiaDeg_pos ℤ
    have hle := (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ P.inertiaDeg ℤ)).trans_eq hpow
    have hpr' : 0 < (below P:ℝ) := Nat.cast_pos.mpr hp.pos
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hle)

theorem coefficient_edge_mass {n m θ : ℕ} (hn : 0 < n) (hm : m ≤ n)
    (E : RationalOrder n θ ≃ₐ[ℚ] K) (hm2 : 2 ≤ m) (hθpos : 0 < θ)
    (ha : 0 < a) (hab : a < b) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset (Ideal (𝓞 K)), (∀ P ∈ S, inBand a b X P) →
      ∑ P ∈ S, 1/((coefficientLattice hn hm E P).toAddSubgroup.index:ℝ) ≤
        (Module.finrank ℚ K:ℝ) * (Real.log (b/a) + η) := by
  filter_upwards [edge_prime_mass K ha hab hη (n*θ).primeFactors] with X hX
  intro S hS
  apply hX S hS (fun P => 1/((coefficientLattice hn hm E P).toAddSubgroup.index:ℝ))
  intro P hP hgood
  obtain ⟨h0,hpr,_⟩ := hS P hP
  have hp := below_prime h0 hpr
  let : Fact (below P).Prime := ⟨hp⟩
  let Q : (Ideal.span {(below P:ℤ)}).primesOver (𝓞 K) :=
    ⟨P,hpr,Int.liesOver_span_absNorm P⟩
  have hpr' : 0 < (below P:ℝ) := Nat.cast_pos.mpr hp.pos
  have hd : ¬ below P ∣ n*θ :=
    fun h => hgood (Nat.mem_primeFactors.mpr ⟨hp,h,(Nat.mul_pos hn hθpos).ne'⟩)
  constructor
  · intro _
    have hle := coefficient_index_ge_prime hn hm E (by omega) Q
    exact one_div_le_one_div_of_le hpr' (by exact_mod_cast hle)
  · intro h
    have hne : Q.val.absNorm ≠ below P := fun he => h (he.symm ▸ hp)
    have hle := coefficient_index_sq_away hn hm E hm2 hd Q hne
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hle)

open MaynardHarman

section EdgeCover

variable (K)

noncomputable def bandPrimes (X : ℕ) (lo hi : ℝ) : Finset (Ideal (𝓞 K)) :=
  ((Ring.HasFiniteQuotients.finite_absNorm_le ⌊(X:ℝ)^hi⌋₊).toFinset).filter (inBand lo hi X)

theorem mem_bandPrimes (X : ℕ) (lo hi : ℝ) (P : Ideal (𝓞 K)) :
    P ∈ bandPrimes K X lo hi ↔ inBand lo hi X P := by
  rw [bandPrimes,mem_filter,Set.Finite.mem_toFinset]
  refine and_iff_right_of_imp ?_
  intro h
  exact (Nat.le_floor_iff (by positivity)).mpr h.2.2.2

theorem sump_one_le (A : Finset (Ideal (𝓞 K))) (hA : ∀ I ∈ A, I ≠ ⊥)
    {X : ℕ} {lo hi : ℝ} (hX : 1 < (X:ℝ)) (hle : lo ≤ hi)
    (B : Ideal (𝓞 K) → Finset (Ideal (𝓞 K)))
    (hc : ∀ P ∈ bandPrimes K X lo hi, ∀ I ∈ siftIdeals A X lo, P ∣ I → I ∈ B P) :
    sump A idealNormFactors (exponent X) lo hi (fun _ => 1) ≤
      ∑ P ∈ bandPrimes K X lo hi, ((B P).card:ℝ) := by
  have hsub : siftIdeals A X hi ⊆ siftIdeals A X lo := by
    intro I hI
    obtain ⟨hiI,h⟩ := (@Finset.mem_filter _ _ _ _ _).mp hI
    exact (@Finset.mem_filter _ _ _ _ _).mpr
      ⟨hiI,fun P h0 hp hd => hle.trans_lt (h P h0 hp hd)⟩
  let R := siftIdeals A X lo \ siftIdeals A X hi
  have heq : sump A idealNormFactors (exponent X) lo hi (fun _ => 1) = (R.card:ℝ) := by
    have h := ideal_buchstab A hA hX hle (fun _ => 1)
    have hcard := card_sdiff_add_card_eq_card hsub
    have e : (R.card:ℝ) + (siftIdeals A X hi).card = ((siftIdeals A X lo).card:ℝ) := by
      exact_mod_cast hcard
    rw [sum_const,nsmul_one,sum_const,nsmul_one] at h
    exact add_left_cancel (h.trans ((add_comm _ _).trans e).symm)
  have hcov : R ⊆ (bandPrimes K X lo hi).biUnion B := by
    intro I hI
    obtain ⟨hs,hout⟩ := Finset.mem_sdiff.mp hI
    obtain ⟨hm,hlo⟩ := (@Finset.mem_filter _ _ _ _ _).mp hs
    have hbad : ¬ ∀ P : Ideal (𝓞 K), P ≠ ⊥ → P.IsPrime → P ∣ I → hi < exponent X P.absNorm :=
      fun h => hout ((@Finset.mem_filter _ _ _ _ _).mpr ⟨hm,h⟩)
    push Not at hbad
    obtain ⟨P,h0,hh,hd,hu⟩ := hbad
    have hp : 0 < (P.absNorm : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr h0))
    have hpos := zero_lt_one.trans hX
    have hlog := Real.log_pos hX
    have hb : P ∈ bandPrimes K X lo hi := by
      apply (mem_bandPrimes K X lo hi P).mpr
      refine ⟨h0,hh,?_,?_⟩
      · exact (Real.rpow_lt_iff_lt_log hpos hp).mpr ((lt_div_iff₀ hlog).mp (hlo P h0 hh hd))
      · exact (Real.le_rpow_iff_log_le hp hpos).mpr ((div_le_iff₀ hlog).mp hu)
    exact mem_biUnion.mpr ⟨P,hb,hc P hb I hs hd⟩
  rw [heq, ← Nat.cast_sum]
  exact Nat.cast_le.mpr ((card_le_card hcov).trans card_biUnion_le)

end EdgeCover

section Comparison

open CMGold MaynardComparison

variable (L : Type) [Field L] [NumberField L] {r lo hi c : ℝ}

private theorem cofactor_size (n : ℕ) {X : ℕ}
    (hX : 1 < (X:ℝ)) (hlarge : 1 ≤ c*(X:ℝ)^r) (hhi : hi ≤ (n:ℝ)-2*r)
    {P : Ideal (𝓞 L)} (hP : inBand lo hi X P) :
    (X:ℝ)^r ≤ c * (X:ℝ)^n / P.absNorm := by
  have hp : 0 < (P.absNorm:ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hP.1))
  have hx := zero_lt_one.trans hX
  apply (le_div_iff₀ hp).mpr
  calc
    _ ≤ (X:ℝ)^r * (X:ℝ)^hi :=
      mul_le_mul_of_nonneg_left hP.2.2.2 (by positivity)
    _ ≤ (X:ℝ)^((n:ℝ)-r) := by
      rw [← Real.rpow_add hx]
      exact Real.rpow_le_rpow_of_exponent_le hX.le (by linarith)
    _ ≤ c * (X:ℝ)^r * (X:ℝ)^((n:ℝ)-r) := le_mul_of_one_le_left (by positivity) hlarge
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hx, add_sub_cancel, Real.rpow_natCast]

private theorem cover_by_cofactors (n : ℕ) (a : ℝ) {X : ℕ} (hX : 1 < (X:ℝ))
    (hc : 0 < c) (hlo : r ≤ lo) (hle : lo ≤ hi) :
    sump (window L n a c X) idealNormFactors (exponent X) lo hi (fun _ => 1) ≤
      ∑ P ∈ bandPrimes L X lo hi,
        ((siftIdeals (idealBall L ⌊c*(X:ℝ)^n / P.absNorm⌋₊) X r).card:ℝ) := by
  let T := fun P : Ideal (𝓞 L) => siftIdeals (idealBall L ⌊c*(X:ℝ)^n / P.absNorm⌋₊) X r
  let B := fun P : Ideal (𝓞 L) => (T P).image (P * ·)
  have hA : ∀ I ∈ window L n a c X, I ≠ ⊥ :=
    fun _ h => (mem_idealBall.mp (Finset.mem_sdiff.mp h).1).1
  apply (sump_one_le L (window L n a c X) hA hX hle B ?_).trans
  · exact sum_le_sum fun _ _ => Nat.cast_le.mpr card_image_le
  intro P hP I hs hd
  have hp0 := ((mem_bandPrimes L X lo hi P).mp hP).1
  have hp : 0 < (P.absNorm:ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hp0))
  obtain ⟨J,rfl⟩ := hd
  obtain ⟨hI,hrough⟩ := (@Finset.mem_filter _ _ _ _ _).mp hs
  obtain ⟨hi0,hiup⟩ := mem_idealBall.mp (Finset.mem_sdiff.mp hI).1
  have hj : J ≠ 0 := fun h => hi0 (by rw [h,mul_zero])
  have hn := (Nat.le_floor_iff (by positivity : 0 ≤ c*(X:ℝ)^n)).mp hiup
  rw [map_mul,Nat.cast_mul,mul_comm (P.absNorm:ℝ)] at hn
  refine mem_image.mpr ⟨J,?_,rfl⟩
  apply (@Finset.mem_filter _ _ _ _ _).mpr
  refine ⟨mem_idealBall.mpr ⟨hj,(Nat.le_floor_iff (by positivity)).mpr ((le_div_iff₀ hp).mpr hn)⟩,?_⟩
  intro Q h₀ hq hdiv
  exact hlo.trans_lt (hrough Q h₀ hq (hdiv.trans (dvd_mul_left J P)))

theorem finite_window_sump_bound (n : ℕ) (a : ℝ) {X : ℕ} {D : ℝ} (hc : 0 < c)
    (hX : 1 < (X:ℝ)) (hlarge : 1 ≤ c*(X:ℝ)^r)
    (hlo : r ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ (n:ℝ)-2*r)
    (hsift : ∀ Y : ℝ, (X:ℝ)^r ≤ Y →
      ((siftIdeals (idealBall L ⌊Y⌋₊) X r).card : ℝ) ≤ D*Y/Real.log X) :
    sump (window L n a c X) idealNormFactors (exponent X) lo hi (fun _ => 1) ≤
      D * (c*(X:ℝ)^n) / Real.log X * ∑ P ∈ bandPrimes L X lo hi, 1/(P.absNorm:ℝ) := by
  refine (cover_by_cofactors L n a hX hc hlo hle).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun P hP => ?_
  have hp := (mem_bandPrimes L X lo hi P).mp hP
  exact (hsift _ (cofactor_size L n hX hlarge hhi hp)).trans_eq (by ring)

theorem window_sump_upper (n : ℕ) (a : ℝ) (hc : 0 < c) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lo hi η : ℝ}, r ≤ lo → lo < hi → hi ≤ (n:ℝ) - 2*r → 0 < η →
      ∀ᶠ X : ℕ in atTop,
        sump (window L n a c X) idealNormFactors (exponent X) lo hi (fun _ => 1) ≤
          C * (Real.log (hi/lo) + η) * (X:ℝ)^n / Real.log X := by
  obtain ⟨D,hD,hsift⟩ := MaynardIdealRough.sift_upper L hr
  have hd : 0 < (Module.finrank ℚ L:ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  refine ⟨D * c * (Module.finrank ℚ L:ℝ), by positivity, ?_⟩
  intro lo hi η hlo hle hhi hη
  have hmass := ideal_edge_mass L (hr.trans_le hlo) hle hη
  filter_upwards [hmass, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hsift,
    ((rpow_top hr).const_mul_atTop hc).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (1:ℕ)] with X hsum hs hlarge hX
  have hx : (1:ℝ) < X := by exact_mod_cast hX
  have hlog := Real.log_pos hx
  have hband := hsum (bandPrimes L X lo hi) (fun P hP => (mem_bandPrimes L X lo hi P).mp hP)
  refine (finite_window_sump_bound L n a hc hx hlarge hlo hle.le hhi hs).trans ?_
  exact (mul_le_mul_of_nonneg_left hband
    (by positivity : 0 ≤ D * (c*(X:ℝ)^n) / Real.log X)).trans_eq (by ring)

end Comparison

end MaynardEdgeMass
