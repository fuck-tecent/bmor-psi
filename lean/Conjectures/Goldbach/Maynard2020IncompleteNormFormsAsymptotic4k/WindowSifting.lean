import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.PrimeUpper
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.TranslatedSmallPrime
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.BoundaryBoxes
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.MaximalOrderBox
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.ComparisonIdeals
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.ModulusMainTerm
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.HarmanDecomposition

namespace MaynardTranslatedUpper

open Finset Filter ArithmeticFunction MaynardSelbergUpper
open scoped Classical

noncomputable def primeValues {m H : ℕ} (v : (Fin m → Fin H) → ℤ) : Finset (Fin m → Fin H) :=
  univ.filter (fun a => 2 ≤ v a ∧ (v a).natAbs.Prime)

noncomputable def siftedValues {m H : ℕ} (z : ℕ) (v : (Fin m → Fin H) → ℤ) : Finset (Fin m → Fin H) :=
  univ.filter (fun a => (primorial z).Coprime (v a).natAbs)

theorem finite_power_sieve {m H : ℕ} (hm : 0 < m) (hH : 1 ≤ H) (v : (Fin m → Fin H) → ℤ)
    (ρ : ℕ → ℝ) (hρ : ∀ p : ℕ, p.Prime → 0 < ρ p ∧ ρ p < 1) {K : ℝ} (hK : 0 ≤ K)
    (hrem : ∀ d : ℕ, Squarefree d → d ≤ H →
      |(((univ : Finset (Fin m → Fin H)).filter (fun a => (d : ℤ) ∣ v a)).card : ℝ) -
        ArithmeticFunction.prodPrimeFactors ρ d * (H : ℝ)^m| ≤ K * d * (H : ℝ)^(m-1)) :
    ((siftedValues (level H) v).card : ℝ) ≤
      (H : ℝ)^m / normalizingSum ρ (primorial (level H)) (level H) + K * (H : ℝ)^((m : ℝ)-1/2) := by
  let z := level H
  obtain ⟨hz,hzH,hz4⟩ := level_bounds hH
  have hx : 0 < (H : ℝ) := by exact_mod_cast hH
  have hcard : ((univ : Finset (Fin m → Fin H)).card : ℝ) = (H : ℝ)^m := by simp
  let E := K * (z : ℝ)^2 * (H : ℝ)^(m-1)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hq (d : ℕ) (hd : d ∣ primorial z) (hdz : d ≤ z^2) :
      |(((univ : Finset (Fin m → Fin H)).filter (fun a => d ∣ (v a).natAbs)).card : ℝ) -
        ArithmeticFunction.prodPrimeFactors ρ d * ((univ : Finset (Fin m → Fin H)).card : ℝ)| ≤ E := by
    rw [hcard]
    simp only [← Int.natCast_dvd]
    apply (hrem d ((squarefree_primorial _).squarefree_of_dvd hd) (hdz.trans hzH)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hdz) hK) (by positivity)
  have h := finite_form_bound univ (fun a => (v a).natAbs) hz ρ (fun p hp _ => hρ p hp) hE hq
  rw [hcard] at h
  apply h.trans (add_le_add le_rfl ?_)
  calc
    _ = K * ((z : ℝ)^4 * (H : ℝ)^(m-1)) := by dsimp [E]; ring
    _ ≤ K * ((H : ℝ)^(1/2 : ℝ) * (H : ℝ)^(m-1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz4 (by positivity)) hK
    _ = _ := by
      congr 1
      rw [←Real.rpow_natCast (H : ℝ) (m-1), ←Real.rpow_add hx, Nat.cast_sub hm, Nat.cast_one]
      congr 1; ring

theorem prime_values_le {m H : ℕ} (v : (Fin m → Fin H) → ℤ) (z : ℕ) :
    (primeValues v).card ≤ (siftedValues z v).card +
      (univ.filter (fun a => (2 : ℤ) ≤ v a ∧ v a ≤ z)).card := by
  let small := univ.filter (fun a => (2 : ℤ) ≤ v a ∧ v a ≤ z)
  have hs : primeValues v ⊆ siftedValues z v ∪ small := by
    intro a ha
    obtain ⟨_,hpos,hprime⟩ := mem_filter.mp ha
    by_cases h : v a ≤ (z : ℤ)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hpos, h⟩)
    · apply mem_union_left; apply mem_filter.mpr
      refine ⟨mem_univ _, Nat.Coprime.symm (hprime.coprime_iff_not_dvd.mpr ?_)⟩
      intro hd
      have hab := hprime.dvd_primorial_iff.mp hd
      have he : ((v a).natAbs : ℤ) = v a := Int.natAbs_of_nonneg (by omega)
      exact h (he ▸ (by exact_mod_cast hab : ((v a).natAbs : ℤ) ≤ (z : ℤ)))
  exact (card_le_card hs).trans (card_union_le ..)

theorem primes_of_sift_and_small {m H : ℕ} (hm : 0 < m) (hH : 1 ≤ H)
    (v : (Fin m → Fin H) → ℤ) {G K A : ℝ} (hA : 0 ≤ A)
    (hs : ((siftedValues (level H) v).card : ℝ) ≤ (H : ℝ)^m/G + K*(H : ℝ)^((m : ℝ)-1/2))
    (hsmall : ((univ.filter (fun a => (2 : ℤ) ≤ v a ∧ v a ≤ level H)).card : ℝ) ≤ A*(level H : ℝ)*(H : ℝ)^(m-1)) :
    ((primeValues v).card : ℝ) ≤ (H : ℝ)^m/G + (K+A)*(H : ℝ)^((m : ℝ)-1/2) := by
  have hx : 0 < (H : ℝ) := by exact_mod_cast hH
  have hx1 : 1 ≤ (H : ℝ) := by exact_mod_cast hH
  have hz : (level H : ℝ) ≤ (H : ℝ)^(1/2 : ℝ) :=
    (Nat.floor_le (Real.rpow_nonneg hx.le (1/8 : ℝ))).trans
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hsc : ((univ.filter (fun a => (2 : ℤ) ≤ v a ∧ v a ≤ level H)).card : ℝ) ≤ A*(H : ℝ)^((m : ℝ)-1/2) := by
    apply hsmall.trans
    calc
      _ ≤ A*(H : ℝ)^(1/2 : ℝ)*(H : ℝ)^(m-1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hA) (by positivity)
      _ = _ := by
        rw [mul_assoc,← Real.rpow_natCast (H : ℝ) (m-1),← Real.rpow_add hx,Nat.cast_sub hm,Nat.cast_one]
        congr 2; ring
  have hfin : ((primeValues v).card : ℝ) ≤ (siftedValues (level H) v).card +
      ((univ.filter (fun a => (2 : ℤ) ≤ v a ∧ v a ≤ level H)).card : ℝ) := by
    exact_mod_cast prime_values_le v (level H)
  rw [add_mul]
  exact hfin.trans ((add_le_add hs hsc).trans_eq (add_assoc ..))

theorem uniform_upper_of_denominator {β : Type*} {m : ℕ} (v : (H : ℕ) → β → ((Fin m → Fin H) → ℤ))
    (g : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hden : ∃ c : ℝ, 0<c ∧ ∀ᶠ z : ℕ in atTop,
      c*Real.log (z : ℝ) ≤ normalizingSum g (primorial z) z)
    (hmain : ∀ H : ℕ, 1 ≤ H → ∀ b : β,
      ((primeValues (v H b)).card : ℝ) ≤ (H : ℝ)^m / normalizingSum g (primorial (level H)) (level H) +
      K*(H : ℝ)^((m : ℝ)-1/2)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ H : ℕ in atTop, ∀ b : β,
      ((primeValues (v H b)).card : ℝ) ≤ C*(H : ℝ)^m/Real.log (H : ℝ) := by
  obtain ⟨c,hc,hg⟩ := hden
  obtain ⟨z₀,h₀⟩ := Filter.eventually_atTop.mp hg
  refine ⟨16/c+2*K,by positivity,?_⟩
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ)<1/8)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop (z₀ : ℝ), level_log_lower, eventually_ge_atTop (2 : ℕ)] with H hh hlog hH
  intro b
  have hx : 0<(H:ℝ) := by exact_mod_cast (by omega : 0<H)
  have hL : 0<Real.log (H:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<H))
  let G := normalizingSum g (primorial (level H)) (level H)
  have hG : c*(Real.log (H:ℝ)/16) ≤ G := (mul_le_mul_of_nonneg_left hlog hc.le).trans (h₀ _ (Nat.le_floor hh))
  have hGp : 0<G := lt_of_lt_of_le (by positivity) hG
  have hfirst : (H : ℝ)^m /G ≤ (16/c)*(H:ℝ)^m/Real.log (H:ℝ) := by
    apply (div_le_div_iff₀ hGp hL).mpr
    have hLOG : Real.log (H : ℝ) ≤ (16/c)*G := by
      apply (le_div_iff₀ hc).mpr _ |>.trans_eq (by ring : G*16/c = (16/c)*G)
      linarith only [hG]
    calc
      _ ≤ (H : ℝ)^m * ((16/c)*G) := mul_le_mul_of_nonneg_left hLOG (by positivity)
      _ = _ := by ring
  have hlg := Real.log_le_rpow_div hx.le (by norm_num : (0 : ℝ)<1/2)
  have heq : (H : ℝ)^((m : ℝ)-1/2)*(H : ℝ)^(1/2 : ℝ) = (H : ℝ)^m := by
    rw [←Real.rpow_add hx,sub_add_cancel,Real.rpow_natCast]
  have hsecond : (H : ℝ)^((m : ℝ)-1/2) ≤ 2*(H : ℝ)^m/Real.log (H : ℝ) := by
    apply (le_div_iff₀ hL).mpr
    calc
      _ ≤ (H : ℝ)^((m : ℝ)-1/2)*(2*(H:ℝ)^(1/2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlg]) (Real.rpow_nonneg hx.le _)
      _ = _ := by rw [←heq]; ring
  apply (hmain H (by omega) b).trans
  apply (add_le_add hfirst (mul_le_mul_of_nonneg_left hsecond hK)).trans_eq
  ring

theorem translated_sifted {n m θ H : ℕ} (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n) (hH : 1 ≤ H)
    (b : Fin m → ℤ) :
    ((siftedValues (level H) (MaynardSquarefree.translateForm n m θ H b)).card : ℝ) ≤
      (H : ℝ)^m / normalizingSum (primeDensity n m θ) (primorial (level H)) (level H) +
      (m : ℝ)*(H : ℝ)^((m : ℝ)-1/2) := by
  apply finite_power_sieve hm hH _ _ (fun p hp => primeDensity_bounds hn hm hmn hp) (Nat.cast_nonneg _)
  intro d hd _
  have he := MaynardSquarefree.translated_density_error n m θ H d b (Nat.pos_of_ne_zero hd.ne_zero)
  rw [MaynardSquarefree.density_prodPrimeFactors n m θ hd] at he
  exact he

theorem translated_finite_prime_bound {n m θ H : ℕ} (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n)
    (hH : 1 ≤ H) (b : Fin m → ℤ) :
    ((primeValues (MaynardSquarefree.translateForm n m θ H b)).card : ℝ) ≤
      (H : ℝ)^m / normalizingSum (primeDensity n m θ) (primorial (level H)) (level H) +
      ((m : ℝ)+n)*(H : ℝ)^((m : ℝ)-1/2) := by
  apply primes_of_sift_and_small hm hH _ (Nat.cast_nonneg n) (translated_sifted hn hm hmn hH b)
  exact_mod_cast MaynardTranslatedSmall.small_positive_card n m θ H (level H) b hn hm

theorem translated_prime_count_upper {n m θ : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n)
    (hθpos : 0 < θ) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, ∀ b : Fin m → ℤ,
      ((primeValues (MaynardSquarefree.translateForm n m θ H b)).card : ℝ) ≤
        C*(H : ℝ)^m / Real.log (H : ℝ) := by
  have hn' : 0 < n := by omega
  have hm' : 0 < m := by omega
  obtain ⟨C,hC,hE⟩ := MaynardPrimeUpper.local_product_bound hn hm hmn hθpos hθ
  let g := primeDensity n m θ
  have he : ∀ᶠ z : ℕ in atTop, ∏ p ∈ MaynardSelbergDenominator.primes z, (1-g p) ≤ C/Real.log (z : ℝ) := hE
  have hg (p : ℕ) (hp : p.Prime) := primeDensity_bounds (θ := θ) hn' hm' hmn hp
  have hK (p : ℕ) (_ : 0 ≤ p) (hp : p.Prime) := primeDensity_le_inv (θ := θ) hn' hm hmn hp
  obtain ⟨c,hc,hd⟩ := MaynardSelbergDenominator.denominator_lower g
    (fun p hp => ⟨(hg p hp).1.le,(hg p hp).2⟩) hC hK he
  apply uniform_upper_of_denominator (fun H b => MaynardSquarefree.translateForm n m θ H b) g
    (show 0 ≤ (m : ℝ)+n by positivity)
  · refine ⟨c,hc,?_⟩
    simpa only [denominator_eq] using hd
  · exact fun H hH b => translated_finite_prime_bound hn' hm' hmn hH b

theorem frozen_translated_prime_upper {n k θ : ℕ} (hk : 1 ≤ k) (hn : 4*k ≤ n) (hθ2 : 2 ≤ θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, ∀ b : Fin (n-k) → ℤ,
      ((primeValues (MaynardSquarefree.translateForm n (n-k) θ H b)).card : ℝ) ≤
        C*(H : ℝ)^(n-k) / Real.log (H : ℝ) :=
  translated_prime_count_upper (by omega) (by omega) (Nat.sub_le ..) (by omega) hθ

end MaynardTranslatedUpper

namespace MaynardStatement

open Finset Filter MaynardSelbergUpper
open scoped Topology

noncomputable def scale (m N : ℕ) : ℝ := (N : ℝ)^m / Real.log (N : ℝ)

noncomputable def normalized (n k θ N : ℕ) : ℝ :=
  ((positivePrimeBox n (n-k) θ N).card : ℝ) / scale (n-k) N

private theorem scale_pos (m : ℕ) {N : ℕ} (hN : 3 ≤ N) : 0 < scale m N := by
  have hx : 1 < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  exact div_pos (pow_pos (by linarith) _) (Real.log_pos hx)

private theorem abs_normalized {a c w : ℝ} (hw : 0 < w) :
    |a/w-c| = |a-c*w|/w := by
  have heq : a/w-c = (a-c*w)/w := by field_simp
  rw [heq, abs_div, abs_of_pos hw]

theorem relative_error_iff (m : ℕ) (A : ℕ → ℝ) (c : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀,
      |A N - c*(N : ℝ)^m/Real.log (N:ℝ)| ≤ ε*(N:ℝ)^m/Real.log (N:ℝ)) ↔
    Tendsto (fun N => A N / scale m N) atTop (𝓝 c) := by
  constructor
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨T,hT,H⟩ := h (ε/2) (half_pos hε)
    apply eventually_atTop.mpr ⟨T, fun N hN => ?_⟩
    rw [Real.dist_eq, abs_normalized (scale_pos m (hT.trans hN))]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply (div_le_iff₀ (scale_pos m (hT.trans hN))).mpr
    simpa only [scale, ← mul_div_assoc] using H N hN
  · intro h ε hε
    obtain ⟨T, HT⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h ε hε)
    refine ⟨max 3 T, le_max_left .., fun N hN => ?_⟩
    have h3 := (le_max_left ..).trans hN
    have hh := (HT N ((le_max_right ..).trans hN)).le
    rw [Real.dist_eq, abs_normalized (scale_pos m h3)] at hh
    have hf := (div_le_iff₀ (scale_pos m h3)).mp hh
    simpa only [scale, mul_div_assoc] using hf

private theorem det_independent {ι R : Type*} [CommRing R] (u v : DecidableEq ι)
    (I J : Fintype ι) (A B : Matrix ι ι R) (h : ∀ i j, A i j = B i j) :
    @Matrix.det ι u I R _ A = @Matrix.det ι v J R _ B := by
  obtain rfl := Subsingleton.elim u v
  obtain rfl := Subsingleton.elim I J
  exact congrArg Matrix.det (Matrix.ext h)

noncomputable def literalNorm (n k θ N : ℕ) (a : Fin (n-k) → Fin N) : ℤ :=
  letI := Classical.propDecidable
  let coeff : ℕ → ℤ := fun t => if h : t < n-k then (((a ⟨t,h⟩).val+1 : ℕ) : ℤ) else 0
  (Matrix.of (fun r s : Fin n => if s.val ≤ r.val then coeff (r.val-s.val)
    else (θ:ℤ)*coeff (n+r.val-s.val))).det

theorem literalNorm_eq (n k θ N : ℕ) (a : Fin (n-k) → Fin N) :
    literalNorm n k θ N a = MaynardFrozenLocal.gridForm n (n-k) θ N a := by
  unfold literalNorm MaynardFrozenLocal.gridForm MaynardFrozenLocal.form
  apply det_independent
  intro r s
  dsimp only [Matrix.of_apply, MaynardFrozenLocal.pad]
  by_cases hs : s.val ≤ r.val <;> simp only [hs, ↓reduceIte]
  · split_ifs <;> rfl
  · split_ifs <;> rfl

noncomputable def literalBox (n k θ N : ℕ) : Finset (Fin (n-k) → Fin N) :=
  letI := Classical.propDecidable
  (Finset.univ : Finset (Fin (n-k) → Fin N)).filter
    (fun a => (2:ℤ) ≤ literalNorm n k θ N a ∧ (literalNorm n k θ N a).natAbs.Prime)

private theorem filtered_univ_compare {α : Type*} (I J : Fintype α)
    (p q : α → Prop) (dp : DecidablePred p) (dq : DecidablePred q) (h : ∀ x, p x ↔ q x) :
    @Finset.filter α p dp (@Finset.univ α I) = @Finset.filter α q dq (@Finset.univ α J) := by
  ext x
  constructor
  · intro hx
    exact (@Finset.mem_filter α q dq _ _).mpr ⟨@Finset.mem_univ α J x, (h x).mp ((@Finset.mem_filter α p dp _ _).mp hx).2⟩
  · intro hx
    exact (@Finset.mem_filter α p dp _ _).mpr ⟨@Finset.mem_univ α I x, (h x).mpr ((@Finset.mem_filter α q dq _ _).mp hx).2⟩

theorem literalBox_eq (n k θ N : ℕ) : literalBox n k θ N = positivePrimeBox n (n-k) θ N := by
  unfold literalBox positivePrimeBox
  apply filtered_univ_compare
  intro a
  rw [literalNorm_eq]

theorem frozen_iff_positive_limit : (letI := Classical.propDecidable;
∀ (n k θ : ℕ),
  1 ≤ k → 4 * k ≤ n → 2 ≤ θ →
  (∃ p : ℕ, p.Prime ∧ (p ∣ θ) ∧ ¬(p ^ 2 ∣ θ)) →
  ∃ c_nf : ℝ, 0 < c_nf ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧
        ∀ N : ℕ, N₀ ≤ N →
          (let normVal : (Fin (n - k) → Fin N) → ℤ := fun a =>
             (let coeff : ℕ → ℤ := fun t =>
                if h : t < n - k then (((a ⟨t, h⟩).val + 1 : ℕ) : ℤ) else 0;
              (Matrix.of (fun (r s : Fin n) =>
                if s.val ≤ r.val then coeff (r.val - s.val)
                else (θ : ℤ) * coeff (n + r.val - s.val))).det);
           |((((Finset.univ : Finset (Fin (n - k) → Fin N)).filter
                (fun a : Fin (n - k) → Fin N =>
                  (2 : ℤ) ≤ normVal a ∧ (Int.natAbs (normVal a)).Prime)).card : ℝ)) -
            c_nf * ((N : ℝ) ^ (n - k)) / Real.log (N : ℝ)| ≤
            ε * ((N : ℝ) ^ (n - k)) / Real.log (N : ℝ))) ↔
    ∀ n k θ : ℕ, 1 ≤ k → 4*k ≤ n → 2 ≤ θ →
      (∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) →
      ∃ c : ℝ, 0 < c ∧ Tendsto (normalized n k θ) atTop (𝓝 c) := by
  classical
  change (∀ n k θ : ℕ, 1 ≤ k → 4*k ≤ n → 2 ≤ θ →
    (∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) → ∃ c : ℝ, 0 < c ∧
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀,
      |((literalBox n k θ N).card : ℝ) - c*(N:ℝ)^(n-k)/Real.log (N:ℝ)| ≤
        ε*(N:ℝ)^(n-k)/Real.log (N:ℝ)) ↔ _
  simp_rw [literalBox_eq]
  constructor
  · intro H n k θ hk hn hθ hp
    obtain ⟨c,hc,HC⟩ := H n k θ hk hn hθ hp
    refine ⟨c,hc,(relative_error_iff (n-k) (fun N => ((positivePrimeBox n (n-k) θ N).card : ℝ)) c).1 ?_⟩
    exact HC
  · intro H n k θ hk hn hθ hp
    obtain ⟨c,hc,HC⟩ := H n k θ hk hn hθ hp
    exact ⟨c,hc,(relative_error_iff (n-k) (fun N => ((positivePrimeBox n (n-k) θ N).card : ℝ)) c).2 HC⟩

theorem bounded_normalized {n k θ : ℕ} (hk : 1 ≤ k) (hn : 4*k ≤ n) (hθ2 : 2 ≤ θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, normalized n k θ N ∈ Set.Icc 0 C := by
  obtain ⟨C,hC,H⟩ := MaynardPrimeUpper.prime_count_upper hk hn hθ2 hθ
  refine ⟨C,hC,?_⟩
  filter_upwards [H, eventually_ge_atTop (3:ℕ)] with N hu hN
  have hpos := scale_pos (n-k) hN
  refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_iff₀ hpos).mpr ?_⟩
  simpa only [scale, ← mul_div_assoc] using hu

end MaynardStatement

namespace MaynardMacroPartition

open Finset Filter MaynardFrozenLocal MaynardSelbergUpper MaynardSquarefree MaynardTranslatedUpper
open scoped Topology

def blockOffset {m M : ℕ} (H : ℕ) (b : Fin m → Fin M) (i : Fin m) : ℤ := (b i).val * H

noncomputable def translatedPrimeCount (n m θ H : ℕ) (v : Fin m → ℤ) : ℕ :=
  (primeValues (translateForm n m θ H v)).card

def joinBlocks (m M H : ℕ) : ((Fin m → Fin M) × (Fin m → Fin H)) ≃ (Fin m → Fin (M*H)) :=
  (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Fin M) (fun _ => Fin H)).symm.trans
    (Equiv.piCongrRight (fun _ => finProdFinEquiv))

theorem joinBlocks_coeff {m M H : ℕ} (b : Fin m → Fin M) (u : Fin m → Fin H) (i : Fin m) :
    ((((joinBlocks m M H (b,u) i).val+1 : ℕ) : ℤ)) = blockOffset H b i + (((u i).val+1 : ℕ) : ℤ) := by
  change (((u i).val + H*(b i).val + 1 : ℕ) : ℤ) = _
  simp only [blockOffset, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  ring

theorem joinBlocks_form (n m θ M H : ℕ) (b : Fin m → Fin M) (u : Fin m → Fin H) :
    gridForm n m θ (M*H) (joinBlocks m M H (b,u)) = translateForm n m θ H (blockOffset H b) u := by
  unfold gridForm translateForm
  congr 1
  funext i; exact joinBlocks_coeff b u i

theorem partition_exact (n m θ M H : ℕ) :
    (positivePrimeBox n m θ (M*H)).card =
      ∑ b : Fin m → Fin M, translatedPrimeCount n m θ H (blockOffset H b) := by
  classical
  let val := fun p : (Fin m → Fin M) × (Fin m → Fin H) => translateForm n m θ H (blockOffset H p.1) p.2
  let good := fun x : ℤ => 2 ≤ x ∧ x.natAbs.Prime
  calc
    _ = (univ.filter (fun p => good (val p))).card := by
      symm
      apply card_equiv (joinBlocks m M H)
      rintro ⟨b, u⟩
      simp only [val, good, positivePrimeBox, mem_filter, mem_univ, true_and, joinBlocks_form]
    _ = ∑ p : (Fin m → Fin M) × (Fin m → Fin H), (if good (val p) then 1 else 0) := card_filter ..
    _ = ∑ b : Fin m → Fin M, ∑ u : Fin m → Fin H, (if good (val (b,u)) then 1 else 0) :=
      Fintype.sum_prod_type _
    _ = _ := by simp only [translatedPrimeCount, primeValues, card_filter, val, good]

private theorem card_mono (n m θ : ℕ) (P : ℤ → Prop) [DecidablePred P] {K N : ℕ} (hKN : K ≤ N) :
    ((univ : Finset (Fin m → Fin K)).filter (fun a => P (gridForm n m θ K a))).card ≤
      ((univ : Finset (Fin m → Fin N)).filter (fun a => P (gridForm n m θ N a))).card := by
  classical
  let j (a : Fin m → Fin K) := fun i => Fin.castLE hKN (a i)
  apply card_le_card_of_injOn j
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
  · intro a _ b _ h
    funext i
    exact Fin.castLE_injective hKN (congrFun h i)

private theorem count_difference (n m θ K N : ℕ) (hKN : K ≤ N) :
    (positivePrimeBox n m θ K).card ≤ (positivePrimeBox n m θ N).card ∧
    (positivePrimeBox n m θ N).card - (positivePrimeBox n m θ K).card ≤ N^m - K^m := by
  classical
  let P := fun z : ℤ => 2 ≤ z ∧ z.natAbs.Prime
  have hp := card_mono n m θ P hKN
  have hc := card_mono n m θ (fun z => ¬ P z) hKN
  have total (A : ℕ) : (positivePrimeBox n m θ A).card +
      ((univ : Finset (Fin m → Fin A)).filter (fun a => ¬ P (gridForm n m θ A a))).card = A^m := by
    simpa only [positivePrimeBox, P, card_univ, Fintype.card_fun, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m → Fin A)))
        (p := fun a => P (gridForm n m θ A a))
  refine ⟨hp, ?_⟩
  have h₁ := total K
  have h₂ := total N
  omega

private theorem power_boundary (N K m : ℕ) (h : K ≤ N) :
    N^m - K^m ≤ m * (N-K) * N^(m-1) := by
  have hh := abs_pow_sub_pow_le (N : ℤ) (K : ℤ) m
  have hpow : (K : ℤ)^m ≤ (N : ℤ)^m := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) _
  have hh' : (N : ℤ)^m - (K : ℤ)^m ≤ ((N:ℤ)-K)*m*(N:ℤ)^(m-1) := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr hpow), abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h : (K:ℤ) ≤ N)),
      abs_of_nonneg (Int.natCast_nonneg N), abs_of_nonneg (Int.natCast_nonneg K),
      max_eq_left (by exact_mod_cast h : (K:ℤ) ≤ N)] using hh
  have H : ((N^m - K^m : ℕ) : ℤ) ≤ ((m * (N-K) * N^(m-1) : ℕ) : ℤ) := by
    rw [Nat.cast_sub (Nat.pow_le_pow_left h m)]
    push_cast [Nat.cast_sub h]
    linarith only [hh']
  exact_mod_cast H

theorem remainder_bound (n m θ M N : ℕ) (hM : 0<M) :
    (positivePrimeBox n m θ (M*(N/M))).card ≤ (positivePrimeBox n m θ N).card ∧
      (positivePrimeBox n m θ N).card - (positivePrimeBox n m θ (M*(N/M))).card ≤
        m*M*N^(m-1) := by
  have h := Nat.mul_div_le N M
  obtain ⟨hp, hd⟩ := count_difference n m θ _ _ h
  refine ⟨hp, hd.trans ((power_boundary N _ m h).trans ?_)⟩
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  have hmod := Nat.mod_add_div N M
  have hlt := Nat.mod_lt N hM
  omega

theorem remainder_tendsto_zero (n m θ M : ℕ) (hM : 0 < M) (hm : 0 < m) :
    Tendsto (fun N : ℕ => (((positivePrimeBox n m θ N).card : ℝ) -
      ((positivePrimeBox n m θ (M*(N/M))).card : ℝ)) / MaynardStatement.scale m N) atTop (𝓝 0) := by
  have hl : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (r := (1 : ℝ)) zero_lt_one).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, Real.rpow_one] using h
  have ht : Tendsto (fun N : ℕ => ((m*M : ℕ) : ℝ) * (Real.log (N:ℝ) / (N:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hl.const_mul ((m*M : ℕ) : ℝ)
  apply squeeze_zero' _ _ ht
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
    apply div_nonneg
    · apply sub_nonneg.mpr; exact_mod_cast (remainder_bound n m θ M N hM).1
    · exact div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.log_nonneg (by exact_mod_cast (by omega : 1≤N)))
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
    have hn : 1 < (N:ℝ) := by exact_mod_cast hN
    have hn₀ : 0 < (N:ℝ) := by linarith
    have hlog := Real.log_pos hn
    have hs : 0 < MaynardStatement.scale m N := div_pos (pow_pos hn₀ _) hlog
    obtain ⟨hmono, hbound⟩ := remainder_bound n m θ M N hM
    calc
      _ ≤ ((m*M : ℕ) : ℝ) * (N:ℝ)^(m-1) / MaynardStatement.scale m N := by
        apply (div_le_div_iff_of_pos_right hs).mpr
        exact_mod_cast (show ((positivePrimeBox n m θ N).card:ℝ) - (positivePrimeBox n m θ (M*(N/M))).card ≤
          ((m*M*N^(m-1) : ℕ) : ℝ) by rw [← Nat.cast_sub hmono]; exact_mod_cast hbound)
      _ = _ := by
        obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
        simp only [MaynardStatement.scale, Nat.add_one_sub_one, pow_succ]
        field_simp

end MaynardMacroPartition

namespace MaynardLocalization
open Filter Finset MaynardStatement MaynardBoundary MaynardRealPlace
open scoped Topology Classical

theorem limit_of_shrinking_bands (x center width : ℕ → ℝ)
    (hw : Tendsto width atTop (𝓝 0))
    (hb : ∀ M, 0 < M → ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      center M - η ≤ x N ∧ x N ≤ center M + width M + η) :
    ∃ c : ℝ, Tendsto x atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨M, hM, hwidth⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hw.eventually_lt_const (show 0 < ε/2 by linarith))).exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb M hM (ε/8) (by linarith))
  refine ⟨N,fun u hu v hv => ?_⟩
  rw [Real.dist_eq, abs_lt]
  obtain ⟨hu₁,hu₂⟩ := hN u hu
  obtain ⟨hv₁,hv₂⟩ := hN v hv
  constructor <;> linarith

theorem limit_positive_of_subsequence_lower {x y : ℕ → ℝ} {c a : ℝ}
    (hx : Tendsto x atTop (𝓝 c)) (hy : Tendsto y atTop (𝓝 a))
    (ha : 0 < a) (hle : ∀ᶠ N in atTop, y N ≤ x N) : 0 < c :=
  ha.trans_le (le_of_tendsto_of_tendsto hy hx hle)

theorem floor_scale_ratio (m : ℕ) {M : ℕ} (hM : 0 < M) :
    Tendsto (fun N : ℕ => scale m (N/M) / scale m N) atTop (𝓝 (1 / (M : ℝ)^m)) := by
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have hinv : 0 < (1 / (M : ℝ)) := one_div_pos.mpr hMr
  have hr : Tendsto (fun N : ℕ => ((N/M : ℕ) : ℝ)/(N:ℝ)) atTop (𝓝 (1/(M:ℝ))) := by
    have h := (tendsto_nat_floor_mul_div_atTop hinv.le).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, one_div, inv_mul_eq_div, Nat.floor_div_natCast, Nat.floor_natCast] using h
  have hd : Tendsto (fun N : ℕ => N/M) atTop atTop := Nat.tendsto_div_const_atTop hM.ne'
  have hH := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).comp hd
  have hf : Tendsto (fun N : ℕ => (N:ℝ)/((N/M : ℕ):ℝ)) atTop (𝓝 (M:ℝ)) := by
    simpa only [inv_div, one_div, inv_inv] using (hr.inv₀ hinv.ne')
  have hlog := (Real.continuousAt_log hMr.ne').tendsto.comp hf
  have hsmall := hlog.mul (tendsto_inv_atTop_zero.comp hH)
  have hratio : Tendsto (fun N : ℕ => Real.log (N:ℝ)/Real.log ((N/M : ℕ):ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).add hsmall
    simp only [mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 3, hd.eventually (eventually_ge_atTop 3)] with N hN hHN
    have hNr : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hHr : 1 < ((N/M : ℕ):ℝ) := by exact_mod_cast (show 1 < N/M by omega)
    simp only [Function.comp_apply, Real.log_div hNr.ne' (zero_lt_one.trans hHr).ne']
    field_simp [Real.log_ne_zero_of_pos_of_ne_one (zero_lt_one.trans hHr) hHr.ne']
    ring
  have H := (hr.pow m).mul hratio
  rw [show 1/(M:ℝ)^m = (1/(M:ℝ))^m * 1 by simp [one_div,inv_pow]]
  apply H.congr'
  exact Eventually.of_forall fun N => by simp [scale,div_eq_mul_inv,mul_inv_rev]; ring

open MaynardMacroPartition MaynardSquarefree MaynardTranslatedUpper MaynardSelbergUpper

def unitCell {m M : ℕ} (b : Fin m → Fin M) (x : Fin m → ℝ) : Prop :=
  ∀ i, x i ∈ Set.Icc (((b i).val : ℝ)/M) ((((b i).val : ℝ)+1)/M)

noncomputable def positiveBoxes (n k θ M : ℕ) : Finset (Fin (n-k) → Fin M) :=
  univ.filter fun b => ∀ x, unitCell b x → 0 < realForm n k θ x

private theorem positive_disjoint (n k θ M : ℕ) :
    Disjoint (positiveBoxes n k θ M) (unitCrossingBoxes n k θ M) := by
  classical
  refine disjoint_left.mpr fun b hb hc => ?_
  obtain ⟨x,_,hx,_,hlo,_⟩ := (mem_filter.mp hc).2
  exact (not_lt_of_ge hlo) ((mem_filter.mp hb).2 x hx)

private theorem realized_value {n k θ M H : ℕ} (hM : 0 < M) (hH : 0 < H)
    (b : Fin (n-k) → Fin M) (a : Fin (n-k) → Fin H) :
    ∃ x, unitCell b x ∧
      (translateForm n (n-k) θ H (blockOffset H b) a : ℝ) =
        ((M:ℝ)*H)^n * realForm n k θ x := by
  let z (i : Fin (n-k)) : ℤ := blockOffset H b i + (((a i).val+1 : ℕ):ℤ)
  let x (i : Fin (n-k)) : ℝ := (z i : ℝ)/((M:ℝ)*H)
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hh : 0 < (H:ℝ) := by exact_mod_cast hH
  have ht := mul_pos hm hh
  refine ⟨x,?_,?_⟩
  · intro i
    have hz : (z i : ℝ) = ((b i).val : ℝ)*(H:ℝ)+((a i).val:ℝ)+1 := by
      simp [z,blockOffset,add_assoc]
    have ha : ((a i).val : ℝ) + 1 ≤ (H:ℝ) := by exact_mod_cast (a i).isLt
    change ((b i).val:ℝ)/M ≤ (z i : ℝ)/((M:ℝ)*H) ∧ (z i : ℝ)/((M:ℝ)*H) ≤ (((b i).val : ℝ)+1)/M
    rw [le_div_iff₀ ht, div_le_iff₀ ht, hz]
    constructor <;> field_simp <;> nlinarith [Nat.cast_nonneg (α:=ℝ) (a i).val]
  · have he : ((M:ℝ)*H) • x = fun i => (z i : ℝ) := by
      funext i
      change ((M:ℝ)*H)*((z i : ℝ)/((M:ℝ)*H)) = _
      field_simp
    rw [← realForm_homogeneous, he, realForm_intCast]
    rfl

theorem positive_norm_band {n k θ M : ℕ} (hM : 0 < M)
    {b : Fin (n-k) → Fin M} (hb : b ∈ positiveBoxes n k θ M) :
    ∃ a c : ℝ, 0 < a ∧ a < c ∧ ∀ H : ℕ, 0 < H → ∀ u : Fin (n-k) → Fin H,
      a*(H:ℝ)^n < (translateForm n (n-k) θ H (blockOffset H b) u : ℝ) ∧
      (translateForm n (n-k) θ H (blockOffset H b) u : ℝ) ≤ c*(H:ℝ)^n := by
  let lo := fun i => ((b i).val : ℝ)/M
  let hi := fun i => (((b i).val : ℝ)+1)/M
  let S := Set.Icc lo hi
  let f := realForm n k θ
  have hpos : (0:ℝ) < M := by exact_mod_cast hM
  have hle : lo ≤ hi := fun i => div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hpos.le
  have hne : S.Nonempty := Set.nonempty_Icc.mpr hle
  have hcompact : IsCompact S := isCompact_Icc
  have hcont : ContinuousOn f S := (realForm_continuous n k θ).continuousOn
  obtain ⟨x,hx,hmin⟩ := hcompact.exists_isMinOn hne hcont
  obtain ⟨y,hy,hmax⟩ := hcompact.exists_isMaxOn hne hcont
  have hx0 : 0 < f x := (mem_filter.mp hb).2 x (fun i => ⟨hx.1 i, hx.2 i⟩)
  have hp := pow_pos hpos n
  refine ⟨(M:ℝ)^n*(f x/2), (M:ℝ)^n*f y, mul_pos hp (half_pos hx0),
    mul_lt_mul_of_pos_left ((half_lt_self hx0).trans_le (hmin hy)) hp, ?_⟩
  intro H hH u
  obtain ⟨z,hz,he⟩ := realized_value (n:=n) (k:=k) (θ:=θ) hM hH b u
  have hzS : z ∈ S := ⟨fun i => (hz i).1,fun i => (hz i).2⟩
  have hH' : (0:ℝ)<H := by exact_mod_cast hH
  rw [he, mul_pow, mul_right_comm ((M:ℝ)^n) (f x/2), mul_right_comm ((M:ℝ)^n) (f y)]
  exact ⟨mul_lt_mul_of_pos_left ((half_lt_self hx0).trans_le (hmin hzS)) (mul_pos hp (pow_pos hH' n)),
    mul_le_mul_of_nonneg_left (hmax hzS) (mul_pos hp (pow_pos hH' n)).le⟩

private theorem outside_count_zero {n k θ M H : ℕ} (hM : 0 < M) (hH : 0 < H)
    (b : Fin (n-k) → Fin M) (hp : b ∉ positiveBoxes n k θ M)
    (hb : b ∉ unitCrossingBoxes n k θ M) : translatedPrimeCount n (n-k) θ H (blockOffset H b) = 0 := by
  classical
  simp only [positiveBoxes, mem_filter, mem_univ, true_and, not_forall] at hp
  obtain ⟨y,hy⟩ := hp
  obtain ⟨hcell,hbad⟩ := hy
  have hy' : unitCell b y ∧ realForm n k θ y ≤ 0 := ⟨hcell,by simpa only [not_lt] using hbad⟩
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro a _ hprime
  obtain ⟨x,hx,he⟩ := realized_value (n:=n) (k:=k) (θ:=θ) hM hH b a
  have hval : (0:ℝ) < (translateForm n (n-k) θ H (blockOffset H b) a : ℝ) := by exact_mod_cast (show (0:ℤ)<_ by omega : (0:ℤ) < translateForm n (n-k) θ H (blockOffset H b) a)
  have hxpos : 0 < realForm n k θ x := pos_of_mul_pos_right (he ▸ hval) (by positivity)
  exact hb (mem_filter.mpr ⟨mem_univ _, y,x,hy'.1,hx,hy'.2,hxpos.le⟩)

noncomputable def cellCount (n k θ M : ℕ) (b : Fin (n-k) → Fin M) (H : ℕ) : ℕ :=
  translatedPrimeCount n (n-k) θ H (blockOffset H b)

private theorem classify_partition {n k θ M H : ℕ} (hM : 0 < M) (hH : 0 < H) :
    (positivePrimeBox n (n-k) θ (M*H)).card =
      (∑ b ∈ positiveBoxes n k θ M, cellCount n k θ M b H) +
      ∑ b ∈ unitCrossingBoxes n k θ M, cellCount n k θ M b H := by
  classical
  rw [partition_exact, ←sum_union (positive_disjoint n k θ M)]
  symm
  apply sum_subset (subset_univ _)
  intro b _ hb
  have hn := not_or.mp (fun h => hb (mem_union.mpr h))
  exact outside_count_zero hM hH b hn.1 hn.2

private theorem scale_positive (m : ℕ) {N : ℕ} (hN : 3 ≤ N) : 0 < scale m N :=
  div_pos (pow_pos (by exact_mod_cast (show 0 < N by omega)) _) (Real.log_pos (by exact_mod_cast (show 1 < N by omega)))

noncomputable def cellNormalized (n k θ M : ℕ) (b : Fin (n-k) → Fin M) (H : ℕ) : ℝ :=
  (cellCount n k θ M b H : ℝ) / scale (n-k) H

private theorem global_row_limit {n k θ M : ℕ} (hM : 0 < M) (b : Fin (n-k) → Fin M) {c : ℝ}
    (hl : Tendsto (cellNormalized n k θ M b) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => (cellCount n k θ M b (N/M) : ℝ) / scale (n-k) N)
      atTop (𝓝 (c * (1 / (M : ℝ)^(n-k)))) := by
  have hd := Nat.tendsto_div_const_atTop hM.ne'
  apply ((hl.comp hd).mul (floor_scale_ratio (n-k) hM)).congr'
  filter_upwards [hd.eventually (eventually_ge_atTop 3)] with N hN
  change _ / scale (n-k) (N/M) * (scale (n-k) (N/M) / _) = _
  field_simp [(scale_positive (n-k) hN).ne']

theorem exists_normalized_limit_of_partial {n k θ : ℕ} (hk : 1 ≤ k) (hn : 4*k ≤ n) (hθ2 : 2 ≤ θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (S : (M : ℕ) → Finset (Fin (n-k) → Fin M))
    (hS : ∀ M, S M ⊆ positiveBoxes n k θ M)
    (hmissing : Tendsto (fun M => ((positiveBoxes n k θ M \ S M).card:ℝ) / (M:ℝ)^(n-k))
      atTop (𝓝 0))
    (c : (M : ℕ) → (Fin (n-k) → Fin M) → ℝ)
    (hlocal : ∀ M, 0 < M → ∀ b ∈ S M,
      Tendsto (cellNormalized n k θ M b) atTop (𝓝 (c M b))) :
    ∃ L : ℝ, Tendsto (normalized n k θ) atTop (𝓝 L) := by
  classical
  let m := n-k
  have hm : 0 < m := by dsimp [m]; omega
  obtain ⟨K,hK,hup⟩ := frozen_translated_prime_upper hk hn hθ2 hθ
  let A (M : ℕ) := ∑ b ∈ S M, c M b * (1/(M:ℝ)^m)
  let T (M : ℕ) := (positiveBoxes n k θ M \ S M) ∪ unitCrossingBoxes n k θ M
  have hdis (M : ℕ) : Disjoint (positiveBoxes n k θ M \ S M) (unitCrossingBoxes n k θ M) :=
    (positive_disjoint n k θ M).mono_left sdiff_subset
  let W (M : ℕ) := (2*K) * ((T M).card / (M:ℝ)^m)
  have hW : Tendsto W atTop (𝓝 0) := by
    have ht := hmissing.add (unit_crossing_density_zero n k θ hm)
    simp only [zero_add] at ht
    simpa only [W,m,T,card_union_of_disjoint (hdis _),Nat.cast_add,add_div,mul_zero] using
      ht.const_mul (2*K)
  apply limit_of_shrinking_bands (normalized n k θ) A W hW
  intro M hM η hη
  let Q (b : Fin (n-k) → Fin M) (N : ℕ) := (cellCount n k θ M b (N/M) : ℝ) / scale m N
  let U (N : ℕ) := ∑ b ∈ S M, Q b N
  let V (N : ℕ) := ∑ b ∈ T M, Q b N
  let R (N : ℕ) := (((positivePrimeBox n m θ N).card : ℝ) - ((positivePrimeBox n m θ (M*(N/M))).card : ℝ)) / scale m N
  have hU : Tendsto U atTop (𝓝 (A M)) :=
    tendsto_finsetSum _ fun b hb => global_row_limit hM b (hlocal M hM b hb)
  have hR : Tendsto R atTop (𝓝 0) := remainder_tendsto_zero n m θ M hM hm
  have hat : Tendsto (fun N => U N + R N) atTop (𝓝 (A M)) := by simpa only [add_zero] using hU.add hR
  have hMd : (0:ℝ) < (M:ℝ)^m := pow_pos (by exact_mod_cast hM) _
  have hratio := (floor_scale_ratio m hM).eventually_lt_const
    ((div_lt_div_iff_of_pos_right hMd).mpr (by norm_num : (1:ℝ) < 2))
  have hd := Nat.tendsto_div_const_atTop hM.ne'
  obtain ⟨N₀,hclose⟩ := Metric.tendsto_atTop.mp hat η hη
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop (3:ℕ),
    hd.eventually (eventually_ge_atTop (1:ℕ)), hd.eventually hup, hratio] with N hN₀ hN hH hKrow hscale
  have hsc := scale_positive m hN
  have hsum : (((positivePrimeBox n m θ (M*(N/M))).card : ℕ) : ℝ)/scale m N = U N + V N := by
    have split : (positivePrimeBox n (n-k) θ (M*(N/M))).card =
        (∑ b ∈ S M, cellCount n k θ M b (N/M)) + ∑ b ∈ T M, cellCount n k θ M b (N/M) := by
      unfold T
      rw [classify_partition (n:=n) (k:=k) (θ:=θ) hM hH, sum_union (hdis M), ←sum_sdiff (hS M)]
      omega
    rw [split, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, add_div, Finset.sum_div, Finset.sum_div]
  have hx : normalized n k θ N = (U N + R N) + V N := by
    change ((positivePrimeBox n m θ N).card : ℝ)/scale m N = _
    rw [show R N = ((positivePrimeBox n m θ N).card : ℝ)/scale m N - ((positivePrimeBox n m θ (M*(N/M))).card : ℝ)/scale m N from sub_div ..,hsum]
    ring
  have hV₀ : 0 ≤ V N := sum_nonneg fun b _ => div_nonneg (Nat.cast_nonneg _) hsc.le
  have hV : V N ≤ W M := by
    calc
      _ ≤ ∑ _b ∈ T M, K * (2 / (M:ℝ)^m) := by
        apply sum_le_sum
        intro b _
        have hu : (cellCount n k θ M b (N/M) : ℝ) ≤ K * scale m (N/M) := by
          simpa only [cellCount,translatedPrimeCount,scale,← mul_div_assoc] using hKrow (blockOffset (N/M) b)
        calc
          _ ≤ (K * scale m (N/M))/scale m N := div_le_div_of_nonneg_right hu hsc.le
          _ = K*(scale m (N/M)/scale m N) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hscale.le hK.le
      _ = _ := by simp only [W,sum_const,nsmul_eq_mul]; ring
  have hclose' := hclose N hN₀
  rw [Real.dist_eq,abs_lt] at hclose'
  rw [hx]
  constructor <;> linarith only [hclose'.1,hclose'.2,hV₀,hV]

theorem exists_normalized_limit_of_local {n k θ : ℕ} (hk : 1 ≤ k) (hn : 4*k ≤ n) (hθ2 : 2 ≤ θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (c : (M : ℕ) → (Fin (n-k) → Fin M) → ℝ)
    (hlocal : ∀ M, 0 < M → ∀ b ∈ positiveBoxes n k θ M,
      Tendsto (cellNormalized n k θ M b) atTop (𝓝 (c M b))) :
    ∃ L : ℝ, Tendsto (normalized n k θ) atTop (𝓝 L) := by
  refine exists_normalized_limit_of_partial hk hn hθ2 hθ (positiveBoxes n k θ)
    (fun _ => Subset.refl _) ?_ c hlocal
  simp

theorem normalized_limit_positive_of_one_cell {n k θ M : ℕ} (hM : 0 < M)
    (b : Fin (n-k) → Fin M) {L a : ℝ} (hL : Tendsto (normalized n k θ) atTop (𝓝 L))
    (ha : Tendsto (cellNormalized n k θ M b) atTop (𝓝 a)) (hpos : 0 < a) : 0 < L := by
  have hW := global_row_limit hM b ha
  apply limit_positive_of_subsequence_lower hL hW (mul_pos hpos (by positivity))
  filter_upwards [eventually_ge_atTop (3:ℕ)] with N hN
  apply div_le_div_of_nonneg_right _ (scale_positive (n-k) hN).le
  have h₁ : cellCount n k θ M b (N/M) ≤ (positivePrimeBox n (n-k) θ (M*(N/M))).card := by
    rw [partition_exact]
    exact single_le_sum (fun j _ => Nat.zero_le (translatedPrimeCount n (n-k) θ (N/M) (blockOffset (N/M) j))) (mem_univ b)
  exact_mod_cast h₁.trans (remainder_bound n (n-k) θ M N hM).1

theorem exists_positive_macrobox (n k θ : ℕ) (hm : 0 < n-k) :
    ∃ (M : ℕ), 0 < M ∧ ∃ b : Fin (n-k) → Fin M, b ∈ positiveBoxes n k θ M := by
  classical
  let center := axisLine (n-k) (1/2) 0
  have hval : realForm n k θ center = (1/2:ℝ)^n := realForm_on_axis n k θ hm _
  have hpow : 0 < (1/2:ℝ)^n := by positivity
  obtain ⟨δ,hδ,hball⟩ := Metric.continuous_iff.mp (realForm_continuous n k θ) center
    ((1/2:ℝ)^n) hpow
  obtain ⟨T,hT⟩ := exists_nat_gt (max 1 (1 / δ))
  have h₁ : 1 < (T : ℝ) := (le_max_left ..).trans_lt hT
  have hT0 := zero_lt_one.trans h₁
  have ht : 0 < T := by exact_mod_cast hT0
  have hδT := (div_lt_iff₀ hδ).mp ((le_max_right ..).trans_lt hT)
  have hM : 0 < ((2*T : ℕ) : ℝ) := by positivity
  have hw : 1 / ((2*T : ℕ) : ℝ) < δ := by
    apply (div_lt_iff₀ hM).mpr
    push_cast
    nlinarith
  let b (i : Fin (n-k)) : Fin (2*T) := ⟨if i.val = 0 then T else 0, by split_ifs <;> omega⟩
  have corner (i : Fin (n-k)) : ((b i).val : ℝ) / ((2*T : ℕ) : ℝ) = center i := by
    by_cases h : i.val = 0
    · simp only [b,h,↓reduceIte,center,axisLine,Nat.cast_mul,Nat.cast_ofNat]
      field_simp
    · simp [b,h,center,axisLine]
  refine ⟨2*T, by omega, b, mem_filter.mpr ⟨mem_univ _, fun x hx => ?_⟩⟩
  have hdist : dist x center < δ := by
    apply (dist_pi_lt_iff hδ).mpr
    intro i
    have hlo := (hx i).1
    have hhi := (hx i).2
    rw [← corner i,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hlo)]
    have he : (((b i).val : ℝ) + 1) / ((2*T:ℕ):ℝ) = (b i).val / ((2*T:ℕ):ℝ) + 1/((2*T:ℕ):ℝ) := by ring
    rw [he] at hhi
    linarith
  have hclose := hball x hdist
  rw [Real.dist_eq,hval,abs_lt] at hclose
  linarith

theorem positive_limit_of_common_local {n k θ : ℕ} (hk : 1 ≤ k) (hn : 4*k ≤ n) (hθ2 : 2 ≤ θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) {a : ℝ} (ha : 0 < a)
    (hlocal : ∀ M, 0 < M → ∀ b ∈ positiveBoxes n k θ M,
      Tendsto (cellNormalized n k θ M b) atTop (𝓝 a)) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (normalized n k θ) atTop (𝓝 L) := by
  obtain ⟨L,hL⟩ := exists_normalized_limit_of_local hk hn hθ2 hθ (fun _ _ => a) hlocal
  obtain ⟨M,hM,b,hb⟩ := exists_positive_macrobox n k θ (by omega)
  exact ⟨L,normalized_limit_positive_of_one_cell hM b hL (hlocal M hM b hb) ha,hL⟩

end MaynardLocalization

namespace MaynardCell

open NumberField MaynardMaximal MaynardMacroPartition MaynardSquarefree Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {n k θ M H : ℕ}

noncomputable def cellIdeal (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (u : Fin (n-k) → Fin H) : Ideal (𝓞 K) :=
  Ideal.span {integralGenerator hn e (joinBlocks (n-k) M H (b,u))}

theorem cell_generator_norm (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (u : Fin (n-k) → Fin H) :
    Algebra.norm ℤ (integralGenerator hn e (joinBlocks (n-k) M H (b,u))) =
      translateForm n (n-k) θ H (blockOffset H b) u := by
  rw [integer_norm_frozen]
  exact joinBlocks_form n (n-k) θ M H b u

theorem cellIdeal_norm (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (u : Fin (n-k) → Fin H) :
    (cellIdeal hn e b u).absNorm = (translateForm n (n-k) θ H (blockOffset H b) u).natAbs := by
  rw [cellIdeal, Ideal.absNorm_span_singleton, cell_generator_norm]

private def cut {r : ℕ} (hr : 0 < r) (x : Fin H) : Fin r :=
  ⟨x.val*r/H, (Nat.div_lt_iff_lt_mul ((Nat.zero_le _).trans_lt x.isLt)).mpr
    ((Nat.mul_lt_mul_of_pos_right x.isLt hr).trans_eq (Nat.mul_comm H r))⟩

private theorem cut_width {r : ℕ} (hr : 0 < r) (x y : Fin H) (he : cut hr x = cut hr y) :
    |(x.val:ℤ) - (y.val:ℤ)| ≤ ((H/r:ℕ):ℤ) := by
  have hq : x.val*r/H = y.val*r/H := congrArg Fin.val he
  have hH : 0 < H := (Nat.zero_le _).trans_lt x.isLt
  have hx := Nat.lt_div_mul_add (a:=x.val*r) hH
  have hy := Nat.lt_div_mul_add (a:=y.val*r) hH
  have hxl := Nat.div_mul_le_self (x.val*r) H
  have hyl := Nat.div_mul_le_self (y.val*r) H
  rw [hq] at hx hxl
  have hxy : x.val - y.val ≤ H/r := by
    rw [Nat.le_div_iff_mul_le hr,Nat.sub_mul]
    omega
  have hyx : y.val - x.val ≤ H/r := by
    rw [Nat.le_div_iff_mul_le hr,Nat.sub_mul]
    omega
  rw [abs_le]
  omega

private theorem choose_cuts (hn : 0 < n) (θ : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ r : ℕ, 0 < r ∧ ∀ H : ℕ, 1 ≤ H →
      (n.factorial:ℝ) * (max 1 |(θ:ℝ)| * ((H/r:ℕ):ℝ))^n < c * (H:ℝ)^n := by
  let A := (n.factorial:ℝ) * (max 1 |(θ:ℝ)|)^n
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨r,hr⟩ := exists_nat_gt (A/c)
  have hr0 : 0 < (r:ℝ) := (div_nonneg hA hc.le).trans_lt hr
  have hrn : 0 < r := by exact_mod_cast hr0
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hrn)
  have hAr : A < c*(r:ℝ)^n := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp (hr.trans_le (le_self_pow₀ hr1 hn.ne'))
  refine ⟨r,hrn,fun H hH => ?_⟩
  have hB : ((H/r:ℕ):ℝ)*r ≤ H := by exact_mod_cast Nat.div_mul_le_self H r
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  rw [mul_pow,← mul_assoc]
  apply lt_of_mul_lt_mul_right _ (pow_nonneg hr0.le n)
  calc
    A * ((H/r:ℕ):ℝ)^n * (r:ℝ)^n = A * (((H/r:ℕ):ℝ)*r)^n := by rw [mul_pow,mul_assoc]
    _ ≤ A * (H:ℝ)^n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB n) hA
    _ < c * (r:ℝ)^n * (H:ℝ)^n := mul_lt_mul_of_pos_right hAr (pow_pos hH' n)
    _ = _ := by ring

private theorem cell_injective (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) {r : ℕ} (hr : 0 < r)
    (hsize : ∀ u : Fin (n-k) → Fin H, (n.factorial:ℤ) * (max 1 |(θ:ℤ)| * ((H/r:ℕ):ℤ))^n <
      |translateForm n (n-k) θ H (blockOffset H b) u|)
    {u v : Fin (n-k) → Fin H} (hI : cellIdeal hn e b u = cellIdeal hn e b v)
    (he : (fun i => cut hr (u i)) = fun i => cut hr (v i)) : u = v := by
  let p := fun x : Fin (n-k) → Fin H => joinBlocks (n-k) M H (b,x)
  let A := (univ.filter (fun x : Fin (n-k) → Fin H =>
    (fun i => cut hr (x i)) = fun i => cut hr (u i))).image p
  have hu : p u ∈ A := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have hv : p v ∈ A := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,he.symm⟩)
  have hdiam : ∀ a ∈ A, ∀ a' ∈ A, ∀ i, |((a' i).val:ℤ) - ((a i).val:ℤ)| ≤ ((H/r:ℕ):ℤ) := by
    intro a ha a' ha' i
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha'
    have hf := congrFun ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm) i
    have hw := cut_width hr (y i) (x i) hf
    have h₁ : (((p x i).val+1:ℕ):ℤ) = _ := joinBlocks_coeff b x i
    have h₂ : (((p y i).val+1:ℕ):ℤ) = _ := joinBlocks_coeff b y i
    rw [abs_le] at hw ⊢
    omega
  have hs : ∀ a ∈ A, (n.factorial:ℤ) * (max 1 |(θ:ℤ)| * ((H/r:ℕ):ℤ))^n <
      |Algebra.norm ℤ (integralGenerator hn e a)| := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    dsimp only [p]
    rw [cell_generator_norm]
    exact hsize x
  have hp := maximal_ideal_injOn hn e A _ (Nat.cast_nonneg _) hdiam hs hu hv hI
  exact congrArg Prod.snd ((joinBlocks (n-k) M H).injective hp)

theorem cellIdeal_fiber_bound (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (k : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ C : ℕ, 0 < C ∧ ∀ M H : ℕ, 1 ≤ H → ∀ b : Fin (n-k) → Fin M,
      (∀ u : Fin (n-k) → Fin H, c * (H:ℝ)^n ≤
        |((translateForm n (n-k) θ H (blockOffset H b) u : ℤ) : ℝ)|) →
      ∀ I : Ideal (𝓞 K), (univ.filter (fun u : Fin (n-k) → Fin H => cellIdeal hn e b u = I)).card ≤ C := by
  classical
  obtain ⟨r,hr,hsize⟩ := choose_cuts hn θ c hc
  refine ⟨r^(n-k),pow_pos hr _,fun M H hH b hbox I => ?_⟩
  have hs (u : Fin (n-k) → Fin H) :
      (n.factorial:ℤ) * (max 1 |(θ:ℤ)| * ((H/r:ℕ):ℤ))^n < |translateForm n (n-k) θ H (blockOffset H b) u| := by
    apply (Int.cast_lt (R:=ℝ)).mp
    push_cast
    exact (hsize H hH).trans_le (hbox u)
  calc
    _ ≤ (univ : Finset (Fin (n-k) → Fin r)).card := by
      apply card_le_card_of_injOn (fun u i => cut hr (u i)) (fun _ _ => mem_univ _)
      intro u hu v hv he
      exact cell_injective hn e b hr hs ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) he
    _ = _ := by simp

end MaynardCell

namespace MaynardCell

open NumberField Finset Filter MaynardComparison MaynardLocalization MaynardStatement
open MaynardRoughNorm MaynardMacroPartition MaynardSquarefree MaynardTranslatedUpper
open MaynardPureNorm MaynardMaximal MaynardFrozenSeries

open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {n k θ M : ℕ}

def inBand (θ : ℕ) (b : Fin (n-k) → Fin M) (a c : ℝ) : Prop :=
  ∀ H : ℕ, 0 < H → ∀ u : Fin (n-k) → Fin H,
    a * (H:ℝ)^n < (translateForm n (n-k) θ H (blockOffset H b) u : ℝ) ∧
    (translateForm n (n-k) θ H (blockOffset H b) u : ℝ) ≤ c * (H:ℝ)^n

theorem cellIdeal_mem (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    {b : Fin (n-k) → Fin M} {a c : ℝ} (ha : 0<a) (hac : a<c)
    (hband : inBand (n:=n) (k:=k) θ b a c) {H : ℕ} (hH : 0 < H) (u : Fin (n-k) → Fin H) :
    cellIdeal hn e b u ∈ window K n a c H := by
  obtain ⟨hl,hu⟩ := hband H hH u
  have hpos := (mul_pos ha (pow_pos (Nat.cast_pos.mpr hH) n)).trans hl
  rw [mem_window K n ha.le (ha.trans hac).le, cellIdeal_norm, Nat.cast_natAbs, Int.cast_abs,
    abs_of_pos hpos]
  exact ⟨hl,hu⟩

noncomputable def roughCount (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (c : ℝ) (H : ℕ) : ℕ :=
  (univ.filter (fun u : Fin (n-k) → Fin H => rough (cutoff n c H) (cellIdeal hn e b u))).card

private theorem compare_images {α : Type*} [Fintype α] (F : α → Ideal (𝓞 K)) {C U Y : ℕ}
    (hc : ∀ I, (univ.filter fun u => F u = I).card ≤ C)
    (hY : Y < (U+1)^2)
    (h : ∀ u, F u ≠ ⊥ ∧ F u ≠ ⊤ ∧ U < (F u).absNorm ∧ (F u).absNorm ≤ Y) :
    let P := univ.filter fun u => (F u).absNorm.Prime
    let R := univ.filter fun u => rough U (F u)
    P.card ≤ R.card ∧ R.card ≤ P.card + C * (Module.finrank ℚ K * Y.sqrt) := by
  classical
  intro P R
  have hiff (u : α) : rough U (F u) ↔ (F u).IsPrime :=
    rough_iff_prime hY (h u).1 (h u).2.1 (h u).2.2.1 (h u).2.2.2
  have hs : P ⊆ R := by
    intro u hu
    have hp := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ _,(hiff u).mpr
      (Ideal.isPrime_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr hp))⟩
  let S := (R \ P).image F
  have hS : S.card ≤ Module.finrank ℚ K * Y.sqrt := by
    apply nonlinear_prime_ideals_card_le K
    intro I hI
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hI
    obtain ⟨hr,hp⟩ := mem_sdiff.mp hu
    exact ⟨(h u).1,(hiff u).mp (mem_filter.mp hr).2,(h u).2.2.2,
      fun hpr => hp (mem_filter.mpr ⟨mem_univ _,hpr⟩)⟩
  let A := fun I => univ.filter fun u => F u = I
  have hd : R \ P ⊆ S.biUnion A := fun u hu =>
    mem_biUnion.mpr ⟨F u,mem_image_of_mem F hu,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hb : (R \ P).card ≤ C * (Module.finrank ℚ K * Y.sqrt) := by
    calc
      _ ≤ (S.biUnion A).card := card_le_card hd
      _ ≤ ∑ I ∈ S, (A I).card := card_biUnion_le
      _ ≤ ∑ _I ∈ S, C := sum_le_sum fun I _ => hc I
      _ = C*S.card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hS
  have := card_sdiff_add_card_eq_card hs
  exact ⟨card_le_card hs,by omega⟩

theorem cell_rough_error (hn : 0<n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    {b : Fin (n-k) → Fin M} {a c : ℝ} (ha : 0<a) (hac : a<c)
    (hband : inBand (n:=n) (k:=k) θ b a c) :
    ∃ D : ℕ, ∀ᶠ H : ℕ in atTop,
      cellCount n k θ M b H ≤ roughCount hn e b c H ∧
      roughCount hn e b c H ≤ cellCount n k θ M b H + D * cutoff n c H := by
  obtain ⟨C,_,hf⟩ := cellIdeal_fiber_bound hn e k a ha
  refine ⟨C * Module.finrank ℚ K, ?_⟩
  filter_upwards [window_above_cutoff K hn ha hac, eventually_gt_atTop (0:ℕ)] with H hw hH
  let g := cellIdeal hn e (k:=k) (H:=H) b
  let V := translateForm n (n-k) θ H (blockOffset H b)
  have hpos (u) : 0 < V u := by
    have hr : (0:ℝ) < V u := (mul_pos ha (pow_pos (Nat.cast_pos.mpr hH) n)).trans (hband H hH u).1
    exact_mod_cast hr
  have heq : primeValues V = univ.filter (fun u => (g u).absNorm.Prime) := by
    ext u
    simp only [primeValues,mem_filter,g,cellIdeal_norm,mem_univ,true_and]
    refine ⟨And.right,fun hp => ⟨?_,hp⟩⟩
    have h := hp.two_le
    change 2 ≤ (V u).natAbs at h
    have := hpos u
    omega
  have hpre := hf M H hH b (fun u => (hband H hH u).1.le.trans (le_abs_self _))
  have h := compare_images g hpre (Nat.lt_succ_sqrt' ⌊c*(H:ℝ)^n⌋₊)
    (fun u => hw _ (cellIdeal_mem hn e ha hac hband hH u))
  change (primeValues V).card ≤ _ ∧ _ ≤ (primeValues V).card + _
  rw [heq, Nat.mul_assoc]
  exact h

theorem cutoff_negligible (hk : 1 ≤ k) (hn : 4*k ≤ n) {c : ℝ} (hc : 0 < c) (D : ℕ) :
    Tendsto (fun H : ℕ => ((D*cutoff n c H : ℕ):ℝ) / scale (n-k) H) atTop (𝓝 0) := by
  have hr := (isLittleO_log_rpow_atTop (r:=(1:ℝ)) zero_lt_one).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  simp only [Function.comp_def, Real.rpow_one] at hr
  have hu := hr.const_mul ((D:ℝ)*Real.sqrt c)
  rw [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with H hH
    have hp : (0:ℝ) < Real.log H := Real.log_pos (by exact_mod_cast hH)
    unfold scale
    positivity
  filter_upwards [eventually_gt_atTop (1:ℕ)] with H hH
  have hHr : (1:ℝ) ≤ H := by exact_mod_cast hH.le
  have hp := Real.log_pos (show (1:ℝ) < H by exact_mod_cast hH)
  have hpow : Real.sqrt ((H:ℝ)^n) ≤ (H:ℝ)^(n-k-1) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [← pow_mul]
    exact pow_le_pow_right₀ hHr (by omega)
  have ht : (cutoff n c H:ℝ) ≤ Real.sqrt c*(H:ℝ)^(n-k-1) := by
    rw [cutoff_eq_floor_sqrt n hc.le H]
    refine (Nat.floor_le (Real.sqrt_nonneg _)).trans ?_
    rw [Real.sqrt_mul hc.le]
    exact mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
  rw [Nat.cast_mul, scale]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
    (div_nonneg (by positivity) hp.le)).trans_eq ?_
  rw [show (H:ℝ)^(n-k) = (H:ℝ)^(n-k-1) * H by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n-k)]]
  have hHp : 0 < (H:ℝ) := zero_lt_one.trans_le hHr
  field_simp

theorem normalized_rough_error (hk : 1 ≤ k) (hn : 4*k ≤ n)
    (e : RationalOrder n θ ≃ₐ[ℚ] K) {b : Fin (n-k) → Fin M} {a c : ℝ} (ha : 0<a) (hac : a<c)
    (hband : inBand (n:=n) (k:=k) θ b a c) :
    Tendsto (fun H : ℕ =>
      (roughCount (by omega) e b c H : ℝ) / scale (n-k) H - cellNormalized n k θ M b H)
      atTop (𝓝 0) := by
  obtain ⟨D,hD⟩ := cell_rough_error (by omega) e ha hac hband
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (cutoff_negligible hk hn (ha.trans hac) D)
  · filter_upwards [hD, eventually_gt_atTop (1:ℕ)] with H h hH
    have hp : 0 < Real.log H := Real.log_pos (by exact_mod_cast hH)
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr h.1) (by unfold scale; positivity))
  filter_upwards [hD, eventually_gt_atTop (1:ℕ)] with H h hH
  have hp : 0 < Real.log H := Real.log_pos (by exact_mod_cast hH)
  rw [cellNormalized, ← sub_div]
  apply div_le_div_of_nonneg_right _ (by unfold scale; positivity)
  apply sub_le_iff_le_add'.mpr
  exact_mod_cast h.2

noncomputable def multiplicity (hn : 0<n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (H : ℕ) (I : Ideal (𝓞 K)) : ℝ :=
  ((univ.filter (fun u : Fin (n-k) → Fin H => cellIdeal hn e b u = I)).card : ℝ)

noncomputable def discrepancy (hn : 0<n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (a c : ℝ) (H : ℕ) (I : Ideal (𝓞 K)) : ℝ :=
  multiplicity hn e b H I -
    singularRatio K n θ (n-k) * (H:ℝ)^(n-k) / (window K n a c H).card

theorem multiplicity_sum (hn : 0<n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    {b : Fin (n-k) → Fin M} {a c : ℝ} (ha : 0<a) (hac : a<c)
    (hband : inBand (n:=n) (k:=k) θ b a c) {H : ℕ} (hH : 0<H)
    (P : Ideal (𝓞 K) → Prop) [DecidablePred P] :
    (∑ I ∈ (window K n a c H).filter P, multiplicity hn e b H I) =
      (((univ : Finset (Fin (n-k) → Fin H)).filter (fun u => P (cellIdeal hn e b u))).card:ℝ) := by
  classical
  unfold multiplicity
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  congr 2
  ext u
  simp only [mem_filter, cellIdeal_mem hn e ha hac hband hH, true_and]

theorem discrepancy_sum (hn : 0<n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    {b : Fin (n-k) → Fin M} {a c : ℝ} (ha : 0<a) (hac : a<c)
    (hband : inBand (n:=n) (k:=k) θ b a c) {H : ℕ} (hH : 0<H) :
    (∑ I ∈ roughWindow K n a c H, discrepancy hn e b a c H I) / scale (n-k) H =
      (roughCount hn e b c H:ℝ) / scale (n-k) H - singularRatio K n θ (n-k) *
        (((roughWindow K n a c H).card:ℝ) / (window K n a c H).card * Real.log H) := by
  unfold discrepancy
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div]
  have he : (∑ I ∈ roughWindow K n a c H, multiplicity hn e b H I) = (roughCount hn e b c H:ℝ) :=
    multiplicity_sum hn e ha hac hband hH (rough (cutoff n c H))
  rw [he]
  congr 1
  have h0 : (H:ℝ) ≠ 0 := (Nat.cast_pos.mpr hH).ne'
  rw [scale, div_div_eq_mul_div]
  simp only [div_eq_mul_inv]
  field_simp

theorem cell_limit_of_sieve (hk : 1 ≤ k) (hn : 4*k ≤ n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    {b : Fin (n-k) → Fin M} {a c : ℝ} (ha : 0<a) (hac : a<c)
    (hband : inBand (n:=n) (k:=k) θ b a c)
    (hcompare : Tendsto (fun H : ℕ =>
        (∑ I ∈ roughWindow K n a c H, discrepancy (by omega) e b a c H I) / scale (n-k) H)
        atTop (𝓝 0)) :
    Tendsto (cellNormalized n k θ M b) atTop
      (𝓝 (singularRatio K n θ (n-k) / dedekindZeta_residue K / (n:ℝ))) := by
  have hw := (rough_fraction_limit K (by omega : 1 ≤ n) ha hac).const_mul (singularRatio K n θ (n-k))
  have herr := normalized_rough_error hk hn e ha hac hband
  have h := (hcompare.add hw).sub herr
  rw [zero_add, sub_zero, show singularRatio K n θ (n-k) * (1 / ((n:ℝ) * dedekindZeta_residue K)) =
    singularRatio K n θ (n-k) / dedekindZeta_residue K / (n:ℝ) by
      simp only [div_eq_mul_inv, mul_inv]; ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with H hH
  rw [discrepancy_sum _ e ha hac hband hH]
  ring

end MaynardCell

namespace MaynardCell

open NumberField Filter Finset MaynardHarman MaynardComparison MaynardRoughNorm
open MaynardStatement MaynardLocalization MaynardPureNorm MaynardMaximal
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {n k θ M : ℕ} {a c ε : ℝ}

noncomputable def terminal (n k : ℕ) (ε : ℝ) : ℝ :=
  max (lowerCut n k ε) (upperCut n ε)

private theorem terminal_lt (hk : 1 ≤ k) (hn : 4*k ≤ n) (hε : buffer n ε) :
    terminal n k ε < (n:ℝ)-1/4 := by
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hnr : (4:ℝ)*k ≤ n := by exact_mod_cast hn
  unfold terminal lowerCut upperCut
  exact max_lt (by linarith [hε.1]) (by nlinarith [hε.1,hε.2])

private theorem log_window_limit (n : ℕ) {a : ℝ} (ha : 0<a) :
    Tendsto (fun H : ℕ => Real.log (a*(H:ℝ)^n) / Real.log H) atTop (𝓝 (n:ℝ)) := by
  have h := ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop
    (Real.log a)).add_const (n:ℝ)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with H hH
  have hHr : 1 < (H:ℝ) := by exact_mod_cast hH
  have hlog := Real.log_pos hHr
  rw [Real.log_mul ha.ne' (pow_pos (zero_lt_one.trans hHr) n).ne',Real.log_pow,add_div,
    mul_div_cancel_right₀ _ hlog.ne']
  rfl

theorem exponents_in_window (K : Type) [Field K] [NumberField K]
    (n : ℕ) (ha : 0<a) (hac : a<c) {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ H : ℕ in atTop, ∀ I ∈ window K n a c H,
      (n:ℝ)-δ < exponent H I.absNorm ∧ exponent H I.absNorm < (n:ℝ)+δ := by
  filter_upwards [eventually_gt_atTop (1:ℕ),
    (log_window_limit n ha).eventually_const_lt (sub_lt_self _ hδ),
    (log_window_limit n (ha.trans hac)).eventually_lt_const (lt_add_of_pos_right _ hδ)] with H hH hl hu
  intro I hi
  obtain ⟨hlo,hhi⟩ := (mem_window K n ha.le (ha.trans hac).le H I).mp hi
  have hlog := (Real.log_pos (show (1:ℝ) < H by exact_mod_cast hH)).le
  have hpos : 0 < a*(H:ℝ)^n := by positivity
  exact ⟨hl.trans_le (div_le_div_of_nonneg_right (Real.log_le_log hpos hlo.le) hlog),
    (div_le_div_of_nonneg_right (Real.log_le_log (hpos.trans hlo) hhi) hlog).trans_lt hu⟩

theorem terminal_sift_eq (K : Type) [Field K] [NumberField K]
    (hk : 1 ≤ k) (hn : 4*k ≤ n) (hε : buffer n ε) (ha : 0<a) (hac : a<c) :
    ∀ᶠ H : ℕ in atTop, sift (window K n a c H) idealNormFactors (exponent H) (terminal n k ε) =
      roughWindow K n a c H := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hc := ha.trans hac
  have he : (n:ℝ) < 2*upperCut n ε := by
    unfold upperCut
    nlinarith [mul_pos hn0 hε.1]
  filter_upwards [eventually_gt_atTop (1:ℕ), window_above_cutoff K (by omega : 1 ≤ n) ha hac,
    exponents_in_window K n ha hac (by norm_num : (0:ℝ)<1/4),
    (log_window_limit n hc).eventually_lt_const he] with H hH hw hx hu
  have hlog : 0 < Real.log H := Real.log_pos (by exact_mod_cast hH)
  ext I
  simp only [sift, roughWindow, mem_filter]
  refine and_congr_right fun hi => ?_
  obtain ⟨hnz,hunit,hl,hy⟩ := hw I hi
  constructor
  · intro h P _ hPI
    have hp : P ≠ ⊥ := ne_zero_of_dvd_ne_zero hnz hPI
    rename_i hprime
    have hmem := (mem_idealNormFactors hnz).mpr ⟨P,hp,hprime,hPI,rfl⟩
    have hgt := (le_max_right (lowerCut n k ε) (upperCut n ε)).trans_lt (h _ hmem)
    by_contra! hsmall
    have hh : P.absNorm^2 ≤ ⌊c*(H:ℝ)^n⌋₊ := Nat.le_sqrt'.mp hsmall
    have hsq : (P.absNorm:ℝ)^2 ≤ c*(H:ℝ)^n := by
      exact_mod_cast (Nat.le_floor_iff (by positivity : 0 ≤ c*(H:ℝ)^n)).mp hh
    have hP : 0 < (P.absNorm:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hp))
    have h₂ := (div_le_div_of_nonneg_right (Real.log_le_log (pow_pos hP 2) hsq) hlog.le).trans_lt hu
    rw [Real.log_pow, Nat.cast_ofNat, mul_div_assoc] at h₂
    unfold exponent at hgt
    linarith
  · intro hr d hd
    have hI := (rough_iff_prime (Nat.lt_succ_sqrt' _) hnz hunit hl hy).mp hr
    obtain ⟨P,hp,hprime,hdiv,rfl⟩ := (mem_idealNormFactors hnz).mp hd
    have hP := Ideal.prime_of_isPrime hp hprime
    have hQ := Ideal.prime_of_isPrime hnz hI
    have heq := associated_iff_eq.mp (hP.irreducible.associated_of_dvd hQ.irreducible hdiv)
    rw [heq]
    exact (terminal_lt hk hn hε).trans (hx I hi).1

noncomputable def lowSum (A : Finset (Ideal (𝓞 K))) (n k : ℕ) (ε X : ℝ) (v : Ideal (𝓞 K) → ℝ) :=
  siftMass A idealNormFactors (exponent X) (lowerCut n k ε) v

noncomputable def bandSum (A : Finset (Ideal (𝓞 K))) (X u v : ℝ) (w : Ideal (𝓞 K) → ℝ) :=
  sump A idealNormFactors (exponent X) u v w

theorem window_buchstab (K : Type) [Field K] [NumberField K]
    (hk : 1 ≤ k) (hn : 4*k ≤ n) (hε : buffer n ε) (ha : 0<a) (hac : a<c) :
    ∀ᶠ H : ℕ in atTop, ∀ v : Ideal (𝓞 K) → ℝ,
      (∑ I ∈ roughWindow K n a c H, v I) = lowSum (window K n a c H) n k ε H v -
        bandSum (window K n a c H) H (lowerCut n k ε) (terminal n k ε) v := by
  filter_upwards [terminal_sift_eq K hk hn hε ha hac, eventually_gt_atTop (1:ℕ)] with H hs hH
  intro v
  rw [← hs]
  exact eq_sub_of_add_eq (buchstab (window K n a c H) idealNormFactors (exponent H)
    (exponent_monotone (by exact_mod_cast hH)) (le_max_left ..) v)

theorem critical_window_bound (K : Type) [Field K] [NumberField K]
    (hk : 1 ≤ k) (hε : buffer (4*k) ε) (ha : 0<a) (hac : a<c) :
    ∀ᶠ H : ℕ in atTop, ∀ v : Ideal (𝓞 K) → ℝ,
      let A := window K (4*k) a c H
      |∑ I ∈ roughWindow K (4*k) a c H, v I| ≤
         |lowSum A (4*k) k ε H v| + |bandSum A H ((k:ℝ)+ε) (2*k-ε) v| +
         bandSum A H (lowerCut (4*k) k ε) ((k:ℝ)+ε) (fun I => |v I|) +
         bandSum A H (2*k-ε) (upperCut (4*k) ε) (fun I => |v I|) := by
  filter_upwards [terminal_sift_eq K hk (le_refl (4*k)) hε ha hac,
    eventually_gt_atTop (1:ℕ)] with H hs hH
  intro v A
  obtain ⟨h₁,h₂,h₃,_,_⟩ := critical_edges hk hε
  have hh : terminal (4*k) k ε = upperCut (4*k) ε := max_eq_right (h₁.trans (h₂.trans h₃))
  rw [← hs, hh]
  exact critical_comparison_bound A idealNormFactors (exponent H)
    (exponent_monotone (by exact_mod_cast hH)) hk hε v

end MaynardCell
