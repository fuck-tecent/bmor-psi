import Mathlib
import Conjectures.Goldbach.BealFourBox.B000
import Conjectures.Goldbach.BealFourBox.Y000
import Conjectures.Goldbach.BealFourBox.Y003

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Cyclic.BridgeBounds
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic.Bridge
open Spectral Weighted NumberField OAI.NumberTheory.Transcendence.Arith
open Filter Topology Real
open scoped ComplexConjugate Matrix BigOperators
variable {K : Type} [Field K] [NumberField K]
private def lp (v : FinPlace K) := log v.resPrime.val
private lemma lp_pos (v : FinPlace K) : 0 < lp v :=
  log_pos (by exact_mod_cast v.resPrime.property.one_lt)
private lemma total_primes (K : Type) [Field K] [NumberField K]
    {g : Nat.Primes → ℝ} (hg : g.HasFiniteSupport) :
    Weighted.Total (fun v : FinPlace K ↦ g v.resPrime * lp v) (primeSum g) :=
  total_resPrime K (hg.mul_left (fun p ↦ log p.val))
private lemma total_vd (K : Type) [Field K] [NumberField K] (s : Shape) :
    Weighted.Total (fun v : FinPlace K ↦ s.vd v.resPrime.val * lp v) s.delta := by
  let p : Nat.Primes := ⟨s.n, s.n_prime⟩
  have he (q : Nat.Primes) (h : q ≠ p) : s.vd q.val = 0 := by
    have h' : q.val ≠ s.n := fun he ↦ h (Subtype.ext he)
    cases s <;> simp [Shape.vd, Shape.wild, h']
  have hf : Function.HasFiniteSupport (fun q : Nat.Primes ↦ s.vd q.val) :=
    (Set.finite_singleton p).subset (fun q h ↦ not_not.mp (fun hn ↦ h (he q hn)))
  have h := total_primes K hf
  rw [primeSum, finsum_eq_single _ p (fun q h ↦ by rw [he q h, zero_mul])] at h
  have hv : s.vd p.val * log p.val = s.delta := by
    change s.vd s.n * log s.n = s.delta
    cases s
    · norm_num [Shape.vd, Shape.wild, Shape.n, Shape.delta, Shape.e]
    · norm_num [Shape.vd, Shape.wild, Shape.n, Shape.delta, Shape.e]
      rw [log_sqrt (by norm_num)]
      ring
  rwa [hv] at h
private lemma delta_le_one (s : Shape) : s.delta ≤ 1 := by
  rw [s.delta_eq]
  refine (log_le_log s.D_pos (show _ ≤ 2 from ?_)).trans (by linarith [log_two_lt_d9])
  nlinarith [s.D_sq, sq_nonneg (s.e:ℝ)]
private def content (s : Shape) (a b : K) (v : FinPlace K) : ℝ :=
  s.padMin (v.embedding a) (v.embedding b)
private def corr (s : Shape) (w z : K) (v : FinPlace K) : ℝ :=
  s.corr (v.embedding w) (v.embedding z)
variable {s : Shape} {w z a b : K}
private lemma corr_eq (s : Shape) (w z : K) (v : FinPlace K) :
    corr s w z v = log (max 1 (v.abv z)) + delta v (s.row w z) := by
  rw [corr, Shape.corr, ← s.map_row, ← s.map_row]
  simp [delta, sub_eq_add_neg]
private lemma content_eq (hb : b ≠ 0) (hz : z ≠ 0) (ha : z^s.n * b = a) (v : FinPlace K) :
    content s a b v * lp v =
      -(2 / s.n * log (v.abv b)) - 2 * log (max 1 (v.abv z)) := by
  have hn : 0 < (s.n:ℝ) := by exact_mod_cast s.n_pos
  have hp : 0 < log (v.resPrime.val:ℝ) := lp_pos v
  rw [← ha, content, Shape.padMin, padVal, padVal, lp, v.norm_embedding, v.norm_embedding,
    map_mul, map_pow, log_mul (pow_ne_zero _ (v.abv.pos hz).ne') (v.abv.pos hb).ne', log_pow]
  rcases le_total 1 (v.abv z) with h | h
  · rw [max_eq_right h, min_eq_left, mul_assoc, div_mul_cancel₀ _ hp.ne']
    · field_simp; ring
    · gcongr; exact le_add_of_nonneg_left (mul_nonneg hn.le (log_nonneg h))
  · rw [max_eq_left h, log_one, min_eq_right, mul_assoc, div_mul_cancel₀ _ hp.ne']
    · ring
    · gcongr
      exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hn.le
        (log_nonpos (v.abv.nonneg _) h))
omit [NumberField K] in
private lemma arch_eq (hw : s.Root w) (hb : b ≠ 0) (ha : z^s.n * b = a)
    (σ : K →+* ℂ) :
    log (size s σ (s.row w z)) + 2 / s.n * log ‖σ b‖ =
      s.delta + log (‖σ a‖ ^ ((2:ℝ)/s.n) + ‖σ b‖ ^ ((2:ℝ)/s.n)) := by
  have hn : 0 < (s.n:ℝ) := by exact_mod_cast s.n_pos
  have hp : 0 < ‖σ b‖ := by simp [hb]
  have he : ‖σ a‖ ^ ((2:ℝ)/s.n) = ‖σ z‖^2 * ‖σ b‖ ^ ((2:ℝ)/s.n) := by
    rw [← ha, map_mul, map_pow, norm_mul, norm_pow, mul_rpow (by positivity) hp.le,
      ← rpow_natCast_mul (norm_nonneg _), mul_div_cancel₀ _ hn.ne', rpow_two]
  simp only [size, Shape.map_row]
  rw [s.Q_row (hw.map σ), he,
    show ‖σ z‖^2 * ‖σ b‖ ^ ((2:ℝ)/s.n) + ‖σ b‖ ^ ((2:ℝ)/s.n) =
      (1 + ‖σ z‖^2) * ‖σ b‖ ^ ((2:ℝ)/s.n) by ring,
    log_mul s.D_pos.ne' (by positivity), log_mul (by positivity) (by positivity),
    log_rpow hp, s.delta_eq]
  ring
private lemma total_correction (hw : s.Root w) (hb : b ≠ 0) (hz : z ≠ 0)
    (ha : z^s.n * b = a)
    {A : ℝ} (hA : ∀ σ : K →+* ℂ,
      log (‖σ a‖ ^ ((2:ℝ)/s.n) + ‖σ b‖ ^ ((2:ℝ)/s.n)) ≤ A) :
    ∃ C, Weighted.Total (fun v ↦ content s a b v * lp v + 2 * corr s w z v) C ∧
      ht s (s.row w z) ≤ A + s.delta - C := by
  have hd := (total_wsum (finite_delta (s.row w z))).mul 2
  refine ⟨_, (hd.sub ((total_log b).mul (2 / s.n))).congr ?_, ?_⟩
  · intro v
    rw [content_eq hb hz ha, corr_eq]
    ring
  · have he : (𝔼 σ : K →+* ℂ, (log (size s σ (s.row w z)) + 2 / s.n * log ‖σ b‖)) ≤
        s.delta + A :=
      Finset.expect_le Finset.univ_nonempty fun σ _ ↦ by rw [arch_eq hw hb ha]; gcongr; apply hA
    rw [Finset.expect_add_distrib, ← Finset.mul_expect] at he
    unfold ht
    linear_combination he
private def payment (s : Shape) (a b : K) (d : FinPlace K → ℝ) (v : FinPlace K) : ℝ :=
  (d v + content s a b v) * lp v
private lemma eventually_norm (x : K) (hx : x ≠ 0) :
    ∀ᶠ v : FinPlace K in cofinite, ‖v.embedding x‖ = 1 := by
  simpa using Place.eventually_iff_fin.mp (Place.eventually_one hx)
private lemma choose_flags (hlb : LocalBridge) {q : ℝ} (hq : 1 < q)
    (hw : s.Root w) (hz : z^s.n = a/b) (hr : a/b ≠ 0 ∧ a/b ≠ 1 ∧ a/b ≠ -1)
    {d : FinPlace K → ℝ}
    (hd : ∀ v : FinPlace K, s.Local v.resPrime q (v.embedding a / v.embedding b) (d v)) :
    (∀ v, corr s w z v ≤ s.vd v.resPrime.val * lp v) ∧
    (∀ᶠ v in cofinite, payment s a b d v ≤ 0) ∧
    ((∀ᶠ v in cofinite, payment s a b d v = 0) →
      ∃ F, Admissible s q hq (s.row w z) F (fun v ↦ d v * lp v - 2 * corr s w z v)) := by
  have hh (v : FinPlace K) :=
    hlb s v.resPrime q hq (v.embedding w) (v.embedding z) (v.embedding (a/b)) (d v)
      (hw.map _) (by rw [← map_pow, hz]) ((map_ne_zero _).mpr hr.1)
      (by rw [← map_one v.embedding]; exact v.embedding.injective.ne hr.2.1)
      (by simpa using v.embedding.injective.ne hr.2.2)
      (by rw [map_div₀]; exact hd v)
  refine ⟨fun v ↦ (hh v).1, ?_⟩
  choose F hfits hc hn he using fun v ↦ (hh v).2
  have hf : ∀ᶠ v in cofinite, payment s a b d v ≤ 0 ∧
      (payment s a b d v = 0 → (F v).Null) := by
    obtain ⟨ha, hb⟩ := div_ne_zero_iff.mp hr.1
    have hp : ∀ᶠ v : FinPlace K in cofinite, v.resPrime.val ≠ s.n := by
      simpa [eventually_cofinite] using FinPlace.finite_resPrime K s.n
    filter_upwards [hp, eventually_norm a ha, eventually_norm b hb,
      eventually_norm (a/b - 1) (sub_ne_zero.mpr hr.2.1),
      eventually_norm (a/b + 1) (by simpa only [← sub_neg_eq_add, ne_eq, sub_eq_zero]
        using hr.2.2)] with v hv hva hvb h₁ h₂
    rw [map_sub, map_one] at h₁
    rw [map_add, map_one] at h₂
    have hx : content s a b v = 0 := by
      rw [content, Shape.padMin, padVal, padVal, hva, hvb]
      simp
    rw [payment, hx, add_zero]
    obtain ⟨hd', hn'⟩ := he v hv h₁ h₂
    exact ⟨mul_nonpos_of_nonpos_of_nonneg hd' (lp_pos v).le, fun he ↦
      hn' ((mul_eq_zero.mp he).resolve_right (lp_pos v).ne')⟩
  refine ⟨hf.mono (fun v hv ↦ hv.1), fun hp ↦ ⟨F, ?_, ?_, hc, ?_⟩⟩
  · intro v
    rw [Flag.fits_iff]
    simpa only [s.map_row v.embedding] using hfits v
  · intro v hv he
    apply hn v hv
    simpa only [Flag.map_cross, s.map_row v.embedding, map_zero] using congrArg v.embedding he
  · filter_upwards [hf, hp] with v hv he
    exact hv.2 he
private def JetBounds (f : FinPlace K → ℝ) (B : ℝ) : Prop :=
  (∀ᶠ v in cofinite, f v ≤ 0) ∧ (∀ G, Weighted.Total f G → G ≤ B)
private lemma single_bound [IsGalois ℚ K] [IsTotallyComplex K]
    (hsi : SpectralInequality) (hlb : LocalBridge) {q : ℝ} (hq : 1 < q)
    (hw : s.Root w) (hz : z^s.n = a/b) (hr : a/b ≠ 0 ∧ a/b ≠ 1 ∧ a/b ≠ -1)
    {L : ℝ} (hf : Framed s (s.row w z) L)
    {A : ℝ} (hA : ∀ σ : K →+* ℂ,
      log (‖σ a‖ ^ ((2:ℝ)/s.n) + ‖σ b‖ ^ ((2:ℝ)/s.n)) ≤ A)
    {d : FinPlace K → ℝ} {cap : Nat.Primes → ℝ}
    (hd : ∀ v : FinPlace K, s.Local v.resPrime q (v.embedding a / v.embedding b) (d v) ∧
      content s a b v ≤ cap v.resPrime)
    (hc : cap.HasFiniteSupport) (hcap : 9 + primeSum cap ≤ A) :
    JetBounds (payment s a b d) (A + s.delta + max 0 (log L + budget q)) := by
  obtain ⟨hd', hn, he⟩ := choose_flags hlb hq hw hz hr (fun v ↦ (hd v).1)
  refine ⟨hn, fun G hG ↦ ?_⟩
  obtain ⟨F, hF⟩ := he hG.eventually
  have hb := (div_ne_zero_iff.mp hr.1).2
  have hz' : z ≠ 0 := fun h ↦ hr.1 (by rw [← hz, h, zero_pow s.n_pos.ne'])
  obtain ⟨C, hC, hht⟩ := total_correction hw hb hz' ((eq_div_iff hb).mp hz) hA
  have hcle : C ≤ primeSum cap + 2 * s.delta := hC.le
    ((total_primes K hc).add ((total_vd K s).mul 2)) fun v ↦ add_le_add (mul_le_mul_of_nonneg_right (hd v).2 (lp_pos v).le)
        (mul_le_mul_of_nonneg_left (hd' v) (by norm_num))
  have hH : 8 ≤ A + s.delta - C := by linarith only [hcle, hcap, delta_le_one s]
  have h := hF.bound hsi hf hH hht ((hG.sub hC).congr (fun v ↦ by unfold payment; ring))
  linear_combination h
variable {ι : Type} [Fintype ι] [Nonempty ι]
private lemma combine {f : ι → FinPlace K → ℝ} {g : FinPlace K → ℝ} {G B : ℝ}
    (hu : ∀ i, JetBounds (f i) B) (hg : Weighted.Total g G)
    (h : ∀ v, Fintype.card ι * g v ≤ ∑ i, f i v) :
    G ≤ B := by
  have he (i) : ∀ᶠ v in cofinite, f i v = 0 := by
    filter_upwards [hg.eventually, eventually_all.mpr (fun j ↦ (hu j).1)] with v hv hn
    have hpos := h v
    rw [hv, mul_zero] at hpos
    have hs : ∑ j, f j v = 0 :=
      le_antisymm (Finset.sum_nonpos (fun j _ ↦ hn j)) hpos
    exact (Finset.sum_eq_zero_iff_of_nonpos (fun j _ ↦ hn j)).mp hs i (Finset.mem_univ i)
  have ht (i) := total_wsum' (he i)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card ι:ℝ))
  refine ((hg.mul _).le (Weighted.Total.sum (fun i _ ↦ ht i)) h).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ (hu i).2 _ (ht i))
theorem field_bound [IsGalois ℚ K] [IsTotallyComplex K]
    (hsi : SpectralInequality) (hlb : LocalBridge) {q A L : ℝ} (hq : 1 < q)
    (a b z : ι → K)
    (hw : s.Root w) (hz : ∀ i, z i ^ s.n = a i / b i)
    (hr : ∀ i, a i / b i ≠ 0 ∧ a i / b i ≠ 1 ∧ a i / b i ≠ -1)
    (hf : ∀ i, Framed s (s.row w (z i)) L)
    {g cap : Nat.Primes → ℝ} (hg : g.HasFiniteSupport) (hc : cap.HasFiniteSupport)
    (hA : ∀ i (σ : K →+* ℂ),
      log (‖σ (a i)‖ ^ ((2:ℝ)/s.n) + ‖σ (b i)‖ ^ ((2:ℝ)/s.n)) ≤ A)
    (hl : ∀ (p : Nat.Primes) (σ : K →+* PadicAlgCl p.val),
      ∃ d : ι → ℝ,
        (∀ i, s.Local p q (σ (a i) / σ (b i)) (d i) ∧
          s.padMin (σ (a i)) (σ (b i)) ≤ cap p) ∧
        Fintype.card ι * g p ≤
          ∑ i, (d i + s.padMin (σ (a i)) (σ (b i))))
    (hcap : 9 + primeSum cap ≤ A) :
    primeSum g ≤ A + s.delta + max 0 (log L + budget q) := by
  choose d hd hd' using fun v : FinPlace K ↦ hl v.resPrime v.embedding
  apply combine (fun i ↦ single_bound hsi hlb hq hw (hz i) (hr i) (hf i) (hA i)
    (d := fun v ↦ d v i) (fun v ↦ hd v i) hc hcap) (total_primes K hg)
  intro v
  simp only [payment, ← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hd' v) (lp_pos v).le
end OAI.NumberTheory.Beal.Cyclic.Bridge
end
end
end

-- OAI.NumberTheory.Beal.Cyclic.BridgeCyclicFrame
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic.Bridge
open Spectral Weighted NumberField OAI.NumberTheory.Transcendence.Arith
open Filter Topology Real
open scoped ComplexConjugate Matrix BigOperators
variable {K : Type} [Field K] [NumberField K]
private lemma sum_perm {α : Type*} (Z : Finset α) (f : α → ℂ) (g : α → α)
    (hin : ∀ x ∈ Z, g x ∈ Z) (hi : Function.Injective g) :
    ∑ x ∈ Z, f (g x) = ∑ x ∈ Z, f x := by
  classical
  rw [← Finset.sum_image hi.injOn, Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr hin) (Finset.card_image_of_injective _ hi).ge]
private structure Orbit (s : Shape) (w : K) (Z : Finset K) : Prop where
  root : s.Root w
  regular : ∀ z ∈ Z, z ≠ 0 ∧ z ≠ 1
  rotate : ∀ η : K, η ^ s.n = 1 → ∀ z ∈ Z, η * z ∈ Z
  galois : ∀ τ : Gal(K/ℚ), ∀ z ∈ Z,
    (τ w = w → τ z ∈ Z) ∧ (τ w ≠ w → (τ z)⁻¹ ∈ Z)
namespace Orbit
variable {s : Shape} {w : K} {Z : Finset K}
private lemma exists_rotation (hw : s.Root w) : ∃ η : K, η ^ s.n = 1 ∧ η ≠ 1 := by
  cases s with
  | square => exact ⟨-1, by norm_num [Shape.n], by norm_num⟩
  | hex =>
    simp only [Shape.Root, Shape.e, Nat.cast_one, one_mul] at hw
    refine ⟨w, ?_, ?_⟩
    · rw [Shape.n]; linear_combination (w - 1) * hw
    · rintro rfl; norm_num at hw
private def k (z : ℂ) : ℂ := (1 + (‖z‖:ℂ)^2)⁻¹
private lemma sum_rotate (h : Orbit s w Z) (σ : K →+* ℂ) :
    ∑ z ∈ Z, σ z * k (σ z) = 0 := by
  obtain ⟨η, heta, hne⟩ := exists_rotation h.root
  have hn : ‖σ η‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one s.n_pos.ne').mp
    rw [one_pow, ← norm_pow, ← map_pow, heta, map_one, norm_one]
  have hn' : η ≠ 0 := by rintro rfl; simp at hn
  have he := sum_perm Z (fun z ↦ σ z * k (σ z)) (fun z ↦ η * z)
    (h.rotate _ heta) (fun _ _ h ↦ mul_left_cancel₀ hn' h)
  simp only [k, map_mul, norm_mul, hn, one_mul, mul_assoc, ← Finset.mul_sum] at he
  by_contra hc
  apply hne
  apply σ.injective
  apply mul_right_cancel₀ hc
  rw [map_one, one_mul]
  exact he
private lemma k_id (z : ℂ) : k z + (‖z‖:ℂ)^2 * k z = 1 := by
  have hn : 1 + (‖z‖:ℂ)^2 ≠ 0 := by exact_mod_cast (by positivity : (1 + ‖z‖^2) ≠ 0)
  unfold k; field_simp
private lemma k_inv {z : ℂ} (hz : z ≠ 0) :
    k (conj z)⁻¹ = (‖z‖:ℂ)^2 * k z := by
  simp only [k, norm_inv, Complex.norm_conj, Complex.ofReal_inv, inv_pow]
  rw [← one_div ((‖z‖:ℂ)^2), one_add_div (by simp [hz]), inv_div, add_comm, div_eq_mul_inv]
private lemma sum_diag [IsGalois ℚ K] (h : Orbit s w Z) (σ : K →+* ℂ) :
    (∑ z ∈ Z, k (σ z)) = (Z.card:ℂ) / 2 ∧
    (∑ z ∈ Z, (‖σ z‖:ℂ)^2 * k (σ z)) = (Z.card:ℂ) / 2 := by
  obtain ⟨τ, hτ⟩ : ∃ τ : Gal(K/ℚ), ∀ x, σ (τ x) = conj (σ x) := by
    obtain ⟨τ, hτ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) σ
      ((starRingEnd ℂ).comp σ) (Subsingleton.elim ..)
    exact ⟨τ.symm, RingHom.congr_fun hτ⟩
  have hn : τ w ≠ w := fun he ↦ (h.root.map σ).conj_ne (by rw [← hτ, he])
  have he : (∑ z ∈ Z, (‖σ z‖:ℂ)^2 * k (σ z)) = ∑ z ∈ Z, k (σ z) := by
    refine Eq.trans ?_ (sum_perm Z (fun z ↦ k (σ z)) (fun z ↦ (τ z)⁻¹)
      (fun z hz ↦ (h.galois τ z hz).2 hn) (inv_injective.comp τ.injective))
    exact Finset.sum_congr rfl (fun z hz ↦ by
      rw [map_inv₀, hτ, k_inv ((map_ne_zero σ).mpr (h.regular z hz).1)])
  have he' : (∑ z ∈ Z, k (σ z)) + (∑ z ∈ Z, (‖σ z‖:ℂ)^2 * k (σ z)) = (Z.card:ℂ) := by
    rw [← Finset.sum_add_distrib]; simp only [k_id]; simp
  rw [he] at he' ⊢
  constructor <;> linear_combination he' / 2
private def u (w : ℂ) : Fin 2 → ℂ := ![1, w]
private lemma row_eq {w : ℂ} (hw : s.Root w) (z : ℂ) (r : Fin 2) :
    s.row w z r = u w r - conj (u w r) * z := by
  fin_cases r <;> simp [u, Shape.row, hw.conj_root]
private lemma target_eq {w : ℂ} (hw : s.Root w) (r t : Fin 2) :
    s.target r t =
    (s.D:ℂ)⁻¹ * (conj (u w r) * u w t + u w r * conj (u w t)) := by
  rw [Shape.target, Matrix.smul_apply, smul_eq_mul]
  congr 1
  have hn : conj w * w = 1 := by rw [hw.conj_root, mul_comm, hw.mul]
  have hn' : w * conj w = 1 := by rw [mul_comm, hn]
  fin_cases r <;> fin_cases t <;>
    simp [u, hn, hn'] <;> try rw [hw.conj_root]
  all_goals ring
private lemma frame_eq [IsGalois ℚ K] (h : Orbit s w Z) (σ : K →+* ℂ) (r t : Fin 2) :
    (∑ z ∈ Z, conj (σ (s.row w z r)) * σ (s.row w z t) / (size s σ (s.row w z):ℂ)) =
      (Z.card:ℂ) / 2 * s.target r t := by
  let a := u (σ w) r
  let b := u (σ w) t
  have hw := h.root.map σ
  have he (z) : conj (σ (s.row w z r)) * σ (s.row w z t) / (size s σ (s.row w z):ℂ) =
      (s.D:ℂ)⁻¹ * (conj a * b * k (σ z) + a * conj b * ((‖σ z‖:ℂ)^2 * k (σ z)) -
        conj a * conj b * (σ z * k (σ z)) - a * b * (conj (σ z) * k (σ z))) := by
    simp only [size, s.map_row σ]
    rw [s.Q_row hw, row_eq hw, row_eq hw, map_sub, map_mul, starRingEnd_self_apply]
    rw [div_eq_mul_inv, Complex.ofReal_mul, mul_inv, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_pow]
    change (conj a - a * conj (σ z)) * (b - conj b * σ z) * ((s.D:ℂ)⁻¹ * k (σ z)) = _
    rw [← Complex.conj_mul']
    ring
  have hc : (∑ z ∈ Z, conj (σ z) * k (σ z)) = 0 := by
    simpa [k] using congrArg (conj) (h.sum_rotate σ)
  simp_rw [he]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    (h.sum_diag σ).1, (h.sum_diag σ).2, h.sum_rotate σ, hc, target_eq hw]
  dsimp only [a, b]
  ring
omit [NumberField K] in
private lemma slope_swap (s : Shape) (w z : K) (hz : z ≠ 0) :
    s.row (-w - s.e) z 1 / s.row (-w - s.e) z 0 =
    s.row w z⁻¹ 1 / s.row w z⁻¹ 0 := by
  have he (r : Fin 2) : s.row (-w - s.e) z r = -z * s.row w z⁻¹ r := by
    fin_cases r <;> simp [Shape.row] <;> field_simp <;> ring
  rw [he, he, mul_div_mul_left _ _ (neg_ne_zero.mpr hz)]
private lemma framed [IsGalois ℚ K] (h : Orbit s w Z) {z : K} (hz : z ∈ Z) :
    Framed s (s.row w z) ((Z.card:ℝ) / 2) := by
  have : 0 < Z.card := Finset.card_pos.mpr ⟨z, hz⟩
  refine ⟨by positivity, Z, inferInstance, (fun t ↦ s.row w t), ⟨⟨z, hz⟩, rfl⟩,
    (fun t ↦ sub_ne_zero.mpr (h.regular t t.property).2.symm), ?_, ?_⟩
  · intro τ
    have he (r : Fin 2) : τ (s.row w z r) = s.row (τ w) (τ z) r := s.map_row (τ : K →+* K) w z r
    by_cases ht : τ w = w
    · refine ⟨⟨τ z, (h.galois τ z hz).1 ht⟩, ?_⟩
      dsimp only
      rw [map_div₀, he, he, ht]
    · refine ⟨⟨(τ z)⁻¹, (h.galois τ z hz).2 ht⟩, ?_⟩
      have ht' : τ w = -w - s.e :=
        (h.root.cases (h.root.map (τ : K →+* K))).resolve_left ht
      dsimp only
      rw [map_div₀, he, he, ht', slope_swap _ _ _ ((map_ne_zero τ).mpr (h.regular z hz).1)]
  · intro σ r t
    push_cast
    rw [← h.frame_eq σ r t, ← Finset.sum_attach Z]
    rfl
end Orbit
lemma qbar_algClosure [Algebra ℚ Qbar] : IsAlgClosure ℚ Qbar := by
  convert! AlgebraicClosure.instIsAlgClosure ℚ using 1
  exact Subsingleton.elim ..
lemma qbar_alg [Algebra ℚ Qbar] : Algebra.IsAlgebraic ℚ Qbar :=
  qbar_algClosure.isAlgebraic
local instance [Algebra ℚ Qbar] : Algebra.IsAlgebraic ℚ Qbar := qbar_alg
theorem cyclic_framed [IsGalois ℚ K]
    (s : Shape) (f : K →+* Qbar) (R : Finset Qbar) (w : K)
    (hw : s.Root w)
    (hs : inverseStable (f w) R)
    (hr : ∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) :
    ∃ L ≤ (s.n:ℝ) * R.card / 2, ∀ z : K, f (z^s.n) ∈ R → Framed s (s.row w z) L := by
  classical
  let Y := R.biUnion (Polynomial.nthRootsFinset s.n ·)
  let Z := Y.preimage f f.injective.injOn
  have hz (z) : z ∈ Z ↔ f (z^s.n) ∈ R := by
    simp [Z, Y, Polynomial.mem_nthRootsFinset s.n_pos]
  have hcard : Z.card ≤ s.n * R.card := by
    apply le_trans (b := Y.card)
    · exact Finset.card_le_card_of_injOn f (fun _ e ↦ Finset.mem_preimage.mp e) f.injective.injOn
    refine Finset.card_biUnion_le.trans ?_
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro t _
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots s.n t)
  have hZ : Orbit s w Z := by
    refine ⟨hw, ?_, ?_, ?_⟩
    · intro z he
      obtain ⟨h₀, h₁, -⟩ := hr _ ((hz z).mp he)
      exact ⟨fun h ↦ h₀ (by rw [h, zero_pow s.n_pos.ne', map_zero]),
        fun h ↦ h₁ (by rw [h, one_pow, map_one])⟩
    · intro η heta z he
      rw [hz, mul_pow, heta, one_mul]
      exact (hz z).mp he
    · intro τ z he
      obtain ⟨σ, hσ⟩ := Emb.exists_comp_eq f (f.comp (τ : K →+* K))
      have hf (x) : σ (f x) = f (τ x) := RingHom.congr_fun hσ x
      have hh := hs _ ((hz z).mp he) σ
      rw [hf, f.injective.eq_iff, hf, map_pow] at hh
      rw [hz, hz, inv_pow, map_inv₀]
      exact ⟨hh.1, fun h ↦ hh.2 (f.injective.ne h)⟩
  refine ⟨_, ?_, fun z h ↦ hZ.framed ((hz z).mpr h)⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
end OAI.NumberTheory.Beal.Cyclic.Bridge
end
end
end

-- OAI.NumberTheory.Beal.Cyclic.Bridge
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic
open Bridge Spectral Real OAI.NumberTheory.Transcendence.Arith NumberField
local instance [Algebra ℚ Qbar] : Algebra.IsAlgebraic ℚ Qbar := Bridge.qbar_alg
local instance [Algebra ℚ Qbar] : IsAlgClosure ℚ Qbar := Bridge.qbar_algClosure
private lemma exists_field {S : Set Qbar} (h : S.Finite) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
      (f : K →+* Qbar), S ⊆ Set.range f := by
  have := h.to_subtype
  let K := FiniteGaloisIntermediateField.adjoin ℚ S
  have hK : NumberField K := NumberField.of_module_finite ℚ K
  refine ⟨K, inferInstance, hK, ?_, K.toIntermediateField.val.toRingHom, ?_⟩
  · exact K.isGalois
  exact fun x hx ↦ ⟨⟨x, FiniteGaloisIntermediateField.subset_adjoin ℚ S hx⟩, rfl⟩
private lemma totally_complex {K : Type} [Field K] {s : Shape} {w : K} (h : s.Root w) :
    IsTotallyComplex K := by
  constructor
  intro v
  refine ⟨v.embedding, fun hv ↦ ?_, v.mk_embedding⟩
  exact (h.map v.embedding).conj_ne (RingHom.congr_fun hv w)
theorem global_of_spectral (hsi : SpectralInequality) (hlb : LocalBridge) :
    Global Shape.Local := by
  intro s w R ι _ _ a b q A g cap hw hs hr hab hq hg hc hA hl hcap
  choose z hz using fun i ↦ IsAlgClosed.exists_pow_nat_eq (a i / b i) s.n_pos
  obtain ⟨K, _, _, _, f, hf⟩ := exists_field
    ((((Set.finite_range a).union (Set.finite_range b)).union (Set.finite_range z)).insert w)
  obtain ⟨w', rfl⟩ := hf (Set.mem_insert _ _)
  choose a' ha using fun i ↦ hf (show a i ∈ _ from .inr (.inl (.inl ⟨i, rfl⟩)))
  choose b' hb using fun i ↦ hf (show b i ∈ _ from .inr (.inl (.inr ⟨i, rfl⟩)))
  choose z' he using fun i ↦ hf (show z i ∈ _ from .inr (.inr ⟨i, rfl⟩))
  have hw' : s.Root w' := f.injective (by simpa [Shape.Root] using hw)
  have := totally_complex hw'
  have hz' (i) : z' i ^ s.n = a' i / b' i :=
    f.injective (by rw [map_pow, he, hz, map_div₀, ha, hb])
  have hm (i) : f (a' i / b' i) ∈ R := by rw [map_div₀, ha, hb]; exact hab i
  obtain ⟨L, hL, hf'⟩ := cyclic_framed s f R w' hw' hs hr
  have hframe (i) := hf' (z' i) (by rw [hz']; exact hm i)
  refine (field_bound hsi hlb hq a' b' z' hw' hz' ?_ hframe hg hc ?_ ?_ hcap).trans ?_
  · intro i
    obtain ⟨h₀, h₁, h₂⟩ := hr _ (hm i)
    exact ⟨fun h ↦ h₀ (by rw [h, map_zero]), fun h ↦ h₁ (by rw [h, map_one]),
      fun h ↦ h₂ (by rw [h, map_neg, map_one])⟩
  · intro i σ
    obtain ⟨τ, rfl⟩ := Emb.exists_comp_eq f σ
    simpa only [RingHom.comp_apply, ha, hb] using hA i τ
  · intro p σ
    obtain ⟨τ, rfl⟩ := Emb.exists_comp_eq f σ
    simpa only [RingHom.comp_apply, ha, hb] using hl p τ
  · obtain ⟨i⟩ : Nonempty ι := inferInstance
    have hp := (hframe i).1
    gcongr
end OAI.NumberTheory.Beal.Cyclic
end
end

-- OAI.NumberTheory.Beal.Cyclic.PrimeSum
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic
open Real Function
structure HasPrimeSum (f : Nat.Primes → ℝ) (x : ℝ) : Prop where
  fin : f.HasFiniteSupport
  eq : primeSum f = x
namespace HasPrimeSum
variable {f g : Nat.Primes → ℝ} {x y : ℝ}
lemma congr (h : HasPrimeSum f x) (eq : ∀ p, f p = g p) : HasPrimeSum g x :=
  funext eq ▸ h
lemma zero : HasPrimeSum (fun _ => 0) 0 :=
  ⟨hasFiniteSupport_zero, by simp [primeSum]⟩
lemma add (h : HasPrimeSum f x) (k : HasPrimeSum g y) :
    HasPrimeSum (fun p => f p + g p) (x + y) := by
  refine ⟨h.fin.add k.fin, ?_⟩
  rw [← h.eq, ← k.eq]
  simp only [primeSum, add_mul]
  exact finsum_add_distrib (h.fin.mul_left _) (k.fin.mul_left _)
lemma neg (h : HasPrimeSum f x) : HasPrimeSum (fun p => -f p) (-x) := by
  refine ⟨h.fin.neg, ?_⟩
  rw [← h.eq]
  simp only [primeSum, neg_mul, finsum_neg_distrib]
lemma sub (h : HasPrimeSum f x) (k : HasPrimeSum g y) :
    HasPrimeSum (fun p => f p - g p) (x - y) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg
lemma const_mul (r : ℝ) (h : HasPrimeSum f x) :
    HasPrimeSum (fun p => r * f p) (r * x) := by
  refine ⟨h.fin.mul_right (fun _ => r), ?_⟩
  rw [← h.eq]
  simp only [primeSum, mul_assoc, ← mul_finsum]
lemma div_const (h : HasPrimeSum f x) (r : ℝ) :
    HasPrimeSum (fun p => f p / r) (x / r) := by
  simpa only [div_eq_inv_mul] using h.const_mul r⁻¹
lemma factorization (n : ℕ) :
    HasPrimeSum (fun p => (n.factorization p.val : ℝ)) (log n) := by
  constructor
  · exact (n.factorization.hasFiniteSupport.comp (g := fun a : ℕ => (a : ℝ)) (by simp))
      |>.comp_of_injective (g := fun p : Nat.Primes => p.val) Subtype.val_injective
  · rw [log_nat_eq_sum_factorization]
    refine (finsum_subtype_eq_finsum_cond (f := fun p => (n.factorization p : ℝ) * log p)
      Nat.Prime).trans (finsum_cond_eq_sum_of_cond_iff _ ?_)
    intro p hp
    have ne : n.factorization p ≠ 0 := by intro h; simp [h] at hp
    exact iff_of_true (by by_contra h; exact ne (Nat.factorization_eq_zero_of_not_prime n h))
      (Finsupp.mem_support_iff.mpr ne)
lemma single {p : ℕ} (hp : p.Prime) (x : ℝ) :
    HasPrimeSum (fun q => if q.val = p then x else 0) (x * log p) := by
  let r : Nat.Primes := ⟨p, hp⟩
  have ne (q : Nat.Primes) (h : q ≠ r) : q.val ≠ p := fun e => h (Subtype.ext e)
  constructor
  · refine (Set.finite_singleton r).subset ?_
    intro q h
    by_contra e
    exact h (ite_eq_right (ne q (by simpa using e)))
  · rw [primeSum, finsum_eq_single _ r]
    · simp [r]
    · exact fun q h => by simp [ne q h]
lemma one {p : ℕ} (hp : p.Prime) :
    HasPrimeSum (fun q => if q.val = p then 1 else 0) (log p) := by
  simpa only [one_mul] using single hp 1
lemma two : HasPrimeSum (fun q => if q.val = 2 then 1 else 0) (log 2) := by
  simpa only [Nat.cast_ofNat] using one Nat.prime_two
lemma three : HasPrimeSum (fun q => if q.val = 3 then 1 else 0) (log 3) := by
  simpa only [Nat.cast_ofNat] using one Nat.prime_three
end HasPrimeSum
variable {p : ℕ} [hp : Fact p.Prime] {x : PadicAlgCl p} {c d : ℝ}
end OAI.NumberTheory.Beal.Cyclic
namespace OAI.NumberTheory.Beal
open Real Cyclic
variable {p : ℕ} [hp : Fact p.Prime] {x : PadicAlgCl p} {c d : ℝ}
lemma VExact.padVal (h : VExact p x c) : padVal x = c := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  rw [Cyclic.padVal, h, log_rpow (by linarith), neg_mul, neg_neg,
      mul_div_cancel_right₀ _ (log_pos hp').ne']
lemma JExact.padVal (h : JExact x c d) : padVal x = c := h.val.padVal
end OAI.NumberTheory.Beal
namespace OAI.NumberTheory.Beal.Cyclic
open Real Function
variable {p : ℕ} [hp : Fact p.Prime] {x : PadicAlgCl p} {c d : ℝ}
lemma vExact_padVal (hx : x ≠ 0) : VExact p x (padVal x) := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  rw [VExact, padVal, neg_div, neg_neg, rpow_def_of_pos (by linarith),
    mul_div_cancel₀ _ (log_pos hp').ne', exp_log (norm_pos_iff.mpr hx)]
end OAI.NumberTheory.Beal.Cyclic
end
end
end

-- OAI.NumberTheory.Beal.Cyclic.FiberLocal
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic
open Real Shape
inductive Fiber
  | three | four | six
deriving DecidableEq
namespace Fiber
def s (F : Fiber) : Shape := if F = four then .square else .hex
def k (F : Fiber) : ℕ := if F = three then 1 else 2
def d (F : Fiber) : ℝ := (F.k : ℝ) * (F.s.n : ℝ)
def q : Fiber → ℝ
  | .three => 15/8
  | .four => 21/8
  | .six => 31/8
lemma k_pos (F : Fiber) : 0 < F.k := by unfold k; split <;> decide
lemma d_pos (F : Fiber) : 0 < F.d := by cases F <;> simp [d, s, k, n]
lemma one_lt_q (F : Fiber) : 1 < F.q := by cases F <;> norm_num [q]
def loss (F : Fiber) (p : ℕ) : ℝ :=
  F.s.vd p + if F = six ∧ p = 2 then 1 else 0
def same (F : Fiber) : Bool := decide (F = three)
def minM (F : Fiber) : ℝ := if F = four then 4 else 3
def cap : Fiber → ℝ
  | .three => 1
  | .four => 5/6
  | .six => 2/3
def unitGain (F : Fiber) (M : ℝ) (short : Bool) : ℝ :=
  score F.q (F.s.weightLog short) 1 ((M-1)/M)
structure Valid (F : Fiber) (M j : ℝ) : Prop where
  lower : F.minM ≤ M
  capped : j ≤ F.cap * ((M-1)/M)
  tame : 2 * j ≤ F.unitGain M true + F.unitGain M F.same
def mate {K : Type*} [Neg K] (F : Fiber) (a : K) : K :=
  if F = three then a else -a
lemma mate_pow {K : Type*} [Ring K] (F : Fiber) (a : K) :
    (F.mate a) ^ F.k = a ^ F.k := by
  unfold mate k
  split <;> simp
section
variable {p : ℕ} [Fact p.Prime]
structure Pays (F : Fiber) (X : PadicAlgCl p) (x tax : ℝ) : Prop where
  nonneg : 0 ≤ x
  one : JExact X x (x - 1)
  rebate : JExact X x (x - (tax + x / F.d))
variable {F : Fiber} {M j : ℝ} {X Y : PadicAlgCl p} {x g : ℝ}
lemma Pays.neg {c : ℝ} (h : F.Pays X x c) : F.Pays (-X) x c :=
  ⟨h.nonneg, h.one.neg, h.rebate.neg⟩
lemma Pays.mono {c₁ c₂ : ℝ} (h : F.Pays X x c₁) (le : c₁ ≤ c₂) : F.Pays X x c₂ :=
  ⟨h.nonneg, h.one, h.rebate.mono (by gcongr)⟩
inductive Input (F : Fiber) (M j : ℝ) (X Y : PadicAlgCl p) (g : ℝ) : Prop where
  | mk {t x y tax : ℝ}
      (hx : F.Pays X x tax) (hy : F.Pays Y y tax) (cop : min x y = 0)
      (ht : JExact (X - Y) t (t - 1)) (hm : t = 0 ∨ M ≤ t)
      (nonneg : 0 ≤ tax) (le : g ≤ j * t - tax)
lemma Input.padMin (h : F.Input M j X Y g) {a b : PadicAlgCl p}
    (ha : a ^ F.k = X) (hb : b ^ F.k = Y) :
    F.s.padMin a b = 0 := by
  subst X Y
  obtain ⟨hx,hy,cop,-,-,-,-⟩ := h
  have vx := hx.one.val.of_pow F.k_pos.ne'
  have vy := hy.one.val.of_pow F.k_pos.ne'
  rw [Shape.padMin, vx.padVal, vy.padVal, min_div_div_right (Nat.cast_nonneg _)]
  rw [cop, zero_div, mul_zero]
end
private def u (F : Fiber) (p : ℕ) : ℝ :=
  if F = three then 0 else if p = 2 then 1 else 0
private def offset (F : Fiber) (p : ℕ) : ℝ :=
  F.u p + F.s.wild p + F.s.vd p
private structure Safe (F : Fiber) (p : ℕ) : Prop where
  u_nonneg : 0 ≤ F.u p
  base : F.s.vd p ≤ F.loss p
  cost : F.s.wild p + F.u p ≤ F.s.vd p + F.loss p
  vf : ∀ b, F.s.vf p b ≤ F.s.vd p
  off0 : 0 ≤ F.offset p
  off1 : F.offset p ≤ F.minM - 1
  compensate : F.cap * F.offset p ≤ F.loss p + F.s.vf p true + F.s.vf p F.same
private lemma safe (F : Fiber) (p : ℕ) : Safe F p := by
  constructor <;> cases F <;>
    simp [u, offset, loss, s, same, minM, cap, vf, vd, wild, n]
  all_goals split_ifs <;> first | omega | norm_num
variable {F : Fiber} {p : Nat.Primes} {M j : ℝ}
  {X Y r : PadicAlgCl p.val} {x y tax t : ℝ}
private lemma inactive (hx : F.Pays X x tax) (hy : F.Pays Y y tax) (cop : min x y = 0)
    (nn : 0 ≤ tax) (hr : r ^ F.k = X / Y) :
    F.s.Local p F.q r (-tax - F.loss p.val) := by
  have S := F.safe p.val
  have hk : VExact p.val (F.k : PadicAlgCl p.val) (F.u p.val) := by
    unfold k u
    split
    · rw [Nat.cast_one]; exact .one
    · rw [Nat.cast_ofNat]; exact .two
  have vx := hx.nonneg
  have vy := hy.nonneg
  have vd := F.d_pos
  have hp : JExact (r ^ F.k) (x-y) (x-y - (tax + (x+y)/F.d)) := by
    rw [hr]
    exact JExact.div_loss (hx.rebate.mono (by gcongr; linarith))
      (hy.rebate.mono (by gcongr; linarith))
  have h := hp.of_pow hk
  rw [sub_sub _ (tax + _) _] at h
  have vu := S.u_nonneg
  refine .inactive h (by positivity) (le_min ?_ ?_)
  · linarith only [nn, S.base]
  · have abs_eq : |x - y| = x + y := by
      rcases le_total x y with h | h
      · rw [abs_of_nonpos (by linarith)]
        linarith only [cop, min_eq_left h]
      · rw [abs_of_nonneg (by linarith)]
        linarith only [cop, min_eq_right h]
    rw [abs_div, abs_eq, abs_of_nonneg (Nat.cast_nonneg _), div_div, d]
    linarith only [S.cost]
lemma Valid.min_three (h : F.Valid M j) : 3 ≤ M :=
  le_trans (by unfold minM; split <;> norm_num) h.lower
private lemma active_scale (h : F.Valid M j) (ht : M ≤ t) (p : Nat.Primes) :
    ∃ g : Bool → ℝ,
      (∀ (b : Bool) (r : PadicAlgCl p.val),
        JExact (r - ε b) (t - F.u p.val) (t - F.u p.val - 1) →
        F.s.Local p F.q r (g b)) ∧
      2 * (j*t - F.loss p.val) ≤ g true + g F.same := by
  have S := F.safe p.val
  let D := (M-1)/M
  let O := F.offset p.val
  let z := t - O/D
  have hm := h.min_three
  have pm : 0 < M := by linarith only [hm]
  have pd : 0 < D := div_pos (by linarith only [hm]) pm
  have leD : D ≤ 1 := (div_le_one pm).mpr (by linarith)
  have md : M * D = M - 1 := mul_div_cancel₀ _ pm.ne'
  have off : O ≤ M-1 := S.off1.trans (by gcongr; exact h.lower)
  have pz : 0 ≤ z := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ pd]
    exact off.trans (by rw [← md]; gcongr)
  have od : O / D * D = O := div_mul_cancel₀ _ pd.ne'
  refine ⟨fun b => 2*F.s.vf p.val b + z*F.unitGain M b, ?_, ?_⟩
  · intro b r hr
    have dep : t - O ≤ F.s.depth p.val b (t - F.u p.val) := by
      unfold O offset depth
      linarith only [S.vf b]
    refine Local.scaled b z D (F.unitGain M b) hr.bound ?_ pz pd.le leD ?_ ?_ le_rfl le_rfl
    · unfold O offset at off
      linarith only [off,ht]
    · exact le_trans (sub_le_sub_left (le_div_self S.off0 pd leD) t) dep
    · unfold z
      linarith only [dep, od, md,
        mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr leD)]
  · have e : O/D*j ≤ F.cap * O := calc
      _ ≤ O/D * (F.cap * D) :=
        mul_le_mul_of_nonneg_left h.capped (div_nonneg S.off0 pd.le)
      _ = _ := by rw [mul_left_comm, od]
    have e' := e.trans S.compensate
    have tame := mul_le_mul_of_nonneg_left h.tame pz
    unfold z at *
    linarith only [tame,e']
lemma Input.gain (h : F.Valid M j) {g : ℝ} (inp : F.Input M j X Y g)
    (hr : r ^ F.k = X / Y) :
    ∃ a b, F.s.Local p F.q r a ∧ F.s.Local p F.q (F.mate r) b ∧
      2 * (g - F.loss p.val) ≤ a + b := by
  obtain @⟨t,x,y,tax,hx,hy,cop,ht,hm,nn,le⟩ := inp
  rcases hm with h0 | hm
  · refine ⟨_, _, inactive hx hy cop nn hr,
      inactive hx hy cop nn ((F.mate_pow r).trans hr), ?_⟩
    rw [h0] at le
    linarith only [le]
  have ht3 := h.min_three.trans hm
  have vy : y = 0 := by
    by_cases eq : x = y
    · rwa [eq, min_self] at cop
    · have e := hx.one.val.sub_of_ne hy.one.val eq
      rw [cop] at e
      linarith only [ht3, ht.val.unique e]
  have close : JExact (r ^ F.k - 1) t (t - 1) := by
    have c := ht.div_loss hy.one
    rw [sub_div, div_self hy.one.val.ne, vy, sub_zero] at c
    rwa [hr]
  obtain ⟨G, good, total⟩ := active_scale h hm p
  have enough : 2 * (g - F.loss p.val) ≤ G true + G F.same :=
    (show _ ≤ 2 * (j*t - F.loss p.val) from by linarith only [le, nn]).trans total
  unfold k at close
  unfold u at good
  unfold same at enough
  unfold mate
  by_cases eq : F = three
  · simp only [ite_eq_left eq, pow_one] at close
    simp only [ite_eq_left eq, sub_zero] at good
    rw [decide_eq_true eq] at enough
    rw [ite_eq_left eq]
    exact ⟨_, _, good true r close, good true r close, enough⟩
  · rw [ite_eq_right eq] at close good ⊢
    rw [decide_eq_false eq] at enough
    let v := VExact.two (p := p.val)
    rcases close.peel_sq_one v (by linarith only [ht3,v.two_le])
        (by linarith only [ht3,v.two_le]) with ⟨e,_⟩|⟨e,_⟩
    · exact ⟨_, _, good true r e,
        good false (-r) (by simpa [ε, sub_eq_add_neg, add_comm] using e.neg), enough⟩
    · rw [add_comm (G true)] at enough
      exact ⟨_, _, good false r (by simpa [ε] using e),
        good true (-r) (by simpa [ε, sub_eq_add_neg, add_comm] using e.neg), enough⟩
end Fiber
end OAI.NumberTheory.Beal.Cyclic
end
end
end

-- OAI.NumberTheory.Beal.Cyclic.FiberGlobal
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic.Fiber
open Real
variable {F : Fiber} {M j : ℝ}
def totalLoss : Fiber → ℝ
  | .three => log 3 / 2
  | .four => log 2
  | .six => log 3 / 2 + log 2
def expense (F : Fiber) (count : ℕ) : ℝ :=
  F.s.delta + max 0 (log (F.d * count) + budget F.q) + F.totalLoss
private lemma sum_loss (F : Fiber) :
    HasPrimeSum (fun p => F.loss p.val) F.totalLoss := by
  cases F
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using HasPrimeSum.three.div_const 2
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using HasPrimeSum.two
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using
      (HasPrimeSum.three.div_const 2).add HasPrimeSum.two
variable {ι : Type}
structure Family (F : Fiber) (X Y : ι → Qbar) : Prop where
  x : ∀ i, X i ≠ 0
  y : ∀ i, Y i ≠ 0
  xy : ∀ i, X i ≠ Y i
  opp : F = three → ∀ i, X i ≠ -Y i
  map : ∀ (σ : Qbar →+* Qbar) i, ∃ j, σ (X i / Y i) = X j / Y j
variable {X Y : ι → Qbar}
private def OK (r : Qbar) := r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1
private lemma OK.inv {r : Qbar} (h : OK r) : OK r⁻¹ := by
  simp [OK, inv_eq_iff_eq_inv] at *
  exact h
private lemma Family.avoids (fam : F.Family X Y) (i : ι)
    {r : Qbar} (h : r ^ F.k = X i / Y i) : OK r := by
  have eq := (div_eq_iff (fam.y i)).mp h.symm
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact fam.x i (by rwa [zero_pow F.k_pos.ne', zero_mul] at eq)
  · exact fam.xy i (by simpa using eq)
  · unfold k at eq
    split at eq
    · exact fam.opp ‹_› i (by simpa using eq)
    · exact fam.xy i (by simpa using eq)
private lemma envelope [Fintype ι] (fam : F.Family X Y) (w : Qbar) :
    ∃ R : Finset Qbar,
      (∀ i r, r ^ F.k = X i / Y i → r ∈ R) ∧
      R.card ≤ 2 * (Fintype.card ι * F.k) ∧
      (∀ r ∈ R, OK r) ∧ inverseStable w R := by
  classical
  let S := Finset.univ.biUnion fun i => Polynomial.nthRootsFinset F.k (X i / Y i)
  have card : S.card ≤ Fintype.card ι * F.k :=
    Finset.card_biUnion_le_card_mul _ _ _ fun _ _ =>
      (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have mem (r : Qbar) : r ∈ S ↔ ∃ i, r ^ F.k = X i / Y i := by
    simp [S, Polynomial.mem_nthRootsFinset F.k_pos]
  have ok (r : Qbar) (hr : r ∈ S) : OK r := by
    obtain ⟨i,eq⟩ := (mem r).mp hr
    exact fam.avoids i eq
  refine ⟨S ∪ S.image Inv.inv, ?_, ?_, ?_, ?_⟩
  · exact fun i r h => Finset.mem_union_left _ ((mem r).mpr ⟨i,h⟩)
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add card (Finset.card_image_le.trans card))
  · intro r hr
    simp only [Finset.mem_union, Finset.mem_image] at hr
    rcases hr with h|⟨r,h,rfl⟩
    · exact ok r h
    · exact (ok r h).inv
  · intro r hr σ
    have map (z : Qbar) (hz : z ∈ S) : σ z ∈ S := by
      obtain ⟨i,eq⟩ := (mem z).mp hz
      rw [mem, ← map_pow, eq]
      exact fam.map σ i
    simp only [Finset.mem_union, Finset.mem_image] at hr ⊢
    rcases hr with h|⟨r,h,rfl⟩
    · exact ⟨fun _ => .inl (map _ h), fun _ => .inr ⟨_, map _ h, rfl⟩⟩
    · rw [map_inv₀, inv_inv]
      exact ⟨fun _ => .inr ⟨_, map _ h, rfl⟩, fun _ => .inl (map _ h)⟩
def arch (F : Fiber) (x y : ℂ) : ℝ :=
  log (‖x‖ ^ (2 / F.d) + ‖y‖ ^ (2 / F.d))
private lemma arch_pow (F : Fiber) (z : ℂ) :
    ‖z‖ ^ ((2:ℝ)/F.s.n) = ‖z ^ F.k‖ ^ (2 / F.d) := by
  have kn : (F.k : ℝ) ≠ 0 := by exact_mod_cast F.k_pos.ne'
  rw [norm_pow, ← rpow_natCast_mul (norm_nonneg _), d, ← div_div,
    ← mul_div_assoc, mul_div_cancel₀ _ kn]
private structure Roots (F : Fiber) (X Y : Qbar) where
  a : Bool → Qbar
  b : Bool → Qbar
  ha : ∀ i, (a i)^F.k = X
  hb : ∀ i, (b i)^F.k = Y
  mate : a false / b false = F.mate (a true / b true)
private lemma roots (F : Fiber) (X Y : Qbar) : Nonempty (Roots F X Y) := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq X F.k_pos
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq Y F.k_pos
  refine ⟨⟨fun i => bif i then a else F.mate a, fun _ => b, ?_, fun _ => hb, ?_⟩⟩
  · rintro (_|_) <;> simp [mate_pow, ha]
  · unfold mate; split <;> simp [neg_div]
private lemma localPair (h : F.Valid M j) (p : Nat.Primes)
    (σ : Qbar →+* PadicAlgCl p.val) {X Y : Qbar} (rt : Roots F X Y) {g : ℝ}
    (inp : F.Input M j (σ X) (σ Y) g) :
    ∃ f : Bool → ℝ,
      (∀ i, F.s.Local p F.q (σ (rt.a i) / σ (rt.b i)) (f i) ∧
        F.s.padMin (σ (rt.a i)) (σ (rt.b i)) = 0) ∧
      2 * (g - F.loss p.val) ≤ ∑ i, f i := by
  have xa i : (σ (rt.a i))^F.k = σ X := by rw [← map_pow, rt.ha]
  have xb i : (σ (rt.b i))^F.k = σ Y := by rw [← map_pow, rt.hb]
  obtain ⟨a,b,ha,hb,ge⟩ :=
    inp.gain h (show (σ (rt.a true) / σ (rt.b true))^F.k = σ X / σ Y
      from by rw [div_pow, xa, xb])
  refine ⟨fun i => bif i then a else b, fun i => ⟨?_, inp.padMin (xa i) (xb i)⟩, ?_⟩
  · cases i
    · have mapMate (z : Qbar) : σ (F.mate z) = F.mate (σ z) := by
        unfold mate
        split <;> simp
      rw [← map_div₀, rt.mate, mapMate, map_div₀]
      exact hb
    · exact ha
  · rw [Fintype.sum_bool]
    exact ge
theorem bound [Fintype ι] [Nonempty ι]
    (global : Global Shape.Local) (h : F.Valid M j) (fam : F.Family X Y)
    {A G : ℝ} {g : Nat.Primes → ℝ} (sum : HasPrimeSum g G)
    (big : 9 ≤ A)
    (atInfinity : ∀ (σ : Qbar →+* ℂ) i, F.arch (σ (X i)) (σ (Y i)) ≤ A)
    (atFinite : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ u : ι → ℝ, (∀ i, F.Input M j (σ (X i)) (σ (Y i)) (u i)) ∧
        Fintype.card ι * g p ≤ ∑ i, u i) :
    G ≤ A + F.expense (Fintype.card ι) := by
  let t (i : ι) := (roots F (X i) (Y i)).some
  let a (i : ι × Bool) := (t i.1).a i.2
  let b (i : ι × Bool) := (t i.1).b i.2
  obtain ⟨w,hw⟩ := F.s.exists_root Qbar
  obtain ⟨R,mem,card,avoid,stable⟩ := envelope fam w
  have ab (i : ι × Bool) : a i / b i ∈ R := by
    apply mem i.1
    unfold a b
    rw [div_pow, Roots.ha, Roots.hb]
  have net := sum.sub F.sum_loss
  rw [expense, ← add_assoc, ← add_assoc, ← sub_le_iff_le_add, ← net.eq]
  refine (global F.s w R a b F.q A _ _ hw stable avoid ab F.one_lt_q
    net.fin HasPrimeSum.zero.fin ?_ ?_ (by rwa [HasPrimeSum.zero.eq, add_zero])).trans ?_
  · intro i σ
    unfold a b
    rw [arch_pow, arch_pow, ← map_pow, ← map_pow, Roots.ha, Roots.hb]
    exact atInfinity σ i.1
  · intro p σ
    obtain ⟨u,inp,ge⟩ := atFinite p σ
    choose f loc total using fun i => localPair h p σ (t i) (inp i)
    refine ⟨fun i => f i.1 i.2,
      fun i => ⟨(loc _ _).1, (loc _ _).2.le⟩, ?_⟩
    have e (i : ι × Bool) : F.s.padMin (σ (a i)) (σ (b i)) = 0 := (loc _ _).2
    simp only [e, add_zero, Fintype.card_prod, Fintype.card_bool]
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (Finset.sum_le_sum (fun i _ => total i))
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    linarith only [ge]
  · have n_pos := F.s.n_pos
    have c_pos : 0 < R.card := Finset.card_pos.mpr ⟨_,ab (Classical.ofNonempty)⟩
    gcongr
    rw [d, div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    have le : (R.card : ℝ) ≤ 2 * (Fintype.card ι * F.k : ℝ) := by exact_mod_cast card
    linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg F.s.n)]
end OAI.NumberTheory.Beal.Cyclic.Fiber
end
end
end
