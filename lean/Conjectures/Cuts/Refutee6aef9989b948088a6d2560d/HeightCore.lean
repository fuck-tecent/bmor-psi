import Conjectures.Erdos.Oai14Beal.SpectralBoundPart01

/- Local witnesses can be built directly from flags with a tighter derivative bound
   than the uniform unit loss in Shape.Local.  Adapted from
   BealPort/CyclicPart03, OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
   https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
   SPDX-License-Identifier: Apache-2.0
   Change: pass actual Shape.Witness data into the existing Admissible.bound,
   leaving stability and the spectral and archimedean constants unchanged. -/

noncomputable section
namespace P939.Jets
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Bridge

def Good (s : Shape) (p : Nat.Primes) (q : ℝ) (r : PadicAlgCl p.val) (g : ℝ) : Prop :=
  ∀ (hq : 1 < q) (w z : PadicAlgCl p.val), s.Root w → z ^ s.n = r →
    r ≠ 0 → r ≠ 1 → r ≠ -1 → s.Witness hq w z g

theorem good_of_local {s : Shape} {p : Nat.Primes} {q g : ℝ} {r : PadicAlgCl p.val}
    (h : s.Local p q r g) : Good s p q r g := by
  intro hq w z hw hz h0 h1 h2
  subst r
  exact localBridge s p q hq w z _ g hw rfl h0 h1 h2 h

namespace Lift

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

private lemma choose_flags {q : ℝ} (hq : 1 < q)
    (hw : s.Root w) (hz : z^s.n = a/b) (hr : a/b ≠ 0 ∧ a/b ≠ 1 ∧ a/b ≠ -1)
    {d : FinPlace K → ℝ}
    (hd : ∀ v : FinPlace K, Good s v.resPrime q (v.embedding a / v.embedding b) (d v)) :
    (∀ v, corr s w z v ≤ s.vd v.resPrime.val * lp v) ∧
    (∀ᶠ v in cofinite, payment s a b d v ≤ 0) ∧
    ((∀ᶠ v in cofinite, payment s a b d v = 0) →
      ∃ F, Admissible s q hq (s.row w z) F (fun v ↦ d v * lp v - 2 * corr s w z v)) := by
  have hh (v : FinPlace K) :=
    (show Good s v.resPrime q (v.embedding (a/b)) (d v) by rw [map_div₀]; exact hd v)
      hq (v.embedding w) (v.embedding z)
      (hw.map _) (by rw [← map_pow, hz]) ((map_ne_zero _).mpr hr.1)
      (by rw [← map_one v.embedding]; exact v.embedding.injective.ne hr.2.1)
      (by simpa using v.embedding.injective.ne hr.2.2)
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
    obtain ⟨hd', hn'⟩ := he v hv (by rw [← map_pow,hz]; exact h₁)
      (by rw [← map_pow,hz]; exact h₂)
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
    (hsi : SpectralInequality) {q : ℝ} (hq : 1 < q)
    (hw : s.Root w) (hz : z^s.n = a/b) (hr : a/b ≠ 0 ∧ a/b ≠ 1 ∧ a/b ≠ -1)
    {L : ℝ} (hf : Framed s (s.row w z) L)
    {A : ℝ} (hA : ∀ σ : K →+* ℂ,
      log (‖σ a‖ ^ ((2:ℝ)/s.n) + ‖σ b‖ ^ ((2:ℝ)/s.n)) ≤ A)
    {d : FinPlace K → ℝ} {cap : Nat.Primes → ℝ}
    (hd : ∀ v : FinPlace K, Good s v.resPrime q (v.embedding a / v.embedding b) (d v) ∧
      content s a b v ≤ cap v.resPrime)
    (hc : cap.HasFiniteSupport) (hcap : 9 + primeSum cap ≤ A) :
    JetBounds (payment s a b d) (A + s.delta + max 0 (log L + budget q)) := by
  obtain ⟨hd', hn, he⟩ := choose_flags hq hw hz hr (fun v ↦ (hd v).1)
  refine ⟨hn, fun G hG ↦ ?_⟩
  obtain ⟨F, hF⟩ := he hG.eventually
  have hb := (div_ne_zero_iff.mp hr.1).2
  have hz' : z ≠ 0 := fun h ↦ hr.1 (by rw [← hz, h, zero_pow s.n_pos.ne'])
  obtain ⟨C, hC, hht⟩ := total_correction hw hb hz' ((eq_div_iff hb).mp hz) hA
  have hcle : C ≤ primeSum cap + 2 * s.delta := hC.le
    ((total_primes K hc).add ((total_vd K s).mul 2)) fun v ↦
      (add_le_add) (mul_le_mul_of_nonneg_right (hd v).2 (lp_pos v).le)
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

theorem jet_field_bound [IsGalois ℚ K] [IsTotallyComplex K]
    (hsi : SpectralInequality) {q A L : ℝ} (hq : 1 < q)
    (a b z : ι → K)
    (hw : s.Root w) (hz : ∀ i, z i ^ s.n = a i / b i)
    (hr : ∀ i, a i / b i ≠ 0 ∧ a i / b i ≠ 1 ∧ a i / b i ≠ -1)
    (hf : ∀ i, Framed s (s.row w (z i)) L)
    {g cap : Nat.Primes → ℝ} (hg : g.HasFiniteSupport) (hc : cap.HasFiniteSupport)
    (hA : ∀ i (σ : K →+* ℂ),
      log (‖σ (a i)‖ ^ ((2:ℝ)/s.n) + ‖σ (b i)‖ ^ ((2:ℝ)/s.n)) ≤ A)
    (hl : ∀ (p : Nat.Primes) (σ : K →+* PadicAlgCl p.val),
      ∃ d : ι → ℝ,
        (∀ i, Good s p q (σ (a i) / σ (b i)) (d i) ∧
          s.padMin (σ (a i)) (σ (b i)) ≤ cap p) ∧
        Fintype.card ι * g p ≤
          ∑ i, (d i + s.padMin (σ (a i)) (σ (b i))))
    (hcap : 9 + primeSum cap ≤ A) :
    primeSum g ≤ A + s.delta + max 0 (log L + budget q) := by
  choose d hd hd' using fun v : FinPlace K ↦ hl v.resPrime v.embedding
  apply combine (fun i ↦ single_bound hsi hq hw (hz i) (hr i) (hf i) (hA i)
    (d := fun v ↦ d v i) (fun v ↦ hd v i) hc hcap) (total_primes K hg)
  intro v
  simp only [payment, ← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hd' v) (lp_pos v).le

end Lift

open Lift

open Spectral Real OAI.NumberTheory.Transcendence.Arith NumberField

local instance instNumberTheoryBealCyclicBridgeBridgeqbar_alg : OAI.fieldType (@Bridge.qbar_alg) := @Bridge.qbar_alg
local instance instNumberTheoryBealCyclicBridgeBridgeqbar_algClosure : OAI.fieldType (@Bridge.qbar_algClosure) := @Bridge.qbar_algClosure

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

theorem global_good (hsi : SpectralInequality) :
    Global Good := by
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
  refine (jet_field_bound hsi hq a' b' z' hw' hz' ?_ hframe hg hc ?_ ?_ hcap).trans ?_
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

end P939.Jets
end

/- Sharper derivative bounds at primes dividing the order.
   Built on the jet algebra of OpenAI/math d8a83e95f2784780115951f4e26343f0de305676,
   BealPort/JetsPart01. -/

noncomputable section
namespace P939.Jets
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape Real

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {x w z : PadicAlgCl p} {m d : ℝ}

private lemma div_cast (hn : p ∣ n) : VBound p (n : ℂ_[p]) 1 := by
  obtain ⟨k,rfl⟩ := hn
  have hh := (VExact.self (p:=p)).coe.bound.mul (VBound.natCast k)
  simpa only [add_zero,PadicComplex.coe_eq,map_natCast,Nat.cast_mul] using hh

theorem jet_power (hx : JBound x m d) (hn : p ∣ n) (hp : 0 < n) :
    JBound (x^n) (n*m) (min (n*m) (1+(n-1)*m+d)) := by
  refine ⟨hx.val.pow n, fun j => ?_⟩
  apply (((j.proxy hx.val).pow n).der_iff (min_le_left ..)).mpr
  have h := (div_cast hn).mul (hx.val.coe.pow (n-1))
  rw [Nat.cast_sub hp, Nat.cast_one] at h
  exact (h.mul (hx.der j)).mono (min_le_right ..)

theorem jet_cast {N t : ℕ} (h : p^t ∣ N) (ht : 0 < t) (hd : p ∣ t) :
    JBound (N : PadicAlgCl p) t t := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.cast_mul,Nat.cast_pow]
  have e := jet_power (JExact.self (p:=p)).bound hd ht
  have ep : JBound ((p : PadicAlgCl p)^t) t t :=
    e.mono (by simp) (le_min (by simp) (by linarith))
  exact (ep.mul (JBound.natCast k)).mono (by simp) (by simp)

private lemma dyadTwo (hp : p = 2) : VExact p (2 : PadicAlgCl p) 1 := by
  simpa only [ite_eq_left hp] using VExact.two (p:=p)

private lemma dyadFour (hp : p = 2) : JExact (4 : PadicAlgCl p) 2 2 := by
  have b := jet_power (JExact.two_of (dyadTwo hp)).bound (n := 2) (by rw [hp]) (by decide)
  have v := (dyadTwo hp).pow 2
  norm_num at b v
  exact b.exact v

theorem jet_twice_i (hp : p = 2) (hw : square.Root w) :
    JExact (2*w) 1 (1/2) := by
  have h : (1+w)^2 = 2*w := by
    simp only [Root,e,Nat.cast_zero,zero_mul,add_zero] at hw
    linear_combination hw
  have e : VExact p (2*w) 1 := by simpa using (dyadTwo hp).mul hw.padicUnit
  have u : VExact p (1+w) (1/2) := by
    rw [← h] at e
    simpa using e.of_pow (by decide)
  have a : JBound (1+w) (1/2) (-1) := by
    have b := JExact.one.bound.add_min hw.loss.bound
    norm_num at b
    exact b.tighten u.bound
  have b := jet_power a (n := 2) (by rw [hp]) (by decide)
  rw [h] at b
  norm_num at b
  exact b.exact e

private lemma jet_factor (hp : p = 2) (he : JBound x 2 1) :
    JExact (4+x*(6+x*(4+x))) 2 2 := by
  have h₂ : JBound (2 : PadicAlgCl p) 1 0 := by
    simpa using (JExact.two_of (dyadTwo hp)).bound
  have h₆ : JBound (6 : PadicAlgCl p) 1 0 := by
    have b := h₂.mul (JBound.natCast 3)
    norm_num at b
    exact b
  have h₄ := dyadFour hp
  have b : JBound (x*(4+x)) 1 0 := by
    exact (he.mul (h₄.bound.add_min he)).mono (by norm_num) (by norm_num)
  have a := h₄.add_of_lt (he.mul (h₆.add b)) (by norm_num)
  norm_num at a
  exact a

theorem jet_quartic (hp : p = 2) (hm : 4 ≤ m)
    (he : JBound (z-1) (m-2) (m-2-1)) (h4 : JBound (z^4 - 1) m m) :
    JBound (z-1) (m-2) (m-2) := by
  have f := jet_factor hp (he.mono (by linarith) (by linarith))
  have eq : z^4 - 1 = (z-1)*(4+(z-1)*(6+(z-1)*(4+(z-1)))) := by ring
  have d := h4.div f
  rw [eq,mul_div_cancel_right₀ _ f.val.ne] at d
  exact d.mono le_rfl (le_min (by linarith) (by linarith))

theorem jet_short (hp : p = 2) (hw : square.Root w) (hm : 4 ≤ m)
    (he : JBound (z-1) (m-2) (m-2-1)) (h4 : JBound (z^4 - 1) m m) :
    JExact (w*(1+z)) 1 (1/2) ∧ JBound ((z-1)/(w*(1+z))) (m-3) (m-3-1/2) := by
  have e := jet_quartic hp hm he h4
  have b := (jet_twice_i hp hw).add_of_lt (hw.loss.bound.mul e) (by linarith)
  rw [show 2*w+w*(z-1) = w*(1+z) by ring] at b
  have h := b.mono (show (1:ℝ)/2 ≤ _ by
    exact le_min le_rfl (le_min (by linarith) (by linarith)))
  exact ⟨h, (e.div h).mono (by linarith) (le_min (by linarith) (by linarith))⟩

end P939.Jets
end

/- Direct short flags at 2 using the preceding ramified derivative estimates.
   Adapted directions and Witness.mark from BealPort/CyclicPart02, OpenAI/math
   d8a83e95f2784780115951f4e26343f0de305676. SPDX-License-Identifier: Apache-2.0. -/

noncomputable section
namespace P939.Jets
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape Spectral Real

section
variable {p : ℕ} [Fact p.Prime] {m q : ℝ} {w z : PadicAlgCl p}

variable {c : ℝ}

private lemma mark_short (hp : p = 2) (hm : 4 ≤ m) (hq : 1 < q) (low : m-3-1/2 ≤ c) (high : c ≤ m-3)
    (hz : VExact p z 0) (hc : ‖z^square.n - ε true‖ < 1)
    (F : Flag) (hσ : square.penalty F = 0)
    (hv : VExact p (F.pivot (square.row w z)) 1)
    (hf : VExact p (F.cross (square.row w z)) (m-2))
    (hd : JBound (F.slope (square.row w z)) (m-3) (m-3-1/2)) :
    square.Witness hq w z (2 + score q (square.weightLog true) c (m-3-1/2)) := by
  have c := corr_eq hz hv (hf.bound.mono (by linarith : 1 ≤ m-2))
  norm_num at c
  refine Witness.mark (a:=1) hq (by simpa using c) (by simp [vd,wild,n,hp])
    F hv.ne hf.ne hσ.ge (by linarith) low (hd.mono high le_rfl) ?_ true hc
  simp [hσ,weightLog]

private lemma mark_plus (hp : p = 2) (hm : 4 ≤ m) (hq : 1 < q) (low : m-3-1/2 ≤ c) (high : c ≤ m-3)
    (hw : square.Root w) (hc : ‖z^square.n - ε true‖ < 1)
    (h4 : JBound (z^4 - 1) m m) (e : JExact (z-1) (m-2) (m-2-1)) :
    square.Witness hq w z (2 + score q (square.weightLog true) c (m-3-1/2)) := by
  obtain ⟨b,h⟩ := jet_short hp hw hm e.bound h4
  have hz : VExact p z 0 := by
    simpa using VExact.one.add_of_lt e.val.bound (by linarith)
  let F := bare !![0, 1; -1, 0] (by simp [Matrix.det_fin_two])
  have fp : F.pivot (square.row w z) = w*(1+z) := by
    simp [F,bare,Flag.pivot,Flag.β,row,Shape.e]
    ring
  have fc : F.cross (square.row w z) = z-1 := by
    simp [F,bare,Flag.cross,Flag.α,row]
  refine mark_short hp hm hq low high hz hc F ?_ (by rw [fp]; exact b.val)
    (by rw [fc]; exact e.val) (by rw [Flag.slope,fp,fc]; exact h)
  norm_num [F,penalty,Flag.α,bare,Shape.delta,Shape.e]

private lemma mark_minus (hp : p = 2) (hm : 4 ≤ m) (hq : 1 < q) (low : m-3-1/2 ≤ c) (high : c ≤ m-3)
    (hw : square.Root w) (hc : ‖z^square.n - ε true‖ < 1)
    (h4 : JBound (z^4 - 1) m m) (e : JExact (z+1) (m-2) (m-2-1)) :
    square.Witness hq w z (2 + score q (square.weightLog true) c (m-3-1/2)) := by
  have e' : JExact (-z-1) (m-2) (m-2-1) := by
    rw [show -z-1 = -(z+1) by ring]
    exact e.neg
  have hz : VExact p z 0 := by
    have he := VExact.one.add_of_lt e'.val.bound (by linarith)
    simpa using he.neg
  obtain ⟨b,h⟩ := jet_short hp hw hm e'.bound (by rw [show (-z)^4 = z^4 by ring]; exact h4)
  let F := bare !![1, 0; 0, 1] (by simp [Matrix.det_fin_two])
  have fp : F.pivot (square.row w z) = 1-z := by
    simp [F,bare,Flag.pivot,Flag.β,row]
  have fc : F.cross (square.row w z) = w*(z+1) := by
    simp [F,bare,Flag.cross,Flag.α,row,Shape.e]
    ring
  have hpiv : VExact p (1-z) 1 := by
    have v := b.val.div hw.padicUnit
    rw [mul_div_cancel_left₀ _ hw.padicUnit.ne,sub_zero,← sub_eq_add_neg] at v
    exact v
  refine mark_short hp hm hq low high hz hc F ?_ (by rw [fp]; exact hpiv)
    (by rw [fc]; simpa using hw.padicUnit.mul e.val) ?_
  · norm_num [F,penalty,Flag.α,bare,Shape.delta,Shape.e]
  · have eq : w*(z+1)/(1-z) = (-z-1)/(w*(1 + -z)) := by
      rw [← sub_eq_add_neg]
      field_simp [hpiv.ne,hw.padicUnit.ne]
      simp only [Root,Shape.e,Nat.cast_zero,zero_mul,add_zero] at hw
      linear_combination (z+1)*hw
    rwa [Flag.slope,fp,fc,eq]

end

theorem good_short_opt {p : Nat.Primes} {m q c : ℝ} {r : PadicAlgCl p.val}
    (hp : p.val = 2) (hm : 4 ≤ m)
    (low : m-3-1/2 ≤ c) (high : c ≤ m-3)
    (h : JExact (r - 1) (m-1) (m-1-1)) (h4 : JBound (r^2 - 1) m m) :
    Good square p q r (2 + score q (square.weightLog true) c (m-3-1/2)) := by
  intro hq w z hw hz _ _ _
  change z^2 = r at hz
  subst r
  have hc : ‖z^square.n - ε true‖ < 1 := by
    simpa [n,ε] using VExact.one.norm_lt h.val.bound (by linarith)
  have tv : VExact p.val (2 : PadicAlgCl p.val) 1 := by
    simpa only [ite_eq_left hp] using VExact.two (p:=p.val)
  rw [← pow_mul] at h4
  have hh := h.peel_sq_one tv (by linarith) (by linarith)
  rw [show m-1-1=m-2 by ring] at hh
  rcases hh with ⟨e,_⟩|⟨e,_⟩
  · exact mark_plus hp hm hq low high hw hc h4 e
  · exact mark_minus hp hm hq low high hw hc h4 e

theorem good_short {p : Nat.Primes} {m q : ℝ} {r : PadicAlgCl p.val}
    (hp : p.val = 2) (hm : 4 ≤ m)
    (h : JExact (r - 1) (m-1) (m-1-1)) (h4 : JBound (r^2 - 1) m m) :
    Good square p q r (2 + score q (square.weightLog true) (m-3) (m-3-1/2)) := by
  exact good_short_opt hp hm (by linarith) le_rfl h h4

section
variable {p : ℕ} [Fact p.Prime] {x w y z : PadicAlgCl p} {m q : ℝ}

theorem jet_odd_cast {N t : ℕ} (hp : p = 2) (hw : square.Root w)
    (h : p^t ∣ N) (ht : 3 ≤ t) (hd : 2 ∣ t-1) :
    JBound (w*(N : PadicAlgCl p)) t (t-1/2) := by
  have u : p^(t-1) ∣ N/p := by
    have eq : p^(t-1)*p=p^t := by rw [← pow_succ]; congr 1; omega
    apply Nat.dvd_div_of_mul_dvd
    rwa [mul_comm,eq]
  have v := jet_cast u (by omega) (by rw [hp]; exact hd)
  have a := (jet_twice_i hp hw).bound.mul v
  have n : p ∣ N := (dvd_pow_self _ (by omega : t ≠ 0)).trans h
  have e : (2*w)*(↑(N/p) : PadicAlgCl p) = w*(N : PadicAlgCl p) := by
    rw [mul_comm (2:PadicAlgCl p),mul_assoc]
    have e' := congrArg (fun n : ℕ => (n:PadicAlgCl p)) (Nat.mul_div_cancel' n)
    have p2 : (p : PadicAlgCl p)=2 := by exact_mod_cast hp
    rw [Nat.cast_mul,p2] at e'
    rw [e']
  rw [e,Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one] at a
  exact a.mono (by linarith) (le_min (by linarith) (by linarith))

private lemma jet_long_error (hp : p = 2) (hm : 5 ≤ m)
    (he : JBound (y-1) (m-2) (m-2-1))
    (h4 : JBound (w*(y^4 - 1)) m (m-1/2)) :
    JBound (w*(y-1)) (m-2) (m-2-1/2) := by
  have f := jet_factor hp (he.mono (by linarith) (by linarith))
  have eq : w*(y^4 - 1) = w*(y-1)*(4+(y-1)*(6+(y-1)*(4+(y-1)))) := by ring
  have d := h4.div f
  rw [eq,mul_div_cancel_right₀ _ f.val.ne] at d
  exact d.mono le_rfl (le_min (by linarith) (by linarith))

private lemma half_minus (hp : p = 2) (hw : square.Root w) :
    JExact (1-w) (1/2) (-1) := by
  have sq : (1-w)^2 = -(2*w) := by
    simp only [Root,e,Nat.cast_zero,zero_mul,add_zero] at hw
    linear_combination hw
  have h := (jet_twice_i hp hw).val.neg
  rw [← sq] at h
  have u : VExact p (1-w) (1/2) := by simpa using h.of_pow (by decide)
  have b := JExact.one.bound.sub_min hw.loss.bound
  norm_num at b
  exact (b.tighten u.bound).exact u

private lemma long_recipe (hp : p = 2) (hw : square.Root w) (hm : 5 ≤ m)
    (he : JExact (y-1) (m-2) (m-2-1))
    (h4 : JBound (w*(y^4 - 1)) m (m-1/2)) :
    VExact p (1-w*y) (1/2) ∧
      VExact p ((1+w)*(1-y)) (1/2+(m-2)) ∧
      JBound ((1+w)*(1-y)/(1-w*y)) (m-2) (m-2-1/2) := by
  have e := jet_long_error hp hm he.bound h4
  have a := half_minus hp hw
  have b : VExact p (1+w) (1/2) := by
    have h : square.Root (-w) := by simpa [Root,Shape.e] using hw
    simpa using (half_minus hp h).val
  have pivot := a.val.sub_of_lt e.val (by linarith)
  rw [show 1-w-w*(y-1)=1-w*y by ring] at pivot
  have c := b.mul he.val.neg
  rw [neg_sub] at c
  refine ⟨pivot,c,?_⟩
  have d : JBound (w*(y-1)/(1-w)) (m-2-1/2) 0 :=
    (e.div a).mono (by linarith) (le_min (by linarith) (by linarith))
  have f : JExact (1-w*(y-1)/(1-w)) 0 0 := by
    simpa [sub_eq_add_neg] using JExact.one.add_of_lt d.neg (by linarith)
  have eq : (1+w)*(1-y)/(1-w*y) = -(w*(y-1))/(1-w*(y-1)/(1-w)) := by
    rw [div_eq_div_iff pivot.ne f.val.ne]
    simp only [Root,Shape.e,Nat.cast_zero,zero_mul,add_zero] at hw
    field_simp [a.val.ne]
    linear_combination (y-1)*(w*y-1)*hw
  rw [eq]
  exact (e.neg.div f).mono (by linarith) (le_min (by linarith) (by linarith))

private lemma long_mark (hp : p = 2) (hm : 5 ≤ m) (hq : 1 < q)
    (hz : VExact p z 0) (hc : ‖z^square.n - ε false‖ < 1)
    (F : Flag) (hσ : square.penalty F = square.weightLog false)
    (hv : VExact p (F.pivot (square.row w z)) (1/2))
    (hf : VExact p (F.cross (square.row w z)) (1/2+(m-2)))
    (hd : JBound (F.slope (square.row w z)) (m-2) (m-2-1/2)) :
    square.Witness hq w z (1 + score q (square.weightLog false) (m-2) (m-2-1/2)) := by
  have c := corr_eq hz hv (hf.bound.mono (by linarith : (1:ℝ)/2 ≤ 1/2+(m-2)))
  refine Witness.mark (a:=1/2) hq (by simpa using c) (by norm_num [vd,wild,n,hp])
    F hv.ne hf.ne (by rw [hσ]; exact square.weightLog_nonneg _) (by linarith)
    (by linarith) hd ?_ false hc
  norm_num [hσ]

private lemma long_plus (hp : p = 2) (hm : 5 ≤ m) (hq : 1 < q) (hw : square.Root w)
    (hc : ‖(w*y)^square.n - ε false‖ < 1)
    (he : JExact (y-1) (m-2) (m-2-1))
    (h4 : JBound (w*(y^4 - 1)) m (m-1/2)) :
    square.Witness hq w (w*y) (1 + score q (square.weightLog false) (m-2) (m-2-1/2)) := by
  obtain ⟨v,c,h⟩ := long_recipe hp hw hm he h4
  have hy : VExact p y 0 := by
    simpa using VExact.one.add_of_lt he.val.bound (by linarith)
  have hz : VExact p (w*y) 0 := by simpa using hw.padicUnit.mul hy
  let F := bare !![1,-1; 0,1] (by simp [Matrix.det_fin_two])
  have pv : F.pivot (square.row w (w*y)) = 1-w*y := by
    simp [F,bare,Flag.pivot,Flag.β,row,Shape.e]
  have cr : F.cross (square.row w (w*y)) = (1+w)*(1-y) := by
    simp [F,bare,Flag.cross,Flag.α,row,Shape.e]
    simp [Root,Shape.e] at hw
    linear_combination y*hw
  refine long_mark hp hm hq hz hc F ?_ (by rw [pv]; exact v)
    (by rw [cr]; exact c) (by rw [Flag.slope,pv,cr]; exact h)
  norm_num [F,penalty,Flag.α,bare,weightLog,Shape.delta,Shape.e]

private lemma long_minus (hp : p = 2) (hm : 5 ≤ m) (hq : 1 < q) (hw : square.Root w)
    (hc : ‖(-w*y)^square.n - ε false‖ < 1)
    (he : JExact (y-1) (m-2) (m-2-1))
    (h4 : JBound (-w*(y^4 - 1)) m (m-1/2)) :
    square.Witness hq w (-w*y) (1 + score q (square.weightLog false) (m-2) (m-2-1/2)) := by
  have hw' : square.Root (-w) := by simpa [Root,Shape.e] using hw
  obtain ⟨v,c,h⟩ := long_recipe hp hw' hm he h4
  have hy : VExact p y 0 := by
    simpa using VExact.one.add_of_lt he.val.bound (by linarith)
  have hz : VExact p (-w*y) 0 := by simpa using hw'.padicUnit.mul hy
  let F := bare !![1,1; 0,1] (by simp [Matrix.det_fin_two])
  have pv : F.pivot (square.row w (-w*y)) = 1-(-w)*y := by
    simp [F,bare,Flag.pivot,Flag.β,row,Shape.e]
  have cr : F.cross (square.row w (-w*y)) = -((1+ -w)*(1-y)) := by
    simp [F,bare,Flag.cross,Flag.α,row,Shape.e]
    simp [Root,Shape.e] at hw
    linear_combination -y*hw
  refine long_mark hp hm hq hz hc F ?_ (by rw [pv]; exact v)
    (by rw [cr]; exact c.neg) (by rw [Flag.slope,pv,cr,neg_div]; exact h.neg)
  norm_num [F,penalty,Flag.α,bare,weightLog,Shape.delta,Shape.e]

end

theorem good_long {p : Nat.Primes} {m q : ℝ} {r : PadicAlgCl p.val}
    (hp : p.val = 2) (hm : 5 ≤ m)
    (h : JExact (r - ε false) (m-1) (m-1-1))
    (h4 : ∀ w, square.Root w → JBound (w*(r^2 - 1)) m (m-1/2)) :
    Good square p q r (1 + score q (square.weightLog false) (m-2) (m-2-1/2)) := by
  intro hq w z hw hz _ _ _
  have hc : ‖z^square.n - ε false‖ < 1 := by
    rw [hz]
    simpa using VExact.one.norm_lt h.val.bound (by linarith)
  have hsq : w^2 = -1 := by
    simp [Root,Shape.e] at hw
    exact eq_neg_of_add_eq_zero_left hw
  let y := z/w
  have hy : w*y = z := mul_div_cancel₀ _ hw.padicUnit.ne
  have h2 : y^2 = -r := by
    change z^2 = r at hz
    rw [show y = z/w from rfl,div_pow,hz,hsq,div_neg,div_one]
  have ey : JExact (y^2-1) (m-1) (m-1-1) := by
    rw [h2,show -r-1 = -(r-ε false) by simp [ε];ring]
    exact h.neg
  have y4 : y^4 = r^2 := by rw [show 4=2*2 by decide,pow_mul,h2,neg_sq]
  have tv : VExact p.val (2 : PadicAlgCl p.val) 1 := by
    simpa only [ite_eq_left hp] using VExact.two (p:=p.val)
  have hh := ey.peel_sq_one tv (by linarith) (by linarith)
  rw [show m-1-1=m-2 by ring] at hh
  rcases hh with ⟨e,_⟩|⟨e,_⟩
  · rw [← hy] at hc ⊢
    apply long_plus hp hm hq hw hc e
    rw [y4]
    exact h4 _ hw
  · have he : JExact (-y-1) (m-2) (m-2-1) := by
      rw [show -y-1=-(y+1) by ring]
      exact e.neg
    rw [show z = -w*(-y) by rw [neg_mul_neg,hy]] at hc ⊢
    apply long_minus hp hm hq hw hc he
    rw [show (-y)^4 = y^4 by ring,y4]
    exact h4 _ (by simpa [Root,Shape.e] using hw)

end P939.Jets
end

/- Tame flags with no derivative loss when the order is divisible by p.
   This extends Shape.TargetRow and reuses Shape.Witness.mark from
   BealPort/CyclicPart02, OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
   SPDX-License-Identifier: Apache-2.0. -/

noncomputable section
namespace P939.Jets
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape Spectral Real

section
variable {p : ℕ} [Fact p.Prime] {m : ℝ} {b : Bool}
    {w x y z M : PadicAlgCl p} {F : Flag}

private lemma tame_two (hp : p ≠ 2) : JExact (2 : PadicAlgCl p) 0 0 := by
  have v : VExact p (2 : PadicAlgCl p) 0 := by
    simpa only [ite_eq_right hp] using VExact.two (p:=p)
  have h := JBound.natCast (p:=p) 2
  rw [Nat.cast_ofNat] at h
  exact h.exact v

private lemma tame_unit (hp : p ≠ 2) (h : x^square.n = ε b) :
    JExact x 0 0 := by
  have e : JExact (x^2) 0 (0-0) := by
    change x^2 = ε b at h
    rw [h,sub_zero]
    cases b
    · exact JExact.one.neg
    · exact JExact.one
  have v : VExact p ((2:ℕ):PadicAlgCl p) 0 := by
    rw [Nat.cast_ofNat]
    exact (tame_two hp).val
  simpa using e.of_pow v

private lemma tame_plus (hp : p ≠ 2) (hm : 4 ≤ m)
    (hx : JExact x 0 0) (hy : JBound (y-x) m (m-1)) :
    JExact (y+x) 0 0 := by
  have b := (tame_two hp).mul hx
  norm_num at b
  have a := b.add_of_lt hy (by linarith)
  rw [show 2*x+(y-x)=y+x by ring, min_eq_left (by linarith)] at a
  exact a

private lemma tame_depth (hp : p ≠ 2) (hm : 4 ≤ m)
    (hx : x^square.n = ε b) (hz : JBound (z-x) m (m-1))
    (hr : JBound (z^square.n - ε b) m (m-1))
    (h4 : JBound (z^4 - 1) m m) :
    JBound (z-x) m m := by
  have h := tame_unit hp hx
  have h' : JExact (x^2) 0 0 := by simpa [pow_two] using h.mul h
  have a := tame_plus hp hm h hz
  have e : x^2 = ε b := hx
  have h2 : JBound (z^2 - x^2) m (m-1) := by rw [e]; exact hr
  have c := tame_plus hp hm h' h2
  have d : x^4 = 1 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,e]
    cases b <;> norm_num [ε]
  have r := (h4.div c).div a
  rw [show z^4 - 1 = (z-x)*(z+x)*(z^2+x^2) by linear_combination d,
    mul_div_cancel_right₀ _ c.val.ne,mul_div_cancel_right₀ _ a.val.ne] at r
  simpa using r

private lemma tame_pivot (hp : p ≠ 2) (hw : square.Root w)
    (hy : JExact y 0 0) (F : Flag) :
    JBound (F.pivot (square.row w y)) 0 0 := by
  have h : JExact w 0 0 := by simpa [vd,wild,n,hp] using hw.jet
  have a := JExact.one.bound.sub hy.bound
  have b : JBound (w*(1+y)) 0 0 := by
    simpa using h.bound.mul (JExact.one.bound.add hy.bound)
  have c := (a.mul (JBound.intCast (F.β 1))).sub (b.mul (JBound.intCast (F.β 0)))
  rw [Flag.pivot,show square.row w y 1 = w*(1+y) by simp [row,e]; ring,
    show square.row w y 0 = 1-y from rfl]
  simpa using c

private lemma tame_slope (hp : p ≠ 2) (hm : 4 ≤ m)
    (hw : square.Root w) (h : square.TargetRow w x b F M)
    (hz : JBound (z-x) m (m-1)) (tight : JBound (z-x) m m) :
    VExact p z 0 ∧ VExact p (F.pivot (square.row w z)) 0 ∧
      JBound (F.cross (square.row w z)) m m ∧
      JBound (F.slope (square.row w z)) m m := by
  have hx := tame_unit hp h.pow
  have z0 : JExact z 0 0 := by
    have j := hx.add_of_lt hz (by linarith)
    rwa [add_sub_cancel,min_eq_left (by linarith)] at j
  have M0 : VExact p M 0 := by
    simpa [vf,vd,wild,n,hp] using h.content.jet.val
  have P0 : VExact p (F.pivot (square.row w z)) 0 := by
    simpa using M0.add_of_lt (h.pivot_err hw hz).val (by linarith)
  have m0 : JExact M 0 0 := by
    have j := tame_pivot hp hw hx F
    rw [Flag.pivot,row_zero,row_one,h.left,h.right] at j
    have eq : M*F.α 0*F.β 1 - M*F.α 1*F.β 0 = M := by
      linear_combination M * F.det_cast (R:=PadicAlgCl p)
    rw [eq] at j
    exact j.exact M0
  have hdet : JBound (square.det w) 0 0 := by
    have h' : JExact w 0 0 := by simpa [vd,wild,n,hp] using hw.jet
    rw [show square.det w = 2*w by simp [det,vel,e,two_mul]]
    simpa using (tame_two hp).bound.mul h'.bound
  have cross : JBound (F.cross (square.row w z)) m m := by
    have c := (hdet.mul tight).div m0
    rw [← h.cross_eq,mul_div_cancel_left₀ _ M0.ne] at c
    simpa using c
  refine ⟨z0.val,P0,cross,?_⟩
  simpa [Flag.slope] using cross.div ((tame_pivot hp hw z0 F).exact P0)

end

theorem good_tame {p : Nat.Primes} {m q : ℝ} {r : PadicAlgCl p.val}
    (hp : p.val ≠ 2) (hm : 4 ≤ m) (b : Bool)
    (h : JExact (r - ε b) m (m-1)) (h4 : JBound (r^2 - 1) m m) :
    Good square p q r (score q (square.weightLog b) m m) := by
  intro hq w z hw hz _ _ _
  subst r
  have wild0 : square.wild p.val = 0 := by simp [wild,n,hp]
  obtain ⟨x,F,M,hF,hz⟩ := exists_near_target hw h.bound (by rw [wild0]; linarith)
  rw [wild0,sub_zero] at hz
  change JBound ((z^2)^2 - 1) m m at h4
  rw [← pow_mul] at h4
  have tight := tame_depth hp hm hF.pow hz h.bound h4
  obtain ⟨vz,vp,cr,s⟩ := tame_slope hp hm hw hF hz tight
  have cl : ‖z^square.n - ε b‖ < 1 := by
    simpa using VExact.one.norm_lt h.val.bound (by linarith)
  have ne : F.cross (square.row w z) ≠ 0 := by
    intro e
    have al := hF.cross_eq z
    rw [e,mul_zero] at al
    have bad : z ≠ x := fun eq => h.val.ne (by rw [eq,hF.pow,sub_self])
    exact (mul_ne_zero hw.val_det.ne (sub_ne_zero.mpr bad)) al.symm
  have cc := corr_eq vz vp (cr.val.mono (by linarith : 0 ≤ m))
  refine Witness.mark (a:=0) hq (by simpa using cc) (square.vd_nonneg _) F vp.ne ne
    (by rw [hF.penalty]; exact square.weightLog_nonneg b) (by linarith) le_rfl s ?_ b cl
  simp [hF.penalty]

end P939.Jets
end

/-
Sharp local rates for the square fibre in Erdős 939.
Based in part on BealPort CyclicPart01 from OpenAI/math
d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
Changes: square-fibre estimates with a ramified flag at 2. A common local
bound accepts either a tame derivative gain or a repeated-factor gain.
-/

noncomputable section

namespace P939.Tame

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape Fiber Real P939.Jets

private lemma inv_quarter :
    0.84089641 ≤ exp (-(log 2 / 2) / 2) := by
  let x := exp (-(log 2 / 2) / 2)
  have hx : x ^ 4 = 1/2 := by
    unfold x
    rw [← exp_nat_mul, show (4 : ℕ) * (-(log 2 / 2) / 2) = -log 2 by push_cast; ring,
      exp_neg, exp_log (by norm_num : (0:ℝ) < 2), one_div]
  exact le_of_not_gt fun h => by
    have := pow_lt_pow_left₀ h (exp_pos _).le (by decide : 4 ≠ 0)
    change x ^ 4 < _ at this
    norm_num [hx] at this

private lemma short_coeff :
    1.62018517 ≤ exp (-(square.weightLog true) / 2) * √four.q := by
  simp only [weightLog, neg_zero, zero_div, exp_zero, one_mul, q]
  exact le_sqrt_of_sq_le (by norm_num)

private lemma long_coeff :
    1.36240789 ≤ exp (-(square.weightLog false) / 2) * √four.q := by
  have h : 1.62018517 ≤ √four.q := le_sqrt_of_sq_le (by norm_num [q])
  apply le_trans (b := 0.84089641 * 1.62018517) (by norm_num)
  exact mul_le_mul inv_quarter h (by norm_num) (exp_pos _).le

private def value (t v w z : ℝ) : ℝ :=
  0.54638*t + 0.106*v + 0.1957*w + 0.2762*z

private lemma value_le {t u v w z j : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (he : t = 4*u+5*v+6*w+7*z)
    (c4 : 0.54638 ≤ j) (c5 : v = 0 ∨ 0.56758 ≤ j)
    (c6 : w = 0 ∨ 0.579 ≤ j) (c7 : z = 0 ∨ 0.58584 ≤ j) :
    value t v w z ≤ j*t := by
  have v5 : 0.56758*v ≤ j*v := by
    rcases c5 with hv'|h
    · simp [hv']
    · gcongr
  have w6 : 0.579*w ≤ j*w := by
    rcases c6 with hw'|h
    · simp [hw']
    · gcongr
  have z7 : 0.58584*z ≤ j*z := by
    rcases c7 with hz'|h
    · simp [hz']
    · gcongr
  rw [he]
  unfold value
  linarith only [mul_le_mul_of_nonneg_right c4 hu,v5,w6,z7,hw,hz]

private lemma tame_rate {t j r : ℝ} (ht : 4 ≤ t)
    (hr : 0 ≤ r) (hs : (r*t)^2 ≤ (t-1)*(2*t-(t-1)))
    (hj : j ≤ ((1.62018517 + 1.36240789)*r - 2)*8/13) :
    2 * (j*t) ≤
      score four.q (square.weightLog true) t (t-1) +
      score four.q (square.weightLog false) t (t-1) := by
  have hp : 0 ≤ t := by linarith
  have hb := le_sqrt_of_sq_le hs
  have sn := mul_le_mul short_coeff hb (mul_nonneg hr hp) (by positivity)
  have ln := mul_le_mul long_coeff hb (mul_nonneg hr hp) (by positivity)
  unfold score
  simp only [show four.q - 1 = 13/8 by norm_num [q]]
  linarith only [sn, ln, mul_le_mul_of_nonneg_right hj hp]

private lemma tame_value {t u v w z : ℕ} (he : t = 4*u+5*v+6*w+7*z)
    (ht : 4 ≤ t) :
    2 * value t v w z ≤
      score four.q (square.weightLog true) t (t-1) +
      score four.q (square.weightLog false) t (t-1) := by
  have he' : (t : ℝ) = 4*u+5*v+6*w+7*z := by exact_mod_cast he
  have ht' : 4 ≤ (t : ℝ) := by exact_mod_cast ht
  have step (j : ℝ) := value_le (j := j) (Nat.cast_nonneg u) (Nat.cast_nonneg v)
    (Nat.cast_nonneg w) (Nat.cast_nonneg z) he'
  rcases (show t = 4 ∨ t = 5 ∨ t = 6 ∨ 7 ≤ t by omega) with h|h|h|h
  · have hv : v = 0 := by omega
    have hw : w = 0 := by omega
    have hz : z = 0 := by omega
    apply le_trans (mul_le_mul_of_nonneg_left
      (step 0.54638 (le_refl _) (Or.inl (by simp [hv])) (Or.inl (by simp [hw]))
        (Or.inl (by simp [hz]))) (by norm_num))
    exact tame_rate (r := 0.96824583) ht' (by norm_num) (by norm_num [h]) (by norm_num)
  · have hw : w = 0 := by omega
    have hz : z = 0 := by omega
    apply le_trans (mul_le_mul_of_nonneg_left
      (step (j := 0.56758) (by norm_num) (by right; norm_num) (Or.inl (by simp [hw]))
        (Or.inl (by simp [hz]))) (by norm_num))
    exact tame_rate (r := 0.97979589) ht' (by norm_num) (by norm_num [h]) (by norm_num)
  · have hz : z = 0 := by omega
    apply le_trans (mul_le_mul_of_nonneg_left
      (step (j := 0.579) (by norm_num) (by right; norm_num) (by right; norm_num)
        (Or.inl (by simp [hz]))) (by norm_num))
    exact tame_rate (r := 0.98601329) ht' (by norm_num) (by norm_num [h]) (by norm_num)
  · apply le_trans (mul_le_mul_of_nonneg_left
      (step (j := 0.58584) (by norm_num) (by right; norm_num) (by right; norm_num)
        (by right; norm_num)) (by norm_num))
    refine tame_rate (r := 0.98974331) ht' (by norm_num) ?_ (by norm_num)
    have low : 7 ≤ (t : ℝ) := by exact_mod_cast h
    nlinarith only [low]

def penaltyBits (T : ℕ) : ℕ :=
  if 256 ∣ T then 164 else if 128 ∣ T then 125 else if 64 ∣ T then 138
    else if 32 ∣ T then 103 else if 2 ∣ T then 124 else 0

def penaltyBits2 (T : ℕ) : ℕ :=
  if 256 ∣ T then 164 else if 128 ∣ T then 134 else if 64 ∣ T then 138
    else if 32 ∣ T then 120 else if 2 ∣ T then 125 else 0

private lemma bit_monotone (T : ℕ) : penaltyBits T ≤ penaltyBits2 T := by
  unfold penaltyBits penaltyBits2
  split_ifs <;> omega

private def stepBits (t : ℕ) : ℕ :=
  if 8 ≤ t then 164 else if 7 ≤ t then 134 else if 6 ≤ t then 138
    else if 5 ≤ t then 120 else if 1 ≤ t then 125 else 0

private lemma penaltyBits2_eq {T : ℕ} (h : 0 < T) :
    penaltyBits2 T = stepBits (T.factorization 2) := by
  unfold penaltyBits2 stepBits
  simp only [← Nat.prime_two.pow_dvd_iff_le_factorization h.ne']
  norm_num

private def localBonus (t : ℕ) : ℝ := (stepBits t : ℝ) / 151

private def shortDepth (t : ℕ) : ℝ := if t = 6 then (t:ℝ)-3-1/2 else (t:ℝ)-4

private def shortScale (t : ℕ) : ℝ := if t = 5 then 1.8125 else (t:ℝ)-3
private def longDepth (t : ℕ) : ℝ := if t = 5 ∨ t = 7 then (t:ℝ)-2-1/2 else (t:ℝ)-3

private lemma dyadic_step {t : ℕ} {r s x : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (sr : r^2 ≤ shortDepth t*(2*shortScale t-shortDepth t))
    (ss : s^2 ≤ longDepth t*(2*(t-2)-longDepth t))
    (h : 2*x ≤ 5+((1.62018517*r-shortScale t)+(1.36240789*s-(t-2)))*16/13) :
    2 * (x - 1) ≤
      3 + score four.q (square.weightLog true) (shortScale t) (shortDepth t) +
      score four.q (square.weightLog false) (t-2) (longDepth t) := by
  have sn := mul_le_mul short_coeff (le_sqrt_of_sq_le sr) hr (by positivity)
  have ln := mul_le_mul long_coeff (le_sqrt_of_sq_le ss) hs (by positivity)
  unfold score
  simp only [show four.q - 1 = 13/8 by norm_num [q]]
  linarith only [sn,ln,h]

set_option maxHeartbeats 700000 in
private lemma dyadic_value {t u v w z : ℕ} (he : t = 4*u+5*v+6*w+7*z)
    (ht : 5 ≤ t) :
    2 * (value t v w z + localBonus t - 1) ≤
      3 + score four.q (square.weightLog true) (shortScale t) (shortDepth t) +
      score four.q (square.weightLog false) (t-2) (longDepth t) := by
  by_cases large : 14 ≤ t
  · have he' : (t : ℝ) = 4*u+5*v+6*w+7*z := by exact_mod_cast he
    have ht' : 14 ≤ (t : ℝ) := by exact_mod_cast large
    have hi := value_le (j := 0.58584) (Nat.cast_nonneg u) (Nat.cast_nonneg v)
      (Nat.cast_nonneg w) (Nat.cast_nonneg z) he' (by norm_num)
      (by right; norm_num) (by right; norm_num) (by right; norm_num)
    have d : shortDepth t = t - (4:ℝ) := by simp [shortDepth,show t ≠ 6 by omega]
    refine dyadic_step (r := (t:ℝ)-14+10.954451) (s := (t:ℝ)-14+11.958260)
      (by linarith only [ht']) (by linarith only [ht']) (by simp [shortScale,show t ≠ 5 by omega,d]; nlinarith only [ht'])
      (by simp [longDepth,show t ≠ 5 by omega,show t ≠ 7 by omega]; nlinarith only [ht']) ?_
    simp [localBonus,stepBits,show 8 ≤ t by omega,shortScale,show t ≠ 5 by omega]
    linarith only [hi,ht']
  interval_cases t
  · have bound : 1060*v + 1957*w + 2762*z ≤ 1060 := by omega
    have hi : 1060*(v:ℝ) + 1957*w + 2762*z ≤ 1060 := by exact_mod_cast bound
    refine dyadic_step (r := 1.6201851) (s := 2.9580398)
      (by norm_num) (by norm_num) (by norm_num [shortDepth,shortScale]) (by norm_num [longDepth]) ?_
    norm_num [value,localBonus,stepBits,shortScale]
    linarith only [hi]
  · have bound : 1060*v + 1957*w + 2762*z ≤ 1957 := by omega
    have hi : 1060*(v:ℝ) + 1957*w + 2762*z ≤ 1957 := by exact_mod_cast bound
    refine dyadic_step (r := 2.958039) (s := 3.872983)
      (by norm_num) (by norm_num) (by norm_num [shortDepth,shortScale]) (by norm_num [longDepth]) ?_
    norm_num [value,localBonus,stepBits,shortScale]
    linarith only [hi]
  · have bound : 1060*v + 1957*w + 2762*z ≤ 2762 := by omega
    have hi : 1060*(v:ℝ) + 1957*w + 2762*z ≤ 2762 := by exact_mod_cast bound
    refine dyadic_step (r := 3.872983) (s := 4.9749371)
      (by norm_num) (by norm_num) (by norm_num [shortDepth,shortScale]) (by norm_num [longDepth]) ?_
    norm_num [value,localBonus,stepBits,shortScale]
    linarith only [hi]
  · have bound : 1060*v + 1957*w + 2762*z ≤ 0 := by omega
    have hi : 1060*(v:ℝ) + 1957*w + 2762*z ≤ 0 := by exact_mod_cast bound
    refine dyadic_step (r := 4.898979) (s := 5.916079)
      (by norm_num) (by norm_num) (by norm_num [shortDepth,shortScale]) (by norm_num [longDepth]) ?_
    norm_num [value,localBonus,stepBits,shortScale]
    linarith only [hi]
  · have bound : 1060*v + 1957*w + 2762*z ≤ 1060 := by omega
    have hi : 1060*(v:ℝ) + 1957*w + 2762*z ≤ 1060 := by exact_mod_cast bound
    refine dyadic_step (r := 5.916079) (s := 6.928203)
      (by norm_num) (by norm_num) (by norm_num [shortDepth,shortScale]) (by norm_num [longDepth]) ?_
    norm_num [value,localBonus,stepBits,shortScale]
    linarith only [hi]
  · have bound : 1060*v + 1957*w + 2762*z ≤ 2120 := by omega
    have hi : 1060*(v:ℝ) + 1957*w + 2762*z ≤ 2120 := by exact_mod_cast bound
    refine dyadic_step (r := 6.928203) (s := 7.937253)
      (by norm_num) (by norm_num) (by norm_num [shortDepth,shortScale]) (by norm_num [longDepth]) ?_
    norm_num [value,localBonus,stepBits,shortScale]
    linarith only [hi]
  · have bound : 1060*v + 1957*w + 2762*z ≤ 3017 := by omega
    have hi : 1060*(v:ℝ) + 1957*w + 2762*z ≤ 3017 := by exact_mod_cast bound
    refine dyadic_step (r := 7.937253) (s := 8.944271)
      (by norm_num) (by norm_num) (by norm_num [shortDepth,shortScale]) (by norm_num [longDepth]) ?_
    norm_num [value,localBonus,stepBits,shortScale]
    linarith only [hi]
  · have bound : 1060*v + 1957*w + 2762*z ≤ 3914 := by omega
    have hi : 1060*(v:ℝ) + 1957*w + 2762*z ≤ 3914 := by exact_mod_cast bound
    refine dyadic_step (r := 8.944271) (s := 9.949874)
      (by norm_num) (by norm_num) (by norm_num [shortDepth,shortScale]) (by norm_num [longDepth]) ?_
    norm_num [value,localBonus,stepBits,shortScale]
    linarith only [hi]
  · have bound : 1060*v + 1957*w + 2762*z ≤ 4719 := by omega
    have hi : 1060*(v:ℝ) + 1957*w + 2762*z ≤ 4719 := by exact_mod_cast bound
    refine dyadic_step (r := 9.949874) (s := 10.954451)
      (by norm_num) (by norm_num) (by norm_num [shortDepth,shortScale]) (by norm_num [longDepth]) ?_
    norm_num [value,localBonus,stepBits,shortScale]
    linarith only [hi]

private lemma dyadic_four :
    2 * (0.54638*4 + 125/151 - 1) ≤
      3 + score four.q (square.weightLog true) 0.90625 (1/2) +
      score four.q (square.weightLog false) 1.428 1 := by
  have hs : 0.8100925 ≤ √((1/2:ℝ)*(2*0.90625-1/2)) := le_sqrt_of_sq_le (by norm_num)
  have a := mul_le_mul short_coeff hs (by norm_num) (by positivity)
  have h : 1.3623509 ≤ √((1:ℝ)*(2*1.428-1)) := le_sqrt_of_sq_le (by norm_num)
  have b := mul_le_mul long_coeff h (by norm_num) (by positivity)
  unfold score
  simp only [show four.q - 1 = 13/8 by norm_num [q]]
  linarith only [a,b]

private def Permitted (p v w z : ℕ) (r : ℝ) : Prop :=
  r=0 ∨ (p=3 ∧ 0<w ∧ r=23/151) ∨ (p=5 ∧ 0<v ∧ r=28/151) ∨ (p=7 ∧ 0<z ∧ r=19/151)

private lemma large_reward {t u v w z p : ℕ} {r : ℝ}
    (he : t = 4*u+5*v+6*w+7*z) (ht : 9 ≤ t) (hr : Permitted p v w z r) :
    2 * (value t v w z + r) ≤
      score four.q (square.weightLog true) t (t-1) +
      score four.q (square.weightLog false) t (t-1) := by
  have ht' : 9 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht4 : 4 ≤ (t:ℝ) := by linarith only [ht']
  by_cases big : 12 ≤ t
  · have ht12 : 12 ≤ (t:ℝ) := by exact_mod_cast big
    have he' : (t:ℝ) = 4*u+5*v+6*w+7*z := by exact_mod_cast he
    have z0 := Nat.cast_nonneg (α:=ℝ) z
    have v0 := Nat.cast_nonneg (α:=ℝ) v
    have w0 := Nat.cast_nonneg (α:=ℝ) w
    have u0 := Nat.cast_nonneg (α:=ℝ) u
    have lim : 151*r ≤ 22+6*((v:ℝ)+w) := by
      rcases hr with rfl|⟨_,a,rfl⟩|⟨_,a,rfl⟩|⟨_,_,rfl⟩
      · linarith only [v0,w0]
      · linarith only [v0,show 1 ≤ (w:ℝ) by exact_mod_cast a]
      · linarith only [w0,show 1 ≤ (v:ℝ) by exact_mod_cast a]
      · linarith only [v0,w0]
    have h : value t v w z + r ≤ 0.59828*t := by
      unfold value
      linarith only [he',z0,v0,w0,u0,lim,ht12]
    apply le_trans (mul_le_mul_of_nonneg_left h (by norm_num))
    exact tame_rate (r:=0.99652172) ht4 (by norm_num)
      (by nlinarith only [ht12]) (by norm_num)
  · have lim : r ≤ 28/151 := by
      rcases hr with rfl|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> norm_num
    have small : 10600*v + 19570*w + 27620*z + 18544 ≤ 4692*t := by
      interval_cases t <;> omega
    have s : 10600*(v:ℝ) + 19570*w + 27620*z + 18544 ≤ 4692*t := by
      exact_mod_cast small
    have h : value t v w z + r ≤ 0.5933*t := by
      unfold value
      linarith only [s,lim]
    apply le_trans (mul_le_mul_of_nonneg_left h (by norm_num))
    exact tame_rate (r:=0.99380798) ht4 (by norm_num)
      (by nlinarith only [ht']) (by norm_num)

private lemma full_rate {t : ℝ} (ht : 0 ≤ t) :
    2 * (0.60467*t) ≤ score four.q (square.weightLog true) t t +
      score four.q (square.weightLog false) t t := by
  have b : t ≤ √(t*(2*t-t)) := le_sqrt_of_sq_le (by ring_nf; exact le_rfl)
  have s := mul_le_mul short_coeff b ht (by positivity)
  have l := mul_le_mul long_coeff b ht (by positivity)
  unfold score
  simp only [show four.q - 1 = 13/8 by norm_num [q]]
  linarith only [s,l,ht]

private lemma tame_reward {t u v w z p : ℕ} {r : ℝ}
    (he : t = 4*u+5*v+6*w+7*z) (ht : 4 ≤ t) (hr : Permitted p v w z r) :
    ∃ d : ℝ, (d=t-1 ∨ (d=t ∧ p ∣ t)) ∧
      2 * (value t v w z + r) ≤
      score four.q (square.weightLog true) t d +
      score four.q (square.weightLog false) t d := by
  by_cases big : 9 ≤ t
  · exact ⟨_, Or.inl rfl, large_reward he big hr⟩
  by_cases no : r = 0
  · exact ⟨_, Or.inl rfl, by simpa [no] using tame_value he ht⟩
  have both : p ∣ t ∧ value t v w z + r ≤ 0.60467*t := by
    rcases hr with h|⟨rfl,a,rfl⟩|⟨rfl,a,rfl⟩|⟨rfl,a,rfl⟩
    · exact (no h).elim
    · have hu : u=0 := by omega
      have hv : v=0 := by omega
      have hw : w=1 := by omega
      have hz : z=0 := by omega
      norm_num [value,he,hu,hv,hw,hz]
    · have hu : u=0 := by omega
      have hv : v=1 := by omega
      have hw : w=0 := by omega
      have hz : z=0 := by omega
      norm_num [value,he,hu,hv,hw,hz]
    · norm_num [value,show t=7 by omega,show v=0 by omega,show w=0 by omega,show z=1 by omega]
  exact ⟨_,Or.inr ⟨rfl,both.1⟩,
    (mul_le_mul_of_nonneg_left both.2 (by norm_num)).trans (full_rate (Nat.cast_nonneg t))⟩

private def enriched (t v w z j k : ℝ) : ℝ :=
  value t v w z + (53/151)*j + (42/151)*k

private lemma extra_gain {t u v w z j k : ℕ}
    (he : t = 4*u+5*v+6*w+7*z) (ht : 4 ≤ t)
    (hjk : 2*j+k ≤ u) (hvw : k ≤ v+w+z) :
    2 * enriched t v w z j k ≤
      score four.q (square.weightLog true) t (t-1) +
      score four.q (square.weightLog false) t (t-1) := by
  by_cases none : j+k = 0
  · simpa [enriched,show j=0 by omega,show k=0 by omega] using tame_value he ht
  have he' : (t : ℝ) = 4*u+5*v+6*w+7*z := by exact_mod_cast he
  have ht' : 4 ≤ (t : ℝ) := by exact_mod_cast ht
  have h₁ : 2*(j:ℝ)+k ≤ u := by exact_mod_cast hjk
  have h₂ : (k:ℝ) ≤ v+w+z := by exact_mod_cast hvw
  have ht8 : 8 ≤ t := by omega
  have step {a r : ℝ} (hr : 0 ≤ r)
      (hs : (r*t)^2 ≤ ((t:ℝ)-1)*(2*t-(t-1)))
      (ha : a ≤ ((1.62018517 + 1.36240789)*r - 2)*8/13)
      (h : enriched t v w z j k ≤ a*t) :=
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans
      (tame_rate ht' hr hs ha)
  have nonneg (x : ℕ) : 0 ≤ (x:ℝ) := Nat.cast_nonneg x
  rcases (show t = 8 ∨ t = 9 ∨ t = 10 ∨ 11 ≤ t by omega) with h|h|h|h
  · refine step (a:=0.59027) (r:=0.99215674) (by norm_num) (by norm_num [h]) (by norm_num) ?_
    have hk : (k:ℝ) = 0 := by exact_mod_cast (show k = 0 by omega)
    unfold enriched value
    linarith only [he',h₁,hk,nonneg u,nonneg v,nonneg w,nonneg z,nonneg j]
  · refine step (a:=0.5933) (r:=0.99380798) (by norm_num) (by norm_num [h]) (by norm_num) ?_
    have hk : (k:ℝ) ≤ v := by exact_mod_cast (show k ≤ v by omega)
    unfold enriched value
    linarith only [he',h₁,hk,nonneg u,nonneg v,nonneg w,nonneg z,nonneg j,nonneg k]
  · refine step (a:=0.59547) (r:=0.99498743) (by norm_num) (by norm_num [h]) (by norm_num) ?_
    have hk : (k:ℝ) ≤ v+w := by exact_mod_cast (show k ≤ v+w by omega)
    unfold enriched value
    linarith only [he',h₁,hk,nonneg u,nonneg v,nonneg w,nonneg z,nonneg j,nonneg k]
  · have hh : 11 ≤ (t : ℝ) := by exact_mod_cast h
    refine step (a:=0.59707) (r:=0.99585919) (by norm_num)
      (by nlinarith only [hh]) (by norm_num) ?_
    unfold enriched value
    linarith only [he',h₁,h₂,nonneg u,nonneg v,nonneg w,nonneg z,nonneg j,nonneg k]

/-- At each prime use at most one of the two lower estimates for the gain. -/
private def Grant (p u v w z : ℕ) (r : ℝ) : Prop :=
  Permitted p v w z r ∨ ∃ j k : ℕ, 2*j+k ≤ u ∧ k ≤ v+w+z ∧
    (p=2 → j=0 ∧ k=0) ∧ r=(53/151)*j + (42/151)*k

private lemma grant_rate {t u v w z p : ℕ} {r : ℝ}
    (he : t = 4*u+5*v+6*w+7*z) (ht : 4 ≤ t) (hr : Grant p u v w z r) :
    ∃ d : ℝ, (d=t-1 ∨ (d=t ∧ p ∣ t)) ∧
      2 * (value t v w z + r) ≤
      score four.q (square.weightLog true) t d +
      score four.q (square.weightLog false) t d := by
  rcases hr with yes|⟨j,k,hj,hk,_,rfl⟩
  · exact tame_reward he ht yes
  · exact ⟨_,Or.inl rfl, by simpa only [enriched,add_assoc] using extra_gain he ht hj hk⟩

private lemma local_active {p : Nat.Primes} {t u v w z : ℕ}
    (he : t = 4*u+5*v+6*w+7*z) (ht : 4 ≤ t)
    {l : ℝ} (hl : Grant p.val u v w z l) :
    ∃ G : Bool → ℝ,
      (∀ (b : Bool) (x : PadicAlgCl p.val),
        JExact (x-ε b) (t-square.wild p.val) (t-square.wild p.val-1) →
        (p.val ∣ t → JBound (x^2 - 1) t t) →
        (p.val=2 → t=5 ∨ t=7 → ∀ w, square.Root w → JBound (w*(x^2 - 1)) t (t-1/2)) →
        Good square p four.q x (G b)) ∧
      2 * (value t v w z + l + localBonus t*square.wild p.val - square.wild p.val) ≤
      G true + G false := by
  have ht' : 4 ≤ (t : ℝ) := by exact_mod_cast ht
  by_cases h2 : p.val = 2
  · have hw : square.wild p.val = 1 := by simp [wild,n,h2]
    have hd : square.vd p.val = 1 := hw
    have l0 : l = 0 := by
      rcases hl with h|⟨j,k,_,_,ho,rfl⟩
      case inr =>
        obtain ⟨a,b⟩ := ho h2
        simp [a,b]
      rcases h with h|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
      · exact h
      all_goals omega
    rw [hw,l0,add_zero]
    have hv : square.vd p.val < (t:ℝ)-1-square.wild p.val := by
      rw [hw,hd]
      linarith
    rcases (show t = 4 ∨ 5 ≤ t by omega) with h|h
    · have hy : v = 0 := by omega
      have hz : w = 0 := by omega
      have hz' : z = 0 := by omega
      refine ⟨fun b => bif b then 2 + score four.q (square.weightLog true) 0.90625 (1/2) else
        1 + score four.q (square.weightLog false) 1.428 1, ?_, ?_⟩
      · intro b x hx htight oddJet
        cases b
        · apply good_of_local
          refine Local.active false 1.428 1 hx.bound hv ?_ ?_ (by norm_num) (by norm_num) ?_
          all_goals norm_num [depth,vf,hd,hw,h]
        · have g := good_short_opt (p := p) (q := four.q) (c:=0.90625) h2 ht'
            (by norm_num [h]) (by norm_num [h]) hx
            (htight (by rw [h2,h]; decide))
          norm_num [h] at g ⊢
          exact g
      · simp only [value,h,hy,hz,hz',Nat.cast_zero,Nat.cast_ofNat,Bool.cond_true,Bool.cond_false]
        norm_num [localBonus,stepBits]
        linarith only [dyadic_four]
    · have ht5 : 5 ≤ (t:ℝ) := by exact_mod_cast h
      refine ⟨fun b => bif b then
        2 + score four.q (square.weightLog true) (shortScale t) (shortDepth t) else
        1 + score four.q (square.weightLog false) (t-2) (longDepth t), ?_, ?_⟩
      · intro b x hx htight oddJet
        cases b
        · by_cases odd : t=5 ∨ t=7
          · simpa [longDepth,odd] using good_long (p:=p) (q:=four.q) h2 ht5 hx (oddJet h2 odd)
          · apply good_of_local
            refine Local.active false (t-2) (t-3) hx.bound hv ?_ ?_ ?_ ?_ ?_
            all_goals simp [depth,vf,hd,hw,longDepth,odd]
            all_goals linarith
        · by_cases six : t = 6
          · simpa [shortScale,shortDepth,six] using good_short (p:=p) (q:=four.q) h2 ht' hx
              (htight (by rw [h2,six]; decide))
          · apply good_of_local
            refine Local.active true (shortScale t) (t-4) hx.bound hv ?_ ?_ ?_ ?_ ?_
            all_goals simp [depth,vf,hd,hw,shortDepth,six]
            all_goals by_cases five : t = 5 <;> norm_num [shortScale,five] <;> linarith
      · simp only [Bool.cond_true,Bool.cond_false]
        linarith only [dyadic_value he h]
  · have hw : square.wild p.val = 0 := by simp [wild,n,h2]
    have hd : square.vd p.val = 0 := hw
    rw [hw]
    obtain ⟨d,how,net⟩ := grant_rate he ht hl
    refine ⟨fun b => score four.q (square.weightLog b) t d, ?_, ?_⟩
    · intro b x hx tight _
      rcases how with rfl|⟨rfl,hpt⟩
      · apply good_of_local
        refine Local.active b t (t-1) hx.bound ?_ ?_ ?_ ?_ ?_ ?_
        all_goals cases b <;> simp [depth,vf,hd,hw] <;> linarith
      · rw [sub_zero] at hx
        exact good_tame h2 ht' b hx (tight hpt)
    · simpa only [mul_zero,add_zero,sub_zero] using net

private lemma local_pair {p : Nat.Primes} {t u v w z : ℕ}
    (he : t = 4*u+5*v+6*w+7*z) (ht : 4 ≤ t)
    {l : ℝ} (hl : Grant p.val u v w z l) {r : PadicAlgCl p.val}
    (close : JExact (r^2 - 1) t (t-1)) (tight : p.val ∣ t → JBound (r^2 - 1) t t)
    (oddJet : p.val=2 → t=5 ∨ t=7 → ∀ w, square.Root w → JBound (w*(r^2 - 1)) t (t-1/2)) :
    ∃ a b, Good square p four.q r a ∧ Good square p four.q (-r) b ∧
      2 * (value t v w z + l + localBonus t*square.wild p.val - square.wild p.val) ≤
      a + b := by
  obtain ⟨G,good,total⟩ := local_active (p := p) he ht hl
  have ht' : 4 ≤ (t:ℝ) := by exact_mod_cast ht
  have tv : VExact p.val (2 : PadicAlgCl p.val) (square.wild p.val) := VExact.two
  rcases close.peel_sq_one tv (by linarith [tv.two_le])
      (by linarith [tv.two_le]) with ⟨e,_⟩|⟨e,_⟩
  · exact ⟨_, _, good true r e tight oddJet,
      good false (-r) (by simpa [ε, sub_eq_add_neg, add_comm] using e.neg)
        (by simpa using tight) (by simpa using oddJet), total⟩
  · rw [add_comm (G true)] at total
    exact ⟨_, _, good false r (by simpa [ε] using e) tight oddJet,
      good true (-r) (by simpa [ε, sub_eq_add_neg, add_comm] using e.neg)
        (by simpa using tight) (by simpa using oddJet), total⟩

variable {T A B U V W Z : ℕ}

private lemma order_sum (p : Nat.Primes) (h : Z^7 * W^6 * V^5 * U^4 = T)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z) :
    T.factorization p.val = 4 * U.factorization p.val + 5 * V.factorization p.val +
      6 * W.factorization p.val + 7 * Z.factorization p.val := by
  rw [← h, Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply]
  omega

private def ν (p : Nat.Primes) (X : ℕ) : ℝ := X.factorization p.val

private def reward (V W Z : ℕ) (p : Nat.Primes) : ℝ :=
  (if p.val=3 then if 3 ∣ W then 23/151 else 0 else 0) +
  (if p.val=5 then if 5 ∣ V then 28/151 else 0 else 0) +
  (if p.val=7 then if 7 ∣ Z then 19/151 else 0 else 0)

def credit (V W Z : ℕ) : ℝ :=
  (if 3 ∣ W then 23/151 else 0)*log 3 +
  (if 5 ∣ V then 28/151 else 0)*log 5 +
  (if 7 ∣ Z then 19/151 else 0)*log 7

def extraBits (V W Z : ℕ) : ℕ :=
  (if 3 ∣ W then 36 else 0) + (if 5 ∣ V then 65 else 0) + (if 7 ∣ Z then 53 else 0)

private lemma log_power_comparison {p a b : ℕ} (_hp : 0 < p) (hh : 2^a ≤ p^b) :
    a*log 2 ≤ b*log p := by
  rw [← log_pow,← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast hh)

theorem credit_lower (V W Z : ℕ) :
    extraBits V W Z * log 2 ≤ 151 * credit V W Z := by
  have h3 := log_power_comparison (p:=3) (a:=36) (b:=23) (by decide) (by decide)
  have h5 := log_power_comparison (p:=5) (a:=65) (b:=28) (by decide) (by decide)
  have h7 := log_power_comparison (p:=7) (a:=53) (b:=19) (by decide) (by decide)
  push_cast at h3 h5 h7
  unfold extraBits credit
  split_ifs <;> push_cast <;> linarith only [h3,h5,h7]

private lemma reward_sum (V W Z : ℕ) :
    HasPrimeSum (reward V W Z) (credit V W Z) := by
  unfold reward credit
  simpa only [Nat.cast_ofNat] using
    (((HasPrimeSum.single (p:=3) (by decide) (if 3 ∣ W then 23/151 else 0)).add
      (HasPrimeSum.single (p:=5) (by decide) (if 5 ∣ V then 28/151 else 0))).add
      (HasPrimeSum.single (p:=7) (by decide) (if 7 ∣ Z then 19/151 else 0)))

private lemma reward_ok (p : Nat.Primes) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z) :
    Permitted p.val (V.factorization p.val) (W.factorization p.val) (Z.factorization p.val)
      (reward V W Z p) := by
  by_cases h3 : p.val = 3
  · have w : 3 ∣ W → 0 < W.factorization 3 :=
      (show Nat.Prime 3 by decide).factorization_pos_of_dvd hw.ne'
    by_cases hh : 3 ∣ W
    · exact Or.inr (Or.inl ⟨h3, by rw [h3]; exact w hh, by simp [reward,h3,hh]⟩)
    · exact Or.inl (by simp [reward,h3,hh])
  by_cases h5 : p.val = 5
  · have v : 5 ∣ V → 0 < V.factorization 5 :=
      (show Nat.Prime 5 by decide).factorization_pos_of_dvd hv.ne'
    by_cases hh : 5 ∣ V
    · exact Or.inr (Or.inr (Or.inl ⟨h5, by rw [h5]; exact v hh, by simp [reward,h5,hh]⟩))
    · exact Or.inl (by simp [reward,h5,hh])
  by_cases h7 : p.val = 7
  · have z : 7 ∣ Z → 0 < Z.factorization 7 :=
      (show Nat.Prime 7 by decide).factorization_pos_of_dvd hz.ne'
    by_cases hh : 7 ∣ Z
    · exact Or.inr (Or.inr (Or.inr ⟨h7, by rw [h7]; exact z hh, by simp [reward,h7,hh]⟩))
    · exact Or.inl (by simp [reward,h7,hh])
  exact Or.inl (by simp [reward,h3,h5,h7])

private def bonus (T : ℕ) : ℝ := (penaltyBits2 T : ℝ)/151

private def tariff (T V W Z : ℕ) (g : Nat.Primes → ℝ) (p : Nat.Primes) : ℝ :=
  value (ν p T) (ν p V) (ν p W) (ν p Z) + g p + bonus T * square.wild p.val - square.wild p.val

private lemma tariff_sum (T V W Z : ℕ) {g : Nat.Primes → ℝ} {s : ℝ} (hs : HasPrimeSum g s) :
    HasPrimeSum (tariff T V W Z g)
      (value (log T) (log V) (log W) (log Z) + s + bonus T * log 2 - log 2) := by
  have f := HasPrimeSum.factorization
  exact (((((((f T).const_mul 0.54638).add ((f V).const_mul 0.106)).add
    ((f W).const_mul 0.1957)).add ((f Z).const_mul 0.2762)).add hs).add
    (HasPrimeSum.two.const_mul (bonus T))).sub HasPrimeSum.two

private lemma ν_min (p : Nat.Primes) (h : PrimitiveSum T A B) :
    min (ν p A) (ν p B) = 0 := by
  unfold ν
  rw [← Nat.cast_min]
  change ((((A.factorization ⊓ B.factorization) : ℕ →₀ ℕ) p.val : ℕ) : ℝ) = 0
  rw [← Nat.factorization_gcd h.b_pos.ne' h.c_pos.ne', h.bc.gcd_eq_one]
  simp

private lemma pays (p : Nat.Primes) (ha : 0 < A) {X : ℤ} (hx : X.natAbs = A)
    (fa : Full 4 A) :
    four.Pays (X : PadicAlgCl p.val) (ν p A) 0 := by
  have ne : X ≠ 0 := by omega
  have one : JExact (X : PadicAlgCl p.val) (ν p A) (ν p A - 1) := by
    rw [ν, Nat.factorization_def A p.property, ← hx]
    exact .intCast ne
  refine ⟨Nat.cast_nonneg _, one, ?_⟩
  by_cases hd : p.val ∣ A
  · have h4 : 4 ≤ ν p A := by unfold ν; exact_mod_cast fa p.val p.property hd
    apply one.mono
    rw [d_four]
    linarith
  · have hh : ν p A = 0 := by simp [ν, Nat.factorization_eq_zero_of_not_dvd hd]
    simpa [hh] using (JBound.intCast X).exact one.val

private lemma dyad_active {p : Nat.Primes} (h : 0 < T) :
    bonus T * square.wild p.val = localBonus (T.factorization p.val) * square.wild p.val := by
  by_cases hp : p.val = 2
  · simp [hp,bonus,localBonus,penaltyBits2_eq h]
  · simp [wild,n,hp]

private lemma dyad_nonzero {p : Nat.Primes} (h : 0 < T)
    (ht : T.factorization p.val = 0) : bonus T * square.wild p.val = 0 := by
  rw [dyad_active h, ht]
  simp [localBonus,stepBits]

private lemma finite_bound (p : Nat.Primes) {X Y : ℤ}
    (h : PrimitiveSum T A B) (fA : Full 4 A) (fB : Full 4 B)
    (hX : X.natAbs = A) (hY : Y.natAbs = B) (hE : X-Y=T)
    (he : T.factorization p.val = 4 * U.factorization p.val + 5 * V.factorization p.val +
      6 * W.factorization p.val + 7 * Z.factorization p.val)
    {g : Nat.Primes → ℝ}
    (hl : Grant p.val (U.factorization p.val) (V.factorization p.val) (W.factorization p.val) (Z.factorization p.val)
      (g p))
    {r : PadicAlgCl p.val} (hr : r^2 = (X : PadicAlgCl p.val)/Y) :
    ∃ a b, Good square p four.q r a ∧ Good square p four.q (-r) b ∧
      2 * tariff T V W Z g p ≤ a + b := by
  have dx := pays p h.b_pos hX fA
  have dy := pays p h.c_pos hY fB
  have dt : JExact ((X : PadicAlgCl p.val) - (Y : PadicAlgCl p.val)) (ν p T) (ν p T - 1) := by
    rw [← Int.cast_sub, hE, Int.cast_natCast, ν, Nat.factorization_def T p.property]
    exact .natCast h.a_pos.ne'
  have cop := ν_min p h
  have low : T.factorization p.val = 0 ∨ 4 ≤ T.factorization p.val := by
    rcases (Nat.eq_zero_or_pos (U.factorization p.val)) with e | e
    · rcases (Nat.eq_zero_or_pos (V.factorization p.val)) with f | f
      · rcases (Nat.eq_zero_or_pos (W.factorization p.val)) with g | g
        · rcases (Nat.eq_zero_or_pos (Z.factorization p.val)) with j | j <;> omega
        · omega
      · omega
    · omega
  rcases low with ht|ht
  · have v : V.factorization p.val = 0 := by omega
    have w : W.factorization p.val = 0 := by omega
    have z : Z.factorization p.val = 0 := by omega
    have hz : ν p T = 0 := by simp [ν,ht]
    have inp : four.Input 4 0.54638 X Y 0 :=
      .mk dx dy cop dt (Or.inl hz) le_rfl (by simp [hz])
    obtain ⟨a,b,ha,hb,ge⟩ := inp.gain valid_four hr
    refine ⟨a,b,good_of_local ha,good_of_local hb,?_⟩
    rw [tariff, dyad_nonzero h.a_pos ht]
    have no : g p = 0 := by
      rcases hl with hl|⟨j,k,hj,_,_,eg⟩
      case inr => simp [eg,show j=0 by omega,show k=0 by omega]
      rcases hl with eq|⟨_,d,_⟩|⟨_,d,_⟩|⟨_,d,_⟩
      · exact eq
      all_goals omega
    simpa [value,ν,ht,v,w,z,no,loss,s,vd] using ge
  · have t4 : 4 ≤ ν p T := by unfold ν; exact_mod_cast ht
    have vy : ν p B = 0 := by
      by_cases eq : ν p A = ν p B
      · rwa [eq,min_self] at cop
      · have e := dx.one.val.sub_of_ne dy.one.val eq
        rw [cop] at e
        linarith only [t4, dt.val.unique e]
    have close : JExact (r^2 - 1) (ν p T) (ν p T - 1) := by
      have c := dt.div_loss dy.one
      rw [sub_div,div_self dy.one.val.ne,vy,sub_zero] at c
      rwa [hr]
    rw [tariff,dyad_active h.a_pos]
    refine local_pair he ht hl close ?_ ?_
    intro hd
    have htight := jet_cast (p:=p.val) (N:=T) (t:=T.factorization p.val)
      ((p.property.pow_dvd_iff_le_factorization h.a_pos.ne').mpr le_rfl)
      (by omega) hd
    have hY0 := dy.one.val
    rw [vy] at hY0
    have hc := htight.div ((JBound.intCast Y).exact hY0)
    rw [hr,← div_self dy.one.val.ne,← sub_div,← Int.cast_sub,hE,Int.cast_natCast]
    exact hc.mono (by simp) (by simp)
    intro h2 odd w hw
    have hh := jet_odd_cast (p:=p.val) (N:=T) (t:=T.factorization p.val) h2 hw
      ((p.property.pow_dvd_iff_le_factorization h.a_pos.ne').mpr le_rfl)
      (by omega) (by omega)
    have hY0 := dy.one.val
    rw [vy] at hY0
    have hc := hh.div ((JBound.intCast Y).exact hY0)
    rw [hr,← div_self dy.one.val.ne,← sub_div,← Int.cast_sub,hE,Int.cast_natCast,← mul_div_assoc]
    exact hc.mono (by simp) (le_min (by linarith) (by linarith))

private lemma frame {X Y : ℤ} (hX : X ≠ 0) (hY : Y ≠ 0) (hE : X ≠ Y)
    (ω : Qbar) :
    ∃ R : Finset Qbar, inverseStable ω R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧
      (∀ t : Qbar, t^2 = (X:Qbar)/Y → t ∈ R) ∧ R.card ≤ 4 := by
  classical
  let s := (X:Qbar)/Y
  let S := Polynomial.nthRootsFinset 2 s
  have hs (t : Qbar) : t ∈ S ↔ t^2 = s := Polynomial.mem_nthRootsFinset (by decide) s
  have sn : s ≠ 0 := div_ne_zero (by exact_mod_cast hX) (by exact_mod_cast hY)
  have se : s ≠ 1 := fun h => (by exact_mod_cast hE : (X : Qbar) ≠ Y)
    (by simpa using (div_eq_iff (by exact_mod_cast hY : (Y : Qbar) ≠ 0)).mp h)
  have hc : S.card ≤ 2 :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  let R := S ∪ S.image Inv.inv
  have mem (t : Qbar) : t ∈ R ↔ t^2 = s ∨ t^2 = s⁻¹ := by
    rw [show R = S ∪ S.image Inv.inv from rfl,Finset.mem_union,hs,Finset.mem_image]
    constructor
    · rintro (h|⟨u,hu,rfl⟩)
      · exact Or.inl h
      · exact Or.inr (by rw [inv_pow,(hs _).mp hu])
    · rintro (h|h)
      · exact Or.inl h
      · exact Or.inr ⟨t⁻¹,(hs _).mpr (by rw [inv_pow,h,inv_inv]),inv_inv _⟩
  refine ⟨R,?_,?_,fun t ht => (mem _).mpr (Or.inl ht),?_⟩
  · intro t ht σ
    have hx : σ s = s := by simp [s]
    rw [mem] at ht
    simp only [mem, ← map_pow, inv_pow]
    rcases ht with h|h <;> simp [h,hx]
  · intro t ht
    rw [mem] at ht
    refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> simp [sn,se,eq_comm] at ht
  · exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add hc (Finset.card_image_le.trans hc))

private lemma local_roots (p : Nat.Primes) {X Y : ℤ}
    (h : PrimitiveSum T A B) (fA : Full 4 A) (fB : Full 4 B)
    (hX : X.natAbs = A) (hY : Y.natAbs = B) (hE : X-Y=T)
    (he : T.factorization p.val = 4 * U.factorization p.val + 5 * V.factorization p.val +
      6 * W.factorization p.val + 7 * Z.factorization p.val)
    {g : Nat.Primes → ℝ}
    (hl : Grant p.val (U.factorization p.val) (V.factorization p.val) (W.factorization p.val) (Z.factorization p.val)
      (g p))
    {x y : Qbar} (hx : x^2 = X) (hy : y^2 = Y)
    (σ : Qbar →+* PadicAlgCl p.val) :
    ∃ d : Bool → ℝ,
      (∀ i : Bool, Good square p four.q (σ (bif i then x else -x) / σ y) (d i) ∧
        square.padMin (σ (bif i then x else -x)) (σ y) ≤ 0) ∧
      Fintype.card Bool * tariff T V W Z g p ≤ ∑ i : Bool,
        (d i + square.padMin (σ (bif i then x else -x)) (σ y)) := by
  have xa (i : Bool) :
      (σ (bif i then x else -x))^2 = X := by
    cases i <;> simp [← map_pow,hx]
  have yb : (σ y)^2 = Y := by rw [← map_pow,hy,map_intCast]
  obtain ⟨a,b,ha,hb,ge⟩ := finite_bound p h fA fB hX hY hE he hl
    (r := σ x / σ y) (by rw [div_pow,show (σ x)^2 = X from xa true,yb])
  have mn (i : Bool) :
      square.padMin (σ (bif i then x else -x)) (σ y) = 0 := by
    have vx := (pays p h.b_pos hX fA).one.val
    have vy := (pays p h.c_pos hY fB).one.val
    rw [← xa i] at vx
    rw [← yb] at vy
    rw [padMin,(vx.of_pow (by decide)).padVal,(vy.of_pow (by decide)).padVal,
      min_div_div_right (Nat.cast_nonneg _),ν_min p h,zero_div,mul_zero]
  refine ⟨fun i => bif i then a else b,fun i => ⟨?_,(mn i).le⟩,?_⟩
  · cases i
    · simpa [neg_div] using hb
    · exact ha
  · simpa only [mn, add_zero, Fintype.card_bool, Nat.cast_ofNat, Fintype.sum_bool,
      Bool.cond_true,Bool.cond_false] using ge

private lemma arch_root {X : ℤ} {x : Qbar} (hX : X.natAbs = A) (hx : x^2 = X)
    (σ : Qbar →+* ℂ) : ‖σ x‖ = √(A : ℝ) := by
  have h : ‖σ x‖ ^ 2 = (A : ℝ) := by
    rw [← norm_pow,← map_pow,hx,← hX]
    simp
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

private lemma strongEstimate (h : PrimitiveSum T A B) (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = T)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    {g : Nat.Primes → ℝ} {s : ℝ} (hsum : HasPrimeSum g s)
    (hvalid : ∀ p : Nat.Primes, Grant p.val (U.factorization p.val) (V.factorization p.val)
      (W.factorization p.val) (Z.factorization p.val) (g p)) :
    0.54638*log T + 0.106*log V + 0.1957*log W + 0.2762*log Z +
      s + ((penaltyBits2 T : ℝ)/151)*log 2 ≤
    max 9 (log (√(A:ℝ) + √(B:ℝ))) + 2.020 := by
  let top := max 9 (log (√(A:ℝ) + √(B:ℝ)))
  have ht := h.a_pos
  have ha := h.b_pos
  have hb := h.c_pos
  obtain ⟨X,Y,hX,hY,hE⟩ : ∃ X Y : ℤ, X.natAbs = A ∧ Y.natAbs = B ∧ X-Y=T := by
    rcases h.eqn with eq|eq|eq
    · exact ⟨A,-(B:ℤ),by omega⟩
    · exact ⟨A,B,by omega⟩
    · exact ⟨-(A:ℤ),-(B:ℤ),by omega⟩
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (X : Qbar) (show 0 < 2 by decide)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y : Qbar) (show 0 < 2 by decide)
  obtain ⟨ω,hω⟩ := square.exists_root Qbar
  obtain ⟨R,hs,hr,hm,hc⟩ := frame (X := X) (Y := Y) (by omega) (by omega) (by omega) ω
  let a (i : Bool) := bif i then x else -x
  let b (_ : Bool) := y
  have hg := tariff_sum T V W Z hsum
  have mem (i : Bool) : a i / b i ∈ R := by
    apply hm
    cases i <;> simp [a,b,div_pow,hx,hy]
  have glob := global_good @Spectral.inequality
  have net : primeSum (tariff T V W Z g) ≤ top + square.delta +
      max 0 (log ((square.n : ℝ) * R.card / 2) + budget four.q) := by
    refine glob square ω R a b four.q top _ _ hω hs hr mem four.one_lt_q
      hg.fin HasPrimeSum.zero.fin ?_ ?_ ?_
    · intro i σ
      rw [show (2:ℝ) / square.n = 1 by norm_num [n],rpow_one,rpow_one]
      apply le_max_of_le_right
      cases i <;> simp [a,b,arch_root hX hx σ,arch_root hY hy σ]
    · intro p σ
      exact local_roots p h fA fB hX hY hE (order_sum p hprod hu hv hw hz)
        (hvalid p) hx hy σ
    · rw [HasPrimeSum.zero.eq,add_zero]
      exact le_max_left ..
  have c_pos : 0 < R.card := Finset.card_pos.mpr ⟨_,mem true⟩
  have hlog : log ((square.n : ℝ) * R.card / 2) ≤ log (four.d * (1:ℕ)) := by
    rw [d_four]
    norm_num [n]
    gcongr
    exact_mod_cast hc
  have c := expense_four
  change square.delta + max 0 (log (four.d * (1:ℕ)) + budget four.q) + log 2 ≤ 2.020 at c
  rw [hg.eq] at net
  have hm' := max_le_max_left (0:ℝ) (add_le_add_left hlog (budget four.q))
  change value (log T) (log V) (log W) (log Z) + s + bonus T * log 2 ≤ top + 2.020
  linarith only [net,c,hm']

private lemma mainEstimate (h : PrimitiveSum T A B) (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = T)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    {g : Nat.Primes → ℝ} {s : ℝ} (hsum : HasPrimeSum g s)
    (hvalid : ∀ p : Nat.Primes, Grant p.val (U.factorization p.val) (V.factorization p.val)
      (W.factorization p.val) (Z.factorization p.val) (g p)) :
    0.54638*log T + 0.106*log V + 0.1957*log W + 0.2762*log Z +
      s + ((penaltyBits T : ℝ)/151)*log 2 ≤
    max 9 (log (√(A:ℝ) + √(B:ℝ))) + 2.020 := by
  have v := strongEstimate h fA fB hprod hu hv hw hz hsum hvalid
  have l : (penaltyBits T:ℝ) ≤ penaltyBits2 T := by exact_mod_cast bit_monotone T
  have w := mul_le_mul_of_nonneg_right l (by linarith only [log_two_gt_d9] : 0 ≤ log 2)
  linarith only [v,w]

theorem weighted (h : PrimitiveSum T A B) (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = T)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z) :
    0.54638*log T + 0.106*log V + 0.1957*log W + 0.2762*log Z +
      credit V W Z + ((penaltyBits T : ℝ)/151)*log 2 ≤
    max 9 (log (√(A:ℝ) + √(B:ℝ))) + 2.020 := by
  exact mainEstimate h fA fB hprod hu hv hw hz (reward_sum V W Z)
    (fun p => Or.inl (reward_ok p hv hw hz))

theorem weighted2 (h : PrimitiveSum T A B) (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = T)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z) :
    0.54638*log T + 0.106*log V + 0.1957*log W + 0.2762*log Z +
      credit V W Z + ((penaltyBits2 T : ℝ)/151)*log 2 ≤
    max 9 (log (√(A:ℝ) + √(B:ℝ))) + 2.020 := by
  exact strongEstimate h fA fB hprod hu hv hw hz (reward_sum V W Z)
    (fun p => Or.inl (reward_ok p hv hw hz))

variable {C h R m n p a b : ℕ}

def regionKey (V W Z : ℕ) : ℕ := V^16 * W^29 * Z^41

private lemma sqrt_cap (hp : p^2*A ≤ a^2*C) :
    p * √(A:ℝ) ≤ a * √(C:ℝ) := by
  have s : (p:ℝ)^2*A ≤ (a:ℝ)^2*C := by exact_mod_cast hp
  simpa [sqrt_mul, Real.sqrt_sq] using Real.sqrt_le_sqrt s

private lemma arch_grid (ha : 0 < A) (hb : 0 < B) (hp : 0 < p)
    (hs : C ≤ A+B) (hc : 2^h ≤ C) (hl : 26 ≤ h)
    (hA : p^2*A ≤ a^2*C) (hB : p^2*B ≤ b^2*C) :
    0 < a+b ∧ h * log 2 ≤ log C ∧ 26 * log 2 ≤ log C ∧
    max 9 (log (√(A:ℝ) + √(B:ℝ))) + log p ≤ log (a+b : ℕ) + log C / 2 := by
  have cp : 0 < C := (by positivity : 0 < (2:ℕ)^h).trans_le hc
  have l : h * log 2 ≤ log C := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast hc)
  have k : 26 * log 2 ≤ log C :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by linarith [log_two_gt_d9])) l
  have lower : √(C:ℝ) ≤ √(A:ℝ) + √(B:ℝ) := by
    apply (sqrt_le_left (by positivity)).mpr
    have u : (C:ℝ) ≤ A+B := by exact_mod_cast hs
    nlinarith only [u, sq_sqrt (Nat.cast_nonneg A), sq_sqrt (Nat.cast_nonneg B),
      mul_nonneg (sqrt_nonneg (A:ℝ)) (sqrt_nonneg (B:ℝ))]
  have t : (9:ℝ) ≤ log (√(A:ℝ) + √(B:ℝ)) := by
    refine le_trans ?_ (log_le_log (by positivity) lower)
    rw [log_sqrt (by positivity)]
    linarith only [k,log_two_gt_d9]
  have s : (√(A:ℝ)+√(B:ℝ))*p ≤ (↑(a+b:ℕ):ℝ)*√(C:ℝ) := by
    rw [mul_comm,Nat.cast_add,mul_add,add_mul]
    exact add_le_add (sqrt_cap hA) (sqrt_cap hB)
  have pos : 0 < a+b := by
    by_contra! e
    rw [show a+b = 0 by omega, Nat.cast_zero, zero_mul] at s
    exact (not_le_of_gt (by positivity)) s
  refine ⟨pos, l, k, ?_⟩
  rw [max_eq_right t, ← log_mul (by positivity) (by positivity),
      ← log_sqrt (by positivity), ← log_mul (by positivity) (by positivity)]
  exact log_le_log (by positivity) s

private lemma log_ratio (ht : 0 < T) (hc : 0 < C) (hr : 0 < R) (hm : 0 < m)
    (hmax : m ≤ R) (hmin : m*C ≤ R*T) :
    log m + log C ≤ log R + log T ∧ log m ≤ log R := by
  refine ⟨?_, log_le_log (by positivity) (by exact_mod_cast hmax)⟩
  rw [← log_mul (by positivity) (by positivity),← log_mul (by positivity) (by positivity)]
  exact log_le_log (by positivity) (by exact_mod_cast hmin)

private lemma mul_region {d f k l e q : ℕ}
    (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (hp : 0 < p) (hr : 0 < R) (hm : 0 < m) (hn : 0 < n)
    (bound : d*log 2 + (f*log V + k*log W + l*log Z) + e*log m + q*log p <
      440 * log 2 + e*log R + q*log n) :
    2^d * (V^f * W^k * Z^l) * m^e * p^q < 2^440 * R^e * n^q := by
  by_contra! e'
  have z : log ((2:ℝ)^440 * R^e * n^q) ≤
      log ((2:ℝ)^d * ((V:ℝ)^f * W^k * Z^l) * m^e * p^q) :=
    log_le_log (by positivity) (by exact_mod_cast e')
  repeat rw [log_mul (by positivity) (by positivity)] at z
  simp only [log_pow, Nat.cast_ofNat] at z
  exact bound.not_ge z

theorem weighted_region (hsum : PrimitiveSum T A B)
    (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = T)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (hs : C ≤ A+B) (hc : 2^h ≤ C) (hl : 26 ≤ h)
    (hr : 0 < R) (hp : 0 < p) (hmax : m ≤ R) (hmin : m*C ≤ R*T)
    (hA : p^2*A ≤ a^2*C) (hB : p^2*B ≤ b^2*C) :
    2^(7*h + penaltyBits T + extraBits V W Z) * regionKey V W Z * m^83 * p^151 <
      2^440 * R^83 * (a+b)^151 := by
  obtain ⟨hab, lo, high, arch⟩ := arch_grid hsum.b_pos hsum.c_pos hp hs hc hl hA hB
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · rw [zero_pow (by decide : 83 ≠ 0),mul_zero,zero_mul]
    positivity
  have hC : 0 < C := (by positivity : 0 < (2:ℕ)^h).trans_le hc
  obtain ⟨ratio, weak⟩ := log_ratio hsum.a_pos hC hr hm hmax hmin
  have net := weighted hsum fA fB hprod hu hv hw hz
  unfold regionKey
  refine mul_region hv hw hz hp hr hm hab ?_
  push_cast at arch ⊢
  linarith only [lo,high,arch,ratio,weak,net,credit_lower V W Z,log_two_gt_d9,
      log_natCast_nonneg V,log_natCast_nonneg W,log_natCast_nonneg Z]

theorem weighted_region2 (hsum : PrimitiveSum T A B)
    (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = T)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (hs : C ≤ A+B) (hc : 2^h ≤ C) (hl : 26 ≤ h)
    (hr : 0 < R) (hp : 0 < p) (hmax : m ≤ R) (hmin : m*C ≤ R*T)
    (hA : p^2*A ≤ a^2*C) (hB : p^2*B ≤ b^2*C) :
    2^(7*h + penaltyBits2 T + extraBits V W Z) * regionKey V W Z * m^83 * p^151 <
      2^440 * R^83 * (a+b)^151 := by
  obtain ⟨hab, lo, high, arch⟩ := arch_grid hsum.b_pos hsum.c_pos hp hs hc hl hA hB
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · rw [zero_pow (by decide : 83 ≠ 0),mul_zero,zero_mul]
    positivity
  have hC : 0 < C := (by positivity : 0 < (2:ℕ)^h).trans_le hc
  obtain ⟨ratio, weak⟩ := log_ratio hsum.a_pos hC hr hm hmax hmin
  have net := weighted2 hsum fA fB hprod hu hv hw hz
  unfold regionKey
  refine mul_region hv hw hz hp hr hm hab ?_
  push_cast at arch ⊢
  linarith only [lo,high,arch,ratio,weak,net,credit_lower V W Z,log_two_gt_d9,
      log_natCast_nonneg V,log_natCast_nonneg W,log_natCast_nonneg Z]

private lemma other_cap (hr : 0 < R) (sum : T+A=C)
    (hmin : m*C ≤ R*T) (he : p^2*(R-m) ≤ a^2*R) :
    p^2*A ≤ a^2*C := by
  have s : A*R ≤ (R-m)*C := by
    rw [Nat.sub_mul]
    have k : A*R + m*C ≤ R*C := by
      exact (Nat.add_le_add_left hmin _).trans (by rw [← sum]; ring_nf; omega)
    omega
  apply le_of_mul_le_mul_right _ hr
  calc
    p^2*A*R = p^2*(A*R) := by ring
    _ ≤ p^2*((R-m)*C) := Nat.mul_le_mul_left _ s
    _ = p^2*(R-m)*C := by ring
    _ ≤ a^2*R*C := Nat.mul_le_mul_right _ he
    _ = a^2*C*R := by ring

theorem weighted_part (hsum : PrimitiveSum T A C) (sum : T+A=C)
    (fA : Full 4 A) (fC : Full 4 C)
    (hprod : Z^7 * W^6 * V^5 * U^4 = T)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (hc : 2^h ≤ C) (hl : 26 ≤ h) (hr : 0 < R) (hp : 0 < p)
    (hmax : m ≤ R) (hmin : m*C ≤ R*T) (he : p^2*(R-m) ≤ a^2*R) :
    2^(7*h + penaltyBits T + extraBits V W Z) * regionKey V W Z * m^83 * p^151 <
      2^440 * R^83 * (p+a)^151 := by
  rw [add_comm p a]
  exact weighted_region hsum fA fC hprod hu hv hw hz (by omega) hc hl hr hp hmax hmin
    (other_cap hr sum hmin he) le_rfl

theorem weighted_part2 (hsum : PrimitiveSum T A C) (sum : T+A=C)
    (fA : Full 4 A) (fC : Full 4 C)
    (hprod : Z^7 * W^6 * V^5 * U^4 = T)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (hc : 2^h ≤ C) (hl : 26 ≤ h) (hr : 0 < R) (hp : 0 < p)
    (hmax : m ≤ R) (hmin : m*C ≤ R*T) (he : p^2*(R-m) ≤ a^2*R) :
    2^(7*h + penaltyBits2 T + extraBits V W Z) * regionKey V W Z * m^83 * p^151 <
      2^440 * R^83 * (p+a)^151 := by
  rw [add_comm p a]
  exact weighted_region2 hsum fA fC hprod hu hv hw hz (by omega) hc hl hr hp hmax hmin
    (other_cap hr sum hmin he) le_rfl

theorem weighted_total (hsum : PrimitiveSum C A B) (sum : A+B=C)
    (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = C)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (hc : 2^h ≤ C) (hl : 26 ≤ h) (hr : 0 < R) (hp : 0 < p)
    (ha : m*C ≤ R*A) (hb : n*C ≤ R*B)
    (ea : p^2*(R-n) ≤ a^2*R) (eb : p^2*(R-m) ≤ b^2*R) :
    2^(7*h + penaltyBits C + extraBits V W Z) * regionKey V W Z * p^151 < 2^440 * (a+b)^151 := by
  have ca := other_cap hr (add_comm B A |>.trans sum) hb ea
  have cb := other_cap hr sum ha eb
  simpa only [one_pow,mul_one] using weighted_region hsum fA fB hprod hu hv hw hz sum.ge hc hl (R:=1)
    one_pos hp (m:=1) le_rfl le_rfl ca cb

end P939.Tame
end

noncomputable section

open OAI.NumberTheory.Beal Real
variable {T A B C U V W Z J K h R m n p a b : ℕ}

namespace P939.Repeated
open OAI.NumberTheory.Beal.Cyclic
export P939.Tame (penaltyBits)

private lemma pos_pair (ho : ¬ 2 ∣ J*K) : 0 < J ∧ 0 < K :=
  ⟨Nat.pos_of_ne_zero fun h => ho (by simp [h]),Nat.pos_of_ne_zero fun h => ho (by simp [h])⟩

private lemma multiplicities (p : Nat.Primes) (hu : 0 < U) (hv : 0 < V)
    (hw : 0 < W) (hz : 0 < Z) (hj : J^2*K ∣ U) (hk : K ∣ V*W*Z) (ho : ¬2 ∣ J*K) :
    2*J.factorization p.val + K.factorization p.val ≤ U.factorization p.val ∧
    K.factorization p.val ≤ V.factorization p.val + W.factorization p.val + Z.factorization p.val ∧
    (p.val = 2 → J.factorization p.val = 0 ∧ K.factorization p.val = 0) := by
  obtain ⟨h₁,h₂⟩ := pos_pair ho
  have a := (Nat.factorization_le_iff_dvd (d:=J^2*K) (by positivity) hu.ne').mpr hj p.val
  have b := (Nat.factorization_le_iff_dvd (n:=V*W*Z) h₂.ne' (by positivity)).mpr hk p.val
  rw [Nat.factorization_mul (by positivity) (by positivity)] at a
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)] at b
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply] at a b
  refine ⟨a,b,?_⟩
  intro eq
  rw [eq]
  exact ⟨Nat.factorization_eq_zero_of_not_dvd (fun h => ho (dvd_mul_of_dvd_left h _)),
    Nat.factorization_eq_zero_of_not_dvd (fun h => ho (dvd_mul_of_dvd_right h _))⟩

theorem weighted (h : PrimitiveSum T A B) (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = T)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (hj : J^2*K ∣ U) (hk : K ∣ V*W*Z) (ho : ¬ 2 ∣ J*K) :
    0.54638*log T + 0.106*log V + 0.1957*log W + 0.2762*log Z +
      (53/151)*log J + (42/151)*log K + ((penaltyBits T : ℝ)/151)*log 2 ≤
    max 9 (log (√(A:ℝ) + √(B:ℝ))) + 2.020 := by
  have net := Tame.mainEstimate h fA fB hprod hu hv hw hz
    (((HasPrimeSum.factorization J).const_mul (53/151)).add
      ((HasPrimeSum.factorization K).const_mul (42/151)))
    (fun p => Or.inr ⟨J.factorization p.val,K.factorization p.val,
      (multiplicities p hu hv hw hz hj hk ho).1, (multiplicities p hu hv hw hz hj hk ho).2.1,
      (multiplicities p hu hv hw hz hj hk ho).2.2, rfl⟩)
  simpa only [add_assoc] using net

def regionKey (V W Z J K : ℕ) : ℕ := V^16 * W^29 * Z^41 * J^53 * K^42

private lemma mul_region {d f k l e q : ℕ} (hj : 0 < J) (hk : 0 < K)
    (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (hp : 0 < p) (hr : 0 < R) (hm : 0 < m) (hn : 0 < n)
    (bound : d*log 2 + (f*log V + k*log W + l*log Z + 53*log J + 42*log K) + e*log m + q*log p <
      440 * log 2 + e*log R + q*log n) :
    2^d * (V^f * W^k * Z^l * J^53 * K^42) * m^e * p^q < 2^440 * R^e * n^q := by
  by_contra! e'
  have z : log ((2:ℝ)^440 * R^e * n^q) ≤
      log ((2:ℝ)^d * ((V:ℝ)^f * W^k * Z^l * J^53 * K^42) * m^e * p^q) :=
    log_le_log (by positivity) (by exact_mod_cast e')
  repeat rw [log_mul (by positivity) (by positivity)] at z
  simp only [log_pow, Nat.cast_ofNat] at z
  exact bound.not_ge z

theorem upper_part_le (hsum : PrimitiveSum T A C) (sum : T+A=C)
    (fA : Full 4 A) (fC : Full 4 C)
    (hprod : Z^7 * W^6 * V^5 * U^4 = T)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (hj : J^2*K ∣ U) (hk : K ∣ V*W*Z) (ho : ¬ 2 ∣ J*K)
    (hcap : C ≤ B) (hc : 2^h ≤ B) (hl : 26 ≤ h) (hr : 0 < R) (hp : 0 < p)
    (hmin : m*B ≤ R*T) (he : p^2*(R-m) ≤ a^2*R) :
    2^(7*h + penaltyBits T) * regionKey V W Z J K * m^83 * p^151 <
      2^440 * R^83 * (p+a)^151 := by
  have ha := hsum.b_pos
  have ht := hsum.a_pos
  have hcp := hsum.c_pos
  have hbp : 0 < B := hcp.trans_le hcap
  have hmax : m ≤ R := le_of_mul_le_mul_right
    (hmin.trans (Nat.mul_le_mul_left R (by omega))) hbp
  have hd : T+(B-T)=B := Nat.add_sub_of_le (by omega)
  have hA := Tame.other_cap hr hd hmin he
  obtain ⟨hab,lo,high,arch⟩ := Tame.arch_grid (A:=B-T) (B:=B) (C:=B) (b:=p)
    (by omega) hbp hp (by omega) hc hl hA le_rfl
  rw [add_comm p a]
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · rw [zero_pow (by decide : 83 ≠ 0),mul_zero,zero_mul]
    positivity
  obtain ⟨ratio, weak⟩ := Tame.log_ratio ht hbp hr hm hmax hmin
  have net := weighted hsum fA fC hprod hu hv hw hz hj hk ho
  have lift : max 9 (log (√(A:ℝ)+√(C:ℝ))) ≤
      max 9 (log (√((B-T:ℕ):ℝ)+√(B:ℝ))) := by
    apply max_le_max_left
    apply log_le_log (by positivity)
    exact add_le_add (sqrt_le_sqrt (by exact_mod_cast (show A ≤ B-T by omega)))
      (sqrt_le_sqrt (by exact_mod_cast hcap))
  have jp : 0 < J := Nat.pos_of_ne_zero (fun e => ho (by simp [e]))
  have kp : 0 < K := Nat.pos_of_ne_zero (fun e => ho (by simp [e]))
  unfold regionKey
  refine mul_region jp kp hv hw hz hp hr hm hab ?_
  push_cast at arch ⊢
  linarith only [lo,high,arch,ratio,weak,net,lift,log_two_gt_d9,
      log_natCast_nonneg V,log_natCast_nonneg W,log_natCast_nonneg Z]

theorem upper_part (hsum : PrimitiveSum T A C) (sum : T+A=C)
    (fA : Full 4 A) (fC : Full 4 C)
    (hprod : Z^7 * W^6 * V^5 * U^4 = T)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (hj : J^2*K ∣ U) (hk : K ∣ V*W*Z) (ho : ¬ 2 ∣ J*K)
    (hc : C < 2^h) (hl : 26 ≤ h) (hr : 0 < R) (hp : 0 < p)
    (hmin : m*2^h ≤ R*T) (he : p^2*(R-m) ≤ a^2*R) :
    2^(7*h + penaltyBits T) * regionKey V W Z J K * m^83 * p^151 <
      2^440 * R^83 * (p+a)^151 := by
  exact upper_part_le hsum sum fA fC hprod hu hv hw hz hj hk ho hc.le le_rfl hl hr hp hmin he

end P939.Repeated

namespace P939.Enhanced
export P939.Tame (penaltyBits regionKey)

theorem weighted (h : PrimitiveSum T A B) (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = T)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z) :
    0.54638*log T + 0.106*log V + 0.1957*log W + 0.2762*log Z +
      ((penaltyBits T : ℝ)/151)*log 2 ≤
    max 9 (log (√(A:ℝ) + √(B:ℝ))) + 2.020 := by
  have net := Tame.weighted h fA fB hprod hu hv hw hz
  have g := Tame.credit_lower V W Z
  have nn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Tame.extraBits V W Z))
    (by linarith only [log_two_gt_d9] : (0:ℝ) ≤ log 2)
  linarith only [net,nn,g]

theorem weighted_part (hsum : PrimitiveSum T A C) (sum : T+A=C)
    (fA : Full 4 A) (fC : Full 4 C)
    (hprod : Z^7 * W^6 * V^5 * U^4 = T)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (hc : 2^h ≤ C) (hl : 26 ≤ h) (hr : 0 < R) (hp : 0 < p)
    (hmax : m ≤ R) (hmin : m*C ≤ R*T) (he : p^2*(R-m) ≤ a^2*R) :
    2^(7*h + penaltyBits T) * regionKey V W Z * m^83 * p^151 <
      2^440 * R^83 * (p+a)^151 := by
  refine lt_of_le_of_lt ?_ (Tame.weighted_part hsum sum fA fC hprod hu hv hw hz
    hc hl hr hp hmax hmin he)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))))

theorem weighted_total (hsum : PrimitiveSum C A B) (sum : A+B=C)
    (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = C)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (hc : 2^h ≤ C) (hl : 26 ≤ h) (hr : 0 < R) (hp : 0 < p)
    (ha : m*C ≤ R*A) (hb : n*C ≤ R*B)
    (ea : p^2*(R-n) ≤ a^2*R) (eb : p^2*(R-m) ≤ b^2*R) :
    2^(7*h + penaltyBits C) * regionKey V W Z * p^151 < 2^440 * (a+b)^151 := by
  refine lt_of_le_of_lt ?_ (Tame.weighted_total hsum sum fA fB hprod hu hv hw hz
    hc hl hr hp ha hb ea eb)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)))

end P939.Enhanced

namespace P939.Height

private lemma arch_max (sum : A+B=T) (ht : 0 < T) :
    log (√(A:ℝ) + √(B:ℝ)) ≤ (log 2 + log T)/2 := by
  rw [← log_mul (by norm_num) (by positivity), ← log_sqrt (by positivity),
      ← sum, Nat.cast_add]
  apply log_le_log
  · have h : 0 < A ∨ 0 < B := by omega
    rcases h with h|h <;> positivity
  apply le_sqrt_of_sq_le
  linarith only [sq_nonneg (√(A:ℝ) - √(B:ℝ)),
      sq_sqrt (Nat.cast_nonneg A), sq_sqrt (Nat.cast_nonneg B)]

theorem weighted_log (h : PrimitiveSum T A B) (sum : A+B=T)
    (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = T)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z) :
    0.04638*log T + 0.106*log V + 0.1957*log W + 0.2762*log Z +
      (if 2 ∣ T then 0.577 else 0)*log 2 ≤ 2.020 + log 2 / 2 := by
  rcases le_total 18 (log T) with hl|hl
  · have top := max_le (by linarith only [hl,log_two_gt_d9] :
      (9:ℝ) ≤ (log 2 + log T)/2) (arch_max sum h.a_pos)
    have m := Enhanced.weighted h fA fB hprod hu hv hw hz
    have l : (if 2 ∣ T then (0.577:ℝ) else 0) ≤ (Tame.penaltyBits T:ℝ)/151 := by
      unfold Tame.penaltyBits
      split_ifs <;> norm_num
    have b := mul_le_mul_of_nonneg_right l (by linarith only [log_two_gt_d9] : 0 ≤ log 2)
    linarith only [top,m,b]
  · have decomp : log T = 7*log Z+6*log W+5*log V+4*log U := by
      rw [← hprod]
      push_cast
      rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_pow,log_pow,log_pow,log_pow]
      norm_num
    split <;> linarith only [hl,decomp,log_natCast_nonneg U, log_natCast_nonneg V,
      log_natCast_nonneg W, log_natCast_nonneg Z,log_two_gt_d9,log_two_lt_d9]

private lemma integral_bound {i j k l e : ℕ}
    (ht : 0 < T) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (b : i * log T + j * log V + k * log W + l * log Z < e * log 2) :
    T^i * V^j * W^k * Z^l < 2^e := by
  by_contra! hh
  have h : log ((2:ℝ)^e) ≤ log ((T:ℝ)^i * V^j * W^k * Z^l) :=
    log_le_log (by positivity) (by exact_mod_cast hh)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow,log_pow,log_pow,log_pow,log_pow] at h
  exact b.not_ge h

theorem weighted_tight (h : PrimitiveSum T A B) (sum : A+B=T)
    (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = T)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z) :
    T^5 * V^11 * W^21 * Z^29 < 2^(if 2 ∣ T then 306 else 369 : ℕ) := by
  have m := weighted_log h sum fA fB hprod hu hv hw hz
  refine integral_bound h.a_pos hv hw hz ?_
  split_ifs at m ⊢ <;> push_cast <;>
    linarith only [m,log_natCast_nonneg V,log_natCast_nonneg W,log_natCast_nonneg Z,
      log_two_gt_d9,log_two_lt_d9]

end P939.Height
end

noncomputable section
open OAI.NumberTheory.Beal Real
variable {T A B C U V W Z J K h R m n p a b : ℕ}

namespace P939.Repeated

theorem weighted_region (hsum : PrimitiveSum T A B)
    (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = T)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (hj : J^2*K ∣ U) (hk : K ∣ V*W*Z) (ho : ¬ 2 ∣ J*K)
    (hs : C ≤ A+B) (hc : 2^h ≤ C) (hl : 26 ≤ h)
    (hr : 0 < R) (hp : 0 < p) (hmax : m ≤ R) (hmin : m*C ≤ R*T)
    (hA : p^2*A ≤ a^2*C) (hB : p^2*B ≤ b^2*C) :
    2^(7*h + penaltyBits T) * regionKey V W Z J K * m^83 * p^151 <
      2^440 * R^83 * (a+b)^151 := by
  obtain ⟨hab, lo, high, arch⟩ := Tame.arch_grid hsum.b_pos hsum.c_pos hp hs hc hl hA hB
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · rw [zero_pow (by decide : 83 ≠ 0),mul_zero,zero_mul]
    positivity
  have hC : 0 < C := (by positivity : 0 < (2:ℕ)^h).trans_le hc
  obtain ⟨ratio, weak⟩ := Tame.log_ratio hsum.a_pos hC hr hm hmax hmin
  have net := weighted hsum fA fB hprod hu hv hw hz hj hk ho
  unfold regionKey
  refine mul_region (pos_pair ho).1 (pos_pair ho).2 hv hw hz hp hr hm hab ?_
  push_cast at arch ⊢
  linarith only [lo,high,arch,ratio,weak,net,log_two_gt_d9,
      log_natCast_nonneg V,log_natCast_nonneg W,log_natCast_nonneg Z]

theorem weighted_part (hsum : PrimitiveSum T A C) (sum : T+A=C)
    (fA : Full 4 A) (fC : Full 4 C)
    (hprod : Z^7 * W^6 * V^5 * U^4 = T)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (hj : J^2*K ∣ U) (hk : K ∣ V*W*Z) (ho : ¬ 2 ∣ J*K)
    (hc : 2^h ≤ C) (hl : 26 ≤ h) (hr : 0 < R) (hp : 0 < p)
    (hmax : m ≤ R) (hmin : m*C ≤ R*T) (he : p^2*(R-m) ≤ a^2*R) :
    2^(7*h + penaltyBits T) * regionKey V W Z J K * m^83 * p^151 <
      2^440 * R^83 * (p+a)^151 := by
  rw [add_comm p a]
  exact weighted_region hsum fA fC hprod hu hv hw hz hj hk ho (by omega) hc hl hr hp hmax hmin
    (Tame.other_cap hr sum hmin he) le_rfl

theorem weighted_total (hsum : PrimitiveSum C A B) (sum : A+B=C)
    (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = C)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (hj : J^2*K ∣ U) (hk : K ∣ V*W*Z) (ho : ¬ 2 ∣ J*K)
    (hc : 2^h ≤ C) (hl : 26 ≤ h) (hr : 0 < R) (hp : 0 < p)
    (ha : m*C ≤ R*A) (hb : n*C ≤ R*B)
    (ea : p^2*(R-n) ≤ a^2*R) (eb : p^2*(R-m) ≤ b^2*R) :
    2^(7*h + penaltyBits C) * regionKey V W Z J K * p^151 < 2^440 * (a+b)^151 := by
  have ca := Tame.other_cap hr (add_comm B A |>.trans sum) hb ea
  have cb := Tame.other_cap hr sum ha eb
  simpa only [one_pow,mul_one] using weighted_region hsum fA fB hprod hu hv hw hz hj hk ho sum.ge hc hl (R:=1)
    one_pos hp (m:=1) le_rfl le_rfl ca cb

end P939.Repeated

namespace P939.Enhanced

theorem weighted_region (hsum : PrimitiveSum T A B)
    (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = T)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (hs : C ≤ A+B) (hc : 2^h ≤ C) (hl : 26 ≤ h)
    (hr : 0 < R) (hp : 0 < p) (hmax : m ≤ R) (hmin : m*C ≤ R*T)
    (hA : p^2*A ≤ a^2*C) (hB : p^2*B ≤ b^2*C) :
    2^(7*h + penaltyBits T) * regionKey V W Z * m^83 * p^151 <
      2^440 * R^83 * (a+b)^151 := by
  refine lt_of_le_of_lt ?_ (Tame.weighted_region hsum fA fB hprod hu hv hw hz
    hs hc hl hr hp hmax hmin hA hB)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))))

end P939.Enhanced

namespace P939.Height

theorem weighted (h : PrimitiveSum T A B) (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = T)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z) :
    0.54638*log T + 0.106*log V + 0.1957*log W + 0.2762*log Z +
      (if 2 ∣ T then 0.577 else 0)*log 2 ≤
    max 9 (log (√(A:ℝ) + √(B:ℝ))) + 2.020 := by
  have m := Enhanced.weighted h fA fB hprod hu hv hw hz
  have l : (if 2 ∣ T then (0.577:ℝ) else 0) ≤ (Tame.penaltyBits T:ℝ)/151 := by
    unfold Tame.penaltyBits
    split_ifs <;> norm_num
  have b := mul_le_mul_of_nonneg_right l (by linarith only [log_two_gt_d9] : 0 ≤ log 2)
  exact le_trans (add_le_add_right b _) m

theorem weighted_small (h : PrimitiveSum T A B) (sum : A+B=T)
    (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = T)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z) :
    T * V^2 * W^4 * Z^5 < 2^(if 2 ∣ T then 62 else 74 : ℕ) := by
  have m := weighted_log h sum fA fB hprod hu hv hw hz
  suffices T^1 * V^2 * W^4 * Z^5 < 2^(if 2 ∣ T then 62 else 74 : ℕ) by simpa using this
  refine integral_bound h.a_pos hv hw hz ?_
  split_ifs at m ⊢ <;> push_cast <;>
    linarith only [m,log_natCast_nonneg V,log_natCast_nonneg W,log_natCast_nonneg Z,
      log_two_gt_d9,log_two_lt_d9]

private lemma arch_envelope {k N : ℕ} (ha : 0 < A) (hb : 0 < B)
    (hk : A*B ≤ k^2) (hm : A+B+2*k ≤ N) (hl : 2^26 ≤ N) :
    max 9 (log (√(A:ℝ) + √(B:ℝ))) ≤ log N/2 ∧ 26*log 2 ≤ log N := by
  have ln : 26*log 2 ≤ log N := by
    have hh := log_le_log (by positivity : 0 < (2:ℝ)^26)
      (by exact_mod_cast hl : (2:ℝ)^26 ≤ N)
    rw [log_pow] at hh
    norm_num at hh
    exact hh
  refine ⟨max_le (by linarith only [ln,log_two_gt_d9]) ?_,ln⟩
  rw [← log_sqrt (Nat.cast_nonneg N)]
  apply log_le_log (by positivity)
  apply le_sqrt_of_sq_le
  have hk' : √(A:ℝ) * √(B:ℝ) ≤ k := by
    rw [← sqrt_mul (Nat.cast_nonneg _)]
    exact (sqrt_le_left (Nat.cast_nonneg _)).mpr (by exact_mod_cast hk)
  have hm' : (A:ℝ)+B+2*k ≤ N := by exact_mod_cast hm
  linarith only [hm',hk',sq_sqrt (Nat.cast_nonneg A),sq_sqrt (Nat.cast_nonneg B)]

theorem weighted_envelope {k N : ℕ}
    (h : PrimitiveSum T A B) (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = T)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (hk : A*B ≤ k^2) (hm : A+B+2*k ≤ N) (hl : 2^26 ≤ N) :
    T^12 * V^2 * W^4 * Z^6 < N^11 * 2^(if 2 ∣ T then 51 else 64 : ℕ) := by
  have ht := h.a_pos
  have hn : 0 < N := by omega
  have m := weighted h fA fB hprod hu hv hw hz
  obtain ⟨top,lo⟩ := arch_envelope h.b_pos h.c_pos hk hm hl
  by_contra! hh
  have p : log ((N:ℝ)^11 * 2^(if 2 ∣ T then 51 else 64 : ℕ)) ≤
      log ((T:ℝ)^12 * V^2 * W^4 * Z^6) := log_le_log (by positivity) (by exact_mod_cast hh)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow,log_pow,log_pow] at p
  split_ifs at m p <;> push_cast at p <;>
    linarith only [m,top,lo,p,log_natCast_nonneg V,log_natCast_nonneg W,
      log_natCast_nonneg Z,log_two_gt_d9,log_two_lt_d9]

theorem weighted_summand
    (h : PrimitiveSum T A B) (sum : T+A=B) (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = T)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z) (hl : 2^24 ≤ B) :
    T^12 * V^2 * W^4 * Z^6 < B^11 * 2^(if 2 ∣ T then 73 else 86 : ℕ) := by
  have e := weighted_envelope (k := B) (N := 4*B) h fA fB hprod hu hv hw hz
    (by rw [sq]; gcongr; omega) (by omega) (by omega)
  rw [mul_pow,mul_comm (4^11) (B^11),mul_assoc (B^11) (4^11)] at e
  split_ifs at e ⊢ <;> norm_num at e ⊢ <;> exact e

end P939.Height
end

/- Exclusion of repeated prime factors of the fourth root in the top range. -/

noncomputable section
namespace P939.Repeated
open OAI.NumberTheory.Beal Real

variable {A B C U V W Z J K h : ℕ}

private lemma log_lower (hc : 2^h ≤ C) : h * log 2 ≤ log C := by
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast hc)

private lemma log_ge_three {n : ℕ} (hn : 3 ≤ n) : 1.0986122885 < log n :=
  log_three_gt_d9.trans_le (log_le_log (by norm_num) (by exact_mod_cast hn))

theorem total_limit (hsum : PrimitiveSum C A B) (sum : A+B=C)
    (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = C)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (hj : J^2*K ∣ U) (hk : K ∣ V*W*Z) (ho : ¬ 2 ∣ J*K)
    (hc : 2^26 ≤ C) :
    0.04638*log C + 0.106*log (V*W*Z : ℕ) + (53/151)*log J + (42/151)*log K +
      (penaltyBits C : ℝ)/151*log 2 ≤ log 2/2 + 2.020 := by
  have net := weighted hsum fA fB hprod hu hv hw hz hj hk ho
  have ca := hsum.b_pos
  have cb := hsum.c_pos
  have arch : (√(A:ℝ)+√(B:ℝ))^2 ≤ 2*C := by
    have eq : (A:ℝ) + B = C := by exact_mod_cast sum
    nlinarith only [eq,sq_sqrt (Nat.cast_nonneg A),sq_sqrt (Nat.cast_nonneg B),
      sq_nonneg (√(A:ℝ)-√(B:ℝ))]
  have hc' := hsum.a_pos
  have t := log_le_log (by positivity) arch
  rw [log_pow,log_mul (by norm_num) (by positivity)] at t
  have low := log_lower hc
  push_cast at t low
  have b : max 9 (log (√(A:ℝ)+√(B:ℝ))) ≤ (log C + log 2)/2 :=
    max_le (by linarith only [low,log_two_gt_d9]) (by linarith only [t])
  rw [Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  linarith only [net,b,log_natCast_nonneg W,log_natCast_nonneg Z]

theorem large_factorization (hsum : PrimitiveSum C A B) (sum : A+B=C)
    (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = C)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (hc : 2^62 ≤ C) :
    ¬2 ∣ C ∧ Squarefree U ∧ Nat.Coprime U (V*W*Z) ∧
      (2^70 ≤ C → V*W*Z = 1) := by
  have small : 2^26 ≤ C := le_trans (by decide) hc
  have low := log_lower hc
  push_cast at low
  have h0 := total_limit (J:=1) (K:=1) hsum sum fA fB hprod hu hv hw hz
    (by simp) (by simp) (by decide) small
  rw [Nat.cast_one,log_one] at h0
  have np := log_natCast_nonneg (V*W*Z)
  have hodd : ¬ 2 ∣ C := by
    intro even
    have hi : (103:ℝ) ≤ penaltyBits C := by
      have b : 103 ≤ penaltyBits C := by unfold penaltyBits; split_ifs <;> omega
      exact_mod_cast b
    linarith only [low,h0,np,mul_le_mul_of_nonneg_right hi
      (by linarith only [log_two_gt_d9] : 0 ≤ log 2),log_two_gt_d9]
  have ub : U ∣ C := by
    rw [← hprod]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  have nk : ¬2 ∣ V*W*Z := by
    intro d
    apply hodd
    rw [← hprod]
    have h : V*W*Z ∣ Z^7*W^6*V^5 := by
      rw [show V*W*Z=Z*W*V by ring]
      exact mul_dvd_mul (mul_dvd_mul (dvd_pow_self _ (by decide))
        (dvd_pow_self _ (by decide))) (dvd_pow_self _ (by decide))
    exact dvd_mul_of_dvd_left (d.trans h) _
  have zpos : 0 ≤ (penaltyBits C:ℝ)/151 * log 2 :=
    mul_nonneg (by positivity) (by linarith only [log_two_gt_d9])
  refine ⟨hodd,?_,?_,?_⟩
  · intro j hj
    have nj : ¬ 2 ∣ j := fun a => hodd (((dvd_mul_of_dvd_left a j).trans hj).trans ub)
    rw [Nat.isUnit_iff]
    by_contra e
    have hj' : 3 ≤ j := by omega
    have b := total_limit (J:=j) (K:=1) hsum sum fA fB hprod hu hv hw hz
      (by simpa [pow_two] using hj) (by simp) (by simpa using nj) small
    rw [Nat.cast_one,log_one] at b
    linarith only [low,b,np,log_ge_three hj',zpos,log_two_gt_d9]
  · let k := Nat.gcd U (V*W*Z)
    have hd : k ∣ V*W*Z := Nat.gcd_dvd_right ..
    have ne : ¬2 ∣ k := fun a => nk (a.trans hd)
    change k = 1
    by_contra e
    have ht : 3 ≤ k := by omega
    have hV := ht.trans (Nat.le_of_dvd (by positivity) hd)
    have b := total_limit (J:=1) (K:=k) hsum sum fA fB hprod hu hv hw hz
      (by simpa [k] using Nat.gcd_dvd_left U (V*W*Z)) hd (by simpa using ne) small
    rw [Nat.cast_one,log_one] at b
    linarith only [low,b,log_ge_three ht,log_ge_three hV,zpos,log_two_gt_d9]
  · intro larger
    by_contra e
    have hV : 3 ≤ V*W*Z := by omega
    have l := log_lower larger
    push_cast at l
    linarith only [l,h0,log_ge_three hV,zpos,log_two_gt_d9]

end P939.Repeated
end

/- Odd-order restrictions on the coefficient of the largest term. -/

noncomputable section
namespace P939.Tame
open OAI.NumberTheory.Beal Real

variable {A B C U V W Z h : ℕ}

private lemma log_lower (hc : 2^h ≤ C) : h * log 2 ≤ log C := by
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast hc)

private lemma log_ge_three {n : ℕ} (hn : 3 ≤ n) : 1.0986122885 < log n :=
  log_three_gt_d9.trans_le (log_le_log (by norm_num) (by exact_mod_cast hn))

theorem total_limit (hsum : PrimitiveSum C A B) (sum : A+B=C)
    (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = C)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (hc : 2^26 ≤ C) :
    0.04638*log C + 0.106*log V + 0.1957*log W + 0.2762*log Z +
      ((penaltyBits C:ℝ) + extraBits V W Z)/151*log 2 ≤ log 2/2 + 2.020 := by
  have net := weighted hsum fA fB hprod hu hv hw hz
  have ca := hsum.b_pos
  have cb := hsum.c_pos
  have arch : (√(A:ℝ)+√(B:ℝ))^2 ≤ 2*C := by
    have eq : (A:ℝ) + B = C := by exact_mod_cast sum
    nlinarith only [eq,sq_sqrt (Nat.cast_nonneg A),sq_sqrt (Nat.cast_nonneg B),
      sq_nonneg (√(A:ℝ)-√(B:ℝ))]
  have hc' := hsum.a_pos
  have t := log_le_log (by positivity) arch
  rw [log_pow,log_mul (by norm_num) (by positivity)] at t
  have low := log_lower hc
  push_cast at t low
  have b : max 9 (log (√(A:ℝ)+√(B:ℝ))) ≤ (log C + log 2)/2 :=
    max_le (by linarith only [low,log_two_gt_d9]) (by linarith only [t])
  linarith only [net,b,credit_lower V W Z]

private lemma floor_power {p a b n : ℕ} (hn : p ≤ n) (hb : 2^a ≤ p^b) :
    a * log 2 ≤ b * log n := by
  rw [← log_pow,← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast hb.trans (Nat.pow_le_pow_left hn _))

private lemma bits_floor {a : ℕ} (ha : a ≤ penaltyBits C + extraBits V W Z) :
    a*log 2 ≤ ((penaltyBits C:ℝ) + extraBits V W Z)*log 2 :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (by linarith only [log_two_gt_d9])

theorem excludes60 (hsum : PrimitiveSum C A B) (sum : A+B=C)
    (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = C)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (hc : 2^60 ≤ C) : ¬5 ∣ V ∧ ¬7 ∣ Z := by
  have h := total_limit hsum sum fA fB hprod hu hv hw hz (by omega)
  have l := log_lower hc
  push_cast at l
  constructor
  · intro d
    have b := bits_floor (a:=65) (C:=C) (V:=V) (W:=W) (Z:=Z)
      (by unfold extraBits; split_ifs <;> omega)
    have e := floor_power (a:=2) (b:=1) (Nat.le_of_dvd hv d) (by decide)
    push_cast at b e
    linarith only [l,b,e,h,log_two_gt_d9,log_natCast_nonneg W,log_natCast_nonneg Z]
  · intro d
    have b := bits_floor (a:=53) (C:=C) (V:=V) (W:=W) (Z:=Z)
      (by unfold extraBits; split_ifs <;> omega)
    have e := log_ge_three (n:=Z) (by have := Nat.le_of_dvd hz d; omega)
    push_cast at b
    linarith only [l,b,e,h,log_two_gt_d9,log_natCast_nonneg V,log_natCast_nonneg W]

theorem excludes62 (hsum : PrimitiveSum C A B) (sum : A+B=C)
    (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = C)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (hc : 2^62 ≤ C) : ¬2 ∣ V ∧ ¬2 ∣ W ∧ ¬2 ∣ Z ∧ ¬5 ∣ V ∧ ¬3 ∣ W ∧ ¬7 ∣ Z := by
  have h := total_limit hsum sum fA fB hprod hu hv hw hz (by omega)
  have l := log_lower hc
  push_cast at l
  have odd : ¬2 ∣ C := by
    intro d
    have b := bits_floor (a:=103) (C:=C) (V:=V) (W:=W) (Z:=Z)
      (by unfold penaltyBits; split_ifs <;> omega)
    push_cast at b
    linarith only [l,b,h,log_two_gt_d9,log_natCast_nonneg V,log_natCast_nonneg W,
      log_natCast_nonneg Z]
  rw [← hprod] at odd
  obtain ⟨n5,n7⟩ := excludes60 hsum sum fA fB hprod hu hv hw hz (by omega)
  refine ⟨?_,?_,?_,n5,?_,n7⟩
  · exact fun d => odd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow d (by decide)) _) _)
  · exact fun d => odd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow d (by decide)) _) _) _)
  · exact fun d => odd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow d (by decide)) _) _) _)
  · intro d
    have b := bits_floor (a:=36) (C:=C) (V:=V) (W:=W) (Z:=Z)
      (by unfold extraBits; split_ifs; omega)
    have e := log_ge_three (Nat.le_of_dvd hw d)
    push_cast at b
    linarith only [l,b,e,h,log_two_gt_d9,log_natCast_nonneg V,log_natCast_nonneg Z]

theorem top62 (hsum : PrimitiveSum C A B) (sum : A+B=C)
    (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = C)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (hc : 2^62 ≤ C) :
    (W=1 ∧ Z=1 ∧ V ≤ 33 ∧ ¬2 ∣ V ∧ ¬5 ∣ V) ∨
    (W=5 ∧ Z=1 ∧ V=1) ∨ (W=1 ∧ Z=3 ∧ V=1) := by
  have h := total_limit hsum sum fA fB hprod hu hv hw hz (by omega)
  have l := log_lower hc
  have b := bits_floor (a:=0) (C:=C) (V:=V) (W:=W) (Z:=Z) (by omega)
  push_cast at l b
  obtain ⟨v,w,z,n5,n3,_⟩ := excludes62 hsum sum fA fB hprod hu hv hw hz (by omega)

  have capV : V ≤ 33 := by
    by_contra! big
    have e := floor_power (a:=61) (b:=12) (n:=V) (p:=34) big (by decide)
    push_cast at e
    linarith only [l,b,e,h,log_two_gt_d9,log_natCast_nonneg W,log_natCast_nonneg Z]
  have capW : W < 7 := by
    by_contra! big
    have e := floor_power (a:=14) (b:=5) big (by decide)
    push_cast at e
    linarith only [l,b,e,h,log_two_gt_d9,log_natCast_nonneg V,log_natCast_nonneg Z]
  have capZ : Z < 4 := by
    by_contra! big
    have e := floor_power (a:=2) (b:=1) big (by decide)
    push_cast at e
    linarith only [l,b,e,h,log_two_gt_d9,log_natCast_nonneg V,log_natCast_nonneg W]
  rcases (show W=1 ∨ W=5 by omega) with rfl|rfl
  · rcases (show Z=1 ∨ Z=3 by omega) with rfl|rfl
    · exact .inl ⟨rfl,rfl,capV,v,n5⟩
    · refine .inr (.inr ⟨rfl,rfl,?_⟩)
      by_contra n
      have e := log_ge_three (n:=V) (by omega)
      push_cast at h
      rw [log_one] at h
      linarith only [l,b,e,h,log_two_gt_d9,log_three_gt_d9]
  · have e := floor_power (a:=16) (b:=7) (p:=5) (n:=5) le_rfl (by decide)
    push_cast at e h
    refine .inr (.inl ⟨rfl,?_,?_⟩)
    · by_contra n
      have f := log_ge_three (n:=Z) (by omega)
      linarith only [l,b,e,f,h,log_two_gt_d9,log_natCast_nonneg V]
    · by_contra n
      have f := log_ge_three (n:=V) (by omega)
      linarith only [l,b,e,f,h,log_two_gt_d9,log_natCast_nonneg Z]

theorem top66 (hsum : PrimitiveSum C A B) (sum : A+B=C)
    (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = C)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (sf : Squarefree (V*W*Z)) (hc : 2^66 ≤ C) : W=1 ∧ Z=1 ∧ (V=1 ∨ V=3 ∨ V=7) := by
  have h := total_limit hsum sum fA fB hprod hu hv hw hz (by omega)
  have l := log_lower hc
  have b := bits_floor (a:=0) (C:=C) (V:=V) (W:=W) (Z:=Z) (by omega)
  push_cast at l b
  obtain ⟨v,w,z,n5,_,_⟩ := excludes62 hsum sum fA fB hprod hu hv hw hz (by omega)

  have capW : W=1 := by
    by_contra n
    have u : ¬3 ∣ W :=
      (excludes62 hsum sum fA fB hprod hu hv hw hz (by omega)).2.2.2.2.1
    have f := floor_power (a:=2) (b:=1) (p:=4) (n:=W) (by omega) (by decide)
    push_cast at f
    linarith only [l,b,f,h,log_two_gt_d9,log_natCast_nonneg V,log_natCast_nonneg Z]
  have capZ : Z=1 := by
    by_contra n
    have e := log_ge_three (n:=Z) (by omega)
    linarith only [l,b,e,h,log_two_gt_d9,log_natCast_nonneg V,log_natCast_nonneg W]
  have capV : V < 11 := by
    by_contra! big
    have e := floor_power (a:=10) (b:=3) big (by decide)
    push_cast at e
    linarith only [l,b,e,h,log_two_gt_d9,log_natCast_nonneg W,log_natCast_nonneg Z]
  have n9 : V ≠ 9 := by
    intro e
    have bad := sf 3 (by norm_num [e,capW,capZ])
    norm_num [Nat.isUnit_iff] at bad
  exact ⟨capW,capZ,by omega⟩

theorem top68 (hsum : PrimitiveSum C A B) (sum : A+B=C)
    (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = C)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (sf : Squarefree (V*W*Z)) (hc : 2^68 ≤ C) : W=1 ∧ Z=1 ∧ (V=1 ∨ V=3) := by
  obtain ⟨w,z,v⟩ := top66 hsum sum fA fB hprod hu hv hw hz sf (by omega)
  rcases v with v|v|v
  · exact ⟨w,z,.inl v⟩
  · exact ⟨w,z,.inr v⟩
  have h := total_limit hsum sum fA fB hprod hu hv hw hz (by omega)
  have l := log_lower hc
  have b := bits_floor (a:=0) (C:=C) (V:=V) (W:=W) (Z:=Z) (by omega)
  have e := floor_power (a:=14) (b:=5) (p:=7) (n:=V) v.ge (by decide)
  push_cast at l b e
  exfalso
  linarith only [l,b,e,h,log_two_gt_d9,log_natCast_nonneg W,log_natCast_nonneg Z]

end P939.Tame
end

/- Odd-order restrictions on the coefficient of the largest term. -/

noncomputable section
namespace P939.Tame
open OAI.NumberTheory.Beal Real

variable {A B C U V W Z h : ℕ}

theorem top64 (hsum : PrimitiveSum C A B) (sum : A+B=C)
    (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = C)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (sf : Squarefree (V*W*Z)) (hc : 2^64 ≤ C) :
    W=1 ∧ ((Z=1 ∧ (V=1 ∨ V=3 ∨ V=7 ∨ V=11 ∨ V=13 ∨ V=17)) ∨ (Z=3 ∧ V=1)) := by
  have h := total_limit hsum sum fA fB hprod hu hv hw hz (by omega)
  have l := log_lower hc
  have b := bits_floor (a:=0) (C:=C) (V:=V) (W:=W) (Z:=Z) (by omega)
  push_cast at l b

  have capW : W < 5 := by
    by_contra! big
    have e := floor_power (a:=16) (b:=7) big (by decide)
    push_cast at e
    linarith only [l,b,e,h,log_two_gt_d9,log_natCast_nonneg V,log_natCast_nonneg Z]
  have capV : V < 19 := by
    by_contra! big
    have e := floor_power (a:=38) (b:=9) big (by decide)
    push_cast at e
    linarith only [l,b,e,h,log_two_gt_d9,log_natCast_nonneg W,log_natCast_nonneg Z]
  rcases top62 hsum sum fA fB hprod hu hv hw hz (by omega) with
    ⟨w,z,_,v,n5⟩|⟨w,_,_⟩|⟨w,z,v⟩
  · have n9 : V ≠ 9 := by
      intro e
      have bad := sf 3 (by norm_num [e,w,z])
      norm_num [Nat.isUnit_iff] at bad
    exact ⟨w,.inl ⟨z,by omega⟩⟩
  · omega
  · exact ⟨w,.inr ⟨z,v⟩⟩

theorem top65 (hsum : PrimitiveSum C A B) (sum : A+B=C)
    (fA : Full 4 A) (fB : Full 4 B)
    (hprod : Z^7 * W^6 * V^5 * U^4 = C)
    (hu : 0 < U) (hv : 0 < V) (hw : 0 < W) (hz : 0 < Z)
    (sf : Squarefree (V*W*Z)) (hc : 2^65 ≤ C) :
    W=1 ∧ Z=1 ∧ (V=1 ∨ V=3 ∨ V=7 ∨ V=11 ∨ V=13) := by
  have h := total_limit hsum sum fA fB hprod hu hv hw hz (by omega)
  have l := log_lower hc
  have b := bits_floor (a:=0) (C:=C) (V:=V) (W:=W) (Z:=Z) (by omega)
  push_cast at l b

  have capV : V < 14 := by
    by_contra! big
    have e := floor_power (a:=19) (b:=5) big (by decide)
    push_cast at e
    linarith only [l,b,e,h,log_two_gt_d9,log_natCast_nonneg W,log_natCast_nonneg Z]
  obtain ⟨w,m⟩ := top64 hsum sum fA fB hprod hu hv hw hz sf (by omega)
  rcases m with ⟨z,v⟩|⟨z,_⟩
  · exact ⟨w,z,by omega⟩
  · have e : 1.0986122885 < log Z := by rw [z,Nat.cast_ofNat]; exact log_three_gt_d9
    exfalso
    linarith only [l,b,e,h,log_two_gt_d9,log_natCast_nonneg V,log_natCast_nonneg W]

end P939.Tame
end
