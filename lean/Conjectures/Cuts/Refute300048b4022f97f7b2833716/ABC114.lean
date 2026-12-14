import Mathlib.NumberTheory.NumberField.House
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC006
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC104
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC112
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC113

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.SmallQuotient
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open NumberField Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {L : Type*} [Field L] [NumberField L]

section
open scoped Classical

open NumberField.mixedEmbedding in
lemma norm_mixed_le_iff (x : L) (B : ℝ) :
    ‖mixedEmbedding L x‖ ≤ B ↔ ∀ v : InfinitePlace L, v x ≤ B := by
  simp [norm_eq_sup'_normAtPlace, normAtPlace_apply]

lemma one_le_dist_mixed {x y : 𝓞 L} (h : x ≠ y) :
    1 ≤ dist (mixedEmbedding L (x : L)) (mixedEmbedding L (y : L)) := by
  change 1 ≤ dist (mixedEmbedding L (algebraMap (𝓞 L) L x))
    (mixedEmbedding L (algebraMap (𝓞 L) L y))
  rw [dist_eq_norm, ← map_sub, ← map_sub]
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm (sub_ne_zero.mpr h)
  exact hσ.trans ((norm_mixed_le_iff ..).mp le_rfl (InfinitePlace.mk σ))

lemma packing {A I : Type*} [Fintype A] [Fintype I] (f : A → I → 𝓞 L)
    (hf : Function.Injective f)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ a i (v : InfinitePlace L), v (f a i : L) ≤ B) :
    (Fintype.card A : ℝ) ≤ (1 + 2 * B) ^ (Fintype.card I * (Module.finrank ℚ L)) := by
  let g a i := mixedEmbedding L (f a i : L)
  have bound (a : A) (_ : a ∈ Finset.univ) : dist (g a) 0 ≤ B := by
    rw [dist_zero_right, pi_norm_le_iff_of_nonneg hB]
    exact fun i => (norm_mixed_le_iff ..).mpr (hb a i)
  have sep {a b : A} (hne : a ≠ b) : 1 ≤ dist (g a) (g b) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hf.ne hne)
    exact (one_le_dist_mixed hi).trans (dist_le_pi_dist (g a) (g b) i)
  have h := OAI.NumberTheory.Transcendence.Packing.card_le zero_lt_one hB Finset.univ g 0 bound
    (fun _ _ _ _ => sep)
  rw [Module.finrank_pi_fintype, Finset.sum_const, mixedEmbedding.finrank] at h
  simpa using h

end

variable {R S : ℝ}

omit [NumberField L] in
lemma place_sub (x y : 𝓞 L) (v : InfinitePlace L) :
    v ((x - y : 𝓞 L) : L) ≤ v (x : L) + v (y : L) := by
  change v (algebraMap (𝓞 L) L (x - y)) ≤ _
  rw [map_sub, sub_eq_add_neg]
  refine (v.val.add_le ..).trans ?_
  rw [AbsoluteValue.map_neg]
  exact le_rfl

lemma collision {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    (p : A → I → 𝓞 L) (q : B → I → 𝓞 L) {E : ℝ}
    (hA : exp ((Module.finrank ℚ L) * R) ≤ Fintype.card A)
    (hB : exp (((Module.finrank ℚ L) * Fintype.card I : ℕ) * S) ≤ Fintype.card B)
    (hp : ∀ a i (v : InfinitePlace L), v (p a i : L) ≤ exp (S + E))
    (hq : ∀ b i (v : InfinitePlace L), v (q b i : L) ≤ exp (S + E))
    (hi : Function.Injective q) (h : 0 ≤ S + E)
    (hR : Fintype.card I * (E + 4) < R) :
    ∃ a a' b b', a ≠ a' ∧ q b - q b' = p a - p a' := by
  let f (x : A × B) := q x.2 - p x.1
  have hb x i v : (v : InfinitePlace L) (f x i : L) ≤ exp (S + E) + exp (S + E) :=
    (place_sub ..).trans (add_le_add (hq x.2 i v) (hp x.1 i v))
  have hni : ¬ Function.Injective f := by
    intro hf
    have bound := packing f hf (by positivity) hb
    rw [Fintype.card_prod, Nat.cast_mul] at bound
    refine lt_irrefl _ (lt_of_le_of_lt
      ((mul_le_mul hA hB (exp_pos _).le (by positivity)).trans bound) ?_)
    have step : 1 + 2 * (exp (S + E) + exp (S + E)) ≤ exp (S + E + 4) := by 
      rw [exp_add (S+E) 4]
      have aux := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 4) (Real.exp_pos (S+E)).le
      linarith only [aux, Real.one_le_exp_iff.mpr h]
    refine lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) step _) ?_
    rw [← exp_nat_mul, ← exp_add, exp_lt_exp]
    have hd : 0 < ((Module.finrank ℚ L) : ℝ) := by exact_mod_cast Module.finrank_pos
    push_cast
    linarith only [mul_lt_mul_of_pos_left hR hd]
  unfold Function.Injective at hni
  push Not at hni
  obtain ⟨⟨a, b⟩, ⟨a', b'⟩, he, hne⟩ := hni
  change q b - p a = q b' - p a' at he
  refine ⟨a, a', b, b', ?_, sub_eq_sub_iff_sub_eq_sub.mp he⟩
  rintro rfl
  have : b = b' := hi (sub_left_inj.mp he)
  exact hne (by rw [this])

variable {ι κ : Type*} {m s M : ℕ} {U : ℝ} {b : ι → 𝓞 L}

structure Modest (b : ι → 𝓞 L) (M : ℕ) (R : ℝ) (p : MvPolynomial ι ℤ) : Prop where
  deg : p.totalDegree ≤ M
  norm_le : ‖p‖ ≤ exp R
  coeff_le (α : ι →₀ ℕ) (v : InfinitePlace L) :
    v ((coeff α (expandAt b p) : 𝓞 L) : L) ≤ exp R

omit [NumberField L] in
lemma Modest.sub {p q : MvPolynomial ι ℤ} (hp : Modest b M R p) (hq : Modest b M R q)
    (hle : R + 1 ≤ S) : Modest b M S (p - q) := by
  have h : exp R + exp R ≤ exp S := by 
    refine le_trans ?_ (exp_le_exp.mpr hle)
    rw [exp_add]
    linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos R).le]
  refine ⟨(totalDegree_sub ..).trans (max_le hp.deg hq.deg),
    (norm_sub_le ..).trans ((add_le_add hp.norm_le hq.norm_le).trans h), ?_⟩
  intro α v
  rw [map_sub, coeff_sub_apply]
  exact (place_sub ..).trans ((add_le_add (hp.coeff_le ..) (hq.coeff_le ..)).trans h)

omit [NumberField L] in
lemma coeff_bound (p : MvPolynomial ι ℤ) (α : ι →₀ ℕ) (v : InfinitePlace L)
    (hb : ∀ i, v (b i : L) ≤ exp U) :
    v ((coeff α (expandAt b p) : 𝓞 L) : L) ≤ ‖p‖ * (exp U + 1) ^ p.totalDegree := by
  let σ := v.embedding.comp (algebraMap (𝓞 L) L)
  rw [← v.norm_embedding_eq]
  change ‖σ (coeff α (expandAt b p))‖ ≤ _
  rw [← coeff_map, map_expandAt]
  refine (norm_coeff_le ..).trans ?_
  change ‖eval₂Hom C (fun i => C (σ (b i)) + X i) (map (Int.castRingHom ℂ) p)‖ ≤ _
  rw [eval₂Hom_map_hom]
  refine norm_eval₂Hom_le_pow ?_ (le_add_of_nonneg_left (exp_pos _).le) ?_ p
  · intro a
    rw [RingHom.comp_apply, norm_C]
    simp [Int.norm_eq_abs]
  · intro i
    refine (norm_add_le ..).trans ?_
    rw [norm_C, norm_X]
    change ‖v.embedding (b i : L)‖ + 1 ≤ _
    rw [v.norm_embedding_eq]
    gcongr
    exact hb i

abbrev Box (κ : Type*) (R : ℝ) :=
  κ → Fin ⌈exp R⌉₊

lemma box_card (κ : Type*) [DecidableEq κ] [Fintype κ] (R : ℝ) :
    exp (Fintype.card κ * R) ≤ (Fintype.card (Box κ R) : ℝ) := by
  rw [exp_nat_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  gcongr
  exact Nat.le_ceil _

def boxVal (x : Box κ R) (i : κ) : ℤ := (x i).val

lemma boxVal_inj : Function.Injective (boxVal : Box κ R → _) :=
  fun _ _ h => funext fun i => Fin.ext (Nat.cast_injective (R := ℤ) (congrFun h i))

set_option maxHeartbeats 1400000 in
omit [NumberField L] in
lemma modest_box [Fintype κ] (idx : κ → Mon ι m) (hm : m ≤ M) (hM : 1 ≤ M)
    (hU : 1 ≤ U) (hb : ∀ i (v : InfinitePlace L), v (b i : L) ≤ exp U)
    (hc : Fintype.card κ ≤ exp U) (x : Box κ R) :
    Modest b M (R + 8 * (M * U)) (sparse idx (boxVal x)) := by
  let p := sparse idx (boxVal x)
  have hd : p.totalDegree ≤ M := (deg_sparse ..).trans hm
  have hn : ‖p‖ ≤ exp U * exp R := by
    refine (norm_sum_le_of_le _ (n := fun _ => exp R) ?_).trans ?_
    · intro i _
      rw [norm_monomial, boxVal, Int.norm_natCast]
      exact (Nat.lt_ceil.mp (x i).isLt).le
    · simpa using mul_le_mul_of_nonneg_right hc (exp_pos R).le
  have hu : U ≤ (M:ℝ)*U := le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr hM)
  have hm' : (M:ℝ) ≤ M*U := le_mul_of_one_le_right (by positivity) hU
  refine ⟨hd, hn.trans (by rw [← exp_add, exp_le_exp]; linarith only [hu, hU]), fun α v => ?_⟩
  refine (coeff_bound p α v (fun i => hb i v)).trans ?_
  have hplus : exp U + 1 ≤ exp (U+1) := by
    rw [exp_add]
    linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos U).le,
      Real.one_le_exp_iff.mpr (by linarith : 0 ≤ U)]
  have h0 : 1 ≤ exp (U+1) := Real.one_le_exp_iff.mpr (by linarith)
  refine (mul_le_mul hn ((pow_le_pow_left₀ (by positivity) hplus _).trans
    (pow_le_pow_right₀ h0 hd)) (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
  linarith only [hu, hm', hU]

omit [NumberField L] in
lemma Modest.mul_bound {p : MvPolynomial ι ℤ} (hp : Modest b M R p)
    (y : 𝓞 L) (J : ℝ) (α : Mon ι (s - 1)) (v : InfinitePlace L) (hy : v (y : L) ≤ exp J) :
    v (((y • jetAt s b p) α : 𝓞 L) : L) ≤ exp (J + R) := by
  change v (algebraMap (𝓞 L) L (y * jetAt s b p α)) ≤ _
  rw [map_mul, map_mul, exp_add]
  exact mul_le_mul hy (hp.coeff_le α.val v) (apply_nonneg v _) (exp_pos _).le

variable [Finite ι]

set_option maxHeartbeats 1400000 in
lemma quotient (hs : 0 < s)
    {idx : Fin (Module.finrank ℚ L) → Mon ι m} {σ : Fin (Module.finrank ℚ L) → (𝓞 L →+* ℂ)}
    (hz : IsUnit (evalMat idx fun i => σ i ∘ b))
    (hU : 1 ≤ U) (hb : ∀ i (v : InfinitePlace L), v (b i : L) ≤ exp U)
    (hc : ((Module.finrank ℚ L) : ℝ) * (Fintype.card (Mon ι (s - 1))) ≤ exp U)
    (hdeg : s * (s * m) + s ≤ M) (hR : (64 : ℝ) * (Fintype.card (Mon ι (s - 1))) * (M * U) ≤ R)
    (y : 𝓞 L) {J : ℝ} (hJ : 0 ≤ J) (hy : ∀ v : InfinitePlace L, v (y : L) ≤ exp J) :
    ∃ P Q : MvPolynomial ι ℤ,
      Modest b M (2 * R) P ∧ Modest b M (J + 2 * R) Q ∧
      constantCoeff (expandAt b P) ≠ 0 ∧ jetAt s b Q = y • jetAt s b P := by
  classical
  obtain ⟨idx', hi⟩ := injective_jet_sparse hz hs
  let p (a : Box (Fin (Module.finrank ℚ L)) R) := sparse idx (boxVal a)
  let q (c : Box (Fin (Module.finrank ℚ L) × (Mon ι (s - 1))) (J + R)) := sparse idx' (boxVal c)
  have hm : m ≤ M := by 
    have h1 : m ≤ s*m := Nat.le_mul_of_pos_left _ hs
    have h2 : s*m ≤ s*(s*m) := Nat.le_mul_of_pos_left _ hs
    omega
  have hM : 1 ≤ M := by omega
  have hj : 1 ≤ ((Fintype.card (Mon ι (s - 1))) : ℝ) := by exact_mod_cast Fintype.card_pos
  let E := 8 * (M * U)
  have hp a : Modest b M (R + E) (p a) :=
    modest_box idx hm hM hU hb (by
      rw [Fintype.card_fin]
      exact (le_mul_of_one_le_right (by positivity) hj).trans hc) a
  have hq c : Modest b M (J + R + E) (q c) :=
    modest_box idx' hdeg hM hU hb (by
      simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using hc) c

  have hpb a (α : (Mon ι (s - 1))) (v : InfinitePlace L) :
      v (((y • jetAt s b (p a)) α : 𝓞 L) : L) ≤ exp (J + R + E) := by
    rw [add_assoc]
    exact (hp a).mul_bound y J α v (hy v)
  have hE : (Fintype.card (Mon ι (s - 1))) * (E + 4) < R := by 
    have hun : 1 ≤ (M:ℝ)*U := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hM) hU
    have he : E+4 < 64*(M*U) := by unfold E; linarith only [hun]
    refine lt_of_lt_of_le ?_ hR
    rw [mul_assoc (64:ℝ), mul_left_comm 64]
    exact mul_lt_mul_of_pos_left he (lt_of_lt_of_le zero_lt_one hj)
  have hE0 : 0 ≤ E := by unfold E; positivity
  have hR' : E + 1 ≤ R := by 
    have ht := le_mul_of_one_le_left (by linarith only [hE0] : 0 ≤ E+4) hj
    linarith only [hE,ht]
  have hR0 : 0 ≤ R := by linarith only [hE0, hR']
  obtain ⟨a, a', c, c', hne, he⟩ :=
    collision (fun a => y • jetAt s b (p a)) (fun c => jetAt s b (q c))
      (by simpa only [Fintype.card_fin] using box_card (Fin (Module.finrank ℚ L)) R)
      (by simpa only [Fintype.card_prod, Fintype.card_fin] using box_card (Fin (Module.finrank ℚ L) × (Mon ι (s - 1))) (J + R))
      hpb (fun c α v => (hq c).coeff_le α.val v) (hi.comp boxVal_inj) (by positivity) hE

  refine ⟨p a - p a', q c - q c', (hp a).sub (hp a') (by linarith only [hR']),
    (hq c).sub (hq c') (by linarith only [hR']), ?_, ?_⟩
  · rw [map_sub, map_sub]
    exact sub_ne_zero.mpr ((injective_value_sparse hz).ne (boxVal_inj.ne hne))
  · rw [map_sub, map_sub, smul_sub]
    exact he

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.Denominators
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open NumberField Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s : ℕ}

section

variable {ι κ : Type*} {R S : Type*} [CommRing R] [CommRing S]

lemma trunc_rename_map (f : R →+* S) (g : ι → κ) {p q : MvPolynomial ι R}
    (h : trunc s p = trunc s q) :
    trunc s (rename g (map f p)) = trunc s (rename g (map f q)) := by
  let φ := (rename g).toRingHom.comp (map f)
  have hφ : idealOfVars ι R ^ s ≤ (idealOfVars κ S ^ s).comap φ := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    refine Ideal.pow_right_mono ?_ s
    rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change rename g (map f (X i)) ∈ idealOfVars κ S
    rw [map_X, rename_X]
    exact Ideal.subset_span (Set.mem_range_self _)
  change trunc s (φ p) = trunc s (φ q)
  rw [Ideal.Quotient.eq, ← map_sub]
  exact Ideal.mem_comap.mp (hφ (Ideal.Quotient.eq.mp h))

lemma expandAt_rename (f : R →+* S) (g : ι → κ) {b : ι → R} {a : κ → S}
    (ha : ∀ i, a (g i) = f (b i)) (p : MvPolynomial ι ℤ) :
    expandAt a (rename g p) = rename g (map f (expandAt b p)) := by
  rw [map_expandAt]
  have h : (expandAt a).comp (rename g).toRingHom =
      (rename g).toRingHom.comp (expandAt (f ∘ b)) := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int ..) fun i => ?_
    simp [expandAt_apply, ha]
  exact DFunLike.congr_fun h p

lemma trunc_of_jetAt (f : R →+* S) (g : ι → κ) {b : ι → R} {a : κ → S}
    (ha : ∀ i, a (g i) = f (b i)) (hs : 0 < s) {p q : MvPolynomial ι ℤ} {y : R}
    (h : jetAt s b q = y • jetAt s b p) :
    trunc s (expandAt a (rename g q)) = trunc s (C (f y) * expandAt a (rename g p)) := by
  have ht : trunc s (expandAt b q) = trunc s (C y * expandAt b p) := by
    rw [trunc_eq_iff hs]
    rw [← smul_eq_C_mul, map_smul]
    exact h
  rw [expandAt_rename f g ha, expandAt_rename f g ha]
  simpa only [map_mul, map_C, rename_C] using trunc_rename_map f g ht

end

variable {κ : Type*}

def clearDen (s : ℕ) (t : κ) (p q : MvPolynomial κ ℤ) : MvPolynomial κ ℤ :=
  q * X t * ∑ i ∈ Finset.range s, (1 - p * X t) ^ i

lemma geom {R : Type*} [CommRing R] {p q t y : R}
    (hz : (1 - p * t) ^ s = 0) (hq : q = y * p) :
    q * t * (∑ i ∈ Finset.range s, (1 - p * t) ^ i) = y := by
  have h := mul_neg_geom_sum (1 - p * t) s
  rw [sub_sub_cancel, hz, sub_zero] at h
  rw [hq, mul_assoc y, mul_assoc y, h, mul_one]

lemma clearDen_jet {R : Type*} [CommRing R] {t : κ} {a : κ → R} {y : R}
    {p q : MvPolynomial κ ℤ} (ht : constantCoeff (expandAt a p) * a t = 1)
    (hq : trunc s (expandAt a q) = trunc s (C y * expandAt a p)) :
    trunc s (expandAt a (clearDen s t p q)) = trunc s (C y) := by
  have hh : constantCoeff (1 - expandAt a p * expandAt a (X t)) = 0 := by
    have : constantCoeff (expandAt a (X t)) = a t := by simp [expandAt_apply]
    rw [map_sub, map_one, map_mul, this, ht, sub_self]
  have hz := trunc_pow hh s
  rw [map_pow, map_sub, map_one, map_mul] at hz
  rw [map_mul] at hq
  simp only [clearDen, map_mul, map_sum, map_pow, map_sub, map_one]
  exact geom hz hq

variable {M : ℕ}

lemma clearDen_deg (s : ℕ) (t : κ) {p q : MvPolynomial κ ℤ}
    (hp : p.totalDegree ≤ M) (hq : q.totalDegree ≤ M) :
    (clearDen s t p q).totalDegree ≤ (M + 1) + s * (M + 1) := by
  have h {p : MvPolynomial κ ℤ} (hp : p.totalDegree ≤ M) :
      (p * X t).totalDegree ≤ M + 1 :=
    (totalDegree_mul ..).trans (add_le_add hp (by simp))
  refine (totalDegree_mul ..).trans (add_le_add (h hq)
    (totalDegree_finsetSum_le fun i hi => ?_))
  exact (totalDegree_pow ..).trans (Nat.mul_le_mul (Finset.mem_range.mp hi).le
    ((totalDegree_sub ..).trans (max_le (by simp) (h hp))))

variable {R J : ℝ}

lemma mul_X_bound (t : κ) (p : MvPolynomial κ ℤ) : ‖p * X t‖ ≤ ‖p‖ :=
  (norm_mul_le ..).trans (by simp)

set_option maxHeartbeats 1400000 in
lemma clearDen_norm (hs : 0 < s) (t : κ) {p q : MvPolynomial κ ℤ}
    (hR : 1 ≤ R) (hp : ‖p‖ ≤ exp (2 * R)) (hq : ‖q‖ ≤ exp (J + 2 * R)) :
    ‖clearDen s t p q‖ ≤ exp (J + 32 * s * R) := by
  have h : ‖1 - p * X t‖ ≤ exp (4 * R) := by
    refine (norm_sub_le ..).trans ((add_le_add norm_one.le ((mul_X_bound ..).trans hp)).trans ?_)
    have t := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*R)) (Real.exp_pos (2*R)).le
    have e : exp (4 * R) = exp (2 * R) * exp (2 * R) := by rw [← exp_add]; congr 1;ring
    rw [e]
    nlinarith only [t, hR, Real.one_le_exp_iff.mpr (by linarith : 0 ≤ 2 * R)]
  have hi (i : ℕ) (hi : i ∈ Finset.range s) : ‖(1 - p * X t) ^ i‖ ≤ exp (4 * R) ^ s := by
    refine (norm_pow_le ..).trans ((pow_le_pow_left₀ (norm_nonneg _) h _).trans ?_)
    exact pow_le_pow_right₀ (one_le_exp_iff.mpr (by positivity)) (Finset.mem_range.mp hi).le
  refine (norm_mul_le ..).trans ((mul_le_mul ((mul_X_bound ..).trans hq)
    (norm_sum_le_of_le _ hi) (norm_nonneg _) (exp_pos _).le).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have sx : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have ss : (s:ℝ) ≤ exp s := by linarith only [Real.add_one_le_exp (s:ℝ)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ss (by positivity : 0 ≤ exp (4*R)^s)) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
  linarith only [le_mul_of_one_le_right (by positivity : 0 ≤ (s:ℝ)) hR,
    le_mul_of_one_le_left (by positivity : 0 ≤ R) sx, hR]

lemma hasse_of_trunc [DecidableEq κ] {K : Type*} [CommRing K] {a : κ → K} {y : K}
    {p : MvPolynomial κ ℤ} (hs : 0 < s) (h : trunc s (expandAt a p) = trunc s (C y))
    (α : κ →₀ ℕ) (hα : α.degree < s) :
    eval₂Hom (Int.castRingHom K) a (hasse α p) = if α = 0 then y else 0 := by
  rw [trunc_eq_iff hs] at h
  have hh : coeff α (expandAt a p) = coeff α (C y) := congrFun h ⟨α, by omega⟩
  rw [expandAt_apply, coeff_translate, hasse_map, eval_map, coeff_C_apply] at hh
  simpa only [eq_comm (a := 0) (b := α)] using! hh

set_option maxHeartbeats 1400000 in
lemma encoded_of_quotient {ℓ : ℕ} {L : Type} [Field L] [NumberField L]
    {b : Fin ℓ → 𝓞 L} {y : 𝓞 L} {P Q : MvPolynomial (Fin ℓ) ℤ}
    (hs : 0 < s) (hM : 1 ≤ M) (hR : M ≤ R)
    (hb : ∀ i (v : InfinitePlace L), v (b i : L) ≤ exp R)
    (hP : Modest b M (2 * R) P) (hQ : Modest b M (J + 2 * R) Q)
    (hne : constantCoeff (expandAt b P) ≠ 0)
    (hj : jetAt s b Q = y • jetAt s b P)
    {B : ℝ} (hB : (1024 : ℝ) * (s : ℝ) ^ 2 * M * R ≤ B) :
    Encoded s (ℓ + 1) y J B := by
  let d := constantCoeff (expandAt b P)
  let f := algebraMap (𝓞 L) L
  have hd : f d ≠ 0 := by
    intro h
    exact hne (Subtype.ext h)
  let a : Fin (ℓ + 1) → L := Fin.cons (f d)⁻¹ (f ∘ b)
  have ha i : a (Fin.succ i) = f (b i) := by simp [a]
  have ha0 : a 0 = (f d)⁻¹ := by simp [a]
  let P' := rename Fin.succ P
  let Q' := rename Fin.succ Q

  let D := (M + 1) + s * (M + 1)
  let H := 32 * s * R
  have hD : s ≤ D := Nat.le_add_left_of_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have sm : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have mm : 1 ≤ (M:ℝ) := Nat.one_le_cast.mpr hM
  have dmax : (D:ℝ) ≤ 4*s*M := by
    unfold D
    push_cast
    nlinarith only [sm,mm,mul_le_mul_of_nonneg_left mm (by positivity : 0 ≤ (s:ℝ)),
      mul_le_mul_of_nonneg_right sm (by positivity : 0 ≤ (M:ℝ))]
  have hs' : 1 + (D : ℝ) ≤ H := by
    unfold H
    linarith only [dmax, mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ (s:ℝ)),
      one_le_mul_of_one_le_of_one_le sm mm]
  have rpos : 0 ≤ R := (Nat.cast_nonneg M).trans hR
  have hc : D * H ≤ B := by 
    refine le_trans (mul_le_mul_of_nonneg_right dmax (by unfold H; positivity)) (le_trans ?_ hB)
    unfold H
    nlinarith only [show 0 ≤ (s:ℝ)^2 * M * R by positivity]
  have hR' : 1 ≤ R := (Nat.one_le_cast.mpr hM).trans hR
  have hH : 2 * R ≤ H := by 
    unfold H
    linarith only [le_mul_of_one_le_left (by positivity : 0 ≤ R) sm,hR']

  refine ⟨D, hD, H, hs', hc, clearDen s 0 P' Q', ?_, ?_, a, ?_, ?_⟩
  · exact clearDen_deg s 0 ((totalDegree_rename_le ..).trans hP.deg)
      ((totalDegree_rename_le ..).trans hQ.deg)
  · refine (clearDen_norm hs 0 hR' ((norm_rename_le ..).trans hP.norm_le)
      ((norm_rename_le ..).trans hQ.norm_le)).trans ?_
    have h : H ≤ B := by 
      exact (le_mul_of_one_le_left (by linarith only [hs', Nat.cast_nonneg (α:=ℝ) D])
        (Nat.one_le_cast.mpr (hs.trans_le hD))).trans hc
    exact exp_le_exp.mpr (by gcongr)
  · have h1 (v : InfinitePlace L) : v (f 1) ≤ exp H := by
      rw [map_one, map_one, one_le_exp_iff]
      linarith only [hR', hH]
    intro i
    refine Fin.cases ?_ (fun t => ?_) i
    · refine ⟨1, d, hne, ?_, fun v =>
        ⟨h1 v, (hP.coeff_le 0 v).trans (exp_le_exp.mpr hH)⟩⟩
      change a 0 * f d = f 1
      rw [ha0, inv_mul_cancel₀ hd, map_one]
    · have h : R ≤ H := by linarith only [hR', hH]
      refine ⟨b t, 1, one_ne_zero, ?_, fun v =>
        ⟨(hb t v).trans (exp_le_exp.mpr h), h1 v⟩⟩
      change a _ * f 1 = f (b t)
      rw [ha, map_one, mul_one]
  · refine hasse_of_trunc hs (clearDen_jet ?_ (trunc_of_jetAt f Fin.succ ha hs hj))
    rw [expandAt_rename f Fin.succ ha, constantCoeff_rename, constantCoeff_map, ha0]
    exact mul_inv_cancel₀ hd

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.Existence
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open NumberField Real OAI.NumberTheory.Transcendence.PolyAction

lemma mon_count (ℓ n : ℕ) :
    n ^ ℓ ≤ Fintype.card (Mon (Fin ℓ) (ℓ * n)) := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos ℓ)
  rw [Mon.card, Fintype.card_fin, ← Nat.descFactorial_eq_factorial_mul_choose]
  refine (Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)).trans ?_
  rw [← mul_pow]
  exact le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_sub_le_descFactorial _ _)

variable {ℓ s : ℕ}

lemma of_params {L : Type} [Field L] [NumberField L] (y : 𝓞 L) (J : ℝ)
    (hJ : 0 ≤ J) (hy : ∀ v : InfinitePlace L, v (y : L) ≤ exp J)
    (hs : 0 < s) (m : ℕ) (U B : ℝ) :
    let d := Module.finrank ℚ L
    let j := Fintype.card (Mon (Fin ℓ) (s - 1))
    let M := s * (s * m) + s
    let R := (64 : ℝ) * j * (M * U)
    d ≤ Fintype.card (Mon (Fin ℓ) m) →
    1 ≤ U →
    d * (64 * rootDiscr L * (d * (m : ℝ))) ≤ exp U →
    (d : ℝ) * j ≤ exp U →
    1024 * (s : ℝ) ^ 2 * M * R ≤ B →
    Encoded s (ℓ + 1) y J B := by
  intro d j M R hd hU hg hc hB
  have hj : 1 ≤ j := Fintype.card_pos
  have hM : 1 ≤ M := by unfold M; omega
  obtain ⟨b, hb, σ, idx, hz⟩ := generators L hd
  have hb' i v := (hb i v).trans hg
  obtain ⟨P, Q, hP, hQ, hne, he⟩ :=
    quotient hs (σ := σ) hz hU hb' hc (M := M) le_rfl (R := R) le_rfl y hJ hy
  have h : M ≤ R ∧ U ≤ R := by 
    have h64 : 1 ≤ 64 * (j:ℝ) := by linarith only [(Nat.one_le_cast.mpr hj : 1 ≤ (j:ℝ))]
    have m1 : 1 ≤ (M:ℝ) := Nat.one_le_cast.mpr hM
    have hu : M * U ≤ R := le_mul_of_one_le_left (by positivity) h64
    exact ⟨(le_mul_of_one_le_right (by positivity) hU).trans hu,
      (le_mul_of_one_le_left (by positivity) m1).trans hu⟩
  exact encoded_of_quotient hs hM h.1 (fun i v => (hb' i v).trans (by gcongr; exact h.2))
    hP hQ hne he hB

open OAI.NumberTheory.Transcendence.Exponential.RR.K.SpanCost

set_option maxHeartbeats 1400000 in
lemma encode (hs : 0 < s) (hℓ : 0 < ℓ) (u : ℝ) (hu : 3 / ℓ ≤ u)
    (k : ℝ) (hk : 100 ≤ k) (hℓk : ℓ ≤ k) (hsk : s ≤ k)
    (hjk : Fintype.card (Mon (Fin ℓ) (s - 1)) ≤ k)
    (L : Type) [Field L] [NumberField L] (y : 𝓞 L) (J : ℝ)
    (hJ : 0 ≤ J) (hy : ∀ v : InfinitePlace L, v (y : L) ≤ exp J) :
    Encoded s (ℓ + 1) y J (k ^ 100 * cost u L) := by
  let d := Module.finrank ℚ L
  let j := Fintype.card (Mon (Fin ℓ) (s - 1))
  have hd : 1 ≤ (d : ℝ) := by exact_mod_cast Module.finrank_pos
  have hj : 1 ≤ j := Fintype.card_pos
  change j ≤ k at hjk
  have he : log (rootDiscr L) = normalizedLogDiscriminant L := by
    simp [normalizedLogDiscriminant, log_rootDiscr]
  have hr := root_one_le L
  have hδ : 0 ≤ normalizedLogDiscriminant L := he ▸ Real.log_nonneg hr

  let X := (d : ℝ) ^ (ℓ : ℝ)⁻¹
  have hX : 1 ≤ X := one_le_rpow hd (by positivity)
  have heq : X ^ ℓ = (d : ℝ) := rpow_inv_natCast_pow (by positivity) hℓ.ne'
  have hcub : X ^ 3 ≤ (d : ℝ) ^ u := by
    unfold X
    rw [← rpow_mul_natCast (by positivity : (0 : ℝ) ≤ d)]
    refine rpow_le_rpow_of_exponent_le hd ?_
    simpa [div_eq_mul_inv, mul_comm] using hu

  let m := ℓ * ⌈X⌉₊
  have x0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have k1 : 1 ≤ k := by linarith
  have k0 : 0 < k := by linarith
  have hm : 1 ≤ m ∧ m ≤ k ^ 2 * X := by
    constructor
    · exact Nat.mul_pos hℓ (Nat.ceil_pos.mpr x0)
    · unfold m
      rw [Nat.cast_mul, sq, mul_assoc]
      apply mul_le_mul hℓk _ (by positivity) k0.le
      linarith only [Nat.ceil_lt_add_one x0.le, hX, mul_le_mul_of_nonneg_right hk x0.le]
  let U := k ^ 4 * X * (1 + normalizedLogDiscriminant L)
  have base100 : 100 ≤ k*X := hk.trans (le_mul_of_one_le_right k0.le hX)
  have ka : k ≤ k*X := le_mul_of_one_le_right k0.le hX
  have xa : X ≤ k*X := le_mul_of_one_le_left x0.le k1
  have room : 8*(k*X) + normalizedLogDiscriminant L ≤ U := by
    have hk4 : 8*k ≤ k^4 := by
      have hh : 8 * k ≤ k^2 := by nlinarith only [hk]
      exact hh.trans (pow_le_pow_right₀ k1 (by decide))
    calc
      _ ≤ 8*(k*X)*(1 + normalizedLogDiscriminant L) := by nlinarith only [base100,hδ]
      _ = (8*k)*X*(1 + normalizedLogDiscriminant L) := by ring
      _ ≤ _ := by unfold U;gcongr
  have dlog : log d ≤ k*X := by
    rw [← heq, Real.log_pow]
    exact (mul_le_mul_of_nonneg_left (Real.log_le_self x0.le) (Nat.cast_nonneg ℓ)).trans
      (mul_le_mul_of_nonneg_right hℓk x0.le)

  apply of_params y J hJ hy hs m U
  · refine le_trans ?_ (mon_count ℓ _)
    exact_mod_cast show (d : ℝ) ≤ (⌈X⌉₊ : ℝ) ^ ℓ by
      rw [← heq]
      exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  · linarith only [room,base100,hδ]
  · change d * (64 * rootDiscr L * (d * (m : ℝ))) ≤ exp U
    have hp : 0 < rootDiscr L := by linarith only [hr]
    have dm : 0 < (d:ℝ) := by linarith only [hd]
    have mm : 0 < (m:ℝ) := by exact_mod_cast hm.1
    have mlog : log m ≤ 2*k + X := by
      refine (Real.log_le_log mm hm.2).trans ?_
      rw [Real.log_mul (by positivity) x0.ne', Real.log_pow]
      norm_num
      linarith only [Real.log_le_self k0.le,Real.log_le_self x0.le]
    rw [← Real.log_le_iff_le_exp (by positivity)]
    rw [Real.log_mul dm.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hp.ne', Real.log_mul dm.ne' mm.ne', he]
    linarith only [room, ka, xa, base100, dlog, mlog,Real.log_le_self (by norm_num : (0:ℝ) ≤ 64)]
  · change (d : ℝ) * j ≤ exp U
    have dj : 0 < (j:ℝ) := by exact_mod_cast hj
    have dm : 0 < (d:ℝ) := by linarith only [hd]
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul dm.ne' dj.ne']
    linarith only [room, base100,dlog,Real.log_le_self dj.le, hjk, ka,hδ]
  · let M := s * (s * m) + s
    change 1024 * (s : ℝ) ^ 2 * M * (64 * j * (M * U)) ≤
      k ^ 100 * ((d : ℝ) ^ u * (1 + normalizedLogDiscriminant L))
    have mm : (M:ℝ) ≤ k^5*X := by
      unfold M
      push_cast
      have bh : k ≤ k^4 * X :=
        (le_self_pow₀ k1 (by decide : (4:ℕ) ≠ 0)).trans (le_mul_of_one_le_right (by positivity) hX)
      calc
        _ ≤ k*(k*(k^2*X))+k := by gcongr;exact hm.2
        _ = k^4 * X + k := by ring
        _ ≤ k^5 * X := by linarith only [bh, k0, mul_le_mul_of_nonneg_right hk (show 0 ≤ k^4*X by positivity)]
    have hc : 65536 * k^17 ≤ k^100 := by
      have hkc : (65536:ℝ) ≤ k^3 :=
        (by norm_num : (65536:ℝ) ≤ 100^3).trans (pow_le_pow_left₀ (by norm_num) hk _)
      refine (mul_le_mul_of_nonneg_right hkc (by positivity : 0 ≤ k^17)).trans ?_
      rw [← pow_add];exact pow_le_pow_right₀ k1 (by decide)
    calc
      _ ≤ 1024 * k^2 * (k^5*X) * (64*k*(k^5*X * U)) := by
        have hu0 : 0 ≤ U := by unfold U;positivity
        gcongr
      _ = 65536 * k^17 * (X^3 * (1 + normalizedLogDiscriminant L)) := by unfold U;ring
      _ ≤ _ := by gcongr

theorem constantJetBound : ConstantJetBound := by
  intro s hs u hu
  obtain ⟨ℓ, h⟩ := exists_nat_gt (3 / u)
  have hℓ : 0 < (ℓ : ℝ) := lt_trans (by positivity) h
  have hℓu : 3 / ℓ ≤ u := by
    rw [div_le_iff₀ hℓ, mul_comm, ← div_le_iff₀ hu]
    exact h.le
  let j := Fintype.card (Mon (Fin ℓ) (s - 1))
  let k := max (max (100 : ℝ) ℓ) (max (s : ℝ) j)
  have hk : 100 ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨ℓ + 1, Nat.succ_pos _, k ^ 100, one_le_pow₀ (by linarith only [hk]), ?_⟩
  exact encode (by omega) (by exact_mod_cast hℓ) u hℓu k hk
    (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end
