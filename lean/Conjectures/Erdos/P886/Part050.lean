import Conjectures.Erdos.P886.Part049

-- Arithmetic work from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Adapted to 4.36.0, using parts of the port at goldbach-proofs 4c30c74f242f249bc362662202547678ec81e5d3.
-- Short intervals application by Peilin Liu with OpenAI Codex.
-- Apache License, Version 2.0. Full sources and credits appear in P886.

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.TaylorCoefficients
noncomputable section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open scoped Matrix
variable {ι κ ν : Type*} {R S : Type*} [CommRing R] [CommRing S] {m s : ℕ}
abbrev trunc (s : ℕ) :=
  Ideal.Quotient.mk (idealOfVars ι R ^ s)
lemma trunc_eq_iff (hs : 0 < s) (p q : MvPolynomial ι R) :
    trunc s p = trunc s q ↔ coeffVec (s - 1) p = coeffVec (s - 1) q := by
  rw [Ideal.Quotient.eq, mem_pow_idealOfVars_iff']
  simp only [coeff_sub, sub_eq_zero]
  constructor
  · exact fun h => funext fun α => h _ (lt_of_le_of_lt α.le (by omega))
  · exact fun h α hα => congrFun h ⟨α, by omega⟩
lemma trunc_pow {p : MvPolynomial ι R} (hp : constantCoeff p = 0) (s : ℕ) :
    trunc s (p ^ s) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine Ideal.pow_mem_pow ?_ _
  rw [← pow_one (idealOfVars ι R), mem_pow_idealOfVars_iff']
  intro α h
  have : α = 0 := by simpa [Finsupp.degree_eq_zero_iff] using h
  subst α
  exact hp
section
variable [Fintype κ] (idx : κ → Mon ι m)
def sparse (x : κ → R) : MvPolynomial ι R :=
  ∑ j, monomial (idx j).val (x j)
lemma deg_sparse (x : κ → R) : (sparse idx x).totalDegree ≤ m :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_monomial_le ..).trans (idx j).le
lemma map_sparse (f : R →+* S) (x : κ → R) :
    map f (sparse idx x) = sparse idx (f ∘ x) := by simp [sparse]
lemma eval_sparse (x : κ → R) (z : κ → ι → R) (i : κ) :
    eval (z i) (sparse idx x) = (evalMat idx z *ᵥ x) i := by
  rw [sparse, map_sum]
  exact Finset.sum_congr rfl fun j _ => eval_monomial.trans (mul_comm ..)
end
variable {idx : κ → Mon ι m}
section
variable [Fintype κ] [DecidableEq κ] {z : κ → ι → R}
lemma exists_indicator (hz : IsUnit (evalMat idx z)) (s : ℕ) (j : κ) :
    ∃ p : MvPolynomial ι R, p.totalDegree ≤ s * (s * m) ∧
      ∀ i, trunc s (translate (z i) p) = if i = j then 1 else 0 := by
  obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hz
    (fun i => if i = j then 1 else 0)
  let e := sparse idx x
  refine ⟨1 - (1 - e ^ s) ^ s, ?_, ?_⟩
  · have bound (q : MvPolynomial ι R) (n) (h : q.totalDegree ≤ n) :
        (1 - q ^ s).totalDegree ≤ s * n :=
      (totalDegree_sub ..).trans (max_le (by simp)
        ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ h)))
    exact bound _ _ (bound _ _ (deg_sparse ..))
  · intro i
    have he : constantCoeff (translate (z i) e) = if i = j then 1 else 0 := by
      rw [constantCoeff_translate, eval_sparse, hx]
    simp only [map_sub (translate (z i)), map_one (translate (z i)), map_pow (translate (z i))]
    rw [map_sub, map_one]
    split_ifs at he ⊢
    · rw [trunc_pow, sub_zero]
      rw [map_sub, map_one, map_pow, he, one_pow, sub_self]
    · rw [map_pow, map_sub, map_one, trunc_pow he, sub_zero, one_pow, sub_self]
lemma interpolate [Finite ι] (hz : IsUnit (evalMat idx z)) (hs : 0 < s)
    (y : κ → Mon ι (s - 1) → R) :
    ∃ p : MvPolynomial ι R, p.totalDegree ≤ s * (s * m) + s ∧
      ∀ i, coeffVec (s - 1) (translate (z i) p) = y i := by
  choose e de he using exists_indicator hz s
  refine ⟨∑ j, e j * translate (-z j) (fromCoeffs (y j)), ?_, fun i => ?_⟩
  · refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul ..).trans
      (add_le_add (de j) ((totalDegree_translate_le ..).trans ?_))
    exact (totalDegree_fromCoeffs _).trans (Nat.sub_le ..)
  · refine Eq.trans ?_ (coeffVec_fromCoeffs _)
    rw [← trunc_eq_iff hs]
    simp [he, translate_translate]
end
def jetMat (s : ℕ) (q : ν → Mon ι m) (z : κ → ι → R) :
    Matrix (κ × Mon ι (s - 1)) ν R :=
  Matrix.of fun i j => coeffVec _ (translate (z i.1) (monomial (q j).val 1)) i.2
lemma jetMat_sparse [Fintype ν] (s : ℕ) (q : ν → Mon ι m) (x : ν → R)
    (z : κ → ι → R) (i : κ) (α : Mon ι (s - 1)) :
    coeffVec _ (translate (z i) (sparse q x)) α = (jetMat s q z *ᵥ x) (i, α) := by
  rw [sparse, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show monomial (q j).val (x j) = x j • monomial (q j).val (1 : R)
      by simp [smul_monomial],
    map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_comm ..
variable {K : Type*} [Field K]
lemma jetMat_minor [Fintype κ] [DecidableEq κ] [Finite ι] [DecidableEq ι]
    {z : κ → ι → K} (hz : IsUnit (evalMat idx z)) (hs : 0 < s) :
    ∃ q : κ × Mon ι (s - 1) → Mon ι (s * (s * m) + s), IsUnit (jetMat s q z) := by
  let M := s * (s * m) + s
  let A := jetMat (m := M) s id z
  have surj : Function.Surjective A.mulVec := by
    intro y
    obtain ⟨p, dp, hp⟩ := interpolate hz hs (fun i α => y (i, α))
    refine ⟨coeffVec M p, ?_⟩
    funext ⟨i, α⟩
    have he : sparse id (coeffVec M p) = p := fromCoeffs_coeffVec dp
    unfold A
    rw [← jetMat_sparse, he, hp]
  have hrank : A.rank = Fintype.card (κ × Mon ι (s - 1)) := by
    change Function.Surjective A.mulVecLin at surj
    rw [Matrix.rank, LinearMap.range_eq_top.mpr surj]
    simp
  obtain ⟨q, hq⟩ := A.exists_independent_cols hrank.ge
  exact ⟨q, Matrix.linearIndependent_cols_iff_isUnit.mp hq⟩
def expandAt (b : ι → R) : MvPolynomial ι ℤ →+* MvPolynomial ι R :=
  (translate b).toRingHom.comp (map (Int.castRingHom R))
lemma expandAt_apply (b : ι → R) (p : MvPolynomial ι ℤ) :
    expandAt b p = translate b (map (Int.castRingHom R) p) := rfl
lemma map_expandAt (f : R →+* S) (b : ι → R) (p : MvPolynomial ι ℤ) :
    map f (expandAt b p) = expandAt (f ∘ b) p := by
  rw [expandAt_apply, expandAt_apply, map_translate, map_map,
    RingHom.ext_int (f.comp _) (Int.castRingHom S)]
def jetAt (s : ℕ) (b : ι → R) :
    MvPolynomial ι ℤ →+ (Mon ι (s - 1) → R) :=
  (coeffVec _).toAddMonoidHom.comp (expandAt b).toAddMonoidHom
lemma jetAt_apply (s : ℕ) (b : ι → R) (p : MvPolynomial ι ℤ) :
    jetAt s b p = coeffVec (s - 1) (expandAt b p) := rfl
variable [CharZero K] [Fintype κ] [DecidableEq κ] {b : ι → R} {σ : κ → R →+* K}
lemma inj_via_matrix (A : Matrix κ κ K) (hA : IsUnit A) (x y : κ → ℤ)
    (h : A *ᵥ (Int.castRingHom K ∘ x) = A *ᵥ (Int.castRingHom K ∘ y)) :
    x = y := by
  funext i
  exact Int.cast_injective (α := K) (congrFun (Matrix.mulVec_injective_iff_isUnit.mpr hA h) i)
lemma injective_value_sparse (hz : IsUnit (evalMat idx fun i => σ i ∘ b)) :
    Function.Injective (fun x => constantCoeff (expandAt b (sparse idx x))) := by
  intro x y h
  apply inj_via_matrix _ hz
  funext i
  rw [← eval_sparse, ← eval_sparse]
  have hh := congrArg (σ i) h
  simp only [← constantCoeff_map, map_expandAt] at hh
  simpa only [expandAt_apply, constantCoeff_translate, map_sparse] using hh
lemma injective_jet_sparse [Finite ι] (hz : IsUnit (evalMat idx fun i => σ i ∘ b))
    (hs : 0 < s) :
    ∃ q : κ × Mon ι (s - 1) → Mon ι (s * (s * m) + s),
      Function.Injective (fun x => jetAt s b (sparse q x)) := by
  classical
  obtain ⟨q, hq⟩ := jetMat_minor hz hs
  refine ⟨q, fun x y h => inj_via_matrix _ hq x y ?_⟩
  funext ⟨i, α⟩
  rw [← jetMat_sparse, ← jetMat_sparse]
  have hh := congrArg (σ i) (congrFun h α)
  simp only [jetAt_apply, coeffVec_apply, ← coeff_map, map_expandAt] at hh
  simpa only [expandAt_apply, map_sparse, coeffVec_apply] using hh
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

-- OAI.NumberTheory.Transcendence.Packing
noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Packing
open MeasureTheory MeasureTheory.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {α : Type*} {r R : ℝ}
theorem card_le (hr : 0 < r) (hR : 0 ≤ R) (s : Finset α) (f : α → E) (c : E)
    (hb : ∀ x ∈ s, dist (f x) c ≤ R)
    (hs : (s : Set α).Pairwise fun x y => r ≤ dist (f x) (f y)) :
    (s.card : ℝ) ≤ (1 + 2 * R / r) ^ Module.finrank ℝ E := by
  borelize E
  let μ : Measure E := addHaar
  have : ProperSpace E := FiniteDimensional.proper_real E
  have vol (x : E) (t : ℝ) (ht : 0 < t) :
      μ.real (Metric.ball x t) = t ^ Module.finrank ℝ E * μ.real (Metric.ball 0 1) := by
    simp [Measure.real, μ.addHaar_ball_of_pos x ht, ENNReal.toReal_ofReal (pow_nonneg ht.le _)]
  have sub : ⋃ x ∈ s, Metric.ball (f x) (r / 2) ⊆ Metric.ball c (r / 2 + R) :=
    Set.iUnion₂_subset fun x hx y hy =>
      (dist_triangle y (f x) c).trans_lt (add_lt_add_of_lt_of_le hy (hb x hx))
  have h := measureReal_mono (μ := μ) sub
  have disj : (s : Set α).PairwiseDisjoint (fun x => Metric.ball (f x) (r / 2)) :=
    fun _ hx _ hy hn => Metric.ball_disjoint_ball (by rw [add_halves]; exact hs hx hy hn)
  rw [measureReal_biUnion_finset disj (fun _ _ => measurableSet_ball),
    vol _ _ (by positivity)] at h
  simp_rw [fun x => vol x (r/2) (by positivity)] at h
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h
  have hv : 0 < μ.real (Metric.ball 0 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ _ zero_lt_one).ne' (by finiteness)
  rw [show r / 2 + R = (1 + 2 * R / r) * (r / 2) by field_simp, mul_pow] at h
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right h hv) (by positivity)
theorem ncard_le (hr : 0 < r) (hR : 0 ≤ R) (s : Set α) (f : α → E) (c : E)
    (hb : ∀ x ∈ s, dist (f x) c ≤ R)
    (hs : s.Pairwise fun x y => r ≤ dist (f x) (f y)) :
    s.Finite ∧ (s.ncard : ℝ) ≤ (1 + 2 * R / r) ^ Module.finrank ℝ E := by
  have h (t : Finset α) (ht : (t : Set α) ⊆ s) := card_le hr hR t f c
    (fun x hx => hb x (ht hx)) (hs.mono ht)
  rcases s.finite_or_infinite with hfin | hinf
  · refine ⟨hfin, ?_⟩
    simpa [Set.ncard_eq_toFinset_card s hfin] using h hfin.toFinset (by simp)
  · obtain ⟨n, hn⟩ := exists_nat_gt ((1 + 2 * R / r) ^ Module.finrank ℝ E)
    obtain ⟨t, ht, rfl⟩ := hinf.exists_subset_card_eq n
    exact False.elim ((h _ ht).not_gt hn)
theorem exists_net (hr : 0 < r) (hR : 0 ≤ R) (s : Set α) (f : α → E) (c : E)
    (hb : ∀ x ∈ s, dist (f x) c ≤ R) :
    ∃ t : Finset α, (t : Set α) ⊆ s ∧
      (t.card : ℝ) ≤ (1 + 2 * R / r) ^ Module.finrank ℝ E ∧
      ∀ x ∈ s, ∃ y ∈ t, dist (f x) (f y) < r := by
  classical
  let pack := {t : Finset α | (t : Set α) ⊆ s ∧
    (t : Set α).Pairwise (fun x y => r ≤ dist (f x) (f y))}
  have bound (t) (ht : t ∈ pack) :=
    card_le hr hR t f c (fun x hx => hb x (ht.1 hx)) ht.2
  have b : BddAbove (Finset.card '' pack) :=
    ⟨_, Set.forall_mem_image.mpr fun t ht => Nat.le_floor (bound t ht)⟩
  obtain ⟨t, ht, eq⟩ := Nat.sSup_mem (Set.Nonempty.image _ ⟨∅, by simp [pack]⟩) b
  refine ⟨t, ht.1, bound t ht, ?_⟩
  intro x hx
  by_contra! h
  have hx' : x ∉ t := fun hm => hr.not_ge (by simpa using h x hm)
  have ins : insert x t ∈ pack := by
    simp only [pack, Set.mem_ofPred_eq, Finset.coe_insert, Set.pairwise_insert]
    exact ⟨Set.insert_subset hx ht.1, ht.2, fun y hy _ => ⟨h y hy, by rw [dist_comm]; exact h y hy⟩⟩
  have := le_csSup b (Set.mem_image_of_mem Finset.card ins)
  rw [← eq, Finset.card_insert_of_notMem hx'] at this
  exact Nat.not_succ_le_self _ this
end OAI.NumberTheory.Transcendence.Packing
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.SmallQuotient
noncomputable section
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
      rw [Real.exp_add (S+E) 4]
      have h1 := Real.one_le_exp_iff.mpr h
      have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 4) (Real.exp_pos (S+E)).le
      linarith only [h1,h2]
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
    refine le_trans ?_ (Real.exp_le_exp.mpr hle)
    rw [Real.exp_add]
    nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos R).le]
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
  have hm1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hu1 : U ≤ M * U := le_mul_of_one_le_left (by linarith) hm1
  have hsmall : exp U * exp R ≤ exp (R+8*(M*U)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [hu1,hU]
  refine ⟨hd, hn.trans hsmall, fun α v => ?_⟩
  refine (coeff_bound p α v (fun i => hb i v)).trans ?_
  have hpower : exp U + 1 ≤ exp (2*U) := by
    rw [two_mul,Real.exp_add]
    have h₂ : 2 ≤ exp U := by linarith only [Real.add_one_le_exp U,hU]
    nlinarith only [h₂,sq_nonneg (exp U - 2)]
  have hdeg : (p.totalDegree:ℝ) ≤ M := by exact_mod_cast hd
  refine le_trans (mul_le_mul hn (pow_le_pow_left₀ (by positivity) hpower p.totalDegree)
    (by positivity) (by positivity)) ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith only [hu1,hU,mul_le_mul_of_nonneg_right hdeg (show 0 ≤ U by linarith)]
omit [NumberField L] in
lemma Modest.mul_bound {p : MvPolynomial ι ℤ} (hp : Modest b M R p)
    (y : 𝓞 L) (J : ℝ) (α : Mon ι (s - 1)) (v : InfinitePlace L) (hy : v (y : L) ≤ exp J) :
    v (((y • jetAt s b p) α : 𝓞 L) : L) ≤ exp (J + R) := by
  change v (algebraMap (𝓞 L) L (y * jetAt s b p α)) ≤ _
  rw [map_mul, map_mul, exp_add]
  exact mul_le_mul hy (hp.coeff_le α.val v) (apply_nonneg v _) (exp_pos _).le
variable [Finite ι]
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
    calc
      m ≤ s * m := Nat.le_mul_of_pos_left m hs
      _ ≤ s * (s * m) := Nat.le_mul_of_pos_left _ hs
      _ ≤ M := le_trans (Nat.le_add_right _ _) hdeg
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
    have hmu : 1 ≤ (M:ℝ) * U := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hM) hU
    have hsmall : E + 4 < 64 * ((M:ℝ) * U) := by unfold E; linarith only [hmu]
    have hmain := mul_lt_mul_of_pos_left hsmall (zero_lt_one.trans_le hj)
    nlinarith only [hmain,hR]
  have hE0 : 0 ≤ E := by unfold E; positivity
  have hR' : E + 1 ≤ R := by
    have hw := le_mul_of_one_le_left (show 0 ≤ E + 4 by linarith) hj
    linarith only [hw,hE]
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

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.Denominators
noncomputable section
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
lemma clearDen_norm (hs : 0 < s) (t : κ) {p q : MvPolynomial κ ℤ}
    (hR : 1 ≤ R) (hp : ‖p‖ ≤ exp (2 * R)) (hq : ‖q‖ ≤ exp (J + 2 * R)) :
    ‖clearDen s t p q‖ ≤ exp (J + 32 * s * R) := by
  have h : ‖1 - p * X t‖ ≤ exp (4 * R) := by
    refine (norm_sub_le ..).trans ((add_le_add norm_one.le ((mul_X_bound ..).trans hp)).trans ?_)
    rw [show 4*R=2*R+2*R by ring,Real.exp_add]
    have he : 2 ≤ exp (2*R) := by linarith only [Real.add_one_le_exp (2*R),hR]
    nlinarith only [he,sq_nonneg (exp (2*R)-2)]
  have hi (i : ℕ) (hi : i ∈ Finset.range s) : ‖(1 - p * X t) ^ i‖ ≤ exp (4 * R) ^ s := by
    refine (norm_pow_le ..).trans ((pow_le_pow_left₀ (norm_nonneg _) h _).trans ?_)
    exact pow_le_pow_right₀ (one_le_exp_iff.mpr (by positivity)) (Finset.mem_range.mp hi).le
  refine (norm_mul_le ..).trans ((mul_le_mul ((mul_X_bound ..).trans hq)
    (norm_sum_le_of_le _ hi) (norm_nonneg _) (exp_pos _).le).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s from hs)
  have he : (s:ℝ) ≤ exp (s:ℝ) := by linarith only [Real.add_one_le_exp (s:ℝ)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he (pow_nonneg (exp_pos _).le s)) (exp_pos _).le) ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have h₁ := le_mul_of_one_le_left (show 0 ≤ R by linarith) hs1
  have h₂ := le_mul_of_one_le_right (show 0 ≤ (s:ℝ) by positivity) hR
  nlinarith only [h₁,h₂,hR]
lemma hasse_of_trunc [DecidableEq κ] {K : Type*} [CommRing K] {a : κ → K} {y : K}
    {p : MvPolynomial κ ℤ} (hs : 0 < s) (h : trunc s (expandAt a p) = trunc s (C y))
    (α : κ →₀ ℕ) (hα : α.degree < s) :
    eval₂Hom (Int.castRingHom K) a (hasse α p) = if α = 0 then y else 0 := by
  rw [trunc_eq_iff hs] at h
  have hh : coeff α (expandAt a p) = coeff α (C y) := congrFun h ⟨α, by omega⟩
  rw [expandAt_apply, coeff_translate, hasse_map, eval_map, coeff_C_apply] at hh
  simpa only [eq_comm (a := 0) (b := α)] using! hh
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
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s from hs)
  have hm1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hD₁ : (D:ℝ) ≤ 4*s*(M:ℝ) := by
    unfold D
    push_cast
    nlinarith only [hs1,hm1,mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hm1)]
  have hR₀ : 0 < R := by linarith
  have hD₂ : (D:ℝ) ≤ 4*s*R :=
    hD₁.trans (mul_le_mul_of_nonneg_left hR (by positivity))
  have hs' : 1 + (D : ℝ) ≤ H := by
    have hsr := one_le_mul_of_one_le_of_one_le hs1 (hm1.trans hR)
    unfold H
    linarith only [hsr,hD₂]
  have hc : D * H ≤ B := by
    refine le_trans (mul_le_mul_of_nonneg_right hD₁ (show 0 ≤ H by unfold H; positivity)) ?_
    unfold H
    refine le_trans ?_ hB
    nlinarith only [show 0 ≤ (s:ℝ)^2 * M * R by positivity]
  have hR' : 1 ≤ R := (Nat.one_le_cast.mpr hM).trans hR
  have hH : 2 * R ≤ H := by
    unfold H
    nlinarith only [hR',le_mul_of_one_le_left hR₀.le hs1]
  refine ⟨D, hD, H, hs', hc, clearDen s 0 P' Q', ?_, ?_, a, ?_, ?_⟩
  · exact clearDen_deg s 0 ((totalDegree_rename_le ..).trans hP.deg)
      ((totalDegree_rename_le ..).trans hQ.deg)
  · refine (clearDen_norm hs 0 hR' ((norm_rename_le ..).trans hP.norm_le)
      ((norm_rename_le ..).trans hQ.norm_le)).trans ?_
    have h : H ≤ B := by
      have hd₁ : (1:ℝ) ≤ D := by exact_mod_cast (le_trans (show 1 ≤ s from hs) hD)
      exact (le_mul_of_one_le_left (by linarith only [hs',hd₁]) hd₁).trans hc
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

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.Existence
noncomputable section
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
    have h₁ : (1:ℝ) ≤ M := by exact_mod_cast hM
    have h₂ : (1:ℝ) ≤ j := by exact_mod_cast hj
    have h₃ : 1 ≤ 64 * (j:ℝ) := by linarith
    have h₄ : (M:ℝ)*U ≤ R := le_mul_of_one_le_left (by positivity) h₃
    exact ⟨(le_mul_of_one_le_right (Nat.cast_nonneg _) hU).trans h₄,
      (le_mul_of_one_le_left (by positivity) h₁).trans h₄⟩
  exact encoded_of_quotient hs hM h.1 (fun i v => (hb' i v).trans (by gcongr; exact h.2))
    hP hQ hne he hB
open OAI.NumberTheory.Transcendence.Exponential.RR.K.SpanCost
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
  have hk1 : 1 ≤ k := by linarith
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hm : 1 ≤ m ∧ m ≤ k ^ 2 * X := by
    constructor
    · exact Nat.mul_pos hℓ (Nat.ceil_pos.mpr hX0)
    · have hb : (⌈X⌉₊:ℝ) ≤ k*X := by
        have h1 := Nat.ceil_lt_add_one hX0.le
        nlinarith only [h1,hX,mul_le_mul_of_nonneg_right hk hX0.le]
      unfold m
      rw [Nat.cast_mul,sq,mul_assoc]
      exact mul_le_mul hℓk hb (by positivity) (by positivity)
  let U := k ^ 4 * X * (1 + normalizedLogDiscriminant L)
  let Z := k * X * (1 + normalizedLogDiscriminant L)
  have hz0 : k * X ≤ Z :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have hzk : k ≤ Z := (le_mul_of_one_le_right (by positivity) hX).trans hz0
  have hzx : X ≤ Z := (le_mul_of_one_le_left hX0.le hk1).trans hz0
  have hZ : 1 ≤ Z := hk1.trans hzk
  have hZ' : 0 < Z := zero_lt_one.trans_le hZ
  have hU7 : 7*Z ≤ U := by
    have h7 : (7:ℝ) ≤ k^3 := le_trans (by norm_num : (7:ℝ) ≤ 100^3)
      (pow_le_pow_left₀ (by norm_num) hk 3)
    calc
      _ ≤ k^3*Z := mul_le_mul_of_nonneg_right h7 hZ'.le
      _ = U := by unfold Z U; ring
  have hEZ : Z ≤ exp Z := by linarith only [Real.add_one_le_exp Z]
  have hdE : (d:ℝ) ≤ exp Z := by
    rw [← heq]
    refine (pow_le_pow_left₀ hX0.le (show X ≤ exp X by
      linarith only [Real.add_one_le_exp X]) ℓ).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_right hℓk hX0.le).trans hz0
  have hkE := hzk.trans hEZ
  apply of_params y J hJ hy hs m U
  · refine le_trans ?_ (mon_count ℓ _)
    exact_mod_cast show (d : ℝ) ≤ (⌈X⌉₊ : ℝ) ^ ℓ by
      rw [← heq]
      exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  · linarith only [hU7,hZ]
  · change d * (64 * rootDiscr L * (d * (m : ℝ))) ≤ exp U
    have hrE : rootDiscr L ≤ exp Z := by
      rw [← Real.log_le_iff_le_exp (zero_lt_one.trans_le hr),he]
      exact le_trans (le_add_of_nonneg_left zero_le_one)
        (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hk1 hX))
    have hmE : (m:ℝ) ≤ (exp Z)^3 := by
      refine hm.2.trans ?_
      rw [pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hkE 2)
        (hzx.trans hEZ) hX0.le (sq_nonneg _)
    have hcE : (64:ℝ) ≤ exp Z := by linarith only [hk,hkE]
    calc
      _ ≤ exp Z * (exp Z * exp Z * (exp Z * exp Z^3)) :=
        mul_le_mul hdE
          (mul_le_mul (mul_le_mul hcE hrE (by positivity) (by positivity))
            (mul_le_mul hdE hmE (by positivity) (by positivity)) (by positivity) (by positivity))
          (by positivity) (by positivity)
      _ = exp Z ^ (7:ℕ) := by ring
      _ ≤ _ := by rw [← Real.exp_nat_mul,Real.exp_le_exp]; norm_num; exact hU7
  · change (d : ℝ) * j ≤ exp U
    calc
      _ ≤ exp Z * exp Z := mul_le_mul hdE (hjk.trans hkE) (by positivity) (by positivity)
      _ ≤ _ := by rw [← exp_add,Real.exp_le_exp]; linarith only [hU7,hZ]
  · let M := s * (s * m) + s
    change 1024 * (s : ℝ) ^ 2 * M * (64 * j * (M * U)) ≤
      k ^ 100 * ((d : ℝ) ^ u * (1 + normalizedLogDiscriminant L))
    have hk4 : k ≤ k^4 := le_self_pow₀ hk1 (by decide)
    have hk4x : k ≤ k^4*X :=
      hk4.trans (le_mul_of_one_le_right (by positivity) hX)
    have hM : (M:ℝ) ≤ k^5*X := by
      unfold M
      push_cast
      have hmid := mul_le_mul hsk (mul_le_mul hsk hm.2 (Nat.cast_nonneg _)
        (show 0 ≤ k by linarith)) (by positivity) (show 0 ≤ k by linarith)
      nlinarith only [hmid,hsk,hk4x,mul_le_mul_of_nonneg_right hk
        (show 0 ≤ k^4*X by positivity), show 0 ≤ k^4*X by positivity]
    have hU0 : 0 ≤ U := by unfold U; positivity
    have hbig : 65536*k^17 ≤ k^100 := by
      calc
        _ ≤ k^3*k^17 := mul_le_mul_of_nonneg_right
          ((show (65536:ℝ) ≤ 100^3 by norm_num).trans
            (pow_le_pow_left₀ (by norm_num) hk 3)) (by positivity)
        _ ≤ k^100 := by rw [← pow_add]; exact pow_le_pow_right₀ hk1 (by decide)
    calc
      _ ≤ 1024*k^2*(k^5*X)*(64*k*(k^5*X*U)) := by gcongr
      _ = (65536*k^17)*(X^3*(1 + normalizedLogDiscriminant L)) := by unfold U; ring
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

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Basic
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt Filter NumberField OAI.LinearAlgebra OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Transport (EvenFibers discrepancy)
variable {d s : ℕ} {ι κ : Type}
abbrev Family (d s : ℕ) := ∀ (p : ℕ) [Fact p.Prime], Packet (G d (W p s (ZMod p))) p
def Leaks [Fintype ι] {p : ℕ} [Fact p.Prime] {V : Type} (P : Packet V p)
    (x y : ι → V) (M : Matrix ι ι (ZMod p)) (ℓ : ℝ) : Prop :=
  LowRank (ℓ * Fintype.card ι * Fintype.card P.B)
    (discrepancy (P.F ∘ x) (P.F ∘ y) M)
variable (K : Type) [Field K] [NumberField K]
def RowCost [Fintype κ] (M : Matrix ι κ (𝓞 K)) (h : ℝ) : Prop :=
  ∀ (v : InfinitePlace K) (i : ι), ∑ j, v (M i j) ≤ Real.exp h
variable [NeZero s] {R : Type} [CommRing R] [Algebra (𝓞 K) R]
variable [Fintype ι] [Fintype κ]
abbrev residue {p : ℕ} [Fact p.Prime] (φ : R →+* W p s (ZMod p)) :=
  (W.base.comp φ).comp (algebraMap (𝓞 K) R)
structure Good (P : Family d s) (x y : ι → G d R)
    (M : Matrix ι ι (𝓞 K)) (h ℓ : ℝ) : Prop where
  det_ne [DecidableEq ι] : M.det ≠ 0
  row : RowCost K M h
  leaks : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : R →+* W p s (ZMod p))
    (g : G d (W p s (ZMod p))),
    Leaks (P p) (fun i => g * Unitriangular.map φ (x i)) (fun i => g * Unitriangular.map φ (y i))
      (M.map (residue K φ)) ℓ
def Trip (P : Family d s) (x y : ι → G d R) (h ℓ : ℝ) : Prop :=
  ∃ M, Good K P x y M h ℓ
structure Ride (P : Family d s) (x y : ι → G d R) (h ℓ : ℝ) : Prop where
  forward : Trip K P x y h ℓ
  backward : Trip K P y x h ℓ
structure Shuttle (P : Family d s) (x : ι → G d R) (y : κ → G d R) (h ℓ : ℝ) (D : ℕ) : Prop where
  pos : 0 < D
  left : Fintype.card ι ∣ D
  right : Fintype.card κ ∣ D
  ride {τ : Type} [Fintype τ] {f : τ → ι} {g : τ → κ} :
    D ∣ Fintype.card τ → EvenFibers f → EvenFibers g →
      Ride K P (x ∘ f) (y ∘ g) h ℓ
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Transport
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder
structure Shape (d s : ℕ) where
  wt : Fin (d+1) → Fin (s+1)
  mono : Monotone wt
  onto : Function.Surjective wt
variable {d s : ℕ}
def Shape.jump (S : Shape d s) (r : Root d) : ℕ :=
  (S.wt r.j).val - (S.wt r.i).val
structure Horizontal {R : Type} [CommRing R] (S : Shape d s)
    (g : G d (Polynomial R)) (D : ℕ) : Prop where
  pos : 0 < D
  deg (r : Root d) : (entry g r).natDegree ≤ D
  dvd {A : Type} [CommRing A] (f : R →+* A) (x z : A) (r : Root d) :
    z ^ S.jump r ∣
      entry ((Unitriangular.map (eval₂RingHom f x) g)⁻¹ * Unitriangular.map (eval₂RingHom f (x+z)) g) r
abbrev Reduct (d s p : ℕ) [Fact p.Prime] :=
  G d (W p s (ZMod p))
abbrev Families (d s : ℕ) :=
  ∀ (p : ℕ) [Fact p.Prime], Packet (Reduct d s p) p
def Families.onInt (P : Families d s) : PacketSys (G d ℤ) :=
  fun p _ => { P p with
    F := fun g => (P p).F (Unitriangular.map (Int.castRingHom _) g)
    left_inv := fun _ => (P p).left_inv _ }
variable [NeZero s]
structure Supports {p : ℕ} [Fact p.Prime] (S : Shape d s)
    (P : Packet (Reduct d s p) p) (a : ℝ) (q : ℕ) : Prop where
  dim : (Fintype.card P.V : ℝ) ≤ (8 * (d : ℝ)^2 / a)^(d^3 : ℕ) * Fintype.card P.B
  pop : Fintype.card P.V ≤ (4 * d^2 * q * p^d + 1)^(d^3)
  curve : ∀ (σ : ℝ), 0 < σ → σ ≤ a / (2 * (d : ℝ)^3) → (d : ℝ)^3 ≤ σ * q →
    ∃ B : Reduct d s p → Submodule (ZMod p) (P.V → ZMod p),
      (∀ g, LinearMap.range (P.F g).mulVecLin ≤ B g) ∧
      (∀ g, (Module.finrank (ZMod p) (B g) : ℝ) ≤
        (1 + 4 * (d : ℝ)^3 * σ / a) * Fintype.card P.B) ∧
      ∀ g D, Horizontal S g D → ∀ (t : W p s (ZMod p)) (b : P.B),
        ∃ w : P.V → Polynomial (ZMod p),
          (∀ v, (w v).natDegree ≤ D * (4 * d^2 * q)) ∧
          (∀ v, (w v).eval (W.base t) = P.F (Unitriangular.map (evalRingHom t) g) v b) ∧
          ∀ x (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
            (fun v => (taylor (W.base x) (w v)).coeff h) ∈ B (Unitriangular.map (evalRingHom x) g)
def Families.Strong (S : Shape d s) (P : Families d s) (a : ℝ) (q : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Supports S (P p) a q
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.CentralShift
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra Filter Real NumberField HorizontalPacket
open OAI.NumberTheory.ABC.Transport (Box)
def box (R : Type) [CommRing R] (d : ℕ) (L : ℝ) : Box d L → G d R :=
  fun x ↦ Unitriangular.map (Int.castRingHom R) x.val
def ShiftBound : Prop :=
  ∀ (s r : ℕ) [NeZero s], 10^6 ≤ s → 0 < r →
    ∃ d ≥ s, ∃ S : Shape d s, ∀ [NeZero d],
      ∀ {a R L : ℝ}, 0 < a → a ≤ 1 / 4 → (d : ℝ) ≤ R → 1 / a ≤ R → R^8 ≤ L →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ {K : Type} [Field K] [NumberField K]
          {y : 𝓞 K} {J budget : ℝ},
        0 ≤ J → 1 ≤ budget → Encoding.Encoded s r y J budget →
        ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong S a q →
          ∃ D : ℕ, D ≤ q^e ∧
            AlgebraicTransport.Shuttle K P (box (𝓞 K) d L) (fun x ↦ box _ d L x * central d y)
              ((q : ℝ) * C * (J + budget)) (8 * exp (-L / (64 * (d : ℝ)))) D
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
open Polynomial Filter NumberField OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder HorizontalPacket
def nodes (σ : ℝ) (D : ℕ) : ℕ := ⌈2 * D / σ ^ 2⌉₊
def copies (σ : ℝ) (q : ℕ) : ℕ := ⌊σ * q⌋₊
def InterpolationBound : Prop :=
  ∀ {d s : ℕ} [NeZero s] (S : Shape d s) {a σ : ℝ}, 2 ≤ d → 0 < a → a ≤ 1 / 4 →
    0 < σ → σ ≤ a / (2 * (d : ℝ)^3) →
    ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong S a q →
      ∀ (K : Type) [Field K] [NumberField K]
        {R : Type} [CommRing R] [Algebra (𝓞 K) R]
        {D : ℕ} {g : G d (Polynomial R)},
        Horizontal S g D →
        ∀ (t : R) (H : ℝ), 0 ≤ H →
          (∃ x y : 𝓞 K, y ≠ 0 ∧
            algebraMap (𝓞 K) R y * t = algebraMap (𝓞 K) R x ∧
            ∀ v : InfinitePlace K, v x ≤ Real.exp H ∧ v y ≤ Real.exp H) →
          let m := nodes σ D
          let ν := copies σ q
          Ride K P (fun j : Fin m × Fin ν => Unitriangular.map (evalRingHom (j.1.val : R)) g)
            (fun j => Unitriangular.map (evalRingHom (t + j.1.val)) g)
            (10 * m * ν * (Real.log (2 + m) + H))
            (10 * (d : ℝ)^3 * σ / a)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.JetIndex
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
abbrev Multi (r : ℕ) := Fin r →₀ ℕ
structure JetIndex (s r d : ℕ) where
  power : Fin d → Multi r
  lt (j) : (power j).degree < s
  anti : Antitone (fun j ↦ (power j).degree)
  inj : Function.Injective power
  cover (u : Multi r) : u.degree < s → ∃ j, power j = u
theorem jetIndex_exists (s r : ℕ) : ∃ d, Nonempty (JetIndex s r d) := by
  let T : Set (Multi r) := {u | u.degree < s}
  let : Fintype T := (Finsupp.finite_of_degree_lt s).fintype
  let e := (Fintype.equivFin T).symm
  let f i := OrderDual.toDual (e i).val.degree
  let p := (Tuple.sort f).trans e
  refine ⟨_, ⟨⟨fun i ↦ (p i).val, fun i ↦ (p i).property, ?_, ?_, ?_⟩⟩⟩
  · exact Tuple.monotone_sort f
  · exact Subtype.val_injective.comp p.injective
  · intro u hu
    exact ⟨p.symm ⟨u, hu⟩, congrArg Subtype.val (p.apply_symm_apply _)⟩
namespace JetIndex
variable {s r d : ℕ} (J : JetIndex s r d)
def wt : Fin (d + 1) → Fin (s + 1) :=
  Fin.cases 0 (fun j ↦ ⟨s - (J.power j).degree, by omega⟩)
@[simp] theorem wt_zero : J.wt 0 = 0 := rfl
@[simp] theorem val_wt_succ (j : Fin d) :
    (J.wt j.succ).val = s - (J.power j).degree := by simp [wt]
theorem monotone_wt : Monotone J.wt := by
  refine Fin.cases (fun i _ ↦ by simp) (fun i ↦ ?_)
  refine Fin.cases ?_ (fun j hij ↦ ?_)
  · simp
  rw [Fin.le_def, J.val_wt_succ, J.val_wt_succ]
  exact Nat.sub_le_sub_left (J.anti (Fin.succ_le_succ_iff.mp hij)) s
theorem wt_onto [NeZero r] : Function.Surjective J.wt := by
  refine Fin.cases ⟨0, rfl⟩ fun i ↦ ?_
  let u : Multi r := Finsupp.single 0 (s - i.val - 1)
  have deg : u.degree = s - i.val - 1 := Finsupp.degree_single ..
  obtain ⟨j, hj⟩ := J.cover u (by omega)
  refine ⟨j.succ, Fin.ext ?_⟩
  rw [J.val_wt_succ, hj, deg, Fin.val_succ]
  omega
include J in
theorem le [NeZero r] : s ≤ d := by
  simpa using Fintype.card_le_of_surjective _ J.wt_onto
theorem power_eq_zero_iff (j : Fin d) :
    J.power j = 0 ↔ j.succ = Fin.last d := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    have hs := J.lt j
    obtain ⟨k, hk⟩ := J.cover 0 (by simp; omega)
    have hl : J.power (Fin.last d) = 0 := by
      simpa [hk, Finsupp.degree_eq_zero_iff] using J.anti (Fin.le_last k)
    rw [← hl, J.inj.eq_iff, ← Fin.succ_inj]
    rfl
theorem not_power_le {i j : Fin d} (h : i < j) : ¬ J.power i ≤ J.power j := by
  intro hij
  obtain ⟨u, hu⟩ := exists_add_of_le hij
  have deg : u.degree = 0 := by
    simpa [hu] using J.anti h.le
  rw [Finsupp.degree_eq_zero_iff] at deg
  rw [deg, add_zero] at hu
  exact h.ne' (J.inj hu)
end JetIndex
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.TaylorMatrix
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra MvPolynomial
namespace JetIndex
variable {s r d : ℕ} (J : JetIndex s r d)
variable (F : MvPolynomial (Fin r) ℤ)
variable {R A : Type*} [CommRing R] [CommRing A]
def row : Fin (d + 1) → MvPolynomial (Fin r) ℤ :=
  Fin.cases F fun i ↦ monomial (J.power i) 1
@[simp] theorem row_zero : J.row F 0 = F := rfl
@[simp] theorem row_succ (i : Fin d) :
    J.row F i.succ = monomial (J.power i) 1 := by simp [row]
def motion (t : Fin r → R) : G d R where
  toMatrix := Matrix.of fun i ↦ Fin.cases (if i = 0 then 1 else 0) fun j ↦
    eval₂Hom (Int.castRingHom R) t (hasse (J.power j) (J.row F i))
  diag_one := by
    refine Fin.cases (by simp) fun i ↦ ?_
    simp [hasse_monomial]
  below_diag_zero := by
    intro i j
    cases i using Fin.cases
    · simp
    cases j using Fin.cases
    · simp
    intro h
    simp [hasse_monomial_eq_zero (J.not_power_le (Fin.succ_lt_succ_iff.mp h))]
theorem motion_succ (t : Fin r → R) (i) (j : Fin d) :
    J.motion F t i j.succ =
      eval₂Hom (Int.castRingHom R) t (hasse (J.power j) (J.row F i)) := by
  simp [motion]
theorem map_motion (f : R →+* A) (t : Fin r → R) :
    Unitriangular.map f (J.motion F t) = J.motion F (f ∘ t) := by
  refine Unitriangular.ext_lt fun i ↦ Fin.cases (by simp) fun j _ ↦ ?_
  rw [Unitriangular.map_apply, motion_succ, motion_succ, ← RingHom.comp_apply, comp_eval₂Hom]
  rw [Subsingleton.elim (f.comp (Int.castRingHom R)) (Int.castRingHom A)]
  rfl
private theorem linear_combination (g : G d R) (i : Fin (d + 1)) :
    ∃ P : MvPolynomial (Fin r) R, ∀ t (j : Fin d),
      coeff (J.power j) (translate t P) = (g * J.motion F t) i j.succ := by
  refine ⟨∑ k, g i k • map (Int.castRingHom R) (J.row F k), fun t j ↦ ?_⟩
  rw [Unitriangular.mul_apply, map_sum, coeff_sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, coeff_smul_apply, coeff_translate, hasse_map, eval_map, motion_succ]
  rfl
private theorem dvd_coeff_translate {n : ℕ} {P : MvPolynomial (Fin r) R}
    (ord : ∀ u ∈ P.support, n ≤ u.degree)
    {v : Fin r → R} {z : R} (hv : ∀ i, z ∣ v i) (u : Multi r) :
    z ^ (n - u.degree) ∣ coeff u (translate v P) := by
  rw [coeff_translate, (hasse u P).as_sum, map_sum]
  refine Finset.dvd_sum fun m hm ↦ ?_
  have hdeg : n - u.degree ≤ m.degree := by
    rw [Nat.sub_le_iff_le_add, ← map_add]
    exact ord _ (mem_support_of_mem_support_hasse hm)
  rw [eval_monomial]
  apply dvd_mul_of_dvd_right
  apply (pow_dvd_pow z hdeg).trans
  rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ pow_dvd_pow_of_dvd (hv i) _
theorem dvd_motion {t t' : Fin r → R} {z : R} (ht : ∀ k, z ∣ t' k - t k)
    (i j : Fin (d + 1)) :
    z ^ ((J.wt j).val - (J.wt i).val) ∣ ((J.motion F t)⁻¹ * J.motion F t') i j := by
  obtain ⟨P, hP⟩ := J.linear_combination F (J.motion F t)⁻¹ i
  have ord : ∀ u ∈ (translate t P).support, s - (J.wt i).val ≤ u.degree := by
    intro u hu
    by_contra! hsmall
    obtain ⟨k, rfl⟩ := J.cover u (by omega)
    have hne : i ≠ k.succ := by
      rintro rfl
      rw [J.val_wt_succ] at hsmall
      omega
    rw [mem_support_iff] at hu
    change coeff (J.power k) (translate t P) ≠ 0 at hu
    rw [hP, inv_mul_cancel, Unitriangular.one_apply_ne hne] at hu
    exact hu rfl
  cases j using Fin.cases with
  | zero => simp
  | succ j =>
    rw [← hP, J.val_wt_succ, Nat.sub_right_comm]
    have step := dvd_coeff_translate (v := t' - t) ord ht (J.power j)
    rwa [translate_translate, sub_add_cancel] at step
theorem motion_add [NeZero d] (t : Fin r → R)
    {f : MvPolynomial (Fin r) ℤ} {y : R}
    (h : ∀ u : Multi r, u.degree < s →
      eval₂Hom (Int.castRingHom R) t (hasse u f) = if u = 0 then y else 0) :
    J.motion (F + f) t = J.motion F t * central d y := by
  apply entry_ext
  rintro ⟨i, j, hij⟩
  cases j using Fin.cases with
  | zero => simp at hij
  | succ j =>
    rw [entry_mul_central]
    simp only [entry, motion_succ]
    cases i using Fin.cases with
    | zero =>
      rw [row_zero, row_zero, map_add, map_add, h _ (J.lt _)]
      simp [J.power_eq_zero_iff, Root.Root.ext_iff, Root.top, eq_comm (a := j.succ)]
    | succ i =>
      simp [Root.Root.ext_iff, Root.top, Ne.symm (Fin.succ_ne_zero i)]
theorem degree_row (i) {D : ℕ} (hD : s ≤ D) (hF : totalDegree F ≤ D) :
    (J.row F i).totalDegree ≤ D := by
  cases i using Fin.cases with
  | zero => exact hF
  | succ i =>
    rw [row_succ]
    exact (totalDegree_monomial_le ..).trans ((J.lt _).le.trans hD)
end JetIndex
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

-- OAI.NumberTheory.Transcendence.Shared.LinearNormalization
noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Shared.LinearNormalization
section
variable {I E A : Type*} [CommSemiring E] [CommSemiring A] [Algebra E A]
noncomputable def line (p : MvPolynomial I E) (h : I → A) (v : I → E) : Polynomial A :=
  MvPolynomial.aeval (fun i => Polynomial.C (h i) + Polynomial.C (algebraMap E A (v i)) * Polynomial.X) p
private theorem top_product (s : Finset I) (f : I → Polynomial A) (d : I → ℕ)
    (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i ∧
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hds, hcs⟩ := ih (fun j hj => hd j (Finset.mem_insert_of_mem hj))
    have hdi := hd i (Finset.mem_insert_self i s)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdi hds),
      (Polynomial.coeff_mul_add_eq_of_natDegree_le hdi hds).trans (congrArg (_ * ·) hcs)⟩
private theorem line_monomial (e : I →₀ ℕ) (r : E) (h : I → A) (v : I → E) :
    (line (MvPolynomial.monomial e r) h v).natDegree ≤ e.degree ∧
    (line (MvPolynomial.monomial e r) h v).coeff e.degree =
      algebraMap E A (MvPolynomial.eval v (MvPolynomial.monomial e r)) := by
  let f (i : I) := Polynomial.C (h i) + Polynomial.C (algebraMap E A (v i)) * Polynomial.X
  have hf (i : I) : (f i).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  have hc (i : I) : (f i).coeff 1 = algebraMap E A (v i) := by simp [f]
  have hfd (i : I) : (f i ^ e i).natDegree ≤ e i := by
    simpa using Polynomial.natDegree_pow_le_of_le (e i) (hf i)
  have hfc (i : I) : (f i ^ e i).coeff (e i) = algebraMap E A (v i) ^ e i := by
    simpa [hc] using Polynomial.coeff_pow_of_natDegree_le (m := e i) (hf i)
  obtain ⟨hdeg, hcoeff⟩ := top_product e.support (fun i => f i ^ e i) e (fun i _ => hfd i)
  simp only [line, MvPolynomial.aeval_monomial, Polynomial.algebraMap_apply, Finsupp.prod,
    Finsupp.degree_apply, MvPolynomial.eval_monomial, map_mul, map_prod, map_pow]
  exact ⟨(Polynomial.natDegree_C_mul_le _ _).trans hdeg,
    by rw [Polynomial.coeff_C_mul, hcoeff]; simp_rw [hfc]⟩
private theorem line_eq_sum (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    line p h v = ∑ e ∈ p.support, line (MvPolynomial.monomial e (p.coeff e)) h v := by
  unfold line
  conv_lhs => rw [p.as_sum, map_sum]
theorem natDegree_line_le (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    (line p h v).natDegree ≤ p.totalDegree := by
  rw [line_eq_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he =>
    (line_monomial e _ h v).1.trans (MvPolynomial.le_totalDegree he)
theorem coeff_line_totalDegree (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    (line p h v).coeff p.totalDegree =
      algebraMap E A (MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p)) := by
  classical
  rw [line_eq_sum, Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply,
    map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases hd : e.degree = p.totalDegree
  · simpa only [hd, ite_true] using (line_monomial e (p.coeff e) h v).2
  · rw [ite_eq_right hd]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((line_monomial e _ h v).1.trans_lt
      (lt_of_le_of_ne (MvPolynomial.le_totalDegree he) hd))
end
section
variable {K B A I : Type*} [Field K] [CommRing B] [Nontrivial B] [Algebra K B]
    [CommRing A] [Algebra B A]
theorem isIntegral_of_line_root (p : MvPolynomial I K) (h : I → B) (v : I → K) (x : A)
    (ht : MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p) ≠ 0)
    (hx : Polynomial.aeval x (line p h v) = 0) : IsIntegral B x := by
  have htop : IsUnit ((line p h v).coeff p.totalDegree) := by
    rw [coeff_line_totalDegree]
    exact ht.isUnit.map (algebraMap K B)
  have hdegree := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_line_le p h v) htop.ne_zero
  have hu : IsUnit (line p h v).leadingCoeff := by simpa [Polynomial.leadingCoeff, hdegree] using htop
  refine ⟨hu.unit⁻¹.val • line p h v, Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hu, ?_⟩
  change Polynomial.aeval x (hu.unit⁻¹.val • line p h v) = 0
  rw [map_smul, hx, smul_zero]
end
section
variable {K A I : Type*} [CommRing K] [CommRing A] [Algebra K A]
theorem integral_over_new_generators (B : Subalgebra K A) (g : I → A)
    (hgen : ∀ i, IsIntegral B (g i)) (a : A)
    (ha : IsIntegral (Algebra.adjoin K (Set.range g)) a) : IsIntegral B a := by
  let T := integralClosure B A
  have hle : Algebra.adjoin K (Set.range g) ≤ T.restrictScalars K :=
    Algebra.adjoin_le (by rintro x ⟨i, rfl⟩; exact hgen i)
  let f := Subalgebra.inclusion hle
  have h : IsIntegral T a :=
    RingHom.IsIntegralElem.of_comp (f := f.toRingHom) (g := algebraMap T A) ha
  exact isIntegral_trans (A := T) a h
end
section
open MvPolynomial
theorem topComponent_ne_zero {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R}
    (hp : p ≠ 0) : homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  obtain ⟨d, hd, hdeg⟩ :=
    p.support.exists_mem_eq_sup (support_nonempty.mpr hp) (fun d => d.degree)
  change p.totalDegree = d.degree at hdeg
  intro h
  apply mem_support_iff.mp hd
  simpa [coeff_homogeneousComponent, hdeg.symm] using
    congrArg (fun q : MvPolynomial σ R => q.coeff d) h
end
section
open MvPolynomial
theorem exists_base_nonzero (K : Type*) [Field K] [Infinite K] {E ι : Type*} [Field E]
    [Algebra K E] {p : MvPolynomial ι E} (hp : p ≠ 0) :
    ∃ a : ι → K, eval (algebraMap K E ∘ a) p ≠ 0 := by
  by_contra! he
  apply hp
  apply MvPolynomial.funext_set (fun _ => Set.range (algebraMap K E))
    (fun _ => Set.infinite_range_of_injective (algebraMap K E).injective)
  intro x hx
  choose a ha using fun i => hx i (Set.mem_univ i)
  have h : x = algebraMap K E ∘ a := by
    funext i
    exact (ha i).symm
  simp [h, he]
variable {K E A : Type*} [Field K] [Infinite K] [Field E] [Algebra K E]
  [CommRing A] [Nontrivial A] [Algebra E A] [Algebra K A] [IsScalarTower K E A]
private theorem base_shear {n : ℕ} (g : Fin (n+1) → A)
    (dep : ¬ Function.Injective (aeval g : MvPolynomial (Fin (n+1)) E →ₐ[E] A)) :
    ∃ v : Fin n → K, ∀ i : Fin (n+1),
      IsIntegral (Algebra.adjoin E (Set.range (fun j : Fin n => g j.succ - v j • g 0))) (g i) := by
  classical
  rw [injective_iff_map_eq_zero] at dep
  push Not at dep
  obtain ⟨p, hp, hne⟩ := dep
  obtain ⟨w, hw⟩ := exists_base_nonzero K (mul_ne_zero (X_ne_zero (R := E) (0 : Fin (n+1)))
    (topComponent_ne_zero hne))
  rw [map_mul, mul_ne_zero_iff, eval_X] at hw
  let v := algebraMap K E ∘ w
  let slopes (j : Fin n) := w j.succ * (w 0)⁻¹
  let sh (j : Fin n) := g j.succ - slopes j • g 0
  let B := Algebra.adjoin E (Set.range sh)
  let h : Fin (n+1) → B := Fin.cons 0 (fun j => ⟨sh j, Algebra.subset_adjoin ⟨j, rfl⟩⟩)
  let x := (v 0)⁻¹ • g 0
  have coords (i : Fin (n+1)) : algebraMap B A (h i) + v i • x = g i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change (0 : A) + v 0 • ((v 0)⁻¹ • g 0) = _
      simp [smul_smul, show v 0 ≠ 0 from hw.1]
    · change (g j.succ - slopes j • g 0) + v j.succ • ((v 0)⁻¹ • g 0) = _
      rw [smul_smul, ← algebraMap_smul E (slopes j) (g 0)]
      simp [v, slopes]
  have root : Polynomial.aeval x (line p h v) = 0 := by
    let f : Polynomial B →ₐ[E] A := (Polynomial.aeval x).restrictScalars E
    change f (aeval _ p) = 0
    rw [MvPolynomial.comp_aeval_apply]
    have hsub : (fun i => f (Polynomial.C (h i) + Polynomial.C (algebraMap E B (v i)) *
        Polynomial.X)) = g := by
      funext i
      simpa [f, Algebra.smul_def, ← IsScalarTower.algebraMap_apply E B A] using coords i
    change aeval _ p = 0
    rw [show (fun i => f ((Polynomial.C (h i) + Polynomial.C (algebraMap E B (v i)) *
      Polynomial.X))) = g from hsub]
    exact hp
  have hx := isIntegral_of_line_root p h v x hw.2 root
  refine ⟨slopes, fun i => ?_⟩
  change IsIntegral B (g i)
  rw [← coords i]
  exact isIntegral_algebraMap.add (hx.smul (v i))
theorem normalize_over_base {n : ℕ} (g : Fin n → A)
    (hg : ∀ a : A, IsIntegral (Algebra.adjoin E (Set.range g)) a) :
    ∃ r ≤ n, ∃ Q : Fin r → A,
      (∀ j, Q j ∈ Submodule.span K (Set.range g)) ∧
      Function.Injective (aeval Q : MvPolynomial (Fin r) E →ₐ[E] A) ∧
      ∀ a : A, IsIntegral (Algebra.adjoin E (Set.range Q)) a := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, g, fun j => j.elim0, ?_, hg⟩
    intro p q eq
    rw [eq_C_of_isEmpty p, eq_C_of_isEmpty q] at eq ⊢
    exact congrArg C ((algebraMap E A).injective (by simpa only [aeval_C] using eq))
  | succ n ih =>
    by_cases hi : Function.Injective (aeval g : MvPolynomial (Fin (n+1)) E →ₐ[E] A)
    · exact ⟨_, le_rfl, g, fun j => Submodule.subset_span ⟨j, rfl⟩, hi, hg⟩
    obtain ⟨v, hv⟩ := base_shear (K := K) g hi
    let g' (j : Fin n) := g j.succ - v j • g 0
    obtain ⟨r, hr, Q, hQ, hinj, hint⟩ := ih g' (fun a =>
      integral_over_new_generators (Algebra.adjoin E (Set.range g')) g hv a (hg a))
    have hs : Submodule.span K (Set.range g') ≤ Submodule.span K (Set.range g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨i.succ, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    exact ⟨r, hr.trans (Nat.le_succ _), Q, fun j => hs (hQ j), hinj, hint⟩
end
end OAI.NumberTheory.Transcendence.Shared.LinearNormalization
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.CoordinateRestriction
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra MvPolynomial HorizontalPacket
namespace JetIndex
variable {s r d : ℕ} (J : JetIndex s r d)
variable (F : MvPolynomial (Fin r) ℤ)
variable {R : Type} [CommRing R] (base : Fin r → R) (i : Fin r)
def shape [NeZero r] : Shape d s where
  wt := J.wt
  mono := J.monotone_wt
  onto := J.wt_onto
def axis : Fin r → Polynomial R :=
  Function.update (Polynomial.C ∘ base) i Polynomial.X
open OAI.NumberTheory.Transcendence.Shared.LinearNormalization in
private theorem degree_axis :
    (eval₂Hom (Int.castRingHom (Polynomial R)) (axis base i) F).natDegree ≤
      F.totalDegree := by
  let b := Function.update base i 0
  let v := fun k ↦ if k = i then (1 : ℤ) else 0
  have heq : axis base i = fun k ↦
      Polynomial.C (b k) + Polynomial.C (algebraMap ℤ R (v k)) * Polynomial.X := by
    ext1 k
    by_cases h : k = i <;> simp [axis, b, v, h]
  rw [heq]
  exact natDegree_line_le F b v
def wire : G d (Polynomial R) :=
  J.motion F (axis base i)
theorem eval_wire (t : R) :
    Unitriangular.map (Polynomial.evalRingHom t) (J.wire F base i) =
      J.motion F (Function.update base i t) := by
  unfold wire
  rw [map_motion]
  congr 1
  funext k
  by_cases h : k = i <;> simp [axis, h]
theorem horizontal_wire [NeZero r] {D : ℕ} (hs : 0 < s) (hD : s ≤ D)
    (hF : F.totalDegree ≤ D) :
    Horizontal J.shape (J.wire F base i) D where
  pos := hs.trans_le hD
  deg := by
    rintro ⟨j, k, hjk⟩
    cases k using Fin.cases with
    | zero => simp at hjk
    | succ k =>
      simp only [entry, wire, motion_succ]
      exact (degree_axis ..).trans <| (totalDegree_hasse_le ..).trans <|
        (Nat.sub_le ..).trans <| J.degree_row F j hD hF
  dvd := by
    intro A _ f x z root
    rw [wire, map_motion, map_motion]
    refine J.dvd_motion F ?_ root.i root.j
    intro k
    by_cases h : k = i <;> simp [axis, h]
end JetIndex
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Parameters
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open Real Filter AlgebraicTransport.Hermite
def wireCost (m ν : ℕ) (H : ℝ) : ℝ :=
  10 * m * ν * (Real.log (2 + m) + H)
def wireLeak (d : ℕ) (a σ : ℝ) : ℝ :=
  10 * (d : ℝ)^3 * σ / a
def slack (d : ℕ) (L : ℝ) : ℝ :=
  exp (-L / (64 * (d : ℝ)))
theorem slack_pos (d : ℕ) (L : ℝ) : 0 < slack d L :=
  exp_pos _
structure Parameters (r d : ℕ) (a L : ℝ) where
  σ : ℝ
  pos : 0 < σ
  small : σ ≤ a / (2 * (d : ℝ)^3)
  one : σ ≤ 1
  leak : (r : ℝ) * wireLeak d a σ ≤ slack d L
  M : ℕ
  wrap : 1 ≤ slack d L * (M + 1 : ℝ)
namespace Parameters
variable {r d : ℕ} {a L : ℝ}
theorem exists_parameters (hr : 0 < r) (hd : 0 < d) (ha : 0 < a) (L : ℝ) :
    Nonempty (Parameters r d a L) := by
  have hp := slack_pos d L
  let σ := min (slack d L * a / (r * (10 * (d : ℝ)^3))) (min (a / (2 * (d : ℝ)^3)) 1)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / slack d L)
  refine ⟨⟨σ, by unfold σ; positivity, min_le_of_right_le (min_le_left ..),
    min_le_of_right_le (min_le_right ..), ?_, M, ?_⟩⟩
  · rw [wireLeak, ← mul_div_assoc, div_le_iff₀ ha, ← mul_assoc,
      ← le_div_iff₀' (by positivity)]
    exact min_le_left ..
  · rw [← div_le_iff₀' hp]
    exact hM.le.trans (le_add_of_nonneg_right zero_le_one)
variable (p : Parameters r d a L)
def slope : ℝ := 2 / p.σ ^ 2 + 1
theorem slope_nonneg : 0 ≤ p.slope := by unfold slope; positivity
def radius : ℝ := 1 + (r + 2) * p.slope + p.M
theorem nodes_pos {D : ℕ} (hD : 1 ≤ D) : 0 < nodes p.σ D := by
  have := p.pos
  unfold nodes
  positivity
theorem nodes_le {D : ℕ} (hD : 1 ≤ D) :
    (nodes p.σ D : ℝ) ≤ p.slope * D := by
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  rw [mul_comm 2, mul_div_assoc, slope, add_mul, one_mul, mul_comm (D : ℝ)]
  exact add_le_add_right (by exact_mod_cast hD) _
theorem copies_pos : ∀ᶠ q : ℕ in atTop, 0 < copies p.σ q := by
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop p.pos
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with q hq
  exact Nat.floor_pos.mpr hq
theorem copies_le (q : ℕ) : copies p.σ q ≤ q := by
  have := p.pos
  apply Nat.cast_le (α := ℝ) |>.mp
  exact (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left (by positivity) p.one)
private def factor : ℝ := 10 * p.slope * (p.slope + 2)
private theorem wire_bound {D : ℕ} (hD : 1 ≤ D) {H W : ℝ} (hH : 1 + D ≤ H)
    (budget : D * H ≤ W) (q : ℕ) :
    wireCost (nodes p.σ D) (copies p.σ q) H ≤ q * p.factor * W := by
  have hB := p.slope_nonneg
  have hf : 0 ≤ p.factor := by unfold factor; positivity
  have hH0 : 0 ≤ H := (by positivity : (0 : ℝ) ≤ 1 + D).trans hH
  have hl : Real.log (2 + nodes p.σ D) + H ≤ (p.slope + 2) * H := by
    have log := Real.log_le_sub_one_of_pos
      (by positivity : 0 < (2 : ℝ) + nodes p.σ D)
    linear_combination log + p.nodes_le hD + (p.slope + 1) * hH + hB +
      (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
  unfold wireCost
  calc
    _ ≤ 10 * (p.slope * D) * q * ((p.slope + 2) * H) :=
      mul_le_mul_of_nonneg_left hl (by positivity) |>.trans (by
        gcongr
        · exact p.nodes_le hD
        · exact p.copies_le q)
    _ = q * p.factor * (D * H) := by unfold factor; ring
    _ ≤ _ := by gcongr
private theorem grid {u x s : ℝ} (hs : 1 ≤ s) (hu : 0 < u) (hx : u ≤ x) :
    ∃ v, (∃ t : ℕ, v = (1 + 1 / (8 * s)) ^ t * u) ∧ x ≤ v ∧ v ≤ 2 * x := by
  let r := 1 + 1 / (8 * s)
  have hs' : 0 < 8 * s := by positivity
  have hr : 1 < r := lt_add_of_pos_right _ (by positivity)
  have hr' : r ≤ 2 :=
    (add_le_add_right ((div_le_one hs').mpr (by linarith)) 1).trans (by norm_num)
  obtain ⟨t, h, h'⟩ := exists_nat_pow_near ((one_le_div hu).mpr hx) hr
  refine ⟨_, ⟨t+1, rfl⟩, ((div_lt_iff₀ hu).mp h').le, ?_⟩
  change r ^ _ * _ ≤ _
  rw [pow_succ', mul_assoc]
  have hr0 : 0 ≤ r := by positivity
  exact mul_le_mul hr' ((le_div_iff₀ hu).mp h) (by positivity) (by norm_num)
theorem budgets (hd : (1 : ℝ) ≤ d) (hL : 0 < L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {D : ℕ} {H W : ℝ},
      1 ≤ D → 1 + D ≤ H → D * H ≤ W → 1 ≤ W →
      ∃ T ≥ L, (∃ t : ℕ, T = (1 + 1 / (8 * (d : ℝ))) ^ t * L) ∧
        p.radius * W ≤ T / 2 ∧
        ∀ q : ℕ,
          2 * (q * T * exp L + r * wireCost (nodes p.σ D) (copies p.σ q) H) ≤
            q * C * W := by
  let b := max L (2 * p.radius)
  let c := 2 * (2 * b * exp L + r * p.factor)
  refine ⟨max 1 c, le_max_left .., ?_⟩
  intro D H W hD hH budget hW
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have lo : L ≤ b * W := (le_mul_of_one_le_right hL.le hW).trans (by gcongr; exact le_max_left ..)
  obtain ⟨T, heq, lower, upper⟩ := grid hd hL lo
  refine ⟨T, lo.trans lower, heq, ?_, fun q ↦ ?_⟩
  · rw [le_div_iff₀' (by norm_num), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_right ..) hW0).trans lower
  · calc
      _ ≤ 2 * (q * (2 * (b * W)) * exp L + r * (q * p.factor * W)) := by
        gcongr
        exact p.wire_bound hD hH budget q
      _ = q * c * W := by unfold c; ring
      _ ≤ _ := by gcongr; exact le_max_right ..
end Parameters
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Grid
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open MvPolynomial OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Transport
variable {s r d m M : ℕ}
abbrev Node (r m : ℕ) := Fin r → Fin m
def point (R : Type) [CommRing R] (j : Node r m) : Fin r → R :=
  fun i ↦ (j i).val
abbrev Color (r m M : ℕ) := Node r m → Fin (M+1)
def Jet (s : ℕ) (f : MvPolynomial (Fin r) ℤ) {R : Type} [CommRing R]
    (a : Fin r → R) (y : R) : Prop :=
  ∀ u : Multi r, u.degree < s →
    eval₂Hom (Int.castRingHom R) a (hasse u f) = if u = 0 then y else 0
def paint (f : MvPolynomial (Fin r) ℤ) (c : Color r m M) : MvPolynomial (Fin r) ℤ :=
  ∑ j : Node r m, (c j).val • translate (- point ℤ j) f
theorem degree_paint (f : MvPolynomial (Fin r) ℤ) (c : Color r m M) :
    (paint f c).totalDegree ≤ f.totalDegree :=
  totalDegree_finsetSum_le fun _ _ ↦
    (totalDegree_smul_le ..).trans (totalDegree_translate_le ..)
private theorem exists_turn (f : MvPolynomial (Fin r) ℤ) (j : Node r m) :
    ∃ e : Equiv.Perm (Color r m M), ∀ c, c j ≠ Fin.last M →
      paint f (e c) = paint f c + translate (- point ℤ j) f := by
  let e : Equiv.Perm (Color r m M) :=
    Equiv.piCongrRight fun k ↦ if k = j then finRotate _ else Equiv.refl _
  refine ⟨e, fun c h ↦ ?_⟩
  have val (k) : (e c k).val = (c k).val + if k = j then 1 else 0 := by
    by_cases hk : k = j <;> simp only [e, Equiv.piCongrRight_apply, Pi.map]
    · subst k
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact coe_finRotate_of_ne_last h
    · simp [hk]
  simp only [paint, val, add_smul, Finset.sum_add_distrib]
  simp [ite_smul]
variable {f : MvPolynomial (Fin r) ℤ}
variable {R : Type} [CommRing R] {a : Fin r → R} {y : R}
theorem Jet.translate (jet : Jet s f a y) (j : Node r m) :
    Jet s (translate (- point ℤ j) f) (a + point R j) y := by
  intro u hu
  have eq : Int.castRingHom R ∘ (- point ℤ j) + (a + point R j) = a := by
    ext; simp [point]
  rw [hasse_translate, eval₂Hom_translate, eq, jet _ hu]
private theorem wraparound (j : Node r m) {δ : ℝ} (h : 1 ≤ δ * (M+1 : ℝ)) :
    (Nat.card {c : Color r m M // c j = Fin.last M} : ℝ) ≤
      δ * Fintype.card (Color r m M) := by
  have even : EvenFibers (fun c : Color r m M ↦ c j) :=
    EvenFibers.of_prod (Equiv.piSplitAt j _) fun _ ↦ rfl
  rw [← even.card_mul (Fin.last M), Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, ← mul_assoc]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) h
theorem JetIndex.motion_match [NeZero d] (J : JetIndex s r d) (jet : Jet s f a y)
    (j : Node r m) {δ : ℝ} (h : 1 ≤ δ * (M+1 : ℝ)) :
    Match (fun c : Color r m M ↦ J.motion (paint f c) (a + point R j))
      (fun c ↦ central d y * J.motion (paint f c) (a + point R j)) δ := by
  obtain ⟨e, he⟩ := exists_turn (M := M) f j
  refine Match.symm ⟨e, le_trans (Nat.cast_le.mpr ?_) (wraparound j h)⟩
  refine Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
  intro c hne
  by_contra hc
  dsimp only at hne
  rw [he c hc, J.motion_add _ _ (jet.translate j), central_comm] at hne
  exact hne rfl
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Localization
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open NumberField MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {K : Type} [Field K]
structure Code (s r : ℕ) (y : 𝓞 K) (W : ℝ)
    (R : Type) [CommRing R] [Algebra (𝓞 K) R] where
  D : ℕ
  s_le : s ≤ D
  H : ℝ
  D_le : 1 + D ≤ H
  budget : D * H ≤ W
  f : MvPolynomial (Fin r) ℤ
  deg : f.totalDegree ≤ D
  size : ‖f‖ ≤ Real.exp W
  t : Fin r → R
  shift (i) : ∃ b c : 𝓞 K, c ≠ 0 ∧
    algebraMap (𝓞 K) R c * t i = algebraMap (𝓞 K) R b ∧
    ∀ v : InfinitePlace K, v b ≤ Real.exp H ∧ v c ≤ Real.exp H
  jet : Jet s f t (algebraMap (𝓞 K) R y)
variable {s r : ℕ} {y : 𝓞 K}
namespace Code
variable {W : ℝ} {R : Type} [CommRing R] [Algebra (𝓞 K) R]
variable (C : Code s r y W R)
theorem positive [NeZero s] : 1 ≤ C.D :=
  (NeZero.one_le (n := s)).trans C.s_le
theorem nonneg : 0 ≤ C.H :=
  le_trans (by positivity) C.D_le
theorem square : (C.D : ℝ)^2 ≤ W := by
  rw [pow_two]
  apply le_trans _ C.budget
  gcongr
  exact (le_add_of_nonneg_left zero_le_one).trans C.D_le
end Code
variable [NumberField K]
open scoped nonZeroDivisors in
private theorem away (a : Fin r → K) :
    ∃ (u : 𝓞 K) (R : Subalgebra (𝓞 K) K), u ≠ 0 ∧
      IsLocalization.Away u R ∧ ∀ i, a i ∈ R := by
  obtain ⟨⟨u, hu⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 K)⁰ a
  refine ⟨u, Localization.subalgebra K _ (Submonoid.powers_le.mpr hu),
    nonZeroDivisors.ne_zero hu, inferInstance, fun i ↦ ?_⟩
  obtain ⟨b, hb⟩ := h i
  refine ⟨b, u, Submonoid.mem_powers _, (IsLocalization.mk'_eq_iff_eq_mul.mpr ?_).symm⟩
  rw [hb, Algebra.smul_def, mul_comm]
theorem exists_code {J cost : ℝ} (hJ : 0 ≤ J) (enc : Encoding.Encoded s r y J cost) :
    ∃ (u : 𝓞 K) (R : Subalgebra (𝓞 K) K), u ≠ 0 ∧ IsLocalization.Away u R ∧
      Nonempty (Code s r y (J + cost) R) := by
  obtain ⟨D, hs, H, hD, budget, f, deg, size, a, shift, jet⟩ := enc
  obtain ⟨u, R, hu, loc, mem⟩ := away a
  let t : Fin r → R := fun i ↦ ⟨a i, mem i⟩
  refine ⟨u, R, hu, loc, ⟨⟨D, hs, H, hD, budget.trans (le_add_of_nonneg_left hJ),
    f, deg, size, t, ?_, ?_⟩⟩⟩
  · intro i
    obtain ⟨b, c, hc, ha, bounds⟩ := shift i
    refine ⟨b, c, hc, ?_, bounds⟩
    rw [mul_comm]
    exact Subtype.ext ha
  · intro v hv
    let φ : R →+* K := R.val.toRingHom
    have inj : Function.Injective φ := Subtype.val_injective
    apply inj
    rw [← RingHom.comp_apply, comp_eval₂Hom,
      Subsingleton.elim (φ.comp (Int.castRingHom R)) (Int.castRingHom K),
      apply_ite φ, map_zero]
    exact jet _ hv
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.CoefficientBounds
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open Real MvPolynomial OAI.NumberTheory.ABC.Decoder
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {s r d m M D : ℕ}
private theorem point_norm (j : Node r m) (i : Fin r) :
    ‖point ℤ j i‖ ≤ (m : ℝ) := by
  simp [point, (j i).isLt.le]
private theorem shifted {t : Fin r → ℤ}
    (ht : ∀ i, ‖t i‖ ≤ (m : ℝ)) {b : ℝ} {f : MvPolynomial (Fin r) ℤ}
    (deg : f.totalDegree ≤ D) (size : ‖f‖ ≤ exp b) :
    ‖translate t f‖ ≤ exp (b + D * m) := by
  have one : 1 ≤ exp (m : ℝ) := one_le_exp (by positivity)
  rw [exp_add, exp_nat_mul]
  refine (norm_bind₁_le_pow one ?_ f).trans ?_
  · intro i
    refine (norm_add_le ..).trans (le_trans ?_ (add_one_le_exp _))
    rw [norm_C, norm_X]
    gcongr
    exact ht i
  · exact mul_le_mul size (pow_le_pow_right₀ one deg) (by positivity) (by positivity)
private theorem paint_norm {b : ℝ} {f : MvPolynomial (Fin r) ℤ}
    (deg : f.totalDegree ≤ D) (size : ‖f‖ ≤ exp b)
    (c : Color r m M) :
    ‖paint f c‖ ≤ exp (r * m + (M + (b + D * m))) := by
  have card : (Fintype.card (Node r m) : ℝ) ≤ exp (r * (m : ℝ)) := by
    simp only [Node, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (add_one_le_exp (m : ℝ) |>.trans' (by linarith)) r
  rw [exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right card (exp_pos _).le)
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  unfold paint
  apply norm_sum_le_of_le
  intro j _
  rw [exp_add]
  refine (norm_nsmul_le ..).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (exp_pos _).le)
  · refine le_trans ?_ (add_one_le_exp M)
    exact_mod_cast (c j).isLt.le
  · exact shifted (by simpa using point_norm j) deg size
private theorem motion_size (J : JetIndex s r d) {b : ℝ} (hb : 0 ≤ b)
    {f : MvPolynomial (Fin r) ℤ} (hD : s ≤ D) (deg : f.totalDegree ≤ D)
    (size : ‖f‖ ≤ exp b) (j : Node r m) (root : Root d) :
    |(entry (R := ℤ) (J.motion f (point ℤ j)) root : ℝ)| ≤ exp (b + D * m) := by
  rw [← Int.norm_eq_abs]
  rcases root with ⟨i, k, lt⟩
  cases k using Fin.cases with
  | zero => simp at lt
  | succ k =>
    have coef :
        (J.motion f (point ℤ j)) i k.succ =
          coeff (J.power k) (translate (point ℤ j) (J.row f i)) := by
      rw [J.motion_succ, Subsingleton.elim (Int.castRingHom ℤ) (RingHom.id ℤ),
        coeff_translate]
      rfl
    change ‖(J.motion f (point ℤ j)) i k.succ‖ ≤ _
    rw [coef]
    refine (norm_coeff_le ..).trans <|
      shifted (point_norm _) (J.degree_row f _ hD deg) ?_
    cases i using Fin.cases with
    | zero => exact size
    | succ i => simpa using one_le_exp hb
theorem JetIndex.palette_bound (J : JetIndex s r d)
    {B W : ℝ} (hB : 0 ≤ B) (hm : (m : ℝ) ≤ B * D)
    (hW : 1 ≤ W) (hs : s ≤ D) (hd : 1 ≤ D) (hD : (D : ℝ)^2 ≤ W)
    {f : MvPolynomial (Fin r) ℤ} (deg : f.totalDegree ≤ D) (size : ‖f‖ ≤ exp W)
    (c : Color r m M) (j : Node r m) (root : Root d) :
    |(entry (R := ℤ) (J.motion (paint f c) (point ℤ j)) root : ℝ)| ≤
      exp ((1 + (r + 2) * B + M) * W) := by
  have nW : 0 ≤ W := zero_le_one.trans hW
  refine (motion_size J (by positivity) hs ((degree_paint ..).trans deg)
    (paint_norm deg size c) j root).trans ?_
  rw [exp_le_exp]
  have hd' : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have v : (D : ℝ) * m ≤ B * W :=
    calc
      _ ≤ (D : ℝ) * (B * D) := by gcongr
      _ = B * D^2 := by ring
      _ ≤ _ := by gcongr
  have u : (m : ℝ) ≤ B * W := (le_mul_of_one_le_left (by positivity) hd').trans v
  linear_combination (r : ℝ) * u + 2 * v + (M : ℝ) * hW
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.GridEnvelope
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open Real OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Transport BoxAux OAI.LinearAlgebra
variable {d : ℕ} {L T : ℝ}
private theorem envelope (hd : 1000 ≤ d) (hL : (d : ℝ)^4 ≤ L) (hT : L ≤ T)
    {z : G d ℤ} (hz : ∀ e : Root d, |(entry (R := ℤ) z e : ℝ)| ≤ exp (T/2)) :
    Match (fun x : Box d T ↦ x.val) (fun x ↦ x.val * z) (slack d L) := by
  have sc := Scales.of_ge hd hL
  have hT0 : 0 ≤ T := sc.L_nonneg.trans hT
  have small : Bound (dil T z - 1) (-(L / (8 * d))) := by
    refine bound_dil_sub fun e ↦ (hz e).trans <| exp_le_exp.mpr ?_
    have hw : (1 : ℝ) ≤ e.step := by exact_mod_cast e.step_pos
    linarith only [le_mul_of_one_le_left hT0 hw, hT, sc.large_gap, sc.d_nonneg]
  obtain ⟨p, hp⟩ := (Box.match_right sc small).symm
  refine ⟨p, hp.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity))⟩
  linear_combination (3 / 8) * sc.d_nonneg
open MvPolynomial AlgebraicTransport.Hermite
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
theorem Parameters.absorb {r s D : ℕ} {a W : ℝ} (p : Parameters r d a L)
    (J : JetIndex s r d) (hd : 1000 ≤ d) (hL : (d : ℝ)^4 ≤ L) (hT : L ≤ T)
    (hW : 1 ≤ W) (range : p.radius * W ≤ T / 2)
    (hs : s ≤ D) (pos : 1 ≤ D) (sq : (D : ℝ)^2 ≤ W)
    {f : MvPolynomial (Fin r) ℤ} (deg : f.totalDegree ≤ D) (size : ‖f‖ ≤ exp W)
    (R : Type) [CommRing R]
    (c : Color r (nodes p.σ D) p.M) (j : Node r (nodes p.σ D)) :
    Match (box R d T) (fun x ↦ box R d T x * J.motion (paint f c) (point R j)) (slack d L) := by
  have small := J.palette_bound p.slope_nonneg (p.nodes_le pos) hW hs pos sq deg size c j
  have source := envelope hd hL hT fun e ↦ (small e).trans (exp_le_exp.mpr range)
  have cast : Int.castRingHom R ∘ point ℤ j = point R j := by
    ext; simp [point]
  unfold box
  simpa only [map_mul, J.map_motion, cast]
    using source.map (Unitriangular.map (Int.castRingHom R))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost
noncomputable section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost
open Matrix NumberField
variable {ι κ τ K : Type} [Field K]
variable [Fintype κ] {R : Matrix ι κ (𝓞 K)} {h k : ℝ}
theorem mono (hR : RowCost K R h) (hh : h ≤ k) : RowCost K R k :=
  fun v i => (hR v i).trans (Real.exp_le_exp.mpr hh)
theorem entry_le (hR : RowCost K R h) (v : InfinitePlace K) (i : ι) (j : κ) :
    v (R i j) ≤ Real.exp h :=
  (Finset.single_le_sum (fun x _ => apply_nonneg v (R i x : K))
    (Finset.mem_univ j)).trans (hR v i)
theorem one [DecidableEq κ] : RowCost K (1 : Matrix κ κ (𝓞 K)) 0 := by
  intro v i
  simp [Matrix.one_apply, apply_ite]
theorem submatrix {σ : Type} [Fintype σ] (hR : RowCost K R h)
    (f : τ → ι) (g : σ ≃ κ) : RowCost K (R.submatrix f g) h := by
  intro v t
  exact le_trans (g.sum_comp (fun j => v (R (f t) j))).le (hR v (f t))
theorem blockDiagonal [Fintype τ] [DecidableEq τ] {Q : τ → Matrix ι κ (𝓞 K)}
    (hQ : ∀ t, RowCost K (Q t) h) : RowCost K (blockDiagonal Q) h := by
  rintro v ⟨i, t⟩
  simpa [Fintype.sum_prod_type, blockDiagonal_apply, apply_ite] using hQ t v i
theorem mul [Fintype τ] {S : Matrix κ τ (𝓞 K)}
    (hR : RowCost K R h) (hS : RowCost K S k) : RowCost K (R * S) (h + k) := by
  intro v i
  calc
    _ ≤ ∑ t, ∑ j, v (R i j) * v (S j t) := by
      simp only [Matrix.mul_apply, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul (algebraMap (𝓞 K) K), ← map_mul v]
      exact Finset.sum_le_sum fun _ _ => v.1.sum_le _ _
    _ ≤ ∑ j, v (R i j) * Real.exp k := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hS v j) (apply_nonneg _ _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (hR v i) (Real.exp_pos _).le
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Composition
noncomputable section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Transport (discrepancy discrepancy_apply discrepancy_mul discrepancy_blockDiagonal)
open OAI.NumberTheory.ABC.Decoder NumberField Matrix OAI.NumberTheory.Transcendence.MatrixApprox Filter
variable {d s : ℕ} [NeZero s] {K A : Type} [Field K] [CommRing A] [Algebra (𝓞 K) A]
variable {ι κ : Type} [Fintype ι] [Fintype κ]
theorem Leaks.reindex {p : ℕ} [Fact p.Prime] {V : Type} {P : Packet V p}
    {x y : ι → V} {M : Matrix ι ι (ZMod p)} {ℓ : ℝ} (t : Leaks P x y M ℓ)
    (e f : κ ≃ ι) :
    Leaks P (x ∘ e) (y ∘ f) (M.submatrix f e) ℓ := by
  have eq :
      discrepancy (P.F ∘ (x ∘ e)) (P.F ∘ (y ∘ f)) (M.submatrix f e) =
        (discrepancy (P.F ∘ x) (P.F ∘ y) M).submatrix
          (fun i => (f i.1, i.2)) (fun j => (e j.1, j.2)) := by
    ext
    rfl
  rw [Leaks, Fintype.card_congr e, eq]
  exact LowRank.submatrix t _ _
namespace Good
section
variable {P : Family d s} {x y z : ι → G d A}
  {R S : Matrix ι ι (𝓞 K)} {h h' ℓ ℓ' : ℝ}
theorem mk' [i : DecidableEq ι]
    (hd : R.det ≠ 0) (hr : RowCost K R h)
    (hl : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : A →+* W p s (ZMod p))
      (g : G d (W p s (ZMod p))),
      Leaks (P p) (fun i => g * Unitriangular.map φ (x i)) (fun i => g * Unitriangular.map φ (y i))
        (R.map (residue K φ)) ℓ) :
    Good K P x y R h ℓ := by
  refine ⟨?_, hr, hl⟩
  intro i'
  obtain rfl : i' = i := Subsingleton.elim _ _
  exact hd
theorem mono (t : Good K P x y R h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Good K P x y R h' ℓ' := by
  refine ⟨t.det_ne, t.row.mono hh, ?_⟩
  filter_upwards [t.leaks] with p hp
  intro _ φ g
  apply LowRank.mono (hp φ g)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
theorem trans (t : Good K P x y R h ℓ) (u : Good K P y z S h' ℓ') :
    Good K P x z (S * R) (h + h') (ℓ + ℓ') := by
  constructor
  · intro _
    rw [det_mul]
    exact mul_ne_zero u.det_ne t.det_ne
  · rw [add_comm]; exact u.row.mul t.row
  filter_upwards [t.leaks, u.leaks] with p ht hu
  intro _ φ g
  unfold Leaks
  rw [Matrix.map_mul, discrepancy_mul _ ((P p).F ∘ (fun i => g * Unitriangular.map φ (y i))),
    (add_mul), add_mul]
  exact (LowRank.mul_left (ht φ g) _).add (LowRank.mul_right (hu φ g) _)
theorem reindex (t : Good K P x y R h ℓ) (e f : κ ≃ ι) :
    Good K P (x ∘ e) (y ∘ f) (R.submatrix f e) h ℓ := by
  classical
  apply mk'
  · change (Matrix.reindex f.symm e.symm R).det ≠ 0
    rw [det_reindex]
    apply mul_ne_zero _ t.det_ne
    exact ((Units.isUnit _).map (Int.castRingHom _)).ne_zero
  · exact t.row.submatrix f e
  filter_upwards [t.leaks] with p ht
  intro _ φ g
  exact (ht φ g).reindex e f
theorem blockDiagonal [DecidableEq κ] {B : κ → Matrix ι ι (𝓞 K)}
    {x y : ι × κ → G d A}
    (t : ∀ k, Good K P (fun i => x (i, k)) (fun i => y (i, k)) (B k) h ℓ) :
    Good K P x y (blockDiagonal B) h ℓ := by
  classical
  apply mk'
  · rw [det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => (t k).det_ne
  · exact RowCost.blockDiagonal (fun k => (t k).row)
  filter_upwards [eventually_all.mpr fun k => (t k).leaks] with p ht
  intro _ φ g
  unfold Leaks
  rw [blockDiagonal_map _ _ (map_zero _), discrepancy_blockDiagonal]
  refine ((LowRank.blockDiagonal (fun k => ht k φ g)).submatrix _ _).mono ?_
  rw [Fintype.card_prod, Nat.cast_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)
theorem one [DecidableEq ι] (P : Family d s)
    (hxy : (Nat.card {i // x i ≠ y i} : ℝ) ≤ ℓ * Fintype.card ι) :
    Good K P x y 1 0 ℓ := by
  classical
  refine mk' (by rw [det_one]; exact one_ne_zero) RowCost.one ?_
  apply Eventually.of_forall
  intro p _ φ g
  unfold Leaks
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  refine (LowRank.of_cols (fun j => x j.1 ≠ y j.1) ?_).mono ?_
  · rintro ⟨i, v⟩ ⟨j, b⟩ h
    have hj : x j = y j := not_not.mp h
    by_cases hij : i = j
    · subst j
      simp only [discrepancy_apply, Function.comp_apply, hj, sub_self, mul_zero]
    · simp only [discrepancy_apply, one_apply_ne hij, zero_mul]
  · rw [Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
          (p := fun i => x i ≠ y i)), Fintype.card_prod, Nat.cast_mul,
          ← Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _)
end
theorem leftTranslate {P : Family d s} {x y : ι → G d A}
    {R : Matrix ι ι (𝓞 K)} {h ℓ : ℝ} (t : Good K P x y R h ℓ) (g : G d A) :
    Good K P (g * x ·) (g * y ·) R h ℓ := by
  refine ⟨t.det_ne, t.row, ?_⟩
  filter_upwards [t.leaks] with p ht
  intro _ φ a
  simpa only [mul_assoc, map_mul] using ht φ (a * Unitriangular.map φ g)
theorem eventually_leaks {P : Family d s} {x y : ι → G d A}
    {R : Matrix ι ι (𝓞 K)} {h ℓ : ℝ} (t : Good K P x y R h ℓ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : A →+* W p s (ZMod p)),
      Leaks (P p) (Unitriangular.map φ ∘ x) (Unitriangular.map φ ∘ y) (R.map (residue K φ)) ℓ := by
  filter_upwards [t.leaks] with p ht
  intro _ φ
  simpa only [one_mul, Function.comp_def] using ht φ 1
end Good
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.List
noncomputable section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.NumberTheory.ABC.Transport (Match)
open OAI.NumberTheory.ABC.Decoder NumberField
variable {d s : ℕ} [NeZero s] {K A : Type} [Field K] [CommRing A] [Algebra (𝓞 K) A]
variable {ι κ : Type} [Fintype ι] [Fintype κ] {x y z : ι → G d A} {h h' ℓ ℓ' : ℝ}
section
variable {P : Family d s}
namespace Trip
theorem mono (t : Trip K P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Trip K P x y h' ℓ' := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.mono hh hl⟩
theorem trans (t : Trip K P x y h ℓ) (u : Trip K P y z h' ℓ') :
    Trip K P x z (h + h') (ℓ + ℓ') := by
  obtain ⟨_, t⟩ := t
  obtain ⟨_, u⟩ := u
  exact ⟨_, t.trans u⟩
theorem reindex (t : Trip K P x y h ℓ) (e f : κ ≃ ι) :
    Trip K P (x ∘ e) (y ∘ f) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.reindex e f⟩
theorem of_match (P : Family d s) (hm : Match x y ℓ) :
    Trip K P x y 0 ℓ := by
  classical
  obtain ⟨e, he⟩ := hm
  have t : Trip K P x (y ∘ e) 0 ℓ := ⟨_, Good.one P he⟩
  simpa [Function.comp_assoc] using t.reindex (.refl _) e.symm
theorem batch {x y : ι × κ → G d A}
    (t : ∀ i, Trip K P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Trip K P x y h ℓ := by
  classical
  choose R ht using t
  have u : Trip K P (x ∘ Prod.swap) (y ∘ Prod.swap) h ℓ :=
    ⟨_, Good.blockDiagonal ht⟩
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)
end Trip
namespace Ride
theorem mono (t : Ride K P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Ride K P x y h' ℓ' :=
  ⟨t.forward.mono hh hl, t.backward.mono hh hl⟩
theorem symm (t : Ride K P x y h ℓ) : Ride K P y x h ℓ :=
  ⟨t.backward, t.forward⟩
theorem trans (t : Ride K P x y h ℓ) (u : Ride K P y z h' ℓ') :
    Ride K P x z (h + h') (ℓ + ℓ') := by
  refine ⟨t.forward.trans u.forward, ?_⟩
  rw [add_comm h, add_comm ℓ]
  exact u.backward.trans t.backward
theorem reindex₂ (t : Ride K P x y h ℓ) (e f : κ ≃ ι) :
    Ride K P (x ∘ e) (y ∘ f) h ℓ :=
  ⟨t.forward.reindex e f, t.backward.reindex f e⟩
theorem reindex (t : Ride K P x y h ℓ) (e : κ ≃ ι) :
    Ride K P (x ∘ e) (y ∘ e) h ℓ :=
  t.reindex₂ e e
theorem of_match (P : Family d s) (hm : Match x y ℓ) :
    Ride K P x y 0 ℓ :=
  ⟨Trip.of_match P hm, Trip.of_match P hm.symm⟩
theorem refl (P : Family d s) (x : ι → G d A) : Ride K P x x 0 0 := by
  apply of_match
  exact ⟨.refl _, by simp⟩
theorem batch {x y : ι × κ → G d A}
    (t : ∀ i, Ride K P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Ride K P x y h ℓ :=
  ⟨Trip.batch fun i => (t i).forward, Trip.batch fun i => (t i).backward⟩
end Ride
end
section Translation
variable {P : Family d s}
theorem Trip.leftTranslate (t : Trip K P x y h ℓ) (g : G d A) :
    Trip K P (g * x ·) (g * y ·) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.leftTranslate g⟩
theorem Ride.leftTranslate (t : Ride K P x y h ℓ) (g : G d A) :
    Ride K P (g * x ·) (g * y ·) h ℓ :=
  ⟨t.forward.leftTranslate g, t.backward.leftTranslate g⟩
end Translation
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.AxisTranslation
noncomputable section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open OAI.NumberTheory.ABC.Decoder AlgebraicTransport NumberField
variable {s d : ℕ} [NeZero s] {P : Family d s}
variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra (𝓞 K) R]
variable {r m ν : ℕ} {h ℓ : ℝ}
theorem shift_grid (g : (Fin r → R) → G d R) (t : Fin r → R)
    (lines : ∀ i base, Ride K P
      (fun j : Fin m × Fin ν ↦ g (Function.update base i (j.1.val : R)))
      (fun j ↦ g (Function.update base i (t i + j.1.val))) h ℓ) :
    Ride K P (fun j : Node r m × Fin ν ↦ g (point R j.1))
      (fun j ↦ g (t + point R j.1)) (r * h) (r * ℓ) := by
  let offset (S : Finset (Fin r)) (k) := if k ∈ S then t k else 0
  let path S (j : Node r m × Fin ν) := g (offset S + point R j.1)
  suffices ∀ S, Ride K P (path ∅) (path S) (S.card * h) (S.card * ℓ) by
    have beg : offset ∅ = 0 := funext fun _ ↦ by simp [offset]
    have last : offset Finset.univ = t := funext fun _ ↦ by simp [offset]
    simpa [path, beg, last] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul]
    exact Ride.refl _ _
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, add_mul,
      one_mul, one_mul]
    refine ih.trans ?_
    let Rest := {k // k ≠ i} → Fin m
    let A := Rest × Fin m × Fin ν
    let base (f : Rest) (k) :=
      if hk : k ≠ i then offset S k + (f ⟨k, hk⟩).val else 0
    have block : Ride K P
        (fun a : A ↦ g (Function.update (base a.1) i (a.2.1.val : R)))
        (fun a ↦ g (Function.update (base a.1) i (t i + a.2.1.val))) h ℓ :=
      Ride.batch fun f ↦ lines i (base f)
    let split : Node r m ≃ Rest × Fin m :=
      (Equiv.piSplitAt i _).trans (Equiv.prodComm _ _)
    let e : Node r m × Fin ν ≃ A :=
      (Equiv.prodCongr split (.refl _)).trans (Equiv.prodAssoc _ _ _)
    have fst (j) : (e j).1 = (fun k ↦ j.1 k.val) := rfl
    have snd (j) : (e j).2.1 = j.1 i := rfl
    convert block.reindex e using 1 <;>
      funext j <;>
      simp only [path, Function.comp_apply, fst, snd] <;>
      congr 1 <;>
      funext k <;>
      by_cases hk : k = i <;>
      simp [base, offset, point, hk, hi]
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Reindexing
noncomputable section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.NumberTheory.ABC.Transport (Match EvenFibers)
open OAI.NumberTheory.ABC.Decoder NumberField
variable {d s : ℕ} [NeZero s] {K A : Type} [Field K] [CommRing A] [Algebra (𝓞 K) A]
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {h h' ℓ ℓ' : ℝ} {D E : ℕ}
section
variable {P : Family d s}
theorem Ride.pullback {x y : ι → G d A} (t : Ride K P x y h ℓ)
    {f : κ → ι} (hf : EvenFibers f) :
    Ride K P (x ∘ f) (y ∘ f) h ℓ := by
  obtain ⟨e, he⟩ := hf.exists_prod
  let d := Fintype.card κ / Fintype.card ι
  have u : Ride K P (fun i : Fin d × ι => x i.2) (fun i => y i.2) h ℓ :=
    Ride.batch fun _ => t
  have : f = fun j => (e j).1 := funext fun j => (he j).symm
  rw [this]
  exact u.reindex (e.trans (.prodComm _ _))
namespace Shuttle
variable {x : ι → G d A} {y : κ → G d A}
theorem of_ride [Nonempty τ] {f : τ → ι} {g : τ → κ}
    (hf : EvenFibers f) (hg : EvenFibers g) (t : Ride K P (x ∘ f) (y ∘ g) h ℓ) :
    Shuttle K P x y h ℓ (Fintype.card τ) := by
  refine ⟨Fintype.card_pos, hf.dvd, hg.dvd, ?_⟩
  intro σ _ f' g' hd hf' hg'
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd hd
  obtain ⟨e, he⟩ := hf'.exists_perm (hf.comp ha)
  obtain ⟨d, hd⟩ := hg'.exists_perm (hg.comp ha)
  rw [funext he, funext hd]
  exact (t.pullback ha).reindex₂ e d
theorem of_ride_self [Nonempty ι] {w : ι → G d A} (t : Ride K P x w h ℓ) :
    Shuttle K P x w h ℓ (Fintype.card ι) :=
  of_ride EvenFibers.id EvenFibers.id t
theorem of_match [Nonempty ι] (P : Family d s) {w : ι → G d A}
    (hm : Match x w ℓ) :
    Shuttle K P x w 0 ℓ (Fintype.card ι) :=
  of_ride_self (Ride.of_match P hm)
theorem refl [Nonempty ι] (P : Family d s) (x : ι → G d A) :
    Shuttle K P x x 0 0 (Fintype.card ι) :=
  of_ride_self (Ride.refl P x)
theorem symm (t : Shuttle K P x y h ℓ D) : Shuttle K P y x h ℓ D :=
  ⟨t.pos, t.right, t.left, fun hd hf hg => (t.ride hd hg hf).symm⟩
theorem mono (t : Shuttle K P x y h ℓ D) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Shuttle K P x y h' ℓ' D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => (t.ride hd hf hg).mono hh hl⟩
theorem enlarge (t : Shuttle K P x y h ℓ D) (hE : 0 < E) (hd : D ∣ E) :
    Shuttle K P x y h ℓ E :=
  ⟨hE, t.left.trans hd, t.right.trans hd, fun he => t.ride (hd.trans he)⟩
theorem trans_same {z : τ → G d A} (t : Shuttle K P x y h ℓ D)
    (u : Shuttle K P y z h' ℓ' D) :
    Shuttle K P x z (h + h') (ℓ + ℓ') D := by
  refine ⟨t.pos, t.left, u.right, ?_⟩
  intro σ _ f g hd hf hg
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd (t.right.trans hd)
  exact (t.ride hd hf ha).trans (u.ride hd ha hg)
theorem trans {z : τ → G d A} (t : Shuttle K P x y h ℓ D)
    (u : Shuttle K P y z h' ℓ' E) :
    Shuttle K P x z (h + h') (ℓ + ℓ') (D * E) := by
  have hDE := Nat.mul_pos t.pos u.pos
  exact (t.enlarge hDE (dvd_mul_right _ _)).trans_same (u.enlarge hDE (dvd_mul_left _ _))
end Shuttle
end
theorem Shuttle.leftTranslate {P : Family d s} {x : ι → G d A} {y : κ → G d A}
    (t : Shuttle K P x y h ℓ D) (a : G d A) :
    Shuttle K P (a * x ·) (a * y ·) h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => (t.ride hd hf hg).leftTranslate a⟩
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Translation
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open NumberField AlgebraicTransport OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Transport (Match EvenFibers)
variable {s d : ℕ} [NeZero s] {P : Family d s}
variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra (𝓞 K) R]
variable {ι C N : Type} [Fintype ι] [Fintype C] [Fintype N]
variable {h δ : ℝ}
private theorem columns {u v : C × N → G d R}
    (r : ∀ n, Ride K P (fun c ↦ u (c, n)) (fun c ↦ v (c, n)) h δ) :
    Ride K P u v h δ :=
  have swapped : Ride K P (u ∘ Prod.swap) (v ∘ Prod.swap) h δ := Ride.batch r
  swapped.reindex (.prodComm C N)
theorem diagram [Nonempty ι] [Nonempty C] [Nonempty N]
    {x : ι → G d R} {z : G d R} (comm : ∀ g, z * g = g * z)
    (u v : C × N → G d R)
    (stable : ∀ a, Match x (fun i ↦ x i * u a) δ)
    (move : ∀ c, Ride K P (fun n ↦ u (c, n)) (fun n ↦ v (c, n)) h δ)
    (turn : ∀ n, Match (fun c ↦ v (c, n)) (fun c ↦ z * v (c, n)) δ) :
    Shuttle K P x (fun i ↦ z * x i) (2 * h) (5 * δ) (Fintype.card (ι × C × N)) := by
  let X (a : ι × C × N) := x a.1
  let U a := X a * u a.2
  let V a := X a * v a.2
  have insert : Ride K P X U 0 δ :=
    columns fun a ↦ Ride.of_match P (stable a)
  have along : Ride K P U V h δ :=
    Ride.batch fun i ↦ (Ride.batch move).leftTranslate (x i)
  have vertical : Ride K P V (fun a ↦ z * V a) 0 δ := by
    have r : Ride K P v (fun b ↦ z * v b) 0 δ :=
      columns fun n ↦ Ride.of_match P (turn n)
    refine Ride.batch fun i ↦ ?_
    simpa only [V, X, ← mul_assoc, comm] using r.leftTranslate (x i)
  have top := insert.trans along
  have bottom := top.symm.leftTranslate z
  exact Shuttle.of_ride EvenFibers.fst EvenFibers.fst
    (((top.trans vertical).trans bottom).mono (le_of_eq (by ring)) (le_of_eq (by ring)))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.LargeBox
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open NumberField Filter HorizontalPacket AlgebraicTransport OAI.NumberTheory.ABC.Decoder
open Hermite (nodes copies)
open OAI.NumberTheory.ABC.Transport (Box)
variable {s r d : ℕ} [NeZero s] [NeZero r] [NeZero d] {a L T W : ℝ}
variable {K : Type} [Field K] [NumberField K] {y : 𝓞 K}
variable {R : Type} [CommRing R] [Algebra (𝓞 K) R]
theorem far (interpolate : Hermite.InterpolationBound) (J : JetIndex s r d)
    (p : Parameters r d a L) (C : Code s r y W R)
    (hd : 1000 ≤ d) (ha : 0 < a) (ha' : a ≤ 1 / 4)
    (hL : (d : ℝ)^4 ≤ L) (hT : L ≤ T)
    (hW : 1 ≤ W) (range : p.radius * W ≤ T / 2) :
    ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong J.shape a q →
      ∃ D : ℕ, D ≤ q^2 ∧
        Shuttle K P (box R d T)
          (fun x ↦ central d (algebraMap (𝓞 K) R y) * box R d T x)
          (2 * (r * wireCost (nodes p.σ C.D) (copies p.σ q) C.H)) (5 * slack d L) D := by
  let m := nodes p.σ C.D
  have mn : NeZero m := ⟨(p.nodes_pos C.positive).ne'⟩
  let A := Color r m p.M
  let B := Node r m
  filter_upwards [
      interpolate J.shape (by omega) ha ha' p.pos p.small, p.copies_pos,
      eventually_ge_atTop (Fintype.card (Box d T) * Fintype.card A * Fintype.card B)]
    with q interp νpos large
  intro P str
  let ν := copies p.σ q
  have νn : NeZero ν := ⟨νpos.ne'⟩
  refine ⟨Fintype.card (Box d T × A × B × Fin ν), ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      ← mul_assoc, ← mul_assoc, sq]
    exact Nat.mul_le_mul large (p.copies_le q)
  let u (k : A × B × Fin ν) := J.motion (paint C.f k.1) (point R k.2.1)
  let v (k : A × B × Fin ν) := J.motion (paint C.f k.1) (C.t + point R k.2.1)
  refine diagram (fun _ ↦ central_comm ..) u v ?_ ?_ ?_
  · intro k
    exact p.absorb J hd hL hT hW range C.s_le C.positive C.square C.deg C.size R k.1 k.2.1
  · intro c
    refine Ride.mono (shift_grid (J.motion (paint C.f c)) C.t ?_) le_rfl p.leak
    intro i base
    have hor := J.horizontal_wire (paint C.f c) base i (NeZero.pos s) C.s_le
      ((degree_paint ..).trans C.deg)
    have along := interp P str K hor (C.t i) C.H C.nonneg (C.shift i)
    simp only [J.eval_wire] at along
    exact along
  · intro j
    exact J.motion_match C.jet j.1 p.wrap
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Coefficients
noncomputable section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.NumberTheory.ABC.Witt Filter NumberField
theorem cast_surjective (p s : ℕ) [Fact p.Prime] :
    Function.Surjective (Int.castRingHom (W p s (ZMod p))) := by
  intro y
  let e := (TruncatedWittVector.zmodEquivTrunc p s).trans W.mathRingEquiv.symm
  obtain ⟨z, rfl⟩ := e.surjective y
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
  exact ⟨n, (map_intCast e n).symm⟩
variable {K : Type*} [Field K]
theorem eventually_ne_zero {x : 𝓞 K} (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ φ : 𝓞 K →+* ZMod p, φ x ≠ 0 := by
  obtain ⟨n, hn, hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) x).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hx)
  filter_upwards [eventually_gt_atTop n.natAbs] with p hp φ h0
  have hz : (n : ZMod p) = 0 := by simpa [h0] using map_dvd φ hd
  have hdiv : (p : ℤ) ∣ n := (CharP.intCast_eq_zero_iff _ p n).mp hz
  exact hp.not_ge <| Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
    (by simpa using Int.natAbs_dvd_natAbs.mpr hdiv)
theorem eventually_witt_isUnit {x : 𝓞 K} (hx : x ≠ 0) (s : ℕ) [NeZero s] :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p s (ZMod p)), IsUnit (φ x) := by
  filter_upwards [eventually_ne_zero hx] with p hp _ φ
  exact (W.isUnit_iff _).mpr (isUnit_iff_ne_zero.mpr <| hp (W.base.comp φ))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.ChangeOfRings
noncomputable section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open NumberField Filter HorizontalPacket OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra
variable {d s : ℕ} [NeZero s] {ι κ : Type} [Fintype ι] [Fintype κ]
variable {P : Families d s} {h ℓ : ℝ} {D : ℕ}
section Integer
variable (K R : Type) [Field K] [CharZero K] [CommRing R] [Algebra (𝓞 K) R]
  {x y : ι → G d ℤ}
theorem Good.of_int {M : Matrix ι ι ℤ} (t : OAI.NumberTheory.ABC.Transport.Good P.onInt x y M h ℓ) :
    Good K P (Unitriangular.map (Int.castRingHom R) ∘ x) (Unitriangular.map (Int.castRingHom R) ∘ y)
      (M.map (Int.castRingHom _)) h ℓ := by
  constructor
  · intro _
    change ((Int.castRingHom (𝓞 K)).mapMatrix _).det ≠ 0
    rw [← RingHom.map_det, Int.coe_castRingHom]
    exact Int.cast_ne_zero.mpr t.det_ne
  · intro v i
    simpa [InfinitePlace.map_intCast, Int.norm_eq_abs] using t.row i
  filter_upwards [t.leaks] with p hp _ φ g
  have he : (M.map (Int.castRingHom _)).map (residue K φ) = OAI.NumberTheory.ABC.Transport.red p M := by
    ext i j
    simp [OAI.NumberTheory.ABC.Transport.red]
  obtain ⟨z, rfl⟩ := Unitriangular.map_surjective (cast_surjective p s) g
  have hc : φ.comp (Int.castRingHom R) = Int.castRingHom _ := Subsingleton.elim _ _
  rw [he]
  simp only [Function.comp_apply, ← Unitriangular.map_comp, hc, ← map_mul]
  exact hp z
theorem Trip.of_int (t : OAI.NumberTheory.ABC.Transport.Trip P.onInt x y h ℓ) :
    Trip K P (Unitriangular.map (Int.castRingHom R) ∘ x) (Unitriangular.map (Int.castRingHom R) ∘ y) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, Good.of_int K R t⟩
theorem Ride.of_int (t : OAI.NumberTheory.ABC.Transport.Ride P.onInt x y h ℓ) :
    Ride K P (Unitriangular.map (Int.castRingHom R) ∘ x) (Unitriangular.map (Int.castRingHom R) ∘ y) h ℓ :=
  ⟨Trip.of_int K R t.forward, Trip.of_int K R t.backward⟩
theorem Shuttle.of_int {y : κ → G d ℤ} (t : OAI.NumberTheory.ABC.Transport.Shuttle P.onInt x y h ℓ D) :
    Shuttle K P (Unitriangular.map (Int.castRingHom R) ∘ x)
      (Unitriangular.map (Int.castRingHom R) ∘ y) h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => Ride.of_int K R (t.ride hd hf hg)⟩
end Integer
section Localization
variable {K R : Type} [Field K] [CommRing R] [Algebra (𝓞 K) R]
  {x y : ι → G d (𝓞 K)}
  (u : 𝓞 K) (hu : u ≠ 0) [IsLocalization.Away u R]
include hu
theorem Good.delocalize {M : Matrix ι ι (𝓞 K)}
    (t : Good K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) M h ℓ) :
    Good K P x y M h ℓ := by
  refine ⟨t.det_ne, t.row, ?_⟩
  filter_upwards [t.leaks, eventually_witt_isUnit hu s] with p hp hp' _ φ g
  obtain ⟨ψ, rfl⟩ : ∃ ψ : R →+* W p s (ZMod p), ψ.comp (algebraMap (𝓞 K) R) = φ :=
    ⟨_, IsLocalization.Away.lift_comp u (hp' φ)⟩
  exact hp ψ g
theorem Trip.delocalize
    (t : Trip K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) h ℓ) :
    Trip K P x y h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, Good.delocalize u hu t⟩
theorem Ride.delocalize
    (t : Ride K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) h ℓ) :
    Ride K P x y h ℓ :=
  ⟨Trip.delocalize u hu t.forward, Trip.delocalize u hu t.backward⟩
theorem Shuttle.delocalize {y : κ → G d (𝓞 K)}
    (t : Shuttle K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) h ℓ D) :
    Shuttle K P x y h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => Ride.delocalize u hu (t.ride hd hf hg)⟩
end Localization
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Curves
noncomputable section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
variable {d s : ℕ}
namespace Shape
variable (S : Shape d s)
include S in
lemma le : s ≤ d :=
  Nat.le_of_succ_le_succ (by simpa using Fintype.card_le_of_surjective _ S.onto)
lemma jump_le (r : Root d) : S.jump r ≤ s :=
  (Nat.sub_le ..).trans (Nat.le_of_lt_succ (S.wt r.j).isLt)
lemma jump_add (r : Root d) (k : r.Mid) :
    S.jump (r.left k) + S.jump (r.right k) = S.jump r := by
  have := S.mono k.property.1.le
  have := S.mono k.property.2.le
  simp only [jump, Root.left_i, Root.left_j, Root.right_i, Root.right_j]
  omega
@[simp] lemma jump_top [NeZero d] : S.jump (Root.top d) = s := by
  obtain ⟨i, hi⟩ := S.onto 0
  obtain ⟨j, hj⟩ := S.onto (Fin.last s)
  have := S.mono (Fin.zero_le i)
  have := S.mono (Fin.le_last j)
  simp only [jump, Root.top_i, Root.top_j]
  have : (S.wt i).val = 0 := congrArg Fin.val hi
  have : (S.wt j).val = s := congrArg Fin.val hj
  omega
lemma jump_simple (i : Fin d) : S.jump (Root.simple i) ≤ 1 := by
  simp only [jump, Root.simple_i, Root.simple_j]
  by_contra! h
  obtain ⟨j, hj⟩ := S.onto ⟨(S.wt i.castSucc).val + 1, by omega⟩
  have : (S.wt j).val = (S.wt i.castSucc).val + 1 := congrArg Fin.val hj
  rcases le_or_gt j i.castSucc with h₀|h₀
  · have := S.mono h₀
    omega
  · have := S.mono (show i.succ ≤ j from h₀)
    omega
end Shape
variable {R A T : Type} [CommRing R] [CommRing A] [CommRing T]
  {S : Shape d s} {g : G d (Polynomial R)} {D : ℕ}
lemma eval₂_map_curve (g : G d (Polynomial R)) (f : R →+* T) (h : T →+* A) (x : A) :
    Unitriangular.map (eval₂RingHom h x) (Unitriangular.map (mapRingHom f) g) =
      Unitriangular.map (eval₂RingHom (h.comp f) x) g :=
  entry_ext fun _ => eval₂_map f h x
lemma eval_map_curve (g : G d (Polynomial R)) (f : R →+* T) (x : R) :
    Unitriangular.map (evalRingHom (f x)) (Unitriangular.map (mapRingHom f) g) =
      Unitriangular.map f (Unitriangular.map (evalRingHom x) g) :=
  entry_ext fun r => by simp
lemma Horizontal.map (hg : Horizontal S g D) (f : R →+* T) :
    Horizontal S (Unitriangular.map (mapRingHom f) g) D where
  pos := hg.pos
  deg r := natDegree_map_le.trans (hg.deg r)
  dvd h x z r := by
    rw [eval₂_map_curve, eval₂_map_curve]
    exact hg.dvd _ _ _ _
lemma eval₂_taylor_curve (g : G d (Polynomial R)) (f : R →+* A) (t : R) (x : A) :
    Unitriangular.map (eval₂RingHom f x) (Unitriangular.map (taylorAlgHom t).toRingHom g) =
      Unitriangular.map (eval₂RingHom f (x + f t)) g :=
  entry_ext fun _ => by simp [taylor_apply, eval₂_comp]
lemma eval_taylor_curve (g : G d (Polynomial R)) (t x : R) :
    Unitriangular.map (evalRingHom x) (Unitriangular.map (taylorAlgHom t).toRingHom g) =
      Unitriangular.map (evalRingHom (x + t)) g :=
  eval₂_taylor_curve _ _ _ _
lemma Horizontal.translate (hg : Horizontal S g D) (t : R) :
    Horizontal S (Unitriangular.map (taylorAlgHom t).toRingHom g) D where
  pos := hg.pos
  deg r := (natDegree_taylor _ t).trans_le (hg.deg r)
  dvd f x z r := by
    rw [eval₂_taylor_curve, eval₂_taylor_curve, add_right_comm x z]
    exact hg.dvd _ _ _ _
lemma eval₂_C_matrix (h : G d R) (f : R →+* A) (x : A) :
    Unitriangular.map (eval₂RingHom f x) (Unitriangular.map C h) = Unitriangular.map f h :=
  entry_ext fun _ => by simp
lemma eval_C_matrix (h : G d R) (x : R) :
    Unitriangular.map (evalRingHom x) (Unitriangular.map C h) = h :=
  eval₂_C_matrix h (RingHom.id _) x
lemma Horizontal.left (hg : Horizontal S g D) (h : G d R) :
    Horizontal S (Unitriangular.map C h * g) D where
  pos := hg.pos
  deg r := by
    rw [entry_mul]
    refine natDegree_add_le_of_degree_le ?_ ?_
    · exact natDegree_add_le_of_degree_le (by simp) (hg.deg _)
    · exact natDegree_sum_le_of_forall_le _ _ fun _ _ =>
        (natDegree_C_mul_le ..).trans (hg.deg _)
  dvd f x z r := by
    rw [map_mul, map_mul, eval₂_C_matrix, eval₂_C_matrix, mul_inv_rev,
      mul_assoc, inv_mul_cancel_left]
    exact hg.dvd _ _ _ _
lemma horizontal_simple (S : Shape d s) (i : Fin d) :
    Horizontal S (simple i (X : Polynomial R)) 1 where
  pos := Nat.one_pos
  deg r := by rw [entry_simple]; split; exact natDegree_X_le; simp
  dvd f x z r := by
    rw [map_simple, map_simple]
    simp only [coe_eval₂RingHom, eval₂_X]
    rw [simple_add, inv_mul_cancel_left, entry_simple]
    split
    · subst r
      simpa using (pow_dvd_pow z (S.jump_simple i))
    · exact dvd_zero _
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Lines
noncomputable section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt
theorem Families.Strong.onInt {d s : ℕ} [NeZero s] {S : Shape d s}
    {P : Families d s} {a : ℝ} {q : ℕ} (h : P.Strong S a q) :
    P.onInt.Strong a q := by
  intro p _
  refine ⟨(h p).dim, (h p).pop, ?_⟩
  intro σ hσ hσ' hq
  obtain ⟨B, hsub, hsize, hw⟩ := (h p).curve σ hσ hσ' hq
  let f := Unitriangular.map (Int.castRingHom (W p s (ZMod p))) (n := d+1)
  refine ⟨fun g => B (f g), fun g => hsub _, fun g => hsize _, fun g i t b => ?_⟩
  obtain ⟨w, wd, we, ws⟩ := hw _ _ ((horizontal_simple S i).left (f g)) (t : W p s (ZMod p)) b
  have eval_line (x : ℤ) :
      Unitriangular.map (evalRingHom (x : W p s (ZMod p))) (Unitriangular.map C (f g) * simple i X) =
        f (g * simple i x) := by simp [eval_C_matrix, f]
  exact ⟨w, by simpa only [one_mul] using! wd,
    by simpa only [map_intCast, eval_line] using! we,
    fun x h' hh => by simpa only [map_intCast, eval_line] using! ws x h' hh⟩
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end

