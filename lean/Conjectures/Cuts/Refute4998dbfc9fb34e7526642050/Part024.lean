import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part023

open MvPolynomial

namespace Port322
section Source365
namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry
open Set Filter Topology AffineMap
variable {F : Family} {A : Type} (C : Constraint F A)
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem dist_move (x y z : E) {t : ℝ} (ht : 0 ≤ t) :
    dist (lineMap x y t) z ^ 2 =
      (1-t) * dist x z ^ 2 + t * dist y z ^ 2 - t * (1-t) * dist x y ^ 2 := by
  rw [dist_comm, dist_comm x z, dist_comm y z, dist_comm x y]
  simp only [dist_eq_norm]
  rw [show z - lineMap x y t = z - x - t • (y - x) by
        simp [lineMap_apply]; abel, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_of_nonneg ht, show z - y = z - x - (y - x) by abel]
  rw [norm_sub_sq_real (x := z - x)]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem min_flip (x y z : E)
    (h : ∀ t ∈ Icc (0:ℝ) 1, dist x z ≤ dist (lineMap x y t) z)
    {t : ℝ} (ht : 0 ≤ t) : dist x y ≤ dist (lineMap x z t) y := by
  have he : dist x y ^ 2 ≤ dist y z ^ 2 - dist x z ^ 2 := by
    have ha : Continuous (fun t : ℝ => (1-t) * dist x y ^ 2) := by fun_prop
    simpa using le_of_tendsto (ha.continuousWithinAt (x := 0) (s := Ioi 0)) (b := dist y z ^ 2 - dist x z ^ 2) (by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
      apply le_of_mul_le_mul_left _ hs.1
      have := pow_le_pow_left₀ dist_nonneg (h s ⟨hs.1.le, hs.2⟩) 2
      rw [dist_move _ _ _ hs.1.le] at this
      linarith only [this])
  apply le_of_sq_le_sq _ dist_nonneg
  rw [dist_move _ _ _ ht, dist_comm z y]
  linarith only [mul_le_mul_of_nonneg_left he ht, mul_nonneg (sq_nonneg t) (sq_nonneg (dist x z))]
section Insert
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def feasible (i : A → I) (d : Distance I) (p : I → E)
    (x : E) (e : Distance (Option I)) : Prop :=
  C.holds (some ∘ i) e ∧ e.pull some = d ∧
  ∀ a, e none (some a) ≤ dist x (p a)
variable {C} {i : A → I} {d : Distance I} {p : I → E}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem feasible.compact [FiniteDimensional ℝ E] (z : E) (R : ℝ) :
    IsCompact {P : E × Distance (Option I) | dist P.1 z ≤ R ∧ feasible C i d p P.1 P.2} := by
  let b : Distance (Option I)
    | none, none => 0
    | some a, none => R + dist z (p a)
    | none, some a => R + dist z (p a)
    | some a, some b => d a b
  let := FiniteDimensional.proper_real E
  apply ((isCompact_closedBall z R).prod
    (isCompact_Icc (a := 0) (b := b))).of_isClosed_subset
  · refine (isClosed_le (by fun_prop) continuous_const).and
      (((C.closed _).preimage continuous_snd).and
      ((isClosed_eq ((Distance.continuous_pull _).comp continuous_snd) continuous_const).and
        ?_))
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_le (by fun_prop) (by fun_prop)
  · rintro ⟨x, e⟩ ⟨hx, he, hed, hr⟩
    change dist x z ≤ R at hx
    have hl : WireLaws e := F.laws (C.good he)
    refine ⟨hx, hl.nonneg, ?_⟩
    change e ≤ b
    have hub (a : I) : e none (some a) ≤ R + dist z (p a) :=
      (hr a).trans ((dist_triangle _ z _).trans (by gcongr))
    rintro (_|a) (_|c)
    · exact (hl.self _).le
    · exact hub _
    · rw [hl.comm]
      exact hub _
    · exact (Distance.of_pull_eq hed _ _).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem feasible.move (hd : ∀ a b, d a b ≤ dist (p a) (p b))
    {x : E} {e : Distance (Option I)} (h : feasible C i d p x e)
    {a : I} (ha : e none (some a) = dist x (p a))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ e', feasible C i d p (lineMap x (p a) t) e' := by
  obtain ⟨e', he', he, hb⟩ := C.insert h.1 none (some a) _ ht
  let g : Option I → Option (Option I) := Option.map some
  refine ⟨e'.pull g, C.pull _ _ he', ?_, ?_⟩
  · change (e'.pull some).pull some = d
    rw [he, h.2.1]
  · intro b
    have hc := F.cat (C.good he') ht hb (some (some b))
    simp only [Distance.of_pull_eq he] at hc
    rw [ha] at hc
    apply le_of_sq_le_sq (hc.trans _) dist_nonneg
    rw [dist_move _ _ _ ht.1]
    have hpos := (F.laws (C.good h.1)).nonneg
    have ht' := sub_nonneg.mpr ht.2
    have ht0 := ht.1
    gcongr
    · exact hpos _ _
    · exact h.2.2 b
    · exact hpos _ _
    · rw [Distance.of_pull_eq h.2.1]
      exact hd _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem insert [FiniteDimensional ℝ E] (hc : C.holds i d)
    (hd : ∀ a b, d a b ≤ dist (p a) (p b)) (z : E) :
    ∃ e, feasible C i d p z e := by
  let a₀ : I := Classical.ofNonempty
  let g : Option I → I := (·.getD a₀)
  have hf : feasible C i d p (p a₀) (d.pull g) := ⟨C.pull _ _ hc, rfl, hd _⟩
  obtain ⟨⟨x,e⟩, ⟨hx, h⟩, hmin⟩ := (feasible.compact z (dist (p a₀) z)).exists_isMinOn
    ⟨(p a₀, _), le_rfl, hf⟩ (continuous_fst.dist (continuous_const (y := z))).continuousOn
  change feasible C i d p x e at h
  have hm {y e'} (hy : feasible C i d p y e') : dist x z ≤ dist y z := by
    rcases le_total (dist y z) (dist (p a₀) z) with hy' | hy'
    · exact @hmin (y,e') ⟨hy',hy⟩
    · exact hx.trans hy'
  have hr : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a, e none (some a) ≤ dist (lineMap x z t) (p a) := by
    rw [eventually_all]
    intro a
    rcases (h.2.2 a).lt_or_eq with ha | ha
    · have ct : Continuous (fun t : ℝ => dist (lineMap x z t) (p a)) := by fun_prop
      exact ct.continuousWithinAt.eventually (le_mem_nhds (by simpa))
    · rw [ha]
      filter_upwards [self_mem_nhdsWithin] with t ht
      apply min_flip x _ _ _ (le_of_lt ht)
      intro s hs
      obtain ⟨_, hf'⟩ := h.move hd ha hs
      exact hm hf'
  obtain ⟨t, hr, ht⟩ := (hr.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one))).exists
  have hle := hm ⟨h.1, h.2.1, hr⟩
  rw [dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)] at hle
  have he : x = z := by
    by_contra hne
    linarith only [hle, mul_pos ht.1 (dist_pos.mpr hne)]
  rw [← he]
  exact ⟨_, h⟩
end Insert
variable [FiniteDimensional ℝ E]
open Function
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem extend (p : J → E) {I : Type} [Fintype I] [Nonempty I]
    {i : A → I} {d : Distance I} (hc : C.holds i d)
    (f : I → J) (hf : Injective f)
    (hd : ∀ a b, d a b ≤ dist (p (f a)) (p (f b))) :
    ∃ e : Distance J, C.holds (f ∘ i) e ∧ e.pull f = d ∧
      ∀ a b, e a b ≤ dist (p a) (p b) := by
  by_cases hs : Surjective f
  · obtain ⟨g, hg⟩ := hs.hasRightInverse
    have hl := hg.leftInverse_of_injective hf
    refine ⟨d.pull g, C.pull _ _ ?_, ?_, ?_⟩
    · simpa only [← comp_assoc, hl.id, id_comp]
    · funext a b; simp [Distance.pull, hl a, hl b]
    · intro a b; simpa only [Distance.pull, hg a, hg b] using hd (g a) (g b)
  simp only [Surjective, not_forall, not_exists] at hs
  obtain ⟨y, hy⟩ := hs
  let g : Option I → J := Option.elim' y f
  have hg : Injective g := by
    rintro (_|a) (_|b) h
    · rfl
    · exact (hy _ h.symm).elim
    · exact (hy _ h).elim
    · exact congrArg some (hf h)
  obtain ⟨e, he, heq, hr⟩ := insert hc (p := p ∘ f) hd (p y)
  have hl := F.laws (C.good he)
  have hd' : ∀ a b, e a b ≤ dist (p (g a)) (p (g b)) := by
    rintro (_|a) (_|b)
    · rw [hl.self]; exact dist_nonneg
    · exact hr _
    · rw [hl.comm, dist_comm]; exact hr _
    · rw [Distance.of_pull_eq heq]; exact hd _ _
  obtain ⟨e', he', he'e, hr'⟩ := extend p he g hg hd'
  refine ⟨e', he', ?_, hr'⟩
  change (e'.pull g).pull some = _
  rw [he'e, heq]
termination_by Fintype.card J - Fintype.card I
decreasing_by
  have := Fintype.card_le_of_injective _ hg
  rw [Fintype.card_option] at this ⊢
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem MetricResults.assemblyStep : MetricResults where
  plane := by intro F _ _ _ _ hd hnt _ _ _ p; exact F.plane hd hnt p
  extend := by
    intro F A C I J _ _ _ _ d i h f hf p s hs hd
    simpa only [dist_smul₀, Real.norm_of_nonneg hs] using
      WireGeometry.extend C (fun j => s • p j) h f hf (fun a b => by
        simpa only [dist_smul₀, Real.norm_of_nonneg hs] using hd a b)
end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end Source365
end Port322
namespace Port322
section Source058
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial Port322.MvPolynomial
universe v u a
variable {σ : Type v} {R : Type u} {A : Type a} [CommRing R] [CommRing A]
variable {p s : ℕ} [Fact p.Prime]
section
variable (p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def invSupport (f : WP σ s R) : Finset (σ × Fin s →₀ ℕ) :=
  (sumAlgEquiv R _ _ (coadd p f)).support
variable {p} in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_invSupport_iff {m : σ × Fin s →₀ ℕ} {f : WP σ s R} :
    m ∈ invSupport p f ↔ invDeriv p m f ≠ 0 := mem_support_iff
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invDeriv_apply (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    invDeriv p m f = coeff m (sumAlgEquiv R _ _ (coadd p f)) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invDeriv_mul [DecidableEq σ] (m : σ × Fin s →₀ ℕ) (f g : WP σ s R) :
    invDeriv p m (f * g) =
      ∑ i ∈ Finset.HasAntidiagonal.antidiagonal m, invDeriv p i.1 f * invDeriv p i.2 g := by
  rw [invDeriv_apply, map_mul, map_mul, coeff_mul_apply]; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_invDeriv (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    coeff m (invDeriv p n f) = coeff (n.sumElim m) (coadd p f) :=
  coeff_coeff_sumAlgEquiv n m _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem swap_coadd (f : WP σ s R) :
    rename Sum.swap (coadd p f) = coadd p f := by
  let _ws := @W.ringData.{max u v}
  rw [coadd, algHom_waeval]
  apply waeval_congr
  intro i
  rw [map_add, add_comm]
  congr 1 <;> apply W.ext <;> intro j <;> simp [W.slot_map, slot_wx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_invDeriv_comm (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    coeff m (invDeriv p n f) = coeff n (invDeriv p m f) := by
  rw [invDeriv_apply, invDeriv_apply, ← coeff_coeff_commAlgEquiv,
    commAlgEquiv_sumAlgEquiv, swap_coadd]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_coadd (g : R →+* A) (f : WP σ s R) :
    map g (coadd p f) = coadd p (map g f) := by
  let _ws := @W.ringData.{max u v}
  let _wt := @W.ringData.{max a v}
  rw [coadd, coadd, map_waeval]
  apply waeval_congr
  intro i
  rw [map_add]
  congr 1 <;> apply W.ext <;> intro j <;> simp [W.slot_map, slot_wx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_invDeriv (g : R →+* A) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    map g (invDeriv p m f) = invDeriv p m (map g f) := by
  ext i
  change coeff i (map g (invDeriv p m f)) = coeff i (invDeriv p m (map g f))
  rw [coeff_map_apply, coeff_invDeriv, coeff_invDeriv, ← map_coadd, coeff_map_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invDeriv_C [DecidableEq σ] (m : σ × Fin s →₀ ℕ) (r : R) :
    invDeriv p m (C r) = if 0 = m then C r else 0 := by
  simp [invDeriv_apply, coadd]
end
section Evaluation
variable [Algebra R A]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem aeval_coadd (x y : σ → W p s A) (f : WP σ s R) :
    let _wa := @W.ringData.{a}
    aeval (Sum.elim (fun i => (y i.1).slot i.2) (fun i => (x i.1).slot i.2)) (coadd p f) =
      waeval (x + y) f := by
  intro _wa
  let _ws := @W.ringData.{max u v}
  rw [coadd, algHom_waeval]
  apply waeval_congr
  intro i
  rw [map_add, Pi.add_apply]
  congr 1 <;> apply W.ext <;> intro j <;> simp [W.slot_map, slot_wx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem waeval_add (x y : σ → W p s A) (f : WP σ s R) :
    let _wa := @W.ringData.{a}
    waeval (x + y) f =
      ∑ m ∈ invSupport p f, waeval x (invDeriv p m f) * waeval y (monomial m (1 : R)) := by
  intro _wa
  rw [← aeval_coadd, aeval_eq_eval₂Hom, ← eval₂Hom_sumAlgEquiv]
  simp only [waeval_monomial, map_one, one_mul]
  exact eval₂_eq ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem waeval_add_of_subset (x y : σ → W p s A) (f : WP σ s R)
    {t : Finset (σ × Fin s →₀ ℕ)} (h : invSupport p f ⊆ t) :
    let _wa := @W.ringData.{a}
    waeval (x + y) f =
      ∑ m ∈ t, waeval x (invDeriv p m f) * waeval y (monomial m (1 : R)) := by
  intro _wa
  rw [waeval_add]
  refine Finset.sum_subset h fun m _ hm => ?_
  simp only [mem_invSupport_iff, not_not] at hm
  rw [hm, map_zero, zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem waeval_invDeriv_self (x : σ → W p s R) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    waeval x (invDeriv p m f) = coeff m (shift x f) := by
  let _ws := @W.ringData.{max u v}
  classical
  have h (g : WP σ s R) :
      waeval (fun i => W.map (C (σ := σ × Fin s)) (x i)) g = C (waeval x g) :=
    (algHom_waeval (Algebra.ofId ..) x g).symm
  rw [shift, show (fun i => W.map C (x i) + wx i) = (fun i => W.map C (x i)) + wx
    from funext fun i => by rw [Pi.add_apply]]
  rw [waeval_add_of_subset _ _ _ (Finset.subset_insert m _), coeff_sum_apply]
  simp [h, waeval_wx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem waeval_invDeriv (x : σ → W p s A) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    let _wt := @W.ringData.{max a v}
    waeval x (invDeriv p m f) =
      coeff m (waeval (fun i => W.map C (x i) + wx i) f) := by
  intro _wt
  have h := waeval_invDeriv_self x m (map (algebraMap R A) f)
  rwa [← map_invDeriv, waeval, aeval_map_algebraMap, shift,
    waeval, aeval_map_algebraMap] at h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem algHom_invDeriv (p : ℕ) [Fact p.Prime] (g : WP σ s R →ₐ[R] A)
    (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    let _wt := @W.ringData.{max a v}
    g (invDeriv p m f) =
      coeff m (waeval (p := p) (fun i => W.map C (W.map g (wx i)) + wx i) f) := by
  intro _wt
  rw [algHom_eq_waeval p, waeval_invDeriv]
end Evaluation
variable (p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem constantCoeff_invDeriv (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    constantCoeff (invDeriv p m f) = coeff m f := by
  let _wr := @W.ringData.{u}
  simpa [waeval_zero, shift_zero] using waeval_invDeriv_self (p := p) 0 m f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invDeriv_zero (f : WP σ s R) : invDeriv p 0 f = f := by
  ext i
  exact (coeff_invDeriv_comm p i 0 f).trans (constantCoeff_invDeriv p i f)
variable {p} in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shift_invDeriv (z : σ → W p s R) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    shift z (invDeriv p m f) = invDeriv p m (shift z f) := by
  let _ws := @W.ringData.{max u v}
  rw [← waeval_wx (p := p) (invDeriv _ _ (shift z f)), waeval_invDeriv, waeval_shift,
    algHom_invDeriv]
  simp only [map_shift_wx, map_add, add_assoc]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invDeriv_comm (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    invDeriv p m (invDeriv p n f) = invDeriv p n (invDeriv p m f) := by
  let A := WP σ s R
  have h : waeval (wx (R := R) (p := p)) (invDeriv p m (invDeriv p n (map (algebraMap R A) f))) =
      waeval (wx (R := R) (p := p)) (invDeriv p n (invDeriv p m (map (algebraMap R A) f))) := by
    rw [waeval_invDeriv_self, waeval_invDeriv_self, shift_invDeriv, shift_invDeriv,
      coeff_invDeriv_comm]
  simpa only [← map_invDeriv, waeval, aeval_map_algebraMap, slot_wx, Prod.mk.eta,
    aeval_X_left_apply] using h
end OAI.NumberTheory.ABC.Witt
end
end
end Source058
section Source066
section
noncomputable section
namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt MvPolynomial Port322.MvPolynomial
universe v z u a
variable {I : Type z} {J : Type v} [Fintype J] {K : Type u} [CommRing K] {p s : ℕ} [Fact p.Prime]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def encode (A : I → J → ℤ) : (J → K) →+ (I → K) where
  toFun x i := ∑ j, (A i j : K) * x j
  map_zero' := funext fun _ => by simp
  map_add' _ _ := funext fun _ => by simp [mul_add, Finset.sum_add_distrib]
variable (A : I → J → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma encode_apply (x : J → K) (i : I) : encode A x i = ∑ j, (A i j : K) * x j := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_encode {L : Type a} [CommRing L] (g : K →+* L) (x : J → K) (i : I) :
    g (encode A x i) = encode A (fun j => g (x j)) i := by simp [encode_apply]
variable (p) in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pull :
    WP I s K →ₐ[K] WP J s K :=
  let _ws := @W.ringData.{max u v}
  waeval (encode A (wx (p := p)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma waeval_pull {L : Type a} [CommRing L] [Algebra K L]
    (x : J → W p s L) (f : WP I s K) :
    let _wa := @W.ringData.{a}
    waeval x (pull p A f) = waeval (encode A x) f := by
  intro _wa
  let _ws := @W.ringData.{max u v}
  rw [pull, algHom_waeval]
  exact waeval_congr (fun _ => by simp [map_encode, map_waeval_wx]) f
variable (p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma constantCoeff_pull (f : WP I s K) :
    constantCoeff (pull p A f) = constantCoeff f := by
  let _wr := @W.ringData.{u}
  simpa [waeval_zero] using waeval_pull A (0 : J → W p s K) f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma invDeriv_pull (m : J × Fin s →₀ ℕ) (f : WP I s K) :
    invDeriv p m (pull p A f) =
      pull p A (∑ n ∈ invSupport p f, monomial n ((pull p A (invDeriv p n f)).coeff m)) := by
  let _ws := @W.ringData.{max u v}
  let x : J → W p s (WP J s (WP J s K)) := wx
  let y : J → W p s (WP J s (WP J s K)) := fun i => W.map C (wx i)
  have ex (g : WP J s K) : waeval x g = map C g := by
    rw [waeval, ← aeval_map_algebraMap (WP J s K)]
    exact waeval_wx (p := p) _
  have ey (g : WP J s K) : waeval y g = C g :=
    (algHom_eq_waeval p (IsScalarTower.toAlgHom K _ _) g).symm
  have e0 : invDeriv p m (pull p A f) = (waeval (y + x) (pull p A f)).coeff m := by
    rw [← waeval_wx (p := p) (invDeriv p m _), waeval_invDeriv]
    rfl
  rw [e0, add_comm y x, waeval_pull, map_add, waeval_add, coeff_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← waeval_pull, ← waeval_pull, ex, ey, mul_comm, coeff_C_mul, coeff_map]
  rw [mul_comm, C_mul', ← map_smul, smul_monomial, smul_eq_mul, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma homog_encode (i : I) :
    let _ws := @W.ringData.{max u v}
    WHomog (wt p) 1 (encode A (wx (p := p) (s := s) (R := K)) i) := by
  intro _ws
  let _wr := @W.ringData.{u}
  rw [encode_apply]
  refine WHomog.sum fun j _ => ?_
  simpa using WHomog.mul
    (WHomog.map_C (x := (A i j : W p s K))) (WHomog.wx (i := j))
variable {p}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pull_homog {d : ℝ} {f : WP I s K}
    (hf : Homog (wt p) d f) :
    Homog (wt p) d (pull p A f) := by
  let _ws := @W.ringData.{max u v}
  unfold pull
  exact hf.waeval_wt (homog_encode p A)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pull_deg {d : ℝ} {f : WP I s K}
    (hf : Deg (wt p) d f) :
    Deg (wt p) d (pull p A f) := by
  let _ws := @W.ringData.{max u v}
  unfold pull
  exact hf.waeval_wt (fun i => (homog_encode p A i).deg)
end OAI.NumberTheory.ABC.Polar
end
end
end Source066
section Source070
section
noncomputable section
variable {σ τ υ R S : Type*}
namespace OAI.NumberTheory.ABC.Witt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weight_sumElim {M : Type*} [AddCommMonoid M]
    (w : σ → M) (v : τ → M) (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    Finsupp.weight (Sum.elim w v) (m.sumElim n) = Finsupp.weight w m + Finsupp.weight v n := by
  rw [Finsupp.weight_apply, Finsupp.sum_sumElim]
  rfl
open MvPolynomial Port322.MvPolynomial
variable [CommSemiring R] [CommSemiring S]
variable (m : σ →₀ ℕ) (n : τ →₀ ℕ) (f g : MvPolynomial (σ ⊕ τ) R)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeffL_apply : coeffL m f = (sumAlgEquiv R σ τ f).coeff m := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeffL_ne_zero : coeffL m f ≠ 0 ↔ m ∈ (sumAlgEquiv R σ τ f).support := by
  rw [coeffL_apply, mem_support_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_coeffL :
    (coeffL m f).coeff n = f.coeff (m.sumElim n) :=
  coeff_coeff_sumAlgEquiv m n f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_support_coeffL :
    n ∈ (coeffL m f).support ↔ m.sumElim n ∈ f.support :=
  mem_support_coeff_sumAlgEquiv m n f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeffL_mul [DecidableEq σ] :
    coeffL m (f * g) =
      ∑ k ∈ Finset.HasAntidiagonal.antidiagonal m, coeffL k.1 f * coeffL k.2 g := by
  simp only [coeffL_apply, map_mul, coeff_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeffL_map (φ : R →+* S) :
    coeffL m (map φ f) = map φ (coeffL m f) := by
  simp only [coeffL_apply, sumAlgEquiv_map, coeff_map]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeffL_rename_inl (p : MvPolynomial σ R) :
    coeffL m (rename Sum.inl p) = (C (p.coeff m) : MvPolynomial τ R) := by
  rw [coeffL_apply, sumAlgEquiv_rename_inl, coeff_map]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeffL_rename_inr [DecidableEq σ] (p : MvPolynomial τ R) :
    coeffL m (rename Sum.inr p) = if m = 0 then p else 0 := by
  rw [coeffL_apply, sumAlgEquiv_rename_inr, coeff_C]
  simp only [@eq_comm _ 0 m]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeffL_rename_inr_mul (p : MvPolynomial τ R) :
    coeffL m (rename Sum.inr p * f) = p * coeffL m f := by
  rw [coeffL_apply, map_mul, sumAlgEquiv_rename_inr, coeff_C_mul]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem as_sum_coeffL :
    f = ∑ m ∈ (sumAlgEquiv R σ τ f).support,
      rename Sum.inr (coeffL m f) * rename Sum.inl (monomial m (1 : R)) := by
  apply (sumAlgEquiv R σ τ).injective
  simp only [map_sum, map_mul, sumAlgEquiv_rename_inr, sumAlgEquiv_rename_inl, map_monomial,
    map_one, C_mul_monomial, mul_one]
  exact as_sum _
variable {m n f g}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ext_coeffL (h : ∀ m, coeffL m f = coeffL m g) : f = g :=
  (sumAlgEquiv R σ τ).injective (MvPolynomial.ext _ _ h)
variable {w : σ → ℝ} {v : τ → ℝ} {d : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.coeffL (hf : Deg (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Deg v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [le_sub_iff_add_le', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.of_coeffL (hf : ∀ m, Deg v (d - Finsupp.weight w m) (Witt.coeffL m f)) :
    Deg (Sum.elim w v) d f := by
  intro k
  induction k using Finsupp.induction_sumElim with
  | sumElim m n =>
    dsimp only
    rw [weight_sumElim, ← le_sub_iff_add_le', ← mem_support_coeffL]
    exact hf m n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.coeffL (hf : Low (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Low v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [sub_le_iff_le_add', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.of_coeffL (hf : ∀ m, Low v (d - Finsupp.weight w m) (Witt.coeffL m f)) :
    Low (Sum.elim w v) d f := by
  intro k
  induction k using Finsupp.induction_sumElim with
  | sumElim m n =>
    dsimp only
    rw [weight_sumElim, ← sub_le_iff_le_add', ← mem_support_coeffL]
    exact hf m n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.coeffL (hf : High (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    High v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [sub_lt_iff_lt_add', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.of_coeffL (hf : ∀ m, High v (d - Finsupp.weight w m) (Witt.coeffL m f)) :
    High (Sum.elim w v) d f := by
  intro k
  induction k using Finsupp.induction_sumElim with
  | sumElim m n =>
    dsimp only
    rw [weight_sumElim, ← sub_lt_iff_lt_add', ← mem_support_coeffL]
    exact hf m n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.coeffL (hf : Homog (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Homog v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [eq_sub_iff_add_eq', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.of_coeffL (hf : ∀ m, Homog v (d - Finsupp.weight w m) (Witt.coeffL m f)) :
    Homog (Sum.elim w v) d f := by
  intro k
  induction k using Finsupp.induction_sumElim with
  | sumElim m n =>
    dsimp only
    rw [weight_sumElim, ← eq_sub_iff_add_eq', ← mem_support_coeffL]
    exact hf m n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hom_coeffL_coeff {F G : Type*}
    [FunLike F (MvPolynomial τ R) S] [RingHomClass F (MvPolynomial τ R) S]
    [FunLike G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial σ S)]
    [RingHomClass G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial σ S)]
    {φ : F} {ψ : G}
    (hc : ∀ r, ψ (C r) = C (φ (C r)))
    (hl : ∀ i, ψ (X (Sum.inl i)) = X i)
    (hr : ∀ i, ψ (X (Sum.inr i)) = C (φ (X i))) :
    φ (coeffL m f) = (ψ f).coeff m := by
  suffices ψ f = map (φ : MvPolynomial τ R →+* S) (sumAlgEquiv R σ τ f) by
    rw [this, coeff_map]; rfl
  induction f using MvPolynomial.induction_on with
  | C r => rw [hc]; simp
  | add _ _ ih jh => rw [map_add, map_add, map_add, ih, jh]
  | mul_X _ i ih =>
    rw [map_mul, map_mul, map_mul, ih]
    cases i with
    | inl => rw [hl, sumAlgEquiv_X_inl, map_X]
    | inr => rw [hr, sumAlgEquiv_X_inr, map_C]; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hom_coeffL {F G : Type*}
    [FunLike F (MvPolynomial τ R) (MvPolynomial υ S)]
    [RingHomClass F (MvPolynomial τ R) (MvPolynomial υ S)]
    [FunLike G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial (σ ⊕ υ) S)]
    [RingHomClass G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial (σ ⊕ υ) S)]
    {φ : F} {ψ : G}
    (hc : ∀ r, ψ (C r) = rename Sum.inr (φ (C r)))
    (hl : ∀ i, ψ (X (Sum.inl i)) = X (Sum.inl i))
    (hr : ∀ i, ψ (X (Sum.inr i)) = rename Sum.inr (φ (X i))) :
    φ (coeffL m f) = coeffL m (ψ f) := by
  refine hom_coeffL_coeff
    (ψ := (sumAlgEquiv S σ υ).toRingEquiv.toRingHom.comp
      (ψ : MvPolynomial (σ ⊕ τ) R →+* MvPolynomial (σ ⊕ υ) S)) ?_ ?_ ?_
  · intro r; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hc, sumAlgEquiv_rename_inr]
  · intro i; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hl, sumAlgEquiv_X_inl]
  · intro i; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hr, sumAlgEquiv_rename_inr]
variable [Algebra R S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem algHom_coeffL (g : MvPolynomial τ R →ₐ[R] S)
    (m : σ →₀ ℕ) (f : MvPolynomial (σ ⊕ τ) R) :
    g (coeffL m f) = (aeval (Sum.elim X (fun i => C (g (X i)))) f).coeff m := by
  apply hom_coeffL_coeff
  · intro r
    have hc : g (C r) = algebraMap R S r := g.commutes r
    rw [aeval_C, Erdos322Aux.rootAlias04, hc]
  · intro; rw [aeval_X]; rfl
  · intro; rw [aeval_X]; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem aeval_coeffL_coeff (x : τ → S)
    (m : σ →₀ ℕ) (f : MvPolynomial (σ ⊕ τ) R) :
    aeval x (coeffL m f) = (aeval (Sum.elim X (fun i => C (x i))) f).coeff m := by
  rw [algHom_coeffL]
  simp only [aeval_X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem aeval_coeffL (x : τ → MvPolynomial υ S)
    (m : σ →₀ ℕ) (f : MvPolynomial (σ ⊕ τ) R) :
    aeval x (coeffL m f) =
      coeffL m (aeval (Sum.elim (X ∘ Sum.inl) (fun i => rename Sum.inr (x i))) f) := by
  apply hom_coeffL
  · intro r
    rw [aeval_C, aeval_C, Erdos322Aux.rootAlias04, Erdos322Aux.rootAlias04, rename_C]
  · intro; rw [aeval_X]; rfl
  · intro; rw [aeval_X, aeval_X]; rfl
end OAI.NumberTheory.ABC.Witt
end
end
end Source070
section Source071
section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial Port322.MvPolynomial
universe v u
variable {σ : Type v} {R : Type u} [CommRing R] {p s : ℕ} [Fact p.Prime]
variable {f g : WP σ s R} {d : ℝ}
omit [Fact p.Prime] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem scaledWt_one : scaledWt (σ := σ) (s := s) p 1 = wt p := by
  funext i; simp [scaledWt]
section
variable {v : σ → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem coadd_aux (i : σ) :
    let _ws := @W.ringData.{max u v}
    WHomog (Sum.elim (scaledWt p v) (scaledWt p v)) (v i)
      (W.map (rename Sum.inr) (wx (p := p) (s := s) (R := R) i) +
        W.map (rename Sum.inl) (wx i)) := by
  intro _ws
  apply WHomog.add <;> intro j <;> rw [W.slot_map, slot_wx, rename_X] <;> exact Homog.X rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.coadd_scaled (hf : Deg (scaledWt p v) d f) :
    Deg (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) := by
  let _ws := @W.ringData.{max u v}
  unfold coadd
  exact hf.waeval_scaled fun i => (coadd_aux i).deg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.coadd_scaled (hf : Low (scaledWt p v) d f) :
    Low (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) := by
  let _ws := @W.ringData.{max u v}
  unfold coadd
  exact hf.waeval_scaled fun i => (coadd_aux i).low
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.coadd_scaled (hf : High (scaledWt p v) d f) :
    High (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) := by
  let _ws := @W.ringData.{max u v}
  unfold coadd
  exact hf.waeval_scaled fun i => (coadd_aux i).low
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.coadd_scaled (hf : Homog (scaledWt p v) d f) :
    Homog (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) := by
  let _ws := @W.ringData.{max u v}
  unfold coadd
  exact hf.waeval_scaled fun i => coadd_aux i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Deg.invDeriv_scaled (hf : Deg (scaledWt p v) d f) (m : σ × Fin s →₀ ℕ) :
    Deg (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Low.invDeriv_scaled (hf : Low (scaledWt p v) d f) (m : σ × Fin s →₀ ℕ) :
    Low (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem High.invDeriv_scaled (hf : High (scaledWt p v) d f) (m : σ × Fin s →₀ ℕ) :
    High (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Homog.invDeriv_scaled (hf : Homog (scaledWt p v) d f) (m : σ × Fin s →₀ ℕ) :
    Homog (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
protected theorem Deg.invDeriv (hf : Deg (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    Deg (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one] at hf ⊢
  exact hf.invDeriv_scaled m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
protected theorem Low.invDeriv (hf : Low (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    Low (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one] at hf ⊢
  exact hf.invDeriv_scaled m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
protected theorem High.invDeriv (hf : High (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    High (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one] at hf ⊢
  exact hf.invDeriv_scaled m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
protected theorem Homog.invDeriv (hf : Homog (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    Homog (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one] at hf ⊢
  exact hf.invDeriv_scaled m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
protected theorem Jet.invDeriv {z : σ → W p s R} (h : Jet z d f g)
    (m : σ × Fin s →₀ ℕ) :
    Jet z (d - Finsupp.weight (wt p) m) (invDeriv p m f) (invDeriv p m g) := by
  rw [Jet, ← map_sub, shift_invDeriv]
  exact High.invDeriv h m
end OAI.NumberTheory.ABC.Witt
end
end Source071
section Source072
section
namespace OAI.RingTheory
open Polynomial
variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S] {f g : R[X]} {h : S[X]}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def IsAdditivePolynomial (p : ℕ) (f : R[X]) : Prop :=
  ∀ i, f.coeff i ≠ 0 → ∃ n : ℕ, i = p ^ n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.zero : IsAdditivePolynomial p (0 : R[X]) := by
  simp [IsAdditivePolynomial]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.coeff_eq_zero (hf : IsAdditivePolynomial p f) {i : ℕ}
    (hi : ¬ ∃ n : ℕ, i = p ^ n) : f.coeff i = 0 :=
  not_ne_iff.mp (mt (hf i) hi)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.of_support_subset (hf : IsAdditivePolynomial p f)
    (hs : h.support ⊆ f.support) : IsAdditivePolynomial p h :=
  fun _ hi => hf _ (Polynomial.mem_support_iff.mp (hs (Polynomial.mem_support_iff.mpr hi)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.map (hf : IsAdditivePolynomial p f) (φ : R →+* S) :
    IsAdditivePolynomial p (f.map φ) :=
  hf.of_support_subset (support_map_subset ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.add (hf : IsAdditivePolynomial p f) (hg : IsAdditivePolynomial p g) :
    IsAdditivePolynomial p (f + g) := by
  intro i hi
  by_contra h
  exact hi (by rw [coeff_add, hf.coeff_eq_zero h, hg.coeff_eq_zero h, add_zero])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.neg (hf : IsAdditivePolynomial p f) : IsAdditivePolynomial p (-f) :=
  hf.of_support_subset (by simp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.sub (hf : IsAdditivePolynomial p f) (hg : IsAdditivePolynomial p g) :
    IsAdditivePolynomial p (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.C_mul (hf : IsAdditivePolynomial p f) (a : R) :
    IsAdditivePolynomial p (Polynomial.C a * f) := by
  intro i hi
  exact hf _ fun h => hi (by rw [Polynomial.coeff_C_mul, h, mul_zero])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.sum {ι : Type*} {s : Finset ι} {f : ι → R[X]}
    (hf : ∀ i ∈ s, IsAdditivePolynomial p (f i)) :
    IsAdditivePolynomial p (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => IsAdditivePolynomial.add) .zero hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.X_pow (p n : ℕ) : IsAdditivePolynomial p ((Polynomial.X : R[X]) ^ p ^ n) := by
  intro i hi
  rw [Polynomial.coeff_X_pow] at hi
  exact ⟨n, by_contra fun h => hi (ite_eq_right h)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.X : IsAdditivePolynomial p (Polynomial.X : R[X]) := by
  simpa using IsAdditivePolynomial.X_pow (R := R) p 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.natDegree (hf : IsAdditivePolynomial p f) (hf0 : f ≠ 0) :
    ∃ n : ℕ, f.natDegree = p ^ n :=
  hf _ (leadingCoeff_ne_zero.mpr hf0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.coeff_zero [NeZero p] (hf : IsAdditivePolynomial p f) :
    f.coeff 0 = 0 :=
  hf.coeff_eq_zero (by rintro ⟨_, h⟩; exact pow_ne_zero _ (NeZero.ne p) h.symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.eval_zero [NeZero p] (hf : IsAdditivePolynomial p f) : f.eval 0 = 0 :=
  (coeff_zero_eq_eval_zero f).symm.trans hf.coeff_zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.induction {P : R[X] → Prop} (hf : IsAdditivePolynomial p f)
    (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (monomial : ∀ a (n : ℕ), P (Polynomial.C a * Polynomial.X ^ p ^ n)) : P f := by
  rw [f.as_sum_support_C_mul_X_pow]
  refine Finset.sum_induction _ _ add zero fun i hi => ?_
  obtain ⟨_, rfl⟩ := hf i (Polynomial.mem_support_iff.mp hi)
  exact monomial ..
variable [Fact p.Prime]
section
variable [CharP R p]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.pow (hf : IsAdditivePolynomial p f) (n : ℕ) :
    IsAdditivePolynomial p (f ^ p ^ n) := by
  refine hf.induction (P := fun q => IsAdditivePolynomial p (q ^ p ^ n)) ?_ ?_ ?_
  · rw [zero_pow (pow_ne_zero _ (NeZero.ne p))]
    exact .zero
  · intro _ _ hi hj
    rw [add_pow_char_pow]
    exact hi.add hj
  · intro a i
    rw [mul_pow, ← pow_mul, ← pow_add, ← map_pow]
    exact (IsAdditivePolynomial.X_pow _ _).C_mul _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.comp (hf : IsAdditivePolynomial p f) (hg : IsAdditivePolynomial p g) :
    IsAdditivePolynomial p (f.comp g) := by
  refine hf.induction (P := fun q => IsAdditivePolynomial p (q.comp g)) ?_ ?_ ?_
  · rw [zero_comp]
    exact .zero
  · intro _ _ hi hj
    rw [add_comp]
    exact hi.add hj
  · intro a i
    rw [mul_comp, C_comp, X_pow_comp]
    exact (hg.pow i).C_mul _
omit [Fact p.Prime] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.derivative (hf : IsAdditivePolynomial p f) :
    derivative f = Polynomial.C (f.coeff 1) := by
  ext i
  rw [coeff_derivative, Polynomial.coeff_C]
  cases i with
  | zero => simp
  | succ i =>
    rw [ite_eq_right (Nat.succ_ne_zero i)]
    by_cases hi : f.coeff (i + 1 + 1) = 0
    · rw [hi, zero_mul]
    obtain ⟨n, hn⟩ := hf _ hi
    rw [← Nat.cast_add_one, hn, (CharP.cast_eq_zero_iff R p _).mpr ?_, mul_zero]
    exact dvd_pow_self p (by rintro rfl; rw [pow_zero] at hn; omega)
omit [Fact p.Prime] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.coeff_one_comp (hf : IsAdditivePolynomial p f) (g : R[X]) :
    (f.comp g).coeff 1 = f.coeff 1 * g.coeff 1 := by
  have h := congrArg (fun f : R[X] => f.coeff 0) (derivative_comp f g)
  rw [mul_comm]
  simpa only [coeff_derivative, hf.derivative, C_comp, coeff_mul_C, Nat.cast_zero,
    zero_add, mul_one] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.eval_add (hf : IsAdditivePolynomial p f) (x y : R) :
    f.eval (x + y) = f.eval x + f.eval y := by
  refine hf.induction (P := fun q => q.eval (x + y) = q.eval x + q.eval y) ?_ ?_ ?_
  · simp
  · intro _ _ hi hj
    rw [Polynomial.eval_add, hi, hj, add_add_add_comm, Polynomial.eval_add, Polynomial.eval_add]
  · intro a i
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, add_pow_char_pow, mul_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.eval_neg (hf : IsAdditivePolynomial p f) (x : R) :
    f.eval (-x) = -f.eval x :=
  eq_neg_of_add_eq_zero_left (by rw [← hf.eval_add, neg_add_cancel, hf.eval_zero])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.eval_sub (hf : IsAdditivePolynomial p f) (x y : R) :
    f.eval (x - y) = f.eval x - f.eval y :=
  eq_sub_of_add_eq (by rw [← hf.eval_add, sub_add_cancel])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.eval_sum (hf : IsAdditivePolynomial p f) {ι : Type*} (s : Finset ι) (x : ι → R) :
    f.eval (∑ i ∈ s, x i) = ∑ i ∈ s, f.eval (x i) :=
  map_sum (⟨⟨fun x => f.eval x, hf.eval_zero⟩, hf.eval_add⟩ : R →+ R) x s
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.eval₂_add [CharP S p] (hf : IsAdditivePolynomial p f)
    (φ : R →+* S) (x y : S) :
    f.eval₂ φ (x + y) = f.eval₂ φ x + f.eval₂ φ y := by
  simpa only [Polynomial.eval_map] using (hf.map φ).eval_add x y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.aeval_add [Algebra R S] [CharP S p]
    (hf : IsAdditivePolynomial p f) (x y : S) :
    aeval (x + y) f = aeval x f + aeval y f :=
  hf.eval₂_add _ x y
variable [CharP R p] [IsDomain R] [Infinite R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.of_eval_add
    (h : ∀ x y : R, f.eval (x + y) = f.eval x + f.eval y) :
    IsAdditivePolynomial p f := by
  have ht (x : R) : taylor x f = f + Polynomial.C (f.eval x) := by
    apply Polynomial.funext
    intro y
    rw [taylor_apply, eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_C, h]
  have hd (i : ℕ) (hi : i ≠ 0) : hasseDeriv i f = Polynomial.C (f.coeff i) := by
    apply Polynomial.funext
    intro x
    rw [← taylor_coeff, ht, Polynomial.eval_C, coeff_add, Polynomial.coeff_C, ite_eq_right hi, add_zero]
  intro n hn
  have hpos : n ≠ 0 := by
    rintro rfl
    exact hn ((coeff_zero_eq_eval_zero _).trans (by simpa using (h 0 0).symm))
  refine ⟨_, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat
    (Nat.pos_of_ne_zero hpos) ?_⟩
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hcoeff := hasseDeriv_coeff i f (n - i)
  rw [hd i (by omega), Polynomial.coeff_C, ite_eq_right (by omega),
      Nat.sub_add_cancel (by omega)] at hcoeff
  exact Nat.modEq_zero_iff_dvd.mpr ((CharP.cast_eq_zero_iff R p _).mp
    ((mul_eq_zero.mp hcoeff.symm).resolve_right hn))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isAdditivePolynomial_iff :
    IsAdditivePolynomial p f ↔ ∀ x y : R, f.eval (x + y) = f.eval x + f.eval y :=
  ⟨IsAdditivePolynomial.eval_add, IsAdditivePolynomial.of_eval_add⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.aeval_zero {p : ℕ} [NeZero p] {R S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] {f : R[X]} (hf : IsAdditivePolynomial p f) :
    aeval (0 : S) f = 0 := by
  simpa [Polynomial.aeval_def,Polynomial.eval_map] using (hf.map (algebraMap R S)).eval_zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAdditivePolynomial.natDegree_pos {p : ℕ} [Fact p.Prime] {R : Type*}
    [CommRing R] {f : Polynomial R} (hf : IsAdditivePolynomial p f) (hne : f ≠ 0) :
    0 < f.natDegree := by
  obtain ⟨n,hn⟩ := hf.natDegree hne
  rw [hn]
  exact pow_pos (Fact.out : p.Prime).pos _
end OAI.RingTheory
end
end Source072
section Source073
namespace OAI.NumberTheory.ABC.Polar
open MvPolynomial OAI.RingTheory
variable {K σ : Type*} [Field K] [Infinite K] [Finite σ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma single_of_eval_add (p : ℕ) [Fact p.Prime] [CharP K p]
    {base : Set σ} {f : MvPolynomial σ K}
    (h : ∀ x y z : σ → K, (∀ i ∈ base, z i = x i + y i) → eval z f = eval x f + eval y f)
    {m : σ →₀ ℕ} (hm : m ∈ f.support) :
    ∃ i ∈ base, ∃ e : ℕ, m = Finsupp.single i (p ^ e) := by
  classical
  let := Fintype.ofFinite σ
  let F : (σ → K) →+ K := .mk' (fun x => eval x f) fun x y => h _ _ _ (fun _ _ => rfl)
  let g (i : σ) : Polynomial K := aeval (Pi.single i Polynomial.X) f
  have axis i t : Polynomial.aeval t (g i) = F (Pi.single i t) := by
    unfold g; rw [← AlgHom.comp_apply, comp_aeval, aeval_eq_eval]
    refine congrArg (fun x => eval x f) (Erdos322Aux.rootAlias32 fun j => ?_)
    by_cases hj : j = i <;> simp [hj]
  have add (i) : IsAdditivePolynomial p (g i) := by
    refine .of_eval_add fun x y => ?_
    change Polynomial.aeval (x + y) (g i) = Polynomial.aeval x (g i) + Polynomial.aeval y (g i)
    rw [axis, axis, axis, Pi.single_add, map_add]
  have repr : f = ∑ i ∈ base.toFinset, Polynomial.aeval (X i) (g i) := by
    apply MvPolynomial.funext
    intro x
    simp_rw [map_sum, ← aeval_eq_eval x, ← Polynomial.aeval_algHom_apply, aeval_X, axis]
    rw [← map_sum, ← add_zero (F _), ← map_zero F]
    exact h _ _ _ fun i hi => by simp [Pi.single_apply, hi]
  rw [repr, mem_support_iff, coeff_sum] at hm
  obtain ⟨i, hi, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Polynomial.aeval_eq_sum_range, coeff_sum] at hm
  obtain ⟨n, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [coeff_smul, smul_eq_mul, coeff_X_pow] at hm
  obtain ⟨e, rfl⟩ := add i n (left_ne_zero_of_mul hm)
  exact ⟨i, Set.mem_toFinset.mp hi, e, by symm; simpa using right_ne_zero_of_mul hm⟩
end OAI.NumberTheory.ABC.Polar
end Source073
section Source074
section
noncomputable section
namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt MvPolynomial Port322.MvPolynomial
variable {I : Type} {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]
variable (p) in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tests (i : I × Fin s) : I × Fin s →₀ ℕ :=
  Finsupp.single (i.1, 0) (p ^ i.2.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tests_ne_zero (i : I × Fin s) : tests p i ≠ 0 := by
  simp [tests, (Fact.out (p := p.Prime)).ne_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma additive_monomials [Finite I] [CharP K p] (f : WP I s K)
    (h : let _wn := @W.ringData.{0}
         ∀ x y : I → W p s (AlgebraicClosure K),
      waeval (x + y) f = waeval x f + waeval y f)
    {m : I × Fin s →₀ ℕ} (hm : m ∈ f.support) :
    ∃ i : I, ∃ e : ℕ, m = Finsupp.single (i, 0) (p ^ e) := by
  let _wn := @W.ringData.{0}
  let L := AlgebraicClosure K
  let F : (I → W p s L) →+ L := AddMonoidHom.mk' (fun x => waeval x f) h
  have hF (x y : I → W p s L) (hx : ∀ i, W.base (x i) = W.base (y i)) : F x = F y := by
    have hex (i) : (p : W p s L) ∣ (x - y) i :=
      (W.p_dvd_iff _).mpr (by simp [hx])
    choose z hz using hex
    have : x - y = p • z := funext fun i => by rw [hz, Pi.smul_apply, nsmul_eq_mul]
    rw [← sub_eq_zero, ← map_sub, this, map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  let g := map (algebraMap K L) f
  let pack (x : I × Fin s → L) (i : I) : W p s L := W.mk fun j => x (i, j)
  have he x : eval x g = F (pack x) := by unfold g; rw [eval_map]; rfl
  have h' (x y z : I × Fin s → L) (hz : ∀ i ∈ {i | i.2 = 0}, z i = x i + y i) :
      eval z g = eval x g + eval y g := by
    rw [he, he, he, ← map_add]
    exact hF _ _ fun i => by rw [Pi.add_apply, map_add]; exact hz (i, 0) rfl
  have hm' : m ∈ g.support := by
    rw [mem_support_iff, coeff_map]
    exact (map_ne_zero _).mpr (mem_support_iff.mp hm)
  obtain ⟨⟨i, j⟩, hj, e, he⟩ := single_of_eval_add p h' hm'
  exact ⟨i, e, (show j = 0 from hj) ▸ he⟩
omit [NeZero s] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma additive_of_invDeriv_constant (f : WP I s K)
    (h : ∀ m ≠ 0, invDeriv p m f = C (f.coeff m))
    {L : Type} [Field L] [Algebra K L] (x y : I → W p s L) :
    let _wn := @W.ringData.{0}
    let g := f - C (constantCoeff f)
    waeval (x + y) g = waeval x g + waeval y g := by
  intro _wn
  suffices waeval (x + y) f - waeval (x + 0) f =
      waeval (0 + y) f - waeval (0 + 0 : I → W p s L) f by
    rw [add_zero, zero_add, zero_add, waeval_zero] at this
    simp only [map_sub, waeval_C]
    rw [sub_eq_iff_eq_add.mp this, add_comm]
    abel
  simp only [waeval_add, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m = 0
  · subst m
    simp [invDeriv_zero]
  · rw [h m hm, waeval_C, waeval_C]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma exists_wlower :
    ∃ a : Action (I × Fin s) K, ∀ i, a (X i) = invDeriv p (tests p i) := by
  refine Action.exists_of_commute _ fun i j => LinearMap.ext fun f => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, invDeriv_comm]
variable (p) in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def wlower : Action (I × Fin s) K := (exists_wlower (p := p)).choose
variable (p) in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma wlower_X (i : I × Fin s) :
    wlower (K := K) p (X i) = invDeriv p (tests p i) :=
  (exists_wlower (p := p)).choose_spec i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma shift_wlower (z : I → W p s K) (u f : WP I s K) :
    shift z (wlower p u f) = wlower p u (shift z f) := by
  apply Action.commutes_with _ (shift z).toLinearMap _ u f
  intro i g; rw [wlower_X]; exact shift_invDeriv ..
variable (p) in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma invDeriv_wlower (m : I × Fin s →₀ ℕ) (u f : WP I s K) :
    invDeriv p m (wlower p u f) = wlower p u (invDeriv p m f) := by
  apply Action.commutes_with
  intro i g; rw [wlower_X]; exact invDeriv_comm ..
variable (p) in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coeff_wlower (m : I × Fin s →₀ ℕ) (u f : WP I s K) :
    (wlower p u f).coeff m = (wlower p).pair u (invDeriv p m f) := by
  change coeff m (wlower p u f) = _
  rw [← constantCoeff_invDeriv p, invDeriv_wlower, Action.pair_apply]
variable (p)
omit [NeZero s] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma slot_weight_ge_one {m : I × Fin s →₀ ℕ} (hm : m ≠ 0) :
    1 ≤ Finsupp.weight (wt p) m := by
  refine le_trans (b := Finsupp.weight (1 : I × Fin s → ℝ) m) ?_
    (Witt.weight_mono (one_le_wt p) m)
  rw [Witt.weight_one]
  have : 1 ≤ m.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff _).mp hm)
  exact_mod_cast this
omit [Fact p.Prime] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma wt_tests (i : I × Fin s) : Finsupp.weight (wt p) (tests p i) = wt p i := by
  simp [tests, wt, Finsupp.weight_single]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma wlower_scaled (v : I → ℝ) :
    (wlower (s := s) (K := K) p).Lowers (scaledWt p v) := by
  intro i g d hg
  rw [wlower_X]
  simpa [tests, Finsupp.weight_single, scaledWt, wt, mul_comm] using
    Homog.invDeriv_scaled hg (tests p i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma wlower_lowers :
    (wlower (I := I) (s := s) (K := K) p).Lowers (wt p) := by
  have e : scaledWt p (1 : I → ℝ) (s := s) = wt p := funext fun i => one_mul _
  rw [← e]
  exact wlower_scaled p 1
variable [CharP K p]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma wlower_kernel [Finite I] {d : ℝ} (hd : d < (p : ℝ) ^ s)
    (g : WP I s K) (hg : Deg (wt p) d g)
    (h : ∀ i, wlower p (X i) g = 0) :
    g = C (constantCoeff g) := by
  let _wn := @W.ringData.{0}
  classical
  induction d using weight_induction generalizing g with
  | neg e he =>
    rw [((Low.any (wt_nonneg p)).high he).eq_zero hg]
    simp
  | step e _ ih =>
    have hi (m : I × Fin s →₀ ℕ) (hm : m ≠ 0) : invDeriv p m g = C (g.coeff m) := by
      change invDeriv p m g = C (coeff m g)
      rw [← constantCoeff_invDeriv p]
      refine ih (e - Finsupp.weight (wt p) m) (sub_le_sub_left (slot_weight_ge_one p hm) e)
        ((sub_le_self e (Witt.weight_nonneg (wt_nonneg p) m)).trans_lt hd) _
        (Deg.invDeriv hg m) (fun i => ?_)
      rw [← invDeriv_wlower, h i, map_zero]
    ext m
    by_cases hm : m = 0
    · simp [hm, ← constantCoeff_eq]
    rw [coeff_C, ite_eq_right (Ne.symm hm)]
    by_contra h0
    have hm' : m ∈ (g - C (constantCoeff g)).support := by
      simpa [mem_support_iff, coeff_C, Ne.symm hm] using h0
    obtain ⟨i, n, rfl⟩ := additive_monomials (p := p) _ (additive_of_invDeriv_constant g hi) hm'
    have hn : n < s := (pow_lt_pow_iff_right₀ (show 1 < (p : ℝ) from by
      exact_mod_cast (Fact.out (p := p.Prime)).one_lt)).mp (by
        simpa [wt, Finsupp.weight_single] using (hg _ (mem_support_iff.mpr h0)).trans_lt hd)
    apply h0
    change coeff (tests p (i, ⟨n, hn⟩)) g = _
    rw [← constantCoeff_invDeriv p, ← wlower_X, h, map_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma wlower_perfect [Finite I] {d : ℝ} (hd : d < (p : ℝ) ^ s) :
    PerfectOn (wlower (I := I) (s := s) (K := K) p).pair (through K (wt p) d) :=
  (wlower_lowers p).perfect (one_le_wt p) fun g hg h0 h => by
    rw [wlower_kernel p hd g hg h, h0, map_zero]
end OAI.NumberTheory.ABC.Polar
end
end
end Source074
section Source075
section
noncomputable section
namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt MvPolynomial Port322.MvPolynomial
variable {I J : Type} {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]
variable (p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def additive (i : I × Fin s) : WP I s K :=
  X (i.1, 0) ^ (p ^ i.2.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tests_injective : Function.Injective (tests (I := I) (s := s) p) := by
  intro i j h
  have hw : wt p i = wt p j := by rw [← wt_tests, ← wt_tests, h]
  have e : i.2.val = j.2.val := (pow_right_strictMono₀ (show 1 < (p : ℝ) from by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt)).injective hw
  refine Prod.ext (by_contradiction fun he => ?_) (Fin.ext e)
  have := DFunLike.congr_fun h (i.1, 0)
  simp [tests, ne_comm.mp he, (Fact.out (p := p.Prime)).ne_zero] at this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coeff_tests_additive (i j : I × Fin s) [Decidable (i = j)] :
    (additive (K := K) p i).coeff (tests p j) = if i = j then 1 else 0 := by
  classical
  rw [additive, coeff_X_pow]
  exact if_congr ((tests_injective p).eq_iff) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pair_unit (u : WP I s K) : (wlower p).pair u 1 = constantCoeff u := by
  classical
  induction u using MvPolynomial.induction_on with
  | C r => rw [Action.pair_apply, Action.C_apply, ← C_mul', mul_one]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | mul_X u i _ =>
    have : wlower p (X i) (1 : WP I s K) = 0 := by
      rw [wlower_X, ← C_1, invDeriv_C, ite_eq_right (Ne.symm (tests_ne_zero i))]
    rw [Action.pair_mul, this]
    simp
variable [CharP K p]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma wlower_X_additive (i j : I × Fin s) [Decidable (i = j)] :
    wlower p (X j) (additive (K := K) p i) = if i = j then 1 else 0 := by
  let _wn := @W.ringData.{0}
  classical
  rw [wlower_X, ← waeval_wx (p := p) (invDeriv p _ _), waeval_invDeriv, additive]
  rw [map_pow, waeval_X, ← W.base_apply, map_add, W.base_map, base_wx, base_wx,
      (add_pow_char_pow), ← C_pow, coeff_add_apply, coeff_C_apply,
      ite_eq_right (Ne.symm (tests_ne_zero j)), zero_add,
      MvPolynomial.coeff, coeff_X_pow]
  exact if_congr ((tests_injective p).eq_iff) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pair_additive (u : WP I s K) (i : I × Fin s) :
    (wlower p).pair u (additive p i) = u.coeff (Finsupp.single i 1) := by
  classical
  induction u using MvPolynomial.induction_on with
  | C r =>
    rw [Action.pair_apply, Action.C_apply, ← C_mul']
    simp [additive, (Fact.out (p := p.Prime)).ne_zero]
    simp [eq_comm]
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | mul_X u j _ =>
    rw [Action.pair_mul, wlower_X_additive, coeff_mul_X']
    by_cases h : i = j
    · subst j; simp [pair_unit, ← constantCoeff_eq]
    · simp [h, Ne.symm h]
variable [Fintype I] [Fintype J]
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pull_additive (A : I → J → ℤ) (i : I × Fin s) :
    pull p A (additive (K := K) p i) =
      ∑ j, C (A i.1 j : K) * additive p (j, i.2) := by
  let _wn := @W.ringData.{0}
  rw [additive, pull, map_pow, waeval_X, ← W.base_apply, map_encode, encode_apply, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, base_wx, map_intCast, ← iterateFrobenius_def, map_intCast]
  rfl
variable (A : I → J → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def image (j : J × Fin s) : WP I s K :=
  have h : wt p j < (p : ℝ) ^ s := pow_lt_pow_right₀ (by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt) j.2.isLt
  (wlower_perfect p h).flip.response ((lcoeff K (tests p j)).comp (pull p A).toLinearMap)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pair_image (j : J × Fin s) (f : WP I s K) :
    (wlower p).pair (image p A j) f = (pull p A f).coeff (tests p j) := by
  refine (wlower_lowers p).graded.flip.apply_response_all _ _ (fun m hm => ?_) f
  change (pull p A _).coeff _ = 0
  exact (pull_homog A (Homog.monomial rfl)).coeff_eq_zero (by rw [wt_tests]; exact hm.ne)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma image_homog (j : J × Fin s) :
    Homog (wt p) (wt p j) (image (K := K) p A j) := by
  have h : wt p j < (p : ℝ) ^ s := pow_lt_pow_right₀ (by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt) j.2.isLt
  intro m hm
  obtain ⟨n, -, e, hn⟩ :=
    (wlower_lowers p).graded.flip.detect_support (wlower_perfect p h).flip
      ((wlower_perfect p h).flip.mem_response _) hm
  change (wlower p).pair (image (K := K) p A j) (monomial n 1) ≠ 0 at hn
  rw [pair_image] at hn
  rw [← e, ← wt_tests]
  exact (pull_homog A (Homog.monomial rfl) _ (mem_support_iff.mpr hn)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma image_coeff (i : I) (j : J) (h : Fin s) :
    (image p A (j, h)).coeff (Finsupp.single (i, h) 1) = (A i j : K) := by
  classical
  rw [← pair_additive p, pair_image, pull_additive, coeff_sum]
  simp only [coeff_C_mul, coeff_tests_additive]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma chain_image (j : J × Fin s) (f : WP I s K) :
    pull p A (wlower p (image p A j) f) = wlower p (X j) (pull p A f) := by
  classical
  rw [wlower_X, invDeriv_pull]
  apply congrArg
  ext m
  change (wlower p (image p A j) f).coeff m = coeff m _
  rw [coeff_wlower, pair_image, coeff_sum_apply]
  simp only [coeff_monomial_apply, Finset.sum_ite_eq', mem_invSupport_iff]
  split <;> rename_i hm
  · rfl
  simp [not_not.mp hm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma chain_poly (u : WP J s K) (f : WP I s K) :
    pull p A (wlower p (aeval (image p A) u) f) = wlower p u (pull p A f) := by
  refine intertwine ((wlower p).comp (aeval (image p A))) (wlower p)
    (pull p A).toLinearMap ?_ u f
  intro i g
  rw [AlgHom.comp_apply, aeval_X]
  exact chain_image ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pair_pull (u : WP J s K) (f : WP I s K) :
    (wlower p).pair u (pull p A f) = (wlower p).pair (aeval (image p A) u) f := by
  rw [Action.pair_apply, ← chain_poly, constantCoeff_pull, Action.pair_apply]
end OAI.NumberTheory.ABC.Polar
end
end
end Source075
end Port322
namespace Port322
section Source217
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open Filter
open scoped Classical
namespace Cap
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tp_zero_sum {X G : Type} [AddCommGroup G] [Fintype G]
    {L : Layout Plane X} {a b c : Plane} {f g h : X → G}
    (ha : L.At a f) (hb : L.At b g) (hc : L.At c h) :
    TP L (fun x => if f x + g x + h x = 0 then 1 else 0) (perim3 a b c * bits G) := by
  let M := Layout.triple a b c G
  have sub : M.supp ⊆ ({a, b, c} : Set Plane) :=
    (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_prod _ _).trans (Set.union_subset
        ((Layout.supp_atom _ _).trans (by simp))
        ((Layout.supp_atom _ _).trans (by simp)))))
  let t (ψ : AddChar G ℂ) (x : G × G × G) := ψ (x.1 + x.2.1 + x.2.2)
  have ht (ψ) : TP M (t ψ) 0 := by
    have h₁ : M.At a (fun x => ψ x.1) := fun _ _ r => congrArg ψ (r.1 rfl)
    have h₂ : M.At b (fun x => ψ x.2.1) := fun _ _ r => congrArg ψ (r.2.1 rfl)
    have h₃ : M.At c (fun x => ψ x.2.2) := fun _ _ r => congrArg ψ (r.2.2 rfl)
    exact (((h₁.pure.mul h₂.pure).mul h₃.pure).congr (fun x => by
      simp only [t, AddChar.map_add_eq_mul])).tp
  have wt := (TP.sum ((Tensor.width_triangle a b c).subset sub) ht).smul (Fintype.card G : ℂ)⁻¹
  rw [zero_add, show bits (AddChar G ℂ) = bits G by rw [bits_eq, bits_eq, AddChar.card_eq]] at wt
  have hl : L.Local M (fun x => (f x, g x, h x)) :=
    ha.local_atom.prod (hb.local_atom.prod hc.local_atom)
  refine (wt.pull hl).congr (fun x => ?_)
  simp [t, AddChar.sum_apply_eq_ite]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Mask (a b c : Plane) (I : Type) (p : ℝ) where
  test : I → I → I → I → I → Prop
  diag (h u v g) : test h u h v g ↔ g = h ∧ u = v
  tp {X : Type} {L : Layout Plane X} {h₁ u h₂ v g : X → I}
      (hh₁ : L.At a h₁) (hu : L.At a u)
      (hh₂ : L.At b h₂) (hv : L.At b v)
      (hg : L.At c g) :
    TP L (fun x => if test (h₁ x) (u x) (h₂ x) (v x) (g x) then 1 else 0) p
namespace Code
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Vec (k m : ℕ) := Fin k → Fin m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Group' (k m : ℕ) :=
  (Fin k → ZMod (4 * m)) × ZMod (k * m ^ 2 + 1)
variable {k m : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def entry (x : Vec k m) (i : Fin k) : ℤ := x i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bounds (x : Vec k m) (i : Fin k) :
    0 ≤ entry x i ∧ entry x i < m := by
  unfold entry
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def left (h u : Vec k m) : Group' k m :=
  (fun i => ↑(-entry h i - entry u i),
    ↑(∑ i, (-(entry h i) ^ 2 - 2 * entry h i * entry u i) : ℤ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def right (h v : Vec k m) : Group' k m :=
  (fun i => ↑(entry v i), ↑(∑ i, 2 * entry h i * entry v i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def top (g : Vec k m) : Group' k m :=
  (fun i => ↑(entry g i), ↑(∑ i, (entry g i) ^ 2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma diag (h u v g : Vec k m) :
    left h u + right h v + top g = 0 ↔ g = h ∧ u = v := by
  unfold left right top
  rw [Prod.ext_iff]
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    funext_iff, Pi.add_apply, Pi.zero_apply, ← Int.cast_add,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ← Finset.sum_add_distrib]
  constructor
  · rintro ⟨lin, quad⟩
    have e (i) : -entry h i - entry u i + entry v i + entry g i = 0 := by
      apply abs_eq_zero.mp
      refine Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) ?_ ((dvd_abs _ _).mpr (lin i))
      have := bounds h i
      have := bounds u i
      have := bounds v i
      have := bounds g i
      rw [abs_lt]
      omega
    have eq (i) : -(entry h i) ^ 2 - 2 * entry h i * entry u i +
        2 * entry h i * entry v i + (entry g i) ^ 2 = (entry g i - entry h i) ^ 2 := by
      linear_combination 2 * entry h i * e i
    simp only [eq] at quad
    have eq0 : ∑ i, (entry g i - entry h i) ^ 2 = 0 := by
      refine Int.eq_zero_of_dvd_of_nonneg_of_lt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) ?_ quad
      have b (i) : (entry g i - entry h i) ^ 2 ≤ (m:ℤ) ^ 2 := by
        rw [← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        have := bounds g i
        have := bounds h i
        rw [abs_le]
        omega
      refine (Finset.sum_le_sum (fun i _ => b i)).trans_lt ?_
      simp
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at eq0
    constructor <;> intro i
    all_goals
      have hg := eq0 _ (Finset.mem_univ i)
      rw [sq_eq_zero_iff] at hg
      have hl := e i
      unfold entry at hg hl
      omega
  · rintro ⟨h1, h2⟩
    rw [funext h1, funext h2]
    ring_nf
    simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_mask (a b c : Plane) [NeZero m] {I : Type} (e : I ↪ Vec k m)
    {p : ℝ} (hp : perim3 a b c * bits (Group' k m) ≤ p) :
    Nonempty (Mask a b c I p) := by
  refine ⟨{ test := fun h u h' v g => left (e h) (e u) + right (e h') (e v) + top (e g) = 0
            diag := fun h u v g => by simp [diag]
            tp := ?_ }⟩
  intro X L h u h' v g hh hu hh' hv hg
  have hl : L.At a (fun x => left (e (h x)) (e (u x))) :=
    fun x y r => by dsimp; rw [hh x y r, hu x y r]
  have hr : L.At b (fun x => right (e (h' x)) (e (v x))) :=
    fun x y r => by dsimp; rw [hh' x y r, hv x y r]
  exact (tp_zero_sum hl hr (hg.then_apply (fun z => top (e z)))).mono hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bits_group [NeZero m] : bits (Group' k m) ≤
    Real.logb 2 (4 ^ k * (k + 1 : ℝ)) + ((k:ℝ) + 2) * Real.logb 2 m := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hmp : (0:ℝ) < m := by positivity
  rw [bits_eq, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ZMod.card,
    ← show ↑(k + 2 : ℕ) = (k : ℝ) + 2 by simp, ← Real.logb_pow]
  push_cast
  rw [← Real.logb_mul (by positivity) (by positivity)]
  refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
  rw [pow_add, mul_pow]
  have h := one_le_pow₀ hm (n := 2)
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right h _) (by positivity)) ?_
  exact le_of_eq (by ring)
end Code
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_mask (a b c : Plane) (I : Type) [Finite I] [Nonempty I]
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Nonempty (Mask a b c (Fin n → I) ((perim3 a b c * bits I + ε) * n)) := by
  let := Fintype.ofFinite I
  let d := Fintype.card I
  have hd : 0 < d := Fintype.card_pos
  let w := perim3 a b c
  have hw : 0 ≤ w := by unfold w perim3; positivity
  have hb := bits_nonneg I
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * w * bits I / ε)
  have hkp : 0 < k := Nat.cast_pos (α := ℝ) |>.mp (lt_of_le_of_lt (by positivity) hk)
  let C := Real.logb 2 (4 ^ k * (k + 1 : ℝ))
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2 * w * (C + (k + 2:ℝ) * bits I)/ε))] with n hn
  let m := d ^ (n / k + 1)
  have : NeZero m := ⟨(pow_pos hd _).ne'⟩
  obtain ⟨e⟩ : Nonempty ((Fin n → I) ↪ Code.Vec k m) := by
    apply Function.Embedding.nonempty_of_card_le
    unfold Code.Vec
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    unfold m
    rw [← pow_mul, add_mul, one_mul]
    exact Nat.pow_le_pow_right hd (Nat.lt_div_mul_add hkp).le
  apply Code.exists_mask a b c e
  refine (mul_le_mul_of_nonneg_left Code.bits_group hw).trans ?_
  have hm : Real.logb 2 m = (↑(n / k : ℕ) + 1) * bits I := by
    unfold m d
    rw [Nat.cast_pow, Real.logb_pow, bits_eq, Nat.cast_add, Nat.cast_one]
  rw [hm]
  change w * (C + _) ≤ (w * bits I + ε) * n
  have hn' : ↑(n / k : ℕ) * (k:ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n k
  linarith only [(div_le_iff₀ he).mp hn,
    mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hk).le (Nat.cast_nonneg (n / k)),
    mul_le_mul_of_nonneg_right hn' he.le,
    mul_le_mul_of_nonneg_right hn' (mul_nonneg hw hb)]
end Cap
end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end Source217
section Source219
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open Filter
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Reso where
  X : Type
  [fin : Fintype X]
  [ne : Nonempty X]
  L : Layout Plane X
  T : X → ℂ
namespace Reso
variable {A B C : Reso} {p q b c : ℝ} {J : Type} [Fintype J] [DecidableEq J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mul (A B : Reso) : Reso where
  X := A.X × B.X
  fin := letI := @Reso.fin; inferInstance
  ne := letI := @Reso.ne; inferInstance
  L := A.L.prod B.L
  T := tmul A.T B.T
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pi (f : J → Reso) : Reso where
  X := ∀ i, (f i).X
  fin := letI := @Reso.fin; inferInstance
  ne := letI := @Reso.ne; inferInstance
  L := Layout.pi (fun i => (f i).L)
  T := tpi (fun i => (f i).T)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev pow (A : Reso) (n : ℕ) := pi fun _ : Fin n => A
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def price (v : Profile) (A : Reso) := v.ρ A.L A.T
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev ints := (Int.castRingHom ℂ).range
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Relay (A B : Reso) (p b : ℝ) where
  k : A.X × B.X → ℂ
  int (z) : k z ∈ ints
  budget : TP (A.L.prod B.L) k p
  amp (x) : letI := @Reso.fin; ∑ y, ‖k (x, y)‖ ≤ 2 ^ b
  send (y) : letI := @Reso.fin; ∑ x, A.T x * k (x, y) = B.T y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Gives (A B : Reso) (p b : ℝ) := Nonempty (Relay A B p b)
namespace Gives
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mono (h : A.Gives B p b) (hp : p ≤ q) (hb : b ≤ c) : A.Gives B q c :=
  ⟨⟨_, h.some.int, h.some.budget.mono hp, fun x => (h.some.amp x).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb), h.some.send⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma push (h : letI := @Reso.fin; Push A.L A.T B.L B.T) : A.Gives B 0 0 := by
  let _rf := @Reso.fin
  obtain ⟨f, hf, e⟩ := h.formula
  refine ⟨⟨_, ?_, (Layout.pure_eq (hf.comp (A.L.local_fst B.L)) (A.L.local_snd B.L)).tp,
    ?_, fun y => (e y).symm⟩⟩
  · intro z; split <;> simp
  · intro x; simp [apply_ite norm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma equiv (e : A.X ≃ B.X) (he : A.L.Local B.L e) (eq : ∀ x, A.T x = B.T (e x)) :
    A.Gives B 0 0 ∧ B.Gives A 0 0 :=
  let _rf := @Reso.fin
  ⟨push ⟨e, he, fun g => Fintype.sum_equiv e _ _ (fun x => by rw [eq])⟩,
   push ⟨e.symm, he.symm, fun g => Fintype.sum_equiv e.symm _ _ (fun y => by rw [eq (e.symm y), e.apply_symm_apply])⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma refl (A : Reso) : A.Gives A 0 0 := push ⟨id, A.L.local_id, fun _ => rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma price_le (h : A.Gives B p b) {v : Profile} (hv : v.Good) :
    B.price v ≤ A.price v * 2 ^ p := by
  let _rf := @Reso.fin
  let _rn := @Reso.ne
  obtain ⟨r⟩ := h
  unfold price
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hv.tp r.budget) (v.nonneg ..))
  rw [← v.mul]
  apply v.mono
  have hs : (B.L.prod A.L).Local (A.L.prod (A.L.prod B.L))
      (fun z => (z.2, z.2, z.1)) := fun _ _ _ e => ⟨e.2, e.2, e.1⟩
  simpa only [mul_one, tmul_apply, r.send] using Layout.res_pull_contract (tmul A.T r.k) hs
    ((B.L.prod A.L).pure_const 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_amp (r : Relay A B p b) (f : A.X → ℂ) :
    letI := @Reso.fin
    ∑ y, ‖∑ x, f x * r.k (x, y)‖ ≤ (∑ x, ‖f x‖) * 2 ^ b := by
  let _rf := @Reso.fin
  refine (Finset.sum_le_sum (fun _ _ => norm_sum_le ..)).trans ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum (fun x _ => ?_)
  simp only [norm_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (r.amp x) (norm_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma trans (h : A.Gives B p b) (g : B.Gives C q c) :
    A.Gives C (p + q) (b + c) := by
  let _rf := @Reso.fin
  obtain ⟨r⟩ := h
  obtain ⟨s⟩ := g
  refine ⟨⟨fun z => ∑ y, r.k (z.1, y) * s.k (y, z.2), fun z => sum_mem fun _ _ =>
    mul_mem (r.int _) (s.int _), ?_, fun x => ?_, fun z => ?_⟩⟩
  · have he : ((A.L.prod C.L).prod B.L).Local ((A.L.prod B.L).prod (B.L.prod C.L))
        (fun x => ((x.1.1, x.2), x.2, x.1.2)) :=
      fun _ _ _ e => ⟨⟨e.1.1, e.2⟩, e.2, e.1.2⟩
    exact ((r.budget.tmul s.budget).pull he).contract
  · rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact (sum_amp s (fun y => r.k (x, y))).trans
      (mul_le_mul_of_nonneg_right (r.amp x) (by positivity))
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, r.send, s.send]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pre (h : B.Gives C p b) (g : A.Gives B 0 0) : A.Gives C p b := by
  simpa using g.trans h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma post (h : A.Gives B p b) (g : B.Gives C 0 0) : A.Gives C p b := by
  simpa using h.trans g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mul {D : Reso} (h : A.Gives B p b) (g : C.Gives D q c) :
    (A.mul C).Gives (B.mul D) (p + q) (b + c) := by
  let _rf := @Reso.fin
  obtain ⟨r⟩ := h
  obtain ⟨s⟩ := g
  have he : ((A.L.prod C.L).prod (B.L.prod D.L)).Local ((A.L.prod B.L).prod (C.L.prod D.L))
      (fun x => ((x.1.1, x.2.1), x.1.2, x.2.2)) :=
    fun _ _ _ e => ⟨⟨e.1.1, e.2.1⟩, e.1.2, e.2.2⟩
  unfold Reso.mul
  refine ⟨⟨_, fun _ => mul_mem (r.int _) (s.int _), (r.budget.tmul s.budget).pull he,
    fun x => ?_, fun z => ?_⟩⟩
  · simp only [Fintype.sum_prod_type, norm_mul, ← Finset.mul_sum,
      ← Finset.sum_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (r.amp _) (s.amp _) (by positivity) (by positivity)
  · simp only [Fintype.sum_prod_type, tmul_apply, ← r.send, ← s.send]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma carry (h : A.Gives B p b) (C : Reso) : (A.mul C).Gives (B.mul C) p b := by
  simpa using h.mul (refl C)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pi {f g : J → Reso} {P S : J → ℝ}
    (h : ∀ i, (f i).Gives (g i) (P i) (S i)) :
    (Reso.pi f).Gives (Reso.pi g) (∑ i, P i) (∑ i, S i) := by
  let _rf := @Reso.fin
  let r i := (h i).some
  have he : ((Reso.pi f).L.prod (Reso.pi g).L).Local
      (Layout.pi (fun i => (f i).L.prod (g i).L)) (fun x i => (x.1 i, x.2 i)) :=
    fun _ _ _ e i => ⟨e.1 i, e.2 i⟩
  unfold Reso.pi at *
  refine ⟨⟨_, ?_, (TP.tpi (fun i => (r i).budget)).pull he, fun x => ?_, fun z => ?_⟩⟩
  · exact fun _ => prod_mem fun i _ => (r i).int _
  · simp only [tpi_apply, norm_prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
    rw [← Fintype.prod_sum (fun i y => ‖(r i).k (x i, y)‖)]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => (r i).amp _
  · simp only [tpi_apply, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i x => (f i).T x * (r i).k (x, z i))]
    exact Finset.prod_congr rfl fun i _ => (r i).send _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pow0 (h : A.Gives B 0 0) (n : ℕ) : (A.pow n).Gives (B.pow n) 0 0 := by
  simpa using pi (fun _ : Fin n => h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fold_mul (A B : Reso) (n : ℕ) :
    ((A.pow n).mul (B.pow n)).Gives ((A.mul B).pow n) 0 0 := by
  refine (equiv (A := (A.mul B).pow n) (B := (A.pow n).mul (B.pow n))
    (Equiv.arrowProdEquivProdArrow ..) (fun _ _ _ e => ⟨fun i => (e i).1, fun i => (e i).2⟩) ?_).2
  exact fun x => Finset.prod_mul_distrib (s := Finset.univ)
    (f := fun i => A.T (x i).1) (g := fun i => B.T (x i).2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fold_pi (f : J → Reso) (n : ℕ) :
    let A := (Reso.pi f).pow n
    let B := Reso.pi (fun i => (f i).pow n)
    A.Gives B 0 0 ∧ B.Gives A 0 0 :=
  equiv (Equiv.piComm _) (fun _ _ _ e i j => e j i) (fun x =>
    Finset.prod_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i => (f i).T (x j i)))
end Gives
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Done (A : Reso) (p : ℝ) : Prop :=
  IsTarget A.L A.T p ∧ ∀ v : Profile, v.Tight → A.price v = 2 ^ p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Ready (A : Reso) (p b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B q, Done B q ∧
    ∀ᶠ n : ℕ in atTop, (A.pow n).Gives (B.pow n) ((q - p + ε) * n) (b * n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma price_mul (A B : Reso) (v : Profile) : (A.mul B).price v = A.price v * B.price v :=
  let _rf := @Reso.fin
  let _rn := @Reso.ne
  v.mul A.L B.L A.T B.T
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma price_pow (A : Reso) (v : Profile) (n : ℕ) : (A.pow n).price v = A.price v ^ n :=
  let _rf := @Reso.fin
  let _rn := @Reso.ne
  v.pow A.L A.T n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Done.mul (h : A.Done p) (g : B.Done q) : (A.mul B).Done (p + q) :=
  ⟨h.1.prod g.1, fun v hv => by rw [price_mul, h.2 v hv, g.2 v hv,
    Real.rpow_add (by norm_num : (0:ℝ)<2)]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Done.pi {f : J → Reso} {P : J → ℝ} (h : ∀ i, (f i).Done (P i)) :
    (Reso.pi f).Done (∑ i, P i) := by
  let _rf := @Reso.fin
  let _rn := @Reso.ne
  refine ⟨IsTarget.pi (fun i => (h i).1), fun v hv => ?_⟩
  rw [Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  exact (v.prod (fun i => (f i).L) (fun i => (f i).T)).trans
    (Finset.prod_congr rfl (fun i _ => (h i).2 v hv))
namespace Ready
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mono (h : A.Ready p b) (hp : q ≤ p) (hb : b ≤ c) : A.Ready q c := by
  intro ε he
  obtain ⟨B, r, hr, g⟩ := h ε he
  exact ⟨B, r, hr, g.mono (fun _ hn => hn.mono (by gcongr) (by gcongr))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma closed (h : ∀ ε : ℝ, 0 < ε → A.Ready (p-ε) b) : A.Ready p b := by
  intro ε he
  obtain ⟨B, r, hr, g⟩ := h _ (half_pos he) _ (half_pos he)
  rw [show r - (p - ε/2) + ε/2 = r-p+ε by ring] at g
  exact ⟨B, r, hr, g⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma of_done (h : A.Gives B 0 0) (g : B.Done p) : A.Ready p 0 :=
  fun _ he => ⟨B, p, g, .of_forall fun n => (h.pow0 n).mono (by rw [sub_self]; positivity)
    (by simp)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma step {r : ℝ} (hc : C.Done r)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (A.pow n).Gives ((B.pow n).mul (C.pow n)) ((q-p + r+ε) * n) (b * n))
    (g : B.Ready q c) : A.Ready p (b + c) := by
  intro ε he
  obtain ⟨D, d, hd, gd⟩ := g _ (half_pos he)
  refine ⟨_, _, hd.mul hc, ?_⟩
  filter_upwards [h _ (half_pos he), gd] with n s f
  exact ((s.trans (f.carry _)).post (Gives.fold_mul D C n)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pi {f : J → Reso} {P S : J → ℝ}
    (h : ∀ i, (f i).Ready (P i) (S i)) :
    (Reso.pi f).Ready (∑ i, P i) (∑ i, S i) := by
  intro ε he
  let δ := ε / (Fintype.card J + 1)
  have hd : 0 < δ := by unfold δ; positivity
  choose g Q hg e using fun i => h i δ hd
  refine ⟨_, _, Done.pi hg, ?_⟩
  filter_upwards [eventually_all.mpr e] with n hn
  refine (((Gives.pi hn).pre (Gives.fold_pi f n).1).post (Gives.fold_pi g n).2).mono ?_
    (by rw [Finset.sum_mul])
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hm : δ * (Fintype.card J + 1) = ε := div_mul_cancel₀ _ (by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith only [hd, hm]) (Nat.cast_nonneg _)
end Ready
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma log_le {v : Profile} (hv : v.Good) {r x y : ℝ} {n : ℕ} (hn : 0 < n)
    (h : A.Gives B (r * n) b) (hx : A.price v = 2 ^ (x * n)) (hy : B.price v = 2 ^ (y * n)) :
    y ≤ x + r := by
  have ht := h.price_le hv
  rwa [hy, hx, ← Real.rpow_add (by norm_num : (0:ℝ)<2),
    Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2), ← add_mul,
    mul_le_mul_iff_left₀ (by positivity : (0:ℝ)<n)] at ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma price_pow_eq {v : Profile} (hp : A.price v = 2 ^ p) (n : ℕ) :
    (A.pow n).price v = 2 ^ (p * n) := by
  rw [price_pow, hp, Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Ready.lower (h : A.Ready p b) {v : Profile} (hv : v.Tight) (hq : A.price v = 2 ^ q) :
    p ≤ q := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨B, r, hr, g⟩ := h ε he
  obtain ⟨n, hn, f⟩ := ((eventually_gt_atTop 0).and g).exists
  have hb := log_le hv.good hn f (price_pow_eq hq n) (price_pow_eq (hr.2 _ hv) n)
  linarith only [hb]
end Reso
open Reso
namespace Cap
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def label (s : Finset Plane) (I : Type) [Fintype I] [Nonempty I] : Reso where
  X := s → I
  L := sh s I
  T := shared _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def edge (a b : Plane) (I : Type) [Fintype I] [Nonempty I] : Reso where
  X := I × I
  L := Layout.wire a b I
  T := wire I ℂ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma edge_done (a b : Plane) (I : Type) [Fintype I] [Nonempty I] :
    (edge a b I).Done (dist a b * bits I) :=
  ⟨.wire .., fun v hv => by rw [← hv]; exact v.wire_eq ..⟩
variable {s t : Finset Plane} {a b c : Plane} (I : Type) [Fintype I] [Nonempty I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma label_fold (s : Finset Plane) (n : ℕ) :
    let A := label s (Fin n → I)
    let B := (label s I).pow n
    A.Gives B 0 0 ∧ B.Gives A 0 0 := by
  refine Gives.equiv (Equiv.piComm _)
    (fun _ _ _ h i j t => congrFun (h j t) i) ?_
  intro x
  simp [label, pow, Reso.pi, tpi_apply, shared, Finset.prod_boole, funext_iff]
  exact if_congr ⟨fun h i a b c d => h a b c d i, fun h a b c d i => h i a b c d⟩ rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma edge_fold (a b : Plane) (n : ℕ) :
    (edge a b (Fin n → I)).Gives ((edge a b I).pow n) 0 0 := by
  refine (Gives.equiv (B := edge a b (Fin n → I)) (A := (edge a b I).pow n)
    (Equiv.arrowProdEquivProdArrow ..)
    (fun _ _ _ h => ⟨fun e => funext fun i => (h i).1 e, fun e => funext fun i => (h i).2 e⟩) ?_).2
  simp [edge, pow, Reso.pi, tpi_apply, wire, Finset.prod_boole, funext_iff]
  exact fun _ => if_congr Iff.rfl rfl rfl
variable {I}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma graft {A B : Reso} {p : ℝ} (d : B.X → A.X) (hd : B.L.Local A.L d)
    (g : B.X → I) (hin : ∀ y z, d y = d z → g y = g z → y = z) (m : B.X → Prop)
    (hm : TP B.L (fun y => if m y then 1 else 0) p)
    (h : ∀ y, A.T (d y) * (if m y then 1 else 0) = B.T y) : A.Gives B p (bits I) := by
  let _rf := @Reso.fin
  refine ⟨⟨fun z => (if d z.2 = z.1 then 1 else 0) * if m z.2 then 1 else 0, ?_, ?_, ?_, ?_⟩⟩
  · intro z; split <;> split <;> simp
  · rw [← zero_add p]
    exact (Layout.pure_eq (hd.comp (A.L.local_snd B.L)) (A.L.local_fst B.L)).tp.mul
      (hm.pull (A.L.local_snd B.L))
  · intro x
    simp only [apply_ite norm, norm_one, norm_zero, ite_mul, one_mul, zero_mul,
      rpow_bits]
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one, Nat.cast_le, ← Finset.card_univ]
    exact Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _)
      (fun y hy z hz => hin y z (((Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2).trans
        ((Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2).symm))
  · intro y
    simpa using h y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma insert_gives (ha : a ∈ s) (hb : b ∈ s) {p : ℝ}
    (m : Mask a b c I p) :
    (label s I).Gives ((label (insert c s) I).mul (edge a b I)) p (3 * bits I) := by
  let t := insert c s
  let j (x : s) : t := ⟨_, Finset.mem_insert_of_mem x.property⟩
  let ia : s := ⟨a, ha⟩
  let ib : s := ⟨b, hb⟩
  let ic : t := ⟨c, Finset.mem_insert_self ..⟩
  have sites (w : t) : w = ic ∨ ∃ x, w = j x :=
    (Finset.mem_insert.mp w.property).imp Subtype.ext (fun h => ⟨⟨_, h⟩, rfl⟩)
  rw [show 3 * bits I = bits (I × I × I) by rw [bits_prod, bits_prod]; ring]
  refine graft (fun z i => z.1 (j i)) (fun _ _ _ h i => h.1 (j i))
    (fun z => (z.1 ic, z.2)) ?_
    (fun z => m.test (z.1 (j ia)) z.2.1 (z.1 (j ib)) z.2.2 (z.1 ic))
    (m.tp (fun _ _ h => h.1 (j ia) rfl) (fun _ _ h => h.2.1 rfl)
      (fun _ _ h => h.1 (j ib) rfl) (fun _ _ h => h.2.2 rfl)
      (fun _ _ h => h.1 ic rfl)) ?_
  · intro y z hd hg
    refine Prod.ext (funext fun w => ?_) ((Prod.mk.inj hg).2)
    rcases sites w with rfl|⟨x, rfl⟩
    · exact (Prod.mk.inj hg).1
    · exact congrFun hd x
  rintro ⟨y, u, v⟩
  simp only [label, Reso.mul, edge, shared, tmul_apply, wire, ite_mul, one_mul, zero_mul, ← ite_and]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨hy, hm⟩
    rw [hy ib ia, m.diag] at hm
    have e (w) : y w = y (j ia) := by
      rcases sites w with rfl|⟨x, rfl⟩
      · exact hm.1
      · exact hy x ia
    exact ⟨fun x z => (e x).trans (e z).symm, hm.2⟩
  · rintro ⟨hy, h⟩
    refine ⟨fun _ _ => hy _ _, ?_⟩
    rw [hy (j ib) (j ia), m.diag]
    exact ⟨hy _ _, h⟩
variable (I)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Step.relay (h : Step s t a b c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((label s I).pow n).Gives (((label t I).pow n).mul ((edge a b I).pow n))
        ((perim3 a b c * bits I + ε) * n) (3 * bits I * n) := by
  filter_upwards [eventually_mask a b c I he] with n hm
  have drop : (label (insert c s) (Fin n → I)).Gives (label t (Fin n → I)) 0 0 :=
    Gives.push (Push.sh_drop h.sub h.ne)
  have post := ((label_fold I t n).1.pre drop).mul (edge_fold I a b n)
  rw [add_zero] at post
  have g := ((insert_gives h.left h.right hm.some).pre (label_fold I s n).2).post post
  exact g.mono le_rfl (by simp [bits_fun]; exact le_of_eq (by ring))
variable {k : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Chain.ready (h : Chain s t k) {δ r : ℝ}
    (g : (label t I).Ready (width t * bits I - δ) r) :
    (label s I).Ready (width s * bits I - δ) (3 * bits I * k + r) := by
  induction h with
  | refl =>
    have := bits_nonneg I
    exact g.mono le_rfl (le_add_of_nonneg_left (by positivity))
  | @cons s t u a b c n step _ ih =>
    rw [Nat.cast_add, Nat.cast_one, show 3 * bits I * (n + 1) + r =
      3 * bits I + (3 * bits I * n + r) by ring]
    refine Ready.step (edge_done a b I) ?_ (ih g)
    intro ε he
    rw [show (width t * bits I - δ) - (width s * bits I - δ) + dist a b * bits I =
      perim3 a b c * bits I by linear_combination bits I * step.exact_gain]
    exact step.relay I he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ready (hs : s.Nonempty) :
    (label s I).Ready (width s * bits I) (10 * bits (s → I)) := by
  refine Ready.closed (fun δ hd => ?_)
  have hb := bits_nonneg I
  let ε := δ / (1 + bits I)
  have he : 0 < ε := by unfold ε; positivity
  have hm : ε * (1 + bits I) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨z, hz, hw⟩ := far hs he
  let t := insert z s
  let u := insert (-z) t
  have c1 : Chain s t s.card := chain hs (fun x hx => (hz x hx).le)
  have c2 : Chain t u t.card := by
    refine chain (Finset.insert_nonempty ..) ?_
    simp [t]
    exact fun x hx => (hz x hx).le
  have drop : (label u I).Gives (edge (-z) z I) 0 0 :=
    Gives.push (Push.sh_wire (by simp [u]) (by simp [u, t]))
  have last : (label u I).Ready (width u * bits I - δ) 0 :=
    (Ready.of_done drop (edge_done ..)).mono (by
      change width u ≤ _ at hw
      linarith only [he, hm, mul_le_mul_of_nonneg_right hw hb]) le_rfl
  refine (c1.ready I (c2.ready I last)).mono le_rfl ?_
  have ht : (t.card : ℝ) ≤ s.card + 1 := by exact_mod_cast Finset.card_insert_le ..
  have hs1 : (1:ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  simp [bits_fun]
  linarith only [mul_le_mul_of_nonneg_right ht hb, mul_le_mul_of_nonneg_right hs1 hb, hb]
variable {v : Profile}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bool_price (v : Profile) (s : Finset Plane) :
    (label s Bool).price v = 2 ^ v.overhead s :=
  (v.rpow_log _ (Profile.shared_ne _ _)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Step.upper (h : Step s t a b c) (hv : v.Tight) :
    v.overhead t - width t ≤ v.overhead s - width s := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨n, hn, f⟩ := ((eventually_gt_atTop 0).and (h.relay Bool he)).exists
  rw [bits_bool, mul_one] at f
  have e : (edge a b Bool).price v = 2 ^ dist a b := by
    rw [(edge_done a b Bool).2 v hv, bits_bool, mul_one]
  have hb := log_le hv.good hn f (y := v.overhead t + dist a b)
    (price_pow_eq (bool_price ..) _) (by
      rw [price_mul, price_pow_eq (bool_price ..), price_pow_eq e, add_mul,
        Real.rpow_add (by norm_num : (0:ℝ)<2)])
  linarith only [hb, h.exact_gain]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Chain.upper (h : Chain s t k) (hv : v.Tight) :
    v.overhead t - width t ≤ v.overhead s - width s := by
  induction h with
  | refl => exact le_rfl
  | cons step _ ih => exact ih.trans (step.upper hv)
end Cap
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Profile.Tight.overhead {v : Profile} (hv : v.Tight) (s : Finset Plane) :
    v.overhead s = width s := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [v.overhead_subsingleton (by simp)]
    simp [width]
  have lo := (Cap.ready Bool hs).lower hv (Cap.bool_price v s)
  rw [bits_bool, mul_one] at lo
  refine le_antisymm ?_ lo
  clear lo
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨z, hz, hm⟩ := Finset.exists_max_image s norm hs
    rw [← Finset.insert_erase hz]
    rcases (s.erase z).eq_empty_or_nonempty with he|hne
    · have eq : width {z} = 0 := by simpa using Cap.width_pair z z
      rw [he, v.overhead_subsingleton (by simp)]
      simp [eq]
    have hu := (Cap.chain hne (fun x hx => hm x (Finset.mem_of_mem_erase hx))).upper hv
    exact sub_nonpos.mp (hu.trans (sub_nonpos.mpr (ih _ (Finset.erase_ssubset hz) hne)))
namespace Label
variable (l : Label)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cost_eq : l.cost = width l.S * bits (Fin l.size) := by simp [cost, bits_eq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev resource := letI := @Label.sizeNe; Cap.label l.S (Fin l.size)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coeff (x : l.Index) : l.resource.T x = ↑(l.tensor x) := by
  change shared _ _ ℂ x = ↑(shared _ _ ℤ x)
  unfold shared
  split <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma price {v : Profile} (hv : v.Tight) : l.resource.price v = 2 ^ l.cost := by
  let _sz := @Label.sizeNe
  rw [l.cost_eq, ← hv.overhead]
  exact v.sh_eq_exp ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ready : l.resource.Ready l.cost (10 * bits l.Index) := by
  let _sz := @Label.sizeNe
  rw [l.cost_eq]
  exact Cap.ready _ l.nonempty
end Label
namespace Target
variable (t : Target)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def val : t.Index → ℂ := fun x => ↑(t.Y x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def resource : Reso where
  X := t.Index
  ne := letI := @Label.sizeNe; inferInstance
  L := t.layout
  T := t.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma resource_eq : t.resource = Reso.pi (fun i => (t.label i).resource) := by
  have eq : t.val = tpi (fun i => (t.label i).resource.T) := by
    funext x
    erw [val, Y, tpi_apply, Int.cast_prod, tpi_apply]
    exact Finset.prod_congr rfl fun i _ => ((t.label i).coeff (x i)).symm
  unfold resource
  rw [eq]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ready : t.resource.Ready t.cost (10 * bits t.Index) := by
  let _sz := @Label.sizeNe
  rw [resource_eq, bits_pi, Finset.mul_sum]
  exact Ready.pi (fun i => (t.label i).ready)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma supp : t.layout.supp ⊆ t.support :=
  (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
    (sh_supp ..).trans (fun _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem price {v : Profile} (hv : v.Tight) :
    v.ρ t.layout t.val = 2 ^ t.cost := by
  let _rf := @Reso.fin
  let _rn := @Reso.ne
  change t.resource.price v = _
  rw [resource_eq, cost, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  exact (v.prod (fun i => (t.label i).resource.L) (fun i => (t.label i).resource.T)).trans
    (Finset.prod_congr rfl (fun i _ => (t.label i).price hv))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cost_nn {v : Profile} (hv : v.Tight) : 0 ≤ t.cost := by
  refine Finset.sum_nonneg (fun i _ => ?_)
  rw [Label.cost_eq, ← hv.overhead]
  exact mul_nonneg (v.overhead_nn _) (bits_nonneg _)
end Target
namespace Profile
variable (v : Profile) {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X}
  {s : Finset Plane} {T U : X → ℂ} {p q : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bound_add (hL : L.supp ⊆ s) (ht : v.ρ L T ≤ 2 ^ p) (hu : v.ρ L U ≤ 2 ^ p) :
    v.ρ L (T + U) ≤ 2 ^ (p + v.overhead s) := by
  simpa [Fintype.sum_bool, bits_bool] using v.bound_sum hL (T := fun i => cond i T U)
    (fun | true => ht | false => hu)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bound_any (hL : L.supp ⊆ s) (T : X → ℂ) :
    v.ρ L T ≤ 2 ^ (v.overhead s * bits X) := by
  let := Fintype.ofFinite X
  let d (x y : X) := (if x = y then 1 else 0) * T x
  have eq : T = ∑ x, d x := by funext; simp [d]
  rw [eq, ← zero_add (v.overhead s * bits X)]
  refine v.bound_sum hL (fun x => ?_)
  rw [Real.rpow_zero]
  exact v.le_one ((Layout.pure_eq (L.local_const _ x) L.local_id).mul (L.pure_const _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ftp_add (hw : width s ≤ 3) (hL : L.supp ⊆ s) (ht : FTP L T p) (hu : FTP L U q) :
    FTP L (T + U) (max p q + 3) := by
  refine ftp_iff.mpr fun w h => (w.bound_add hL
    (ht.mono (le_max_left p q) h.test) (hu.mono (le_max_right p q) h.test)).trans ?_
  rw [h.overhead]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
end Profile
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Target.ftp_any (t : Target) (hw : width t.support ≤ 3) {B : ℝ}
    (hB : bits t.Index ≤ B) (T : t.Index → ℂ) :
    FTP t.layout T (t.cost + 3 * B) := by
  let _sz := @Label.sizeNe
  refine Profile.ftp_iff.mpr fun v h => (v.bound_any t.supp T).trans ?_
  rw [h.overhead]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (le_add_of_nonneg_of_le (t.cost_nn h) (mul_le_mul hw hB (bits_nonneg _) (by norm_num)))
end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end Source219
section Source220
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable {S K A X : Type} [Field K] [Field A] {W : Finset S → ℝ}
    {v : AbsoluteValue A ℝ} {w : AbsoluteValue K ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Price.restrict (P : Price W v) (i : K →+* A)
    (h : ∀ x, v (i x) = w x) : Price W w where
  width_nonneg := P.width_nonneg
  width_singleton := P.width_singleton
  val L T := P.val L (i ∘ T)
  ultra x y := by
    simp only [← h, map_add]
    exact P.ultra _ _
  val_eq_bot := by simp [P.val_eq_bot, funext_iff]
  val_tmul L M T U := by
    rw [show i ∘ tmul T U = tmul (i ∘ T) (i ∘ U) from funext fun _ => map_mul i _ _,
      P.val_tmul]
  val_smul L c T := by
    rw [show i ∘ (c • T) = i c • (i ∘ T) from funext fun _ => map_mul i _ _,
      P.val_smul, h]
  mono_kernel hf hi hTU :=
    P.mono_kernel (hf.hom i) (fun a => (h _).le.trans (hi a)) (by simp [hTU])
  direct := by
    intro X I _ _ s L T hs hL hT
    rw [show i ∘ (∑ j, T j) = ∑ j, i ∘ T j from funext (by simp)]
    apply P.direct hs hL
    intro a ha j k x y e hx hy
    exact hT a ha j k x y e (by simpa using hx) (by simpa using hy)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ColdPrice.restrict (P : ColdPrice A) (i : K →+* A) : ColdPrice K where
  toPrice := P.toPrice.restrict i (by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · rw [trivAV_eq_one ((map_ne_zero_iff i i.injective).mpr hx), trivAV_eq_one hx])
  hom L T _ ha := P.hom L (i ∘ T) ha
variable [Finite X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Price.restrict_val (P : Price W v) (i : K →+* A) (h : ∀ x, v (i x) = w x)
    (L : Layout S X) (T) :
    (P.restrict i h).val L T = P.val L (i ∘ T) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Price.restrict_real (P : Price W v) (i : K →+* A) (h : ∀ x, v (i x) = w x)
    (L : Layout S X) (T) :
    (P.restrict i h).real L T = P.real L (i ∘ T) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ColdPrice.restrict_val (P : ColdPrice A) (i : K →+* A)
    (L : Layout Plane X) (T) :
    (P.restrict i).val L T = P.val L (i ∘ T) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ColdPrice.restrict_real (P : ColdPrice A) (i : K →+* A)
    (L : Layout Plane X) (T) :
    (P.restrict i).real L T = P.real L (i ∘ T) := rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end Source220
end Port322
namespace Port322
section Source177
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
open OAI.NumberTheory.Transcendence Tensor
variable {K : Type} [Field K] [NumberField K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ArchOnly (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
      ¬ ∀ n : ℕ, ∃ E Z, tpow T n = E + Z ∧
        (∀ w, archEu w E ≤ Real.exp (-n)) ∧
        H.val (L.pow n) Z ≤ ↑((n : ℝ) * (H.real L T - 1))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end
end Source177
section Source178
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence Tensor
open NumberField
variable {K X Y I : Type} [Field K]
section
variable (v : InfinitePlace K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma archEu_nonneg (T : X → K) : 0 ≤ archEu v T := Real.sqrt_nonneg _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma archEu_zero : archEu v (0 : X → K) = 0 := by simp [archEu]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma archEu_neg (T : X → K) : archEu v (-T) = archEu v T := by
  simp [archEu, InfinitePlace.coe_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma archEu_unit [Unique X] : archEu v (1 : X → K) = 1 := by
  simp [archEu, finsum_eq_sum_of_fintype]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma archEu_mk [Fintype X] (σ : K →+* ℂ) (T : X → K) :
    archEu (.mk σ) T = ‖WithLp.toLp 2 (σ ∘ T)‖ := by
  rw [archEu, finsum_eq_sum_of_fintype, EuclideanSpace.norm_eq]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma archEu_pos [Finite X] {T : X → K} (h : T ≠ 0) : 0 < archEu v T := by
  let := Fintype.ofFinite X
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  rw [archEu, finsum_eq_sum_of_fintype, Real.sqrt_pos]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨x, Finset.mem_univ _, pow_pos (InfinitePlace.pos_iff.mpr hx) _⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma archEu_sum_le [Finite X] (s : Finset I) (T : I → X → K) :
    archEu v (∑ i ∈ s, T i) ≤ ∑ i ∈ s, archEu v (T i) := by
  let := Fintype.ofFinite X
  have eq : v.embedding ∘ (∑ i ∈ s, T i) = ∑ i ∈ s, (v.embedding ∘ T i) := by
    funext x
    simp [Finset.sum_apply]
  rw [← v.mk_embedding]
  simp_rw [archEu_mk, eq, WithLp.toLp_sum]
  exact norm_sum_le _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma archEu_smul [Finite X] (c : K) (T : X → K) :
    archEu v (c • T) = v c * archEu v T := by
  let := Fintype.ofFinite X
  simp only [archEu, finsum_eq_sum_of_fintype, Pi.smul_apply, smul_eq_mul, map_mul, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq]
  exact v.val.nonneg _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma archEu_tmul [Finite X] [Finite Y] (T : X → K) (U : Y → K) :
    archEu v (tmul T U) = archEu v T * archEu v U := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [archEu, finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    tmul, map_mul, mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, Real.sqrt_mul (by positivity)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma archEu_tpi [Fintype I] {A : I → Type} [∀ i, Finite (A i)] (T : ∀ i, A i → K) :
    archEu v (tpi T) = ∏ i, archEu v (T i) := by
  classical
  let := fun i => Fintype.ofFinite (A i)
  simp only [archEu, finsum_eq_sum_of_fintype, tpi, map_prod]
  rw [← Real.sqrt_prod _ (fun _ _ => by positivity), Fintype.prod_sum]
  simp only [Finset.prod_pow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma archEu_tpow [Finite X] (T : X → K) (n : ℕ) :
    archEu v (tpow T n) = archEu v T ^ n := by simp [tpow, archEu_tpi]
end
variable [NumberField K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma arch_unit [Unique X] : arch (1 : X → K) = 0 := by simp [arch, archEu_unit]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma arch_tmul [Finite X] [Finite Y] {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    arch (tmul T U) = arch T + arch U := by
  unfold arch
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [archEu_tmul, Real.log_mul (archEu_pos v hT).ne' (archEu_pos v hU).ne', mul_add]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end Source178
section Source202
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ColdPrice.height
    {K : Type} [Field K] [NumberField K] (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (s : Finset (FinPlace K)) (a : s → ℝ) {δ : ℝ}, 0 < δ →
    (∃ᶠ n : ℕ in atTop,
      ∀ v : s, ∃ Z, H.val (L.pow n) Z ≤ ↑((n : ℝ) * (H.real L T - δ)) ∧
        ∀ x, v.val.abv ((tpow T n - Z) x) ≤ Real.exp (n * a v)) →
    0 ≤ (∑ v : s, v.val.place.weight * a v) + Price.arch T
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ColdPrice.tpUpper {K : Subfield ℂ} (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] {L : Layout Plane X} {T : X → K} {p : ℝ},
    TP L (K.subtype ∘ T) p → H.val L T ≤ ↑(p * Real.log 2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Price.HeightInput : Prop :=
  ∀ (K : Subfield ℂ) [NumberField K], Complex.I ∈ K →
    ∃ H : ColdPrice K, H.height ∧ H.tpUpper
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end Source202
end Port322

