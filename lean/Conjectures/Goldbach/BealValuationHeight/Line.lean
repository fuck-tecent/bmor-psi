import Mathlib
import Conjectures.Goldbach.BealValuationHeight.Rational
import Conjectures.Goldbach.BealValuationHeight.Values
import Conjectures.Goldbach.BealValuationHeight.Valued

/-
Adapted for v4.36.0 from OpenAI/math at
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Copyright OpenAI. Apache License 2.0, see LICENSE in that work.
Source module names are retained below. Imports have been regrouped,
with explicit instances, updated lemmas and proofs.
-/

-- OAI.NumberTheory.ABC.Effective.Line.TranslatedGaussNorm
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.ValuationEffective.Line.Gauss

open ABC.Witt ABC.Zero OAI.BealValuation MvPolynomial

variable {σ K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {s : ℕ} (p : ℕ)

def wtNat (i : σ × Fin s) : ℕ := p ^ i.2.val

lemma cast_weight_wtNat (m : σ × Fin s →₀ ℕ) :
    (Finsupp.weight (wtNat p) m : ℝ) = Finsupp.weight (wt p) m := by
  unfold wt
  simp [← ABC.Witt.weight_natCast, wtNat]

def radius (b : Γ) (n : ℕ) (i : σ × Fin s) : Γ :=
  if i.2.val < n then wtNat p i • (-b) else 0

lemma radius_nonpos {b : Γ} (hb : 0 ≤ b) (n : ℕ) (i : σ × Fin s) :
    radius p b n i ≤ 0 := by
  unfold radius
  split
  · rw [smul_neg, Left.neg_nonpos_iff]
    exact nsmul_nonneg hb _
  · exact le_rfl

lemma weight_radius_nonpos {b : Γ} (hb : 0 ≤ b) (n : ℕ) (m : σ × Fin s →₀ ℕ) :
    Finsupp.weight (radius p b n) m ≤ 0 := by
  simpa [ABC.Witt.weight_zero] using ABC.Witt.weight_mono (v := 0) (radius_nonpos p hb n) m

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
lemma weight_wtNat_smul (t : Γ) (m : σ × Fin s →₀ ℕ) :
    Finsupp.weight (fun i => wtNat p i • t) m = Finsupp.weight (wtNat p) m • t := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_smul, mul_smul]

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
lemma weight_radius (b : Γ) (m : σ × Fin s →₀ ℕ) :
    Finsupp.weight (radius p b s) m = -(Finsupp.weight (wtNat p) m • b) := by
  have he : radius (σ := σ) p b s = fun i : σ × Fin s => wtNat p i • (-b) := by
    ext i
    rw [radius, ite_eq_left i.2.isLt]
  rw [he, weight_wtNat_smul, smul_neg]

variable [Fact p.Prime]

def translate : WP σ s K →+* WP σ s (WP σ s K) :=
  (shift (p := p) wx).toRingHom.comp (map (algebraMap K _))

lemma degree_translate {f : WP σ s K} {d : ℝ} (hf : Deg (wt p) d f) :
    Deg (wt p) d (translate p f) :=
  (hf.map _).shift wx

lemma coeff_translate (m : σ × Fin s →₀ ℕ) (f : WP σ s K) :
    coeff m (translate p f) = invDeriv p m f := by
  unfold translate
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    ← waeval_invDeriv_self, ← map_invDeriv]
  rw [waeval, aeval_map_algebraMap]
  exact waeval_wx _

lemma translate_D (i : σ) (k : Fin s) (f : WP σ s K) :
    translate p (D p i k f) = D p i k (translate p f) := by
  simp [translate, D_apply, map_invDeriv, shift_invDeriv]

variable (v : LogValuation (WP σ s K) Γ) (b : Γ)

def μ (n : ℕ) : LogValuation (WP σ s K) Γ :=
  (v.mvGauss (radius p b n)).comap (translate p)

lemma μ_le {n : ℕ} {f : WP σ s K} {c : WithBot Γ} (hb : 0 ≤ b)
    (h : ∀ m, v (invDeriv p m f) ≤ c) :
    μ p v b n f ≤ c := by
  rw [μ, LogValuation.comap_apply, v.mvGauss_le_iff]
  intro m
  change v (coeff m (translate p f)) + _ ≤ _
  rw [coeff_translate]
  exact (add_le_of_nonpos_right (by exact_mod_cast weight_radius_nonpos p hb n m)).trans (h m)

lemma le_μ (n : ℕ) : v ≤ μ p v b n := by
  intro f
  simpa [μ, Gauss.coeff_translate] using v.le_mvGauss (radius p b n) (translate p f) 0

lemma μ_enlarge (hb : 0 ≤ b) (n : ℕ) :
    μ p v b s ≤ μ p v b n := by
  have h : radius (σ := σ) (s := s) p b s ≤ radius p b n := by
    intro i
    by_cases hi : i.2.val < n
    · simp [radius, hi, i.2.isLt]
    · exact (radius_nonpos p hb s i).trans (by rw [radius, ite_eq_right hi])
  exact fun f => LogValuation.mvGauss_mono (v := v) le_rfl h (translate p f)

lemma μ_faithful (n : ℕ) : (μ p v b n).Faithful := by
  constructor
  intro f
  refine ⟨?_, fun h => h.symm ▸ (μ p v b n).map_zero⟩
  intro hv
  by_contra h
  obtain ⟨m, hm, hd⟩ := f.support.exists_max_image (Finsupp.weight (wt p))
    (support_nonempty.mpr h)
  have hf : Deg (wt p) (Finsupp.weight (wt p) m) f := hd
  have hm' := hf.invDeriv m
  rw [sub_self] at hm'
  rw [μ, LogValuation.comap_apply] at hv
  have he := v.le_mvGauss (radius p b n) (translate p f) m
  change v (coeff m (translate p f)) + _ ≤ _ at he
  rw [hv, Gauss.coeff_translate, eq_constant_of_degree (wt_pos p) hm', constantCoeff_invDeriv,
    le_bot_iff, WithBot.add_eq_bot] at he
  exact (v.comap C).ne_bot (mem_support_iff.mp hm) (he.resolve_right WithBot.coe_ne_bot)

lemma degree_invDeriv {d : ℝ} {f : WP σ s K} (hf : Deg (wt p) d f)
    (m : σ × Fin s →₀ ℕ) : Deg (wt p) d (invDeriv p m f) :=
  (hf.invDeriv m).mono (sub_le_self _ (ABC.Witt.weight_nonneg (wt_nonneg p) m))

variable [NeZero s]

def BaseGeneric : Prop :=
  ∀ {g : MvPolynomial σ K}, g ≠ 0 → v (rename (fun i => (i, 0)) g) = 0

variable {v} in
lemma BaseGeneric.C_eq (hv : BaseGeneric v) {c : K} (hc : c ≠ 0) :
    v (C c) = 0 := by
  simpa using hv (g := C c) (C_ne_zero.mpr hc)

lemma μ_base (hv : BaseGeneric v) (hb : 0 ≤ b) {f : WP σ s K} {d : ℝ}
    (hd : d < (p : ℝ)) (hf : f ≠ 0) (hdeg : Deg (wt p) d f) (n : ℕ) :
    μ p v b n f = 0 := by
  have h0 (g : WP σ s K) (hg : g ≠ 0) (hg' : Deg (wt p) d g) : v g = 0 := by
    obtain ⟨r, rfl, -⟩ := hg'.exists_base hd
    exact hv (by rintro rfl; exact hg (map_zero _))
  apply le_antisymm
  · apply μ_le p v b hb
    intro m
    by_cases hm : invDeriv p m f = 0
    · simp [hm]
    · exact (h0 _ hm (degree_invDeriv p hdeg m)).le
  · exact (h0 f hf hdeg).ge.trans (le_μ p v b n f)

lemma trivial_mvGauss_le (hv : BaseGeneric v) {w : σ × Fin s → Γ} {c : WithBot Γ}
    {f : WP σ s K} (h : ∀ m ∈ f.support, ↑(Finsupp.weight w m) ≤ c) :
    (v.comap C).mvGauss w f ≤ c := by
  rw [LogValuation.mvGauss_apply]
  apply Finset.sup_le
  intro m hm
  rw [LogValuation.comap_apply, hv.C_eq (mem_support_iff.mp hm), zero_add]
  exact h m hm

omit [Fact p.Prime] in
lemma val_le_of_degree (hv : BaseGeneric v) {t : Γ} (ht : 0 ≤ t)
    (hX : ∀ i, v (X i) ≤ ↑(wtNat p i • t)) {f : WP σ s K} {d : ℕ}
    (hf : Deg (wt p) d f) : v f ≤ ↑(d • t) := by
  have h : v ≤ (v.comap C).mvGauss (fun i => wtNat p i • t) :=
    (LogValuation.le_mvGauss_iff _ _).mpr ⟨le_rfl, hX⟩
  refine (h f).trans (trivial_mvGauss_le v hv ?_)
  intro m hm
  rw [weight_wtNat_smul, WithBot.coe_le_coe]
  apply nsmul_le_nsmul_left ht
  rw [← Nat.cast_le (α := ℝ), cast_weight_wtNat]
  exact hf m hm

lemma μ_le_of_degree (hv : BaseGeneric v) (hb : 0 ≤ b) {t : Γ} (ht : 0 ≤ t)
    (hX : ∀ i, v (X i) ≤ ↑(wtNat p i • t)) {f : WP σ s K} {d : ℕ}
    (hf : Deg (wt p) d f) (n : ℕ) : μ p v b n f ≤ ↑(d • t) :=
  μ_le p v b hb fun m => val_le_of_degree p v hv ht hX (degree_invDeriv p hf m)

end OAI.NumberTheory.ABC.ValuationEffective.Line.Gauss
end
end
end

-- OAI.NumberTheory.ABC.Effective.Line.GaussDerivation
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.ValuationEffective.Line.Gauss

open ABC.Witt ABC.Zero OAI.BealValuation MvPolynomial

variable {σ K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {s : ℕ} (p : ℕ)

lemma mvGauss_derivation_le {A : Type*} [CommRing A] (v : LogValuation A Γ)
    (w : σ → Γ) (δ : Derivation A (MvPolynomial σ A) (MvPolynomial σ A)) (c : Γ)
    (hw : ∀ i, v.mvGauss w (δ (X i)) ≤ ↑(w i) + ↑c) (f : MvPolynomial σ A) :
    v.mvGauss w (δ f) ≤ v.mvGauss w f + ↑c := by
  let P (g) := v.mvGauss w (δ g) ≤ v.mvGauss w g + ↑c
  have hm (m : σ →₀ ℕ) (a : A) : P (monomial m a) := by
    refine induction_on_monomial (motive := P) ?_ ?_ _ _
    · intro x
      have hx : δ (C x) = 0 := δ.map_algebraMap x
      simp [P, hx]
    · intro g i hg
      unfold P
      rw [δ.leibniz]
      refine ((v.mvGauss w).map_add _ _).trans (max_le ?_ ?_)
      · rw [smul_eq_mul, LogValuation.map_mul, LogValuation.map_mul, v.mvGauss_X, add_assoc]
        exact add_le_add le_rfl (hw i)
      · rw [smul_eq_mul, LogValuation.map_mul, mul_comm g, LogValuation.map_mul, add_assoc]
        exact add_le_add le_rfl hg
  conv_lhs => rw [as_sum f, map_sum]
  apply LogValuation.map_sum_le
  intro m _
  refine (hm _ _).trans (add_le_add ?_ le_rfl)
  rw [LogValuation.mvGauss_monomial]
  exact v.le_mvGauss w f m

variable [Fact p.Prime] [NeZero s] (v : LogValuation (WP σ s K) Γ) (b : Γ)

private lemma tangent_aux (hv : BaseGeneric v)
    (i : σ) (k : Fin s) (n : ℕ) (c : Γ)
    (hc : ∀ (x : σ × Fin s) (m : σ × Fin s →₀ ℕ),
      Finsupp.weight (wtNat p) m + p ^ k.val = wtNat p x →
      Finsupp.weight (radius p b n) m ≤ radius p b n x + c)
    (f : WP σ s K) :
    μ p v b n (D p i k f) ≤ μ p v b n f + ↑c := by
  simp only [μ, LogValuation.comap_apply, translate_D]
  apply mvGauss_derivation_le
  intro x
  have he : D (R := WP σ s K) p i k (X x) =
      map C (D p i k (X x : WP σ s K)) := by
    rw [D_apply, D_apply, map_invDeriv, map_X]
  rw [he, LogValuation.mvGauss_map]
  refine trivial_mvGauss_le v hv ?_
  intro m hm
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  apply hc
  have hX : Homog (wt p) ((p : ℝ) ^ x.2.val) (X x : WP σ s K) := Homog.X rfl
  have hm' := hX.invDeriv (Finsupp.single (i, k) 1) m hm
  rw [Finsupp.weight_single, one_smul, eq_sub_iff_add_eq] at hm'
  rw [← Nat.cast_inj (R := ℝ), Nat.cast_add, cast_weight_wtNat]
  simpa [wt, wtNat] using hm'

lemma μ_tangent (hv : BaseGeneric v) (i : σ) (k : Fin s) (f : WP σ s K) :
    μ p v b s (D p i k f) ≤ μ p v b s f + ↑(p ^ k.val • b) := by
  apply tangent_aux p v b hv
  intro x m he
  rw [weight_radius, radius, ite_eq_left x.2.isLt, ← he, smul_neg, add_nsmul, neg_add, add_assoc, neg_add_cancel, add_zero]

lemma μ_free (hv : BaseGeneric v) (hb : 0 ≤ b) (i : σ) (k : Fin s) (f : WP σ s K) :
    μ p v b k.val (D p i k f) ≤ μ p v b k.val f := by
  refine (tangent_aux p v b hv i k k.val 0 ?_ f).trans (by simp)
  intro x m he
  have hk : p ^ k.val ≤ p ^ x.2.val := (Nat.le_add_left _ _).trans_eq he
  have hk' := (pow_right_strictMono₀ (Fact.out (p := p.Prime)).one_lt).le_iff_le.mp hk
  conv_rhs => rw [radius, ite_eq_right (not_lt.mpr hk'), add_zero]
  exact weight_radius_nonpos p hb k.val m

omit [Fact p.Prime] in
private lemma le_mvGauss_pderiv [CharP K p] (hv : BaseGeneric v)
    (g : WP σ s (WP σ s K)) (x : σ × Fin s) {m : σ × Fin s →₀ ℕ}
    (w : σ × Fin s → Γ) (hne : m x ≠ 0) (hlt : m x < p) (hx : w x = 0) :
    v (coeff m g) + ↑(Finsupp.weight w m) ≤
      v.mvGauss w (pderiv x g) := by
  have h := v.le_mvGauss w (pderiv x g) (m - Finsupp.single x 1)
  have he := Finsupp.sub_add_single_one_cancel hne
  have ew := Finsupp.weight_sub_single_add (w := w) hne
  rw [hx, add_zero] at ew
  rw [coeff_pderiv, he, ew, v.map_mul, ← Nat.cast_add_one] at h
  have en := DFunLike.congr_fun he x
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at en
  have hn : (m x : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact fun hd => hlt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd)
  have hz : v (m x) = 0 := by simpa using hv.C_eq hn
  rwa [en, hz, add_zero] at h

private lemma recover_aux [CharP K p] (hv : BaseGeneric v) (k : Fin s)
    {g : WP σ s (WP σ s K)} {d : ℝ}
    (hg : Deg (wt p) d g) (hd : d < (p : ℝ) ^ (k.val + 1))
    (h : v.mvGauss (radius p b s) g < v.mvGauss (radius p b k.val) g) :
    ∃ i, v.mvGauss (radius p b k.val) g ≤
      v.mvGauss (radius p b k.val) (D p i k g) := by
  classical
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt
  have hvar : ∀ x ∈ g.vars, x.2 ≤ k := by
    intro x hx
    have hlt : (p : ℝ) ^ x.2.val < _ :=
      (hg.le_of_mem_vars (wt_nonneg p) hx).trans_lt hd
    exact Fin.le_def.mpr (Nat.lt_succ_iff.mp ((pow_right_strictMono₀ hp).lt_iff_lt.mp hlt))
  have hpderiv (i : σ) : D p i k g = pderiv (i, k) g := by
    apply derivation_eq_of_forall_mem_vars
    rintro ⟨i', j⟩ hx
    rw [D_X p _ _ _ _ (hvar _ hx), pderiv_X, Pi.single_apply]
  obtain ⟨m, hm, he⟩ := v.exists_mem_eq_mvGauss (radius p b k.val)
    (p := g) (by rintro rfl; simp at h)
  obtain ⟨i, hi⟩ : ∃ i, m (i, k) ≠ 0 := by
    by_contra! hn
    have ew : Finsupp.weight (radius p b k.val) m = Finsupp.weight (radius p b s) m := by
      rw [Finsupp.weight_apply, Finsupp.weight_apply]
      apply Finsupp.sum_congr
      rintro ⟨i, j⟩ hj
      have hjk : j < k := (hvar _ ((mem_vars_iff_mem_support _).mpr ⟨m, hm, hj⟩)).lt_of_ne (by
        rintro rfl
        exact (Finsupp.mem_support_iff.mp hj) (hn i))
      rw [radius, radius, ite_eq_left (Fin.lt_def.mp hjk), ite_eq_left j.isLt]
    rw [ew] at he
    exact h.not_ge (he.ge.trans (v.le_mvGauss _ _ m))
  refine ⟨i, ?_⟩
  rw [← he, hpderiv]
  refine le_mvGauss_pderiv p v hv g (i, k) _ hi ?_ (by simp [radius])
  have hlt := (ABC.Witt.nsmul_le_weight (wt_nonneg p) m (i, k)).trans_lt
    ((hg m hm).trans_lt hd)
  rw [wt, nsmul_eq_mul, pow_succ'] at hlt
  have e : (m (i, k) : ℝ) < p :=
    lt_of_mul_lt_mul_right hlt (by positivity)
  exact_mod_cast e

lemma μ_recover [CharP K p] (hv : BaseGeneric v) (k : Fin s)
    {f : WP σ s K} {L : ℕ} (hL : L < p)
    (hd : Deg (wt p) (L * (p : ℝ) ^ k.val) f)
    (h : μ p v b s f < μ p v b k.val f) :
    ∃ i, μ p v b k.val f ≤ μ p v b k.val (D p i k f) := by
  simp only [μ, LogValuation.comap_apply, translate_D]
  refine recover_aux p v b hv k (degree_translate p hd) ?_ h
  rw [pow_succ']
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hL) (by positivity)

end OAI.NumberTheory.ABC.ValuationEffective.Line.Gauss
end
end
end

-- OAI.NumberTheory.ABC.Effective.Line.DerivativeEstimate
section
namespace OAI.NumberTheory.ABC.ValuationEffective.Line

open ABC.Witt OAI.BealValuation MvPolynomial Filter Gauss

section

variable {σ K Γ : Type} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {s : ℕ} [NeZero s] (p : ℕ) [Fact p.Prime]
variable {t : Γ}

private noncomputable def data [CharP K p] (M : ℕ)
    (v : LogValuation (WP σ s K) Γ) (hv : BaseGeneric v) (ht : 0 ≤ t)
    (hX : ∀ i, v (X i) ≤ ↑(wtNat p i • t)) :
    Valued.Data σ s M p K Γ where
  t := ↑t
  nonneg := by exact_mod_cast ht
  μ := μ p v (M • t)
  faithful _ := μ_faithful ..
  enlarge k := μ_enlarge p v _ (nsmul_nonneg ht _) k.val
  slot n x := by
    rw [← WithBot.coe_nsmul]
    apply μ_le_of_degree p v _ hv (nsmul_nonneg ht _) ht hX
    exact Deg.X (by rw [Nat.cast_pow]; exact le_rfl)
  tangent i k f := by
    rw [← WithBot.coe_nsmul, mul_comm M, mul_smul]
    exact μ_tangent p v _ hv i k f
  free := μ_free p v _ hv (nsmul_nonneg ht _)
  base hL hf hd := by
    have h := μ_base p v (M • t) hv (nsmul_nonneg ht _) (by exact_mod_cast hL) hf hd
    exact ⟨(h s).ge, (h 0).le⟩
  recover := μ_recover p v _ hv

private lemma weight_bound {T P w : ℕ} (ht : 0 < t) {a : WithBot Γ}
    (ha : a ≤ ↑((T * P) • t))
    (h : 0 ≤ a + ↑(-(w • (T + 1) • t)) + ↑(P • t)) :
    w ≤ P ∧ 0 ≤ a + ↑(P • t) := by
  constructor
  · replace h := h.trans (add_le_add (add_le_add ha le_rfl) le_rfl)
    rw [add_right_comm, ← WithBot.coe_add, ← WithBot.coe_add,
      ← WithBot.coe_zero, WithBot.coe_le_coe, ← sub_eq_add_neg, sub_nonneg] at h
    rw [smul_comm w, mul_smul, ← succ_nsmul,
      nsmul_le_nsmul_iff_right (Nat.succ_ne_zero T), nsmul_le_nsmul_iff_left ht] at h
    exact h
  · refine h.trans (add_le_add (add_le_of_nonpos_right ?_) le_rfl)
    rw [← WithBot.coe_zero, WithBot.coe_le_coe, Left.neg_nonpos_iff]
    exact nsmul_nonneg (nsmul_nonneg ht.le _) _

end

theorem derivativeBound (h : Valued.Estimate) (σ : Type) [Fintype σ]
    (s T : ℕ) [NeZero s] : ∀ᶠ p in atTop, DerivativeBound σ s T p := by
  let k : Fin s := ⟨s - 1, Nat.sub_lt (NeZero.pos _) Nat.one_pos⟩
  refine (h σ s (T + 1) T k).mono ?_
  intro p hp _ K _ _ _ Γ _ _ _ t ht v hv hX f hf hd
  let P := p ^ (s - 1)
  have hμ : 0 ≤ μ p v ((T + 1) • t) s f + ↑(P • t) := by
    rw [WithBot.coe_nsmul]
    exact (le_max_left _ _).trans (hp (data p (T + 1) v hv ht.le hX) hf hd)
  obtain ⟨m, he⟩ := v.exists_eq_mvGauss (radius p ((T + 1) • t) s) (translate p f)
  change v (coeff m (translate p f)) + _ = _ at he
  rw [μ, LogValuation.comap_apply, ← he, weight_radius, Gauss.coeff_translate] at hμ
  have hdeg : Deg (wt p) (T * P : ℕ) (invDeriv p m f) := by
    rw [Nat.cast_mul, show (P : ℝ) = (p : ℝ) ^ (s - 1) by simp [P]]
    exact degree_invDeriv p hd m
  obtain ⟨hm, hb⟩ := weight_bound ht (val_le_of_degree p v hv ht.le hX hdeg) hμ
  rw [← Nat.cast_le (α := ℝ), cast_weight_wtNat] at hm
  exact ⟨m, by simpa [P] using hm, hb⟩

end OAI.NumberTheory.ABC.ValuationEffective.Line
end

-- OAI.NumberTheory.ABC.Effective.Line.GenericSpan
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.ValuationEffective.Line.Span
open ABC.Witt MvPolynomial

def base (σ : Type*) (s : ℕ) [NeZero s] (K : Type*) [CommSemiring K] :
    Subalgebra K (MvPolynomial (σ × Fin s) K) :=
  (rename (fun i => (i, 0))).range

def Identity (σ : Type) (s T p : ℕ) [NeZero s] : Prop :=
  ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    (y : σ) (G : Set (WP σ s K))
    {f : WP σ s K} (_ : f ≠ 0) (_ : Deg (wt p) (T * (p : ℝ) ^ (s-1)) f)
    (_ : ∀ m, Finsupp.weight (wt p) m ≤ (p : ℝ) ^ (s-1) → ∀ j : σ × Fin s, ∃ n : ℕ,
      X (y, 0) ^ n * X j ^ (p ^ (s-1-j.2.val)) * invDeriv p m f ∈ G)
    (S : ℕ),
    ∃ (n : ℕ) (h : WP σ s K), h ≠ 0 ∧ h ∈ base σ s K ∧
      h ∈ Submodule.span (base σ s K) {g | ∃ l : List (WP σ s K),
        (∀ a ∈ l, a ∈ G) ∧ p ^ n ≤ l.length ∧ S * l.length ≤ (S+1) * p ^ n ∧ g = l.prod}

end OAI.NumberTheory.ABC.ValuationEffective.Line.Span
end
end
end

-- OAI.NumberTheory.ABC.Effective.Line.ValuativeCriterion
section
namespace OAI.NumberTheory.ABC.ValuationEffective.Line.Span

open OAI.BealValuation MvPolynomial

universe u
variable (B : Type*) [CommRing B]
variable {R : Type u} [CommRing R] [Algebra B R] (G : Set R)

private def window (a b : ℕ) : Submodule B R :=
  Submodule.span B {x | ∃ l : List R, (∀ y ∈ l, y ∈ G) ∧
    a ≤ l.length ∧ l.length ≤ b ∧ x = l.prod}

variable {B G}

private lemma word_mem {a b : ℕ} (l : List R) (hl : ∀ y ∈ l, y ∈ G)
    (ha : a ≤ l.length) (hb : l.length ≤ b) :
    l.prod ∈ window B G a b :=
  Submodule.subset_span ⟨l, hl, ha, hb, rfl⟩

private lemma enlarge {a b c : ℕ} (h : b ≤ c) :
    window B G a b ≤ window B G a c :=
  Submodule.span_mono fun _ ⟨l, hl, ha, hb, e⟩ => ⟨l, hl, ha, hb.trans h, e⟩

private lemma mul_mem_of_word {a b : ℕ} {x y : R} {M : Submodule B R}
    (hx : x ∈ window B G a b)
    (h : ∀ l : List R, (∀ z ∈ l, z ∈ G) → a ≤ l.length → l.length ≤ b →
      l.prod * y ∈ M) :
    x * y ∈ M := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨l, hl, ha, hb, rfl⟩ := hx; exact h l hl ha hb
  | zero => simp
  | add _ _ _ _ hx hx' => rw [add_mul]; exact M.add_mem hx hx'
  | smul _ _ _ hx => rw [smul_mul_assoc]; exact M.smul_mem _ hx

private lemma eval_mem (f : MvPolynomial G B) :
    ∃ d : ℕ, aeval ((↑) : G → R) f - algebraMap B R (constantCoeff f) ∈ window B G 1 d := by
  induction f using MvPolynomial.induction_on with
  | C => exact ⟨0, by simp⟩
  | add _ _ hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    use max a b
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact add_mem (enlarge (le_max_left _ _) ha) (enlarge (le_max_right _ _) hb)
  | mul_X f i hf =>
    obtain ⟨a, ha⟩ := hf
    use a + 1
    rw [map_mul, map_mul, constantCoeff_X, mul_zero, map_zero, sub_zero,
      aeval_X, ← sub_add_cancel (aeval _ f) (algebraMap B R (constantCoeff f)), add_mul]
    apply add_mem
    · apply mul_mem_of_word ha
      intro l hl _ h
      rw [mul_comm, ← List.prod_cons]
      apply word_mem
      · simpa only [List.forall_mem_cons] using And.intro i.property hl
      · simp
      · simpa using h
    · rw [← Algebra.smul_def]
      apply Submodule.smul_mem
      rw [show (i : R) = [(i : R)].prod from List.prod_singleton.symm]
      exact word_mem _ (by simp) (by simp) (by simp)

private lemma pack {h : B} {d : ℕ} (hh : algebraMap B R h ∈ window B G 1 d) (a : ℕ) :
    algebraMap B R (h ^ a) ∈ window B G a (a + d) := by
  induction a with
  | zero =>
    rw [pow_zero, map_one]
    exact word_mem [] (by simp) (by simp) (by simp)
  | succ a ih =>
    rw [pow_succ, map_mul]
    apply mul_mem_of_word ih
    intro l hl ha hb
    rw [mul_comm]
    rcases ha.eq_or_lt with e|h'
    · apply mul_mem_of_word hh
      intro l' hl' ha' hb'
      rw [← List.prod_append]
      exact word_mem _ (List.forall_mem_append.mpr ⟨hl', hl⟩)
        (by rw [List.length_append]; omega)
        (by rw [List.length_append]; omega)
    · rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (word_mem _ hl h' (by omega))

variable (B G) [IsDomain B] [IsDomain R]
variable (hit : ∀ {Γ : Type u} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  (v : LogValuation R Γ), (∀ b : B, b ≠ 0 → v (algebraMap B R b) = 0) → ∃ x ∈ G, 0 ≤ v x)
include hit

private lemma relation :
    ∃ f : MvPolynomial G B, aeval ((↑) : G → R) f = 0 ∧ constantCoeff f ≠ 0 := by
  by_contra! fail
  let i := algebraMap R (FractionRing R)
  let j : MvPolynomial G B →+* FractionRing R := i.comp (aeval ((↑) : G → R)).toRingHom
  have ker : RingHom.ker j ≤ RingHom.ker constantCoeff := by
    intro f hf
    apply fail
    exact IsFractionRing.injective R (FractionRing R) (by rw [map_zero]; exact hf)
  have := RingHom.ker_isPrime (constantCoeff (R := B) (σ := G))
  obtain ⟨S, hS, hP⟩ := LogValuation.exists_subring_with_center _ _ ker
  let v := (LogValuation.ofSubring S).comap i
  have neg (f : MvPolynomial G B) :
      v (aeval ((↑) : G → R) f) < 0 ↔ constantCoeff f = 0 :=
    (LogValuation.ofSubring_lt_zero_iff S (j f)).trans (hP f)
  have trivial (b : B) (hb : b ≠ 0) : v (algebraMap B R b) = 0 := by
    rw [← aeval_C ((↑) : G → R)]
    refine le_antisymm ((LogValuation.ofSubring_le_zero_iff S _).mpr (hS (C b))) ?_
    rwa [← not_lt, neg, constantCoeff_C]
  obtain ⟨x, hx, hx'⟩ := hit v trivial
  apply hx'.not_gt
  simpa only [aeval_X] using (neg (X ⟨x, hx⟩)).mpr (constantCoeff_X _ _)

theorem packed_of_hit {p : ℕ} (hp : 1 < p) (S : ℕ) :
    ∃ (n : ℕ) (h : B), h ≠ 0 ∧
      algebraMap B R h ∈ Submodule.span B {x | ∃ l : List R, (∀ y ∈ l, y ∈ G) ∧
        p ^ n ≤ l.length ∧ S * l.length ≤ (S + 1) * p ^ n ∧ x = l.prod} := by
  obtain ⟨f, hf, hne⟩ := relation B G hit
  obtain ⟨d, hd⟩ := eval_mem f
  rw [hf, zero_sub, neg_mem_iff] at hd
  let n := S * d
  have bound : S * d ≤ p ^ n := (Nat.lt_pow_self hp).le
  refine ⟨n, constantCoeff f ^ (p ^ n), pow_ne_zero _ hne, ?_⟩
  refine Submodule.span_mono ?_ (pack hd (p ^ n))
  rintro x ⟨l, hl, hlo, hhi, rfl⟩
  refine ⟨l, hl, hlo, (Nat.mul_le_mul_left S hhi).trans ?_, rfl⟩
  rw [mul_add, add_mul, one_mul]
  gcongr

end OAI.NumberTheory.ABC.ValuationEffective.Line.Span
end

-- OAI.NumberTheory.ABC.Effective.Line.SpanIdentity
section
namespace OAI.NumberTheory.ABC.ValuationEffective.Line.Span

open OAI.BealValuation ABC.Witt MvPolynomial

section

variable {σ : Type} {s T p : ℕ} [NeZero s]
variable {K : Type} [Field K]
variable {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private lemma at_scale (H : DerivativeBound σ s T p)
    [Fact p.Prime] [CharP K p] [PerfectRing K p]
    {t : Γ} (ht : 0 ≤ t)
    (v : LogValuation (WP σ s K) Γ)
    (base : ∀ {g : MvPolynomial σ K}, g ≠ 0 → v (rename (fun i => (i, 0)) g) = 0)
    (upper : ∀ i : σ × Fin s, p ^ (s - 1 - i.2.val) • v (X i) ≤ ↑t)
    {f : WP σ s K} (hf : f ≠ 0)
    (deg : Deg (wt p) (T * (p : ℝ) ^ (s - 1)) f) :
    ∃ m, Finsupp.weight (wt p) m ≤ (p : ℝ) ^ (s - 1) ∧
      0 ≤ v (invDeriv p m f) + ↑t := by
  let P := p ^ (s - 1)
  let t' : Γ ×ₗ ℤ := toLex (t, 1)
  have pos : 0 < t' := Prod.Lex.lt_iff'.mpr ⟨ht, fun _ => Int.zero_lt_one⟩
  let scale : Γ →+o Γ ×ₗ ℤ :=
    { toFun := fun x => toLex (P • x, 0)
      map_zero' := by simp
      map_add' := by intros; rw [smul_add]; rfl
      monotone' := fun _ _ h => Prod.Lex.toLex_mono ⟨nsmul_le_nsmul_right h _, le_rfl⟩ }
  let v' := v.map scale
  have base' {g : MvPolynomial σ K} (hg : g ≠ 0) :
      v' (rename (fun i => (i, 0)) g) = 0 := by
    rw [v.map_apply, base hg, ← WithBot.coe_zero, WithBot.map_coe, map_zero, WithBot.coe_zero]
  have upper' (i : σ × Fin s) : v' (X i) ≤ ↑(p ^ i.2.val • t') := by
    have bound := upper i
    rw [v.map_apply]
    generalize v (X i) = z at bound
    cases z with
    | bot => exact bot_le
    | coe z =>
      rw [← WithBot.coe_nsmul, WithBot.coe_le_coe] at bound
      have fst : P • z ≤ p ^ i.2.val • t := by
        have e : p ^ i.2.val * p ^ (s - 1 - i.2.val) = P := by
          unfold P
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [← e, mul_smul]
        exact nsmul_le_nsmul_right bound _
      rw [WithBot.map_coe, WithBot.coe_le_coe]
      exact Prod.Lex.le_iff'.mpr ⟨fst, fun _ => nsmul_nonneg (show (0 : ℤ) ≤ 1 by decide) _⟩
  obtain ⟨m, hm, hv⟩ := H _ pos v' base' upper' _ hf deg
  refine ⟨m, hm, ?_⟩
  rw [v.map_apply] at hv
  generalize v (invDeriv p m f) = z at hv
  cases z with
  | bot => simp at hv
  | coe z =>
    rw [WithBot.map_coe, ← WithBot.coe_add, WithBot.coe_nonneg] at hv
    have fst : 0 ≤ P • z + P • t := Prod.Lex.monotone_fst _ _ hv
    have ne : P ≠ 0 := pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero
    rw [← smul_add, nsmul_nonneg_iff ne] at fst
    rwa [← WithBot.coe_add, WithBot.coe_nonneg]

end

theorem identity {σ : Type} [Fintype σ] {s T p : ℕ} [NeZero s]
    (h : DerivativeBound σ s T p) : Identity σ s T p := by
  intro _ K _ _ _ y G f hf deg mem S
  have hp := (Fact.out (p := p.Prime)).one_lt
  apply Exists.elim (packed_of_hit (base σ s K) G ?_ hp S)
  · rintro n ⟨a, ha, eq⟩
    exact ⟨n, a, fun e => ha (Subtype.ext e), a.property, eq⟩
  intro Γ _ _ _ v hv
  have vb {g : MvPolynomial σ K} (hg : g ≠ 0) :
      v (rename (fun i => (i, 0)) g) = 0 := by
    refine hv ⟨_, ⟨g, rfl⟩⟩ (fun e => hg ?_)
    exact rename_injective (fun i => (i, (0 : Fin s))) (by simp [Function.Injective])
      (by rw [map_zero]; exact congrArg Subtype.val e)
  have vy : v (X (y, 0)) = 0 := by
    simpa only [rename_X] using vb (X_ne_zero y)
  let weight (i : σ × Fin s) := p ^ (s - 1 - i.2.val) • v (X i)
  have : Nonempty (σ × Fin s) := ⟨(y, 0)⟩
  obtain ⟨j, hj⟩ := Finite.exists_max weight
  have nonneg : 0 ≤ weight j := by
    simpa only [weight, vy, smul_zero] using hj (y, 0)
  obtain ⟨t, ht⟩ := WithBot.ne_bot_iff_exists.mp
    ((show (⊥ : WithBot Γ) < 0 by simp).trans_le nonneg).ne'
  rw [← ht, WithBot.coe_nonneg] at nonneg
  rw [← ht] at hj
  obtain ⟨m, hm, ge⟩ := at_scale h nonneg v vb hj hf deg
  obtain ⟨n, hn⟩ := mem m hm j
  refine ⟨_, hn, ?_⟩
  rw [v.map_mul, v.map_mul, v.map_pow, v.map_pow, vy, smul_zero, zero_add, add_comm]
  rw [ht] at ge
  exact ge

end OAI.NumberTheory.ABC.ValuationEffective.Line.Span
end

-- OAI.NumberTheory.ABC.Effective.Line.DegreeBound
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.ValuationEffective.Line
open ABC.Witt ABC.Count ABC.Vanishing

def Loss {s : ℕ} [NeZero s] {R ι : Type} [CommRing R]
    (p : ℕ) [Fact p.Prime] (ε D L : ℝ)
    (c : ι → Matrix (Fin 2) (Fin 2) (W p s R)) (f : WP (Fin 2) s R) : Prop :=
  ∀ i, WithLoss p ε D L (pull (c i) f)

def Restore : Prop :=
  ∀ {R ι : Type} [Field R] {p s : ℕ} [NeZero s] [Fact p.Prime] [CharP R p] [PerfectRing R p]
    {ε T : ℝ} (_ : 12 * (s : ℝ) ≤ ε * T)
    {c : ι → Matrix (Fin 2) (Fin 2) (W p s R)}
    (_ : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (W p s R), c i * d = 1)
    {n : ℕ} {f : WP (Fin 2) s R}
    (_ : Deg (wt p) ((p : ℝ) ^ n * (T * (p : ℝ) ^ (s-1))) f)
    (_ : Loss p ε ((p : ℝ) ^ n * (T * (p : ℝ) ^ (s-1)))
      ((p : ℝ) ^ n * (2 * (p : ℝ) ^ (s-1))) c f)
    {x : Fin 2 → W p s R} (_ : waeval x f ≠ 0),
    ∃ g, TargetGood ε (T * (p : ℝ) ^ (s-1)) c g ∧ waeval x g ≠ 0

end OAI.NumberTheory.ABC.ValuationEffective.Line
end
end
end

-- OAI.NumberTheory.ABC.Effective.Line.DirectionalLoss
section
section
namespace OAI.NumberTheory.ABC.ValuationEffective.Line
open ABC.Witt ABC.Count ABC.Vanishing MvPolynomial

variable {p s : ℕ}

theorem xWt_nonneg (j : Fin 2 × Fin s) : 0 ≤ xWt p j :=
  ite_nonneg (wt_nonneg _ _) le_rfl

variable [NeZero s]

theorem xBase_nonneg (j : Fin 2 × Fin s) : 0 ≤ xBase j :=
  ite_nonneg zero_le_one le_rfl

namespace Loss
variable [Fact p.Prime] {R ι : Type} [CommRing R] {ε D D' L L' : ℝ}
variable {c : ι → Matrix (Fin 2) (Fin 2) (W p s R)} {f g : WP (Fin 2) s R}

theorem mono (hf : Loss p ε D L c f) (h : L ≤ L') : Loss p ε D L' c f := by
  intro i
  refine ⟨(hf i).1.mono (by gcongr), fun e he hep => ?_⟩
  exact ((hf i).2 e he hep).mono (by gcongr)

theorem zero : Loss p ε D L c 0 := by simp [Loss, WithLoss]

theorem add (hf : Loss p ε D L c f) (hg : Loss p ε D L c g) : Loss p ε D L c (f + g) := by
  intro i
  rw [map_add]
  refine ⟨(hf i).1.add (hg i).1, fun e he hep => ?_⟩
  rw [map_add]
  exact ((hf i).2 e he hep).add ((hg i).2 e he hep)

theorem mul (hf : Loss p ε D L c f) (hg : Loss p ε D' L' c g) :
    Loss p ε (D + D') (L + L') c (f * g) := by
  intro i
  rw [map_mul]
  constructor
  · rw [mul_add, add_sub_add_comm]
    exact (hf i).1.mul (hg i).1
  · intro e he hep
    rw [map_mul, mul_add, mul_add, add_sub_add_comm]
    exact ((hf i).2 e he hep).mul ((hg i).2 e he hep)

theorem any : Loss p ε 0 0 c f := by
  intro i
  constructor
  · rw [mul_zero, sub_self]
    exact Low.any xWt_nonneg
  · intro e _ _
    rw [mul_zero, mul_zero, sub_self]
    exact Low.any xBase_nonneg

theorem mul_left (hf : Loss p ε D L c f) (g : WP (Fin 2) s R) :
    Loss p ε D L c (g * f) := by simpa only [zero_add] using mul (any (f := g)) hf

theorem mul_right (hf : Loss p ε D L c f) (g : WP (Fin 2) s R) :
    Loss p ε D L c (f * g) :=
  mul_comm g f ▸ hf.mul_left g

theorem list_prod_of_le {l : List (WP (Fin 2) s R)} {n : ℕ}
    (h : ∀ f ∈ l, Loss p ε D L c f) (hn : n ≤ l.length) :
    Loss p ε (n * D) (n * L) c l.prod := by
  induction n generalizing l with
  | zero => simpa only [Nat.cast_zero, zero_mul] using
      (any (ε := ε) (c := c) (f := l.prod))
  | succ n ih =>
    cases l with
    | nil => simp at hn
    | cons f l =>
      rw [List.forall_mem_cons] at h
      rw [List.prod_cons, Nat.cast_succ, add_comm _ 1, add_mul, one_mul, add_mul, one_mul]
      exact mul h.1 (ih h.2 (Nat.le_of_succ_le_succ hn))

theorem raise (hf : Loss p ε D L c f) (hε : 0 ≤ ε) {r : ℝ} (hr : 0 ≤ r) :
    Loss p ε (D + 2 * r) (L + r) c f := by
  intro i
  refine ⟨(hf i).1.mono (by linarith only [mul_nonneg hε hr]), fun e he hep => ?_⟩
  have hs : 1 ≤ (s : ℝ) := Nat.one_le_cast.mpr (NeZero.pos s)
  have h : e * r ≤ (e : ℝ) * s * r :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hs) hr
  exact ((hf i).2 e he hep).mono (by
    linarith only [hr, h, show 0 ≤ ε * e * r by positivity])

protected theorem invDeriv [CharP R p] (hf : Loss p ε D L c f)
    (hc : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (W p s R), c i * d = 1)
    (m : Fin 2 × Fin s →₀ ℕ) :
    Loss p ε D (L + Finsupp.weight (wt p) m) c (invDeriv p m f) := by
  have eq : extract 1 (wx (p := p)) m f = invDeriv p m f := by
    simp only [extract, map_one, one_mul]; rfl
  rw [← eq]
  exact fun i => loss_pull_extract (hc i) (hf i) (wt_nonneg p) 1 (fun _ => WLow.wx) m

end Loss
end OAI.NumberTheory.ABC.ValuationEffective.Line
end
end

-- OAI.NumberTheory.ABC.Effective.Line.DegreeRestoration
section
namespace OAI.NumberTheory.ABC.ValuationEffective.Line
open ABC.Zero ABC.Witt ABC.Count ABC.Vanishing OAI.BealValuation

section
variable {K ι : Type} [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s] [CharP K p]
variable {ε d L : ℝ}
variable {c : ι → Matrix (Fin 2) (Fin 2) (Witt.W p s K)}
variable {f g : WP (Fin 2) s K}

private lemma Loss.of_frobenius (h : Loss p ε (p * d) (p * L) c (f ^ p)) :
    Loss p ε d L c f := by
  intro i
  have hi := h i
  rw [map_pow] at hi
  constructor
  · apply Low.of_frobenius (p := p)
    rw [mul_sub, mul_left_comm (p : ℝ)]
    exact hi.1
  · intro e he hep
    apply Low.of_frobenius (p := p)
    rw [mul_sub, mul_left_comm (p : ℝ), mul_left_comm (p : ℝ) _ L, ← map_pow]
    exact hi.2 e he hep

variable (hc : ∀ i, ∃ a : Matrix (Fin 2) (Fin 2) (Witt.W p s K), c i * a = 1)
include hc

private lemma Loss.iter_tangent (h : Loss p ε d L c f) (i : Fin 2) (j : Fin s) (n : ℕ) :
    Loss p ε d (L + n * (p : ℝ) ^ j.val) c ((D p i j)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Function.iterate_succ_apply', D_apply]
    simpa only [Finsupp.weight_single, one_smul, wt] using
      ih.invDeriv hc (Finsupp.single (i, j) 1)

private lemma Loss.reach {m : ℕ} (r : Root.Reach p m f g) (h : Loss p ε d L c f) :
    Loss p ε d (L + m) c g := by
  induction r generalizing L with
  | refl => exact h.mono (le_add_of_nonneg_right (by positivity))
  | trans _ _ u v =>
    rw [Nat.cast_add, ← add_assoc]
    exact v (u h)
  | op f i j n a _ =>
    rw [Nat.cast_mul, Nat.cast_pow]
    exact (h.mul_right _).iter_tangent hc i j n

variable [PerfectRing K p] {x : Fin 2 → Witt.W p s K}

private lemma step
    (hd : Deg (wt p) (p * d) f)
    (hf : Loss p ε (p * d) (p * L + 4 * (p : ℝ) ^ (s - 1)) c f)
    (hx : waeval x f ≠ 0) :
    ∃ g, Deg (wt p) d g ∧ Loss p ε d (L + 4 * (p : ℝ) ^ (s - 1)) c g ∧ waeval x g ≠ 0 := by
  obtain ⟨g, r, hv⟩ := Root.greedy p
    ((LogValuation.trivialValuation K ℤ).comap (waeval x).toRingHom) (t := 0) le_rfl (by simp)
    s le_rfl f (by intro i j hj; omega)
  refine ⟨g, (r.degree hd).of_frobenius, ?_, ?_⟩
  · apply Loss.of_frobenius
    refine (hf.reach hc r).mono ?_
    rw [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    have hp : 2 ≤ (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).two_le
    have hs : (p : ℝ) ^ s = (p : ℝ) * (p : ℝ) ^ (s - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos s)]
    rw [hs]
    linarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ (p : ℝ) ^ (s - 1) by positivity)]
  · simp only [LogValuation.comap_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      smul_zero, add_zero] at hv
    intro h
    rw [map_pow, h, zero_pow (Fact.out (p := p.Prime)).ne_zero, LogValuation.map_zero,
      LogValuation.trivialValuation_apply_of_ne_zero hx] at hv
    exact (WithBot.bot_lt_coe (0 : ℤ)).not_ge hv

private lemma descend (n : ℕ)
    (hd : Deg (wt p) ((p : ℝ) ^ n * d) f)
    (hf : Loss p ε ((p : ℝ) ^ n * d) ((p : ℝ) ^ n * L + 4 * (p : ℝ) ^ (s - 1)) c f)
    (hx : waeval x f ≠ 0) :
    ∃ g, Deg (wt p) d g ∧ Loss p ε d (L + 4 * (p : ℝ) ^ (s - 1)) c g ∧ waeval x g ≠ 0 := by
  induction n generalizing f with
  | zero =>
    rw [pow_zero, one_mul] at hd hf
    rw [one_mul] at hf
    exact ⟨f, hd, hf, hx⟩
  | succ n ih =>
    rw [pow_succ', mul_assoc] at hd hf
    rw [mul_assoc _ _ L] at hf
    obtain ⟨_, hd', hf', hx'⟩ := step hc hd hf hx
    exact ih hd' hf' hx'

end

theorem restore : Restore := by
  intro K ι _ p s _ _ _ _ ε T h c hc n f hd hf x hx
  obtain ⟨g, hd', hg, hx'⟩ := descend hc n hd
    (hf.mono (le_add_of_nonneg_right (by positivity))) hx
  refine ⟨g, ⟨hd', fun i => end_loss (hg i) (by positivity) ?_⟩, hx'⟩
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (p : ℝ) ^ (s - 1) by positivity)]

end OAI.NumberTheory.ABC.ValuationEffective.Line
end

-- OAI.NumberTheory.ABC.Effective.Line.Division
section
noncomputable section

namespace OAI.NumberTheory.ABC.ValuationEffective.Line.Division

open ABC.Witt MvPolynomial
variable {K σ : Type*} [Field K]

inductive Expands (L Y : MvPolynomial σ K) (V : Submodule K (MvPolynomial σ K)) :
    MvPolynomial σ K → Prop
  | zero : Expands L Y V 0
  | node {f g h} (hf : f ∈ V) (hg : Expands L Y V g) (hh : Expands L Y V h) :
      Expands L Y V (f + L * g + Y * h)

variable {L Y f g : MvPolynomial σ K} {V : Submodule K (MvPolynomial σ K)}

lemma Expands.single (hf : f ∈ V) : Expands L Y V f := by
  simpa using node (L := L) (Y := Y) hf zero zero

lemma Expands.mul_L (hf : Expands L Y V f) : Expands L Y V (L * f) := by
  simpa using node V.zero_mem hf zero

lemma Expands.mul_Y (hf : Expands L Y V f) : Expands L Y V (Y * f) := by
  simpa using node V.zero_mem zero hf

lemma Expands.add (hf : Expands L Y V f) (hg : Expands L Y V g) :
    Expands L Y V (f + g) := by
  induction hf generalizing g with
  | zero => simpa
  | node hv h₁ h₂ ih₁ ih₂ =>
    cases hg with
    | zero => simpa using node hv h₁ h₂
    | node hv' h₁' h₂' =>
      convert node (V.add_mem hv hv') (ih₁ h₁') (ih₂ h₂') using 1
      ring

lemma Expands.smul (hf : Expands L Y V f) (a : K) :
    Expands L Y V (a • f) := by
  induction hf with
  | zero => simpa using (zero (L := L) (Y := Y) (V := V))
  | node hv _ _ ih₁ ih₂ =>
    rw [smul_add, smul_add, ← mul_smul_comm, ← mul_smul_comm]
    exact node (V.smul_mem a hv) ih₁ ih₂

section
variable {w : σ → ℝ} {B : ℝ}

lemma Expands.low (hf : Expands L Y V f)
    (hv : ∀ f ∈ V, Homog w B f)
    (hw : ∀ i, 0 ≤ w i) : Low w B f := by
  induction hf with
  | zero => exact Low.zero
  | node h _ _ ih₁ ih₂ =>
    exact ((hv _ h).low.add (ih₁.mul_left hw)).add (ih₂.mul_left hw)

lemma Expands.divide (hf : Expands L Y V f)
    (hv : ∀ f ∈ V, Homog w B f) (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ g, L * g ∈ V → Y * g ∈ V)
    (s : σ → MvPolynomial σ K) (hs : ∀ i, Homog w (w i) (s i))
    (hY : aeval s Y ≠ 0) (hYpos : High w 0 (aeval s Y))
    (hL : aeval s L = 0)
    (hker : ∀ g, aeval s g = 0 → L ∣ g)
    (h : aeval s f = 0) :
    ∃ g, L * g = Y * f ∧ Expands L Y V g := by
  induction hf with
  | zero => exact ⟨0, by simp, zero⟩
  | @node v e k hv' he hk _ ih =>
    rw [map_add, map_add, map_mul, map_mul, hL, zero_mul, add_zero] at h
    have hv0 : aeval s v = 0 := by
      have hvdeg := (hv _ hv').deg.aeval (fun i => (hs i).deg)
      have hkhigh := hYpos.mul_low ((hk.low hv hw).aeval (fun i => (hs i).low))
      apply High.eq_zero _ hvdeg
      rw [eq_neg_of_add_eq_zero_left h]
      simpa using hkhigh.neg
    rw [hv0, zero_add] at h
    obtain ⟨v', hv'eq⟩ := hker v hv0
    obtain ⟨k', hk'eq, hk'⟩ := ih ((mul_eq_zero.mp h).resolve_left hY)
    refine ⟨Y * v' + Y * e + Y * k', ?_, ?_⟩
    · rw [hv'eq, mul_add, mul_left_comm L Y k', hk'eq]
      ring
    · rw [hv'eq] at hv'
      exact ((single (hd _ hv')).add he.mul_Y).add hk'.mul_Y

end

lemma descent {x : σ} (P : MvPolynomial σ K → Prop)
    (r : MvPolynomial σ K →ₐ[K] MvPolynomial σ K)
    (hdeg : Y.degreeOf x < L.degreeOf x)
    (hY : Y ≠ 0) (hy : r Y = Y) (hl : r L = L)
    (hdiv : ∀ f, P f → r f = f → ∃ g, L * g = Y * f ∧ P g)
    {f : MvPolynomial σ K} (hf : P f) (h : r f = f) : f = 0 := by
  induction e : f.degreeOf x using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_contra hf0
    obtain ⟨g, hg, hgP⟩ := hdiv _ hf h
    have hne : L * g ≠ 0 := hg.symm ▸ mul_ne_zero hY hf0
    obtain ⟨hL, hg0⟩ := mul_ne_zero_iff.mp hne
    have hlt : g.degreeOf x < n := by
      apply_fun degreeOf x at hg
      rw [degreeOf_mul_eq hL hg0, degreeOf_mul_eq hY hf0, e] at hg
      omega
    have hr := congrArg r hg
    rw [map_mul, map_mul, hy, hl, h, ← hg] at hr
    exact hg0 (ih _ hlt hgP (mul_left_cancel₀ hL hr) rfl)

lemma degree_L {x y : σ} (h : x ≠ y) (a : K) :
    (X y : MvPolynomial σ K).degreeOf x < (X x - C a * X y).degreeOf x := by
  classical
  have hmem : Finsupp.single x 1 ∈ (X x - C a * X y).support := by
    have hne : Finsupp.single x 1 ≠ Finsupp.single y (1 : ℕ) := by
      intro he
      simpa [h.symm] using DFunLike.congr_fun he x
    simp [mem_support_iff, coeff_C_mul, coeff_X, Ne.symm hne]
  rw [degreeOf_X_of_ne h]
  apply Nat.succ_le_iff.mp
  simpa using monomial_le_degreeOf x hmem

lemma scale {w : σ → ℕ} {B : ℕ} (hf : Homog (fun i => (w i : ℝ)) (B : ℝ) f)
    (t : σ → K) (c : MvPolynomial σ K) :
    aeval (fun i => C (t i) * c ^ w i) f = C (aeval t f) * c ^ B := by
  rw [as_sum f, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have he : Finsupp.weight w m = B := Nat.cast_injective (R := ℝ) <| by
    rw [← ABC.Witt.weight_natCast]; exact hf m hm
  rw [aeval_monomial, aeval_monomial, map_mul, mul_assoc, algebraMap_eq]
  simp only [mul_pow, ← pow_mul, Finsupp.prod, Finset.prod_mul_distrib,
    map_prod, map_pow, mul_comm (w _), Finset.prod_pow_eq_pow_sum]
  rw [← he, Finsupp.weight_apply]
  rfl

lemma Expands.image_zero (hf : Expands L Y V f)
    {A : Type*} [CommRing A] [Algebra K A] (φ : MvPolynomial σ K →ₐ[K] A)
    (hv : ∀ f ∈ V, φ f = 0) : φ f = 0 := by
  induction hf with
  | zero => rw [map_zero]
  | node h _ _ ih₁ ih₂ => rw [map_add, map_add, map_mul, map_mul, hv _ h, ih₁, ih₂]; simp

variable {i : Fin 2 → σ}

lemma Expands.rename_mul {a : K}
    (hf : Expands (X (i 0) - C a * X (i 1)) (X (i 1)) V f)
    (q : MvPolynomial (Fin 2) K) :
    Expands (X (i 0) - C a * X (i 1)) (X (i 1)) V (rename i q * f) := by
  induction q using MvPolynomial.induction_on with
  | C c => rw [rename_C, C_mul' (p := f)]; exact hf.smul _
  | add _ _ ih jh => rw [map_add, add_mul]; exact ih.add jh
  | mul_X _ j ih =>
    rw [mul_comm _ (X j), map_mul, rename_X, mul_assoc]
    refine Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)) j
    · 
      convert ih.mul_L.add (ih.mul_Y.smul a) using 1
      rw [← C_mul']
      ring
    · exact ih.mul_Y

lemma dvd_diff (s : σ → MvPolynomial σ K) (h : ∀ i, L ∣ X i - s i)
    (g : MvPolynomial σ K) : L ∣ g - aeval s g := by
  induction g using MvPolynomial.induction_on with
  | C => rw [aeval_C, algebraMap_eq, sub_self]; exact dvd_zero _
  | add _ _ ih jh => rw [map_add, add_sub_add_comm]; exact dvd_add ih jh
  | mul_X g j ih =>
    rw [map_mul, aeval_X]
    convert dvd_add (dvd_mul_of_dvd_left ih (X j)) (dvd_mul_of_dvd_right (h j) (aeval s g)) using 1
    ring

theorem specialization
    (hi : i 0 ≠ i 1) (w : σ → ℕ) (hw : ∀ j, w (i j) = 1) (t : σ → K)
    (hy : t (i 1) ≠ 0)
    {B : ℕ} (hv : ∀ f ∈ V, Homog (fun j => (w j : ℝ)) (B : ℝ) f)
    (hd : ∀ g, (X (i 0) - C (t (i 0) / t (i 1)) * X (i 1)) * g ∈ V → X (i 1) * g ∈ V)
    (hne : f ≠ 0) (hf : f ∈ (rename i).range)
    (hspan : f ∈ Submodule.span (rename (R := K) i).range (V : Set _)) :
    ∃ g ∈ V, aeval t g ≠ 0 := by
  classical
  by_contra! hall
  let a := t (i 0) / t (i 1)
  let l : MvPolynomial σ K := X (i 0) - C a * X (i 1)
  let s (j) := if j = i 0 then C a * X (i 1) else X j
  let c : MvPolynomial σ K := X (i 1) * C ((t (i 1))⁻¹)
  let u (j) := C (t j) * c ^ w j
  let r := aeval (R := K) (fun j => if j = i 0 then X j else u j)

  have ux : u (i 0) = C a * X (i 1) := by
    unfold u; rw [hw, pow_one]; unfold a c; rw [div_eq_mul_inv, map_mul]; ring
  have uy : u (i 1) = X (i 1) := by
    unfold u; rw [hw, pow_one]; unfold c
    rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ hy, map_one, mul_one]
  have sx : s (i 0) = C a * X (i 1) := ite_eq_left rfl
  have sy : s (i 1) = X (i 1) := ite_eq_right hi.symm
  have rx : r (X (i 0)) = X (i 0) := by unfold r; rw [aeval_X, ite_eq_left rfl]
  have ry : r (X (i 1)) = X (i 1) := by unfold r; rw [aeval_X, ite_eq_right hi.symm, uy]
  have rl : r l = l := by
    have : r (C a) = C a := r.commutes a
    unfold l; rw [map_sub, rx, map_mul, this, ry]
  have sl : aeval s l = 0 := by
    unfold l; rw [map_sub, map_mul, aeval_X, aeval_X, aeval_C, algebraMap_eq, sx, sy, sub_self]
  have comp : (aeval s).comp r = aeval u := by
    ext1 j
    unfold r; rw [AlgHom.comp_apply, aeval_X, aeval_X]
    split
    · subst j; rw [aeval_X, sx, ux]
    · unfold u c; simp only [map_mul, aeval_C, algebraMap_eq, map_pow, aeval_X, sy]

  apply hne
  refine descent (Expands l (X (i 1)) V) r (degree_L hi a) (X_ne_zero _) ry rl ?_ ?_ ?_
  · intro g hg he
    have hs : aeval s g = 0 := by
      rw [← he, ← AlgHom.comp_apply, comp]
      exact hg.image_zero _ fun q hq => by rw [scale (hv q hq), hall q hq, map_zero, zero_mul]
    refine hg.divide hv (fun j => by positivity) hd s ?_ ?_ ?_ sl ?_ hs
    · intro j
      unfold s
      split
      · subst j
        exact (Homog.X (by simp only [hw])).C_mul a
      · exact Homog.X rfl
    · rw [aeval_X, sy]; exact X_ne_zero _
    · rw [aeval_X, sy]
      exact High.X (by simp [hw])
    · intro q hq
      rw [← sub_zero q, ← hq]
      apply dvd_diff
      intro j; unfold s
      split
      · subst j; exact dvd_refl _
      · simp
  · refine Submodule.span_induction (p := fun q _ => Expands l (X (i 1)) V q)
      (fun _ h => Expands.single h) Expands.zero
      (fun _ _ _ _ hf hg => hf.add hg) ?_ hspan
    rintro ⟨_, q, rfl⟩ _ _ h
    exact h.rename_mul q
  · have hr : r.comp (rename i) = rename i := by
      ext1 j
      rw [AlgHom.comp_apply, rename_X]
      exact Fin.cases rx (Fin.cases ry (fun k => Fin.elim0 k)) j
    obtain ⟨q, hq⟩ := hf
    change rename i q = f at hq
    rw [← hq, ← AlgHom.comp_apply, hr]

end OAI.NumberTheory.ABC.ValuationEffective.Line.Division
end
end

-- OAI.NumberTheory.ABC.Effective.Line.Denominator
section
noncomputable section

namespace OAI.NumberTheory.ABC.ValuationEffective.Line.Specialize

open ABC.Witt MvPolynomial ABC.Count ABC.Vanishing
variable {K : Type} [Field K]

section
variable {σ : Type} {w : σ → ℝ} {B d : ℝ}
variable {g h l : MvPolynomial σ K}

lemma low_factor (hl : Homog w d l) (hne : l ≠ 0) (hh : High w d (h - l))
    (hg : Low w B (h * g)) :
    Low w (B - d) g := by
  intro i hi
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ (Finsupp.weight w) ⟨i, hi⟩
  let m := Finsupp.weight w j
  let f := keep (fun k => Finsupp.weight w k = m) g
  have hf : Homog w m f := onSupp_keep _ g
  have hfne : f ≠ 0 := support_nonempty.mp ⟨j, mem_support_keep.mpr ⟨hj, rfl⟩⟩

  have hlf : Low w m g := hmin
  have high : High w m (g - f) := by
    intro k hk
    exact lt_of_le_of_ne (hlf.sub hf.low k hk) (Ne.symm (onSupp_sub_keep _ g k hk))
  apply le_trans _ (hlf i hi)
  rw [sub_le_iff_le_add']
  by_contra! hbound
  have hlhigh : High w (d + m) (l * f) := by
    rw [show l * f = h * g - (h - l) * g - l * (g - f) by ring]
    exact ((hg.high hbound).sub (hh.mul_low hlf)).sub (hl.low.mul_high high)
  exact mul_ne_zero hne hfne (hlhigh.eq_zero (hl.mul hf).deg)

lemma homog_factor (hl : Homog w d l) (hne : l ≠ 0)
    (hg : Homog w B (l * g)) : Homog w (B - d) g := by
  have low := low_factor hl hne (by simp) hg.low
  have neg := low_factor (hl.scaled (-1)) hne (by simp) (hg.scaled (-1)).low
  refine Homog.of ?_ low
  intro k hk
  have le := neg k hk
  simp only [ABC.Witt.weight_smul] at le
  linarith

end

variable {p s : ℕ} [Fact p.Prime] [NeZero s]


omit [Fact p.Prime] in
lemma homo_step {B : ℝ} {a : K} {g : WP (Fin 2) s K}
    (hg : Homog (wt p) B ((((X (0,0) : WP (Fin 2) s K)) - C a * ((X (1,0) : WP (Fin 2) s K))) * g)) :
    Homog (wt p) B (((X (1,0) : WP (Fin 2) s K)) * g) := by
  have hx : Homog (wt p) 1 ((X (0,0) : WP (Fin 2) s K)) := Homog.X (by simp [wt])
  have hy : Homog (wt p) 1 ((X (1,0) : WP (Fin 2) s K)) := Homog.X (by simp [wt])
  have hne : ((X (0,0) : WP (Fin 2) s K)) - C a * ((X (1,0) : WP (Fin 2) s K)) ≠ 0 := by
    intro eq
    apply_fun aeval (fun i => if i.1 = 0 then (1 : K) else 0) at eq
    simp at eq
  simpa using hy.mul (homog_factor (hx.sub (hy.C_mul a)) hne hg)

variable {a : K} {c : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K)}

lemma denominator (e : ℕ) :
    powX p e (pull c (((X (0,0) : WP (Fin 2) s K)) - C a * ((X (1,0) : WP (Fin 2) s K)))) =
      C (W.base (c 0 0) - a * W.base (c 1 0)) * ((X (0,0) : WP (Fin 2) s K)) ^ e +
      C (W.base (c 0 1) - a * W.base (c 1 1)) * ((X (1,0) : WP (Fin 2) s K)) := by
  rw [powX, waeval_pull, map_sub, map_mul, waeval_C, waeval_X, waeval_X]
  dsimp only
  rw [← W.base_apply, ← W.base_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_pow,
    W.base_map, base_wx, algebraMap_eq, map_sub]
  ring

lemma loss_step_aux {e : ℕ} (he : 0 < e)
    (ha : W.base (c 0 1) - a * W.base (c 1 1) ≠ 0)
    {w : Fin 2 × Fin s → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hx : 0 < w (0, 0)) (hy : w (1, 0) = 0)
    {g : WP (Fin 2) s K} {B : ℝ}
    (hg : Low w B (powX p e (pull c ((((X (0,0) : WP (Fin 2) s K)) - C a * ((X (1,0) : WP (Fin 2) s K))) * g)))) :
    Low w B (powX p e (pull c (((X (1,0) : WP (Fin 2) s K)) * g))) := by
  rw [map_mul, map_mul, denominator] at hg
  have hl : Homog w 0 (C (W.base (c 0 1) - a * W.base (c 1 1)) * ((X (1,0) : WP (Fin 2) s K))) :=
    (Homog.X hy).C_mul _
  rw [map_mul, map_mul]
  refine Low.mul_left ?_ hw
  rw [← sub_zero B]
  refine low_factor hl (mul_ne_zero (C_ne_zero.mpr ha) (X_ne_zero _)) ?_ hg
  rw [add_sub_cancel_right]
  have hxpow : High w 0 (((X (0,0) : WP (Fin 2) s K)) ^ e) := by simpa using (High.X (R := K) hx).pow he
  exact hxpow.C_mul _

lemma loss_step {ι : Type}
    {c : ι → Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K)}
    (ha : ∀ i, W.base (c i 0 1) - a * W.base (c i 1 1) ≠ 0)
    {g : WP (Fin 2) s K} {ε D L : ℝ}
    (hg : Loss p ε D L c ((((X (0,0) : WP (Fin 2) s K)) - C a * ((X (1,0) : WP (Fin 2) s K))) * g)) :
    Loss p ε D L c (((X (1,0) : WP (Fin 2) s K)) * g) := by
  intro i
  constructor
  · rw [← powX_one (p := p) (pull (c i) _)]
    refine loss_step_aux Nat.one_pos (ha i) xWt_nonneg
      (by simp [xWt, wt]) (by simp [xWt]) ?_
    rw [powX_one]
    exact (hg i).1
  · intro e he hep
    exact loss_step_aux he (ha i) xBase_nonneg (by simp [xBase]) (by simp [xBase])
      ((hg i).2 _ he hep)

end OAI.NumberTheory.ABC.ValuationEffective.Line.Specialize
end
end

-- OAI.NumberTheory.ABC.Effective.Line.Specialization
section
noncomputable section

namespace OAI.NumberTheory.ABC.ValuationEffective.Line.Specialize

open ABC.Witt ABC.Vanishing ABC.Count MvPolynomial Filter

variable {K : Type} [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
  {c : Fin 3 → Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K)}
  {ε : ℝ} {T : ℕ}



variable (c ε) in

def forms (B D L : ℕ) : Submodule K (WP (Fin 2) s K) := {
  carrier := {f | Homog (wt p) B f ∧ Loss p ε D L c f}
  zero_mem' := ⟨Homog.zero, Loss.zero⟩, add_mem' h g := ⟨h.1.add g.1, Loss.add h.2 g.2⟩
  smul_mem' a _ h := ⟨h.1.smul a, by rw [← C_mul']; exact Loss.mul_left h.2 _⟩ }

variable {B D L : ℕ} {f : WP (Fin 2) s K}

omit [Fact p.Prime] in
lemma Y_base : ((X (1, 0) : (WP (Fin 2) s K))) ∈ (Span.base (Fin 2) s K) :=
  ⟨X 1, rename_X _ _⟩

omit [Fact p.Prime] in
lemma Y_deg (r : ℕ) : Homog (wt p) r (((X (1, 0) : (WP (Fin 2) s K)))^r) := by
  have h : Homog (wt p) 1 ((X (1, 0) : (WP (Fin 2) s K))) := Homog.X (by simp [wt])
  simpa only [mul_one] using h.pow r

lemma product {l : List (WP (Fin 2) s K)} {n : ℕ} (hn : n ≤ l.length)
    (h : ∀ g ∈ l, g ∈ forms c ε B D L) :
    l.prod ∈ forms c ε (l.length * B) (n * D) (n * L) := by
  constructor
  · clear hn n
    induction l with
    | nil =>
      rw [List.prod_nil, List.length_nil, zero_mul, Nat.cast_zero]
      exact Homog.one rfl
    | cons g l ih =>
      rw [List.forall_mem_cons] at h
      rw [List.prod_cons, List.length_cons, add_comm _ 1, add_mul, one_mul, Nat.cast_add]
      exact h.1.1.mul (ih h.2)
  · rw [Nat.cast_mul, Nat.cast_mul]
    exact Loss.list_prod_of_le (fun g hg => (h g hg).2) hn

lemma pad {d : ℕ} (h : f ∈ forms c ε d D L) (hd : d ≤ B) :
    ((X (1, 0) : (WP (Fin 2) s K))) ^ B * f ∈ Submodule.span (Span.base (Fin 2) s K) (forms c ε B D L : Set (WP (Fin 2) s K)) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hd
  rw [hr]
  have hm : ((X (1, 0) : (WP (Fin 2) s K))) ^ r * f ∈ forms c ε (d + r) D L := by
    refine ⟨?_, Loss.mul_left h.2 _⟩
    rw [Nat.cast_add, add_comm]
    exact (Y_deg r).mul h.1
  rw [pow_add, mul_assoc]
  exact Submodule.smul_mem _
    (⟨((X (1, 0) : (WP (Fin 2) s K))) ^ d, pow_mem Y_base d⟩ : (Span.base (Fin 2) s K)) (Submodule.subset_span hm)

def slot (p : ℕ) (i : Fin 2 × Fin s) := p ^ i.2.val

omit [NeZero s] [Fact p.Prime] in
lemma slot_cast : (fun i : Fin 2 × Fin s => (slot p i : ℝ)) = wt p :=
  funext fun _ => Nat.cast_pow _ _

lemma generator [CharP K p]
    (hc : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K), c i * d = 1)
    (hf : f ∈ forms c ε (T * ((p ^ (s - 1) : ℕ))) ((T+2) * ((p ^ (s - 1) : ℕ))) ((p ^ (s - 1) : ℕ)))
    (m : Fin 2 × Fin s →₀ ℕ) (hm : Finsupp.weight (wt p) m ≤ (p : ℝ) ^ (s-1))
    (j : Fin 2 × Fin s) :
    ∃ n : ℕ, ((X (1, 0) : (WP (Fin 2) s K))) ^ n * X j ^ (p ^ (s-1-j.2.val)) * invDeriv p m f ∈
      forms c ε ((T+1) * ((p ^ (s - 1) : ℕ))) ((T+2) * ((p ^ (s - 1) : ℕ))) (2*((p ^ (s - 1) : ℕ))) := by
  refine ⟨Finsupp.weight (slot p) m, ?_, ?_⟩
  · have hpow : Homog (wt p) ((p ^ (s - 1) : ℕ)) ((X j : (WP (Fin 2) s K)) ^ (p ^ (s-1-j.2.val))) := by
      have hx : Homog (wt p) ((p : ℝ) ^ j.2.val) (X j : (WP (Fin 2) s K)) := Homog.X rfl
      have hh := hx.pow (p ^ (s-1-j.2.val))
      rw [Nat.cast_pow, ← pow_add, Nat.sub_add_cancel (by omega)] at hh
      simpa only [Nat.cast_pow] using hh
    convert ((Y_deg _).mul hpow).mul (hf.1.invDeriv m) using 1
    rw [← ABC.Witt.weight_natCast, slot_cast]
    push_cast
    ring
  · exact Loss.mul_left ((hf.2.invDeriv hc m).mono (by push_cast; linarith only [hm])) _

lemma exists_base [CharP K p] [PerfectRing K p]
    (hs : Span.Identity (Fin 2) s T p)
    (hc : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K), c i * d = 1)
    (hf : f ∈ forms c ε (T * ((p ^ (s - 1) : ℕ))) ((T+2) * ((p ^ (s - 1) : ℕ))) ((p ^ (s - 1) : ℕ))) (hne : f ≠ 0) :
    ∃ (n : ℕ) (g : (WP (Fin 2) s K)), let b := p^n * ((T+2) * ((p ^ (s - 1) : ℕ)))
      g ≠ 0 ∧ g ∈ (Span.base (Fin 2) s K) ∧
      g ∈ Submodule.span (Span.base (Fin 2) s K) (forms c ε b b (p^n * (2*((p ^ (s - 1) : ℕ)))) : Set (WP (Fin 2) s K)) := by
  obtain ⟨n, g, hg, hgbase, hgspan⟩ :=
    hs 1 _ hne (by simpa only [Nat.cast_mul, Nat.cast_pow] using hf.1.deg)
      (generator hc hf) (T+1)
  let b := p^n * ((T+2) * ((p ^ (s - 1) : ℕ)))
  refine ⟨n, ((X (1, 0) : (WP (Fin 2) s K)))^b * g, mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) hg,
    mul_mem (pow_mem Y_base _) hgbase, ?_⟩
  refine Submodule.span_induction (p := fun h _ =>
    ((X (1, 0) : (WP (Fin 2) s K)))^b * h ∈ Submodule.span (Span.base (Fin 2) s K) (forms c ε b b (p^n * (2*((p ^ (s - 1) : ℕ)))) : Set (WP (Fin 2) s K)))
    ?_ ?_ ?_ ?_ hgspan
  · rintro _ ⟨l, hl, hlo, hhi, rfl⟩
    exact pad (product hlo hl) (by
      unfold b
      rw [← mul_assoc, mul_comm _ (T+1), ← mul_assoc, mul_comm _ (T+2)]
      exact Nat.mul_le_mul_right _ hhi)
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro _ _ _ _ hx hy
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  · intro a _ _ hx
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ a hx

lemma nonvanishing_of_base
    (z : Fin 2 → ABC.Witt.W p s K) (hz : W.base (z 1) ≠ 0)
    (ha : ∀ i, W.base (c i 0 1) -
      W.base (z 0) / W.base (z 1) * W.base (c i 1 1) ≠ 0)
    (hne : f ≠ 0) (hf : f ∈ (Span.base (Fin 2) s K))
    (hspan : f ∈ Submodule.span (Span.base (Fin 2) s K) (forms c ε B D L : Set (WP (Fin 2) s K))) :
    ∃ g ∈ forms c ε B D L, waeval z g ≠ 0 := by
  refine Division.specialization (i := fun i => (i, 0)) (B := B)
    (by simp) (slot p) (by simp [slot]) _ hz ?_ ?_ hne hf hspan
  · rw [slot_cast]
    exact fun _ h => h.1
  · exact fun _ h => ⟨homo_step h.1, loss_step ha h.2⟩

lemma conclude [CharP K p] [PerfectRing K p]
    (count : AuxBound) (span : Span.Identity (Fin 2) s T p) (restore : Restore)
    (hε : 0 < ε) (hε' : ε ≤ 1/100)
    (hlog : 40 ≤ ε * Real.log s) (hs : 2 ≤ s) (hT : s^6 ≤ T)
    (hc : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K), c i * d = 1)
    (z : Fin 2 → ABC.Witt.W p s K) (hz : W.base (z 1) ≠ 0)
    (ha : ∀ i, W.base (c i 0 1) -
      W.base (z 0) / W.base (z 1) * W.base (c i 1 1) ≠ 0) :
    ∃ g, TargetGood ε (↑(T+2 : ℕ) * (p : ℝ) ^ (s-1)) c g ∧ waeval z g ≠ 0 := by
  have hcast : ((T * ((p ^ (s - 1) : ℕ)) : ℕ) : ℝ) = T * (p : ℝ) ^ (s-1) := by simp
  obtain ⟨q, hq, hhomog, hstrong⟩ :=
    count hcast (le_trans (by norm_num) hlog) hs hT hε hε' c
  have hforms : q ∈ forms c ε (T * ((p ^ (s - 1) : ℕ))) ((T+2)*((p ^ (s - 1) : ℕ))) ((p ^ (s - 1) : ℕ)) := by
    refine ⟨hhomog, ?_⟩
    have loss : Loss p ε (T * ((p ^ (s - 1) : ℕ)) : ℕ) 0 c q := fun i => start_loss (hstrong i)
    rw [add_mul, Nat.cast_add, Nat.cast_mul 2, Nat.cast_ofNat]
    simpa only [zero_add] using loss.raise hε.le (Nat.cast_nonneg ((p ^ (s - 1) : ℕ)))
  obtain ⟨n, h, hne, hb, hspan⟩ := exists_base span hc hforms hq
  obtain ⟨g, ⟨hg, hl⟩, heval⟩ := nonvanishing_of_base z hz ha hne hb hspan
  have hnum : 12 * (s : ℝ) ≤ ε * (T+2 : ℕ) := calc
    _ ≤ (ε * (s : ℝ)) * s := mul_le_mul_of_nonneg_right
      ((by norm_num : (12 : ℝ) ≤ 40).trans (hlog.trans
        (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) hε.le))) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, ← sq]
      apply mul_le_mul_of_nonneg_left _ hε.le
      exact_mod_cast le_trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 6))
        (hT.trans (Nat.le_add_right T 2))
  apply restore (n := n) hnum hc _ _ heval
  · simpa only [Nat.cast_mul, Nat.cast_pow] using hg.deg
  · simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hl

theorem reduction (count : AuxBound)
    (span : ∀ s T : ℕ, ∀ [NeZero s],
      ∀ᶠ p in atTop, Span.Identity (Fin 2) s T p)
    (restore : Restore) :
    Nonvanishing := by
  intro ε s T _ hε hε' hlog hs hT
  obtain ⟨T, rfl⟩ : ∃ t, T = t + 2 := ⟨T-2, by omega⟩
  filter_upwards [span s T] with p hp
  intro _ K _ _ _ c hc x y hy ha
  exact conclude count hp restore hε hε' hlog hs (by omega) hc ![x,y] hy ha

end OAI.NumberTheory.ABC.ValuationEffective.Line.Specialize
end
end

-- OAI.NumberTheory.ABC.Effective.Line.Nonvanishing
section
namespace OAI.NumberTheory.ABC.ValuationEffective.Line

theorem nonvanishing : Nonvanishing := by
  refine Specialize.reduction ABC.Count.auxBound ?_ restore
  intro s T _
  exact (derivativeBound (Valued.estimate Root.comparison) (Fin 2) s T).mono
    (fun _ h => Span.identity h)

end OAI.NumberTheory.ABC.ValuationEffective.Line
end
