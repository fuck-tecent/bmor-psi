import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Hasse
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14LogData
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Reduction
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Exp
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14.
-- Adapted for the Goldbach module layout and strict checks.

-- PadicLogarithms.Trial
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open Filter
open Real (exp)
open Box

variable {I : Type} [Fintype I]

structure Trial (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ ℂ) (d : I →₀ ℕ) where
  logData : LogData K I
  independent : ∀ e : I → ℤ, ∏ i, logData.alpha i ^ e i = 1 → e = 0
  z : I → ℂ_[p]
  tau : qbar →+* ℂ_[p]
  small (i : I) : ‖z i‖ < ((p : ℝ)^4)⁻¹
  exp_z (i : I) : NormedSpace.exp (z i) = tau (logData.alpha i)
  b : ℕ → ℝ
  tendsto_b : Tendsto b atTop atTop
  f : ℕ → Box d → ℤ
  f_ne (m) : f m ≠ 0
  f_zero (m) : f m 0 = 0
  f_bound (m u) : ‖f m u‖ ≤ exp (b m)
  tiny (C : ℝ) : ∀ᶠ m in atTop, ‖(fun i => (f m i : ℂ_[p])) ⬝ᵥ pt d z‖ ≤ exp (-(C * b m))

namespace Trial

variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ ℂ} {d : I →₀ ℕ}
variable (T : Trial p K d)

def row (R : Type) [CommRing R] (m : ℕ) : Box d → R := fun i => T.f m i

lemma row_apply (R : Type) [CommRing R] (m : ℕ) (i : Box d) :
    T.row R m i = T.f m i := rfl

lemma map_row {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) (i : Box d) :
    f (T.row R m i) = T.row S m i := by simp [row_apply]

lemma row_ne (R : Type) [CommRing R] [CharZero R] (m : ℕ) : T.row R m ≠ 0 := by
  intro h
  apply T.f_ne
  ext i; simpa [row_apply] using congrFun h i

@[simp] lemma row_zero (R : Type) [CommRing R] (m : ℕ) : T.row R m 0 = 0 := by
  simp [row_apply, f_zero]

def P := (rep d).period T.logData

include hp in
private lemma radius_le : ((p : ℝ)^4)⁻¹ ≤ PadicComplex.expRadius p := by
  refine le_trans ?_ (PadicComplex.inv_p_le_expRadius p)
  have : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  exact inv_anti₀ (by positivity) (le_self_pow₀ this.le (by decide))

lemma norm_z_lt_one (i : I) : ‖T.z i‖ < 1 :=
  (T.small i).trans (radius_le.trans_lt (PadicComplex.expRadius_lt_one p))

lemma exists_split (n : ℕ) (hn : n.Coprime p) :
    ∃ S : T.logData.Split p n, S.tau = T.tau ∧ S.ell = T.z := by
  have : NeZero n := by
    refine ⟨fun h => ?_⟩
    subst n; exact hp.out.ne_one (by simpa using hn)
  have hnorm : ‖(n : ℂ_[p])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
      Padic.norm_natCast_eq_one_iff]
    exact hn.symm
  suffices h : ∀ i, ∃ s, T.tau (T.logData.root n i) =
      NormedSpace.exp (T.z i / n) * T.tau (tateChar n s) by
    choose shift hs using h
    exact ⟨⟨_, _, shift, T.small, T.exp_z, hs, hn⟩, rfl, rfl⟩
  intro i
  have hi : ‖T.z i / (n : ℂ_[p])‖ < PadicComplex.expRadius p := by
    rw [norm_div, hnorm, div_one]; exact (T.small i).trans_le radius_le
  have h : (T.tau (T.logData.root n i) / NormedSpace.exp (T.z i / n)) ^ n = 1 := by
    rw [div_pow, ← PadicComplex.LogTheory.exp_nat_mul hi, ← map_pow,
      mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n), LogData.root_pow, exp_z]
    simp
  obtain ⟨s, -, hs⟩ := ((isPrimitiveRoot_tateRoot n).map_of_injective
    T.tau.injective).eq_pow_of_pow_eq_one h
  exact ⟨s, by rw [tateChar_natCast, map_pow, hs,
    mul_div_cancel₀ _ (PadicComplex.exp_ne_zero hi)]⟩

private lemma exists_log (a : I → ℂ_[p]) (ha : ∀ i, IsAlgebraic ℚ (a i)) (hn : ∀ i, a i ≠ 0) :
    ∃ (K : IntermediateField ℚ ℂ), NumberField K ∧
      ∃ (L : LogData K I) (tau : qbar →+* ℂ_[p]), ∀ i, tau (L.alpha i) = a i := by
  let F := algebraicClosure ℚ ℂ_[p]
  have : IsAlgClosure ℚ F := algebraicClosure.isAlgClosure ..
  let e := IsAlgClosure.equiv ℚ qbar F
  let tau := (F.val.comp e.toAlgHom).toRingHom
  let α (i : I) := e.symm ⟨_, mem_algebraicClosure_iff.mpr (ha i)⟩
  have he (i : I) : tau (α i) = a i :=
    congrArg Subtype.val (e.apply_symm_apply _)
  let K := IntermediateField.adjoin ℚ (Set.range (fun i => (α i : ℂ)))
  have hK : FiniteDimensional ℚ K := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨i, rfl⟩
    exact (α i).property
  refine ⟨K, @NumberField.mk _ _ _ hK, ⟨α, ?_, fun i => Complex.log (α i), ?_⟩, tau, he⟩
  · exact fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  · intro i; refine Complex.exp_log fun h => hn i ?_
    have : α i = 0 := Subtype.ext h
    rw [← he, this, map_zero]

open MvPolynomial

private lemma bad_step [Nonempty I] (z : I → ℂ_[p]) (hz : ∀ i, ‖z i‖ ≤ 1) (k : ℕ)
    (h : ∀ C : ℝ, 0 < C → ∃ H : ℝ, 2 ≤ H ∧ ∃ A : MvPolynomial I ℤ, A ≠ 0 ∧
      A.totalDegree ≤ k ∧ (∀ m, ‖A.coeff m‖ ≤ H) ∧ ‖aeval z A‖ < H ^ (-C))
    (r : ℝ) (hr : 0 < r) :
    ∃ b : ℝ, r ≤ b ∧ ∃ f : Box (cube I (k+1)) → ℤ, f ≠ 0 ∧ f 0 = 0 ∧
      (∀ u, ‖f u‖ ≤ exp b) ∧ ‖(fun i => (f i : ℂ_[p])) ⬝ᵥ pt _ z‖ ≤ exp (-(r*b)) := by
  classical
  let s := 1 + r / Real.log 2
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : 1 ≤ s := le_add_of_nonneg_right (by positivity)
  obtain ⟨H, hH, A, hA, hd, ha, hv⟩ := h (r * s) (by positivity)
  have hH' : 0 < H := by linarith
  have hl := Real.log_le_log (by norm_num) hH
  let i : I := Classical.ofNonempty
  have hdeg : totalDegree (X i * A) ≤ k + 1 := by
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_X, add_comm]
    omega
  let f (u : Box (cube I (k+1))) := coeff u.val (X i * A)
  have hf : poly f = X i * A := poly_coeff_cube hdeg
  refine ⟨s * Real.log H, ?_, f, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ s))
    unfold s; rw [add_mul, div_mul_cancel₀ _ h2.ne']
    linarith
  · intro h0
    apply mul_ne_zero (X_ne_zero i) hA
    rw [← hf, h0]
    simp [poly]
  · simp [f, coeff_X_mul_apply]
  · intro u
    have : H ≤ exp (s * Real.log H) := by
      rw [← Real.log_le_iff_le_exp hH']
      exact le_mul_of_one_le_left (by linarith) hs
    unfold f; rw [coeff_X_mul_apply]
    split
    · exact (ha _).trans this
    · rw [norm_zero]; positivity
  · have he : aeval z (poly f) = (fun i => (f i : ℂ_[p])) ⬝ᵥ pt _ z := by
      simpa using! eval₂Hom_poly f (algebraMap ℤ ℂ_[p]) z
    rw [← he, hf, map_mul, aeval_X, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hz i)).trans (hv.le.trans ?_)
    rw [Real.rpow_def_of_pos hH', mul_comm, neg_mul, mul_assoc]

end Trial

theorem localLaw_of_no_trial
    (h : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ ℂ) [NumberField K]
        (I : Type) [Fintype I] [DecidableEq I] (d : I →₀ ℕ) [Nontrivial (Box d)],
        Trial p K d → False) :
    LocalLaw := by
  intro p hp s hs a ha hsmall hind k _
  by_contra! hbad
  have hrad i := (hsmall i).trans_le Trial.radius_le
  have hn (i) : a i ≠ 0 := by
    have := (hrad i).trans (PadicComplex.expRadius_lt_one p)
    intro he; simp [he] at this
  obtain ⟨K, hK, L, tau, he⟩ := Trial.exists_log a ha hn
  let z := PadicComplex.log ∘ a
  have hz (i) : ‖z i‖ < ((p : ℝ) ^ 4)⁻¹ :=
    (PadicComplex.norm_log (hrad i)).trans_lt (hsmall i)
  have hz' (i) : ‖z i‖ ≤ 1 :=
    (hz i).le.trans (Trial.radius_le.trans (PadicComplex.expRadius_lt_one p).le)
  have : NeZero s := ⟨hs.ne'⟩
  choose b hb f hf hf0 hfbd hv using
    (fun m : ℕ => Trial.bad_step z hz' k hbad (m+1) (by positivity))
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  refine h p K _ (cube _ (k+1)) ⟨L, ?_, z, tau, hz, ?_, b, tendsto_atTop_mono hb hlim,
    f, hf, hf0, hfbd, ?_⟩
  · intro e heq
    apply hind
    simpa only [map_prod, map_zpow₀, he, map_one] using congrArg tau heq
  · intro i; rw [he]; exact PadicComplex.exp_log (hrad i)
  · intro C
    filter_upwards [hlim.eventually (eventually_ge_atTop C)] with m hm
    exact (hv m).trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hm
      (le_trans (by positivity) (hb m)))))

end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

-- PadicLogarithms.Horizontal
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open Filter Matrix Box
open Real (exp)

section Cast

variable {A B : Type}

def ivec (R : Type) [CommRing R] : (B → ℤ) →+ (B → R) where
  toFun v i := v i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

variable (R : Type) [CommRing R]

lemma ivec_apply (v : B → ℤ) (i : B) : ivec R v i = v i := rfl

lemma ivec_int (v : B → ℤ) : ivec ℤ v = v := by ext; simp [ivec_apply]

lemma ivec_single [DecidableEq B] (i : B) (x : ℤ) :
    ivec R (Pi.single i x) = Pi.single i (x : R) := by
  ext j
  by_cases h : j = i <;> simp [ivec_apply, h]

lemma ivec_dot [Fintype B] (x y : B → ℤ) :
    ivec R x ⬝ᵥ ivec R y = (x ⬝ᵥ y : ℤ) := by
  simp [ivec_apply, dotProduct]

lemma ivec_mulVec [Fintype B] (M : Matrix A B ℤ) (x : B → ℤ) :
    ivec R (M *ᵥ x) = M.map (Int.castRingHom R) *ᵥ ivec R x :=
  funext ((Int.castRingHom R).map_mulVec M x)

variable {R} [Fintype B]

def Kills (W : Submodule ℤ (B → ℤ)) (f : B → R) : Prop :=
  ∀ x ∈ W, f ⬝ᵥ ivec R x = 0

lemma kills_ivec (W : Submodule ℤ (B → ℤ)) (f : B → ℤ)
    (h : ∀ x ∈ W, f ⬝ᵥ x = 0) : Kills W (ivec R f) :=
  fun x hx => by rw [ivec_dot, h x hx, Int.cast_zero]

end Cast

namespace Trial

def tail : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

instance : tail.NeBot := by unfold tail; infer_instance

lemma tail_le : tail ≤ atTop := Ultrafilter.of_le atTop

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ}
  {I : Type} [Fintype I] {d : I →₀ ℕ}
variable (T : Trial p K d)

lemma tail_b : Tendsto T.b tail atTop := T.tendsto_b.mono_left tail_le

private lemma absorb (A C : ℝ) :
    ∀ᶠ m in tail, A * exp (-((C+1)*T.b m)) ≤ exp (-(C*T.b m)) := by
  filter_upwards [(Real.tendsto_exp_atTop.comp T.tail_b).eventually
    (eventually_ge_atTop A)] with m hm
  apply le_trans (mul_le_mul_of_nonneg_right (show A ≤ exp (T.b m) from hm) (Real.exp_pos _).le)
  rw [← Real.exp_add, add_mul]
  exact le_of_eq (congrArg exp (by ring))

def horizontal : Submodule ℂ (Box d → ℂ) :=
  { add_mem' {x y} hx hy C := by
      filter_upwards [hx (C+1), hy (C+1), T.absorb 2 C] with m hm hn hb
      rw [mulVec_add, dotProduct_add]
      exact (norm_add_le _ _).trans ((add_le_add hm hn).trans (by rwa [← two_mul]))
    carrier := {x | ∀ C, ∀ᶠ m in tail, ‖T.row ℂ m ⬝ᵥ T.P.val *ᵥ x‖ ≤ exp (-(C*T.b m))}
    zero_mem' _ := Eventually.of_forall fun _ => by simpa using (Real.exp_pos _).le
    smul_mem' c x hx C := by
      filter_upwards [hx (C+1), T.absorb ‖c‖ C] with m hm hb
      rw [mulVec_smul, dotProduct_smul, norm_smul]
      exact (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans hb }

def W : Submodule ℤ (Box d → ℤ) :=
  Submodule.comap (ivec ℂ).toIntLinearMap (T.horizontal.restrictScalars ℤ)

lemma mem_W (x : Box d → ℤ) : x ∈ T.W ↔
    ∀ C, ∀ᶠ m in tail, ‖T.row ℂ m ⬝ᵥ T.P.val *ᵥ ivec ℂ x‖ ≤ exp (-(C*T.b m)) := Iff.rfl

lemma separation {x : Box d → ℤ} (hx : x ∉ T.W) :
    ∃ C, ∀ᶠ m in tail, exp (-(C*T.b m)) ≤ ‖T.row ℂ m ⬝ᵥ T.P.val *ᵥ ivec ℂ x‖ := by
  rw [mem_W, not_forall] at hx
  obtain ⟨C, h⟩ := hx
  unfold tail at h
  exact ⟨C, (Ultrafilter.eventually_not.mpr h).mono fun m hm => (not_le.mp hm).le⟩

def Stable : Prop :=
  ∃ s t : Set ℤ, s.Infinite ∧ t.Infinite ∧
    ∀ c ∈ s, ∀ a : I → ℤ, (∀ i, a i ∈ t) →
      ∀ x ∈ T.W, raw d c a *ᵥ x ∈ T.W

variable {T} {R : Type} [CommRing R] [IsDomain R] [CharZero R]

lemma Stable.kills_raw (h : T.Stable) {f : Box d → R} (hf : Kills T.W f)
    (c : R) (a : I → R) : Kills T.W (f ᵥ* raw d c a) := by
  obtain ⟨s, t, hs, ht, hw⟩ := h
  intro x hx
  rw [← dotProduct_mulVec]
  have hi : Function.Injective (Int.castRingHom R) := Int.cast_injective
  refine dot_raw_eq_zero (hs.image hi.injOn) (ht.image hi.injOn) ?_ c a
  rintro _ ⟨c, hc, rfl⟩ a ha
  choose b hb hb' using ha
  rw [← funext hb', ← map_raw, ← ivec_mulVec]
  exact hf _ (hw c hc b hb x hx)

lemma Stable.kills_mat (h : T.Stable) {f : Box d → R} (hf : Kills T.W f)
    (c : Rˣ) (a : I → R) : Kills T.W (f ᵥ* (rep d).mat c a) := by
  intro x hx
  rw [mat_eq, vecMul_smul, smul_dotProduct, h.kills_raw hf _ _ _ hx, smul_zero]

private lemma Stable.inverse_mem (h : T.Stable) {x : Box d → ℤ} (hx : x ∈ T.W) :
    (T.P⁻¹).val *ᵥ ivec ℂ x ∈ T.horizontal := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro f hf
  obtain ⟨v, rfl⟩ := (dotProductEquiv ℂ (Box d)).surjective f
  have hv : Kills T.W v := fun y hy => (Submodule.mem_dualAnnihilator _).mp hf _ hy
  change v ⬝ᵥ _ = 0
  rw [dotProduct_mulVec, P, AffRep.period, AffRep.inv_gl, AffRep.val_gl]
  exact h.kills_mat hv _ _ _ hx

private lemma Stable.eventually_dot_eq_zero (h : T.Stable) {x : Box d → ℤ} (hx : x ∈ T.W) :
    ∀ᶠ m in tail, T.f m ⬝ᵥ x = 0 := by
  filter_upwards [h.inverse_mem hx 1, T.tail_b.eventually (eventually_gt_atTop 0)] with m hm hb
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec, show T.row ℂ m = ivec ℂ (T.f m) by rfl,
    ivec_dot, one_mul, Complex.norm_intCast] at hm
  have hlt := hm.trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb))
  by_contra hn
  apply hlt.not_ge
  exact_mod_cast Int.one_le_abs hn

lemma Stable.eventually_kills (h : T.Stable) :
    ∀ᶠ m in tail, ∀ x ∈ T.W, T.f m ⬝ᵥ x = 0 := by
  obtain ⟨s, hs⟩ := isNoetherian_def.mp inferInstance T.W
  have : ∀ᶠ m in tail, ∀ x : s, T.f m ⬝ᵥ x.val = 0 :=
    eventually_all.mpr fun x =>
      h.eventually_dot_eq_zero (hs ▸ Submodule.subset_span x.property)
  filter_upwards [this] with m hm
  rw [← hs]
  change Submodule.span ℤ _ ≤ LinearMap.ker (dotProductEquiv ℤ (Box d) (T.f m))
  exact Submodule.span_le.mpr fun x hx => hm ⟨x, hx⟩

lemma Stable.zero_coord (h : T.Stable) {x : Box d → ℤ} (hx : x ∈ T.W) : x 0 = 0 := by
  obtain ⟨m, hm⟩ := h.eventually_kills.exists
  have hf : Kills T.W (T.f m) := fun y hy => by rw [ivec_int]; exact hm _ hy
  by_contra hn
  apply T.f_ne m
  apply eq_zero_of_pt
  intro a
  have := h.kills_raw hf 0 a x hx
  rw [ivec_int, ← dotProduct_mulVec, raw_const, dotProduct_smul, smul_eq_mul] at this
  exact (mul_eq_zero.mp this).resolve_left hn

variable (T)

def zap : (Box d → ℤ) →ₗ[ℤ] (Box d → ℤ) :=
  LinearMap.id - (LinearMap.single ℤ (fun _ : Box d => ℤ) 0).comp (LinearMap.proj 0)

def W' : Submodule ℤ (Box d → ℤ) := T.W.comap zap

lemma mem_W' (x : Box d → ℤ) : x ∈ T.W' ↔ x - Pi.single 0 (x 0) ∈ T.W := Iff.rfl

lemma single_mem_W' (a : ℤ) : Pi.single 0 a ∈ T.W' := by simp [mem_W']

variable {T}

lemma Stable.W_le_W' (h : T.Stable) : T.W ≤ T.W' := by
  intro x hx
  simpa [mem_W', h.zero_coord hx] using hx

omit [IsDomain R] [CharZero R] in
lemma Stable.kills_W'_iff (h : T.Stable) (f : Box d → R) :
    Kills T.W' f ↔ Kills T.W f ∧ f 0 = 0 := by
  constructor
  · intro hf
    exact ⟨fun x hx => hf _ (h.W_le_W' hx),
      by simpa [ivec_single] using hf _ (T.single_mem_W' 1)⟩
  · rintro ⟨hf, h0⟩ x hx
    simpa [ivec_single, h0] using hf _ ((T.mem_W' x).mp hx)

omit [IsDomain R] [CharZero R] in
lemma Stable.kills_W'_zap (h : T.Stable) {f : Box d → R} (hf : Kills T.W f) :
    Kills T.W' (f - Pi.single 0 (f 0)) := by
  rw [h.kills_W'_iff]
  refine ⟨fun x hx => ?_, by simp⟩
  rw [sub_dotProduct, hf x hx, single_dotProduct, ivec_apply, h.zero_coord hx]
  simp

lemma Stable.kills_W'_mat (h : T.Stable) {f : Box d → R}
    (hf : Kills T.W' f) (c : Rˣ) :
    Kills T.W' (f ᵥ* (rep d).mat c 0) := by
  rw [h.kills_W'_iff] at *
  refine ⟨h.kills_mat hf.1 _ _, ?_⟩
  rw [mat_eq, raw_diag, vecMul_smul, Pi.smul_apply, vecMul_diagonal, hf.2, zero_mul, smul_zero]

lemma Stable.exists_nonzero_kills (h : T.Stable) :
    ∃ f : Box d → ℂ, f ≠ 0 ∧ Kills T.W' f := by
  obtain ⟨m, hm⟩ := h.eventually_kills.exists
  exact ⟨T.row ℂ m, T.row_ne ℂ m, (h.kills_W'_iff _).mpr
    ⟨kills_ivec _ _ hm, T.row_zero _ _⟩⟩

variable (T)

lemma free_W' : Module.Free ℤ ((Box d → ℤ) ⧸ T.W') := by
  let f := (T.horizontal.mkQ.toAddMonoidHom.comp
    ((ivec ℂ).comp zap.toAddMonoidHom)).toIntLinearMap
  have hf : T.W' = LinearMap.ker f := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero T.horizontal (x := ivec ℂ (zap x))).symm
  rw [hf]
  have : Module.IsTorsionFree ℤ ((Box d → ℂ) ⧸ T.horizontal) := Module.IsTorsionFree.trans ℂ
  have : Module.Free ℤ (LinearMap.range f) := Module.free_of_finite_type_torsion_free'
  exact Module.Free.of_equiv f.quotKerEquivRange.symm

end Trial

section Frame

variable {B : Type} [Fintype B] [DecidableEq B] {W : Submodule ℤ (B → ℤ)} {r : ℕ}

structure Frame (W : Submodule ℤ (B → ℤ)) (r : ℕ) where
  proj : Matrix (Fin r) B ℤ
  lift : Matrix B (Fin r) ℤ
  proj_lift : proj * lift = 1
  ker (x) : proj *ᵥ x = 0 ↔ x ∈ W

lemma Frame.exists_of_free (W : Submodule ℤ (B → ℤ)) [Module.Free ℤ ((B → ℤ) ⧸ W)] :
    ∃ r, Nonempty (Frame W r) := by
  have : Module.Finite ℤ ((B → ℤ) ⧸ W) := Module.Finite.of_surjective W.mkQ W.mkQ_surjective
  let e := (Module.finBasis ℤ ((B → ℤ) ⧸ W)).equivFun
  let f := e.toLinearMap.comp W.mkQ
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id
    (e.surjective.comp W.mkQ_surjective)
  refine ⟨_, ⟨LinearMap.toMatrix' f, LinearMap.toMatrix' g, ?_, ?_⟩⟩
  · rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  · intro x
    rw [LinearMap.toMatrix'_mulVec]
    change e (Submodule.Quotient.mk x) = 0 ↔ _
    rw [map_eq_zero_iff _ e.injective, Submodule.Quotient.mk_eq_zero]

variable (F : Frame W r) {R : Type} [CommRing R]

omit [DecidableEq B] in
lemma Frame.kills (κ : Fin r → R) :
    Kills W (κ ᵥ* F.proj.map (Int.castRingHom R)) := by
  intro x hx
  rw [← dotProduct_mulVec, ← ivec_mulVec, (F.ker x).mpr hx, map_zero, dotProduct_zero]

lemma Frame.factor {f : B → R} (hf : Kills W f) :
    ∃ κ, f = κ ᵥ* F.proj.map (Int.castRingHom R) := by
  use f ᵥ* F.lift.map (Int.castRingHom R)
  have h (x : B → ℤ) := hf (x - F.lift *ᵥ (F.proj *ᵥ x)) ((F.ker _).mp (by
    rw [mulVec_sub, mulVec_mulVec, F.proj_lift, one_mulVec, sub_self]))
  ext i
  specialize h (Pi.single i 1)
  rw [map_sub, ivec_mulVec, ivec_mulVec, ivec_single, dotProduct_sub, dotProduct_mulVec,
    dotProduct_mulVec] at h
  simpa [sub_eq_zero] using h

end Frame

lemma Trial.exists_frame {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ}
    {I : Type} [Fintype I] {d : I →₀ ℕ} (T : Trial p K d) :
    ∃ r, Nonempty (Frame T.W' r) :=
  have := T.free_W'
  Frame.exists_of_free T.W'

end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end
