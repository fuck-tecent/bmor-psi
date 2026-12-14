import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.KmsToricTrace

/- Project to the face with extra coordinate zero. The intertwining map on
the two finite quotients makes the trace estimate descend to that face. -/

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open Cardinal Topology

lemma dense_card {X Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y] [T2Space Y]
    {f : X → Y} (h : DenseRange f) (hX : Cardinal.mk X ≤ continuum) :
    Cardinal.mk Y ≤ continuum := by
  have hs (y : Y) : ∃ x : ℕ → X, Tendsto (f ∘ x) atTop (𝓝 y) := by
    obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (h y)
    choose x hx using hv
    exact ⟨x,by rw [show f ∘ x = v from funext hx]; exact ht⟩
  choose x hx using hs
  have hi : Function.Injective x := fun y z hyz =>
    tendsto_nhds_unique (hx y) (by rw [hyz]; exact hx z)
  apply (Cardinal.mk_le_of_injective hi).trans
  rw [mk_arrow, lift_id, lift_id, mk_nat]
  exact (power_le_power_right hX).trans_eq continuum_power_aleph0

lemma padic_card (p : ℕ) [Fact p.Prime] : Cardinal.mk ℂ_[p] ≤ continuum := by
  have hq := dense_card (Padic.denseRange_ratCast p)
    (Cardinal.mk_le_aleph0.trans aleph0_lt_continuum.le)
  have ha : Cardinal.mk (PadicAlgCl p) ≤ continuum :=
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)).trans
      (max_le hq aleph0_lt_continuum.le)
  exact dense_card UniformSpace.Completion.denseRange_coe ha

lemma into_complex (R K : Type) [Field R] [Field K] [Algebra R K] [Algebra R ℂ]
    (hr : Cardinal.mk R ≤ ℵ₀) (hk : Cardinal.mk K ≤ continuum) :
    Nonempty (K →ₐ[R] ℂ) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis R ℂ
  have htk := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ ht hr (by rw [mk_complex]; exact aleph0_lt_continuum)
  have hst : Cardinal.mk s ≤ Cardinal.mk t := by
    rw [← htk, mk_complex]
    exact (mk_subtype_le _).trans hk
  obtain ⟨i⟩ := (Cardinal.le_def s t).mp hst
  let A := Algebra.adjoin R (Set.range (Subtype.val : s → K))
  let g : A →ₐ[R] ℂ :=
    (MvPolynomial.aeval ((Subtype.val : t → ℂ) ∘ i)).comp hs.1.aevalEquiv.symm.toAlgHom
  have hg : Function.Injective g :=
    (show Function.Injective (MvPolynomial.aeval ((Subtype.val : t → ℂ) ∘ i) :
      MvPolynomial s R →ₐ[R] ℂ) from ht.1.comp i i.injective).comp
        (hs.1.aevalEquiv.symm.injective)
  let _ := g.toRingHom.toAlgebra
  let _ : Module.IsTorsionFree A ℂ := Module.isTorsionFree_iff_algebraMap_injective.mpr hg
  let _ : Algebra.IsAlgebraic A K := hs.isAlgebraic
  let h : K →ₐ[A] ℂ := IsAlgClosed.lift
  refine ⟨⟨h.toRingHom,fun r => ?_⟩⟩
  exact (h.commutes (algebraMap R A r)).trans (g.commutes r)


open Polynomial

lemma cycl_eval {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharZero K] {u : K}
    (h : u ^ p = 1) (h1 : u ≠ 1) : (cyclotomic p ℚ).eval₂ (algebraMap ℚ K) u = 0 := by
  have hm := congrArg (eval₂ (algebraMap ℚ K) u) (cyclotomic_prime_mul_X_sub_one ℚ p)
  rw [eval₂_mul, eval₂_sub, eval₂_sub, eval₂_X, eval₂_X_pow, eval₂_one, h, sub_self] at hm
  exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr h1)

lemma compatible_embedding (p : ℕ) [Fact p.Prime] :
    ∃ σ : ℂ_[p] →+* ℂ, σ (dworkTheta p 1) = expTwoPiI p := by
  have hp : p.Prime := Fact.out
  have hirr : Fact (Irreducible (cyclotomic p ℚ)) :=
    ⟨cyclotomic.irreducible_rat hp.pos⟩
  let R := AdjoinRoot (cyclotomic p ℚ)
  let a := AdjoinRoot.root (cyclotomic p ℚ)
  let f : R →+* ℂ_[p] := AdjoinRoot.lift (algebraMap ℚ ℂ_[p]) (dworkTheta p 1)
    (cycl_eval dworkTheta_one_pow_p dworkTheta_one_ne_one)
  let g : R →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) (expTwoPiI p)
    (cycl_eval (expTwoPiI_pow hp.ne_zero) (expTwoPiI_ne_one hp.one_lt))
  have hr : Cardinal.mk R ≤ ℵ₀ :=
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ R).trans (max_le Cardinal.mk_le_aleph0 le_rfl)
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  obtain ⟨σ⟩ := into_complex R ℂ_[p] hr (padic_card p)
  refine ⟨σ.toRingHom, ?_⟩
  rw [← show f a = dworkTheta p 1 from AdjoinRoot.lift_root _,
    ← show g a = expTwoPiI p from AdjoinRoot.lift_root _]
  exact σ.commutes a
end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
  {p n d m k b : ℕ} [Fact p.Prime]

lemma map_torus {e : J → Lat ι} (z : J → FqSubfield p d m)
    {σ : ℂ_[p] →+* ℂ} (hσ : σ (dworkTheta p 1) = expTwoPiI p) :
    σ (torusSum e z (padicChar p d m)) = torusSum e z (sumChar p d m) := by
  simp only [torusSum, map_sum, padicChar, sumChar, canonicalAddChar_apply, map_pow, hσ]

lemma Model.trace_complex {e : J → Lat ι} {c : J → FF p} {τ : Fin n ≃ J}
    (R : Model e τ c) {σ : ℂ_[p] →+* ℂ} (hσ : σ (dworkTheta p 1) = expTwoPiI p)
    (hb : 1 ≤ b) (hc : DefinedOver c b) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hk : 1 ≤ k) (he : d*m = b*k) (z : J → FqSubfield p d m) (hz : overlineCoeff z = c) :
    torusSum e z (sumChar p d m) =
      (-1:ℂ) ^ Fintype.card ι * (σ.mapMatrix (R.mat hb) ^ k).trace := by
  rw [← map_torus z hσ, R.sum_trace hb hc hd hm hk he z hz, map_mul, map_pow, map_neg,
    map_one, ← map_pow]
  simp only [Matrix.trace, map_sum, RingHom.mapMatrix_apply, Matrix.diag_apply, Matrix.map_apply]

lemma Model.norm_complex {e : J → Lat ι} {c : J → FF p} {τ : Fin n ≃ J}
    (R : Model e τ c) {σ : ℂ_[p] →+* ℂ} (hσ : σ (dworkTheta p 1) = expTwoPiI p)
    (hb : 1 ≤ b) (hc : DefinedOver c b) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hk : 1 ≤ k) (he : d*m = b*k) (z : J → FqSubfield p d m) (hz : overlineCoeff z = c) :
    ‖torusSum e z (sumChar p d m)‖ = ‖(σ.mapMatrix (R.mat hb) ^ k).trace‖ := by
  rw [R.trace_complex hσ hb hc hd hm hk he z hz, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul]

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open LinearMap Module
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

lemma trace_factor (A : End ℂ V) (B : End ℂ W) (P : V →ₗ[ℂ] W)
    (hp : Function.Surjective P) (he : ∀ x, P (A x) = B (P x)) :
    ∃ C : End ℂ (ker P), ∀ m : ℕ,
      trace ℂ V (A ^ m) = trace ℂ W (B ^ m) + trace ℂ (ker P) (C ^ m) := by
  obtain ⟨s,hs⟩ := P.exists_rightInverse_of_surjective (range_eq_top.mpr hp)
  have hps (x : W) : P (s x) = x := DFunLike.congr_fun hs x
  let i := (ker P).subtype
  let Q : V →ₗ[ℂ] (ker P) := (LinearMap.id - s.comp P).codRestrict (ker P) (fun x =>
    by simp [hps])
  have hQ (x : V) : i (Q x) = x - s (P x) := rfl
  let C : End ℂ (ker P) := Q.comp (A.comp i)
  have hi (x : ker P) : P (i x) = 0 := x.property
  have hc (x : ker P) : i (C x) = A (i x) := by
    change i (Q (A (i x))) = _
    rw [hQ, he, hi, map_zero, map_zero, sub_zero]
  have ha (m : ℕ) (x : V) : P ((A^m) x) = (B^m) (P x) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, he, ih, pow_succ', mul_apply_eq_comp]
  have hi' (m : ℕ) (x : ker P) : (A^m) (i x) = i ((C^m) x) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp, hc]
  refine ⟨C,fun m => ?_⟩
  have hdecomp : A^m = s.comp (P.comp (A^m)) + i.comp (Q.comp (A^m)) := by
    apply LinearMap.ext
    intro x
    change (A^m) x = s (P ((A^m) x)) + (((A^m) x) - s (P ((A^m) x)))
    abel
  have h1 : (P.comp (A^m)).comp s = B^m := by ext x; simp [ha, hps]
  have h2 : (Q.comp (A^m)).comp i = C^m := by
    ext x
    change i (Q ((A^m) (i x))) = i ((C^m) x)
    rw [hQ, hi', hi, map_zero, sub_zero]
  rw [hdecomp, map_add, trace_comp_comm' _ s, trace_comp_comm' _ i, h1, h2]


lemma trace_list (t : ℕ) (hn : finrank ℂ V = t) (A : End ℂ V) :
    ∃ z : Fin t → ℂ, ∀ m : ℕ, trace ℂ V (A^m) = ∑ i, z i ^ m := by
  classical
  induction t generalizing V with
  | zero =>
    have : Subsingleton V := Module.finrank_zero_iff.mp hn
    refine ⟨0,fun m => ?_⟩
    rw [show A^m = 0 from Subsingleton.elim _ _, map_zero, Fintype.sum_empty]
  | succ t ih =>
    have : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hn]; omega : 0 < finrank ℂ V)
    obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue A.dualMap
    obtain ⟨P,hP⟩ := ha.exists_hasEigenvector
    have hp : Function.Surjective P := LinearMap.surjective_iff_ne_zero.mpr hP.2
    have he (x : V) : P (A x) = (a • (1 : End ℂ ℂ)) (P x) :=
      DFunLike.congr_fun hP.apply_eq_smul x
    obtain ⟨C,hC⟩ := trace_factor A _ P hp he
    have hd := P.finrank_range_add_finrank_ker
    rw [range_eq_top.mpr hp, finrank_top, finrank_self, hn] at hd
    obtain ⟨z,hz⟩ := ih (V := ker P) (by omega) C
    refine ⟨Fin.cons a z,fun m => ?_⟩
    rw [hC, hz, Fin.sum_univ_succ, smul_pow, one_pow, map_smul, End.one_eq_id,
      trace_id, finrank_self]
    simp

lemma trace_values {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) :
    ∃ z : Fin (Fintype.card I) → ℂ, ∀ m : ℕ, (A^m).trace = ∑ i, z i ^ m := by
  obtain ⟨z,hz⟩ := trace_list _ (finrank_pi ℂ) (Matrix.toLin' A)
  refine ⟨z,fun m => ?_⟩
  rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_pow, hz]

lemma factor_bound (A : End ℂ V) (B : End ℂ W) (P : V →ₗ[ℂ] W)
    (hp : Function.Surjective P) (he : ∀ x, P (A x) = B (P x)) {r : ℝ} (hr : 0 < r)
    (h : ∀ m : ℕ, 1 ≤ m → ‖trace ℂ V (A^m)‖ ≤ r^m) (m : ℕ) :
    ‖trace ℂ W (B^m)‖ ≤ (finrank ℂ W : ℝ) * r^m := by
  classical
  obtain ⟨C,hC⟩ := trace_factor A B P hp he
  obtain ⟨x,hx⟩ := trace_list _ rfl B
  obtain ⟨y,hy⟩ := trace_list _ rfl C
  let z := Sum.elim x y
  have h' (l : ℕ) (hl : 1 ≤ l) :
      ‖∑ i, z i ^ l‖ ≤ 1 * ((l + 1 : ℝ) ^ 0) * r ^ l := by
    rw [Fintype.sum_sum_type, pow_zero, mul_one, one_mul]
    have hu := h l hl
    rw [hC, hx, hy] at hu
    exact hu
  have hz := norm_le_of_sum_pow_le z hr (by norm_num) 0 h'
  rw [hx]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => r^m) fun i _ => ?_).trans ?_)
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hz (.inl i)) _
  · simp

lemma matrix_bound {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I I ℂ) (B : Matrix J J ℂ) (P : Matrix J I ℂ)
    (hp : Function.Surjective P.mulVec) (he : P * A = B * P) {r : ℝ} (hr : 0 < r)
    (h : ∀ m : ℕ, 1 ≤ m → ‖(A^m).trace‖ ≤ r^m) (m : ℕ) :
    ‖(B^m).trace‖ ≤ (Fintype.card J : ℝ) * r^m := by
  have hc (x : I → ℂ) :
      P.mulVecLin (A.toLin' x) = B.toLin' (P.mulVecLin x) := by
    change P.mulVec (A.mulVec x) = B.mulVec (P.mulVec x)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, he]
  have ht := factor_bound A.toLin' B.toLin' P.mulVecLin hp hc hr
    (fun k hk => by rw [← Matrix.toLin'_pow, Matrix.trace_toLin'_eq]; exact h k hk) m
  rwa [← Matrix.toLin'_pow, Matrix.trace_toLin'_eq, finrank_pi] at ht
end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {p n t d : ℕ}

lemma square_factor (A : Matrix I I ℂ) (B : Matrix J J ℂ) (P : Matrix J I ℂ)
    (hp : Function.Surjective P.mulVec) (he : P * A = B * P) {v : ℝ} (hv : 0 < v)
    (h : ∀ m : ℕ, 1 ≤ m → ‖(A^m).trace‖ ^ 2 ≤ v^m) (m : ℕ) :
    ‖(B^m).trace‖ ^ 2 ≤ (Fintype.card J : ℝ)^2 * v^m := by
  have hh (k : ℕ) (hk : 1 ≤ k) : ‖(A^k).trace‖ ≤ Real.sqrt v ^ k := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    rw [pow_right_comm, Real.sq_sqrt hv.le]
    exact h k hk
  have hu := pow_le_pow_left₀ (norm_nonneg _) (matrix_bound A B P hp he
    (Real.sqrt_pos.mpr hv) hh m) 2
  rwa [mul_pow, pow_right_comm (Real.sqrt _), Real.sq_sqrt hv.le] at hu

omit [DecidableEq I] in
lemma tensor_power (z : I → ℂ) (d t : ℕ) {C v : ℝ} (hc : 0 ≤ C) (hv : 0 < v)
    (h : ∀ m : ℕ, 1 ≤ m → ‖∑ i, z i ^ (d*m)‖ ^ (2*t) ≤ C * v^m) (i : I) :
    (‖z i‖ ^ d) ^ (2*t) ≤ v := by
  let a : (Fin (2*t) → I) → ℂ := fun x => ∏ j, z (x j) ^ d
  have ht (m : ℕ) (hm : 1 ≤ m) : ‖∑ x, a x ^ m‖ ≤ C * ((m + 1 : ℝ)^0) * v^m := by
    have he : (∑ x, a x ^ m) = (∑ j, z j ^ (d*m)) ^ (2*t) := by
      rw [Fintype.sum_pow]
      simp only [a, ← Finset.prod_pow, ← pow_mul]
    rw [he, norm_pow, pow_zero, mul_one]
    exact h m hm
  have hu := norm_le_of_sum_pow_le a hv hc 0 ht (fun _ => i)
  simpa [a,norm_pow] using hu

def tensorExp (n t : ℕ) := n * (t+1) + 2

def Growth (p n : ℕ) (A : Matrix I I ℂ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∃ (d : ℕ) (C : ℝ), 1 ≤ d ∧ 0 ≤ C ∧
    ∀ m : ℕ, 1 ≤ m → ‖(A^(d*m)).trace‖ ^ (2*t) ≤ C * (((p:ℝ)^tensorExp n t)^d)^m

lemma Growth.square {A : Matrix I I ℂ} (hp : 0 < p) (h : Growth p n A)
    (z : Fin (Fintype.card I) → ℂ) (hz : ∀ m : ℕ, (A^m).trace = ∑ i, z i ^ m)
    (i : Fin (Fintype.card I)) : ‖z i‖ ^ 2 ≤ (p:ℝ)^n := by
  have hc (t : ℕ) (ht : 1 ≤ t) : (‖z i‖ ^ 2)^t ≤ ((p:ℝ)^n)^t * (p:ℝ)^(n+2) := by
    obtain ⟨d,C,hd,hC,hb⟩ := h t ht
    have hu := tensor_power z d t hC
      (by positivity : 0 < ((p:ℝ)^tensorExp n t)^d) (fun m hm => by
        rw [← hz]; exact hb m hm) i
    rw [pow_right_comm, tensorExp, Nat.mul_add, Nat.mul_one, Nat.add_assoc, pow_add (p:ℝ),
      pow_mul (p:ℝ)] at hu
    rw [← pow_mul]
    exact le_of_pow_le_pow_left₀ (by omega : d ≠ 0) (by positivity) hu
  by_contra! hn
  let u : ℝ := ‖z i‖^2 / (p:ℝ)^n
  have hu : 1 < u := (one_lt_div (by positivity)).mpr hn
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt ((p:ℝ)^(n+2)) hu
  have hm := ht.trans_le (pow_le_pow_right₀ hu.le (Nat.le_succ t))
  dsimp [u] at hm
  rw [div_pow, lt_div_iff₀ (by positivity), mul_comm] at hm
  exact hm.not_ge (hc (t+1) (Nat.succ_pos _))

lemma Growth.trace_le {A : Matrix I I ℂ} (hp : 0 < p) (h : Growth p n A) :
    ‖A.trace‖ ≤ (Fintype.card I : ℝ) * Real.sqrt ((p:ℝ)^n) := by
  obtain ⟨z,hz⟩ := trace_values A
  have ht := hz 1
  simp only [pow_one] at ht
  rw [ht]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => Real.sqrt ((p:ℝ)^n))
    fun i _ => ?_).trans ?_)
  · exact Real.le_sqrt_of_sq_le (h.square hp z hz i)
  · simp

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

variable {ι J I L : Type} [Fintype J] [Fintype L]

lemma image_sat {e : J → Lat ι} {g : L → Lat I} (f : Lat ι →+ Lat I)
    (h : ∀ j, f (e j) ∈ sat g) {x : Lat ι} (hx : x ∈ sat e) :
    f x ∈ sat g := by
  obtain ⟨m,a,hm,he⟩ := hx
  apply sat_down hm
  rw [← map_nsmul, he, lin, map_sum]
  exact (sat g).sum_mem fun j _ => by rw [map_nsmul]; exact (sat g).nsmul_mem (h j) _

def insertZero (ι : Type) : Lat ι →+ Lat (Option ι) where
  toFun := tower 0
  map_zero' := by funext i; cases i <;> rfl
  map_add' := by intro x y; funext i; cases i <;> simp [tower]

def insertHigh (ι : Type) : Lat (Option ι) →+ Lat (Option (Option ι)) where
  toFun x := tower (x none) (tower 0 (x ∘ some))
  map_zero' := by funext i; rcases i with _|(_|i) <;> rfl
  map_add' := by intro x y; funext i; rcases i with _|(_|i) <;> simp [tower]

def Face (e : J → Lat ι) (g : J → Lat (Option ι)) : Prop :=
  ∀ j, g j = tower 0 (e j) ∨ (0 < g j none ∧ e j = 0)

namespace Face

variable {e : J → Lat ι} {g : J → Lat (Option ι)} (h : Face e g)
include h

omit [Fintype J] in
lemma nonneg (j : J) : 0 ≤ g j none := by
  rcases h j with h|h
  · rw [h]; exact le_rfl
  · exact h.1.le

omit [Fintype J] in
lemma match_zero (j : J) (hj : g j none = 0) : g j = tower 0 (e j) :=
  (h j).resolve_right (fun hh => hh.1.ne' hj)

lemma linear_nonneg (a : J → ℕ) : 0 ≤ lin g a none := by
  rw [lin_apply]
  exact sum_nonneg fun j _ => mul_nonneg (by positivity) (h.nonneg j)

lemma individual_zero {a : J → ℕ} (h0 : lin g a none = 0) (j : J) (ha : a j ≠ 0) :
    g j none = 0 := by
  rw [lin_apply] at h0
  have hu := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (by positivity : (0:ℤ) ≤ a i) (h.nonneg i))).mp h0 j (mem_univ j)
  exact (mul_eq_zero.mp hu).resolve_left (by exact_mod_cast ha)

lemma linear_zero {a : J → ℕ} (h0 : lin g a none = 0) :
    lin g a = tower 0 (lin e a) := by
  change lin g a = insertZero ι (lin e a)
  rw [lin, lin, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_nsmul]
  by_cases ha : a j = 0
  · simp [ha]
  rw [h.match_zero j (h.individual_zero h0 j ha)]
  rfl

lemma insert_mem {x : Lat ι} (hx : x ∈ sat e) : tower 0 x ∈ sat g := by
  refine image_sat (insertZero ι) (fun j => ?_) hx
  rcases h j with hj|hj
  · change tower 0 (e j) ∈ sat g
    rw [← hj]
    exact gen_mem g j
  · rw [hj.2, map_zero]
    exact (sat g).zero_mem

lemma insert_high_mem {x : Lat (Option ι)} (hx : x ∈ sat (cols e)) :
    insertHigh ι x ∈ sat (cols g) := by
  refine image_sat (insertHigh ι) (fun j => ?_) hx
  cases j with
  | none =>
    rw [show insertHigh ι (cols e none) = cols g none from by
      funext i; rcases i with _|(_|i) <;> rfl]
    exact gen_mem _ _
  | some j =>
    rcases h j with hj|hj
    · rw [show insertHigh ι (cols e (some j)) = cols g (some j) from by
        funext i; rcases i with _|(_|i) <;> simp [insertHigh,cols,tower,hj]]
      exact gen_mem _ _
    · rw [show insertHigh ι (cols e (some j)) = cols g none from by
        funext i; rcases i with _|(_|i) <;> simp [insertHigh,cols,tower,hj.2]]
      exact gen_mem _ _

end Face


namespace Face
variable {e : J → Lat ι} {g : J → Lat (Option ι)} (h : Face e g)
include h

lemma first_nonneg (x : sat g) : 0 ≤ x.val none := by
  obtain ⟨m,a,hm,he⟩ := x.property
  have hu := h.linear_nonneg a
  rw [← he, Pi.smul_apply, nsmul_eq_mul] at hu
  exact nonneg_of_mul_nonneg_right hu (by positivity)

lemma erase_mem {x : sat g} (hx : x.val none = 0) : x.val ∘ some ∈ sat e := by
  obtain ⟨m,a,hm,he⟩ := x.property
  have h0 : lin g a none = 0 := by rw [← he, Pi.smul_apply, hx, smul_zero]
  rw [h.linear_zero h0] at he
  exact ⟨m,a,hm,funext fun i => congrFun he (some i)⟩

def lift : sat e →+ sat g where
  toFun x := ⟨_,h.insert_mem x.property⟩
  map_zero' := Subtype.ext (map_zero (insertZero ι))
  map_add' x y := Subtype.ext (map_add (insertZero ι) x.val y.val)

lemma lift_zero (x : sat e) : (h.lift x).val none = 0 := rfl

lemma lift_inj : Function.Injective h.lift := by
  intro x y hxy
  exact Subtype.ext (funext fun i => congrArg (fun u : sat g => u.val (some i)) hxy)

lemma lift_iff (x : sat g) : (∃ z, h.lift z = x) ↔ x.val none = 0 := by
  constructor
  · rintro ⟨z,rfl⟩; rfl
  · intro hx
    refine ⟨⟨_,h.erase_mem hx⟩,Subtype.ext ?_⟩
    funext i
    cases i with
    | none => exact hx.symm
    | some i => rfl

lemma height_lift (x : sat e) : height (h.lift x) = height x := by
  refine le_antisymm (height_le (h.insert_high_mem (tower_height x))) (height_le ?_)
  obtain ⟨m,a,hm,ha⟩ := tower_height (h.lift x)
  rw [lin_cols] at ha
  have h0 : lin g (a ∘ some) none = 0 := by
    have he := congrFun ha (some none)
    change m • (0:ℤ) = lin g (a ∘ some) none at he
    rw [smul_zero] at he
    exact he.symm
  rw [h.linear_zero h0] at ha
  refine ⟨m,a,hm,?_⟩
  rw [lin_cols]
  funext i
  cases i with
  | none => exact congrFun ha none
  | some i => exact congrFun ha (some (some i))

end Face
end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open Topology
variable {ι J : Type} [Fintype J] {p n m : ℕ} [Fact p.Prime] {r t : ℝ}
  {e : J → Lat ι} {g : J → Lat (Option ι)}

namespace Face

variable (h : Face e g)

def restrictFun (f : Tor p g r) : Tor p e r where
  toFun x := f (h.lift x)
  tendsto_zero := by
    have ht : Tendsto (fun x => ‖f (h.lift x)‖ * rad p r (height (h.lift x))) cofinite (𝓝 0) :=
      f.tendsto_zero.comp h.lift_inj.tendsto_cofinite
    simp only [h.height_lift] at ht
    exact ht

def restrictLin : Tor p g r →ₗ[ℂ_[p]] Tor p e r where
  toFun := h.restrictFun
  map_add' _ _ := WeightedC0.ext fun _ => rfl
  map_smul' _ _ := WeightedC0.ext fun _ => rfl

def proj : Tor p g r →L[ℂ_[p]] Tor p e r :=
  h.restrictLin.mkContinuous 1 (fun f => by
    rw [one_mul]
    apply (WeightedC0.norm_le_iff (norm_nonneg _)).mpr
    intro x
    change ‖f (h.lift x)‖ * rad p r (height x) ≤ _
    rw [← h.height_lift x]
    exact WeightedC0.term_le_norm f _)

lemma proj_apply (f : Tor p g r) (x : sat e) : h.proj f x = f (h.lift x) := rfl

lemma proj_lift (x : sat e) : h.proj (p:=p) (r:=r) (ket (h.lift x)) = ket x := by
  classical
  apply WeightedC0.ext
  intro y
  rw [proj_apply, ket_apply, ket_apply]
  exact if_congr h.lift_inj.eq_iff rfl rfl

lemma proj_other (x : sat g) (hx : x.val none ≠ 0) : h.proj (p:=p) (r:=r) (ket x) = 0 := by
  classical
  apply WeightedC0.ext
  intro y
  have hy : h.lift y ≠ x := fun he => hx ((h.lift_iff x).mp ⟨_,he⟩)
  rw [proj_apply, ket_apply, ite_eq_right hy]
  rfl

lemma proj_onto : Function.Surjective (h.proj (p:=p) (r:=r)) := by
  let s : Tor p e r →L[ℂ_[p]] Tor p g r :=
    seriesOp (fun x => ket (h.lift x)) 1 zero_le_one (fun x => by
      rw [norm_ket, h.height_lift, one_mul])
  have he : h.proj.comp s = ContinuousLinearMap.id ℂ_[p] _ := by
    apply by_ket
    intro x
    rw [ContinuousLinearMap.comp_apply, show s (ket x) = ket (h.lift x) from
      seriesOp_ket _ _ _ _ _, h.proj_lift]
    rfl
  exact fun f => ⟨s f,DFunLike.congr_fun he f⟩

lemma proj_pick (hm : 0 < m) (hr : 0 ≤ r) (ht : t ≤ (m:ℝ)*r) (f : Tor p g r) :
    h.proj (pick hm hr ht f) = pick hm hr ht (h.proj f) := by
  apply WeightedC0.ext
  intro y
  rw [proj_apply, pick_at, pick_at, proj_apply, map_nsmul h.lift]

lemma proj_cut (ht : t ≤ r) (f : Tor p g r) : h.proj (cut ht f) = cut ht (h.proj f) := rfl

lemma proj_trans (hr : 0 ≤ r) (x : sat e) (f : Tor p g r) :
    h.proj (transOp hr (h.lift x) f) = transOp hr x (h.proj f) := by
  suffices he : h.proj.comp (transOp (p:=p) hr (h.lift x)) = (transOp hr x).comp h.proj from
    DFunLike.congr_fun he f
  apply by_ket
  intro y
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, transOp_ket]
  by_cases hy : y.val none = 0
  · obtain ⟨z,rfl⟩ := (h.lift_iff y).mpr hy
    rw [← map_add, proj_lift, proj_lift, transOp_ket]
  rw [proj_other h y hy, map_zero, proj_other]
  change (0:ℤ) + y.val none ≠ 0
  rwa [zero_add]

lemma proj_positive (hr : 0 ≤ r) (x : sat g) (hx : 0 < x.val none) (f : Tor p g r) :
    h.proj (transOp hr x f) = 0 := by
  suffices he : h.proj.comp (transOp (p:=p) hr x) = 0 from DFunLike.congr_fun he f
  apply by_ket
  intro y
  rw [ContinuousLinearMap.comp_apply, transOp_ket, proj_other]
  · rfl
  exact (add_pos_of_pos_of_nonneg hx (h.first_nonneg y)).ne'

end Face

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open DworkSpace ContinuousLinearMap
variable {ι J : Type} [Fintype J] {p n m : ℕ} [Fact p.Prime] {r t : ℝ}
  {e : J → Lat ι} {g : J → Lat (Option ι)}

def OnFace {F : Type} [Zero F] (g : J → Lat (Option ι)) (c d : J → F) : Prop :=
  ∀ j, c j = if g j none = 0 then d j else 0

omit [Fintype J] in
lemma OnFace.teich {c d : J → FF p} (hc : OnFace g c d) :
    OnFace g (liftTeich p ∘ c) (liftTeich p ∘ d) := by
  intro j
  rw [Function.comp_apply, hc j, apply_ite (liftTeich p)]
  have hz : liftTeich p 0 = 0 := Subtype.ext teichLift_zero
  rw [hz]; rfl

lemma shift_idx_val (τ : Fin n ≃ J) (a : Fin n → ℕ) :
    (shiftIdx e τ a).val = lin (e ∘ τ) a := by
  change (sat e).subtype (∑ i, a i • atom e (τ i)) = _
  simp only [map_sum, map_nsmul, lin]
  rfl

omit [Fintype J] in
lemma power_off {c : J → padicValSubring p} (τ : Fin n ≃ J) (a : Fin n → ℕ)
    (i : Fin n) (hi : a i ≠ 0) (hz : c (τ i) = 0) :
    powers (coeffLift c ∘ τ) a = 0 := by
  apply Finset.prod_eq_zero (mem_univ i)
  change (↑(c (τ i)) : ℂ_[p]) ^ a i = 0
  rw [hz, Subring.coe_zero, zero_pow hi]

namespace Face

variable (h : Face e g) {c d : J → padicValSubring p} (hc : OnFace g c d)
  (τ : Fin n ≃ J)

include h hc

lemma subst_unit (hr : 0 ≤ r) (a : Fin n → ℕ) (f : Tor p g r) :
    h.proj (substOp g τ d hr (monomial a 1) f) =
      substOp e τ c hr (monomial a 1) (h.proj f) := by
  rw [substOp_unit, substOp_unit, smul_apply, smul_apply, map_smul]
  have ht : Face (e ∘ τ) (g ∘ τ) := fun i => h (τ i)
  by_cases h0 : lin (g ∘ τ) a none = 0
  · have he : shiftIdx g τ a = h.lift (shiftIdx e τ a) := by
      apply Subtype.ext
      change (shiftIdx g τ a).val = tower 0 (shiftIdx e τ a).val
      rw [shift_idx_val, shift_idx_val, ht.linear_zero h0]
    have hp : powers (coeffLift d ∘ τ) a = powers (coeffLift c ∘ τ) a := by
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : a i = 0
      · simp [hi]
      change (↑(d (τ i)) : ℂ_[p]) ^ a i = (↑(c (τ i)) : ℂ_[p]) ^ a i
      rw [hc, ite_eq_left (show g (τ i) none = 0 from ht.individual_zero h0 i hi)]
    rw [he, hp, h.proj_trans]
  have hh : 0 < (shiftIdx g τ a).val none := by
    rw [shift_idx_val]
    exact lt_of_le_of_ne (ht.linear_nonneg a) (Ne.symm h0)
  have he : ∃ i, a i ≠ 0 ∧ g (τ i) none ≠ 0 := by
    by_contra! ha
    apply h0
    rw [lin_apply]
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : a i = 0
    · simp [hi]
    simp [ha i hi]
  obtain ⟨i,hi,hn⟩ := he
  rw [h.proj_positive hr _ hh, smul_zero, power_off τ a i hi (by rw [hc, ite_eq_right hn]), zero_smul]

lemma proj_subst (hr : 0 ≤ r) (F : DworkSpace p n r) (f : Tor p g r) :
    h.proj (substOp g τ d hr F f) = substOp e τ c hr F (h.proj f) := by
  suffices he : h.proj.comp ((atSeries f).comp (substOp g τ d hr)) =
      (atSeries (h.proj f)).comp (substOp e τ c hr) from DFunLike.congr_fun he F
  apply clm_eq_of_monomial
  exact fun a => h.subst_unit hc τ hr a f

lemma proj_phi (hm : 1 ≤ m) (f : Room p g) :
    h.proj (phiOp g τ d hm f) = phiOp e τ c hm (h.proj f) := by
  rw [phiOp, phiOp, descent_apply, descent_apply, proj_pick, h.proj_subst hc, proj_cut]

end Face

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open DworkSpace ContinuousLinearMap
variable {ι J : Type} [Fintype J] {p n m : ℕ} [Fact p.Prime] {r t : ℝ}
  {e : J → Lat ι} {g : J → Lat (Option ι)}

lemma subst_zero (c : J → padicValSubring p) (τ : Fin n ≃ J)
    (hr : 0 ≤ r) (hu : r < (p:ℝ)/((p:ℝ)-1)) (j : Fin n) (hj : c (τ j) = 0) :
    substOp e τ c hr (etaElem hu j) = 0 := by
  have ht := (substOp e τ c hr).hasSum (hasSum_monomial (etaElem hu j))
  apply ht.unique
  convert (hasSum_zero (β:=Fin n → ℕ) (α:=EndTor p e r)) using 1
  funext a
  rw [substOp_mon]
  by_cases ha : a j = 0
  · rw [coeff_etaElem_eq_zero_of_zero hu ha, zero_smul]
  rw [power_off τ a j ha hj, zero_smul, smul_zero]

namespace Face

variable (h : Face e g) {c d : J → padicValSubring p} (hc : OnFace g c d)
  (τ : Fin n ≃ J)

include h hc

lemma eta_match (i : Option ι) :
    substOp e τ c big_pos.le (etaVec g τ big_lt i) =
      i.elim 0 (fun a => substOp e τ c big_pos.le (etaVec e τ big_lt a)) := by
  have hz (j : Fin n) (hj : g (τ j) none ≠ 0) : c (τ j) = 0 := by
    rw [hc, ite_eq_right hj]
  cases i with
  | none =>
    rw [etaVec, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul]
    by_cases hj : g (τ j) none = 0
    · rw [hj, Int.cast_zero, zero_smul]
    rw [subst_zero c τ _ _ j (hz j hj), smul_zero]
  | some i =>
    change _ = substOp e τ c big_pos.le (etaVec e τ big_lt i)
    rw [etaVec, etaVec, map_sum, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul]
    by_cases hj : g (τ j) none = 0
    · rw [h.match_zero _ hj]; rfl
    rw [subst_zero c τ _ _ j (hz j hj), smul_zero, smul_zero]

lemma proj_diff (i : Option ι) (f : Room p g) :
    h.proj (diffOp g τ d i f) = i.elim 0 (fun a => diffOp e τ c a (h.proj f)) := by
  rw [diffOp, smul_apply, map_smul, twist, add_apply, map_add, h.proj_subst hc, h.eta_match hc]
  cases i with
  | none =>
    have he : h.proj (euler none f) = 0 := by
      apply WeightedC0.ext
      intro x
      rw [proj_apply, euler_coeff, lift_zero, Int.cast_zero, zero_mul]
      rfl
    rw [he, zero_add]
    exact smul_zero _
  | some i =>
    change _ = diffOp e τ c i (h.proj f)
    rw [diffOp, smul_apply, twist, add_apply]
    rfl

end Face

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open Matrix
variable {ι J : Type} [Fintype J] {p n m : ℕ} [Fact p.Prime] {r t : ℝ}
  {e : J → Lat ι} {g : J → Lat (Option ι)}

variable [Fintype ι] [DecidableEq ι] {c d : J → FF p} {τ : Fin n ≃ J}
  (R : Model e τ c) (T : Model g τ d) (h : Face e g) (hc : OnFace g c d)

namespace Face

def quotientMap : Matrix R.S T.S ℂ_[p] := induce T.chart R.chart h.proj

include hc

lemma quotient_apply (f : Room p g) :
    top R.chart (h.proj f) = h.quotientMap R T *ᵥ top T.chart f := by
  apply T.ladder.descend
  intro i x t
  rw [h.proj_diff hc.teich]
  cases i with
  | none =>
    change topCoord R.chart t 0 = 0
    rw [map_zero]
  | some i => exact R.ladder.top_zero _ _ _

lemma quotient_onto : Function.Surjective (h.quotientMap R T).mulVec := by
  intro x
  obtain ⟨f,rfl⟩ := top_onto R.chart x
  obtain ⟨u,rfl⟩ := h.proj_onto f
  exact ⟨top T.chart u,(h.quotient_apply R T hc u).symm⟩

lemma commute (hm : 1 ≤ m) (he : DefinedOver c m) (hg : DefinedOver d m) :
    h.quotientMap R T * T.mat hm = R.mat hm * h.quotientMap R T := by
  apply Matrix.ext_of_mulVec_single
  intro j
  obtain ⟨u,hu⟩ := top_onto T.chart (Pi.single j 1)
  rw [← hu, ← mulVec_mulVec, ← mulVec_mulVec, Model.mat, Model.mat,
    ← T.ladder.induce_apply (scales_phi τ hm hg), ← h.quotient_apply R T hc,
    ← h.quotient_apply R T hc, ← R.ladder.induce_apply (scales_phi τ hm he),
    h.proj_phi hc.teich]

include h in
lemma complex_factor (hm : 1 ≤ m) (he : DefinedOver c m) (hg : DefinedOver d m)
    (σ : ℂ_[p] →+* ℂ) :
    ∃ P : Matrix R.S T.S ℂ, Function.Surjective P.mulVec ∧
      P * σ.mapMatrix (T.mat hm) = σ.mapMatrix (R.mat hm) * P := by
  refine ⟨(h.quotientMap R T).map σ,?_,?_⟩
  · obtain ⟨Q,hQ⟩ := mulVec_surjective_iff_exists_right_inverse.mp (h.quotient_onto R T hc)
    apply mulVec_surjective_iff_exists_right_inverse.mpr
    refine ⟨Q.map σ,?_⟩
    rw [← Matrix.map_mul, hQ]
    exact map_one σ.mapMatrix
  · rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, ← Matrix.map_mul, ← Matrix.map_mul,
      h.commute R T hc hm he hg]

end Face

end KmsFkm.Toric

end
end
