import Mathlib
import Conjectures.Goldbach.BealFourBox.B016
import Conjectures.Goldbach.BealFourBox.A000
import Conjectures.Goldbach.BealFourBox.B000
import Conjectures.Goldbach.BealFourBox.B001
import Conjectures.Goldbach.BealFourBox.B002
import Conjectures.Goldbach.BealFourBox.B003
import Conjectures.Goldbach.BealFourBox.B006
import Conjectures.Goldbach.BealFourBox.B008
import Conjectures.Goldbach.BealFourBox.G001
import Conjectures.Goldbach.BealFourBox.L005
import Conjectures.Goldbach.BealFourBox.W002

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.ScaledModel.Padic
section
noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith Filter
namespace OAI.NumberTheory.Beal.ScaledModel
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
namespace CPLift
variable {p : ℕ} [Fact p.Prime] {F : Type}
section
variable [NormedField F] [IsAlgClosed F] [CompleteSpace F]
variable (w : PPlace K p) (e : K →+* F) (he : ∀ x, ‖e x‖ = w.place.abv x)
include he
lemma algCl :
    ∃ f : PadicAlgCl p →+* F, (∀ x, ‖f x‖ = ‖x‖) ∧ ∀ x, f (w.embedding x) = e x := by
  let i := w.extension w.embedding w.ofHom_embedding
  let := i.toRingHom.toAlgebra
  let g := w.place.extend e he
  let := g.toAlgebra
  have : IsScalarTower ℚ_[p] w.place.Completion (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  have : Algebra.IsAlgebraic w.place.Completion (PadicAlgCl p) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) _
  let f : PadicAlgCl p →ₐ[w.place.Completion] F := IsAlgClosed.lift
  have heq (x) : f (i x) = g x := f.commutes x
  refine ⟨f.toRingHom, fun x => ?_, fun x => ?_⟩
  · change NumberField.place f.toRingHom x = spectralNorm ℚ_[p] _ x
    refine spectralNorm_unique_field_norm_ext (fun y => ?_) x
    change ‖f _‖ = _
    rw [← i.commutes, heq]
    exact (w.place.norm_extend ..).trans (norm_algebraMap' ..)
  · change f _ = _
    have h : i (algebraMap _ _ x) = w.embedding x := w.extension_apply ..
    rw [← h, heq]
    exact w.place.extend_apply ..
open UniformSpace.Completion in
lemma complex :
    ∃ f : ℂ_[p] →+* F, (∀ x, ‖f x‖ = ‖x‖) ∧ ∀ x, f (w.embedding x) = e x := by
  obtain ⟨g, hg, h⟩ := algCl w e he
  have hi : Isometry g := .of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hg]
  let f := extensionHom g hi.continuous
  refine ⟨f, fun x => ?_, fun x => (extensionHom_coe ..).trans (h _)⟩
  have cf : Continuous f := continuous_extension
  refine induction_on x ?_ ?_
  · exact isClosed_eq cf.norm continuous_norm
  · intro y
    rw [show f _ = g y from extensionHom_coe .., hg]
    exact (PadicComplex.norm_extends p _).symm
end
section
variable {A B : Type} [Field A] [CharZero A] [Field B] [CharZero B]
lemma mem_range [IsAlgClosed A] (g : A →+* B) {x} (hx : IsAlgebraic ℚ x) :
    x ∈ g.range := by
  let := g.toAlgebra
  have h : x ∈ algebraicClosure A B := mem_algebraicClosure_iff.mpr (hx.tower_top A)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure A B),
    IntermediateField.mem_bot] at h
  exact h
lemma map_alg (g : A →+* B) [Algebra.IsAlgebraic ℚ A] (x : A) :
    IsAlgebraic ℚ (g x) :=
  (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom g.toRatAlgHom
lemma factor [IsAlgClosed A] (g : A →+* B) (f : K →+* B) :
    ∃ e : K →+* A, ∀ x, g (e x) = f x := by
  let f₁ := f.codRestrict g.range fun x => mem_range _ (map_alg f x)
  let h := RingEquiv.ofLeftInverse (Function.leftInverse_invFun g.injective)
  exact ⟨h.symm.toRingHom.comp f₁, fun x => congrArg Subtype.val
    (h.apply_symm_apply (f₁ x))⟩
end
section
open IsUltrametricDist
variable [NormedField F] [IsUltrametricDist F]
lemma add_error {r : ℝ} {x y x' y' z : F}
    (hx : ‖x - x'‖ ≤ r) (hy : ‖y - y'‖ ≤ r)
    (hz : ‖x + y - z‖ ≤ r) :
    ‖z - (x' + y')‖ ≤ r := by
  rw [show z - (x' + y') = -(x + y - z) + ((x - x') + (y - y')) by abel]
  exact (norm_add_le_max ..).trans (max_le ((norm_neg _).le.trans hz) ((norm_add_le_max ..).trans (max_le hx hy)))
lemma mul_error {r : ℝ} {x y x' y' z : F}
    (hx : ‖x - x'‖ ≤ r) (hy : ‖y - y'‖ ≤ r)
    (hz : ‖x * y - z‖ ≤ r) (hx' : ‖x'‖ ≤ 1) (hy' : ‖y‖ ≤ 1) :
    ‖z - x' * y'‖ ≤ r := by
  rw [show z - x' * y' = -(x * y - z) + ((x - x') * y + x' * (y - y')) by ring]
  refine (norm_add_le_max ..).trans (max_le ((norm_neg _).le.trans hz) ((norm_add_le_max ..).trans
    (max_le ?_ ?_)))
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hy').trans hx
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx').trans hy
lemma approx {A : Type} [Field A] (g : A →+* F)
    (hg : DenseRange g) {ε : ℝ} (he : 0 < ε) (x : F) :
    ∃ y, ‖x - g y‖ ≤ ε ∧ ‖g y‖ = ‖x‖ ∧ (∀ z, x = g z → y = z) := by
  by_cases hx : x ∈ Set.range g
  · obtain ⟨y, rfl⟩ := hx
    exact ⟨y, by simpa using he.le, rfl, fun _ h => g.injective h⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr (by rintro rfl; exact hx ⟨0, map_zero _⟩)
  obtain ⟨y, hy⟩ := hg.exists_dist_lt x (lt_min he hn)
  rw [dist_eq_norm, lt_min_iff] at hy
  refine ⟨y, hy.1.le, ?_, fun z e => (hx ⟨z,e.symm⟩).elim⟩
  have : ‖x‖ = ‖-g y‖ :=
    norm_eq_of_add_norm_lt_max (by rw [← sub_eq_add_neg]; exact hy.2.trans_le (le_max_left ..))
  simpa using this.symm
end
section
variable {A : Type} [NormedField A] [IsUltrametricDist A]
  [IsAlgClosed A] [CharZero A]
open UniformSpace
lemma approx_complex (w : PPlace K p) (e : K →+* A)
    (he : ∀ x, ‖e x‖ = w.place.abv x) {r : ℝ} (hr : 0 < r) :
    ∃ f : ℂ_[p] → A, (∀ x, f (w.embedding x) = e x) ∧
      (∀ x, ‖f x‖ = ‖x‖) ∧
      (∀ x y, ‖f (x+y) - (f x + f y)‖ ≤ r) ∧
      (∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖f (x*y) - f x * f y‖ ≤ r) := by
  let g := algebraMap A (Completion A)
  obtain ⟨x0,hx0⟩ : ∃ x, 1 < w.place.abv x := w.place.isNontrivial.exists_abv_gt_one
  let : NontriviallyNormedField (Completion A) := .mk ⟨(e x0 : A), by
    rwa [Completion.norm_coe, he]⟩
  have : CharZero (Completion A) := (RingHom.charZero_iff g.injective).mp inferInstance
  have : IsUltrametricDist (Completion A) := IsUltrametricDist.of_normedAlgebra A
  have : IsAlgClosed (Completion A) := IsAlgClosed.of_denseRange (K:=A) (L:=Completion A) Completion.denseRange_coe
  have norm (x) : ‖g x‖ = ‖x‖ := Completion.norm_coe _
  obtain ⟨ι, hi, hi'⟩ := complex w (g.comp e) fun x => (norm _).trans (he x)
  choose f err val exact_ using fun x => approx g Completion.denseRange_coe hr (ι x)
  refine ⟨f, fun x => exact_ _ _ (hi' x), fun x => ?_, fun x y => ?_, fun x y hx hy => ?_⟩
  · rw [← norm, val, hi]
  · rw [← norm, map_sub, map_add]
    exact add_error (err x) (err y) (by rw [← map_add]; exact err _)
  · rw [← norm, map_sub, map_mul]
    apply mul_error (err x) (err y)
    · rw [← map_mul]; exact err _
    · rw [val, hi]; exact hx
    · rw [hi]; exact hy
end
variable {κ : ℝ}
structure Spec (L : ScaledModel v κ) (i : L.I) (n : ℕ)
    (c : ℂ_[v.resPrime] → L.B) : Prop where
  alg (x) : IsAlgebraic ℚ (c x)
  emb (x : K) : c (v.embedding x) = L.emb x
  val (x) : (L.lab i).av (c x) = ‖x‖ ^ L.t i
  add (x y) :
    (L.lab i).av (c (x+y) - (c x + c y)) ≤ (L.lab i).av v.resPrime.val ^ n
  mul {x y} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (L.lab i).av (c (x*y) - c x * c y) ≤ (L.lab i).av v.resPrime.val ^ n
lemma exists_spec (L : ScaledModel v κ) (i : L.I) (n : ℕ) :
    ∃ c, Spec L i n c := by
  obtain ⟨g⟩ := (L.lab i).hasQbar
  obtain ⟨e, he⟩ := factor g L.emb
  have ht := inv_pos.mpr (L.t_pos i)
  let a := powAbs _ (L.lab i).ultra ht
  let := (a.comp g.injective).toNormedField
  have : IsUltrametricDist (AlgebraicClosure ℚ) := by
    rw [IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm]
    intro x y
    change a (g (x+y)) ≤ _
    rw [map_add]
    exact powAbs_ultra _ _ _ _ _
  have gn (x) : ‖x‖ = (L.lab i).av (g x) ^ (L.t i)⁻¹ :=
    powAbs_apply _ (L.lab i).ultra ht (g x)
  let w : PPlace K v.resPrime := ⟨v,rfl⟩
  have he' (x) : ‖e x‖ = w.place.abv x := by
    rw [gn, he, L.av_emb, ← Real.rpow_mul (v.abv.nonneg _),
      mul_inv_cancel₀ (L.t_pos i).ne', Real.rpow_one]
    rfl
  have hp := pow_pos (L.lab i).av_p_pos n
  obtain ⟨f, hfe, hf, ha, hm⟩ := approx_complex w e he'
    (Real.rpow_pos_of_pos hp (L.t i)⁻¹)
  refine ⟨g ∘ f, fun x => @map_alg _ _ _ _ _ _ g
    (AlgebraicClosure.isAlgebraic ℚ) (f x), fun x =>
    (congrArg g (hfe x)).trans (he _), fun x => ?_, fun x y => ?_, fun {x y} hx hy => ?_⟩
  · rw [← hf, gn, ← Real.rpow_mul ((L.lab i).av.nonneg _),
      inv_mul_cancel₀ (L.t_pos i).ne', Real.rpow_one]
    rfl
  · apply (Real.rpow_le_rpow_iff ((L.lab i).av.nonneg _) hp.le ht).mp
    simpa only [gn, map_add, map_sub] using! ha x y
  · apply (Real.rpow_le_rpow_iff ((L.lab i).av.nonneg _) hp.le ht).mp
    simpa only [gn, map_mul, map_sub] using! hm x y hx hy
end CPLift
variable {κ : ℝ} (L : ScaledModel v κ)
section
variable (i : L.I) (n : ℕ)
def cp : ℂ_[v.resPrime] → L.B := (CPLift.exists_spec L i n).choose
theorem cp_spec : CPLift.Spec L i n (L.cp i n) := (CPLift.exists_spec L i n).choose_spec
theorem cp_alg (x) : IsAlgebraic ℚ (L.cp i n x) := (L.cp_spec ..).alg x
@[simp] public theorem cp_embedding (x : K) :
    L.cp i n (v.embedding x) = L.emb x := (L.cp_spec ..).emb x
@[simp] public theorem av_cp (x) :
    (L.lab i).av (L.cp i n x) = ‖x‖ ^ L.t i := (L.cp_spec ..).val x
@[simp] public theorem cp_zero : L.cp i n 0 = 0 := by
  simpa using L.cp_embedding i n 0
@[simp] public theorem cp_one : L.cp i n 1 = 1 := by
  simpa [PadicComplex.coe_eq] using L.cp_embedding i n 1
theorem cp_mem_O {x} (hx : ‖x‖ ≤ 1) : L.cp i n x ∈ (L.lab i).O := by
  apply (L.lab i).mem_O_of_alg _ ((L.cp_spec ..).alg _)
  rw [av_cp]
  exact Real.rpow_le_one (norm_nonneg _) hx (L.t_pos i).le
end
section
def sec (x : ℂ_[v.resPrime]) (j : L.ι) : L.R j :=
  L.red j (L.cp j.1 (LocalModel.prec j.2) x)
variable {x y : ℂ_[v.resPrime]}
theorem eventually_cp_mem (hx : ‖x‖ ≤ 1) :
    ∀ᶠ j in L.U.toFilter, L.cp j.1 (LocalModel.prec j.2) x ∈ (L.lab j.1).S j.2 := by
  apply L.eventually_iff.mpr
  refine Eventually.of_forall fun i => ?_
  exact (L.lab i).eventually_mem_S_seq (L.cp i · x) (fun n => L.cp_mem_O i n hx)
@[simp] theorem sec_zero (j : L.ι) : L.sec 0 j = 0 := by simp [sec]
@[simp] theorem sec_one (j : L.ι) : L.sec 1 j = 1 := by simp [sec]
@[simp] theorem sec_embedding (x : 𝓞 K) (j : L.ι) :
    L.sec (v.embedding x) j = L.glob j x := by simp [sec]
@[simp] theorem sec_natCast (n : ℕ) (j : L.ι) : L.sec n j = n := by
  simpa [PadicComplex.coe_eq] using L.sec_embedding n j
@[simp] theorem sec_intCast (n : ℤ) (j : L.ι) : L.sec n j = n := by
  simpa [PadicComplex.coe_eq] using L.sec_embedding n j
theorem sec_add (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∀ᶠ j in L.U.toFilter, L.sec (x+y) j = L.sec x j + L.sec y j := by
  have hz := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  filter_upwards [L.eventually_cp_mem hx, L.eventually_cp_mem hy,
    L.eventually_cp_mem hz] with j hx hy hz
  unfold sec red
  rw [← LocalModel.red_add _ hx hy, LocalModel.red_eq_iff _ hz (Subring.add_mem _ hx hy)]
  exact (L.cp_spec ..).add x y
theorem sec_mul (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∀ᶠ j in L.U.toFilter, L.sec (x*y) j = L.sec x j * L.sec y j := by
  have hz : ‖x*y‖ ≤ 1 := by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  filter_upwards [L.eventually_cp_mem hx, L.eventually_cp_mem hy,
    L.eventually_cp_mem hz] with j hx' hy' hz'
  unfold sec red
  rw [← LocalModel.red_mul _ hx' hy', LocalModel.red_eq_iff _ hz' (Subring.mul_mem _ hx' hy')]
  exact (L.cp_spec ..).mul hx hy
theorem sec_neg (hx : ‖x‖ ≤ 1) :
    ∀ᶠ j in L.U.toFilter, L.sec (-x) j = -L.sec x j := by
  filter_upwards [L.sec_add (x := -x) (by simpa) hx] with j hj
  apply eq_neg_of_add_eq_zero_left
  simp [← hj]
theorem sec_sub (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∀ᶠ j in L.U.toFilter, L.sec (x-y) j = L.sec x j - L.sec y j := by
  filter_upwards [L.sec_add (y := -y) hx (by simpa), L.sec_neg hy] with j ha hn
  rw [sub_eq_add_neg, ha, hn, sub_eq_add_neg]
theorem sec_pow (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ∀ᶠ j in L.U.toFilter, L.sec (x^n) j = L.sec x j ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : ‖x^n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
    filter_upwards [L.sec_mul this hx, ih] with j hm ih
    rw [pow_succ, hm, ih, pow_succ]
end
end OAI.NumberTheory.Beal.ScaledModel
end
end

-- OAI.NumberTheory.Beal.Residue.Norm
section
section
noncomputable section
open NumberField Module
namespace OAI.NumberTheory.Beal.ModO
variable {K : Type*} [Field K] [NumberField K]
variable {ι : Type*} [Fintype ι]
def repConstant (b : Basis ι ℤ (𝓞 K)) : ℝ :=
  ∑ σ : K →+* ℂ, ∑ i, ‖σ (b i)‖
theorem repConstant_nonneg (b : Basis ι ℤ (𝓞 K)) : 0 ≤ repConstant b := by
  unfold repConstant
  positivity
theorem norm_le (b : Basis ι ℤ (𝓞 K)) (x : 𝓞 K) (σ : K →+* ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hx : ∀ i, |(b.equivFun x i : ℝ)| ≤ M) :
    ‖σ x‖ ≤ repConstant b * M := by
  trans (∑ i, ‖σ (b i)‖) * M
  · rw [← b.sum_repr x, Finset.sum_mul]
    simp only [map_sum]
    refine norm_sum_le_of_le _ (fun i _ => ?_)
    simp
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun τ : K →+* ℂ => ∑ i, ‖τ (b i)‖)
        (fun _ _ => by positivity) (Finset.mem_univ σ)) hM
theorem norm_rep_le {n : ℕ} [NeZero n] (b : Basis ι ℤ (𝓞 K))
    (x : ModO K n) (σ : K →+* ℂ) :
    ‖σ (rep b x)‖ ≤ repConstant b * n := by
  refine norm_le _ _ _ (Nat.cast_nonneg _) (fun i => ?_)
  obtain ⟨h₁, h₂⟩ := rep_bound b x i
  rw [abs_of_nonneg (Int.cast_nonneg h₁)]
  exact_mod_cast h₂.le
end OAI.NumberTheory.Beal.ModO
end
end
end

-- OAI.NumberTheory.Beal.Packet.Full
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Packet
open NumberField Cone ProbeCalculus
variable {ι : Type} {u : Ultrafilter ι} (L : Series u)
variable {K : Type} [Field K] {q : ℕ} {A : Type} [Fintype A]
theorem cost_tap_id (P : Packet K q A) {h : ℝ} (hh : 0 ≤ h) :
    (Read.tap (up h) (fun _ => id) : Read L (fun _ => P.env)).cost =
      Asymptotic.const u
        (2 * h * P.angle.ω * ∑ a, Real.log (Fintype.card (P.leaf a).α)) := by
  simp only [env, Read.cost_tap_id_pi,
    Read.cost_tap_id_atom_up hh, Angle.mass_side, Nat.card_eq_fintype_card]
  simp only [← map_sum, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum, Asymptotic.const_inj]
  ring
end OAI.NumberTheory.Beal.Packet
end
end
end

-- OAI.NumberTheory.Beal.Packet.Bounds
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Packet
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus WindowPrice
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A : Type} [Fintype A]
variable {v : FinPlace K} {κ : ℝ}
variable (P : Packet K q A) (L : ScaledModel v κ) [L.WindowLaws]
variable (a : A) (s : Slot K) {g h : ℝ}
theorem read_marker_le_tap :
    (P.marker a s h).read L ≤ Read.tap (up h) (fun _ => id) := by
  rw [P.read_marker]
  refine Finset.sup_le fun b _ => Finset.sup_le fun i _ => ?_
  refine ((P.markerWin a s b i).read_le_tap L le_rfl).trans (Read.le_iff.mpr ?_)
  intro W x hx
  rw [World.sees_tap] at hx ⊢
  exact ⟨hx.1, hx.2.map _⟩
theorem read_marker_zero :
    (P.marker a s 0).read L = ⊥ :=
  le_bot_iff.mp (by simpa using P.read_marker_le_tap L a s (h := 0))
theorem read_marker_mono (hle : g ≤ h) :
    (P.marker a s g).read L ≤ (P.marker a s h).read L := by
  rw [P.read_marker, P.read_marker]
  exact Finset.sup_mono_fun fun _ _ =>
    Finset.sup_mono_fun fun _ _ => Win.read_mono L _ hle le_rfl
theorem read_marker_ub (hle : g ≤ h) :
    ((P.marker a s h).read L).UB ((P.marker a s g).read L)
      (Asymptotic.const L.U (2 * q * P.angle.ω * (P.angle.leaf s.band).len * (h - g))) := by
  have hd : 2 * q * P.angle.ω * (P.angle.leaf s.band).len * (h - g) =
      ∑ b : Bool, ∑ _i : Fin q, (P.angle.side b).mass *
        (P.angle.leaf s.band).len * (h - g) := by
    simp only [Angle.mass_side, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]
  rw [P.read_marker, P.read_marker, hd, map_sum]
  refine Read.ub_finset_sup fun b _ => ?_
  rw [map_sum]
  exact Read.ub_finset_sup fun i _ => (P.markerWin a s b i).read_ub L hle
theorem read_markers_le_tap (slots : A → Multiset (Slot K)) :
    (P.markers slots h).read L ≤ Read.tap (up h) (fun _ => id) := by
  refine Read.le_iff.mpr fun _ _ hx => P.sees_markers_iff.mpr ⟨hx.assigns,
    fun _ _ _ => hx.mono (P.read_marker_le_tap L _ _)⟩
end OAI.NumberTheory.Beal.Packet
end
end
end

-- OAI.NumberTheory.Beal.Angle.Small
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Angle
open Cone
private def sin (u : ℝ) := u / Real.sqrt (1+u^2)
private lemma abs_error (u : ℝ) : |sin u - u| ≤ |u|^3 := by
  let s := Real.sqrt (1+u^2)
  change |u/s - u| ≤ _
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr (by nlinarith)
  have hsq : s^2 = 1 + u^2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := by linarith
  rw [div_sub' hs0.ne', abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
  calc |u - s*u| = |u| * (s-1) := by
        rw [abs_sub_comm, show s*u - u = u * (s-1) by ring, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr hs)]
    _ ≤ |u| * u^2 := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    _ ≤ |u| ^ 3 * s := by
        rw [← sq_abs u, ← pow_succ']
        exact le_mul_of_one_le_right (by positivity) hs
variable {η R : ℝ}
private lemma interval
    (he : 0 < η) (hR : R = (1+η)*(η^2/100)) (hR' : R ≤ η/24)
    (c : ℝ) (hc : |c| ≤ η/8) :
    ∃ I : Sector, c-R < I.lo ∧ I.hi < c+R ∧ I.mass = η^2/100 := by
  have hR0 : 0 < R := by rw [hR]; positivity
  have err (u : ℝ) (hu : |u| ≤ η/6) : |sin u - u| ≤ (η/6)^3 :=
    (abs_error u).trans (pow_le_pow_left₀ (abs_nonneg _) hu 3)
  let f (r : ℝ) := (sin (c+r) - sin (c-r))/2
  have low : f 0 < η^2/100 := by simp [f]; positivity
  have high : η^2/100 < f R := by
    have h₁ := err (c+R) (by rw [abs_le]; constructor <;> linarith [abs_le.mp hc])
    have h₂ := err (c-R) (by rw [abs_le]; constructor <;> linarith [abs_le.mp hc])
    unfold f
    linarith [abs_le.mp h₁, abs_le.mp h₂, pow_pos he 3]
  have cont : Continuous f := by unfold f sin; fun_prop (disch := intro; positivity)
  obtain ⟨r, ⟨hr, hr'⟩, hm⟩ :=
    intermediate_value_Ioo hR0.le cont.continuousOn ⟨low, high⟩
  refine ⟨⟨c-r,c+r,by linarith⟩, sub_lt_sub_left hr' c, by simpa using hr',
    (Sector.mass_eq _).trans hm⟩
private lemma share {x y z r₁ r₂ r : ℝ} (he : 0 < η)
    (hR : R ≤ η/24) (hR' : R ≤ η^2/50)
    (x₁ : -η/8-R ≤ x) (x₂ : x ≤ -η/8+R)
    (y₁ : η/8-R ≤ y) (y₂ : y ≤ η/8+R)
    (z₁ : -R ≤ z) (z₂ : z ≤ R)
    (hr : 0 ≤ r) (heq : r₁+r₂=r) (hv : r₁*x+r₂*y=r*z) :
    r₁ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) ∧ r₂ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) := by
  have hy : η/6 ≤ y-x := by linarith
  have key : |r₁-r₂| ≤ r*η := by
    apply le_of_mul_le_mul_right ?_ (show 0 < y-x by linarith)
    rw [← abs_of_pos (show 0 < y-x by linarith)]
    rw [← abs_mul, abs_of_pos (show 0 < y-x by linarith)]
    have e : (r₁-r₂)*(y-x) = r*(x+y-2*z) := by
      linear_combination -2 * hv + (x+y) * heq
    rw [e, abs_mul, abs_of_nonneg hr, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hr
    have ηhy := mul_le_mul_of_nonneg_left hy he.le
    rw [abs_le]
    constructor <;> linarith
  rw [abs_le] at key
  constructor <;> constructor <;> linarith
theorem exists_angle (he : 0 < η) (he' : η ≤ 1/10) :
    ∃ g : Angle, g.η = η := by
  obtain ⟨R,hReq⟩ := @exists_eq ℝ ((1+η)*(η^2/100))
  have hR0 : 0 < R := by rw [hReq]; positivity
  have hR' : R ≤ η^2/50 := by
    rw [hReq]
    linarith [mul_le_mul_of_nonneg_right he' (sq_nonneg η)]
  have hR : R ≤ η/24 := by linarith [mul_le_mul_of_nonneg_left he' he.le]
  obtain ⟨l, l₁, l₂, lm⟩ := interval he hReq hR (-η/8) (by rw [abs_le]; constructor <;> linarith)
  obtain ⟨r, r₁, r₂, rm⟩ := interval he hReq hR (η/8) (by rw [abs_le]; constructor <;> linarith)
  obtain ⟨m, m₁, m₂, mm⟩ := interval he hReq hR 0 (by rw [abs_zero]; positivity)
  exact ⟨{
    η := η
    pos := he
    small := he'
    ω := η^2/100
    omega_eq := rfl
    all := ⟨-1,1,by norm_num⟩
    left := l
    right := r
    mid := m
    wide := ⟨-R,R,by linarith⟩
    left_le := by simp only [Sector.le_iff]; constructor <;> linarith
    right_le := by simp only [Sector.le_iff]; constructor <;> linarith
    mid_le_wide := by simp only [Sector.le_iff]; constructor <;> linarith
    wide_le := by simp only [Sector.le_iff]; constructor <;> linarith
    all_lo := le_rfl
    all_hi := le_rfl
    left_lt_wide := by dsimp; linarith
    wide_lt_right := by dsimp; linarith
    mass_left := lm
    mass_right := rm
    mass_mid := mm
    mass_wide_le := by
      rw [Sector.mass_eq, ← hReq]
      simp only [neg_sq, neg_div]
      have : R / Real.sqrt (1 + R^2) ≤ R :=
        div_le_self hR0.le (Real.one_le_sqrt.mpr (by nlinarith))
      linarith
    mean_lo := by dsimp; linarith
    mean_hi := by dsimp; linarith
    radii_wide := fun hx hy hz =>
      share he hR hR' (l₁.le.trans hx.1) (hx.2.trans l₂.le)
        (r₁.le.trans hy.1) (hy.2.trans r₂.le) hz.1 hz.2
  }, rfl⟩
def of (η : ℝ) (he : 0 < η) (he' : η ≤ 1/10) : Angle :=
  (exists_angle he he').choose
@[simp] theorem of_eta (he : 0 < η) (he' : η ≤ 1/10) : (of η he he').η = η :=
  (exists_angle he he').choose_spec
instance : Nonempty Angle := ⟨of (1/10) (by norm_num) le_rfl⟩
end OAI.NumberTheory.Beal.Angle
end
end
end
