import Mathlib.Tactic.FunProp
import Conjectures.LogRank.SzQuarter.Part04

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.TangentSeed.Ridge
noncomputable section
namespace LogRank.TangentSeed
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets ScaleAlgebra TangentAlgebra
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq V]
  {Θ D Q C : Mat V} {X : Matrix U V ℝ}

structure Ridge (Q Θ D : Mat V) : Prop where
  pd : D.PosDef
  gram : Dom Q D
  physical : Dom ((1/256:ℝ) • Θ) D
  price : (D-Q).trace ≤ 1/16

theorem ridge (hq : Q.PosSemidef) (ht : Θ.PosSemidef) (htr : Θ.trace ≤ 4) :
    ∃ D, Ridge Q Θ D := by
  let δ := (1/256:ℝ) / ((Fintype.card V:ℝ) + 1)
  let D := Q + (1/256:ℝ) • Θ + δ • (1 : Mat V)
  have hp : 0 < δ := by unfold δ; positivity
  have hi : (δ • (1 : Mat V)).PosDef := PosDef.one.smul hp
  have ha := ht.smul (by norm_num : (0:ℝ) ≤ 1/256)
  have he : D-Q = (1/256:ℝ) • Θ + δ • (1 : Mat V) := by unfold D; abel
  refine ⟨D,PosDef.posSemidef_add (hq.add ha) hi,Dom.of_psd ?_,Dom.of_psd ?_,?_⟩
  · rw [he]
    exact ha.add hi.posSemidef
  · rw [show D-(1/256:ℝ) • Θ = Q + δ • (1 : Mat V) by unfold D; abel]
    exact hq.add hi.posSemidef
  · rw [he,trace_add,trace_smul,trace_smul,trace_one,smul_eq_mul,smul_eq_mul]
    have h : δ * ((Fintype.card V:ℝ)+1) = 1/256 := div_mul_cancel₀ _ (by positivity)
    linarith

lemma Ridge.metric (h : Ridge Q Θ D) (ht : Θ.PosSemidef) :
    ∃ C : Mat V, C.PosSemidef ∧ C * D * C = Θ ∧ Contractive ((1/16:ℝ) • C) := by
  obtain ⟨C,hc,he⟩ := TangentStates.solve h.pd ht
  refine ⟨C,hc,he,TangentStates.solve_small h.pd (hc.smul (by norm_num : (0:ℝ) ≤ 1/16)) ?_⟩
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,he,show (1/16:ℝ)*(1/16)=1/256 by norm_num]
  exact h.physical

end LogRank.TangentSeed
end

-- LogRank.TangentSeed.Fidelity
noncomputable section
namespace LogRank.TangentSeed
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets ScaleAlgebra TangentAlgebra
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq V]
  {Θ D Q C : Mat V} {X : Matrix U V ℝ}

omit [DecidableEq V] in
lemma cogram_eq {I J : Type} [Fintype I] [Fintype J] {A : Matrix V I ℝ} {B : Matrix V J ℝ}
    (h : A*Aᵀ = B*Bᵀ) (X : Matrix U V ℝ) :
    nuclear (X*A) = nuclear (X*B) := by
  have he := product_eq (show Aᵀᵀ*Aᵀ = Bᵀᵀ*Bᵀ by simpa only [transpose_transpose] using h) X
  rwa [ScaleNuclear.flip,ScaleNuclear.flip Bᵀ,transpose_transpose,transpose_transpose] at he

lemma fidelity_trace (hd : D.PosSemidef) (ht : Θ.PosSemidef) (hc : C.PosSemidef)
    (he : C * D * C = Θ) :
    nuclear (root hd * root ht) = (C * D).trace := by
  have ha : root ht * (root ht)ᵀ = (C * root hd) * (C * root hd)ᵀ := by
    rw [root_symm,root_mul,transpose_mul,root_symm,symm_of_psd hc,← Matrix.mul_assoc,
      Matrix.mul_assoc C,root_mul,he]
  have hb := psd_compress hc (root hd)
  rw [root_symm] at hb
  rw [cogram_eq ha,← Matrix.mul_assoc,ScaleNuclear.psd_eq hb,trace_mul_cycle,root_mul,
    trace_mul_comm]

lemma Ridge.fidelity (h : Ridge (Xᵀ*X) Θ D) (ht : Θ.PosSemidef) (htr : Θ.trace ≤ 4) :
    nuclear (X * root ht) ≤ nuclear (root h.pd.posSemidef * root ht) ∧
    nuclear (root h.pd.posSemidef * root ht) ≤ nuclear (X * root ht) + 1/2 := by
  let hd := h.pd.posSemidef
  have hp : (D-Xᵀ*X).PosSemidef :=
    h.gram.psd (symm_of_psd (gram_psd X)) (symm_of_psd hd)
  have hh := ps_test (root_psd hd) (root_psd (gram_psd X))
  rw [root_mul,root_mul,ScaleNuclear.psd_eq hp] at hh
  have hf : fnorm (root hd - root (gram_psd X)) ≤ 1/4 :=
    (fnorm_iff (by norm_num : (0:ℝ) ≤ 1/4)).mpr
      (hh.trans (h.price.trans (by norm_num : (1:ℝ)/16 ≤ (1/4:ℝ)^2)))
  have hx : fnorm (root ht) ≤ 2 := by
    rw [fnorm,hs2_tr,root_gram,sqrt_le_iff]
    exact ⟨by norm_num,htr.trans (by norm_num)⟩
  constructor
  · have hu := product_le (A := X) (C := root hd) (by rw [root_gram]; exact h.gram) (root ht)
    rwa [root_symm] at hu
  · have he := product_eq (C := X) (root_gram (gram_psd X)) (root ht)
    rw [root_symm] at he
    have hs := variation (root hd * root ht) (root (gram_psd X) * root ht)
    rw [← Matrix.sub_mul] at hs
    have hw := hs.trans ((schatten' (root hd - root (gram_psd X)) (root ht)).trans (mul_le_mul hf hx (fnorm_nn (root ht)) (by norm_num)))
    rw [← he,← sub_le_iff_le_add']
    exact (le_abs_self _).trans (hw.trans (by norm_num))

end LogRank.TangentSeed
end

-- LogRank.TangentSeed.Metric
noncomputable section
namespace LogRank.TangentSeed
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets ScaleAlgebra TangentAlgebra
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq V]
  {Θ D Q C A : Mat V} {X : Matrix U V ℝ}

variable {p : ℝ}

structure Metric (X : Matrix U V ℝ) (ht : Θ.PosSemidef)
    (p : ℝ) (A : Mat V) (Ω : State V) : Prop where
  lower : 1/2 ≤ p
  first : nuclear (X * root ht) ≤ p
  second : p ≤ 2 * nuclear (X * root ht)
  bounded : Op A 8
  dom : Dom ((X*A)ᵀ * (X*A)) Ω.A
  exactness : p^2 • (A * Ω.A * Aᵀ) = Θ

lemma rescale_op (hc : C.PosSemidef) (hs : Contractive ((1/16:ℝ) • C))
    (hp : 1/2 ≤ p) : Op ((√p)⁻¹ • root hc) 8 := by
  have hh : Op (root hc) 4 := by
    refine ⟨by norm_num,fun v => ?_⟩
    have hv := hs.le v
    rw [PowersEntropy.quad_smul] at hv
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (vnorm_nn _))
    rw [vnorm_sq,← quad_gram,root_gram,mul_pow,vnorm_sq]
    linarith
  have he : 1/2 ≤ √p := Real.le_sqrt_of_sq_le (by linarith)
  refine (hh.scale (inv_nonneg.mpr (sqrt_nonneg _))).mono ?_
  rw [inv_mul_le_iff₀ (by linarith : 0 < √p)]
  linarith

lemma rescale_gram (hc : C.PosSemidef) (hp : 0 < p)
    (ha : A = (√p)⁻¹ • root hc) : A * Aᵀ = p⁻¹ • C := by
  rw [ha,transpose_smul,root_symm,Matrix.smul_mul,Matrix.mul_smul,smul_smul,root_mul,
    ← mul_inv, mul_self_sqrt hp.le]

omit [DecidableEq V] in
lemma rescale_trace (he : A * Aᵀ = p⁻¹ • C) (hp : 0 < p)
    (hh : (C * D).trace = p) : (Aᵀ * D * A).trace = 1 := by
  rw [trace_mul_cycle,he,Matrix.smul_mul,trace_smul,hh,smul_eq_mul,
    inv_mul_cancel₀ hp.ne']

omit [DecidableEq V] in
lemma rescale_exact (he : A * Aᵀ = p⁻¹ • C) (hp : 0 < p)
    (h : C * D * C = Θ) : p^2 • (A * (Aᵀ * D * A) * Aᵀ) = Θ := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ A Aᵀ,he,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul,h,
    show p^2*p⁻¹*p⁻¹=1 by field_simp,one_smul]

theorem metric (ht : Θ.PosSemidef) (htr : Θ.trace ≤ 4)
    (hl : 1/2 ≤ nuclear (X * root ht)) :
    ∃ p A Ω, Metric X ht p A Ω := by
  obtain ⟨D,hd⟩ := ridge (gram_psd X) ht htr
  obtain ⟨C,hc,he,hs⟩ := hd.metric ht
  obtain ⟨hu,hv⟩ := hd.fidelity ht htr
  rw [fidelity_trace hd.pd.posSemidef ht hc he] at hu hv
  let p := (C * D).trace
  have hp : 1/2 ≤ p := hl.trans hu
  have hp' : 0 < p := by linarith
  let A := (√p)⁻¹ • root hc
  have ha : A * Aᵀ = p⁻¹ • C := rescale_gram hc hp' rfl
  let Ω : State V := ⟨Aᵀ * D * A,psd_compress hd.pd.posSemidef A,rescale_trace ha hp' rfl⟩
  refine ⟨p,A,Ω,hp,hu,?_,rescale_op hc hs hp,?_,rescale_exact ha hp' he⟩
  · unfold p
    linarith
  · rw [transpose_mul]
    simpa only [Ω,Matrix.mul_assoc] using hd.gram.compress A

end LogRank.TangentSeed
end

-- LogRank.TangentSeed.Transport
noncomputable section
namespace LogRank.TangentSeed
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets ScaleAlgebra TangentAlgebra
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq V]
  {Θ D Q C A : Mat V} {X : Matrix U V ℝ}

variable {p : ℝ} {ht : Θ.PosSemidef} {Ω : State V}

lemma state_root_norm (Ω : State V) : fnorm (root Ω.psd) = 1 := by
  rw [fnorm,hs2_tr,root_gram,Ω.tr,sqrt_one]

lemma Metric.pos (h : Metric X ht p A Ω) : 0 < p := by linarith [h.lower]

theorem Metric.transport (h : Metric X ht p A Ω) (Y : Matrix W V ℝ) :
    nuclear (Y * root ht) = p * nuclear ((Y*A) * root Ω.psd) := by
  let E := p • (A * root Ω.psd)
  have he : root ht * (root ht)ᵀ = E * Eᵀ := by
    unfold E
    rw [root_symm,root_mul,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      transpose_mul,root_symm,← Matrix.mul_assoc,Matrix.mul_assoc A,root_mul,← sq,h.exactness]
  rw [cogram_eq he]
  unfold E
  rw [Matrix.mul_smul,← Matrix.mul_assoc,ScaleNuclear.scale,abs_of_pos h.pos]

lemma Metric.estimate (h : Metric X ht p A Ω) (Y : Matrix W V ℝ) :
    nuclear (Y * root ht) ≤ p * fnorm (Y*A) := by
  rw [h.transport]
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  exact (schatten' _ _).trans_eq (by rw [state_root_norm,mul_one])

lemma Metric.energy (h : Metric X ht p A Ω) : fnorm (X*A)^2 ≤ 1 := by
  rw [fnorm_sq,hs2_tr]
  exact h.dom.trace_le.trans_eq Ω.tr

lemma Metric.variation (h : Metric X ht p A Ω) {Y : Matrix W V ℝ} {δ : ℝ}
    (hd : 0 ≤ δ) (he : δ * nuclear (X * root ht) < nuclear (Y * root ht)) :
    δ^2/4 < fnorm (Y*A)^2 := by
  have hv : δ/2 < fnorm (Y*A) := by
    apply lt_of_mul_lt_mul_left _ h.pos.le
    exact lt_of_le_of_lt (by linarith only [mul_le_mul_of_nonneg_left h.second hd] :
      p * (δ/2) ≤ δ * nuclear (X * root ht)) (he.trans_le (h.estimate Y))
  rw [show δ^2/4 = (δ/2)^2 by ring]
  exact pow_lt_pow_left₀ hv (by positivity) (by decide)

end LogRank.TangentSeed
end

-- LogRank.TangentSeed.Certificate
noncomputable section
namespace LogRank.TangentSeed
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets ScaleAlgebra TangentAlgebra
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq V]
  {Θ D Q C A : Mat V} {X : Matrix U V ℝ}

variable {p : ℝ} {ht : Θ.PosSemidef} {Ω : State V}

def Controlled (Z : Matrix W V ℝ) (Ω : State V) (R ε : ℝ) : Prop :=
  ∃ Δ : Mat V, Δ.PosSemidef ∧ Δ.trace ≤ ε^2 ∧ Dom (Zᵀ * Z) (R^2 • Ω.A + Δ)

variable {R ε w G : ℝ} {Z : Matrix W V ℝ}

lemma Controlled.factor (h : Controlled Z Ω R ε) (hr : 0 ≤ R) (he : 0 ≤ ε) :
    ∃ T : Matrix W V ℝ, Op T R ∧ fnorm (Z - T * root Ω.psd) ≤ ε := by
  obtain ⟨Δ,hp,ht',hd⟩ := h
  have hu : Dom (Zᵀ * Z)
      ((R • root Ω.psd)ᵀ * (R • root Ω.psd) + (root hp)ᵀ * root hp) := by
    rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,root_gram,root_gram,← sq]
    exact hd
  obtain ⟨T,hT,hf⟩ := approximate_factor hr hu
  refine ⟨T,hT,hf.trans ?_⟩
  rwa [fnorm_iff he,hs2_tr,root_gram]

lemma Controlled.test (h : Controlled Z Ω R ε) (hr : 0 < R) (he : 0 ≤ ε)
    (D : Matrix W V ℝ) :
    ip Z D ≤ R * nuclear (D * root Ω.psd) + ε * fnorm D := by
  obtain ⟨T,hT,hf⟩ := h.factor hr.le he
  have hs := op_dual hT hr (D * root Ω.psd)
  rw [← root_symm Ω.psd,← right_adjoint,root_symm] at hs
  have hu := (le_abs_self _).trans ((ip_bound (Z - T * root Ω.psd) D).trans
    (mul_le_mul_of_nonneg_right hf (fnorm_nn _)))
  rw [ip_sub] at hu
  linarith only [hu,hs]

theorem Metric.gain (h : Metric X ht p A Ω) (hz : Controlled Z Ω R ε)
    (hr : 0 < R) (he : 0 ≤ ε) (hw : 0 ≤ w) (he' : ε*G ≤ w/2)
    {Y : Matrix W V ℝ} (hg : fnorm (Y*A) ≤ G) (htest : w ≤ ip Z (Y*A)) :
    nuclear (X * root ht) * w / 2 ≤ R * nuclear (Y * root ht) := by
  have hh := htest.trans (hz.test hr he _)
  have h₁ : w/2 ≤ R * nuclear (Y*A * root Ω.psd) := by
    linarith only [hh,he',mul_le_mul_of_nonneg_left hg he]
  rw [h.transport Y]
  linarith only [mul_le_mul_of_nonneg_left h₁ h.pos.le,mul_le_mul_of_nonneg_right h.first hw]

end LogRank.TangentSeed
end

-- LogRank.ScaleTransfer.Complex
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H J I : Type} [Fintype H] [Fintype J] {r : ℝ}

lemma cnorm_nn (x : H → ℂ) : 0 ≤ cnorm x := sqrt_nonneg _

lemma cnorm_sq (x : H → ℂ) : cnorm x ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma cnorm_iff {x : H → ℂ} (hr : 0 ≤ r) :
    cnorm x ≤ r ↔ ∑ i, ‖x i‖ ^ 2 ≤ r^2 := by
  rw [cnorm, sqrt_le_iff, and_iff_right hr]

lemma cnorm_mul (x : H → ℂ) : x ⬝ᵥ star x = ((cnorm x ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.mul_conj,
    cnorm_sq,Complex.ofReal_sum,Complex.normSq_eq_norm_sq]

lemma cnorm_star_mul (x : H → ℂ) : star x ⬝ᵥ x = ((cnorm x ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct_comm, cnorm_mul]

lemma cnorm_eq (x : H → ℂ) : cnorm x ^ 2 = (x ⬝ᵥ star x).re := by
  rw [cnorm_mul,Complex.ofReal_re]

lemma cnorm_star (x : H → ℂ) : cnorm (star x) = cnorm x := by
  simp only [cnorm,Pi.star_apply,norm_star]

lemma cnorm_zero : cnorm (0 : H → ℂ) = 0 := by simp [cnorm]

lemma cnorm_coord (x : H → ℂ) (i : H) : ‖x i‖ ≤ cnorm x := by
  refine le_of_sq_le_sq ?_ (cnorm_nn _)
  rw [cnorm_sq]
  exact single_le_sum (fun j _ => sq_nonneg ‖x j‖) (mem_univ i)

lemma cnorm_eq_zero {x : H → ℂ} : cnorm x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_,fun h => h ▸ cnorm_zero⟩
  funext i
  exact norm_le_zero_iff.mp ((cnorm_coord x i).trans_eq h)

lemma cs (x y : H → ℂ) : ‖x ⬝ᵥ y‖ ≤ cnorm x * cnorm y := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ (fun i => ‖x i‖) (fun i => ‖y i‖)

lemma cnorm_smul (c : ℂ) (v : H → ℂ) : cnorm (c • v) = ‖c‖ * cnorm v := by
  simp only [cnorm,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,
    ← Finset.mul_sum, sqrt_mul (sq_nonneg _),sqrt_sq (norm_nonneg _)]

lemma cnorm_real_smul (c : ℝ) (v : H → ℂ) : cnorm ((c:ℂ) • v) = |c| * cnorm v := by
  rw [cnorm_smul,Complex.norm_real,Real.norm_eq_abs]

lemma cnorm_add_sq (x y : H → ℂ) :
    cnorm (x + y)^2 = cnorm x^2 + cnorm y^2 + 2*(x ⬝ᵥ star y).re := by
  simp only [cnorm_sq, Pi.add_apply,Complex.sq_norm,Complex.normSq_add,dotProduct,
    Pi.star_apply, Complex.star_def, Complex.re_sum, sum_add_distrib, ← Finset.mul_sum]

lemma cnorm_sub_sq (x y : H → ℂ) :
    cnorm (x - y)^2 = cnorm x^2 + cnorm y^2 - 2*(x ⬝ᵥ star y).re := by
  simp only [cnorm_sq, Pi.sub_apply,Complex.sq_norm,Complex.normSq_sub,dotProduct,
    Pi.star_apply, Complex.star_def, Complex.re_sum, sum_add_distrib,sum_sub_distrib,
    ← Finset.mul_sum]

lemma cnorm_add (x y : H → ℂ) : cnorm (x+y) ≤ cnorm x + cnorm y := by
  have h := (Complex.re_le_norm _).trans (cs x (star y))
  rw [cnorm_star] at h
  refine le_of_sq_le_sq ?_ (add_nonneg (cnorm_nn _) (cnorm_nn _))
  rw [cnorm_add_sq]
  linarith

lemma cnorm_neg (x : H → ℂ) : cnorm (-x) = cnorm x := by simp [cnorm]

lemma cnorm_sub (x y : H → ℂ) : cnorm (x-y) ≤ cnorm x + cnorm y := by
  simpa only [sub_eq_add_neg,cnorm_neg] using cnorm_add x (-y)

lemma cnorm_sum (s : Finset I) (x : I → H → ℂ) :
    cnorm (∑ i ∈ s, x i) ≤ ∑ i ∈ s, cnorm (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [cnorm_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (cnorm_add _ _).trans (add_le_add_right ih _)

def unitDual (v : H → ℂ) : H → ℂ := (cnorm v : ℂ)⁻¹ • star v

lemma dual_pair (v : H → ℂ) : v ⬝ᵥ unitDual v = (cnorm v : ℂ) := by
  rw [unitDual, dotProduct_smul, smul_eq_mul, cnorm_mul, Complex.ofReal_pow, sq]
  by_cases h : (cnorm v:ℂ) = 0
  · simp [h]
  rw [inv_mul_cancel_left₀ h]

lemma dual_one {v : H → ℂ} (hv : 0 < cnorm v) : cnorm (unitDual v) = 1 := by
  rw [unitDual,cnorm_smul,cnorm_star,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hv,inv_mul_cancel₀ hv.ne']

lemma dual_le (v : H → ℂ) : cnorm (unitDual v) ≤ 1 := by
  rcases (cnorm_nn v).eq_or_lt with h|h
  · simp [unitDual,← h,cnorm_zero]
  exact (dual_one h).le

lemma cnorm_dual_bound {v : H → ℂ}
    (h : ∀ u, cnorm u ≤ 1 → ‖v ⬝ᵥ u‖ ≤ r) : cnorm v ≤ r := by
  have hu := h _ (dual_le v)
  rwa [dual_pair,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cnorm_nn _)] at hu

lemma continuous_cnorm : Continuous (cnorm (V := H)) := by unfold cnorm; fun_prop

lemma compact_cball (H : Type) [Fintype H] {r : ℝ} (hr : 0 ≤ r) :
    IsCompact {x : H → ℂ | cnorm x ≤ r} := by
  apply (isCompact_closedBall (0 : H → ℂ) r).of_isClosed_subset
    (isClosed_le continuous_cnorm continuous_const)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg hr).mpr fun i => (cnorm_coord x i).trans hx

def lift (v : H → ℝ) : H → ℂ := fun i => v i

lemma cnorm_lift (v : H → ℝ) : cnorm (lift v) = vnorm v := by
  simp only [cnorm,vnorm,lift,Complex.norm_real,Real.norm_eq_abs,sq_abs,dot_sq]

lemma dot_lift (v w : H → ℝ) :
    lift v ⬝ᵥ lift w = ((v ⬝ᵥ w:ℝ):ℂ) := by
  simp only [dotProduct,lift,Complex.ofReal_sum,Complex.ofReal_mul]

lemma cnorm_parts (v : H → ℂ) :
    cnorm v ^ 2 = vnorm (fun i => (v i).re)^2 + vnorm (fun i => (v i).im)^2 := by
  simp only [cnorm_sq,vnorm_sq,Complex.sq_norm,Complex.normSq_apply,dotProduct,sum_add_distrib]

omit [Fintype J] in
lemma mul_lift (A : Matrix J H ℝ) (v : H → ℝ) :
    A.map Complex.ofReal *ᵥ lift v = lift (A *ᵥ v) := by
  funext i
  exact dot_lift _ _

omit [Fintype J] in
lemma mul_re (A : Matrix J H ℝ) (v : H → ℂ) :
    (fun i => ((A.map Complex.ofReal *ᵥ v) i).re) = A *ᵥ (fun i => (v i).re) := by
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply,
    Complex.re_sum,Complex.re_ofReal_mul]

omit [Fintype J] in
lemma mul_im (A : Matrix J H ℝ) (v : H → ℂ) :
    (fun i => ((A.map Complex.ofReal *ᵥ v) i).im) = A *ᵥ (fun i => (v i).im) := by
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply,
    Complex.im_sum,Complex.im_ofReal_mul]

lemma boundC {A : Matrix J H ℝ} (h : Bound A r) (hr : 0 ≤ r) (v : H → ℂ) :
    cnorm (A.map Complex.ofReal *ᵥ v) ≤ r * cnorm v := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hr (cnorm_nn _))
  rw [mul_pow,cnorm_parts,cnorm_parts,mul_re,mul_im,mul_add]
  exact add_le_add (by rw [← mul_pow]; exact pow_le_pow_left₀ (vnorm_nn _) (h _) _)
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (vnorm_nn _) (h _) _)

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleCuts.Complex
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord
open ScaleModel (Op)

variable {X U V Z W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Fintype W] [Fintype I] [Fintype J] {A : Matrix Z (U × V) ℝ}
  {u : U → ℝ} {v : V → ℝ} {C D K R a p b ε M : ℝ} {L : ℕ}

lemma part_bounds (w : U → ℂ) :
    vnorm (fun i => (w i).re) ≤ cnorm w ∧ vnorm (fun i => (w i).im) ≤ cnorm w := by
  constructor
  · apply le_of_sq_le_sq _ (cnorm_nn _)
    rw [cnorm_parts]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · apply le_of_sq_le_sq _ (cnorm_nn _)
    rw [cnorm_parts]
    exact le_add_of_nonneg_left (sq_nonneg _)

lemma real_test {w : U → ℂ} {B : ℝ}
    (h : cnorm ((A.map Complex.ofReal) *ᵥ productPair w (lift v)) ≤ B) :
    vnorm (A *ᵥ prodVec (fun i => (w i).re) v) ≤ B ∧
    vnorm (A *ᵥ prodVec (fun i => (w i).im) v) ≤ B := by
  have hp := part_bounds ((A.map Complex.ofReal) *ᵥ productPair w (lift v))
  rw [mul_re,mul_im] at hp
  simp only [productPair,lift,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,zero_add] at hp
  exact ⟨hp.1.trans h,hp.2.trans h⟩

lemma pass_right (hm : 0 ≤ M)
    (h : ∀ v, vnorm (A *ᵥ prodVec u v) ≤ M * vnorm v) (w : V → ℂ) :
    cnorm ((A.map Complex.ofReal) *ᵥ productPair (lift u) w) ≤ M * cnorm w := by
  apply le_of_sq_le_sq _ (mul_nonneg hm (cnorm_nn _))
  rw [mul_pow,cnorm_parts,cnorm_parts,mul_re,mul_im,mul_add]
  simp only [productPair,lift,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  simp only [← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (vnorm_nn _) (h fun i => (w i).re) 2)
    (pow_le_pow_left₀ (vnorm_nn _) (h fun i => (w i).im) 2)

omit [Fintype U] [Fintype V] in
lemma complex_left (w : U → ℂ) (z : V → ℂ) :
    productPair w z = productPair (lift fun i => (w i).re) z +
      Complex.I • productPair (lift fun i => (w i).im) z := by
  funext i
  simp only [productPair,lift,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [← mul_assoc,← add_mul,mul_comm Complex.I,Complex.re_add_im]

lemma pass_left {P : Finset (V → ℝ)} (hm : 0 ≤ M)
    (h : ∀ u : U → ℝ, vnorm u ≤ 1 →
      (∀ v ∈ P, vnorm (A *ᵥ prodVec u v) ≤ 4) →
      ∀ v, vnorm (A *ᵥ prodVec u v) ≤ M * vnorm v)
    (w : U → ℂ) (hw : cnorm w ≤ 1)
    (hp : ∀ v ∈ P, cnorm ((A.map Complex.ofReal) *ᵥ productPair w (lift v)) ≤ 4)
    (z : V → ℂ) :
    cnorm ((A.map Complex.ofReal) *ᵥ productPair w z) ≤ 2*M * cnorm z := by
  have h₁ := pass_right hm (h _ ((part_bounds w).1.trans hw)
    (fun v hv => (real_test (hp v hv)).1)) z
  have h₂ := pass_right hm (h _ ((part_bounds w).2.trans hw)
    (fun v hv => (real_test (hp v hv)).2)) z
  rw [complex_left,mulVec_add,mulVec_smul]
  apply (cnorm_add _ _).trans
  rw [cnorm_smul,Complex.norm_I,one_mul]
  linarith only [h₁,h₂]

lemma scale_right (h : ∀ v, vnorm v ≤ 1 → vnorm (A *ᵥ prodVec u v) ≤ M) :
    ∀ v, vnorm (A *ᵥ prodVec u v) ≤ M * vnorm v := by
  intro v
  rcases (vnorm_nn v).eq_or_lt with he|he
  · have hv := ScaleModel.vnorm_eq_zero.mp he.symm
    subst v
    simp [show prodVec u (0 : V → ℝ) = 0 by ext; simp [prodVec]]
  have h₁ := h ((vnorm v)⁻¹ • v) (by
    rw [vnorm_scale,abs_of_pos (inv_pos.mpr he),inv_mul_cancel₀ he.ne'])
  have h₂ : prodVec u ((vnorm v)⁻¹ • v) = (vnorm v)⁻¹ • prodVec u v := by
    ext; simp only [prodVec,Pi.smul_apply,smul_eq_mul]; ring
  rw [h₂,mulVec_smul,vnorm_scale,abs_of_pos (inv_pos.mpr he),inv_mul_eq_div,
    div_le_iff₀ he] at h₁
  exact h₁

end LogRank.ScaleCuts
end

-- LogRank.ScaleCuts.Greedy
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V : Type} {p : ℝ} {F : X → V → Prop} {P : V → Prop}

def Responds (P : V → Prop) (F : X → V → Prop) (p : ℝ) : Prop :=
  ∀ S : Finset X, ∀ [Nonempty S], ∃ v, P v ∧ p < (Law.uniform S).prob (fun x => F x.val v)

lemma keep_few (h : Responds P F p) (S : Finset X) (hs : S.Nonempty) :
    ∃ v, P v ∧ ((S.filter fun x => ¬ F x v).card:ℝ) ≤ S.card * exp (-p) := by
  have : Nonempty S := by obtain ⟨x,hx⟩ := hs; exact ⟨⟨x,hx⟩⟩
  obtain ⟨v,hv,hp⟩ := h S
  have hc : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hsum : (∑ i : S, if F i.val v then (1:ℝ) else 0) =
      ((S.filter fun x => F x v).card:ℝ) := by
    rw [sum_coe_sort S (fun i => if F i v then (1:ℝ) else 0),← sum_filter,sum_const,
      nsmul_eq_mul,mul_one]
  rw [Law.prob_E,Law.uniform_E,Fintype.card_coe,hsum,lt_div_iff₀ hc] at hp
  have hh := congrArg (Nat.cast : ℕ → ℝ) (card_filter_add_card_filter_not (s := S)
    (fun x => F x v))
  rw [Nat.cast_add] at hh
  exact ⟨v,hv,by linarith only [hh,hp,mul_le_mul_of_nonneg_left (add_one_le_exp (-p)) hc.le]⟩

theorem greedy (h : Responds P F p) (S : Finset X) (n : ℕ) :
    ∃ (T : Finset V) (E : Finset X), T.card ≤ n ∧ (∀ v ∈ T, P v) ∧
      (∀ x ∈ S, x ∉ E → ∃ v ∈ T, F x v) ∧ (E.card:ℝ) ≤ S.card * exp (-(n:ℝ)*p) := by
  induction n generalizing S with
  | zero => exact ⟨∅,S,by simp,by simp,fun _ hx hn => (hn hx).elim,by simp⟩
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with hs|hs
    · subst S
      exact ⟨∅,∅,by simp,by simp,by simp,by simp⟩
    obtain ⟨v,hv,hc⟩ := keep_few h S hs
    obtain ⟨T,E,ht,hg,hf,he⟩ := ih (S.filter fun x => ¬ F x v)
    refine ⟨insert v T,E,(card_insert_le _ _).trans (by omega),?_,?_,?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · exact hv
      exact hg u hu
    · intro x hx hE
      by_cases h₀ : F x v
      · exact ⟨v,mem_insert_self _ _,h₀⟩
      obtain ⟨w,hw,hw'⟩ := hf x (mem_filter.mpr ⟨hx,h₀⟩) hE
      exact ⟨w,mem_insert_of_mem hw,hw'⟩
    · apply he.trans
      apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans_eq
      rw [mul_assoc,← exp_add,Nat.cast_succ]
      ring_nf

theorem hitting (h : Responds P F p) (S : Finset X) (n : ℕ)
    (hn : (S.card:ℝ) < exp ((n:ℝ)*p)) :
    ∃ T : Finset V, T.card ≤ n ∧ (∀ v ∈ T, P v) ∧ ∀ x ∈ S, ∃ v ∈ T, F x v := by
  obtain ⟨T,E,ht,hg,hf,he⟩ := greedy h S n
  have h₀ := he.trans_lt (mul_lt_mul_of_pos_right hn (exp_pos _))
  rw [← exp_add,neg_mul,add_neg_cancel,exp_zero] at h₀
  have hz : E = ∅ := card_eq_zero.mp (Nat.cast_lt_one.mp h₀)
  exact ⟨T,ht,hg,fun x hx => hf x hx (by simp [hz])⟩

end LogRank.ScaleCuts
end

-- LogRank.ScaleCuts.Grid
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V Z W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Fintype W] [Fintype I] [Fintype J] {A : Matrix Z (U × V) ℝ}
  {u : U → ℝ} {v : V → ℝ} {C D K R a p b ε M : ℝ} {L : ℕ}

def resolution (d : ℕ) (R : ℝ) := (d+1:ℝ)*R
def width (d : ℕ) (R : ℝ) := ⌊2 * resolution d R⌋₊ + 1

def code (R : ℝ) (u : U → ℝ) : U → ℕ :=
  fun i => ⌊(1+u i)*resolution (Fintype.card U) R⌋₊

lemma coordinate (hu : vnorm u ≤ 1) (i : U) : |u i| ≤ 1 := by
  have h := (vnorm_iff zero_le_one).mp hu
  rw [dot_sq] at h
  exact le_of_sq_le_sq (by
    rw [sq_abs]
    exact (single_le_sum (f := fun j => u j ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans h) zero_le_one

lemma width_le (d : ℕ) (hR : 0 ≤ R) :
    (width d R : ℝ) ≤ 2 * ((d:ℝ)+1)*R + 1 := by
  rw [width,Nat.cast_succ]
  have h := Nat.floor_le (by unfold resolution; positivity : 0 ≤ 2 * resolution d R)
  unfold resolution at *
  linarith

lemma code_lt (hu : vnorm u ≤ 1) (hR : 0 ≤ R) (i : U) :
    code R u i < width (Fintype.card U) R := by
  apply Nat.lt_succ_of_le
  exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right
    (by linarith only [(abs_le.mp (coordinate hu i)).2]) (by unfold resolution; positivity))

lemma code_close {u' : U → ℝ} (hR : 0 < R) (hu : vnorm u ≤ 1) (hu' : vnorm u' ≤ 1)
    (h : code R u = code R u') : R * vnorm (u-u') ≤ 1 := by
  let d := (Fintype.card U:ℝ)
  let a := resolution (Fintype.card U) R
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have ha : 0 < a := by unfold a resolution; positivity
  have hh (i : U) : ((u-u') i)^2 * a^2 ≤ 1 := by
    have h₁ : 0 ≤ 1 + u i := by linarith only [(abs_le.mp (coordinate hu i)).1]
    have h₂ : 0 ≤ 1 + u' i := by linarith only [(abs_le.mp (coordinate hu' i)).1]
    have h₃ : ⌊(1+u i)*a⌋₊ = ⌊(1+u' i)*a⌋₊ := congrFun h i
    have h₄ := Nat.floor_le (mul_nonneg h₁ ha.le)
    have h₅ := Nat.floor_le (mul_nonneg h₂ ha.le)
    have h₆ := Nat.lt_floor_add_one ((1+u i)*a)
    have h₇ := Nat.lt_floor_add_one ((1+u' i)*a)
    rw [h₃] at h₄ h₆
    rw [Pi.sub_apply,← mul_pow]
    have he : |(u i-u' i)*a| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) he 2
  have hsum : vnorm (u-u')^2 * a^2 ≤ d := by
    rw [vnorm_sq,dot_sq,sum_mul]
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using
      sum_le_sum (s := univ) fun i _ => hh i
  have h₀ : vnorm (u-u')^2 * a^2 ≤ (d+1)^2 :=
    hsum.trans (by nlinarith)
  have hb : vnorm (u-u') * ((d+1)*R) ≤ d+1 :=
    le_of_sq_le_sq (by rw [mul_pow]; exact h₀) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < d+1 by positivity)
  linarith only [hb]

theorem net (hR : 0 < R) (B : (U → ℝ) → Prop) (hB : ∀ u, B u → vnorm u ≤ 1) :
    ∃ (I : Type) (_ : Fintype I) (w : I → U → ℝ),
      Fintype.card I ≤ width (Fintype.card U) R ^ Fintype.card U ∧
      (∀ i, B (w i)) ∧ ∀ u, B u → ∃ i, R * vnorm (w i - u) ≤ 1 := by
  let G := Fintype.piFinset fun _ : U => range (width (Fintype.card U) R)
  let S := G.filter fun t => ∃ u, B u ∧ code R u = t
  have hh (i : S) : ∃ u, B u ∧ code R u = i.val := (mem_filter.mp i.property).2
  choose w hw he using hh
  refine ⟨S,inferInstance,w,?_,hw,fun u hu => ?_⟩
  · rw [Fintype.card_coe]
    refine (card_filter_le _ _).trans_eq ?_
    simp [G,Fintype.card_piFinset]
  · have hmem : code R u ∈ S := mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr (code_lt (hB u hu) hR.le i),
        u,hu,rfl⟩
    let i : S := ⟨_,hmem⟩
    exact ⟨i,code_close hR (hB _ (hw i)) (hB u hu) (he i)⟩

end LogRank.ScaleCuts
end

-- LogRank.ScaleCuts.Growth
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V Z W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Fintype W] [Fintype I] [Fintype J] {A : Matrix Z (U × V) ℝ}
  {u : U → ℝ} {v : V → ℝ} {C D K R a p b ε M : ℝ} {L : ℕ}

structure Room (K a B : ℝ) : Prop where
  two : 2 ≤ K
  pos : 0 < a
  four : 4 ≤ B
  inv : 1/a ≤ B
  ample : B^16 ≤ log K

variable {B : ℝ}

lemma Room.log_ge (h : Room K a B) : B ≤ log K :=
  le_trans (le_self_pow₀ (by linarith [h.four]) (by decide : (16:ℕ) ≠ 0)) h.ample

lemma Room.large (h : Room K a B) : 1638400 * B^3 ≤ log K := by
  have h₁ := pow_le_pow_left₀ (by norm_num) h.four 13
  have h₂ : 1638400 ≤ B^13 := by norm_num at h₁; linarith
  apply le_trans _ h.ample
  rw [show (16:ℕ) = 13+3 from rfl,pow_add]
  exact mul_le_mul_of_nonneg_right h₂ (pow_nonneg (by linarith [h.four]) _)

lemma Room.product (h : Room K a B) : 1 ≤ a*B := by
  rw [mul_comm]
  exact (div_le_iff₀ h.pos).mp h.inv

lemma Room.exponent (h : Room K a B) : 100*B ≤ a/64 * log K := by
  have hb : 0 < B := by linarith [h.four]
  have hh := mul_le_mul_of_nonneg_left h.large h.pos.le
  have hg := mul_le_mul_of_nonneg_right h.product (sq_nonneg B)
  nlinarith only [hh,hg,h.four]

lemma Room.growth (h : Room K a B) : 100*B*log K ≤ K^(a/64) := by
  have hb : 0 < B := by linarith [h.four]
  have hk : 0 < K := by linarith [h.two]
  have hl : 0 < log K := lt_of_lt_of_le hb h.log_ge
  have hp := pow_le_pow_left₀ zero_le_one h.product 2
  have hu : 1638400 * B ≤ a^2 * log K := by
    linarith only [mul_le_mul_of_nonneg_left h.large (sq_nonneg a),
      mul_le_mul_of_nonneg_right hp hb.le]
  have ha : 0 < a := h.pos
  let t := log K * (a/64) / 2
  have he : t^2 ≤ exp t ^ 2 := pow_le_pow_left₀ (by unfold t; positivity)
    (by linarith only [add_one_le_exp t]) 2
  rw [rpow_def_of_pos hk,show log K * (a/64) = t+t by unfold t; ring,exp_add,← sq]
  apply le_trans _ he
  dsimp only [t]
  linarith only [mul_le_mul_of_nonneg_right hu hl.le]

lemma Room.high (h : Room K a B) {z : ℝ} (hz : a/64 ≤ z) :
    100*B*log K ≤ K^z :=
  h.growth.trans (rpow_le_rpow_of_exponent_le (by linarith [h.two]) hz)

lemma Room.ge (h : Room K a B) {z : ℝ} (hz : a/64 ≤ z) : 100*B ≤ K^z :=
  le_trans (le_mul_of_one_le_right (by linarith [h.four])
    (by linarith [h.log_ge,h.four])) (h.high hz)

lemma floor_exp {s : ℝ} (hs : 2 ≤ s) : exp (s-1) ≤ (⌊exp s⌋₊:ℝ) := by
  have h := Nat.lt_floor_add_one (exp s)
  have h₁ : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  rw [exp_sub,div_le_iff₀ (exp_pos _)]
  linarith only [h,hs,add_one_le_exp s,
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) ⌊exp s⌋₊)]

end LogRank.ScaleCuts
end

-- LogRank.ScaleCuts.Size
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V Z W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Fintype W] [Fintype I] [Fintype J] {A : Matrix Z (U × V) ℝ}
  {u : U → ℝ} {v : V → ℝ} {C D K R a p b ε M : ℝ} {L : ℕ}

variable {B : ℝ} {d : ℕ}

lemma width_bound (hR : 4 ≤ R) (hd : (d:ℝ) ≤ M) (hm : 1 ≤ M) :
    (width d R : ℝ) ≤ 5 * R * M := by
  have hh := width_le d (by linarith : 0 ≤ R)
  nlinarith only [hh,mul_le_mul_of_nonneg_right hd (show 0 ≤ R by linarith),
    hR,le_mul_of_one_le_right (by linarith : 0 ≤ R) hm]

lemma Room.grid (h : Room K a B) (hD : 1 ≤ D) (hd : D ≤ B)
    (hR : 4 ≤ R) (hr : log R ≤ B) (hcard : (d:ℝ) ≤ K^D) :
    (width d R:ℝ)^d < exp ((⌊exp (K^a)⌋₊:ℝ) * exp (-(K^(a/3)))) := by
  have hk : 0 < K := by linarith [h.two]
  have hk' : 1 ≤ K := by linarith [h.two]
  have hM : 1 ≤ K^D := one_le_rpow hk' (by linarith)
  have hw : 0 < (width d R:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hy : 100*B*log K ≤ K^(a/3) := h.high (by linarith [h.pos])
  have hy' : 400 ≤ K^(a/3) := by
    linarith only [h.four,h.ge (show a/64 ≤ a/3 by linarith [h.pos])]
  have h₁ : K^(a/3) * 3 ≤ K^a := by
    have he : K^a = (K^(a/3))^3 := by
      rw [← rpow_mul_natCast hk.le]
      push_cast
      ring_nf
    rw [he,pow_succ',pow_two]
    gcongr
    nlinarith only [hy']
  have h₂ : 2 ≤ K^a := by linarith
  have h₃ : 5 * R * (K^D)^2 < exp (K^a - 1 - K^(a/3)) := by
    have hr₀ : 0 < R := by linarith
    have hk₀ : 0 ≤ log K := log_nonneg hk'
    rw [← log_lt_iff_lt_exp (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by norm_num) hr₀.ne',log_pow,log_rpow hk]
    push_cast
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5),hr,h₁,hy,hy',
      mul_le_mul_of_nonneg_right hd hk₀,
      le_mul_of_one_le_right (show 0 ≤ B by linarith [h.four])
        (show 1 ≤ log K by linarith [h.four,h.log_ge])]
  rw [← log_lt_iff_lt_exp (by positivity),log_pow]
  calc
    _ ≤ (d:ℝ) * width d R := mul_le_mul_of_nonneg_left
      ((log_le_sub_one_of_pos hw).trans (sub_le_self _ zero_le_one)) (Nat.cast_nonneg _)
    _ ≤ K^D * (5*R*K^D) := mul_le_mul hcard (width_bound hR hcard hM) hw.le (by positivity)
    _ = 5*R*(K^D)^2 := by ring
    _ < _ := h₃.trans_le (by
      rw [sub_eq_add_neg _ (K^(a/3)),exp_add]
      exact mul_le_mul_of_nonneg_right (floor_exp h₂) (exp_pos _).le)

end LogRank.ScaleCuts
end

-- LogRank.ScaleCuts.Response
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord
open ScaleModel (Op)

variable {X U V Z W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Fintype W] [Fintype I] [Fintype J] {A : Matrix Z (U × V) ℝ}
  {u : U → ℝ} {v : V → ℝ} {C D K R a p b ε M : ℝ} {L : ℕ}

lemma multiplier_ge (hC : 0 ≤ C) (hD : 1 ≤ D) (ha : 0 < a) :
    1 ≤ multiplier C D a := one_le_exp_iff.mpr (div_nonneg
      (mul_nonneg hC (by linarith)) ha.le)

lemma multiplier_mono {C' : ℝ} (hC : C ≤ C') (hD : 1 ≤ D) (ha : 0 < a) :
    multiplier C D a ≤ multiplier C' D a := by
  unfold multiplier
  gcongr

lemma multiplier_add (C D a : ℝ) (H : ℝ) :
    multiplier (C+H) D a = multiplier C D a * multiplier H D a := by
  rw [multiplier,multiplier,multiplier,add_mul,add_div,exp_add]

lemma multiplier_step (C : ℝ) (hD : 1 ≤ D) (ha : 0 < a) (ha' : a ≤ 1) :
    2 * (8 * multiplier C D a) ≤ multiplier (C+16) D a := by
  have h : 16 ≤ multiplier 16 D a := by
    have hh : 16 ≤ 16*(D+1)/a := (le_div_iff₀ ha).mpr (by linarith)
    unfold multiplier
    linarith only [hh,add_one_le_exp (16*(D+1)/a)]
  rw [multiplier_add]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ multiplier C D a from (exp_pos _).le)]

def pulse (A : Matrix Z (U × V) ℝ) (u : U → ℝ) (v : V → ℝ) : ℝ :=
  vnorm (A *ᵥ prodVec u v)

lemma pulse_scale (r : ℝ) (hr : 0 ≤ r) :
    pulse (r • A) u v = r * pulse A u v := by
  rw [pulse,smul_mulVec,vnorm_scale,abs_of_nonneg hr]
  rfl

lemma hit (h : LinearTransfer C L) (hC : 0 ≤ C) (hk : 2 ≤ K) (hD : 1 ≤ D)
    (hR : 4 ≤ R) (ha : 0 < a) (ha' : a ≤ 1)
    (hL : (2+D+1/a+log (2*R))^L ≤ log K)
    (hu : (Fintype.card U:ℝ) ≤ K^D) (hv : (Fintype.card V:ℝ) ≤ K^D)
    (hz : (Fintype.card Z:ℝ) ≤ K^D) (hA : Bound A R)
    (μ : Law X) (w : X → U → ℝ) (v : X → V → ℝ)
    (hw : ∀ x, 0 < μ x → vnorm (w x) ≤ 1 ∧ vnorm (v x) ≤ 1 ∧
      8 * multiplier C D a < pulse A (w x) (v x)) :
    ∃ v' : V → ℝ, vnorm v' ≤ 1 ∧ exp (-(K^(a/3))) <
      μ.prob (fun x => 8 < pulse A (w x) v') := by
  let m := 8 * multiplier C D a
  have hm : 1 ≤ m := by unfold m; linarith [multiplier_ge hC hD ha]
  have hm₀ : 0 < m := by linarith
  have hs : Bound (m⁻¹ • A) R := by
    intro z
    rw [smul_mulVec,vnorm_scale,abs_of_pos (inv_pos.mpr hm₀)]
    exact (mul_le_of_le_one_left (vnorm_nn _) (inv_le_one_of_one_le₀ hm)).trans (hA _)
  have hr (x) (hx : 0 < μ x) : vnorm (w x) ≤ 1 ∧ vnorm (v x) ≤ 1 ∧
      1 ≤ pulse (m⁻¹ • A) (w x) (v x) := by
    obtain ⟨h₁,h₂,h₃⟩ := hw x hx
    refine ⟨h₁,h₂,?_⟩
    rw [pulse_scale _ (inv_pos.mpr hm₀).le,inv_mul_eq_div,one_le_div hm₀]
    exact h₃.le
  obtain ⟨v',hv',he⟩ := h hk hD hR ha ha' zero_lt_one le_rfl
    (by rwa [div_one]) hu hv hz μ _ w v hs hr
  refine ⟨v',hv',he.trans_le (μ.prob_mono fun x hx => ?_)⟩
  change 1 * exp (-C*(D+1)/a) < pulse (m⁻¹ • A) (w x) v' at hx
  rw [one_mul,neg_mul,neg_div,exp_neg,pulse_scale _ (inv_pos.mpr hm₀).le,
    inv_mul_eq_div,lt_div_iff₀ hm₀] at hx
  have hn : (exp (C*(D+1)/a))⁻¹ * m = 8 := by
    unfold m multiplier
    rw [mul_left_comm,inv_mul_cancel₀ (exp_pos _).ne',mul_one]
  exact hn.symm.trans_lt hx

end LogRank.ScaleCuts
end

-- LogRank.ScaleCuts.Cover
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord
open ScaleModel (Op)

variable {X U V Z W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Fintype W] [Fintype I] [Fintype J] {A : Matrix Z (U × V) ℝ}
  {u : U → ℝ} {v : V → ℝ} {C D K R a p b ε M : ℝ} {L : ℕ}

def Bad (A : Matrix Z (U × V) ℝ) (M : ℝ) (u : U → ℝ) : Prop :=
  vnorm u ≤ 1 ∧ ∃ v : V → ℝ, vnorm v ≤ 1 ∧ M < pulse A u v

lemma pulse_close (hA : Bound A R) (hv : vnorm v ≤ 1)
    {w : U → ℝ} (hr : 0 ≤ R) (hw : R * vnorm (w-u) ≤ 1) :
    pulse A w v ≤ pulse A u v + 1 := by
  have he : prodVec w v = prodVec u v + prodVec (w-u) v := by
    ext; simp only [prodVec,Pi.add_apply,Pi.sub_apply]; ring
  rw [pulse,he,mulVec_add]
  apply (ScaleModel.vnorm_add _ _).trans
  refine add_le_add le_rfl ((hA _).trans ?_)
  rw [vnorm_prod,← mul_assoc]
  exact (mul_le_of_le_one_right (mul_nonneg hr (vnorm_nn _)) hv).trans hw

lemma cover_real (h : LinearTransfer C L) (hC : 0 ≤ C)
    (hk : 2 ≤ K) (hD : 1 ≤ D) (hR : 4 ≤ R) (ha : 0 < a) (ha' : a ≤ 1)
    (hL : (2+D+1/a+log (2*R))^L ≤ log K)
    (hL' : (2+D+1/a+log (2*R))^16 ≤ log K)
    (hu : (Fintype.card U:ℝ) ≤ K^D) (hv : (Fintype.card V:ℝ) ≤ K^D)
    (hz : (Fintype.card Z:ℝ) ≤ K^D) (hA : Bound A R) :
    ∃ P : Finset (V → ℝ), (P.card:ℝ) ≤ exp (K^a) ∧ (∀ v ∈ P, vnorm v ≤ 1) ∧
      ∀ u : U → ℝ, vnorm u ≤ 1 →
        (∀ v ∈ P, pulse A u v ≤ 4) →
        ∀ v : V → ℝ, pulse A u v ≤ 8 * multiplier C D a * vnorm v := by
  have hR₀ : 0 < R := by linarith
  have h₁ : 1 ≤ 1/a := (one_le_div ha).mpr ha'
  have h₂ : 0 ≤ log R := log_nonneg (by linarith)
  have h₃ : log R ≤ log (2*R) := log_le_log hR₀ (by linarith)
  have hr : Room K a (2+D+1/a+log (2*R)) :=
    ⟨hk,ha,by linarith,by linarith,hL'⟩
  let m := 8 * multiplier C D a
  obtain ⟨I,_,w,hcard,hw,hn⟩ := net hR₀ (Bad A m) (fun _ hh => hh.1)
  choose v hgood hlarge using fun i => (hw i).2
  let p := exp (-(K^(a/3)))
  have ht : Responds (fun v => vnorm v ≤ 1) (fun i y => 8 < pulse A (w i) y) p := by
    intro S hS
    exact hit h hC hk hD hR ha ha' hL hu hv hz hA (Law.uniform S)
      (fun i => w i.val) (fun i => v i.val)
      (fun i _ => ⟨(hw _).1,hgood _,hlarge _⟩)
  have hsize : ((univ : Finset I).card:ℝ) < exp ((⌊exp (K^a)⌋₊:ℝ) * p) := by
    rw [card_univ]
    apply lt_of_le_of_lt (Nat.cast_le.mpr hcard)
    rw [Nat.cast_pow]
    exact hr.grid hD (by linarith) hR (by linarith) hu
  obtain ⟨P,hP,hvP,hF⟩ := hitting ht _ _ hsize
  refine ⟨P,(Nat.cast_le.mpr hP).trans (Nat.floor_le (exp_pos _).le),hvP,?_⟩
  intro u hunit htest
  apply scale_right
  intro y hy
  by_contra! hy'
  obtain ⟨i,hi⟩ := hn u ⟨hunit,y,hy,hy'⟩
  obtain ⟨z,hz',hz''⟩ := hF i (mem_univ _)
  linarith only [hz'',pulse_close hA (hvP z hz') hR₀.le hi,htest z hz']

theorem cover (h : LinearTransfer C L) (hC : 0 ≤ C)
    {C' : ℝ} {L' : ℕ} (hc : C+16 ≤ C') (hl : L ≤ L') (hn : 16 ≤ L') :
    Cover C' L' := by
  intro U V Z _ _ _ K D R a hk hD hR ha ha' hL hu hv hz A hA
  have hb : 1 ≤ 2+D+1/a+log (2*R) := by
    linarith only [hD,one_div_pos.mpr ha,log_nonneg (by linarith : 1 ≤ 2*R)]
  obtain ⟨P,hP,hvP,hF⟩ := cover_real h hC hk hD hR ha ha'
    ((pow_le_pow_right₀ hb hl).trans hL) ((pow_le_pow_right₀ hb hn).trans hL) hu hv hz hA
  refine ⟨P,hP,hvP,fun u hunit htest v => ?_⟩
  apply (pass_left (M := 8*multiplier C D a) (by unfold multiplier; positivity)
    hF u hunit htest v).trans
  exact mul_le_mul_of_nonneg_right ((multiplier_step C hD ha ha').trans
    (multiplier_mono hc hD ha)) (cnorm_nn _)

end LogRank.ScaleCuts
end

-- LogRank.ScaleTransfer.Comparison
noncomputable section
namespace LogRank.ScaleTransfer
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V U : Type} [Fintype X] [Fintype V] [Fintype U]
  [DecidableEq V] [DecidableEq U] {μ : Law X}

namespace Comparison

variable (s : Signal μ V) (t : Signal μ U)

def joint (n : ℕ) := s.S t n n

def info (a n : ℕ) := (s.copies (a*n)).II (t.copies n)

lemma joint_nn (n : ℕ) : 0 ≤ joint s t n := s.S_nonneg _ _ _

lemma joint_le (n : ℕ) :
    joint s t n ≤ n * log ((Fintype.card V : ℝ) * Fintype.card U) := by
  have hh := s.S_mult t 1 1 n
  rw [mul_one] at hh
  have hd := (s.blocks t 1 1).H_le
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_one, Nat.cast_mul] at hd
  exact hh.trans (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))

lemma conditional (m n a : ℕ) : joint s t (m+a*n) - joint s t m ≤
    a * (joint s t (m+n) - joint s t m) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := s.S_more t m m n n (a*n) (a*n)
    rw [add_comm (a*n) m] at h
    unfold joint at *
    rw [Nat.succ_mul, ← add_assoc, Nat.cast_succ]
    linarith

lemma compare (a n : ℕ) :
    info s t a n ≤ joint s t (a*n) + joint s t n - joint s t (a*n+n) := by
  let m := a*n
  have h₁ := s.S_more t m 0 0 n 0 m
  have h₂ := s.S_more t 0 n m m n 0
  simp only [zero_add, add_zero, add_comm n m] at h₁ h₂
  have hi : info s t a n = s.S t m 0 + s.S t 0 n - s.S t m n := by
    rw [s.S_left, s.S_right]
    rfl
  rw [hi]
  change _ ≤ s.S t m m + s.S t n n - s.S t (m+n) (m+n)
  linarith

lemma step (a n : ℕ) :
    joint s t (2*a*n) ≤ 2*a * joint s t n - a * info s t a n := by
  have h₁ := conditional s t (a*n) n a
  have h₂ := mul_le_mul_of_nonneg_left (compare s t a n) (Nat.cast_nonneg (α := ℝ) a)
  have h₃ : joint s t (a*n) ≤ a * joint s t n := s.S_mult t n n a
  rw [mul_assoc, two_mul (a*n)]
  linarith only [h₁,h₂,h₃]

lemma telescope {a n J : ℕ} {A D : ℝ}
    (hD : log ((Fintype.card V : ℝ) * Fintype.card U) ≤ D)
    (hbad : ∀ j < J, A * ((2*a)^j*n : ℕ) ≤ info s t a ((2*a)^j*n)) :
    joint s t ((2*a)^J*n) ≤ ((2*a)^J*n : ℕ) * (D-J*A/2) := by
  induction J with
  | zero =>
    simp only [pow_zero,one_mul,Nat.cast_zero,zero_mul,zero_div,sub_zero]
    exact (joint_le s t n).trans (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _))
  | succ J ih =>
    rw [pow_succ', mul_assoc]
    refine (step s t _ _).trans ?_
    have hu := mul_le_mul_of_nonneg_left (ih fun j hj => hbad j (by omega))
      (by positivity : (0:ℝ) ≤ 2*a)
    have hv := mul_le_mul_of_nonneg_left (hbad J (by omega)) (Nat.cast_nonneg (α := ℝ) a)
    push_cast at hu hv ⊢
    linarith only [hu,hv]

theorem exists_index {a n : ℕ} {A D : ℝ} (ha : 1 ≤ a) (hn : 1 ≤ n) (hA : 0 < A)
    (hD : log ((Fintype.card V : ℝ) * Fintype.card U) ≤ D) :
    ∃ j : ℕ, (j:ℝ) ≤ 2*D/A ∧ info s t a ((2*a)^j*n) ≤ A*((2*a)^j*n : ℕ) := by
  have hd : 0 ≤ D := by
    have hh := (joint_nn s t 1).trans (joint_le s t 1)
    simpa using hh.trans (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg 1))
  let J := ⌊2*D/A⌋₊ + 1
  by_contra! hb
  have hh : 0 ≤ ((2*a)^J*n : ℕ) * (D-J*A/2) := by
    refine (joint_nn s t _).trans (telescope s t hD ?_)
    intro j hj
    have hu : (j:ℝ) ≤ 2*D/A := le_trans (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hj))
      (Nat.floor_le (by positivity))
    exact (hb j hu).le
  have hk : 0 < (↑((2*a)^J*n : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hi := nonneg_of_mul_nonneg_right hh hk
  have hu : 2*D/A < J := by simpa [J] using Nat.lt_floor_add_one (2*D/A)
  linarith [(div_lt_iff₀ hA).mp hu]

lemma index_bound {a n j : ℕ} (ha : 1 ≤ a) :
    n ≤ (2*a)^j*n ∧
      (↑((2*a)^j*n : ℕ) : ℝ) = (n:ℝ) * exp (j * log (2*a:ℝ)) := by
  have h : 0 < (2*a:ℝ) := by positivity
  refine ⟨Nat.le_mul_of_pos_left n (by positivity),?_⟩
  rw [← log_pow, exp_log (by positivity)]
  push_cast
  ring

def rate (D f : ℝ) (a : ℕ) := 6400 * (D+1) * log (2*a:ℝ) / f

lemma rate_pos {D f : ℝ} {a : ℕ} (hD : 1 ≤ D) (hf : 0 < f) (ha : 1 ≤ a) :
    0 < rate D f a := by
  have h : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have hl := log_pos (show 1 < (2*a:ℝ) by linarith)
  unfold rate
  positivity

theorem block {K D f : ℝ} {a n : ℕ}
    (hK : 2 ≤ K) (hD : 1 ≤ D) (hf : 0 < f) (ha : 1 ≤ a)
    (hdim : (Fintype.card V : ℝ) * Fintype.card U ≤ K^(100*(D+1)))
    (hn : 1 ≤ n) (hn' : (n:ℝ) ≤ 2*K^(f/32)) :
    ∃ j : ℕ, let m := (2*a)^j*n
             n ≤ m ∧ (m:ℝ) ≤ 2*K^(f/16) ∧ info s t a m ≤ rate D f a * m := by
  have hk : 0 < K := by linarith
  have hp : 0 < (Fintype.card V : ℝ) * Fintype.card U := by
    have hv := s.ensemble.state.rank_pos.trans_le (rank_le_card_width _)
    have hu := t.ensemble.state.rank_pos.trans_le (rank_le_card_width _)
    positivity
  have hl := log_le_log hp hdim
  rw [log_rpow hk] at hl
  obtain ⟨j,hj,hi⟩ := exists_index s t ha hn (rate_pos hD hf ha) hl
  obtain ⟨hm,he⟩ := index_bound (j := j) (n := n) ha
  refine ⟨j,hm,?_,hi⟩
  have hc : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have hla := log_pos (show 1 < (2*a:ℝ) by linarith)
  have hq : (j:ℝ) * log (2*a:ℝ) ≤ log K * (f/32) := by
    have hj' := (le_div_iff₀ (rate_pos hD hf ha)).mp hj
    unfold rate at hj'
    have hd' : 0 < D+1 := by linarith
    field_simp at hj'
    linarith only [hj']
  rw [he, show f/16 = f/32 + f/32 by ring, rpow_add hk, ← mul_assoc]
  exact mul_le_mul hn' (by rw [rpow_def_of_pos hk]; exact exp_le_exp.mpr hq)
    (exp_pos _).le (by positivity)

theorem power_two_block {K D f : ℝ} (u : ℕ)
    (hK : 2 ≤ K) (hD : 1 ≤ D) (hf : 0 < f)
    (hdim : (Fintype.card V : ℝ) * Fintype.card U ≤ K^(100*(D+1))) :
    ∃ j : ℕ, let m : ℕ := 2^j
             K^(f/32) ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*K^(f/16) ∧
             info s t (2^u) m ≤ (10^6 * (2+u:ℝ) * (D+1) / f) * m := by
  have hk : 0 < K := by linarith
  have hlk := log_nonneg (by linarith : 1 ≤ K)
  have hl2 := log_pos (by norm_num : (1:ℝ)<2)
  let q := ⌈log K * (f/32) / log 2⌉₊
  have hq : log K * (f/32) ≤ q * log 2 := (div_le_iff₀ hl2).mp (Nat.le_ceil _)
  have hq' : (q:ℝ) * log 2 ≤ log 2 + log K * (f/32) := by
    have ht : (q:ℝ) < log K * (f/32) / log 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith [(lt_div_iff₀ hl2).mp (show (q:ℝ)-1 < _ by
      exact sub_lt_iff_lt_add.mpr ht)]
  have hn : K^(f/32) ≤ (↑(2^q : ℕ) : ℝ) := by
    push_cast
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow,log_rpow hk,mul_comm]
    exact hq
  have hn' : (↑(2^q : ℕ) : ℝ) ≤ 2*K^(f/32) := by
    push_cast
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow,
      log_mul (by norm_num) (by positivity), log_rpow hk,mul_comm (f/32)]
    exact hq'
  obtain ⟨j,hj,hj',hi⟩ := block s t hK hD hf (show 1 ≤ (2^u:ℕ) from Nat.one_le_pow _ _ (by norm_num))
    hdim (show 1 ≤ (2^q:ℕ) from Nat.one_le_pow _ _ (by norm_num)) hn'
  refine ⟨(u+1)*j+q,?_⟩
  dsimp only
  rw [pow_add,pow_mul,pow_succ' 2 u]
  refine ⟨hn.trans (Nat.cast_le.mpr hj),hj',hi.trans (mul_le_mul_of_nonneg_right ?_
    (Nat.cast_nonneg _))⟩
  unfold rate
  refine div_le_div_of_nonneg_right ?_ hf.le
  rw [mul_right_comm 6400]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith : 0 ≤ D+1)
  push_cast
  rw [log_mul (by norm_num) (by positivity),log_pow]
  have hl : log 2 ≤ 2 := log_le_self (by norm_num)
  nlinarith [Nat.cast_nonneg (α := ℝ) u]

end Comparison
end LogRank.ScaleTransfer
end

-- LogRank.ScaleTransfer.Binary
noncomputable section
namespace LogRank.ScaleTransfer
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V U W : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype W]
  [DecidableEq V] [DecidableEq U] {μ : Law X}

namespace Comparison

lemma measured_binary {p q : Law Bool} {b : ℝ} (ha : p.AC q)
    (hp : 1/2 ≤ p true) (hq : q true ≤ exp (-b)) (hb : 0 ≤ b) :
    b/2 - log 2 ≤ p.KL q := by
  have hp' : 0 < p true := lt_of_lt_of_le (by norm_num) hp
  have hh := p.H_le_log_card univ (fun _ _ => mem_univ _)
  simp only [Law.H,Law.E,Fintype.sum_bool,card_univ,Fintype.card_bool,Nat.cast_ofNat] at hh
  have hq' := log_le_log (ha _ hp') hq
  rw [log_exp] at hq'
  have hn := log_nonpos (q.nn false) (q.le_one false)
  simp only [Law.KL,Law.E,Fintype.sum_bool]
  linarith only [hh,mul_le_mul_of_nonneg_left hq' hp'.le,
    mul_nonpos_of_nonneg_of_nonpos (p.nn false) hn,mul_le_mul_of_nonneg_right hp hb]

variable (s : Signal μ V) (t : Signal μ U)

lemma projection_lower {G : Mat (V × U)} {b : ℝ} (hs : Gᵀ = G) (hi : G*G = G)
    (hb : 0 ≤ b)
    (hx : 1/2 ≤ μ.E (fun x => quad G (prodVec (s.v x) (t.v x))))
    (hy : μ.E (fun y => μ.E (fun x => quad G (prodVec (s.v x) (t.v y)))) ≤ exp (-b)) :
    b/2 - log 2 ≤ s.II t := by
  let M := yesNo G hs hi
  let p := (s.prod t).ensemble
  let q := (s.independent t).ensemble
  have hh : 1/2 ≤ M.law p.state true := by
    change 1/2 ≤ M.mass _ true
    rw [M.test_eq]
    exact hx
  have hl : M.law q.state true ≤ exp (-b) := by
    change M.mass _ true ≤ exp (-b)
    rw [M.test_eq]
    exact (samples_bool μ (fun x y => quad G (prodVec (s.v x) (t.v y)))).le.trans hy
  rw [← s.rel_eq t]
  exact (measured_binary (M.law_ac (s.ac t)) hh hl hb).trans (M.dpi (s.ac t))

lemma cut_response {Y : Matrix W V ℝ} {G P : Mat V} {L θ : ℝ} {v : V → ℝ}
    (hg : Cut (Yᵀ * Y) (θ^2) G) (hp : Small P)
    (hL : 0 ≤ L) (hθ : 0 < θ) (hlt : L*θ ≤ 1/16) (hv : v ⬝ᵥ v = 1)
    (h : ∀ w, |v ⬝ᵥ (P *ᵥ w)| ≤ vnorm w / 16 + L * vnorm (Y *ᵥ w)) :
    2 * (v ⬝ᵥ (P *ᵥ v)) - 5/4 ≤ quad G v := by
  let w := (1-G) *ᵥ v
  have hw : vnorm w ≤ 1 := by
    rw [vnorm_iff zero_le_one, one_pow]
    exact ((effect_norm hg.effect_low) v).trans_eq hv
  have hy : vnorm (Y *ᵥ w) ≤ θ := by
    rw [vnorm_iff hθ.le,← quad_gram]
    have he := hg.low v
    rw [quad_compress,quad_smul,quad_one,hv,mul_one] at he
    exact he
  have hl : v ⬝ᵥ (P *ᵥ w) ≤ 1/8 :=
    (le_abs_self _).trans ((h w).trans (by linarith [mul_le_mul_of_nonneg_left hy hL]))
  have hu : 2 * (v ⬝ᵥ (P *ᵥ (G *ᵥ v))) ≤ 1 + quad G v := by
    have hn := dot_nn (v - (P *ᵥ (G *ᵥ v)))
    rw [dot_sub_sq,hv] at hn
    have he := hp (G *ᵥ v)
    rw [project_norm hg.symm hg.idem] at he
    linarith only [hn,he]
  unfold w at hl
  rw [sub_mulVec, one_mulVec, mulVec_sub, dotProduct_sub] at hl
  linarith only [hu,hl]

lemma directional {Y : Matrix W (V × U) ℝ} {P : Mat (V × U)} {L θ b : ℝ}
    (hp : Small P) (hL : 0 ≤ L) (hθ : 0 < θ) (hlt : L*θ ≤ 1/16)
    (hb : 0 ≤ b)
    (htrue : 7/8 ≤ μ.E (fun x => let v := prodVec (s.v x) (t.v x)
                               v ⬝ᵥ (P *ᵥ v)))
    (hread : ∀ x, 0 < μ x → ∀ w, |prodVec (s.v x) (t.v x) ⬝ᵥ (P *ᵥ w)| ≤
      vnorm w / 16 + L * vnorm (Y *ᵥ w))
    (hind : μ.E (fun y => μ.E (fun x =>
      vnorm (Y *ᵥ prodVec (s.v x) (t.v y)) ^ 2)) ≤ θ^2 * exp (-b)) :
    b/2 - log 2 ≤ s.II t := by
  obtain ⟨G,hg⟩ := cut_exists (gram_psd Y) (sq_nonneg θ)
  refine projection_lower s t hg.symm hg.idem hb ?_ ?_
  · let v x := prodVec (s.v x) (t.v x)
    have hu := μ.E_mono (f := fun x => 2 * (v x ⬝ᵥ (P *ᵥ v x)) - 5/4)
      (g := fun x => quad G (v x)) fun x hx =>
        cut_response hg hp hL hθ hlt ((s.prod t).unit x hx) (hread x hx)
    rw [Law.E_sub, Law.E_mul_left, Law.E_const] at hu
    change 7/8 ≤ μ.E (fun x => v x ⬝ᵥ (P *ᵥ v x)) at htrue
    change 1/2 ≤ μ.E (fun x => quad G (v x))
    linarith
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hθ)
  rw [← Law.E_mul_left]
  refine le_trans (μ.E_mono fun y _ => ?_) hind
  rw [← Law.E_mul_left]
  refine μ.E_mono fun x _ => ?_
  rw [vnorm_sq, ← quad_gram, ← quad_smul]
  exact hg.high _

end Comparison
end LogRank.ScaleTransfer
end

-- LogRank.ScaleTransfer.Filter
noncomputable section
namespace LogRank.ScaleTransfer
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V U : Type} [Fintype X] [Fintype V] [Fintype U]
  [DecidableEq V] [DecidableEq U] {μ : Law X}

lemma ordered_root_trace {A R : Mat V} (ha : A.PosSemidef) (hr : R.PosSemidef)
    (h : Dom (A * A) (R * R)) : (A*A).trace ≤ (A*R).trace := by
  let T := back R * A
  have h' : Dom (A * Aᵀ) (R * Rᵀ) := by simpa [symm_of_psd ha, symm_of_psd hr] using h
  obtain ⟨hT,ht⟩ := factor h'
  change R*T = A at hT
  have hT' : Tᵀ * R = A := by
    simpa [transpose_mul, symm_of_psd ha, symm_of_psd hr] using congrArg transpose hT
  have hpos := psd_pair ha (psd_compress hr (1-T))
  have he : (1-T)ᵀ * R * (1-T) = R - A - (A - A*T) := by
    rw [transpose_sub,transpose_one,Matrix.sub_mul,one_mul,hT',
      Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,hT]
  rw [he,Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub,
    trace_sub, trace_sub, trace_sub, ← Matrix.mul_assoc A A T] at hpos
  have hu := (le_abs_self _).trans (psd_contract (cogram_psd A) ht)
  rw [symm_of_psd ha] at hu
  linarith only [hpos,hu]

lemma ordered_root_error {A R : Mat V} (ha : A.PosSemidef) (hr : R.PosSemidef)
    (h : Dom (A * A) (R * R)) :
    hs2 (R-A) ≤ (R*R).trace - (A*A).trace := by
  rw [hs2_tr, transpose_sub, symm_of_psd ha, symm_of_psd hr,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub,
    trace_sub, trace_mul_comm R A]
  linarith only [ordered_root_trace ha hr h]

structure Prepared (s : Signal μ V) (H P : Mat V) : Prop where
  small : Small P
  cap : ∀ u, quad H (P *ᵥ u) ≤ u ⬝ᵥ u
  dom : Dom (P * s.ensemble.state.A * Pᵀ) s.ensemble.state.A
  overlap : 15/16 ≤ μ.E (fun x => quad P (s.v x))
  span : ∀ u, ∃ c : X → ℝ, (∀ x, μ x = 0 → c x = 0) ∧
    P *ᵥ u = ∑ x, c x • s.v x

omit [DecidableEq V] in
lemma ensemble_span (s : Signal μ V) (u : V → ℝ) :
    ∃ c : X → ℝ, (∀ x, μ x = 0 → c x = 0) ∧
      s.ensemble.state.A *ᵥ u = ∑ x, c x • s.v x := by
  refine ⟨fun x => μ x * (s.v x ⬝ᵥ u), fun x hx => by simp only [hx, zero_mul],?_⟩
  ext i
  simp only [Ensemble.state,Signal.ensemble,mulVec,dotProduct,Matrix.sum_apply,
    Matrix.smul_apply,projector,vecMulVec_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma gram_support {A S : Mat V} (h : S.PosSemidef) (he : A*Aᵀ = S) :
    S * pinv h * A = A := by
  subst S
  rw [Matrix.mul_assoc A Aᵀ, ← back]
  exact back_right _

lemma root_support {S : Mat V} (h : S.PosSemidef) :
    S * pinv h * root h = root h :=
  gram_support h (by rw [root_symm, root_mul])

lemma prepare (s : Signal μ V) {H : Mat V} (hH : H.PosSemidef) (hdom : Dom 1 H)
    (htrue : μ.E (fun x => quad H (s.v x)) ≤ 1 + 1/256) :
    ∃ P, Prepared s H P := by
  let S := s.ensemble.state.A
  let hS := s.ensemble.state.psd
  let A := root hS
  let hR := psd_compress hH A
  let R := root hR
  let P := (back R * A)ᵀ
  have hA : Aᵀ = A := root_symm _
  have hRs : Rᵀ = R := root_symm _
  have hAA : A*A = S := root_mul _
  have hRR : R*R = Aᵀ*H*A := root_mul _
  have h₁ : Dom (A*A) (R*R) := by
    rw [hRR]
    simpa only [hA, Matrix.mul_one] using hdom.compress A
  have h₂ : Dom (A*Aᵀ) (R*Rᵀ) := by rw [hA,hRs]; exact h₁
  obtain ⟨he,hp⟩ := factor h₂
  have hPR : P*R = A := by
    have hu := congrArg transpose he
    rw [transpose_mul,hRs,hA] at hu
    exact hu
  have hPT : Pᵀ = back R * A := transpose_transpose _
  have hP : Small P := hp.transpose
  refine ⟨P,hP,?_,?_,?_,?_⟩
  · intro u
    rw [← quad_compress]
    have hQ : Pᵀ * H * P = (back R * R) * (back R * R)ᵀ := by
      have hPP : P = A * (back R)ᵀ := by unfold P; rw [transpose_mul,hA]
      have hr : R*R = A*H*A := hRR.trans (by rw [hA])
      rw [hPT, hPP, transpose_mul (back R),hRs, ← Matrix.mul_assoc,
        Matrix.mul_assoc (back R) A H, Matrix.mul_assoc (back R) (A*H) A,
        ← hr]
      simp only [Matrix.mul_assoc]
    rw [hQ]
    have hu := (back_small R).transpose u
    rwa [← quad_gram,transpose_transpose] at hu
  · have hu := h₁.compress Pᵀ
    rw [transpose_transpose,hAA, ← Matrix.mul_assoc P R R,hPR] at hu
    have hv : R*Pᵀ = A := by rw [hPT,he]
    rw [Matrix.mul_assoc A R Pᵀ,hv,hAA] at hu
    exact hu
  · have hc := ordered_root_error (root_psd hS) (root_psd hR) h₁
    have htr : (A*A).trace = 1 := (congrArg Matrix.trace hAA).trans s.ensemble.state.tr
    have ht : (R*R).trace ≤ 1+1/256 := by
      rw [hRR,trace_mul_cycle,hA,hAA,trace_mul_comm]
      exact (s.ensemble.mean_test H).symm.le.trans htrue
    have he' : hs2 (P*(R-A)) ≤ 1/256 :=
      (hP.hs_left (R-A)).trans (hc.trans (by linarith only [htr,ht]))
    have hb := hs2_cs A (P*(R-A))
    have hsmall : hs2 A = 1 := by rw [hs2_tr,hA,htr]
    rw [hsmall,one_mul] at hb
    have hcc : (Aᵀ * (P*(R-A))).trace ≤ 1/16 := by
      exact le_of_sq_le_sq (by norm_num; exact hb.trans he') (by norm_num)
    rw [hA,Matrix.mul_sub P,hPR, Matrix.mul_sub, trace_sub,htr,trace_mul_comm,
      Matrix.mul_assoc,hAA] at hcc
    have hm : μ.E (fun x => quad P (s.v x)) = (P*S).trace := s.ensemble.mean_test P
    rw [hm]
    linarith
  · intro u
    have hh : S * pinv hS * P = P := by
      unfold P
      rw [transpose_mul,hA,← Matrix.mul_assoc]
      exact congrArg (fun M => M * (back R)ᵀ) (root_support hS)
    rw [← hh, ← mulVec_mulVec, ← mulVec_mulVec]
    exact ensemble_span _ _

end LogRank.ScaleTransfer
end

-- LogRank.ScaleTransfer.FilteredTest
noncomputable section
namespace LogRank.ScaleTransfer
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V U W D E : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype W]
  {μ : Law X} {s : Signal μ V} {t : Signal μ U} {P H : Mat V} {Q G : Mat U}

lemma kron_prod (A : Matrix D V ℝ) (B : Matrix E U ℝ) (v : V → ℝ) (u : U → ℝ) :
    (A ⊗ₖ B) *ᵥ prodVec v u = prodVec (A *ᵥ v) (B *ᵥ u) := by
  funext i
  exact prod_dot (A.row i.1) v (B.row i.2) u

lemma Prepared.joint (hp : Prepared s H P) (hq : Prepared t G Q) :
    7/8 ≤ μ.E (fun x => quad (P ⊗ₖ Q) (prodVec (s.v x) (t.v x))) := by
  have hu : μ.E (fun x => quad P (s.v x) + quad Q (t.v x) - 1) ≤
      μ.E (fun x => quad (P ⊗ₖ Q) (prodVec (s.v x) (t.v x))) := by
    apply μ.E_mono
    intro x hx
    have h₁ := (le_abs_self _).trans ((contract_quad hp.small _).trans_eq (s.unit x hx))
    have h₂ := (le_abs_self _).trans ((contract_quad hq.small _).trans_eq (t.unit x hx))
    unfold quad at *
    rw [kron_prod,prod_dot]
    linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  rw [Law.E_sub,Law.E_add,Law.E_const] at hu
  linarith only [hu,hp.overlap,hq.overlap]

variable [DecidableEq V] [DecidableEq U]

omit [DecidableEq V] in
lemma Prepared.mean (hp : Prepared s H P) (A : Matrix W V ℝ) :
    μ.E (fun x => vnorm (A *ᵥ P *ᵥ s.v x)^2) ≤ μ.E (fun x => vnorm (A *ᵥ s.v x)^2) := by
  have hh := hp.dom.pair (gram_psd A)
  rw [trace_mul_comm _ (Aᵀ*A), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    trace_mul_cycle, ← Matrix.mul_assoc, trace_mul_comm s.ensemble.state.A] at hh
  simp only [vnorm_sq, ← quad_gram, ← quad_compress P]
  exact (s.ensemble.mean_test _).le.trans (hh.trans_eq (s.ensemble.mean_test _).symm)

def insertLeft (v : V → ℝ) : Matrix (V × U) U ℝ :=
  Matrix.of fun z i => if i = z.2 then v z.1 else 0

omit [Fintype V] [DecidableEq V] in
lemma insertLeft_apply (v : V → ℝ) (u : U → ℝ) :
    insertLeft v *ᵥ u = prodVec v u := by
  funext z
  simp [insertLeft,mulVec,dotProduct,prodVec,ite_mul]

lemma Prepared.independent (hp : Prepared s H P) (hq : Prepared t G Q)
    (A : Matrix W (V × U) ℝ) :
    μ.E (fun y => μ.E (fun x =>
      vnorm ((A * (P ⊗ₖ Q)) *ᵥ prodVec (s.v x) (t.v y)) ^ 2)) ≤
    μ.E (fun y => μ.E (fun x => vnorm (A *ᵥ prodVec (s.v x) (t.v y)) ^ 2)) := by
  simp only [← mulVec_mulVec,kron_prod]
  refine le_trans (b := μ.E fun y => μ.E fun x =>
    vnorm (A *ᵥ prodVec (s.v x) (Q *ᵥ t.v y))^2) ?_ ?_
  · refine μ.E_mono fun y _ => ?_
    have hu := hp.mean (A * appendVec (Q *ᵥ t.v y))
    simp only [← mulVec_mulVec, appendVec_mul] at hu
    exact hu
  rw [Law.E_comm μ μ, Law.E_comm μ μ (fun y x => vnorm (A *ᵥ prodVec (s.v x) (t.v y)) ^ 2)]
  refine μ.E_mono fun x _ => ?_
  have hu := hq.mean (A * insertLeft (s.v x))
  simp only [← mulVec_mulVec, insertLeft_apply] at hu
  exact hu

theorem filtered_test (hp : Prepared s H P) (hq : Prepared t G Q)
    {A : Matrix W (V × U) ℝ} {L θ b : ℝ}
    (hL : 0 ≤ L) (hθ : 0 < θ) (hlt : L*θ ≤ 1/16) (hb : 0 ≤ b)
    (hread : ∀ x, 0 < μ x → ∀ w,
      |prodVec (s.v x) (t.v x) ⬝ᵥ ((P ⊗ₖ Q) *ᵥ w)| ≤
        vnorm w / 16 + L * vnorm (A *ᵥ ((P ⊗ₖ Q) *ᵥ w)))
    (hind : μ.E (fun y => μ.E (fun x =>
      vnorm (A *ᵥ prodVec (s.v x) (t.v y)) ^ 2)) ≤ θ^2 * exp (-b)) :
    b/2 - log 2 ≤ s.II t := by
  refine Comparison.directional s t (small_kron hp.small hq.small) hL hθ hlt hb
    (hp.joint hq) ?_ ((hp.independent hq A).trans hind)
  simp only [← mulVec_mulVec]
  exact hread

end LogRank.ScaleTransfer
end

-- LogRank.ScaleCuts.Precondition
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord
open ScaleModel (Op)

variable {X U V Z W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Fintype W] [Fintype I] [Fintype J] {A : Matrix Z (U × V) ℝ}
  {u : U → ℝ} {v : V → ℝ} {C D K R a p b ε M : ℝ} {L : ℕ}

variable {μ : Law X} {w : X → U → ℝ}

def left (A : Matrix Z (U × V) ℝ) (u : U → ℝ) :=
  A * inject u (1 : Mat V)

def right (A : Matrix Z (U × V) ℝ) (v : V → ℝ) :=
  A * Matrix.of (fun z i => if z.1 = i then v z.2 else 0)

omit [Fintype Z] in
lemma left_mul (A : Matrix Z (U × V) ℝ) (u : U → ℝ) (v : V → ℝ) :
    left A u *ᵥ v = A *ᵥ prodVec u v := by
  rw [left,← mulVec_mulVec]
  congr 1
  ext i
  simp [mulVec_apply,dotProduct,inject,Matrix.one_apply,prodVec]

omit [Fintype Z] in
lemma right_mul (A : Matrix Z (U × V) ℝ) (u : U → ℝ) (v : V → ℝ) :
    right A v *ᵥ u = A *ᵥ prodVec u v := by
  rw [right,← mulVec_mulVec]
  congr 1
  ext i
  simp [mulVec_apply,dotProduct,prodVec,mul_comm]

lemma right_op (hA : Bound A R) (hr : 0 ≤ R) (hv : vnorm v ≤ 1) :
    Op (right A v) R := by
  refine ⟨hr,fun u => ?_⟩
  rw [right_mul]
  apply (hA _).trans
  rw [vnorm_prod]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (vnorm_nn _) hv) hr

def gram (μ : Law X) (w : X → U → ℝ) (A : Matrix Z (U × V) ℝ) (ε : ℝ) :=
  ε^2 • (1 : Mat V) + ∑ x, μ x • ((left A (w x))ᵀ * left A (w x))

lemma gram_pd (hε : 0 < ε) : (gram μ w A ε).PosDef :=
  (PosDef.one.smul (sq_pos_of_pos hε)).add_posSemidef
    (posSemidef_sum _ fun i _ => (gram_psd _).smul (μ.nn i))

lemma gram_eval (μ : Law X) (w : X → U → ℝ) (A : Matrix Z (U × V) ℝ)
    (ε : ℝ) (v : V → ℝ) :
    quad (gram μ w A ε) v = (μ.E fun x => pulse A (w x) v ^ 2) + ε^2 * (v ⬝ᵥ v) := by
  rw [gram,quad_plus,quad_smul,quad_one,add_comm]
  simp only [quad_sum,quad_smul,quad_gram,left_mul,Law.E,pulse,vnorm_sq]

lemma precondition (hA : Bound A R) (hR : 0 ≤ R) (hε : 0 < ε)
    (μ : Law X) (w : X → U → ℝ) :
    ∃ (B : Matrix Z (U × V) ℝ) (H : Mat V), Bound B (R/ε) ∧
      (∀ v, (μ.E fun x => pulse B (w x) v ^ 2) ≤ vnorm v ^ 2) ∧
      (∀ u v, pulse B u (H *ᵥ v) = pulse A u v) ∧
      (∀ v, vnorm (H *ᵥ v)^2 = (μ.E fun x => pulse A (w x) v ^ 2) + ε^2 * (v ⬝ᵥ v)) := by
  have hj : (gram μ w A ε).PosDef := gram_pd hε
  let H := root hj.posSemidef
  let T := H⁻¹
  have he (v : V → ℝ) : vnorm (H *ᵥ v)^2 =
      (μ.E fun x => pulse A (w x) v ^ 2) + ε^2 * (v ⬝ᵥ v) := by
    rw [vnorm_sq,← quad_gram,show Hᵀ * H = gram μ w A ε from root_gram hj.posSemidef,gram_eval]
  have hm (v : V → ℝ) : vnorm v^2 =
      (μ.E fun x => pulse A (w x) (T *ᵥ v) ^ 2) + ε^2 * ((T *ᵥ v) ⬝ᵥ (T *ᵥ v)) := by
    have hh := he (T *ᵥ v)
    rwa [mulVec_mulVec,show H * T = 1 from right_inv (root_pd hj),one_mulVec] at hh
  have ht : Op T (1/ε) := by
    refine ⟨by positivity,fun v => ?_⟩
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hε,mul_comm]
    apply le_of_sq_le_sq _ (vnorm_nn _)
    rw [mul_pow,vnorm_sq,hm]
    exact le_add_of_nonneg_left (μ.E_nonneg fun _ => sq_nonneg _)
  let B := A * ((1 : Mat U) ⊗ₖ T)
  have hb : Op B (R/ε) := by
    have hb := (show Op A R from ⟨hR,hA⟩).comp ((Op.one U).kron ht)
    simpa only [one_mul,← mul_div_assoc,mul_one] using hb
  have hf (u : U → ℝ) (v : V → ℝ) : pulse B u v = pulse A u (T *ᵥ v) := by
    unfold B
    rw [pulse,← mulVec_mulVec,kron_prod,one_mulVec]
    rfl
  refine ⟨B,H,hb.bound,fun v => ?_,fun u v => ?_,he⟩
  · simp only [hf]
    rw [hm]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (dot_nn _))
  rw [hf,mulVec_mulVec,show T * H = 1 from left_inv (root_pd hj),one_mulVec]

end LogRank.ScaleCuts
end

-- LogRank.ScaleBalance.Factors
noncomputable section
namespace LogRank.ScaleBalance
open ScaleNuclear Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open SongZhang.Bridge

variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {p p₀ ρ : Law X} {q q₀ : Law Y} {M : Matrix X Y ℝ}
  {K L R b : ℝ} {s : X → V → ℝ} {t : Y → V → ℝ}

variable [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma null_rows (M : Matrix X Y ℝ) (p : Law X) (q : Law Y)
    (A : Matrix Y V ℝ) (x) (hx : p x = 0) (i) : (weighted M p q * A) x i = 0 := by
  simp [weighted,Matrix.mul_apply,hx]

lemma field_exists (p : Law X) (U : Matrix X V ℝ) (hu : Uᵀ * U = 1)
    (hz : ∀ x, p x = 0 → ∀ i, U x i = 0) (d : V → ℝ) :
    ∃ s : X → V → ℝ, sample p s = U * diagonal d ∧
      second p s = diagonal (fun i => d i * d i) := by
  let s := fun x i => (U * diagonal d) x i / √(p x)
  have h : sample p s = U * diagonal d := by
    ext x i
    rw [sample,of_apply]
    rcases (p.nn x).eq_or_lt with hx|hx
    · rw [← hx,sqrt_zero,zero_mul,Matrix.mul_diagonal,hz x hx.symm,zero_mul]
    · exact mul_div_cancel₀ _ (sqrt_pos.mpr hx).ne'
  refine ⟨s,h,?_⟩
  rw [← sample_gram,h,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ,hu,
    Matrix.one_mul,diagonal_transpose,diagonal_mul_diagonal]

omit [DecidableEq V] in
lemma of_weighted (h : weighted M p q = L • (sample p s * (sample q t)ᵀ)) :
    Represents M p q L s t := by
  intro x y hx hy
  have g := congrArg (fun A : Matrix X Y ℝ => A x y) h
  dsimp only [weighted,of_apply,Matrix.smul_apply,smul_eq_mul] at g
  rw [sample_pair] at g
  apply mul_left_cancel₀ (sqrt_pos.mpr hx).ne'
  apply mul_right_cancel₀ (sqrt_pos.mpr hy).ne'
  rw [g]
  ring

omit [DecidableEq V] in
theorem factorization (hm : ∀ x y, (M x y)^2 = 1) (p : Law X) (q : Law Y) :
    ∃ (V : Type) (_ : Fintype V) (s : X → V → ℝ) (t : Y → V → ℝ),
      Fintype.card V ≤ M.rank ∧ Represents M p q (cost M p q) s t ∧
      second p s = second q t ∧ (second p s).trace = 1 := by
  obtain ⟨I,_,_,⟨e⟩⟩ := svd (weighted M p q)
  let L := cost M p q
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one (cost_bounds hm p q).1
  let d := fun i => √(e.σ i / L)
  have hd (i) : d i * d i = e.σ i / L := mul_self_sqrt (div_pos (e.pos i) hl).le
  have hx (x) (hx : p x = 0) (i) : e.U x i = 0 := by
    rw [← e.first,Matrix.mul_assoc]
    exact null_rows _ _ _ _ x hx i
  have hy (y) (hy : q y = 0) (i) : e.V y i = 0 := by
    rw [← e.second,Matrix.mul_assoc,← weighted_flip]
    exact null_rows _ _ _ _ y hy i
  obtain ⟨s,hs,hs'⟩ := field_exists p e.U e.left hx d
  obtain ⟨t,ht,ht'⟩ := field_exists q e.V e.right hy d
  refine ⟨I,inferInstance,s,t,e.size.trans (weighted_rank _ _ _),of_weighted ?_,
    hs'.trans ht'.symm,?_⟩
  · have he : L • (diagonal d * diagonal d) = diagonal e.σ := by
      rw [diagonal_mul_diagonal,← diagonal_smul]
      exact congrArg _ (funext fun i => by
        rw [Pi.smul_apply,smul_eq_mul,hd,mul_div_cancel₀ _ hl.ne'])
    refine e.split.trans ?_
    change _ = L • _
    rw [hs,ht,transpose_mul,diagonal_transpose,← Matrix.mul_assoc,
      Matrix.mul_assoc e.U (diagonal d),← Matrix.smul_mul,← Matrix.mul_smul,he]
  · rw [hs',trace_diagonal]
    simp only [hd,← sum_div]
    exact (congrArg (· / L) (svd_eq e).symm).trans (div_self hl.ne')

end LogRank.ScaleBalance
end

-- LogRank.PowersRegular.Spec
noncomputable section
namespace LogRank.PowersRegular
open Entropy Entropy.Law PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]

def Spread (p₀ : Law X) (a : X → ι → ℝ) (K : ℝ) : Prop :=
  ∀ S : Finset X, exp (-100*K*log (Fintype.card ι:ℝ)) ≤ p₀.prob (· ∈ S) →
    ∃ T ⊆ S, Fintype.card ι < 2*T.card ∧ LinearIndependent ℝ (fun x : T => a x)

def Regularization : Prop :=
  ∀ {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]
    (p₀ : Law X) (a : X → ι → ℝ) {K : ℝ},
    16 ≤ Fintype.card ι → 10^12 ≤ K →
    (∀ x i, a x i = -1 ∨ a x i = 0 ∨ a x i = 1) →
    Spread p₀ a K →
    ∃ r : ℕ, Fintype.card ι ≤ 3*r ∧ r ≤ Fintype.card ι ∧
      ∃ e : Ensemble X (Fin r), e.Isotropic 4 ∧ e.Cap 100 (10^8)⁻¹ K ∧
      ∃ L : Matrix (Fin r) ι ℝ, ∀ x, ∃ b : ℝ, e.s x = b • (L *ᵥ a x)

end LogRank.PowersRegular
end

-- LogRank.PowersRegular.Frame
noncomputable section
namespace LogRank.PowersRegular
open Entropy Entropy.Law PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]

structure Frame (ι : Type) [Fintype ι] [DecidableEq ι] where
  U : Mat ι
  left : Uᵀ * U = 1
  right : U * Uᵀ = 1

namespace Frame

variable (O : Frame ι) (v w : ι → ℝ)

def matrix : Mat ι := O.U * diagonal v * O.Uᵀ

theorem spectral {A : Mat ι} (hA : A.IsHermitian) :
    ∃ (O : Frame ι) (v : ι → ℝ), A = O.matrix v := by
  let U : Mat ι := hA.eigenvectorUnitary
  have h₁ : Uᵀ * U = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have h₂ : U * Uᵀ = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  refine ⟨⟨U,h₁,h₂⟩,hA.eigenvalues,?_⟩
  change A = U * diagonal hA.eigenvalues * Uᵀ
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hA.spectral_theorem.trans (Unitary.conjStarAlgAut_apply _ _)

theorem trans : (O.matrix v)ᵀ = O.matrix v := by
  rw [matrix,transpose_mul,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]

theorem one : O.matrix (fun _ => 1) = 1 := by
  rw [matrix,diagonal_one,Matrix.mul_one,O.right]

theorem smul (r : ℝ) : r • O.matrix v = O.matrix (fun i => r * v i) := by
  change r • O.matrix v = O.matrix (r • v)
  rw [matrix,matrix,diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]

theorem add : O.matrix v + O.matrix w = O.matrix (fun i => v i + w i) := by
  rw [matrix,matrix,matrix,← Matrix.add_mul,← Matrix.mul_add,diagonal_add]

theorem sub : O.matrix v - O.matrix w = O.matrix (fun i => v i - w i) := by
  rw [matrix,matrix,matrix,← Matrix.sub_mul,← Matrix.mul_sub,diagonal_sub]

theorem mul : O.matrix v * O.matrix w = O.matrix (fun i => v i * w i) := by
  simp only [matrix,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (O.U * diagonal v),O.left,Matrix.mul_one,Matrix.mul_assoc O.U,
    diagonal_mul_diagonal]

theorem trace : (O.matrix v).trace = ∑ i, v i := by
  rw [matrix,trace_mul_cycle,O.left,Matrix.one_mul,trace_diagonal]

theorem det : (O.matrix v).det = ∏ i, v i := by
  have hd := congrArg Matrix.det O.right
  rw [det_mul,det_one] at hd
  rw [matrix,det_mul,det_mul,mul_right_comm,hd,one_mul,det_diagonal]

theorem psd : (O.matrix v).PosSemidef ↔ ∀ i, 0 ≤ v i := by
  constructor
  · intro h
    have hh := h.conjTranspose_mul_mul_same O.U
    rw [conjTranspose_eq_transpose_of_trivial,matrix,← Matrix.mul_assoc,← Matrix.mul_assoc,
      O.left,Matrix.one_mul,Matrix.mul_assoc,O.left,Matrix.mul_one] at hh
    exact posSemidef_diagonal_iff.mp hh
  intro h
  rw [matrix,← conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_diagonal_iff.mpr h).mul_mul_conjTranspose_same _

theorem pd : (O.matrix v).PosDef ↔ ∀ i, 0 < v i := by
  constructor
  · intro h
    have hh := h.det_pos
    rw [O.det] at hh
    exact fun i => lt_of_le_of_ne ((O.psd v).mp h.posSemidef i)
      fun he => hh.ne' (prod_eq_zero (mem_univ i) he.symm)
  intro h
  exact ((O.psd v).mpr (fun i => (h i).le)).posDef_iff_det_ne_zero.mpr
    (by rw [O.det]; exact (prod_pos (fun i _ => h i)).ne')

theorem logdet (h : ∀ i, 0 < v i) : log (O.matrix v).det = ∑ i, log (v i) := by
  rw [O.det,log_prod (fun i _ => (h i).ne')]

end Frame

theorem factor_psd {A : Mat ι} (hA : A.PosSemidef) :
    ∃ T : Mat ι, T*Tᵀ = A := by
  obtain ⟨O,v,rfl⟩ := Frame.spectral hA.isHermitian
  refine ⟨O.matrix (fun i => √(v i)),?_⟩
  rw [O.trans,O.mul]
  exact congrArg O.matrix (funext fun i => mul_self_sqrt ((O.psd v).mp hA i))

theorem whiten {B : Mat ι} (hB : B.PosDef) : ∃ T : Mat ι, T*B*Tᵀ = 1 := by
  obtain ⟨O,v,rfl⟩ := Frame.spectral hB.isHermitian
  refine ⟨O.matrix (fun i => √(v i)⁻¹),?_⟩
  rw [O.trans,O.mul,O.mul,← O.one]
  exact congrArg O.matrix (funext fun i => by
    have hi := (O.pd v).mp hB i
    rw [mul_right_comm,mul_self_sqrt (inv_pos.mpr hi).le,inv_mul_cancel₀ hi.ne'])

end LogRank.PowersRegular
end

-- LogRank.PowersRegular.LogDet
noncomputable section
namespace LogRank.PowersRegular
open Entropy Entropy.Law PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]

variable {A B T F : Mat ι}

theorem trace_prod_nonneg (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  obtain ⟨S,rfl⟩ := factor_psd hB
  rw [← Matrix.mul_assoc,trace_mul_cycle,← conjTranspose_eq_transpose_of_trivial]
  exact (hA.conjTranspose_mul_mul_same S).trace_nonneg

theorem logdet_trace (hA : A.PosDef) :
    log A.det ≤ A.trace - Fintype.card ι := by
  obtain ⟨O,v,rfl⟩ := Frame.spectral hA.isHermitian
  have hv := (O.pd v).mp hA
  rw [O.logdet _ hv,O.trace]
  simpa only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] using
    sum_le_sum (s := univ) (fun i _ => log_le_sub_one_of_pos (hv i))

theorem logdet_tangent (hA : A.PosDef) (hF : F.PosDef) :
    log A.det + log F.det ≤ (F * A).trace - Fintype.card ι := by
  obtain ⟨S,he⟩ := factor_psd hF.posSemidef
  have hd : (Sᵀ*A*S).det = A.det * F.det := by
    rw [det_mul,det_mul,← he,det_mul]
    ring
  have hc : (Sᵀ*A*S).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hA.posSemidef.conjTranspose_mul_mul_same _
  have h := logdet_trace (hc.posDef_iff_det_ne_zero.mpr
    (by rw [hd]; exact (mul_pos hA.det_pos hF.det_pos).ne'))
  rw [hd,log_mul hA.det_pos.ne' hF.det_pos.ne',trace_mul_cycle,he] at h
  exact h

theorem logdet_whiten (hA : A.PosDef) (hB : B.PosDef) (hT : T*B*Tᵀ = 1) :
    (T*A*Tᵀ).PosDef ∧ log (T*A*Tᵀ).det = log A.det - log B.det := by
  have he := congrArg Matrix.det hT
  rw [det_mul,det_mul,det_one] at he
  have hd : (T*A*Tᵀ).det * B.det = A.det := by
    rw [det_mul,det_mul]
    calc
      _ = A.det * (T.det * B.det * Tᵀ.det) := by ring
      _ = _ := by rw [he,mul_one]
  have hp : (T*A*Tᵀ).PosDef := by
    have hs : (T*A*Tᵀ).PosSemidef := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hA.posSemidef.mul_mul_conjTranspose_same _
    exact hs.posDef_iff_det_ne_zero.mpr (fun hh => by
      rw [hh,zero_mul] at hd
      exact hA.det_pos.ne hd)
  refine ⟨hp,eq_sub_iff_add_eq.mpr ?_⟩
  rw [← log_mul hp.det_pos.ne' hB.det_pos.ne',hd]

theorem logdet_mono (hA : A.PosDef) (hB : B.PosDef) (h : (B-A).PosSemidef) :
    log A.det ≤ log B.det := by
  obtain ⟨T,hT⟩ := whiten hB
  obtain ⟨hp,he⟩ := logdet_whiten hA hB hT
  have hn := (h.mul_mul_conjTranspose_same T).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial,Matrix.mul_sub,Matrix.sub_mul,hT,
    trace_sub,trace_one] at hn
  linarith only [he,logdet_trace hp,hn]

lemma neg_log_shift {x t : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (ht : |t| ≤ 1/2) :
    -log (1-t*x) ≤ t*x + 2*t^2 := by
  have hu : t*x ≤ 1/2 := (mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) ht) hx).trans
    (by linarith only [hx'])
  have hp : 0 < 1-t*x := by linarith only [hu]
  rw [← log_inv]
  refine (log_le_sub_one_of_pos (inv_pos.mpr hp)).trans ?_
  rw [inv_eq_one_div,sub_le_iff_le_add,div_le_iff₀ hp]
  have hs : (t*x)^2 ≤ t^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hx hx')
  nlinarith only [hs,mul_le_mul_of_nonneg_left hu (sq_nonneg t)]

theorem logdet_shift (hF : Contractive F) {t : ℝ} (ht : |t| ≤ 1/2) :
    (1 - t • F).PosDef ∧
    -log (1 - t • F).det ≤ t * F.trace + 2 * Fintype.card ι * t^2 := by
  obtain ⟨O,v,rfl⟩ := Frame.spectral hF.1.isHermitian
  have hv := (O.psd v).mp hF.1
  have hu (i) : v i ≤ 1 := by
    have h := hF.2
    rw [← O.one,O.sub,O.psd] at h
    exact sub_nonneg.mp (h i)
  have hl (i) : 0 < 1-t*v i := by
    have h := mul_le_mul_of_nonneg_right ((le_abs_self _).trans ht) (hv i)
    linarith only [h,hu i]
  rw [← O.one,O.smul,O.sub]
  refine ⟨(O.pd _).mpr hl,?_⟩
  rw [O.logdet _ hl,O.trace,← sum_neg_distrib]
  refine le_trans (sum_le_sum fun i _ => neg_log_shift (hv i) (hu i) ht) ?_
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

end LogRank.PowersRegular
end

-- LogRank.PowersRegular.Covariance
noncomputable section
namespace LogRank.PowersRegular
open Entropy Entropy.Law PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]
variable {a : X → ι → ℝ} {p₀ p q : Law X} {T F : Mat ι} {η β K : ℝ}

def moment (a : X → ι → ℝ) (p : X → ℝ) : Mat ι := ∑ x, p x • projector (a x)

def ridge (a : X → ι → ℝ) (p : X → ℝ) (η : ℝ) : Mat ι := η • 1 + moment a p

omit [DecidableEq ι] [Fintype ι] in
lemma moment_psd (a : X → ι → ℝ) {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) :
    (moment a p).PosSemidef :=
  posSemidef_sum _ fun _ _ => (posSemidef_projector _).smul (hp _)

omit [Fintype ι] in
lemma ridge_pd (a : X → ι → ℝ) (p : Law X) (hη : 0 < η) : (ridge a p η).PosDef :=
  (PosDef.one.smul hη).add_posSemidef (moment_psd a p.nn)

def score (T : Mat ι) (a : X → ι → ℝ) (F : Mat ι) (x : X) : ℝ :=
  quad F (T *ᵥ a x)

omit [DecidableEq ι] in
lemma score_trace (T : Mat ι) (a : X → ι → ℝ) (F : Mat ι) (p : Law X) :
    p.E (score T a F) = (F * (T * moment a p * Tᵀ)).trace := by
  have he : p.E (score T a F) = (Tᵀ * F * T * moment a p).trace := by
    simp only [Law.E,score,← quad_compress T,quad_trace,moment,Finset.mul_sum,Matrix.mul_smul,
      trace_sum,trace_smul,smul_eq_mul]
  rw [he,Matrix.mul_assoc (Tᵀ * F),Matrix.mul_assoc Tᵀ,trace_mul_comm Tᵀ]
  simp only [Matrix.mul_assoc]

lemma ridge_trace (T : Mat ι) (a : X → ι → ℝ) (F : Mat ι) (p : Law X) (η : ℝ) :
    (F * (T * ridge a p η * Tᵀ)).trace =
      η * (F * (T*Tᵀ)).trace + p.E (score T a F) := by
  rw [score_trace,ridge,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,
    Matrix.smul_mul,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,smul_eq_mul]

def White (T : Mat ι) (a : X → ι → ℝ) (p : Law X) (η : ℝ) : Prop :=
  T * ridge a p η * Tᵀ = 1

lemma White.mean (hT : White T a p η) (F : Mat ι) :
    F.trace = η * (F * (T*Tᵀ)).trace + p.E (score T a F) := by
  rw [← ridge_trace,hT,Matrix.mul_one]

lemma White.iso (hT : White T a p η) (hη : 0 < η) (hF : F.PosSemidef) :
    p.E (score T a F) ≤ F.trace := by
  have hs : (T*Tᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_self_mul_conjTranspose _
  exact le_trans (le_add_of_nonneg_left (mul_nonneg hη.le (trace_prod_nonneg hF hs)))
    (hT.mean F).symm.le

lemma White.diff (hT : White T a p η) (F : Mat ι) (q : Law X) :
    (F * (T * ridge a q η * Tᵀ)).trace - F.trace =
      q.E (score T a F) - p.E (score T a F) := by
  rw [ridge_trace,hT.mean F]
  ring

lemma White.diff_one (hT : White T a p η) (q : Law X) :
    (T * ridge a q η * Tᵀ).trace - Fintype.card ι =
      q.E (score T a 1) - p.E (score T a 1) := by
  simpa only [Matrix.one_mul,trace_one] using hT.diff 1 q

end LogRank.PowersRegular
end

-- LogRank.PowersRegular.Gibbs
noncomputable section
namespace LogRank.PowersRegular
open Entropy Entropy.Law PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X : Type} [Fintype X] {p q : Law X}

theorem eq_of_KL_nonpos (ha : p.AC q) (hle : p.KL q ≤ 0) : p = q := by
  apply LogRank.Entropy.Law.ext; intro x
  by_contra hn
  have hs : p x * (log (q x) - log (p x)) < q x - p x := by
    rcases (p.nn x).eq_or_lt with he|hp
    · rw [← he] at hn ⊢
      simpa using lt_of_le_of_ne (q.nn x) hn
    have hq := ha x hp
    have h := log_lt_sub_one_of_pos (div_pos hq hp)
      (fun he => hn ((div_eq_one_iff_eq hp.ne').mp he).symm)
    rw [log_div hq.ne' hp.ne'] at h
    refine (mul_lt_mul_of_pos_left h hp).trans_eq ?_
    field_simp
  have h : p.E (fun i => log (q i) - log (p i)) < ∑ i, (q i - p i) :=
    sum_lt_sum (fun i _ => log_ratio _ _ (p.nn i) (q.nn i) (ha i)) ⟨x,mem_univ _,hs⟩
  rw [sum_sub_distrib,p.total,q.total,E_sub] at h
  rw [KL,E_sub] at hle
  linarith only [h,hle]

variable (p) (f : X → ℝ)

def Z := p.E fun x => exp (f x)

theorem Zpos : 0 < Z p f := by
  obtain ⟨x,hx⟩ := p.exists_pos
  exact sum_pos' (fun i _ => mul_nonneg (p.nn i) (exp_pos _).le)
    ⟨x,mem_univ _,mul_pos hx (exp_pos _)⟩

def tilt : Law X where
  mass x := p x * exp (f x) / Z p f
  nn x := div_nonneg (mul_nonneg (p.nn x) (exp_pos _).le) (Zpos _ _).le
  total := by rw [← sum_div]; exact div_self (Zpos p f).ne'

theorem tilt_pos (x : X) : 0 < tilt p f x ↔ 0 < p x := by
  change 0 < p x * exp (f x) / Z p f ↔ _
  rw [lt_div_iff₀ (Zpos _ _),zero_mul,mul_pos_iff_of_pos_right (exp_pos _)]

theorem tilt_AC : (tilt p f).AC p := fun x => (tilt_pos p f x).mp

theorem AC_tilt : p.AC (tilt p f) := fun x => (tilt_pos p f x).mpr

theorem log_tilt (x : X) (hx : 0 < p x) :
    log (tilt p f x) = log (p x) + f x - log (Z p f) := by
  change log (p x * exp (f x) / Z p f) = _
  rw [log_div (mul_pos hx (exp_pos _)).ne' (Zpos _ _).ne',log_mul hx.ne' (exp_pos _).ne',log_exp]

theorem KL_tilt (ha : q.AC p) :
    q.KL (tilt p f) = q.KL p - q.E f + log (Z p f) := by
  rw [KL,KL,← E_sub,← E_const q (log _),← E_add]
  refine q.E_congr fun x hx => ?_
  rw [log_tilt _ _ _ (ha x hx)]
  ring

theorem tilt_KL :
    (tilt p f).KL p = (tilt p f).E f - log (Z p f) := by
  have hh := KL_tilt p f (tilt_AC p f)
  have hz : (tilt p f).KL (tilt p f) = 0 := by simp only [KL,sub_self,E_const]
  linarith only [hh,hz]

end LogRank.PowersRegular
end
