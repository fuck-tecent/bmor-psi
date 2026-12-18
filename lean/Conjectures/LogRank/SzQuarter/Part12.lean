import Conjectures.LogRank.SzQuarter.Part11

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.ScaleModel.FrozenPair
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts

variable {I X Z U H : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z]
  [Fintype U] [Fintype H] {p : ℕ} {μ : Law X} {P S B D a : ℝ}

omit [Fintype U] [Fintype H] in
lemma pair_sub_right (u : U → ℂ) (v w : H → ℂ) :
    pair u (v-w) = pair u v - pair u w := by
  funext i
  exact mul_sub _ _ _

lemma fixed_low_gap {A : Matrix Z (H × U) ℝ} (h : Op A D)
    {v : H → ℂ} (hv : cnorm v ≤ 1) {u y : U → ℂ} (hu : cnorm (u-y) ≤ a) :
    cnorm (opC A (pair v u) - opC A (pair v y)) ≤ D*a := by
  rw [opC,opC,← Matrix.mulVec_sub,← pair_sub_right]
  apply h.lift.eval
  rw [cnorm_pair]
  exact (mul_le_of_le_one_left (cnorm_nn _) hv).trans hu

lemma mixedWord_unit {W : I → Type} [∀ i, Fintype (W i)]
    {u v : ∀ i, W i → ℂ} (hu : ∀ i, cnorm (u i) ≤ 1) (hv : ∀ i, cnorm (v i) ≤ 1)
    (i : I) : cnorm (mixedWord i u v) ≤ 1 := by
  apply cproduct_unit
  intro j
  split
  · exact hu _
  · exact hv _

namespace Channel
variable {T : I → Channel Z p}
  {u : X → ∀ i, (T i).Low → ℂ} {w : X → ∀ i, (T i).H → ℂ}
  {v : ∀ i, (T i).H → ℂ} {c : (∀ i, (T i).Low) → ℂ}

def values (T : I → Channel Z p)
    (u : X → ∀ i, (T i).Low → ℂ) (w : X → ∀ i, (T i).H → ℂ) (i : I) (x : X) :=
  (T i).output (u x i) (w x i)

def kept (T : I → Channel Z p) (μ : Law X)
    (u : X → ∀ i, (T i).Low → ℂ) (w : X → ∀ i, (T i).H → ℂ) (i : I) (x : X) :=
  (T i).output (cmean μ (fun y => u y i)) (w x i)

def paired (T : I → Channel Z p)
    (c : (∀ i, (T i).Low) → ℂ) (v w : ∀ i, (T i).H → ℂ) (i : I) :=
  opC (joint T) (pair (mixedWord i w v) c)

def newPaired (T : I → Channel Z p) (μ : Law X)
    (u : X → ∀ i, (T i).Low → ℂ) (w : X → ∀ i, (T i).H → ℂ) (x : X) (i : I) :=
  pin (fun j => cmean μ (values T u w j)) i *ᵥ kept T μ u w i x

def drift (n : ℕ) (D B a : ℝ) :=
  D^n*(a+n*(4*a)) + n*(B^n*(B*a+(D*4)*(a*1)))

omit [Fintype I] [DecidableEq I] in
lemma output_gap (hA : ∀ i, Op (T i).matrix D)
    (hu : ∀ x, 0 < μ x → ∀ i, (T i).tested P S B (u x i))
    (hw : ∀ i, CBdd μ (fun x => w x i) 1)
    (hs : ∀ i, CSpread μ (fun x => u x i) a)
    (hv : ∀ i, cnorm (v i - cmean μ (fun x => w x i)) ≤ a)
    (hB : 0 ≤ B) (ha : 0 ≤ a) (i : I) :
    cnorm ((T i).output (cmean μ (fun x => u x i)) (v i) -
      cmean μ (values T u w i)) ≤ B*a+(D*4)*(a*1) := by
  apply (cnorm_triangle _ ((T i).output (cmean μ (fun x => u x i))
    (cmean μ (fun x => w x i))) _).trans
  refine add_le_add ?_ ?_
  · rw [output,output,← Matrix.mulVec_sub]
    exact (cslice_mean_op hB (fun x hx => (hu x hx i).bound)).eval (hv i)
  · rw [cnorm_sub_comm]
    exact bilinear_mean (hA i) (hs i) (hw i) ha zero_le_one

lemma paired_gap (hA : ∀ i, Op (T i).matrix D)
    (hu : ∀ x, 0 < μ x → ∀ i, (T i).tested P S B (u x i))
    (hw : ∀ i, CBdd μ (fun x => w x i) 1)
    (hs : ∀ i, CSpread μ (fun x => u x i) a)
    (hb : ∀ i, cnorm (v i) ≤ 1)
    (hv : ∀ i, cnorm (v i - cmean μ (fun x => w x i)) ≤ a)
    (hc : cnorm (c - cmean μ (fun x => product (u x))) ≤ a)
    (hB : 1 ≤ B) (ha : 0 ≤ a) (x : X) (hx : 0 < μ x) (i : I) :
    cnorm (paired T c v (w x) i - newPaired T μ u w x i) ≤ drift (Fintype.card I) D B a := by
  let m := fun j => cmean μ (fun x => u x j)
  have h0 : cnorm (c-product m) ≤ a+Fintype.card I*(4*a) :=
    (cnorm_triangle _ _ _).trans (add_le_add hc
      (cmean_product (fun x hx i => (hu x hx i).unit) hs ha))
  have h1 := fixed_low_gap (joint_op hA) (mixedWord_unit (fun j => hw j x hx) hb i) h0
  have hi : mixedWord i (w x) v = product (fun j => if j=i then w x j else v j) := by
    apply congrArg product
    funext j
    by_cases hj : j=i <;> simp only [hj,ite_true]
  conv at h1 => lhs; arg 1; rhs; rw [hi,joint_applyC]
  refine (cnorm_triangle _ _ _).trans (add_le_add h1 ?_)
  let f := fun j => (T j).output (m j) (if j=i then w x j else v j)
  let g := fun j => if j=i then kept T μ u w j x else cmean μ (values T u w j)
  have hgh (j : I) (hj : j ≠ i) : cmean μ (values T u w j) = g j := by simp [g,hj]
  have he := pin_of_eq i hgh
  rw [show g i = kept T μ u w i x by simp [g]] at he
  rw [newPaired,he]
  refine product_gap (v := f) (w := g) ?_ ?_ ?_ hB
  · intro j
    apply output_mean (fun x hx => hu x hx j) (zero_le_one.trans hB)
    split
    · exact hw j x hx
    · exact hb _
  · intro j
    unfold g
    split
    · exact output_mean (fun x hx => hu x hx j) (zero_le_one.trans hB) (hw j x hx)
    · exact (output_bdd (fun x hx => hu x hx j) (hw j)).mean
  · intro j
    by_cases hj : j=i
    · subst j
      simp only [f,g,ite_true,kept,m,sub_self,cnorm_zero]
      have := (hA i).nn
      positivity
    · simp only [f,g,ite_eq_right hj]
      exact output_gap hA hu hw hs hv (zero_le_one.trans hB) ha j

end Channel
end LogRank.ScaleModel
end

-- LogRank.ScaleModel.JointDelta
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts

namespace Channel
variable {I X Z V : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Z] [Fintype V]
  {p : ℕ} {μ : Law X} {P S B D a R : ℝ}
  {T : I → Channel Z p}
  {u : X → ∀ i, (T i).Low → ℂ} {w : X → ∀ i, (T i).H → ℂ}
  {v : ∀ i, (T i).H → ℂ} {c : (∀ i, (T i).Low) → ℂ}

def delta (T : I → Channel Z p) (c : (∀ i, (T i).Low) → ℂ)
    (v : ∀ i, (T i).H → ℂ) (u : ∀ i, (T i).Low → ℂ) (w : ∀ i, (T i).H → ℂ) :=
  product (fun i => (T i).output (u i) (w i)) - ∑ i, paired T c v w i

omit [Fintype Z] in
lemma delta_eq (T : I → Channel Z p) (c : (∀ i, (T i).Low) → ℂ)
    (v : ∀ i, (T i).H → ℂ) (u : ∀ i, (T i).Low → ℂ) (w : ∀ i, (T i).H → ℂ) :
    opC (joint T) (pair (product w) (product u) - ∑ i, pair (mixedWord i w v) c) =
      delta T c v u w := by
  rw [opC_sub,joint_applyC,delta]
  exact congrArg (_ - ·) (Matrix.mulVec_sum _ _ _)

lemma delta_norm (hA : ∀ i, Op (T i).matrix D)
    {u : ∀ i, (T i).Low → ℂ} {w : ∀ i, (T i).H → ℂ}
    (hu : ∀ i, cnorm (u i) ≤ 1) (hw : ∀ i, cnorm (w i) ≤ 1)
    (hv : ∀ i, cnorm (v i) ≤ 1) (hc : cnorm c ≤ 1) :
    cnorm (delta T c v u w) ≤ D^Fintype.card I * (1+Fintype.card I) := by
  rw [← delta_eq]
  apply (joint_op hA).lift.eval
  refine (cnorm_sub _ _).trans (add_le_add ?_ ((cnorm_sum _ _).trans ?_))
  · rw [cnorm_pair]
    exact (mul_le_of_le_one_right (cnorm_nn _) (cproduct_unit hu)).trans (cproduct_unit hw)
  · rw [← card_univ,← mul_one (↑(#(univ : Finset I)):ℝ),← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro i _
    rw [cnorm_pair]
    exact (mul_le_of_le_one_right (cnorm_nn _) hc).trans (mixedWord_unit hw hv i)

def adjusted (T : I → Channel Z p) (μ : Law X) (u : X → ∀ i, (T i).Low → ℂ)
    (w : X → ∀ i, (T i).H → ℂ) (x : X) :=
  remainder (fun i => cmean μ (values T u w i)) (fun i => values T u w i x)
    (fun i => kept T μ u w i x)

lemma delta_gap (hA : ∀ i, Op (T i).matrix D)
    (hu : ∀ x, 0 < μ x → ∀ i, (T i).tested P S B (u x i))
    (hw : ∀ i, CBdd μ (fun x => w x i) 1)
    (hs : ∀ i, CSpread μ (fun x => u x i) a)
    (hb : ∀ i, cnorm (v i) ≤ 1)
    (hv : ∀ i, cnorm (v i - cmean μ (fun x => w x i)) ≤ a)
    (hc : cnorm (c - cmean μ (fun x => product (u x))) ≤ a)
    (hB : 1 ≤ B) (ha : 0 ≤ a) (x : X) (hx : 0 < μ x) :
    cnorm (delta T c v (u x) (w x) - adjusted T μ u w x) ≤
      Fintype.card I * drift (Fintype.card I) D B a := by
  have he : delta T c v (u x) (w x) - adjusted T μ u w x =
      (∑ i, newPaired T μ u w x i) - ∑ i, paired T c v (w x) i := by
    unfold delta adjusted remainder newPaired values
    rw [sub_sub_sub_cancel_left]
  rw [he,cnorm_sub_comm,← sum_sub_distrib,← card_univ (α := I),← nsmul_eq_mul]
  exact (cnorm_sum _ _).trans (sum_le_card_nsmul _ _ _
    fun i _ => paired_gap hA hu hw hs hb hv hc hB ha x hx i)

lemma delta_pair (hA : ∀ i, Op (T i).matrix D)
    (hu : ∀ x, 0 < μ x → ∀ i, (T i).tested P S B (u x i))
    (hw : ∀ i, CBdd μ (fun x => w x i) 1)
    (hs : ∀ i, CSpread μ (fun x => u x i) a)
    (hb : ∀ i, cnorm (v i) ≤ 1)
    (hv : ∀ i, cnorm (v i - cmean μ (fun x => w x i)) ≤ a)
    (hc : cnorm (c - cmean μ (fun x => product (u x))) ≤ a)
    (hB : 1 ≤ B) (ha : 0 ≤ a)
    {z : X → V → ℝ} (hz : Bdd μ z 1)
    {L : Matrix V (RealSpace (I → Z)) ℝ} (hl : Op L R) :
    |μ.E (fun x => z x ⬝ᵥ L *ᵥ encode (delta T c v (u x) (w x))) -
      μ.E (fun x => z x ⬝ᵥ L *ᵥ encode (adjusted T μ u w x))| ≤
      R * (Fintype.card I * drift (Fintype.card I) D B a) := by
  apply pairing_error hz
  apply μ.E_le_of_forall_le
  intro x hx
  rw [← Matrix.mulVec_sub,← encode_sub]
  apply hl.eval
  rw [encode_norm]
  exact delta_gap hA hu hw hs hb hv hc hB ha x hx

end Channel
end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Fresh
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
variable {I X Z V : Type} [Fintype I] [Fintype X] [Fintype Z] [Fintype V]
  {p m : ℕ} {μ : Law X} {P S B D a R K r c : ℝ} {s : Stage}

lemma recenter_all {U : I → Type} [∀ i, Fintype (U i)] {f : ∀ i, X → U i → ℝ}
    (hr : s.RegSize r c a) (hI : (Fintype.card I:ℝ) ≤ a) (hg : 192/r ≤ log s.K)
    (hd : ∀ i, (Fintype.card (U i):ℝ)+1 ≤ s.K^s.D) (hb : ∀ i, Bdd μ (f i) 1) :
    ∃ ν, Shift μ ν (s.K^c) ∧ ∀ i, Recenter ν s.K r ((4*s.K^(-r/6))^2) (f i) := by
  obtain ⟨ν,hn,h⟩ := refresh (V := fun i => Option (U i))
    (u := fun i x => padVec (f i x)) s.reg hr hI (fun i => by simpa using hd i)
    (fun i x hx => padVec_unit (hb i x hx))
  exact ⟨ν,hn,fun i => ⟨(hb i).shift hn,h.scalar i,
    spread_of_pad s.hk hr.ha hg ((hb i).shift hn) (h.linear i)⟩⟩

lemma recenter_two {U : I → Type} [∀ i, Fintype (U i)]
    {f : ∀ i, X → U i → ℝ} {g : I → X → Z → ℝ}
    (hr : s.RegSize r c a) (hI : (2*Fintype.card I:ℝ) ≤ a) (hg : 192/r ≤ log s.K)
    (hd : ∀ i, (Fintype.card (U i):ℝ)+1 ≤ s.K^s.D)
    (he : (Fintype.card Z:ℝ)+1 ≤ s.K^s.D)
    (hb : ∀ i, Bdd μ (f i) 1) (hb' : ∀ i, Bdd μ (g i) 1) :
    ∃ ν, Shift μ ν (s.K^c) ∧
      (∀ i, Recenter ν s.K r ((4*s.K^(-r/6))^2) (f i)) ∧
      (∀ i, Recenter ν s.K r ((4*s.K^(-r/6))^2) (g i)) := by
  let T := Sum.elim U (fun _ : I => Z)
  let fi : ∀ i : I ⊕ I, Fintype (T i) := by
    rintro (i|i) <;> simp only [T,Sum.elim_inl,Sum.elim_inr] <;> infer_instance
  let h : ∀ i, X → T i → ℝ := fun i => match i with
    | .inl j => f j
    | .inr j => g j
  have hd' : ∀ i, (Fintype.card (T i):ℝ)+1 ≤ s.K^s.D := by
    rintro (i|i)
    · exact hd _
    · exact he
  have hh : ∀ i, Bdd μ (h i) 1 := by
    rintro (i|i)
    · exact hb _
    · exact hb' _
  obtain ⟨ν,hn,hr'⟩ := recenter_all (U := T) hr
    (by simpa [two_mul] using hI) hg hd' hh
  exact ⟨ν,hn,fun i => hr' (.inl i),fun i => hr' (.inr i)⟩

lemma finalRate_pos : 0 < finalRate := by norm_num [finalRate,base]
lemma finalRate_le : finalRate ≤ 1 := by norm_num [finalRate,base]

def finalNoise (K : ℝ) := 4*K^(-finalRate/6)

lemma finalNoise_pos (s : Stage) : 0 < finalNoise s.K :=
  mul_pos (by norm_num) (Real.rpow_pos_of_pos s.hk0 _)

lemma finalNoise_mean (s : Stage) : s.K^(-(base/128)) ≤ finalNoise s.K := by
  exact (Real.rpow_le_rpow_of_exponent_le s.hk'
    (by norm_num [finalRate,base] : -(base/128) ≤ -finalRate/6)).trans
    (le_mul_of_one_le_left (Real.rpow_nonneg s.hk0.le _) (by norm_num))

namespace Channel
variable {T : I → Channel Z p}
  {u : X → ∀ i, (T i).Low → ℂ} {w : X → ∀ i, (T i).H → ℂ}

lemma fresh (hr : s.RegSize finalRate (base/64) a)
    (hI : (2*Fintype.card I:ℝ) ≤ a) (hg : 192/finalRate ≤ log s.K)
    (hd : ∀ i, (Fintype.card (RealSpace (T i).Low):ℝ)+1 ≤ s.K^s.D)
    (he : (Fintype.card (RealSpace Z):ℝ)+1 ≤ s.K^s.D)
    (hu : ∀ x, 0 < μ x → ∀ i, (T i).tested P S B (u x i))
    (hw : ∀ i, CBdd μ (fun x => w x i) 1) (hB : 0 < B) :
    ∃ ν, Shift μ ν (s.K^(base/64)) ∧
      (∀ i, Recenter ν s.K finalRate ((finalNoise s.K)^2) (fun x => encode (u x i))) ∧
      (∀ i, Recenter ν s.K finalRate ((finalNoise s.K)^2) (scaled B (values T u w i))) := by
  apply recenter_two hr hI hg hd he
  · intro i x hx
    rw [encode_norm]
    exact (hu x hx i).unit
  · exact fun i => (output_bdd (fun x hx => hu x hx i) (hw i)).scaled hB

end Channel
end LogRank.ScaleModel
end

-- LogRank.ScaleModel.PowerLimit
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

structure PowerLimit (A : ℝ) (i : ℕ) (x : ℝ) : Prop where
  base : 2 ≤ A
  nn : 0 ≤ x
  le : x ≤ A^i

namespace PowerLimit
variable {A x y : ℝ} {i j n : ℕ}

lemma basic (hA : 2 ≤ A) (hx : 0 ≤ x) (h : x ≤ A) : PowerLimit A 1 x :=
  ⟨hA,hx,by simpa using h⟩

lemma self (hA : 2 ≤ A) : PowerLimit A 1 A :=
  basic hA (by linarith) le_rfl

lemma one (hA : 2 ≤ A) : PowerLimit A 0 1 :=
  ⟨hA,zero_le_one,by rw [pow_zero]⟩

lemma mono (h : PowerLimit A i x) (hy : 0 ≤ y) (hxy : y ≤ x) : PowerLimit A i y :=
  ⟨h.base,hy,hxy.trans h.le⟩

lemma inc (h : PowerLimit A i x) (hi : i ≤ j) : PowerLimit A j x :=
  ⟨h.base,h.nn,h.le.trans (pow_le_pow_right₀ (by linarith only [h.base]) hi)⟩

lemma of_base (h : PowerLimit A i x) (ha : A ≤ y) : PowerLimit y i x :=
  ⟨h.base.trans ha,h.nn,h.le.trans (pow_le_pow_left₀ (by linarith only [h.base]) ha i)⟩

lemma mul (h : PowerLimit A i x) (g : PowerLimit A j y) : PowerLimit A (i+j) (x*y) :=
  ⟨h.base,mul_nonneg h.nn g.nn,by
    rw [pow_add]
    exact mul_le_mul h.le g.le g.nn (h.nn.trans h.le)⟩

lemma pow (h : PowerLimit A i x) (n : ℕ) : PowerLimit A (i*n) (x^n) :=
  ⟨h.base,pow_nonneg h.nn _,by rw [pow_mul]; exact pow_le_pow_left₀ h.nn h.le _⟩

lemma add (h : PowerLimit A i x) (g : PowerLimit A j y) :
    PowerLimit A (max i j+1) (x+y) := by
  refine ⟨h.base,add_nonneg h.nn g.nn,?_⟩
  have hh := (h.inc (le_max_left i j)).le
  have hg := (g.inc (le_max_right i j)).le
  rw [pow_succ]
  exact (add_le_add hh hg).trans (by rw [← mul_two]; gcongr; exact h.nn.trans hh; exact h.base)

lemma end_le (h : PowerLimit A i x) (hi : i ≤ j) (hA : A^j ≤ y) : x ≤ y :=
  (h.inc hi).le.trans hA

end PowerLimit

namespace ReplaceData

variable (b : ReplaceData)

def cap := b.s.M*b.B₁
def raw := b.s.M*b.P*b.S^b.p
def inputCap := b.s.bound*b.B₁^b.m
def witnessCap := b.s.M*b.inputCap
def projectionCap := b.baseCost^(12*(b.p+1))

namespace Checks
variable {b} {G R τ δ κ ε : ℝ} (h : b.Checks G R τ δ κ ε)
include h

lemma B1 : 1 ≤ b.B₁ := by
  nlinarith only [h.hB₀,b.s.bound_ge,h.hB₁]

lemma B1' : b.s.bound ≤ b.B₁ := by
  nlinarith only [h.hB₀,b.s.bound_ge,h.hB₁]

lemma M : b.s.M ≤ b.B₁ := by
  refine le_trans ?_ h.B1'
  unfold Stage.bound
  linarith only [b.s.hm]

lemma cap1 : 1 ≤ b.cap := one_le_mul_of_one_le_of_one_le b.s.hm h.B1
lemma raw1 : 1 ≤ b.raw :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le b.s.hm h.hP)
    (one_le_pow₀ h.hS)
lemma input1 : 1 ≤ b.inputCap :=
  one_le_mul_of_one_le_of_one_le b.s.bound_ge (one_le_pow₀ h.B1)
lemma witness1 : 1 ≤ b.witnessCap :=
  one_le_mul_of_one_le_of_one_le b.s.hm h.input1

lemma bigX : 100 ≤ b.baseCost := by
  have h₁ : 1 ≤ (b.m+b.p+2:ℝ) := by linarith
  have h₂ : 1 ≤ b.s.M+b.B₁+1 := by linarith only [h.B1,b.s.hm]
  exact (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 100) h₁).trans
    (le_mul_of_one_le_right (by positivity) h₂)

lemma twoX : 2 ≤ b.baseCost := (by norm_num : (2:ℝ) ≤ 100).trans h.bigX

lemma X (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 100) : PowerLimit b.baseCost 1 x :=
  PowerLimit.basic h.twoX hx (hx'.trans h.bigX)

lemma countX : PowerLimit b.baseCost 1 (b.m+b.p+2) := by
  refine PowerLimit.basic h.twoX (by positivity) ?_
  have h₂ : 1 ≤ b.s.M+b.B₁+1 := by linarith only [h.B1,b.s.hm]
  exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 100)).trans
    (le_mul_of_one_le_right (by positivity) h₂)

lemma pX : PowerLimit b.baseCost 1 (b.p:ℝ) :=
  h.countX.mono (by positivity) (by linarith)

lemma mX : PowerLimit b.baseCost 1 (b.m:ℝ) :=
  h.pX.mono (by positivity) (Nat.cast_le.mpr h.hp)

lemma B1X : PowerLimit b.baseCost 1 b.B₁ := by
  refine PowerLimit.basic h.twoX (zero_le_one.trans h.B1) ?_
  exact (show b.B₁ ≤ b.s.M+b.B₁+1 by linarith only [b.s.hm]).trans
    (le_mul_of_one_le_left (by linarith only [b.s.hm,h.B1]) (by linarith))

lemma MX : PowerLimit b.baseCost 1 b.s.M :=
  h.B1X.mono (zero_le_one.trans b.s.hm) h.M

lemma boundX : PowerLimit b.baseCost 1 b.s.bound :=
  h.B1X.mono (zero_le_one.trans b.s.bound_ge) h.B1'

lemma capX : PowerLimit b.baseCost 2 b.cap := h.MX.mul h.B1X
lemma inputX : PowerLimit b.baseCost (b.m+1) b.inputCap := by
  simpa only [inputCap,one_mul,add_comm] using h.boundX.mul (h.B1X.pow b.m)
lemma witnessX : PowerLimit b.baseCost (b.m+2) b.witnessCap := by
  apply (h.MX.mul h.inputX).inc
  omega

omit h in
lemma bigQ (b : ReplaceData) : 100*(b.m+b.p+2) ≤ b.Q := by
  unfold Q
  exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)

lemma XG : b.baseCost ≤ G := (PowerLimit.self h.twoX).end_le
  (le_trans (by omega) (bigQ b)) h.hG

lemma bigG : 100 ≤ G := h.bigX.trans h.XG
lemma G1 : 1 ≤ G := (by norm_num : (1:ℝ) ≤ 100).trans h.bigG
lemma twoG : 2 ≤ G := (by norm_num : (2:ℝ) ≤ 100).trans h.bigG
lemma GR : G ≤ R := by
  have hh : G ≤ G*b.P*b.S^b.p := (le_mul_of_one_le_right (zero_le_one.trans h.G1) h.hP).trans
    (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans h.G1) (zero_le_one.trans h.hP))
      (one_le_pow₀ h.hS))
  exact hh.trans ((le_self_pow₀ (h.G1.trans hh) (by have := (bigQ b); omega : b.Q ≠ 0)).trans h.hR)

lemma bigR : 100 ≤ R := h.bigG.trans h.GR
lemma R1 : 1 ≤ R := h.G1.trans h.GR
lemma R4 : 4 ≤ R := (by norm_num : (4:ℝ) ≤ 100).trans h.bigR
lemma G0 : 0 < G := zero_lt_one.trans_le h.G1
lemma R0 : 0 < R := zero_lt_one.trans_le h.R1

end Checks
end ReplaceData
end LogRank.ScaleModel
end

-- LogRank.ScaleModel.ChannelLimit
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

namespace ReplaceData

def largeBase (b : ReplaceData) (G : ℝ) := G*b.P*b.S^b.p

namespace Checks
variable {b : ReplaceData} {G R τ δ κ ε : ℝ} (h : b.Checks G R τ δ κ ε)
include h

lemma X_le_G {i : ℕ} {x : ℝ} (hx : PowerLimit b.baseCost i x)
    (hi : i ≤ 100*(b.m+b.p+2)) : x ≤ G := hx.end_le (hi.trans (bigQ b)) h.hG

lemma projX : PowerLimit b.baseCost (12*(b.p+1)) b.projectionCap :=
  ⟨h.twoX,pow_nonneg (by linarith only [h.twoX]) _,le_rfl⟩

lemma projG : b.projectionCap ≤ G := h.X_le_G h.projX (by omega)
lemma proj1 : 1 ≤ b.projectionCap := one_le_pow₀ (by linarith only [h.twoX])
lemma inputG : b.inputCap ≤ G := h.X_le_G h.inputX (by omega)
lemma witnessG : b.witnessCap ≤ G := h.X_le_G h.witnessX (by omega)
lemma capG : b.cap ≤ G := h.X_le_G h.capX (by omega)

lemma pinCost {n : ℕ} (hn : n ≤ b.m) :
    b.witnessCap*b.cap^n ≤ b.projectionCap :=
  ((h.witnessX.mul (h.capX.pow n)).inc (by have := h.hp; omega :
    b.m+2+2*n ≤ 12*(b.p+1))).le

lemma tensorCost {n : ℕ} (hn : n ≤ b.m) :
    (4*b.cap)^n*(b.witnessCap*4^n) ≤ b.projectionCap := by
  have hp := h.hp
  have h4 := h.X 4 (by norm_num) (by norm_num)
  exact ((((h4.mul h.capX).pow n).mul (h.witnessX.mul (h4.pow n))).inc
    (by omega : (1+2)*n+(b.m+2+1*n) ≤ 12*(b.p+1))).le

lemma groupCost : b.projectionCap*(b.cap+b.cap) ≤ G :=
  h.X_le_G (h.projX.mul (h.capX.add h.capX)) (by omega)

lemma groupAllowance :
    groupCap b.p b.a.q b.projectionCap (b.s.M*b.P) ≤ G*b.a.P := by
  have ht : 0 ≤ padFactor b.a.q*realFactor b.p*b.s.M*b.P := by
    have := b.s.hm
    have := h.hP
    unfold padFactor realFactor
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.cap h.G0.le)
  unfold groupCap
  linarith only [mul_le_mul_of_nonneg_right h.projG ht,mul_nonneg h.G0.le ht]

lemma hpad : padFactor b.a.q ≤ b.a.P := by
  have hr : 1 ≤ realFactor b.p := by
    unfold realFactor
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by norm_num)))
      (one_le_pow₀ (by norm_num))
  have hp : 0 ≤ padFactor b.a.q := by unfold padFactor; positivity
  have he := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 10) hr) b.s.hm) h.hP
  refine (le_mul_of_one_le_right hp he).trans ?_
  linarith only [h.cap]

lemma hwidth : 2 ≤ b.a.d := by
  have ht := h.low
  unfold responseWidth at ht
  linarith only [ht,mul_nonneg (Nat.cast_nonneg (α := ℝ) b.p) (zero_le_one.trans h.hd)]

lemma hslope : 2 ≤ b.a.S := by
  have ht := h.slope
  unfold responseSlope slotFactor at ht
  linarith only [ht,h.hS,mul_nonneg (Nat.cast_nonneg (α := ℝ) b.p) (zero_le_one.trans h.hS)]

lemma last : b.t ≤ b.a.e := by
  have ht := h.high
  linarith only [ht,h.ht,h.hl,le_max_right b.e b.t]

lemma plan : ManyPlan b.a b.m b.l b.t b.projectionCap G := by
  have hl := zero_lt_one.trans_le h.hl
  refine ⟨h.many,h.last,h.hp.trans ((Nat.le_add_right _ _).trans h.degree.ge),
    ?_,h.hslope,hl,hl.trans_le h.ht,h.hm,h.projG⟩
  have h2 := h.X 2 (by norm_num) (by norm_num)
  have hb := h.X_le_G ((h2.pow b.m).mul (h.projX.mul (h.mX.pow b.m))) (by omega)
  rw [productCap,mul_comm G]
  exact mul_le_mul h.hpad hb (by have := h.proj1; positivity) (zero_le_one.trans b.a.hP)

lemma countCost {n : ℕ} (hn : n ≤ b.m) :
    1+2*(n:ℝ)+4^n ≤ G := by
  have ht := h.mX.mono (Nat.cast_nonneg n) (Nat.cast_le.mpr hn)
  exact h.X_le_G (((PowerLimit.one h.twoX).add ((h.X 2 (by norm_num) (by norm_num)).mul ht)).add
    ((h.X 4 (by norm_num) (by norm_num)).pow n)) (by omega)

lemma GY : G ≤ b.largeBase G :=
  (le_mul_of_one_le_right h.G0.le h.hP).trans
    (le_mul_of_one_le_right (mul_nonneg h.G0.le (zero_le_one.trans h.hP)) (one_le_pow₀ h.hS))

lemma Y (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ G) : PowerLimit (b.largeBase G) 1 x :=
  PowerLimit.basic (h.twoG.trans h.GY) hx (hx'.trans h.GY)

lemma rawY : PowerLimit (b.largeBase G) 1 b.raw := by
  refine PowerLimit.basic (h.twoG.trans h.GY) (zero_le_one.trans h.raw1) ?_
  have := h.hP
  have := h.hS
  unfold raw largeBase
  gcongr
  exact h.X_le_G h.MX (by omega)

lemma Y_le_R {i : ℕ} {x : ℝ} (hx : PowerLimit (b.largeBase G) i x)
    (hi : i ≤ 100*(b.m+b.p+2)) : x ≤ R := hx.end_le (hi.trans (bigQ b)) h.hR

lemma rawR : b.raw ≤ R := h.Y_le_R h.rawY (by omega)

lemma groupRaw : b.projectionCap*(b.raw*4) ≤ R/4 := by
  have h4 := h.Y 4 (by norm_num) ((by norm_num : (4:ℝ) ≤ 100).trans h.bigG)
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
  exact h.Y_le_R (((h.Y _ h.projX.nn h.projG).mul (h.rawY.mul h4)).mul h4) (by omega)

lemma deltaRaw {n : ℕ} (hn : n ≤ b.m) :
    b.witnessCap*(b.raw^n*(1+n)) ≤ R := by
  have hx := (h.mX.mono (Nat.cast_nonneg n) (Nat.cast_le.mpr hn))
  have hy := h.Y _ hx.nn (h.X_le_G hx (by omega))
  exact h.Y_le_R ((h.Y _ h.witnessX.nn h.witnessG).mul
    ((h.rawY.pow n).mul ((PowerLimit.one (h.twoG.trans h.GY)).add hy))) (by omega)

end Checks
end ReplaceData
end LogRank.ScaleModel
end

-- LogRank.ScaleModel.ChannelDims
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

variable {I U V Z : Type} [Fintype I] [DecidableEq I] [Fintype U] [Fintype V] [Fintype Z]
  {D : ℝ} {i j n : ℕ}

lemma PowerLimit.prodCard (h : PowerLimit D i (Fintype.card U:ℝ))
    (g : PowerLimit D j (Fintype.card V:ℝ)) :
    PowerLimit D (i+j) (Fintype.card (U × V):ℝ) := by
  rw [Fintype.card_prod,Nat.cast_mul]
  exact h.mul g

lemma PowerLimit.realCard (h : PowerLimit D i (Fintype.card U:ℝ)) :
    PowerLimit D (i+1) (Fintype.card (RealSpace U):ℝ) := by
  unfold RealSpace
  rw [Fintype.card_sum,Nat.cast_add]
  simpa only [max_self] using h.add h

lemma PowerLimit.wordCard (h : PowerLimit D i (Fintype.card U:ℝ)) (p : ℕ) :
    PowerLimit D (i*p) (Fintype.card (Word U p):ℝ) := by
  unfold Word
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact h.pow p

lemma PowerLimit.functionCard (h : PowerLimit D i (Fintype.card U:ℝ)) :
    PowerLimit D (i*Fintype.card I) (Fintype.card (I → U):ℝ) := by
  rw [Fintype.card_fun,Nat.cast_pow]
  exact h.pow _

lemma PowerLimit.piCard {U : I → Type} [∀ i, Fintype (U i)] (hD : 2 ≤ D)
    (h : ∀ j, PowerLimit D i (Fintype.card (U j):ℝ)) :
    PowerLimit D (i*Fintype.card I) (Fintype.card (∀ j, U j):ℝ) := by
  refine ⟨hD,by positivity,?_⟩
  rw [Fintype.card_pi,Nat.cast_prod,pow_mul]
  simpa only [prod_const,card_univ] using prod_le_prod₀ (s := univ)
    (fun j _ => (h j).nn) (fun j _ => (h j).le)

namespace ReplaceData
variable {b : ReplaceData}

structure Fits (b : ReplaceData) (T : Channel Z b.p) : Prop where
  low : (Fintype.card T.U:ℝ) ≤ b.d
  high : (Fintype.card T.H:ℝ) ≤ b.h
  last : (Fintype.card T.J:ℝ) ≤ b.e
  side : LastSize T.H T.J b.t (4*max b.e b.t)
  raw : Op (canonical T.coeff) (b.P*b.S^b.p)

namespace Checks
variable {G R τ δ κ ε : ℝ} (h : b.Checks G R τ δ κ ε)
include h

lemma width_sum : b.d+b.e+b.h+b.z+1 ≤ b.width := by
  exact le_mul_of_one_le_left (by linarith only [h.hd,h.he,h.hh,h.hz]) (by linarith)

lemma widthTwo : 2 ≤ b.width :=
  (show 2 ≤ b.d+b.e+b.h+b.z+1 by linarith only [h.hd,h.he,h.hh,h.hz]).trans h.width_sum

lemma width_sum_limit : PowerLimit b.width 1 (b.d+b.e+b.h+b.z+1) :=
  PowerLimit.basic h.widthTwo (by linarith only [h.hd,h.he,h.hh,h.hz]) h.width_sum

lemma width_d (hu : (Fintype.card U:ℝ) ≤ b.d) :
    PowerLimit b.width 1 (Fintype.card U:ℝ) :=
  h.width_sum_limit.mono (by positivity) (by linarith only [hu,h.he,h.hh,h.hz])

lemma width_e (hu : (Fintype.card U:ℝ) ≤ b.e) :
    PowerLimit b.width 1 (Fintype.card U:ℝ) :=
  h.width_sum_limit.mono (by positivity) (by linarith only [hu,h.hd,h.hh,h.hz])

lemma width_h (hu : (Fintype.card U:ℝ) ≤ b.h) :
    PowerLimit b.width 1 (Fintype.card U:ℝ) :=
  h.width_sum_limit.mono (by positivity) (by linarith only [hu,h.hd,h.he,h.hz])

lemma width_z (hu : (Fintype.card U:ℝ) ≤ b.z) :
    PowerLimit b.width 1 (Fintype.card U:ℝ) :=
  h.width_sum_limit.mono (by positivity) (by linarith only [hu,h.hd,h.he,h.hh])

lemma width_le {x : ℝ} (hx : PowerLimit b.width i x) (hi : i ≤ 100*(b.m+b.p+2)) :
    x ≤ b.s.K^b.s.D := hx.end_le (hi.trans (bigQ b)) h.hdim

lemma width_low {T : Channel Z b.p} (hf : b.Fits T) :
    PowerLimit b.width (b.p+1) (Fintype.card T.Low:ℝ) := by
  simpa only [one_mul] using
    ((h.width_d hf.low).wordCard b.p).prodCard (h.width_e hf.last)

lemma width_pair {T : Channel Z b.p} (hf : b.Fits T) :
    (Fintype.card (RealSpace T.Low):ℝ)+1 ≤ b.s.K^b.s.D :=
  h.width_le ((h.width_low hf).realCard.add (PowerLimit.one h.widthTwo)) (by omega)

lemma width_value (hz : (Fintype.card Z:ℝ) ≤ b.z) :
    (Fintype.card (RealSpace Z):ℝ)+1 ≤ b.s.K^b.s.D :=
  h.width_le ((h.width_z hz).realCard.add (PowerLimit.one h.widthTwo)) (by omega)

lemma width_product (hi : Fintype.card I ≤ b.m) (hz : (Fintype.card Z:ℝ) ≤ b.z) :
    (Fintype.card (I → RealSpace Z):ℝ) ≤ b.s.K^b.s.D :=
  h.width_le ((h.width_z hz).realCard.functionCard (I := I)) (by omega)

lemma width_channels {T : I → Channel Z b.p} (hi : Fintype.card I ≤ b.m)
    (hf : ∀ i, b.Fits (T i)) :
    (Fintype.card ((∀ i, (T i).H) × (∀ i, (T i).Low)):ℝ) ≤ b.s.K^b.s.D := by
  apply (PowerLimit.piCard h.widthTwo (fun i => h.width_h (hf i).high) |>.prodCard
    (PowerLimit.piCard h.widthTwo (fun i => h.width_low (hf i)))).end_le _ h.hdim
  rw [Q]
  have hm : Fintype.card I ≤ b.m+b.p+2 := by omega
  have hp : b.p+1 ≤ b.m+b.p+2 := by omega
  have ht := Nat.mul_le_mul hp hm
  have ht' := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (b.m+b.p+2)
  have ht'' := Nat.pow_le_pow_right (by omega : 0 < b.m+b.p+2) (by decide : 2 ≤ 3)
  rw [sq] at ht' ht''
  omega

lemma fits_raw {T : Channel Z b.p} (hf : b.Fits T) :
    Op (canonical T.coeff) b.raw := by
  have hp := h.hP
  have hs := h.hS
  refine hf.raw.mono ?_
  unfold raw
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (zero_le_one.trans h.hP) b.s.hm) (by positivity)

end Checks
end ReplaceData
end LogRank.ScaleModel
end

-- LogRank.ScaleModel.ChannelCost
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleCuts
namespace ReplaceData

def varianceProduct (b : ReplaceData) := b.variance*b.t⁻¹+b.l⁻¹*b.l⁻¹

namespace Checks
variable {b : ReplaceData} {G R τ δ κ ε : ℝ} (h : b.Checks G R τ δ κ ε)
  {I Z V X : Type} [Fintype I] [DecidableEq I] [Fintype Z] [Fintype V] [Fintype X]
  {n : ℕ} {μ : Law X}

include h
lemma driftCost (hn : n ≤ b.m) :
    b.witnessCap*(n*Channel.drift n b.raw b.cap (finalNoise b.s.K)) ≤ b.ω := by
  have h1 := PowerLimit.one (h.twoG.trans h.GY)
  have h4 := h.Y 4 (by norm_num) ((by norm_num : (4:ℝ) ≤ 100).trans h.bigG)
  have hx := h.mX.mono (Nat.cast_nonneg n) (Nat.cast_le.mpr hn)
  have hy := h.Y _ hx.nn (h.X_le_G hx (by omega))
  have hc := h.Y _ h.capX.nn h.capG
  have hb := h.Y _ h.witnessX.nn h.witnessG
  have ha := (h.rawY.pow n).mul (h1.add (hy.mul h4))
  have hd := hy.mul ((hc.pow n).mul (hc.add (h.rawY.mul h4)))
  have hp := hb.mul (hy.mul (ha.add hd))
  have ht := h.Y_le_R hp (by omega)
  refine le_trans ?_ h.small
  have ht' := ht.trans (le_self_pow₀ h.R1 (by decide : (4:ℕ) ≠ 0))
  refine le_trans (le_of_eq ?_) (mul_le_mul ht' h.center (finalNoise_pos _).le
    (pow_nonneg h.R0.le _))
  unfold Channel.drift finalNoise
  ring

lemma sqrtBound : b.ω ≤ √b.ω := by
  nlinarith only [h.hω,h.hω',sq_sqrt h.hω.le,sqrt_nonneg b.ω]

lemma omegaBound : b.ω ≤ δ :=
  h.sqrtBound.trans ((le_mul_of_one_le_left (sqrt_nonneg _)
    (one_le_pow₀ h.G1)).trans h.fit)

lemma small1 : κ ≤ b.ω :=
  (le_mul_of_one_le_left h.hκ.le (one_le_pow₀ h.R1)).trans h.small

lemma remainderCost (hn : n ≤ b.m) :
    (1+2*(n:ℝ)+4^n)*(G*b.ω+κ) ≤ 2*δ := by
  have hg := h.G0
  have hw := h.hω
  have hk := h.hκ
  refine (mul_le_mul_of_nonneg_right (h.countCost hn) (by positivity)).trans ?_
  have h1 : G*b.ω ≤ G*√b.ω := mul_le_mul_of_nonneg_left h.sqrtBound hg.le
  have h2 : κ ≤ G*√b.ω := h.small1.trans
    (h.sqrtBound.trans (le_mul_of_one_le_left (sqrt_nonneg _) h.G1))
  have h3 : G^2*√b.ω ≤ δ := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.G1 (by decide : 2 ≤ (4:ℕ))) (sqrt_nonneg _)).trans h.fit
  linarith only [h3,mul_le_mul_of_nonneg_left (add_le_add h1 h2) hg.le]

omit h in
lemma prod1 (b : ReplaceData) : b.t⁻¹*b.variance ≤ b.varianceProduct := by
  rw [varianceProduct,mul_comm]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

lemma prod2 : b.l⁻¹*b.l⁻¹ ≤ b.varianceProduct := by
  apply le_add_of_nonneg_left
  exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (zero_le_one.trans (h.hl.trans h.ht)))

omit h in
lemma gain1 (b : ReplaceData) : 1 ≤ b.gain := by
  have hC := b.s.hc
  have hD := b.s.hd
  have hr := finalRate_pos
  exact Real.one_le_exp_iff.mpr (by positivity)

lemma two (hI : Fintype.card I ≤ b.m)
    (hv : (Fintype.card V:ℝ) ≤ b.h) (hz : (Fintype.card Z:ℝ) ≤ b.z) :
    TwoBound μ I (RealSpace Z) V b.s.K finalRate b.varianceProduct b.projectionCap κ := by
  apply two_bound b.s.multi b.s.hk b.s.hd finalRate_pos finalRate_le h.hε h.hε'
    _ (h.width_product hI hz) h.hκ.le
  · refine le_trans ?_ h.product
    have ht := h.projG.trans h.GR
    have ha : 0 ≤ b.varianceProduct := (mul_self_nonneg _).trans h.prod2
    have hg := gain1 b
    have hh := h.hh
    have he := h.proj1
    change (2*b.gain^(2*Fintype.card I)*b.varianceProduct*Fintype.card V+2*ε^2)*
      b.projectionCap^2 ≤ (2*b.gain^(2*b.m)*b.varianceProduct*b.h+2*ε^2)*R^2
    gcongr
  · have hr := finalRate_pos
    have hd := b.s.hd
    have hnn : 0 ≤ log (2/ε) :=
      log_nonneg ((one_le_div h.hε).mpr (by linarith only [h.hε']))
    refine le_trans ?_ h.multi
    gcongr

lemma pairError {T : Channel Z b.p}
    (hv : (Fintype.card V:ℝ) ≤ b.h) (hf : b.Fits T) {f : X → RealSpace T.Low → ℝ}
    (hr : Recenter μ b.s.K finalRate b.variance f) :
    PairError μ f (RealSpace T.H) V b.t (R/4) κ := by
  have ht := zero_lt_one.trans_le (h.hl.trans h.ht)
  apply pair_error b.s.relative b.s.hk b.s.hd h.R4 finalRate_pos finalRate_le h.hε h.hε' h.rel
    (by linarith only [h.width_pair hf]) (h.width_le (h.width_h hf.high).realCard (by omega))
    (h.width_le (h.width_h hv) (by omega)) hr.bdd (scalar_centered hr.bdd hr.pad) hr.spread
    (sq_nonneg _) ht (by linarith) h.hκ.le
  refine le_trans ?_ h.pair
  have hs : 0 ≤ b.variance := sq_nonneg _
  gcongr
  · exact (exp_pos _).le
  · exact le_rfl

end Checks
end ReplaceData
end LogRank.ScaleModel
end

-- LogRank.ScaleModel.NoWitness
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts Channel
namespace ReplaceData.Checks
variable {b : ReplaceData} {G R τ δ κ ε c : ℝ} (h : b.Checks G R τ δ κ ε)
  {I Z V X : Type} [Fintype I] [DecidableEq I] [Fintype Z] [Fintype V] [Fintype X]
  {μ ν : Law X} {T : I → Channel Z b.p}
  {u : X → ∀ i, (T i).Low → ℂ} {w : X → ∀ i, (T i).H → ℂ}
  {z : X → V → ℝ} {L : Matrix V (RealSpace (I → Z)) ℝ}

include h
lemma adjusted_bound (hI : Fintype.card I ≤ b.m)
    (hv : (Fintype.card V:ℝ) ≤ b.h) (hz : (Fintype.card Z:ℝ) ≤ b.z)
    (hf : ∀ i, b.Fits (T i)) (hl : Op L b.witnessCap)
    (hu : ∀ x, 0 < ν x → ∀ i, (T i).tested (b.s.M*b.P) b.S b.cap (u x i))
    (hw : ∀ i, CBdd ν (fun x => w x i) 1)
    (hs : ∀ i, Recenter ν b.s.K finalRate b.variance (fun x => encode (u x i)))
    (ht : ∀ i, Recenter ν b.s.K finalRate b.variance (scaled b.cap (values T u w i)))
    (ho : b.a.Orthogonal μ z c b.ω) (hn : Shift μ ν c) (hb : Bdd ν z 1) :
    |ν.E (fun x => z x ⬝ᵥ L *ᵥ encode (adjusted T ν u w x))| ≤ 2*δ := by
  have ht' (i : I) : CBdd ν (values T u w i) b.cap :=
    output_bdd (fun x hx => hu x hx i) (hw i)
  refine le_trans (remainder_pair_bound (y := kept T ν u w) h.plan h.hwidth h.hpad
    hI (h.two hI hv hz) (sq_nonneg _) (prod1 b) h.prod2 ht ht' hl
    (zero_lt_one.trans_le h.cap1) (h.tensorCost hI) ho hn hb h.G0 h.hω.le h.hκ.le ?_)
      (h.remainderCost hI)
  intro i
  have hp := (hl.comp
    (pin_op (fun j => (ht' j).mean) h.cap1 i).realMap).mono (h.pinCost hI)
  have he := Channel.one (hf i).side (h.fits_raw (hf i)) hp (fun x hx => hu x hx i)
    (hw i) (zero_lt_one.trans_le (h.hl.trans h.ht)) h.hκ.le h.groupRaw
    (h.pairError hv (hf i) (hs i)) (mul_nonneg (zero_le_one.trans b.s.hm)
      (zero_le_one.trans h.hP)) h.hS (zero_le_one.trans h.cap1) h.degree.ge ho hn hb h.G0
    h.groupCost (le_trans (by unfold responseWidth; gcongr; exact (hf i).low) h.low)
    (by linarith only [h.high]) h.groupAllowance h.slope
  simpa only [← mulVec_mulVec,realMap_apply,values,kept] using he

def oldLow (μ : Law X) (T : I → Channel Z b.p) (u : X → ∀ i, (T i).Low → ℂ) :=
  cmean μ (fun x => ScaleTransfer.product (u x))

def oldHigh (μ : Law X) (T : I → Channel Z b.p) (w : X → ∀ i, (T i).H → ℂ) :=
  fun i => cmean μ (fun x => w x i)

lemma shifted_bound (hI : Fintype.card I ≤ b.m)
    (hv : (Fintype.card V:ℝ) ≤ b.h) (hz : (Fintype.card Z:ℝ) ≤ b.z)
    (hf : ∀ i, b.Fits (T i)) (hl : Op L b.witnessCap)
    (hu : ∀ x, 0 < μ x → ∀ i, (T i).tested (b.s.M*b.P) b.S b.cap (u x i))
    (hw : ∀ i, CBdd μ (fun x => w x i) 1)
    (hs : ∀ i, Recenter ν b.s.K finalRate b.variance (fun x => encode (u x i)))
    (ht : ∀ i, Recenter ν b.s.K finalRate b.variance (scaled b.cap (values T u w i)))
    (ho : b.a.Orthogonal μ z (b.s.K^(base/32)) b.ω)
    (hn : Shift μ ν (b.s.K^(base/32))) (hb : Bdd μ z 1)
    (hu' : Stable μ b.s.K (fun x => ScaleTransfer.product (u x)))
    (hw' : ∀ i, Stable μ b.s.K (fun x => w x i)) :
    ν.E (fun x => z x ⬝ᵥ L *ᵥ encode
      (Channel.delta T (oldLow μ T u) (oldHigh μ T w) (u x) (w x))) ≤ 3*δ := by
  have hu'' := fun x hx => hu x (hn.support hx)
  have hw'' := fun i => (hw i).shift hn
  have hf' (i : I) : Op (T i).matrix b.raw := (h.fits_raw (hf i)).grouped
  have hv' := fun i => (hw' i ν hn.change).trans (finalNoise_mean b.s)
  have hc' := (hu' ν hn.change).trans (finalNoise_mean b.s)
  have he := (delta_pair hf' hu'' hw'' (fun i => (hs i).spread)
    (fun i => (hw i).mean) hv' hc' h.cap1 (finalNoise_pos _).le (hb.shift hn) hl).trans
      ((h.driftCost hI).trans h.omegaBound)
  have hh := h.adjusted_bound hI hv hz hf hl hu'' hw'' hs ht ho hn (hb.shift hn)
  unfold oldLow oldHigh
  linarith only [(abs_le.mp he).2,(abs_le.mp hh).2]

lemma no_witness (hI : Fintype.card I ≤ b.m)
    (hv : (Fintype.card V:ℝ) ≤ b.h) (hz : (Fintype.card Z:ℝ) ≤ b.z)
    (hf : ∀ i, b.Fits (T i)) (hl : Op L b.witnessCap)
    (hu : ∀ x, 0 < μ x → ∀ i, (T i).tested (b.s.M*b.P) b.S b.cap (u x i))
    (hw : ∀ i, CBdd μ (fun x => w x i) 1)
    (ho : b.a.Orthogonal μ z (b.s.K^(base/32)) b.ω) (hb : Bdd μ z 1)
    (hu' : Stable μ b.s.K (fun x => ScaleTransfer.product (u x)))
    (hw' : ∀ i, Stable μ b.s.K (fun x => w x i)) :
    μ.E (fun x => z x ⬝ᵥ L *ᵥ encode
      (Channel.delta T (oldLow μ T u) (oldHigh μ T w) (u x) (w x))) ≤ 100*δ := by
  let f := fun x => L *ᵥ encode (Channel.delta T (oldLow μ T u) (oldHigh μ T w) (u x) (w x))
  have hm : cnorm (oldLow μ T u) ≤ 1 :=
    CBdd.mean (f := fun x => ScaleTransfer.product (u x)) (fun x hx => cproduct_unit
      (fun i => (hu x hx i).unit))
  have hmax : Bdd μ f R := by
    intro x hx
    apply le_trans _ (h.deltaRaw hI)
    apply hl.eval
    rw [encode_norm]
    exact delta_norm (fun i => (h.fits_raw (hf i)).grouped)
      (fun i => (hu x hx i).unit) (fun i => hw i x hx) (fun i => (hw i).mean) hm
  by_contra! hlow
  obtain ⟨ρ,hρ,hkeep⟩ := Shift.of_gap μ (fun x => z x ⬝ᵥ f x) (t := 4*δ)
    h.hδ h.R0 (hlow.le.trans' (by linarith only [h.hδ])) (fun x hx =>
      (le_abs_self _).trans ((hb.dot hmax x hx).trans (by linarith only [h.hδ])))
  have hi : (2*Fintype.card I:ℝ) ≤ 10*(b.m+1:ℝ) := by
    linarith only [(Nat.cast_le.mpr hI : (Fintype.card I:ℝ) ≤ b.m),Nat.cast_nonneg (α := ℝ) b.m]
  obtain ⟨ν,hν,hs,ht⟩ := Channel.fresh h.fresh hi h.rate
    (fun i => h.width_pair (hf i)) (h.width_value hz)
    (fun x hx => hu x (hρ.support hx)) (fun i => (hw i).shift hρ) (zero_lt_one.trans_le h.cap1)
  have hlo : 4*δ ≤ ν.E (fun x => z x ⬝ᵥ f x) :=
    ν.le_E_of_forall_le (fun x hx => hkeep x (hν.support hx))
  have hhi := h.shifted_bound hI hv hz hf hl hu hw hs ht ho (hρ.step hν h.cost) hb hu' hw'
  exact (show 3*δ < 4*δ by linarith only [h.hδ]).not_ge (hlo.trans hhi)

end ReplaceData.Checks
end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Bundle
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
namespace Channel
variable {X I Z : Type} [Fintype X] [Fintype I] [DecidableEq I] [Fintype Z] {p : ℕ}
  {P S B M R m K : ℝ} {μ : Law X}

def leg (T : Channel Z p) (a : Option (Fin p)) : Type :=
  Option.elim a T.J (fun _ => T.U)

instance legFin (T : Channel Z p) (a : Option (Fin p)) : Fintype (T.leg a) := by
  cases a <;> simp only [leg, Option.elim_none, Option.elim_some] <;> infer_instance

def slotsEquiv (T : Channel Z p) : (∀ a, T.leg a) ≃ T.Low :=
  Equiv.piOptionEquivProd.trans (Equiv.prodComm _ _)

abbrev Index (I : Type) (p : ℕ) := Σ _ : I, Option (Fin p)
abbrev Slot (T : I → Channel Z p) (a : Index I p) := (T a.1).leg a.2

def organize (T : I → Channel Z p) : (∀ a, Slot T a) ≃ (∀ i, (T i).Low) :=
  (Equiv.piCurry (fun i => (T i).leg)).trans (Equiv.piCongrRight (fun i => (T i).slotsEquiv))

def bundle (T : I → Channel Z p) : Matrix (∀ i, (T i).Low) (∀ a, Slot T a) ℝ :=
  push (organize T)

omit [Fintype Z] in
lemma bundle_op (T : I → Channel Z p) : Op (bundle T) 1 :=
  Op.push (organize T).injective

def groupedLow {𝕜 : Type} [CommMonoid 𝕜]
    (T : I → Channel Z p) (u : ∀ a, Slot T a → 𝕜) (i : I) (z : (T i).Low) :=
  (∏ j, u ⟨i,some j⟩ (z.1 j)) * u ⟨i,none⟩ z.2

omit [Fintype Z] [Fintype I] [DecidableEq I] in
lemma groupedLow_pure (T : I → Channel Z p) (u : ∀ a, Slot T a → ℂ) (i : I) :
    PurePair (groupedLow T u i) :=
  ⟨cword (fun j => u ⟨i,some j⟩),u ⟨i,none⟩,ProductWord.cword _,rfl⟩

omit [Fintype Z] [DecidableEq I] in
lemma groupedLow_product {𝕜 : Type} [CommMonoid 𝕜] (T : I → Channel Z p)
    (u : ∀ a, Slot T a → 𝕜) (z : ∀ i, (T i).Low) :
    product u ((organize T).symm z) = product (groupedLow T u) z := by
  rw [product,Fintype.prod_sigma,product]
  apply Fintype.prod_congr
  intro i
  rw [Fintype.prod_option,mul_comm]
  rfl

omit [Fintype Z] in
lemma bundle_apply (T : I → Channel Z p) (u : ∀ a, Slot T a → ℝ) :
    bundle T *ᵥ product u = product (groupedLow T u) := by
  funext z
  rw [bundle,push_apply]
  exact groupedLow_product _ _ _

omit [Fintype Z] in
lemma bundle_applyC (T : I → Channel Z p) (u : ∀ a, Slot T a → ℂ) :
    opC (bundle T) (product u) = product (groupedLow T u) := by
  funext z
  rw [bundle,opC_push]
  exact groupedLow_product _ _ _

def actualSlots (T : I → Channel Z p)
    (u : ∀ i, (T i).U → ℝ) (g : ∀ i, (T i).J → ℝ) :
    ∀ a, Slot T a → ℝ := fun
  | ⟨i,none⟩ => g i
  | ⟨i,some _⟩ => u i

omit [Fintype Z] [Fintype I] [DecidableEq I] in
lemma actualSlots_unit {T : I → Channel Z p}
    {u : ∀ i, (T i).U → ℝ} {g : ∀ i, (T i).J → ℝ}
    (hu : ∀ i, vnorm (u i) ≤ 1) (hg : ∀ i, vnorm (g i) ≤ 1) :
    ∀ a, vnorm (actualSlots T u g a) ≤ 1 := by
  rintro ⟨i,(_|_)⟩
  · exact hg i
  · exact hu i

omit [Fintype Z] [Fintype I] [DecidableEq I] in
lemma grouped_actual (T : I → Channel Z p)
    (u : ∀ i, (T i).U → ℝ) (g : ∀ i, (T i).J → ℝ) :
    groupedLow T (actualSlots T u g) = fun i => prodVec (power p (u i)) (g i) := rfl

end Channel
end LogRank.ScaleModel
end

-- LogRank.ScaleModel.BundleGauge
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
namespace Channel
variable {X I Z V U : Type} [Fintype X] [Fintype I] [DecidableEq I] [Fintype Z]
  [Fintype U] [Fintype V] {p : ℕ} {P S B M R m K : ℝ} {μ : Law X}
  {T : I → Channel Z p} {N : ∀ i, Gauge (T i).Low}

def lowGauge (T : I → Channel Z p) (N : ∀ i, Gauge (T i).Low) : Gauge (∀ a, Slot T a) :=
  gaugePull (gaugeTensor N) (bundle T)

omit [Fintype Z] in
lemma lowGauge_size (h : ∀ i, GaugeSize (N i) R m) (hr : 1 ≤ R) :
    GaugeSize (lowGauge T N) (R^Fintype.card I) ((m+1)^Fintype.card I) := by
  simpa only [lowGauge,mul_one] using
    gaugePull_size (gaugeTensor_size h hr) (bundle_op T)

lemma lowGauge_adm (h : ∀ i, TestsGroup (N i) (T i).coeff P S B M)
    {u : ∀ i, (T i).U → ℝ} {g : ∀ i, (T i).J → ℝ}
    (hu : ∀ i, vnorm (u i) ≤ 1) (hg : ∀ i, vnorm (g i) ≤ 1)
    (hc : ∀ i, Caps (T i).coeff (u i) P S)
    (hv : ∀ i, Op (slice (T i).matrix (prodVec (power p (u i)) (g i))) B) :
    (lowGauge T N).adm (product (actualSlots T u g)) := by
  apply gaugePull_adm (product_unit (actualSlots_unit hu hg))
  rw [bundle_apply,grouped_actual]
  exact gaugeTensor_adm (fun i => (h i).actual _ _ (hu i) (hg i) (hc i) (hv i))

lemma lowGauge_admC (h : ∀ i, TestsGroup (N i) (T i).coeff P S B M)
    {u : ∀ a, Slot T a → ℂ} (ha : (lowGauge T N).admC (product u)) :
    ∃ g : ∀ i, (T i).Low → ℂ, (∀ i, (T i).tested (M*P) S (M*B) (g i)) ∧
      opC (bundle T) (product u) = product g := by
  have ht := gaugePull_admC (bundle_op T) ha
  rw [bundle_applyC] at ht
  obtain ⟨c,hc,he⟩ := gaugeTensor_admC ht
  refine ⟨_,?_,(bundle_applyC _ _).trans he.symm⟩
  exact fun i => (h i).accepted _ (hc i).2 ((groupedLow_pure _ _ _).scale (hc i).1)

lemma lowGauge_choose (h : ∀ i, TestsGroup (N i) (T i).coeff P S B M)
    {t : X → ∀ a, Slot T a → ℂ}
    (ha : ∀ x, 0 < μ x → (lowGauge T N).admC (product (t x))) :
    ∃ g : X → ∀ i, (T i).Low → ℂ,
      (∀ x, 0 < μ x → ∀ i, (T i).tested (M*P) S (M*B) (g x i)) ∧
      ∀ x, opC (bundle T) (product (t x)) = product (g x) := by
  have hh (x : X) : ∃ v : ∀ i, (T i).Low → ℂ,
      (0 < μ x → ∀ i, (T i).tested (M*P) S (M*B) (v i)) ∧
      opC (bundle T) (product (t x)) = product v := by
    by_cases hx : 0 < μ x
    · obtain ⟨v,hv,he⟩ := lowGauge_admC h (ha x hx)
      exact ⟨v,fun _ => hv,he⟩
    · exact ⟨_,fun hx' => False.elim (hx hx'),bundle_applyC T _⟩
  choose g hg he using hh
  exact ⟨g,hg,he⟩

omit [Fintype Z] in
lemma bundle_stable {t : X → ∀ a, Slot T a → ℂ} {g : X → ∀ i, (T i).Low → ℂ}
    (h : Stable μ K (fun x => product (t x)))
    (he : ∀ x, opC (bundle T) (product (t x)) = product (g x)) :
    Stable μ K (fun x => product (g x)) := by
  intro ν hn
  have hh := (bundle_op T).lift.eval (h ν hn)
  rw [one_mul,Matrix.mulVec_sub,cmean_map,cmean_map] at hh
  simp only [← he,opC]
  exact hh

def flat (T : I → Channel Z p) :
    Matrix (I → Z) ((∀ i, (T i).H) × (∀ a, Slot T a)) ℝ :=
  joint T * ((1 : Mat (∀ i, (T i).H)) ⊗ₖ bundle T)

lemma flat_op (h : ∀ i, Op (T i).matrix R) : Op (flat T) (R^Fintype.card I) := by
  apply (joint_op h).on_right
  simpa only [one_mul] using (Op.one (∀ i, (T i).H)).kron (bundle_op T)

omit [Fintype Z] in
lemma flat_apply (T : I → Channel Z p)
    (w : ∀ i, (T i).H → ℝ) (u : ∀ i, (T i).U → ℝ) (g : ∀ i, (T i).J → ℝ) :
    flat T *ᵥ prodVec (product w) (product (actualSlots T u g)) =
      product (fun i => slice (T i).matrix (prodVec (power p (u i)) (g i)) *ᵥ w i) := by
  rw [flat,← mulVec_mulVec,kron_prodVec,one_mulVec,bundle_apply,grouped_actual,joint_apply]

omit [Fintype Z] in
lemma flat_applyC (T : I → Channel Z p)
    (w : (∀ i, (T i).H) → ℂ) (t : (∀ a, Slot T a) → ℂ) :
    opC (flat T) (productPair w t) = opC (joint T) (pair w (opC (bundle T) t)) := by
  change opC (flat T) (pair w t) = _
  rw [flat,opC_mul,opC_kron,opC_one]

end Channel
end LogRank.ScaleModel
end

-- LogRank.ScaleModel.BundleTest
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
namespace Channel
variable {X I Z V U : Type} [Fintype X] [Fintype I] [DecidableEq I] [Fintype Z]
  [Fintype U] [Fintype V] {p : ℕ} {T : I → Channel Z p}

def realValue (T : I → Channel Z p) (u : X → ∀ i, (T i).U → ℝ)
    (g : X → ∀ i, (T i).J → ℝ) (x : X) (w : ∀ i, (T i).H → ℝ) :=
  product fun i => slice (T i).matrix (prodVec (power p (u x i)) (g x i)) *ᵥ w i

def difference (μ : Law X) (L : Matrix (I → Z) (U × V) ℝ)
    (z : X → V → ℝ) (a : X → U → ℝ) (T : I → Channel Z p)
    (u : X → ∀ i, (T i).U → ℝ) (g : X → ∀ i, (T i).J → ℝ)
    (w : X → ∀ i, (T i).H → ℝ) :=
  (μ.E fun x => realValue T u g x (w x) ⬝ᵥ (slice L (a x) *ᵥ z x)) -
    ∑ i, μ.E fun x => μ.E fun y =>
      realValue T u g y (Function.update (w y) i (w x i)) ⬝ᵥ
        (slice L (a y) *ᵥ z x)

omit [Fintype Z] [Fintype U] [Fintype V] in
lemma mixed_update (w v : ∀ i, (T i).H → ℝ) (i : I) :
    mixedWord i w v = product (Function.update v i (w i)) := by
  apply congrArg product
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [hj]

lemma flat_discrepancy (μ : Law X) (L : Matrix (I → Z) (U × V) ℝ)
    (z : X → V → ℝ) (a : X → U → ℝ)
    (u : X → ∀ i, (T i).U → ℝ) (g : X → ∀ i, (T i).J → ℝ)
    (w : X → ∀ i, (T i).H → ℝ) :
    ScaleCuts.discrepancy μ (crossing L (flat T)) z a w
      (fun x => actualSlots T (u x) (g x)) = difference μ L z a T u g w := by
  have he : (fun i j : I => Classical.propDecidable (i=j)) =
      (inferInstance : DecidableEq I) := Subsingleton.elim _ _
  have he' : (fun i j : Index I p => Classical.propDecidable (i=j)) =
      (inferInstance : DecidableEq (Index I p)) := Subsingleton.elim _ _
  unfold ScaleCuts.discrepancy
  rw [he,he']
  simp only [mixed_update (T := T),crossing_apply,mv_dot (flat T)ᵀ,transpose_transpose,flat_apply,
    difference,realValue]

omit [Fintype Z] in
lemma opC_sum {H J : Type} [Fintype H]
    (A : Matrix Z H ℝ) (s : Finset J) (v : J → H → ℂ) :
    opC A (∑ j ∈ s, v j) = ∑ j ∈ s, opC A (v j) :=
  Matrix.mulVec_sum _ _ _

lemma flat_witness (μ : Law X) (L : Matrix (I → Z) (U × V) ℝ)
    (z : X → V → ℝ) (a : U → ℝ)
    (w : X → ∀ i, (T i).H → ℂ)
    {t : X → ∀ a, Slot T a → ℂ} {u : X → ∀ i, (T i).Low → ℂ}
    (he : ∀ x, opC (bundle T) (product (t x)) = product (u x)) :
    witness μ (crossing L (flat T)) z a w t =
      cE μ (fun x => lift (z x) ⬝ᵥ opC (slice L a)ᵀ
        (delta T (cmean μ (fun x => product (u x))) (fun i => cmean μ (fun x => w x i))
          (u x) (w x))) := by
  have eqI : (fun i j : I => Classical.propDecidable (i=j)) =
      (inferInstance : DecidableEq I) := Subsingleton.elim _ _
  have eqJ : (fun i j : Index I p => Classical.propDecidable (i=j)) =
      (inferInstance : DecidableEq (Index I p)) := Subsingleton.elim _ _
  have hm : opC (bundle T) (cmean μ (fun x => product (t x))) =
      cmean μ (fun x => product (u x)) := by
    simp only [← he,opC,cmean_map]
  unfold witness
  rw [eqI,eqJ]
  simp only [cE]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  rw [show (fun y => ((crossing L (flat T) *ᵥ prodVec (z x) a) y : ℂ)) =
    lift (crossing L (flat T) *ᵥ prodVec (z x) a) from rfl,crossing_dotC,← delta_eq]
  simp only [opC_sub,opC_sum,flat_applyC,he,hm]

end Channel
end LogRank.ScaleModel
end

-- LogRank.ScaleModel.ChannelGauge
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts Channel
namespace ReplaceData
def gaugeCount (b : ReplaceData) := (2^b.p+1)*exp (b.s.K^b.s.a)

namespace Checks
variable {b : ReplaceData} {G R τ δ κ ε : ℝ} (h : b.Checks G R τ δ κ ε)
  {I Z V U : Type} [Fintype I] [DecidableEq I] [Fintype Z] [Fintype V] [Fintype U]
  {T : I → Channel Z b.p}

include h
lemma bigY : 4 ≤ b.largeBase G := (by norm_num : (4:ℝ) ≤ 100).trans (h.bigG.trans h.GY)

lemma YR : b.largeBase G ≤ R :=
  h.Y_le_R (PowerLimit.self (h.twoG.trans h.GY)) (by omega)

lemma coverY : b.s.CoverSize (b.largeBase G) := by
  have hr := h.bigY
  have hd := b.s.hd
  have ha := b.s.ha0
  have ht : 0 ≤ log (2*b.largeBase G) := log_nonneg (by linarith)
  unfold Stage.CoverSize
  refine le_trans ?_ (show (2+b.s.D+1/b.s.a+log (2*R))^b.s.L ≤ log b.s.K from h.cover)
  gcongr
  exact h.YR

lemma gauge {T : Channel Z b.p} (hf : b.Fits T) (hz : (Fintype.card Z:ℝ) ≤ b.z) :
    ∃ N : Gauge T.Low, GaugeSize N (b.largeBase G) b.gaugeCount ∧
      TestsGroup N T.coeff b.P b.S b.B₁ b.s.M := by
  have hU := h.width_d hf.low
  have hH := h.width_h hf.high
  have hJ := h.width_e hf.last
  have hZ := h.width_z hz
  exact group_gauge b.s.cover b.s.hk b.s.hd h.bigY b.s.ha0 b.s.ha h.coverY
    (h.width_le (hU.wordCard b.p) (by omega))
    (fun i hi => h.width_le ((hU.wordCard i).mul (hH.prodCard hJ)) (by omega))
    (fun i hi => h.width_le ((hU.wordCard i).mul hZ) (by omega))
    (h.width_le (h.width_low hf) (by omega)) (h.width_le hH (by omega))
    (h.hm.trans h.hp) h.hP h.hS h.B1 (hf.raw.mono
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (zero_le_one.trans h.hP) h.G1)
        (pow_nonneg (zero_le_one.trans h.hS) _)))

lemma highGauge (hI : Fintype.card I ≤ b.m) (hf : ∀ i, b.Fits (T i))
    (hz : (Fintype.card Z:ℝ) ≤ b.z) :
    ∃ N : ∀ i, Gauge (T i).Low,
      (lowGauge T N).cost R (b.s.K^(10*gaugeRate b.s.α)) ∧
        ∀ i, TestsGroup (N i) (T i).coeff b.P b.S b.B₁ b.s.M := by
  choose N hn hh using fun i => h.gauge (hf i) hz
  have ht := lowGauge_size hn (by linarith only [h.bigY])
  have hr : (b.largeBase G)^Fintype.card I ≤ R :=
    h.Y_le_R ((PowerLimit.self (h.twoG.trans h.GY)).pow _) (by omega)
  have hg : 1 ≤ b.gaugeCount+1 := by unfold gaugeCount; exact le_add_of_nonneg_left (by positivity)
  have hm := pow_le_pow_right₀ hg hI
  exact ⟨N,(ht.mono hr hm).cost h.list,hh⟩

lemma inputGauge (hI : Fintype.card I ≤ b.m)
    (hu : (Fintype.card U:ℝ) ≤ b.s.K^b.s.D)
    (hv : (Fintype.card V:ℝ) ≤ b.h) (hz : (Fintype.card Z:ℝ) ≤ b.z)
    {A : Matrix (I → Z) (U × V) ℝ} (ha : Op A R) :
    ∃ N : Gauge U, N.cost R (b.s.K^(10*gaugeRate b.s.α)) ∧
      TestsPencil N A b.inputCap b.s.M := by
  obtain ⟨N,hn,ht⟩ := pencil_gauge b.s.cover b.s.hk b.s.hd h.R4 b.s.ha0 b.s.ha h.cover
    hu (h.width_le (h.width_h hv) (by omega))
    (h.width_le ((h.width_z hz).functionCard (I := I)) (by omega)) ha h.input1
  have hg : 1 ≤ b.gaugeCount+1 := by unfold gaugeCount; exact le_add_of_nonneg_left (by positivity)
  have hh : exp (b.s.K^b.s.a) ≤ b.gaugeCount :=
    le_mul_of_one_le_left (exp_pos _).le (le_add_of_nonneg_left (by positivity))
  have hm := hh.trans ((le_add_of_nonneg_right zero_le_one).trans
    (le_self_pow₀ hg (by have := h.hm; omega : b.m ≠ 0)))
  exact ⟨N,(hn.mono le_rfl hm).cost h.list,ht⟩

omit h [DecidableEq I] in
lemma slotCount (hI : Fintype.card I ≤ b.m) :
    (Fintype.card (Index I b.p):ℝ) ≤ b.Q := by
  simp only [Index,Fintype.card_sigma,Fintype.card_option,Fintype.card_fin,sum_const,
    card_univ,smul_eq_mul]
  exact_mod_cast (show Fintype.card I*(b.p+1) ≤ b.Q from by
    have h1 := Nat.mul_le_mul (by omega : Fintype.card I ≤ b.m+b.p+2)
      (by omega : b.p+1 ≤ b.m+b.p+2)
    have h2 := Nat.pow_le_pow_right (by omega : 0 < b.m+b.p+2) (by decide : 2 ≤ 3)
    rw [sq] at h2
    unfold Q
    omega)

lemma cutSize {i j : ℝ} (hi : i ≤ b.Q) (hj : j ≤ b.Q) (hi' : 0 ≤ i) (hj' : 0 ≤ j) :
    b.s.CutSize R τ i j := by
  have hh := h.cut
  refine ⟨b.s.hk,b.s.hd,h.R4,b.s.hξ,b.s.hξ',hh.ht,hh.ht',le_trans ?_ hh.large⟩
  have hl : 0 ≤ log (2*R/τ) := log_nonneg
    ((one_le_div h.hτ).mpr (by linarith only [h.R4,hh.ht']))
  have hd := b.s.hd
  have hξ := b.s.hξ
  gcongr

lemma precision_le {i j : ℝ} (hi : i ≤ b.Q) (hj : j ≤ b.Q) :
    100*δ ≤ precision b.s.C b.s.D R b.s.ξ τ i j := by
  have hr := h.R0
  have ht := h.hτ
  have hC := b.s.hc
  have hξ := b.s.hξ
  refine h.prec.trans ?_
  unfold precision
  simp only [neg_mul]
  gcongr

end Checks
end ReplaceData
end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Difference
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts Channel
namespace ReplaceData.Checks
variable {b : ReplaceData} {G R τ δ κ ε : ℝ} (h : b.Checks G R τ δ κ ε)
  {X I Z V U : Type} [Fintype X] [Fintype I] [DecidableEq I]
  [Fintype Z] [Fintype V] [Fintype U]
  {T : I → Channel Z b.p} {μ : Law X}
  {z : X → V → ℝ} {L : Matrix (I → Z) (U × V) ℝ} {a : X → U → ℝ}
  {u : X → ∀ i, (T i).U → ℝ} {g : X → ∀ i, (T i).J → ℝ}
  {w : X → ∀ i, (T i).H → ℝ}

include h

lemma difference_bound
    (hI : Fintype.card I ≤ b.m) (hf : ∀ i, b.Fits (T i))
    (hd : (Fintype.card U:ℝ) ≤ b.s.K^b.s.D)
    (hv : (Fintype.card V:ℝ) ≤ b.h) (hz : (Fintype.card Z:ℝ) ≤ b.z)
    (hl : Op L (b.largeBase G ^ 2))
    (ha : Bdd μ a 1) (hb : Bdd μ z 1)
    (hu : ∀ x, 0 < μ x → ∀ i, vnorm (u x i) ≤ 1)
    (hg : ∀ x, 0 < μ x → ∀ i, vnorm (g x i) ≤ 1)
    (hw : ∀ x, 0 < μ x → ∀ i, vnorm (w x i) ≤ 1)
    (hc : ∀ x, 0 < μ x → ∀ i, Caps (T i).coeff (u x i) b.P b.S)
    (hq : ∀ x, 0 < μ x → ∀ i, Op (slice (T i).matrix
      (prodVec (power b.p (u x i)) (g x i))) b.B₁)
    (hi : ∀ x, 0 < μ x → Op (slice L (a x)) b.inputCap)
    (ho : b.a.Orthogonal μ z (b.s.K^(base/2)+b.s.K^(base/32)) b.ω)
    (hr : Regular μ b.s.K b.s.α z a w (fun x => actualSlots T (u x) (g x))) :
    |difference μ L z a T u g w| ≤ τ := by
  have hy := PowerLimit.self (h.twoG.trans h.GY)
  obtain ⟨N,hn,ht⟩ := h.inputGauge hI hd hv hz
    (hl.mono (h.Y_le_R (hy.pow 2) (by omega)))
  obtain ⟨Q,hq',ht'⟩ := h.highGauge hI hf hz
  have hj := flat_op (T := T) (fun i => (h.fits_raw (hf i)).grouped)
  have hcross := (hl.crossing hj).mono
    (h.Y_le_R ((h.rawY.pow _).mul (hy.pow 2)) (by omega))
  have hcard : (Fintype.card I:ℝ) ≤ b.Q :=
    Nat.cast_le.mpr (le_trans (by omega) (bigQ b))
  have hsize := h.cutSize (slotCount hI) hcard (by positivity) (by positivity)
  have hdim : (Fintype.card ((∀ i, (T i).H) × (∀ j, Slot T j)):ℝ) ≤ b.s.K^b.s.D := by
    rw [Fintype.card_prod,Fintype.card_congr (organize T),← Fintype.card_prod]
    exact h.width_channels hI hf
  by_contra! hbad
  rw [← flat_discrepancy] at hbad
  obtain ⟨ν,a',w',t',hν,ha',hg',hw',hs',hwin⟩ := extract_eq
    (W := fun i => (T i).H) (S := Slot T)
    b.s.extract hsize (h.width_le (h.width_h hv) (by omega)) hd hdim μ _ N _ z a w
    (fun x => actualSlots T (u x) (g x)) hcross hn hq'
    (fun x hx => ⟨hb x hx,ht.actual _ (ha x hx) (hi x hx),hw x hx,
      actualSlots_unit (hu x hx) (hg x hx),
      lowGauge_adm ht' (hu x hx) (hg x hx) (hc x hx) (hq x hx)⟩) hr hbad.le
  obtain ⟨s,hs,he⟩ := lowGauge_choose (T := T) (t := t') ht'
    (fun x hx => (hg' x hx).2.2)
  rw [flat_witness ν L z a' w' he] at hwin
  obtain ⟨M,hm,hm'⟩ := real_phase (ht.real ha').transpose.lift ν z
    (fun x => Channel.delta T (cmean ν (fun y => ScaleTransfer.product (s y)))
      (fun i => cmean ν (fun y => w' y i)) (s x) (w' x))
  unfold opC at hwin
  rw [hm'] at hwin
  have hno := h.no_witness hI hv hz hf hm hs (fun i x hx => (hg' x hx).1 i)
    (ho.shift hν le_rfl) (hb.shift hν) (bundle_stable hs' he) hw'
  exact (h.precision_le (slotCount hI) hcard).not_gt (hwin.trans_le hno)

end ReplaceData.Checks
end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Readable
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer
variable {I X U V H Z : Type} [Fintype I] [DecidableEq I] [Fintype X]
  [Fintype U] [Fintype V] [Fintype H] [Fintype Z] {T : I → Type} [∀ i, Fintype (T i)]
  {μ ν : Law X} {Y c : ℝ} {a b d e n : ℕ} {g : X → U → ℝ}

def Readable (μ : Law X) (g : X → U → ℝ) (Y : ℝ) (a b : ℕ) (v : X → V → ℝ) : Prop :=
  ∃ A : Matrix V (Word U a) ℝ, Op A (Y^b) ∧ ∀ x, 0 < μ x → A *ᵥ power a (g x) = v x

def sequencePower (I : Type) [Fintype I] (U : Type) (a : ℕ) :
    Word U (Fintype.card I*a) ≃ (I → Word U a) :=
  let e := (Fintype.equivFinOfCardEq (by simp : Fintype.card (I × Fin a) = Fintype.card I*a))
  (e.symm.arrowCongr (Equiv.refl U)).trans (Equiv.curry _ _ _)

lemma sequencePower_apply (I : Type) [Fintype I] [DecidableEq I] (a : ℕ) (u : U → ℝ) :
    push (sequencePower I U a) *ᵥ power (Fintype.card I*a) u =
      ScaleTransfer.product (fun _ : I => power a u) := by
  funext y
  rw [push_apply,power_apply]
  let e := Fintype.equivFinOfCardEq (by simp : Fintype.card (I × Fin a) = Fintype.card I*a)
  have h := Equiv.prod_comp e.symm (fun q : I × Fin a => u (y q.1 q.2))
  rw [Fintype.prod_prod_type] at h
  exact h

namespace Readable
variable {v w : X → V → ℝ} {h : X → H → ℝ}

lemma congr (hv : Readable μ g Y a b v) (he : ∀ x, 0 < μ x → v x = w x) :
    Readable μ g Y a b w := by
  obtain ⟨A,hA,h⟩ := hv
  exact ⟨A,hA,fun x hx => (h x hx).trans (he x hx)⟩

lemma shift (hv : Readable μ g Y a b v) (hn : Shift μ ν c) :
    Readable ν g Y a b v := by
  obtain ⟨A,hA,h⟩ := hv
  exact ⟨A,hA,fun x hx => h x (hn.support hx)⟩

lemma mono (hv : Readable μ g Y a b v) (hY : 1 ≤ Y) (hn : b ≤ n) :
    Readable μ g Y a n v := by
  obtain ⟨A,hA,h⟩ := hv
  exact ⟨A,hA.mono (pow_le_pow_right₀ hY hn),h⟩

lemma output (hv : Readable μ g Y a b v) {A : Matrix Z V ℝ} (ha : Op A (Y^d)) :
    Readable μ g Y a (b+d) (fun x => A *ᵥ v x) := by
  obtain ⟨B,hB,h⟩ := hv
  exact ⟨A*B,(ha.comp hB).mono (by rw [pow_add,mul_comm]),
    fun x hx => by rw [← mulVec_mulVec,h x hx]⟩

lemma contract (hv : Readable μ g Y a b v) {A : Matrix Z V ℝ} (ha : Op A 1) :
    Readable μ g Y a b (fun x => A *ᵥ v x) := hv.output (d := 0) (by simpa using ha)

lemma scale (hv : Readable μ g Y a b v) {c : ℝ} (hc : |c| ≤ 1) :
    Readable μ g Y a b (fun x => c • v x) := by
  obtain ⟨A,hA,h⟩ := hv
  exact ⟨c • A,(hA.smul c).mono (mul_le_of_le_one_left hA.nn hc),
    fun x hx => by rw [smul_mulVec,h x hx]⟩

lemma direct {A : Matrix V U ℝ} (ha : Op A Y) (hg : ∀ x, 0 < μ x → A *ᵥ g x = v x) :
    Readable μ g Y 1 1 v := by
  let e := Equiv.funUnique (Fin 1) U
  refine ⟨A*push e,by simpa only [pow_one] using ha.on_right (Op.push e.injective),?_⟩
  intro x hx
  rw [← mulVec_mulVec,← hg x hx]
  congr 1
  funext z
  rw [push_apply,power_apply,Fintype.prod_unique]
  rfl

lemma power (hv : Readable μ g Y a b v) (p : ℕ) :
    Readable μ g Y (p*a) (p*b) (fun x => ScaleModel.power p (v x)) := by
  obtain ⟨A,hA,h⟩ := hv
  have he : Fintype.card (Fin p)*a = p*a := by simp
  rw [← he]
  refine ⟨tensorMap (fun _ : Fin p => A) * push (sequencePower (Fin p) U a),
    ((hA.tensorPow p).on_right (Op.push (sequencePower _ _ _).injective)).mono
      (by rw [mul_comm,pow_mul]),?_⟩
  intro x hx
  rw [← mulVec_mulVec,sequencePower_apply,tensorMap_apply]
  simp only [h x hx]
  rfl

lemma product {f : ∀ i, X → T i → ℝ} (hv : ∀ i, Readable μ g Y a b (f i)) :
    Readable μ g Y (Fintype.card I*a) (Fintype.card I*b)
      (fun x => ScaleTransfer.product (fun i => f i x)) := by
  unfold Readable at hv
  choose A hA h using hv
  have hb := Op.product (a := fun _ => Y^b) hA
  rw [prod_const,card_univ,← pow_mul,mul_comm b] at hb
  refine ⟨tensorMap A * push (sequencePower I U a),
    hb.on_right (Op.push (sequencePower _ _ _).injective),?_⟩
  intro x hx
  rw [← mulVec_mulVec,sequencePower_apply,tensorMap_apply]
  simp only [h _ x hx]

lemma pair (hv : Readable μ g Y a b v) (hh : Readable μ g Y d e h) :
    Readable μ g Y (a+d) (b+e) (fun x => prodVec (v x) (h x)) := by
  obtain ⟨A,hA,hv'⟩ := hv
  obtain ⟨B,hB,hh'⟩ := hh
  let f := (appendEquiv U a d).symm
  have he (x : X) : push f *ᵥ ScaleModel.power (a+d) (g x) =
      prodVec (ScaleModel.power a (g x)) (ScaleModel.power d (g x)) := by
    funext z
    rw [push_apply,power_apply,prodVec,power_apply,power_apply]
    change (∏ i, g x (appendEquiv U a d z i)) = _
    rw [appendEquiv_apply,Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right]
  refine ⟨(A ⊗ₖ B)*push f,
    ((hA.kron hB).on_right (Op.push f.injective)).mono (by rw [pow_add]),?_⟩
  exact fun x hx => by rw [← mulVec_mulVec,he,kron_prodVec,hv' x hx,hh' x hx]

end Readable
end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Observable
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer
variable {X U V H : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype H]
  {μ ν : Law X} {Y K R r s c : ℝ} {a b n : ℕ}
  {g : X → U → ℝ} {v : X → V → ℝ} {w : X → H → ℝ}

def scalarOne (X : Type) : X → Unit → ℝ := fun _ _ => 1

lemma scalarOne_unit (μ : Law X) : Bdd μ (scalarOne X) 1 :=
  fun x _ => by simp [scalarOne,vnorm,dotProduct]

lemma Readable.pad (hv : Readable μ g Y a b v) (hY : 1 ≤ Y)
    (ho : Readable μ g Y 1 1 (scalarOne X)) (ha : a ≤ n) :
    Readable μ g Y n (b+n) v := by
  let f := fun i : V => (i,fun _ : Fin (n-a) => ())
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have ht := (hv.pair (ho.power (n-a))).contract (Op.push hf).transpose
  simp only [mul_one,Nat.add_sub_of_le ha] at ht
  refine (ht.mono hY (Nat.add_le_add_left (Nat.sub_le _ _) _)).congr ?_
  intro x _
  funext i
  rw [push_tr_apply]
  simp [f,prodVec,power_apply,scalarOne]

def Observable (μ : Law X) (g : X → U → ℝ) (R : ℝ) (v : X → V → ℝ) : Prop :=
  ∃ A : Matrix V U ℝ, Op A R ∧ ∀ x, 0 < μ x → A *ᵥ g x = v x

lemma scaled_tails {f y : X → ℝ} (h : Tails μ K r y) (hR : 0 < R)
    (hr : R^2*K^s ≤ K^r) (he : ∀ x, 0 < μ x → f x = R*y x) : Tails μ K s f := by
  intro t ht
  have hm := μ.E_congr he
  rw [Law.E_mul_left] at hm
  refine (Stretched.prob_mono_on μ ?_).trans ((h (t/R) (div_pos ht hR)).trans ?_)
  · intro x hx hh
    rw [hm,he x hx,← mul_sub,abs_mul,abs_of_pos hR] at hh
    rwa [div_lt_iff₀ hR,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff,div_pow,← mul_div_assoc,le_div_iff₀
    (by positivity : 0 < R^2)]
  calc
    _ = R^2*K^s*t^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hr (sq_nonneg _)

lemma Observable.dot (hv : Observable μ g R v) (hw : Observable μ g R w)
    {A : Matrix V H ℝ} (ha : Op A 1) :
    ∃ B : Mat U, Op B (R*R) ∧ ∀ x, 0 < μ x →
      v x ⬝ᵥ A *ᵥ w x = g x ⬝ᵥ B *ᵥ g x := by
  obtain ⟨C,hc,hv'⟩ := hv
  obtain ⟨D,hd,hw'⟩ := hw
  refine ⟨_,hc.transpose.comp (ha.on_left hd),?_⟩
  exact fun x hx => by rw [← mulVec_mulVec,← mulVec_mulVec,mv_dot Cᵀ,transpose_transpose,
    hv' x hx,hw' x hx]

lemma Observable.mixed (hv : Observable μ g R v) (hw : Observable μ g R w)
    (hg : Scalar μ K r g) (hR : 0 < R) (hr : R^4*K^s ≤ K^r) :
    Mixed μ K s v w := by
  intro A ha
  obtain ⟨B,hb,he⟩ := hv.dot hw (Op.of_small ha)
  have hi := (hb.scale (by positivity : 0 ≤ (R*R)⁻¹)).mono
    (le_of_eq (inv_mul_cancel₀ (by positivity : R*R ≠ 0)))
  apply scaled_tails (hg _ hi.small) (mul_pos hR hR) (by rwa [show (R*R)^2 = R^4 by ring])
  intro x hx
  rw [he x hx]
  change _ = R*R * (g x ⬝ᵥ (((R*R)⁻¹ • B) *ᵥ g x))
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,mul_inv_cancel_left₀ (by positivity)]

lemma Observable.stable (hv : Observable μ g R v) (hw : Observable μ g R w)
    (hg : Scalar μ K r g) (hb : Bdd μ g 1)
    (hK : 2 ≤ K) (hc : 0 < c) (hc' : c ≤ r) (hs : 192/c ≤ log K)
    (hn : Shift μ ν (K^(r-c))) {A : Matrix V H ℝ} (ha : Op A 1) (hR : 0 < R) :
    |ν.E (fun x => v x ⬝ᵥ (A *ᵥ w x)) - μ.E (fun x => v x ⬝ᵥ (A *ᵥ w x))| ≤
      R*R * (2*K^(-c/3)) := by
  obtain ⟨B,hB,he⟩ := hv.dot hw ha
  rw [ν.E_congr (fun x hx => he x (hn.support hx)),μ.E_congr he]
  exact mixed_stable hg hb hb hK hc hc' hs hn hB (mul_pos hR hR)

end LogRank.ScaleModel
end

-- LogRank.TangentSeed.Coords
noncomputable section
namespace LogRank.TangentSeed
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets ScaleAlgebra TangentAlgebra
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleTransfer
variable {U V W J X : Type}

def coords (B : Matrix U V ℝ) (i : U × V) := B i.1 i.2

lemma as_coords (B : Matrix U V ℝ) : asMat (coords B) = B := rfl

lemma coords_as (v : U × V → ℝ) : coords (asMat v) = v := rfl

lemma coords_scale (r : ℝ) (B : Matrix U V ℝ) : coords (r • B) = r • coords B := rfl

lemma coords_sub (B C : Matrix U V ℝ) : coords (B-C) = coords B - coords C := rfl

variable [Fintype U] [Fintype V] [Fintype W] [Fintype J] [Fintype X]

lemma coords_dot (B C : Matrix U V ℝ) : coords B ⬝ᵥ coords C = ip B C := by
  rw [ip_sum,dotProduct,Fintype.sum_prod_type]
  rfl

lemma coords_norm (B : Matrix U V ℝ) : vnorm (coords B) = fnorm B := by
  rw [vnorm,coords_dot,ip_self,fnorm]

omit [Fintype U] [Fintype V] in
lemma coords_center (μ : Law X) (Y : X → Matrix U V ℝ) (x : X) :
    coords (center μ Y x) = coords (Y x) - mean μ (fun i => coords (Y i)) := by
  funext i
  simp only [coords,center,matMean_apply,Matrix.sub_apply,Pi.sub_apply,
    mean,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Law.E]

omit [Fintype J] [Fintype W] in
lemma coords_mul (A : Matrix J U ℝ) (B : Matrix W V ℝ) (Y : Matrix U V ℝ) :
    (A ⊗ₖ B) *ᵥ coords Y = coords (A * Y * Bᵀ) := by
  exact congrArg coords (asMat_mul A B (coords Y))

omit [Fintype W] in
lemma coords_right [DecidableEq U] (Y : Matrix U V ℝ) (B : Matrix V W ℝ) :
    ((1 : Mat U) ⊗ₖ Bᵀ) *ᵥ coords Y = coords (Y * B) := by
  rw [coords_mul,transpose_transpose,Matrix.one_mul]

lemma observe_right {Y : X → Matrix U V ℝ} {g : X → J → ℝ} {μ : Law X} {a b : ℝ}
    (h : Observable μ g a (fun x => coords (Y x))) {B : Matrix V W ℝ} (hb : Op B b) :
    Observable μ g (b*a) (fun x => coords (Y x * B)) := by
  obtain ⟨A,ha,he⟩ := h
  have ht : Op ((1 : Mat U) ⊗ₖ Bᵀ) b := by simpa using (Op.one U).kron hb.transpose
  refine ⟨_,ht.comp ha,fun x hx => ?_⟩
  rw [← mulVec_mulVec,he x hx,coords_right]

theorem stable_of_scalar {Y : X → Matrix U V ℝ} {g : X → J → ℝ}
    {μ ν : Law X} {a K r c ε : ℝ}
    (h : Observable μ g a (fun x => coords (Y x))) (ha : 0 < a)
    (hg : Scalar μ K r g) (hb : Bdd μ g 1)
    (hK : 2 ≤ K) (hc : 0 < c) (hc' : c ≤ r) (hs : 192/c ≤ log K)
    (hn : Shift μ ν (K^(r-c))) (he : a*a * (2*K^(-c/3)) ≤ ε^2) :
    Stable μ ν Y ε := by
  intro B hB
  have hi := observe_right h (Op.of_small hB)
  rw [one_mul] at hi
  have hu := (hi.stable hi hg hb hK hc hc' hs hn (Op.one (U × V)) ha).trans he
  simp only [Matrix.one_mulVec,coords_dot,ip_self,← fnorm_sq] at hu
  linarith only [(abs_le.mp hu).2]

end LogRank.TangentSeed
end

-- LogRank.TangentFock.Mix
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

open TangentAlgebra TangentSeed
open TangentResidual (multiplication_op productBound_pos)

theorem product_op (W : Type) [Fintype W] (n : ℕ) :
    Op (product W n n) (productBound n) := by
  have h := (Op.of_small (basis_small W (n+n)).transpose).on_left
    ((multiplication_op W n).on_right (Op.of_small (small_kron (basis_small W n) (basis_small W n))))
  rwa [intertwine,← Matrix.mul_assoc,basis_gram,Matrix.one_mul] at h

def sqCoeffs (X : Matrix (Mono W n) V ℝ) : Matrix (Mono W (n+n)) (V × V) ℝ :=
  product W n n * (X ⊗ₖ X)

omit [Fintype V] in
lemma square_basis (X : Matrix (Mono W n) V ℝ) :
    square (basis W n * X) = basis W (n+n) * sqCoeffs X := by
  rw [square,mul_kronecker_mul,← Matrix.mul_assoc,intertwine,Matrix.mul_assoc,sqCoeffs]

def bad (P : Mat (V × V)) (X : Matrix (Mono W n) V ℝ) := sqCoeffs X * P

def regroup (W V : Type) [Fintype W] (n : ℕ) :
    ((Mono W n × V) × (Mono W n × V)) ≃ ((Mono W n × Mono W n) × (V × V)) :=
  ⟨fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2)),fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2)),
    fun _ => rfl,fun _ => rfl⟩

def mix (W : Type) [Fintype W] (n : ℕ) (P : Mat (V × V)) :
    Matrix (Mono W (n+n) × (V × V)) ((Mono W n × V) × (Mono W n × V)) ℝ :=
  (product W n n ⊗ₖ Pᵀ) * push (regroup W V n)

theorem mix_op (W : Type) [Fintype W] (n : ℕ) {P : Mat (V × V)} (hp : Small P) :
    Op (mix W n P) (productBound n) := by
  simpa only [mix,mul_one] using ((product_op W n).kron (Op.of_small hp.transpose)).on_right
    (Op.push (regroup W V n).injective)

lemma mix_entry (P : Mat (V × V)) (x y : Mono W n) (v w : V)
    (z : Mono W (n+n)) (i : V × V) :
    mix W n P (z,i) ((x,v),(y,w)) = product W n n z (x,y) * P (v,w) i := by
  rw [mix,mul_push_apply]
  rfl

theorem mix_apply (P : Mat (V × V)) (X Y : Matrix (Mono W n) V ℝ) :
    mix W n P *ᵥ prodVec (coords X) (coords Y) = coords (product W n n * (X ⊗ₖ Y) * P) := by
  have he : push (regroup W V n) *ᵥ prodVec (coords X) (coords Y) = coords (X ⊗ₖ Y) := by
    funext i
    rw [push_apply]
    rfl
  rw [mix,← mulVec_mulVec,he,coords_mul,transpose_transpose]

end LogRank.TangentFock
end

-- LogRank.TangentFock.Step
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

variable {X : Matrix (Mono W n) V ℝ} {R : Matrix (U × Mono W n) V ℝ} {s : ℝ}

def step (s : ℝ) (X : Matrix (Mono W n) V ℝ) (R : Matrix (U × Mono W n) V ℝ) :=
  old W U n * X + √s • (put W U n * R)

def firstOrder (P : Mat (V × V)) (X : Matrix (Mono W n) V ℝ)
    (R : Matrix (U × Mono W n) V ℝ) :=
  bundle fun u => product W n n * (face R u ⊗ₖ X) * P + product W n n * (X ⊗ₖ face R u) * P

omit [Fintype V] in
theorem step_pull (s : ℝ) (X : Matrix (Mono W n) V ℝ) (R : Matrix (U × Mono W n) V ℝ) :
    (old W U n)ᵀ * step s X R = X := by
  rw [step,Matrix.mul_add,Matrix.mul_smul,← Matrix.mul_assoc,old_gram,← Matrix.mul_assoc,
    old_put,Matrix.one_mul,Matrix.zero_mul,smul_zero,add_zero]

omit [Fintype V] in
theorem step_gram (hs : 0 ≤ s) (X : Matrix (Mono W n) V ℝ) (hr : Short R) :
    (step s X R)ᵀ * step s X R = Xᵀ * X + s • (Rᵀ * R) := by
  have he : (put W U n)ᵀ * old W U n = 0 := by
    simpa only [transpose_mul,transpose_transpose,transpose_zero] using
      congrArg Matrix.transpose (old_put W U n)
  have hu : (put W U n)ᵀ * step s X R = √s • R := by
    rw [step,Matrix.mul_add,Matrix.mul_smul,← Matrix.mul_assoc,he,← Matrix.mul_assoc,hr.gram]
    simp
  conv_lhs => lhs; arg 1; unfold step
  rw [transpose_add,transpose_smul,transpose_mul,transpose_mul,Matrix.add_mul,
    Matrix.smul_mul,Matrix.mul_assoc,step_pull,Matrix.mul_assoc,hu,Matrix.mul_smul,
    smul_smul,mul_self_sqrt hs]

omit [Fintype V] in
lemma step_bottom (s : ℝ) (X : Matrix (Mono W n) V ℝ) (R : Matrix (U × Mono W n) V ℝ) :
    grade 0 (step s X R) = old W U n * grade 0 X := by
  rw [step,grade,slice_add,slice_smul,← grade,← grade,grade_old,grade_put_zero,smul_zero,add_zero]

omit [Fintype V] in
lemma step_succ (s : ℝ) (X : Matrix (Mono W n) V ℝ) (R : Matrix (U × Mono W n) V ℝ) (j : ℕ) :
    grade (j+1) (step s X R) = step s (grade (j+1) X) (part j R) := by
  rw [step,grade,slice_add,slice_smul,← grade,← grade,grade_old,grade_put,step]

lemma bad_old (P : Mat (V × V)) (U : Type) [Fintype U] (X : Matrix (Mono W n) V ℝ) :
    bad P (old W U n * X) = old W U (n+n) * bad P X := by
  rw [bad,sqCoeffs,mul_kronecker_mul,← Matrix.mul_assoc,product_old,
    Matrix.mul_assoc,Matrix.mul_assoc,bad,sqCoeffs,Matrix.mul_assoc]

lemma fresh_bad (P : Mat (V × V)) (R : Matrix (U × Mono W n) V ℝ) :
    (old W U (n+n))ᵀ * bad P (put W U n * R) = 0 := by
  rw [bad,sqCoeffs,mul_kronecker_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
    product_both,Matrix.zero_mul,Matrix.zero_mul]

theorem bad_step (P : Mat (V × V)) (hs : 0 ≤ s) (X : Matrix (Mono W n) V ℝ)
    (hr : Short R) :
    bad P (step s X R) = step s (bad P X) (firstOrder P X R) + s • bad P (put W U n * R) := by
  rw [step,step,firstOrder,bundle_add,bundle_right,bundle_right,bad,sqCoeffs]
  simp only [add_kronecker,kronecker_add,smul_kronecker,kronecker_smul,Matrix.mul_add,
    Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    attach_left _ hr,attach_right _ hr]
  have he := bad_old P U X
  unfold bad sqCoeffs at he ⊢
  rw [he]
  simp only [Matrix.mul_assoc,smul_add,smul_smul,mul_self_sqrt hs]
  abel

end LogRank.TangentFock
end

-- LogRank.TangentFock.Energy
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

open TangentAlgebra TangentResidual
variable {T : Matrix (Mono (W ⊕ U) n) V ℝ} {s : ℝ}

lemma fresh_energy (X : Matrix (Mono W n) V ℝ) (ht : (old W U n)ᵀ * T = 0) :
    fnorm (old W U n * X + T)^2 = fnorm X^2 + fnorm T^2 := by
  have he : Tᵀ * old W U n = 0 := by
    simpa only [transpose_mul,transpose_transpose,transpose_zero] using congrArg Matrix.transpose ht
  simp only [fnorm_sq,hs2_tr,transpose_add,Matrix.add_mul,Matrix.mul_add,transpose_mul,
    Matrix.mul_assoc,← Matrix.mul_assoc (old W U n)ᵀ (old W U n),old_gram,Matrix.one_mul,
    ht,Matrix.mul_zero,← Matrix.mul_assoc Tᵀ (old W U n),he,Matrix.zero_mul,add_zero,zero_add,
    trace_add]

lemma step_energy (hs : 0 ≤ s) (X : Matrix (Mono W n) V ℝ) (R : Matrix (U × Mono W n) V ℝ) :
    fnorm (step s X R)^2 ≤ fnorm X^2 + s * fnorm R^2 := by
  have he : (old W U n)ᵀ * (√s • (put W U n * R)) = 0 := by
    rw [Matrix.mul_smul,← Matrix.mul_assoc,old_put,Matrix.zero_mul,smul_zero]
  rw [step,fresh_energy X he,fnorm_scale,mul_pow,sq_abs,sq_sqrt hs]
  gcongr
  · exact fnorm_nn _
  exact fnorm_small_left (put_small _ _ _) _

lemma norm_pair (X Y : Matrix I J ℝ) :
    fnorm (X+Y)^2 ≤ 2 * fnorm X^2 + 2 * fnorm Y^2 := by
  refine (pow_le_pow_left₀ (fnorm_nn _) (fnorm_add _ _) 2).trans ?_
  linarith only [sq_nonneg (fnorm X - fnorm Y)]

lemma step_remainder (hs : 0 ≤ s) (X : Matrix (Mono W n) V ℝ)
    (R : Matrix (U × Mono W n) V ℝ) (ht : (old W U n)ᵀ * T = 0) :
    fnorm (step s X R + s • T)^2 ≤ fnorm X^2 + 2*s*fnorm R^2 + 2*s^2*fnorm T^2 := by
  have he : (old W U n)ᵀ * (√s • (put W U n * R) + s • T) = 0 := by
    rw [Matrix.mul_add,Matrix.mul_smul,← Matrix.mul_assoc,old_put,Matrix.mul_smul,ht]
    simp
  rw [step,add_assoc,fresh_energy X he,add_assoc]
  refine add_le_add_right ((norm_pair _ _).trans ?_) _
  rw [fnorm_scale,fnorm_scale,mul_pow,mul_pow,sq_abs,sq_abs,sq_sqrt hs,← mul_assoc,← mul_assoc]
  gcongr
  · exact fnorm_nn _
  exact fnorm_small_left (put_small _ _ _) _

lemma bad_size {P : Mat (V × V)} (hp : Small P) (X : Matrix (Mono W n) V ℝ) :
    fnorm (bad P X) ≤ productBound n * fnorm X ^ 2 := by
  apply (fnorm_small_right hp (sqCoeffs X)).trans
  simp only [sqCoeffs,sq,← fnorm_kron]
  exact op_fnorm_left (product_op _ _) _

lemma quadratic {P : Mat (V × V)} (hp : Small P) (R : Matrix (U × Mono W n) V ℝ)
    (k : ℕ) :
    fnorm (grade k (bad P (put W U n * R))) ≤ productBound n * fnorm R ^ 2 := by
  refine (slice_le _ _ _).trans ((bad_size hp _).trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fnorm_nn _)
    (fnorm_small_left (put_small _ _ _) _) 2) (productBound_pos _).le

end LogRank.TangentFock
end

-- LogRank.TangentFock.Main
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

open TangentAlgebra
variable {R : Matrix (U × Mono W n) V ℝ} {P : Mat (V × V)} {s : ℝ}

def incoming (j : ℕ) (R : Matrix (U × Mono W n) V ℝ) :=
  if j = 0 then 0 else part (j-1) R

omit [Fintype V] in
theorem step_grade (s : ℝ) (X : Matrix (Mono W n) V ℝ) (R : Matrix (U × Mono W n) V ℝ) (j : ℕ) :
    grade j (step s X R) = step s (grade j X) (incoming j R) := by
  cases j with
  | zero => rw [step_bottom,step]; simp [incoming]
  | succ i => simpa [incoming] using step_succ s X R i

lemma incoming_zero (R : Matrix (U × Mono W n) V ℝ) : fnorm (incoming 0 R) = 0 := by
  simp [incoming,fnorm,hs2]

omit [Fintype V] in
lemma incoming_succ (j : ℕ) (R : Matrix (U × Mono W n) V ℝ) : incoming (j+1) R = part j R := by
  simp [incoming]

theorem grade_energy (hs : 0 ≤ s) (X : Matrix (Mono W n) V ℝ)
    (R : Matrix (U × Mono W n) V ℝ) (j : ℕ) :
    fnorm (grade j (step s X R))^2 ≤ fnorm (grade j X)^2 + s * fnorm (incoming j R)^2 := by
  rw [step_grade]
  exact step_energy hs _ _

theorem projected_energy (hp : Small P) (hs : 0 ≤ s) (X : Matrix (Mono W n) V ℝ)
    (hr : Short R) (k : ℕ) :
    fnorm (grade k (bad P (step s X R)))^2 ≤
      fnorm (grade k (bad P X))^2 + 2*s*fnorm (incoming k (firstOrder P X R))^2 +
        2*s^2*(productBound n * fnorm R^2)^2 := by
  rw [bad_step P hs X hr,grade,slice_add,slice_smul,← grade,← grade,step_grade]
  apply (step_remainder hs _ _ (grade_fresh (fresh_bad P R) k)).trans
  exact add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fnorm_nn _)
    (quadratic hp R k) 2) (by positivity)) _

end LogRank.TangentFock
end

-- LogRank.TangentSpan.Width
noncomputable section
namespace LogRank.TangentSpan
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype I]
    [Fintype J] {μ ν : Law X} {f : X → V → ℝ} {g : X → W → ℝ} {r s c : ℝ}

def Width (μ : Law X) (f : X → V → ℝ) (r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (A : Matrix V I ℝ) (v : X → I → ℝ),
    (Fintype.card I:ℝ) ≤ r ∧ ∀ x, 0 < μ x → f x = A *ᵥ v x

namespace Width

omit [Fintype V] in
lemma nn (h : Width μ f r) : 0 ≤ r := by
  obtain ⟨_,_,_,_,hr,_⟩ := h
  exact (Nat.cast_nonneg _).trans hr

omit [Fintype V] in
lemma mono (h : Width μ f r) (hr : r ≤ s) : Width μ f s := by
  obtain ⟨I,_,A,v,ha,he⟩ := h
  exact ⟨I,inferInstance,A,v,ha.trans hr,he⟩

omit [Fintype V] in
lemma congr (h : Width μ f r) {f' : X → V → ℝ}
    (he : ∀ x, 0 < μ x → f' x = f x) : Width μ f' r := by
  obtain ⟨I,_,A,v,ha,hf⟩ := h
  exact ⟨I,inferInstance,A,v,ha,fun x hx => (he x hx).trans (hf x hx)⟩

omit [Fintype V] in
lemma shift (h : Width μ f r) (hs : Shift μ ν c) : Width ν f r := by
  obtain ⟨I,_,A,v,ha,hf⟩ := h
  exact ⟨I,inferInstance,A,v,ha,fun x hx => hf x (hs.support hx)⟩

omit [Fintype V] in
lemma trivial (f : X → V → ℝ) (hr : 0 ≤ r) (he : ∀ x, 0 < μ x → f x = 0) :
    Width μ f r :=
  ⟨Empty,inferInstance,0,fun _ => 0,by simpa,fun x hx => by simp [he x hx]⟩

omit [Fintype V] in
lemma vanish (h : Width μ f r) (hr : r < 1) (x : X) (hx : 0 < μ x) : f x = 0 := by
  obtain ⟨I,_,A,v,ha,hf⟩ := h
  have hi : Fintype.card I < 1 := by exact_mod_cast ha.trans_lt hr
  have : IsEmpty I := Fintype.card_eq_zero_iff.mp (by omega)
  rw [hf x hx]
  ext
  simp [mulVec_apply,dotProduct]

omit [Fintype W] in
lemma map (h : Width μ f r) (T : Matrix W V ℝ) :
    Width μ (fun x => T *ᵥ f x) r := by
  obtain ⟨I,_,A,v,ha,hf⟩ := h
  exact ⟨I,inferInstance,T*A,v,ha,fun x hx => by simp only [hf x hx,mulVec_mulVec]⟩

omit [Fintype V] in
lemma scale (h : Width μ f r) (a : ℝ) : Width μ (fun x => a • f x) r := by
  obtain ⟨I,_,A,v,ha,hf⟩ := h
  exact ⟨I,inferInstance,a • A,v,ha,fun x hx => by simp only [hf x hx,smul_mulVec]⟩

omit [Fintype V] in
lemma add {g : X → V → ℝ} (h : Width μ f r) (k : Width μ g s) :
    Width μ (fun x => f x + g x) (r+s) := by
  obtain ⟨I,_,A,v,ha,hf⟩ := h
  obtain ⟨J,_,B,w,hb,hg⟩ := k
  refine ⟨I ⊕ J,inferInstance,Matrix.of fun i => Sum.elim (fun j => A i j) (fun k => B i k),
    fun x => Sum.elim (v x) (w x),?_,fun x hx => ?_⟩
  · simpa only [Fintype.card_sum,Nat.cast_add] using add_le_add ha hb
  simp only [hf x hx,hg x hx]
  ext i
  simp [mulVec_apply,dotProduct,Fintype.sum_sum_type]

omit [Fintype V] [Fintype W] in
lemma tensor (h : Width μ f r) (k : Width μ g s) :
    Width μ (fun x => prodVec (f x) (g x)) (r*s) := by
  obtain ⟨I,_,A,v,ha,hf⟩ := h
  obtain ⟨J,_,B,w,hb,hg⟩ := k
  refine ⟨I × J,inferInstance,A ⊗ₖ B,fun x => prodVec (v x) (w x),?_,
    fun x hx => by simp only [kron_prodVec,hf x hx,hg x hx]⟩
  rw [Fintype.card_prod,Nat.cast_mul]
  exact mul_le_mul ha hb (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ha)

omit [Fintype V] in
lemma sum (f : I → X → V → ℝ) (r : I → ℝ) (h : ∀ i, Width μ (f i) (r i)) :
    Width μ (fun x => ∑ i, f i x) (∑ i, r i) := by
  suffices ∀ S : Finset I, Width μ (fun x => ∑ i ∈ S, f i x) (∑ i ∈ S, r i) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => exact trivial _ (by simp) (fun _ _ => by simp)
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

end Width

end LogRank.TangentSpan
end
