import Conjectures.LogRank.SzQuarter.Part33

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.TangentArity.ComplexTest
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open Prune ScaleTransfer.Coord

variable {X I : Type} [Fintype X] [Fintype I] {μ : Law X} {u : Signal μ I}
  {k q K D e R δ : ℝ} {b p m₀ A B t : ℕ}
  {W : Fin t → Type} [∀ i, Fintype (W i)]
  {G : Matrix (∀ i, W i) I ℝ}

def axisPart (v : I → ℂ) (b : Bool) := if b then Coord.reVec v else Coord.imVec v

def unitPhase (b : Bool) : ℂ := if b then 1 else Complex.I

lemma unitPhase_norm (b : Bool) : ‖unitPhase b‖ = 1 := by cases b <;> simp [unitPhase]

lemma axisPart_norm (v : I → ℂ) (b : Bool) : vnorm (axisPart v b) ≤ cnorm v := by
  cases b
  · exact Coord.imVec_norm v
  exact Coord.reVec_norm v

omit [Fintype I] in
lemma axisPart_sum (v : I → ℂ) : ∑ b, unitPhase b • lift (axisPart v b) = v := by
  rw [Fintype.sum_bool]
  change (1:ℂ) • lift (Coord.reVec v) + Complex.I • lift (Coord.imVec v) = _
  rw [one_smul,Coord.lift_parts]

omit [∀ i, Fintype (W i)] in
lemma product_expand (v : ∀ i, W i → ℂ) :
    product v = ∑ z : Fin t → Bool, (∏ i, unitPhase (z i)) •
      lift (product (fun i => axisPart (v i) (z i))) := by
  ext w
  simp only [product,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,lift,Complex.ofReal_prod,
    ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i z => unitPhase z * (axisPart (v i) z (w i):ℂ))]
  refine prod_congr rfl fun i _ => ?_
  exact (congrFun (axisPart_sum (v i)) _).symm

lemma Restricted.complex {x : X} (h : Restricted u G δ R x)
    (v : ∀ i, W i → ℂ) (hv : ∀ i, cnorm (v i) ≤ 1)
    (he : ∀ i b, quad (front u (face G i)) (axisPart (v i) b) ≤ 100*δ^2) :
    ‖lift (G *ᵥ u.v x) ⬝ᵥ product v‖ ≤ 2^t*R := by
  rw [product_expand,dotProduct_sum]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b:=∑ _z : Fin t → Bool, R) (sum_le_sum fun z _ => ?_) ?_
  · rw [dotProduct_smul,smul_eq_mul,norm_mul,norm_prod]
    simp only [unitPhase_norm,prod_const_one,one_mul,dot_lift,Complex.norm_real,Real.norm_eq_abs]
    exact h _ (fun i => (axisPart_norm (v i) (z i)).trans (hv i)) (fun i => he i _)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat]

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.MeanBound
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open Prune ScaleTransfer.Coord

variable {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {μ : Law X} {u : Signal μ I} {k q δ R : ℝ} {F : Matrix Y I ℝ}

lemma image_iso (hu : u.ensemble.Isotropic 2) (F : Matrix Y I ℝ) :
    μ.E (fun x => vnorm (F *ᵥ u.v x)^2) ≤ 2*hs2 F/Fintype.card I := by
  simp only [hs2_tr,vnorm_sq,← quad_gram]
  exact hu _ (gram_psd _)

lemma image_mean (hu : u.ensemble.Isotropic 2)
    (hh : hs2 F ≤ 12*Fintype.card I*δ^2) :
    μ.E (fun x => vnorm (F *ᵥ u.v x)^2) ≤ 24*δ^2 := by
  have hd : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr (PowersEntropy.State.rank_pos
    u.ensemble.state |>.trans_le (rank_le_card_height _))
  refine (image_iso hu F).trans ((div_le_iff₀ hd).mpr ?_)
  linarith only [hh]

lemma image_usual (g : Room k q) (hc : Scalar μ k 1 u.v) (h : Op F q)
    (hr : 0 ≤ R)
    (he : μ.E (fun x => vnorm (F *ᵥ u.v x)^2) + 1/q^8 ≤ R^2) :
    Usual μ q 80000 (fun x => vnorm (F *ᵥ u.v x) ≤ R) := by
  have hq := g.pos
  have h₀ := norm_tail hc h hq (by positivity : 0 < 1/q^8)
  have h₁ : 1 ≤ exp (q^100) := one_le_exp_iff.mpr (by positivity)
  refine (μ.prob_mono ?_).trans (h₀.trans
    ((le_mul_of_one_le_left (by positivity) h₁).trans g.gridCost))
  exact fun _ h' => lt_of_not_ge fun hh => h' (le_of_sq_le_sq (hh.trans he) hr)

lemma error_usual (g : Room k q) (hc : Scalar μ k 1 u.v) (h : Op F q)
    (he : 1/q ≤ δ) (hm : μ.E (fun x => vnorm (F *ᵥ u.v x)^2) ≤ 24*δ^2) :
    Usual μ q 80000 (fun x => vnorm (F *ᵥ u.v x) ≤ 5*δ) := by
  have hq := g.pos
  have hd : 0 < δ := (by positivity : 0 < 1/q).trans_le he
  refine image_usual g hc h (by positivity) ?_
  have h₁ : 1/q^8 ≤ δ^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) he 2)
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) (g.mono (by decide))
  linarith only [h₁,hm]

lemma image_linear (g : Room k q) (hc : Scalar μ k 1 u.v)
    (hu : u.ensemble.Isotropic 2) (h : Op F q)
    (hh : hs2 F ≤ 9*Fintype.card I) :
    Usual μ q 80000 (fun x => vnorm (F *ᵥ u.v x) ≤ 5) := by
  have hd : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr (PowersEntropy.State.rank_pos
    u.ensemble.state |>.trans_le (rank_le_card_height _))
  have h₀ : μ.E (fun x => vnorm (F *ᵥ u.v x)^2) ≤ 18 :=
    (image_iso hu F).trans ((div_le_iff₀ hd).mpr (by linarith only [hh]))
  refine image_usual g hc h (by norm_num) ?_
  linarith only [h₀,one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (n:=8) g.one)]

lemma image_constant (g : Room k q) (hc : Scalar μ k 1 u.v)
    (hu : u.ensemble.Isotropic 2) (h : Op F q)
    (hid : q^50 ≤ (Fintype.card I:ℝ)) (h₁ : Fintype.card Y = 1) (he : 1/q ≤ δ) :
    Usual μ q 80000 (fun x => vnorm (F *ᵥ u.v x) ≤ 5*δ) := by
  have hq := g.pos
  refine error_usual g hc h he (image_mean hu ?_)
  have ht := h.hs_bound
  rw [h₁,Nat.cast_one,one_mul] at ht
  refine ht.trans (le_trans ?_ (mul_le_mul
    (mul_le_mul_of_nonneg_left hid (by norm_num : (0:ℝ) ≤ 12))
    (pow_le_pow_left₀ (by positivity) he 2) (by positivity) (by positivity)))
  rw [div_pow,one_pow,mul_one_div,le_div_iff₀ (by positivity),← pow_add]
  exact (g.mono (by decide : 2+2 ≤ 50)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Close
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open Prune ScaleTransfer.Coord

variable {X I : Type} [Fintype X] [Fintype I] {μ : Law X} {u : Signal μ I}
  {k q K D e R δ : ℝ} {b p m₀ A B t : ℕ}
  {W : Fin t → Type} [∀ i, Fintype (W i)]
  {G : Matrix (∀ i, W i) I ℝ}
  {F : Matrix (∀ i, W i) I ℝ}

lemma axis_norm (i : Fin t) {v : I → ℝ} {z : W i → ℝ} (hz : vnorm z ≤ 1) :
    vnorm (test (face G i) v z) ≤ vnorm (G *ᵥ v) := by
  have hv : vnorm (face G i *ᵥ v) ≤ vnorm (G *ᵥ v) := by
    rw [face,← mulVec_mulVec]
    simpa only [one_mul] using (Op.push (Equiv.piSplitAt i W).injective).apply (G *ᵥ v)
  simpa only [test,mul_one] using (block_op hv).transpose.eval hz

lemma axis_gap (i : Fin t) (v : I → ℝ) (z : W i → ℝ) :
    test (face (F-G) i) v z = test (face F i) v z - test (face G i) v z := by
  funext w
  simp only [test_apply,face,Matrix.mul_sub,sub_mulVec,Pi.sub_apply,mul_sub,sum_sub_distrib]

lemma axis_gap_sq (i : Fin t) (v : I → ℝ) {z : W i → ℝ} (hz : vnorm z ≤ 1) :
    vnorm (test (face G i) v z)^2 ≤
      2 * (vnorm (test (face F i) v z)^2 + vnorm ((F-G) *ᵥ v)^2) := by
  have he := ScaleModel.vnorm_sub (test (face F i) v z) (test (face (F-G) i) v z)
  rw [axis_gap,sub_sub_cancel] at he
  have hb := axis_norm (G:=F-G) i (v:=v) hz
  rw [axis_gap] at hb
  refine (pow_le_pow_left₀ (vnorm_nn _) (he.trans (add_le_add le_rfl hb)) 2).trans ?_
  nlinarith only [sq_nonneg (vnorm (test (face F i) v z) - vnorm ((F-G) *ᵥ v))]

lemma axis_mean (i : Fin t) {z : W i → ℝ} (hz : vnorm z ≤ 1)
    (ht : quad (front u (face F i)) z ≤ 4*δ^2)
    (he : μ.E (fun x => vnorm ((F-G) *ᵥ u.v x)^2) ≤ 24*δ^2) :
    quad (front u (face G i)) z ≤ 100*δ^2 := by
  rw [front_quad] at ht ⊢
  refine (μ.E_mono (fun x _ => axis_gap_sq (F:=F) (G:=G) i (u.v x) hz)).trans ?_
  rw [Law.E_mul_left,Law.E_add]
  unfold test
  linarith only [ht,he,sq_nonneg δ]

def Paired (u : Signal μ I) (F : Matrix (∀ i, W i) I ℝ) (δ R : ℝ) (x : X) : Prop :=
  ∀ v : ∀ i, W i → ℂ, (∀ i, cnorm (v i) ≤ 1) →
    (∀ i b, quad (front u (face F i)) (axisPart (v i) b) ≤ 4*δ^2) →
    ‖lift (F *ᵥ u.v x) ⬝ᵥ product v‖ ≤ R

lemma cprod_one {T : Type} [Fintype T] [DecidableEq T] {V : T → Type} [∀ i, Fintype (V i)]
    {v : ∀ i, V i → ℂ} (hv : ∀ i, cnorm (v i) ≤ 1) : cnorm (product v) ≤ 1 := by
  rw [cproduct_norm]
  exact prod_le_one₀ (fun _ _ => cnorm_nn _) (fun i _ => hv i)

lemma stable_pair {x : X} (h : Restricted u G δ R x)
    (he : μ.E (fun x => vnorm ((F-G) *ᵥ u.v x)^2) ≤ 24*δ^2)
    (hx : vnorm ((F-G) *ᵥ u.v x) ≤ 5*δ) :
    Paired u F δ (2^t*R+5*δ) x := by
  intro v hv ht
  have h₀ := h.complex v hv (fun i b =>
    axis_mean i ((axisPart_norm _ b).trans (hv i)) (ht i b) he)
  have h₁ : ‖lift ((F-G) *ᵥ u.v x) ⬝ᵥ product v‖ ≤ 5*δ := by
    refine (cs _ _).trans ?_
    rw [cnorm_lift]
    exact (mul_le_of_le_one_right (vnorm_nn _) (cprod_one hv)).trans hx
  rw [sub_mulVec,lift_sub,sub_dotProduct] at h₁
  exact (norm_le_norm_sub_add _ (lift (G *ᵥ u.v x) ⬝ᵥ product v)).trans
    ((add_le_add h₁ h₀).trans_eq (add_comm _ _))

theorem NoProduct.close (g : Room k q) (h : NoProduct u q p b m₀ A)
    (hc : Scalar μ k 1 u.v) (hu : u.ensemble.Isotropic 2)
    (ht : 2 ≤ t) (hp : t ≤ p) (hq : (t:ℝ) ≤ q)
    (hd : ∀ i, Fintype.card (W i) ≤ Fintype.card I ^ b)
    {P : ℝ} (hf : Op F P) (hg : Op G R) (hr : 1 ≤ R)
    (herr : hs2 (F-G) ≤ 12*Fintype.card I*δ^2)
    (hs : P+R ≤ q) (he : 1/q ≤ δ) :
    Usual μ q 19998 (Paired u F δ (2^t*(R/(m₀:ℝ)^(t^A) + t*(20*δ))+5*δ)) := by
  have hh := h.restrict g hc ht hp hq hd hg hr (by linarith only [hs,hf.nn]) he
  have hm := image_mean hu herr
  have hn := error_usual g hc ((hf.sub hg).mono hs) he hm
  exact (hh.and (hn.weaken g (by decide)) g).mono fun x _ hx => stable_pair hx.1 hm hx.2

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Pencil
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleCuts
variable {X I W : Type} [Fintype X] [Fintype I] [Fintype W]
  {μ : Law X} {t d b R C D k : ℝ} {a : Signal μ I} {L : ℕ}

structure PencilParams (I W : Type) [Fintype I] [Fintype W] (d k t D R : ℝ)
    (L : ℕ) : Prop where
  base : 2 ≤ k
  size : 1 ≤ D
  coefficient : 4 ≤ R
  room : (2+D+1+log (2*R))^L ≤ log k
  mark : (Fintype.card I:ℝ) ≤ k^D
  both : (Fintype.card (I × W):ℝ) ≤ k^D
  outputs : (Fintype.card W:ℝ) ≤ k^D
  scale : d*t ≤ R^2
  positive : 0 ≤ d

variable [DecidableEq W] {J : Mat (I × W)}

lemma Window.coefficient (h : Window J t) (g : PencilParams I W d k t D R L) :
    Op (√d • reflect J) R := by
  apply reflect_scaled _ g.positive (by linarith only [g.coefficient]) g.scale
  rw [h.symm,h.square]
  exact h.traced

omit [DecidableEq W] in
lemma scaled_slice (A : Mat (I × W)) (v : I → ℝ) :
    ScaleModel.slice (√d • reflect A) v = (√d • ScaleModel.slice A v)ᵀ := by
  rw [transpose_smul,← reflect_slice,ScaleModel.slice,ScaleModel.slice,Matrix.smul_mul]

lemma Window.pencil (h : Window J t) (g : PencilParams I W d k t D R L)
    (hop : Operator C L) (hc : Scalar μ k 1 a.v) (hs : Spread μ a.v b)
    (hb : 0 ≤ b) (hd : d*b ≤ 2) :
    μ.prob (fun x => ¬ Op (√d • ScaleModel.slice J (a.v x))
      (2*multiplier C D 1)) ≤ exp (-(k^(1/2:ℝ))) := by
  have hl := hop g.base g.size g.coefficient (by norm_num : (0:ℝ) < 1) le_rfl
    (by norm_num : (0:ℝ) < 1) le_rfl (by simpa only [div_one] using g.room)
    g.mark g.both g.outputs μ a.v _ (h.coefficient g).bound (unit a) hc
  refine (μ.prob_mono ?_).trans hl
  intro x hx
  by_contra! hn
  apply hx
  rw [← transpose_transpose (√d • _),← scaled_slice]
  apply Op.transpose
  have hm : 0 < multiplier C D 1 := exp_pos _
  refine ⟨by positivity,fun z => ?_⟩
  rw [slice_apply,vnorm_iff (mul_nonneg (by positivity) (vnorm_nn _)),← vnorm_sq,mul_pow,
    mul_pow,vnorm_sq z]
  refine (hn z).trans ?_
  have hu := (reflect_mean h.op hs hb g.positive z).trans
    (mul_le_mul_of_nonneg_right hd (dot_nn _))
  rw [one_pow,one_mul]
  rw [mul_comm ((2:ℝ)^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hu,dot_nn z]) (sq_nonneg _)

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Marked
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {X I H W Y V : Type} [Fintype X] [Fintype I] [Fintype H] [Fintype W] [Fintype Y]
  [Fintype V] {μ : Law X} {a : Signal μ V} {C : Mat V} {d b : ℝ}
  {A : Matrix (W × Y) (I × V) ℝ} {F : Matrix (W × Y) (H × X) ℝ}
  {B : Matrix (H × X) V ℝ}

def marked (u : X → I → ℝ) (B : Matrix (H × X) V ℝ) : Matrix (I × V) (H × X) ℝ :=
  Matrix.of fun iv hx => u hx.2 iv.1 * B hx iv.2

def place (u : X → I → ℝ) (F : Matrix (W × Y) (H × X) ℝ) :
    Matrix ((I × W) × Y) (H × X) ℝ :=
  Matrix.of fun iwy hx => u hx.2 iwy.1.1 * F (iwy.1.2,iwy.2) hx

omit [Fintype I] [Fintype W] [Fintype Y] [Fintype V] in
lemma view_marked (F : Matrix (W × Y) (H × X) ℝ) (u : X → I → ℝ)
    (B : Matrix (H × X) V ℝ) (hd : 0 < d) :
    view d (d • (F*(marked u B)ᵀ)) = √d • place u F * B := by
  have he : (√d)⁻¹ * d = √d :=
    by rw [inv_mul_eq_div,div_eq_iff (sqrt_pos.mpr hd).ne',mul_self_sqrt hd.le]
  ext i j
  simp only [view,fold,marked,place,of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    transpose_apply,← mul_assoc (√d)⁻¹ d,he,Finset.mul_sum]
  exact sum_congr rfl fun k _ => by ring

omit [Fintype X] [Fintype H] in
lemma place_column (J : Mat (I × W)) (u : X → I → ℝ) (F : Matrix (W × Y) (H × X) ℝ)
    (d : ℝ) (h : H) (x : X) :
    (project J (√d • place u F)).col (h,x) =
      ((√d • ScaleModel.slice J (u x)) ⊗ₖ (1:Mat Y)) *ᵥ F.col (h,x) := by
  ext i
  simp only [Matrix.col_apply,project,Matrix.mul_apply,mulVec_apply,dotProduct,Matrix.row_apply,
    place,of_apply,Matrix.smul_apply,smul_eq_mul,kron_entry,Fintype.sum_prod_type,
    slice_entry,Finset.sum_mul,Finset.mul_sum]
  simp only [Matrix.one_apply,ite_mul,mul_ite,mul_one,mul_zero,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true]
  exact sum_congr rfl fun w _ => by ring

lemma marked_image [DecidableEq I] (J : Mat (I × W)) (u : X → I → ℝ)
    (h : Upper a C) (hd : 0 < d) (hb : Op B 1)
    (he : A * ((1:Mat I) ⊗ₖ C) = d • (F*(marked u B)ᵀ)) :
    μ.E (fun x => vnorm (project J (view d A) *ᵥ a.v x)^2) ≤
      ∑ x, ∑ j, vnorm (((√d • ScaleModel.slice J (u x)) ⊗ₖ (1:Mat Y)) *ᵥ F.col (j,x))^2 := by
  refine (h.energy A J).trans ?_
  rw [he,view_marked F u B hd,project,← Matrix.mul_assoc]
  refine (hb.hs_right _).trans ?_
  rw [one_pow,one_mul,← project,hs2_cols,Fintype.sum_prod_type,sum_comm]
  simp only [place_column,vnorm_sq,le_refl]

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.WindowTrace
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleCuts
variable {X I H W Y V : Type} [Fintype X] [Fintype I] [Fintype H] [Fintype W] [Fintype Y]
  [Fintype V] {μ : Law X} {a : Signal μ V} {u : Signal μ I} {C : Mat V}
  {d b R k D t s : ℝ} {L : ℕ} {J : Mat (I × W)}
  {A : Matrix (W × Y) (I × V) ℝ} {F : Matrix (W × Y) (H × X) ℝ}
  {B : Matrix (H × X) V ℝ}

def Weighted (μ : Law X) (F : Matrix (W × Y) (H × X) ℝ) : Prop :=
  ∀ x, ∑ j, vnorm (F.col (j,x))^2 ≤ μ x

lemma Weighted.apply {M : Matrix (I × W) W ℝ} (h : Weighted μ F)
    (x : X) (hm : Op M R) :
    ∑ j, vnorm ((M ⊗ₖ (1:Mat Y)) *ᵥ F.col (j,x))^2 ≤ R^2 * μ x := by
  have he := hm.kron (Op.one Y)
  rw [mul_one] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h x) (sq_nonneg R))
  rw [Finset.mul_sum]
  exact sum_le_sum fun j _ =>
    by simpa only [vnorm_sq] using he.quad (F.col (j,x))

lemma Weighted.comp {W' Y' : Type} [Fintype W'] [Fintype Y']
    {M : Matrix (W' × Y') (W × Y) ℝ} (h : Weighted μ F) (hm : Op M 1) :
    Weighted μ (M*F) := by
  intro x
  refine (sum_le_sum fun j _ => ?_).trans (h x)
  rw [col_mul,vnorm_sq,vnorm_sq]
  exact hm.small _

lemma Weighted.unsupported (h : Weighted μ F) {x : X} (hx : μ x = 0) (j : H) :
    F.col (j,x) = 0 := by
  apply vnorm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  refine le_antisymm ?_ (sq_nonneg _)
  exact (single_le_sum (f := fun i : H => vnorm (F.col (i,x))^2)
    (fun i _ => sq_nonneg _) (mem_univ j)).trans ((h x).trans_eq hx)

variable [DecidableEq W]

lemma Window.series (h : Window J t) (g : PencilParams I W d k t D R L)
    (hop : Operator s L) (hc : Scalar μ k 1 u.v) (hs : Spread μ u.v b)
    (hb : 0 ≤ b) (hd : d*b ≤ 2) (hf : Weighted μ F) :
    ∑ x, ∑ j, vnorm (((√d • ScaleModel.slice J (u.v x)) ⊗ₖ (1:Mat Y)) *ᵥ F.col (j,x))^2 ≤
      (2*multiplier s D 1)^2 + d * exp (-(k^(1/2:ℝ))) := by
  have hh := h.pencil g hop hc hs hb hd
  let z := 2*multiplier s D 1
  let M := fun x => √d • ScaleModel.slice J (u.v x)
  let bad := fun x => ¬ Op (M x) z
  calc
    _ ≤ ∑ x, (z^2 * μ x + d * (if bad x then μ x else 0)) := by
      refine sum_le_sum fun x _ => ?_
      rcases (μ.nn x).eq_or_lt with hx|hx
      · simp [hf.unsupported hx.symm,hx.symm]
      by_cases ht : bad x
      · rw [ite_eq_left ht]
        have hu : Op (M x) (√d) := by
          have he := (h.op.slice (u.v x)).scale (sqrt_nonneg d)
          rw [norm_unit u x hx,one_mul,mul_one] at he
          exact he
        have he := hf.apply x hu
        rw [sq_sqrt g.positive] at he
        exact he.trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) hx.le))
      · rw [ite_eq_right ht,mul_zero,add_zero]
        exact hf.apply x (not_not.mp ht)
    _ = z^2 + d * μ.prob bad := by
      rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,μ.total,mul_one]
      simp only [Law.prob]
      congr 2
      exact sum_congr rfl fun i _ => by by_cases hi : bad i <;> simp [hi]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hh g.positive)

theorem Window.energy [DecidableEq I] (h : Window J t)
    (g : PencilParams I W d k t D R L)
    (hop : Operator s L) (hc : Scalar μ k 1 u.v) (hs : Spread μ u.v b)
    (hb : 0 ≤ b) (hd : d*b ≤ 2) (hf : Weighted μ F)
    (ha : Upper a C) (hp : 0 < d) (hB : Op B 1)
    (he : A * ((1:Mat I) ⊗ₖ C) = d • (F*(marked u.v B)ᵀ)) :
    μ.E (fun x => vnorm (project J (view d A) *ᵥ a.v x)^2) ≤
      (2*multiplier s D 1)^2 + d * exp (-(k^(1/2:ℝ))) :=
  (marked_image J u.v ha hp hB he).trans (h.series g hop hc hs hb hd hf)

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.BucketRoot
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

variable {I V X : Type} [Fintype I] [Fintype V] [Fintype X] [DecidableEq I] [DecidableEq V]
  {μ : Law X} (ξ : State V)

def bucketRoot : Mat V :=
  (PowersBlocks.Spectrum.ofState ξ).rot (fun i => √(height (code ξ i)))

lemma rootTranspose : (bucketRoot ξ)ᵀ = bucketRoot ξ :=
  (PowersBlocks.Spectrum.ofState ξ).transpose _

lemma rootSquare :
    bucketRoot ξ * (bucketRoot ξ)ᵀ =
      (PowersBlocks.Spectrum.ofState ξ).rot (fun i => height (code ξ i)) := by
  rw [rootTranspose,bucketRoot,PowersBlocks.Spectrum.rot_mul]
  congr 1
  ext i
  exact mul_self_sqrt (height_pos (dimension ξ) _).le

lemma rootLower : Dom ξ.A (bucketRoot ξ * (bucketRoot ξ)ᵀ) := by
  intro v
  rw [rootSquare,← PowersBlocks.Spectrum.ofState_mat ξ,PowersBlocks.Spectrum.mat,
    PowersBlocks.Spectrum.qrot,PowersBlocks.Spectrum.qrot]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact le_height (dimension ξ) (ξ.eigen_nonneg i) (ξ.spectrum.le_one i)

lemma rootUpper :
    Dom (bucketRoot ξ * (bucketRoot ξ)ᵀ)
      ((4:ℝ) • ξ.A + (1/(Fintype.card V:ℝ)) • (1:Mat V)) := by
  intro v
  rw [rootSquare,quad_plus,quad_smul,quad_smul,quad_one,← PowersBlocks.Spectrum.ofState_mat ξ,
    PowersBlocks.Spectrum.mat,PowersBlocks.Spectrum.qrot,PowersBlocks.Spectrum.qrot,
    ← (PowersBlocks.Spectrum.ofState ξ).squares v,Finset.mul_sum,Finset.mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc,← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine (height_bound (dimension ξ) (ξ.eigen_nonneg i)).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right
    (by
      have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
      rw [log_inv] at hh
      rw [show (4:ℝ) = 2*2 by norm_num,← le_log_iff_exp_le (by norm_num),
        log_mul (by norm_num) (by norm_num)]
      linarith only [hh] : exp 1 ≤ 4) (ξ.eigen_nonneg i)) le_rfl

lemma root_action (j : Bin V) :
    (slices ξ).F j * bucketRoot ξ = √(height j) • (slices ξ).F j := by
  let s := PowersBlocks.Spectrum.ofState ξ
  change s.rot _ * s.rot _ = _ • s.rot _
  rw [s.rot_mul]
  have he (f : V → ℝ) (t : ℝ) : t • s.rot f = s.rot (fun i => t*f i) := by
    change _ = s.U * diagonal (t • f) * s.Uᵀ
    rw [PowersBlocks.Spectrum.rot,diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]
  rw [he]
  congr 1
  ext i
  by_cases h : code ξ i = j <;> simp [h]

lemma lifted_root (ρ : State (I × V)) (j : Bin V) :
    (Second.test ρ).F j * ((1:Mat I) ⊗ₖ bucketRoot ρ.marginal) =
      √(height j) • (Second.test ρ).F j := by
  change embedMat _ * _ = _ • embedMat _
  rw [lift_eq,← embed_mul,root_action]
  ext i k
  simp [embedMat,mul_ite]

omit [DecidableEq I] in
lemma root_cov (u : Signal μ I) (a : Signal μ V) :
    Upper a (bucketRoot (u.prod a).ensemble.state.marginal) := by
  rw [second_marginal]
  exact rootLower a.ensemble.state

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Attenuation
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks

variable {Z A : Type} [Fintype Z] [DecidableEq Z] [DecidableEq A]
  (s : PowersBlocks.Spectrum Z) (f : Z → A) (l : A) (c : ℝ)

def attenuate :=
  s.rot (fun i => if f i = l then c / s.v i else 0)

variable {s f l c}

theorem attenuation (hc : 0 < c) (h : ∀ i, f i = l → c ≤ s.v i) :
    Op (attenuate s f l c) 1 ∧
    attenuate s f l c * s.mat = c • s.band f l ∧
    Dom (attenuate s f l c * s.mat * (attenuate s f l c)ᵀ) s.mat := by
  let g := fun i => if f i = l then c / s.v i else 0
  have hg (i) : g i * g i ≤ 1 := by
    unfold g
    split
    · next hi =>
      have hp := hc.trans_le (h i hi)
      have hu := (div_le_one hp).mpr (h i hi)
      exact (mul_le_of_le_one_right (div_pos hc hp).le hu).trans hu
    norm_num
  change Op (s.rot g) 1 ∧ s.rot g * s.mat = c • s.band f l ∧
    Dom (s.rot g * s.mat * (s.rot g)ᵀ) s.mat
  refine ⟨Op.of_small ?_,?_,?_⟩
  · intro x
    rw [← quad_gram,s.transpose,s.rot_mul,s.qrot,← s.squares x]
    exact sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (hg i)
  · have hu (v : Z → ℝ) : c • s.rot v = s.rot (fun i => c*v i) := by
      change _ = s.U * diagonal (c • v) * s.Uᵀ
      rw [PowersBlocks.Spectrum.rot,diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]
    rw [PowersBlocks.Spectrum.mat,s.rot_mul,PowersBlocks.Spectrum.band,hu]
    congr 1
    ext i
    by_cases hi : f i = l
    · simp [g,hi,(hc.trans_le (h i hi)).ne']
    simp [g,hi]
  · intro x
    rw [s.transpose,PowersBlocks.Spectrum.mat,s.rot_mul,s.rot_mul,s.qrot,s.qrot]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [mul_right_comm]
    exact mul_le_of_le_one_left (s.nn i) (hg i)

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Pieces
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  (ρ : State (I × V)) {U : ℝ} (l : Outcome U)

def level : Mat (I × V) := exp (score l) • (meter ρ U).F l

def piece (j : Bin V) : Mat (I × V) :=
  (Second.test ρ).F j * ((Compression.decision ρ (Second.test ρ)
    (label U (Fintype.card I))).M j).F l

def limit (j : Bin V) : ℝ := exp (score l)*height j / Fintype.card I

lemma piece_sum : ∑ j, piece ρ l j = (meter ρ U).F l := rfl

lemma piece_sandwich (j : Bin V) :
    piece ρ l j * (Second.test ρ).F j = piece ρ l j :=
  (Compression.decision ρ (Second.test ρ) (label U (Fintype.card I))).sandwich j l

lemma piece_action (j : Bin V) :
    piece ρ l j * ((1:Mat I) ⊗ₖ bucketRoot ρ.marginal) =
      √(height j) • piece ρ l j := by
  conv_lhs => rw [← piece_sandwich ρ l j]
  rw [Matrix.mul_assoc,lifted_root,Matrix.mul_smul,piece_sandwich]

lemma weighted_sum :
    level ρ l * ((1:Mat I) ⊗ₖ bucketRoot ρ.marginal) =
      ∑ j, (exp (score l)*√(height j)) • piece ρ l j := by
  rw [level,← piece_sum,Matrix.smul_mul,Matrix.sum_mul,Finset.smul_sum]
  exact sum_congr rfl fun j _ => by rw [piece_action,smul_smul]

lemma level_symm : (level ρ l)ᵀ = level ρ l := by rw [level,transpose_smul,Measurement.symm]

lemma level_op : Op (level ρ l) (exp (score l)) := by
  have he := (High.project_op ((meter ρ U).symm l) ((meter ρ U).idem l)).scale (exp_pos (score l)).le
  rwa [mul_one] at he

lemma piece_symm (j : Bin V) : (piece ρ l j)ᵀ = piece ρ l j := by
  rw [piece,transpose_mul,Measurement.symm,Measurement.symm,Follow.comm]

lemma level_comm :
    level ρ l * ((1:Mat I) ⊗ₖ bucketRoot ρ.marginal) =
      ((1:Mat I) ⊗ₖ bucketRoot ρ.marginal) * level ρ l := by
  have h := congrArg Matrix.transpose (weighted_sum ρ l)
  simp only [transpose_mul,level_symm,kron_trans,transpose_one,rootTranspose,
    transpose_sum,transpose_smul,piece_symm] at h
  exact (weighted_sum ρ l).trans h.symm

variable {l}

set_option maxRecDepth 4096 in
lemma piece_multiplier (hl : l ≠ 0) (j : Bin V) :
    let R := Compression.block ρ (Second.test ρ) j
    ∃ L : Mat (I × V), Op L 1 ∧ L*R = limit (I:=I) l j • piece ρ l j ∧
      Dom (L*R*Lᵀ) R := by
  let Q := Second.test ρ
  let s := Compression.spec ρ Q j
  let f := label U (Fintype.card I) j ∘ s.v
  have hd : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr (dimension_first ρ)
  have hh := height_pos (dimension ρ.marginal) j
  have hc : 0 < limit (I:=I) l j := by unfold limit; positivity
  have h (i) (hi : f i = l) : limit (I:=I) l j ≤ s.v i := by
    have hz := (clip_pos (by
      change f i ≠ 0
      exact hi.symm ▸ hl : clip U (log ((Fintype.card I:ℝ)*s.v i/height j)) ≠ 0)).2
    change score (f i) ≤ _ at hz
    rw [hi] at hz
    have hv : 0 < s.v i := (s.nn i).lt_of_ne fun he => hl (by
      rw [← hi]
      simp [f,label,← he,clip])
    have he := (le_log_iff_exp_le (by positivity : 0 < (Fintype.card I:ℝ)*s.v i/height j)).mp hz
    rw [le_div_iff₀ hh] at he
    rw [limit,div_le_iff₀' hd]
    exact he
  obtain ⟨hop,hm,hg⟩ := attenuation hc h
  let L := attenuate s f l (limit (I:=I) l j)
  let P := Q.F j
  have hp : Op P 1 := High.project_op (Q.symm _) (Q.idem _)
  have hr : s.mat = Compression.block ρ Q j := Compression.spec_mat ρ Q j
  have he : P * s.mat * P = s.mat := by
    rw [hr,Compression.block]
    unfold P
    simp only [← Matrix.mul_assoc,Q.idem]
    rw [Matrix.mul_assoc _ (Q.F j),Q.idem]
  intro R
  refine ⟨P*L,hp.on_left hop,?_,?_⟩
  · change P * L * Compression.block ρ Q j = _
    rw [← hr,Matrix.mul_assoc,show L * s.mat = _ from hm,Matrix.mul_smul]
    rfl
  · have hu := hg.compress P
    rw [show Pᵀ = P from Q.symm j,he] at hu
    change Dom (P * L * Compression.block ρ Q j * (P*L)ᵀ) (Compression.block ρ Q j)
    rw [← hr,transpose_mul,show Pᵀ = P from Q.symm j]
    simpa only [L,Matrix.mul_assoc] using hu

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Columns
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

variable {X H I V Z W : Type} [Fintype X] [Fintype H] [Fintype I] [Fintype V]
  [Fintype Z] [Fintype W] {μ : Law X}

def joinCols (F : H → Matrix Z X ℝ) : Matrix Z (H × X) ℝ :=
  Matrix.of fun z hx => F hx.1 z hx.2

omit [Fintype Z] [Fintype W] in
lemma join_product (F : H → Matrix Z X ℝ) (G : H → Matrix W X ℝ) :
    joinCols F * (joinCols G)ᵀ = ∑ j, F j * (G j)ᵀ := by
  ext i k
  simp only [joinCols,of_apply,Matrix.mul_apply,transpose_apply,Fintype.sum_prod_type,
    Matrix.sum_apply]

def points (a : Signal μ V) : Matrix V X ℝ := Matrix.of fun v x => √(μ x)*a.v x v

lemma point_col (a : Signal μ V) (x : X) : (points a).col x = √(μ x) • a.v x := rfl

lemma point_cov (a : Signal μ V) : points a * (points a)ᵀ = a.ensemble.state.A := by
  ext i j
  rw [TangentStates.signal_entry]
  simp only [points,Matrix.mul_apply,of_apply,transpose_apply,Law.E]
  exact sum_congr rfl fun x _ => by rw [mul_mul_mul_comm,mul_self_sqrt (μ.nn x)]

variable [DecidableEq I] [DecidableEq V] (u : Signal μ I) (a : Signal μ V)

def filtered (j : Bin V) := (Second.test (u.prod a).ensemble.state).F j * points (u.prod a)
def anchor (j : Bin V) := (slices a.ensemble.state).F j * points a

lemma filtered_cov (j : Bin V) :
    filtered u a j * (filtered u a j)ᵀ =
      Compression.block (u.prod a).ensemble.state (Second.test (u.prod a).ensemble.state) j := by
  rw [filtered,transpose_mul,Measurement.symm,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (points _),point_cov,Compression.block]

lemma filtered_column (j : Bin V) (x : X) :
    (filtered u a j).col x = prodVec (u.v x) ((anchor a j).col x) := by
  have he : (Second.test (u.prod a).ensemble.state).F j =
      (1:Mat I) ⊗ₖ (slices a.ensemble.state).F j := by
    rw [lift_eq,← second_marginal u a]
    rfl
  rw [filtered,he,anchor,col_mul,col_mul,point_col,point_col,mulVec_smul,mulVec_smul]
  change _ • (_ *ᵥ prodVec _ _) = _
  rw [kron_prodVec,one_mulVec]
  ext i
  simp only [prodVec,Pi.smul_apply,smul_eq_mul]
  ring

lemma anchored :
    marked u.v (joinCols (fun j => (√(height j))⁻¹ • anchor a j))ᵀ =
      joinCols (fun j => (√(height j))⁻¹ • filtered u a j) := by
  ext iv jx
  have he := congrFun (filtered_column u a jx.1 jx.2) iv
  simp only [marked,joinCols,of_apply,transpose_apply,Matrix.smul_apply,smul_eq_mul]
  change _ = _ * (filtered u a jx.1).col jx.2 iv
  rw [he,prodVec,mul_left_comm]
  rfl

lemma project_mass {D J : Type} [Fintype D] [DecidableEq D] [Fintype J]
    (M : Measurement J D) (v : D → ℝ) :
    ∑ j, vnorm (M.F j *ᵥ v)^2 = vnorm v^2 := by
  simp only [vnorm_sq,← quad_gram,M.symm,M.idem,← quad_sum,M.total,quad_one]

lemma weighted : Weighted μ (joinCols (filtered u a)) := by
  intro x
  change ∑ j, vnorm ((filtered u a j).col x)^2 ≤ μ x
  simp only [filtered,col_mul,project_mass,point_col,vnorm_scale,mul_pow,
    abs_of_nonneg (sqrt_nonneg _),sq_sqrt (μ.nn _)]
  rcases (μ.nn x).eq_or_lt with h|h
  · rw [← h,zero_mul]
  rw [norm_unit _ _ h,one_pow,mul_one]

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.ScaledColumns
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

variable {X I V : Type} [Fintype X] [Fintype I] [Fintype V]
  [DecidableEq I] [DecidableEq V] {μ : Law X} (u : Signal μ I) (a : Signal μ V)

def rescale {Z : Type} (F : Bin V → Matrix Z X ℝ) :=
  joinCols (fun j => (√(height j))⁻¹ • F j)

omit [DecidableEq V] in
lemma rescale_gram {Z : Type} (F : Bin V → Matrix Z X ℝ)
    (h : 0 < Fintype.card V) :
    rescale (V:=V) F * (rescale (V:=V) F)ᵀ =
      ∑ j, (height j)⁻¹ • (F j * (F j)ᵀ) := by
  rw [rescale,join_product]
  refine sum_congr rfl fun j _ => ?_
  rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← mul_inv,
    mul_self_sqrt (height_pos h j).le]

def normalizeAnchor := (rescale (V:=V) (anchor a))ᵀ

lemma anchor_op : Op (normalizeAnchor a) 1 := by
  apply op_of_gram (t:=1) _ zero_le_one (by norm_num)
  rw [one_smul,normalizeAnchor,transpose_transpose,rescale_gram _ (dimension a.ensemble.state)]
  conv_rhs => rw [← (slices a.ensemble.state).total]
  refine Dom.sum _ fun j _ v => ?_
  rw [anchor,transpose_mul,Measurement.symm,← Matrix.mul_assoc,Matrix.mul_assoc _ (points _),
    point_cov,quad_smul,inv_mul_eq_div]
  rw [div_le_iff₀' (height_pos (dimension a.ensemble.state) _)]
  simpa only [← quad_compress,Measurement.symm] using slices_bound a.ensemble.state j v

def filteredImage (L : Bin V → Mat (I × V)) := fun j => L j * filtered u a j

lemma image_weight (L : Bin V → Mat (I × V)) (h : ∀ j, Op (L j) 1) :
    Weighted μ (joinCols (filteredImage u a L)) := by
  intro x
  refine (sum_le_sum fun j _ => ?_).trans (weighted u a x)
  change vnorm ((L j * filtered u a j).col x)^2 ≤ vnorm ((filtered u a j).col x)^2
  rw [col_mul,vnorm_sq,vnorm_sq]
  exact (h j).small _

lemma image_bound (L : Bin V → Mat (I × V))
    (h : ∀ j,
      let R := Compression.block (u.prod a).ensemble.state (Second.test (u.prod a).ensemble.state) j
      Dom (L j*R*(L j)ᵀ) R) :
    let G := rescale (V:=V) (filteredImage u a L)
    Dom (ptr (G*Gᵀ)) (1:Mat V) := by
  let ρ := (u.prod a).ensemble.state
  have hd := dimension ρ.marginal
  dsimp only
  rw [rescale_gram _ hd]
  have he (f : Bin V → Mat (I × V)) : ptr (∑ j, f j) = ∑ j, ptr (f j) := by
    ext i k
    simp only [ptr,Matrix.sum_apply,of_apply]
    exact sum_comm
  rw [he]
  conv_rhs => rw [← (slices ρ.marginal).total]
  refine Dom.sum _ fun j _ => ?_
  rw [ptr_scale,filteredImage,transpose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (filtered u a j),filtered_cov]
  intro v
  rw [quad_smul,inv_mul_eq_div,div_le_iff₀' (height_pos hd _)]
  exact (ptr_dom (h j) v).trans (trace_le ρ j v)

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Single
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {X I H W Y V : Type} [Fintype X] [Fintype I] [Fintype H] [Fintype W] [Fintype Y]
  [Fintype V] {μ : Law X} {a : Signal μ V} {C : Mat V} {d b : ℝ}
  {A : Matrix (W × Y) (I × V) ℝ} {F : Matrix (W × Y) H ℝ} {G : Matrix (I × V) H ℝ}

def Single (F : Matrix (W × Y) H ℝ) (b : ℝ) : Prop :=
  ∀ w, hs2 (inspectFront F w) ≤ b * (w ⬝ᵥ w)

def assembly (F : Matrix (W × Y) H ℝ) (z : I × W → ℝ) : Matrix Y (I × H) ℝ :=
  Matrix.of fun y ih => inspectFront F (fun w => z (ih.1,w)) y ih.2

omit [Fintype Y] [Fintype V] in
lemma assembly_eq (F : Matrix (W × Y) H ℝ) (G : Matrix (I × V) H ℝ)
    (z : I × W → ℝ) (hd : 0 < d) :
    inspectFront (view d (d • (F*Gᵀ))) z = √d • assembly F z * (reflect Gᵀ)ᵀ := by
  have he : (√d)⁻¹ * d = √d :=
    by rw [inv_mul_eq_div,div_eq_iff (sqrt_pos.mpr hd).ne',mul_self_sqrt hd.le]
  ext i j
  simp only [inspectFront,view,fold,of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Fintype.sum_prod_type,transpose_apply,reflect,assembly,← mul_assoc (√d)⁻¹ d,he,
    Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun w _ => by ring

lemma Single.assembly_bound (h : Single F b) (z : I × W → ℝ) :
    hs2 (assembly F z) ≤ b * (z ⬝ᵥ z) := by
  simp only [hs2,assembly,of_apply,Fintype.sum_prod_type]
  rw [sum_comm,dotProduct,Fintype.sum_prod_type,Finset.mul_sum]
  exact sum_le_sum fun i _ => h (fun w => z (i,w))

lemma single [DecidableEq I] (h : Upper a C) (hd : 0 < d) (hf : Single F b)
    (hg : Dom (ptr (G*Gᵀ)) (1:Mat V))
    (he : A * ((1:Mat I) ⊗ₖ C) = d • (F*Gᵀ)) :
    Flat a (view d A) (d*b) := by
  intro z
  refine (h.front z).trans ?_
  rw [view_right,he,assembly_eq _ _ _ hd]
  have hh : Op (reflect Gᵀ) 1 := by
    apply reflect_op (t:=1) _ zero_le_one (by norm_num)
    rwa [one_smul,transpose_transpose]
  refine (hh.transpose.hs_right _).trans ?_
  rw [one_pow,one_mul,hs2_scale,sq_sqrt hd.le,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.assembly_bound _) hd.le

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Factorization
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

variable {X I V : Type} [Fintype X] [Fintype I] [Fintype V]
  [DecidableEq I] [DecidableEq V] {μ : Law X} (u : Signal μ I) (a : Signal μ V)
  {U : ℝ} {l : Outcome U}

lemma scalar_cancel {d h c : ℝ} (hd : 0 < d) (hh : 0 < h) :
    d * ((√h)⁻¹ * (c*h/d)) = c*√h := by
  have hs := sqrt_pos.mpr hh
  field_simp
  ring_nf
  rw [sq_sqrt hh.le]

lemma multiply_columns (L : Bin V → Mat (I × V))
    (h : ∀ j, L j * Compression.block (u.prod a).ensemble.state
      (Second.test (u.prod a).ensemble.state) j =
        limit (I:=I) l j • piece (u.prod a).ensemble.state l j) :
    let ρ := (u.prod a).ensemble.state
    level ρ l * ((1:Mat I) ⊗ₖ bucketRoot ρ.marginal) =
      (Fintype.card I:ℝ) •
        (joinCols (filteredImage u a L) * (marked u.v (normalizeAnchor a))ᵀ) := by
  intro ρ
  rw [weighted_sum,normalizeAnchor,rescale,anchored,join_product,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  dsimp only [filteredImage]
  rw [transpose_smul,Matrix.mul_smul,Matrix.mul_assoc,filtered_cov,h,
    smul_smul,smul_smul,mul_assoc]
  congr 1
  exact (scalar_cancel (Nat.cast_pos.mpr (dimension_first ρ))
    (height_pos (dimension ρ.marginal) j)).symm

lemma swap_columns (L : Bin V → Mat (I × V)) :
    joinCols (filteredImage u a L) * (marked u.v (normalizeAnchor a))ᵀ =
      rescale (V:=V) (filteredImage u a L) * (joinCols (filtered u a))ᵀ := by
  rw [normalizeAnchor,rescale,anchored,rescale,join_product,join_product]
  refine sum_congr rfl fun j _ => ?_
  rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul]

theorem factorization (hl : l ≠ 0) :
    let ρ := (u.prod a).ensemble.state
    let A := level ρ l * ((1:Mat I) ⊗ₖ bucketRoot ρ.marginal)
    ∃ F G : Matrix (I × V) (Bin V × X) ℝ,
      Weighted μ F ∧ Dom (ptr (G*Gᵀ)) (1:Mat V) ∧
      A = (Fintype.card I:ℝ) • (F * (marked u.v (normalizeAnchor a))ᵀ) ∧
      A = (Fintype.card I:ℝ) • (joinCols (filtered u a) * Gᵀ) := by
  intro ρ A
  have hh := piece_multiplier ρ hl
  dsimp only at hh
  choose L hop hm hg using hh
  have he := multiply_columns u a L hm
  refine ⟨_,_,image_weight u a L hop,image_bound u a L hg,he,?_⟩
  have hf := congrArg Matrix.transpose he
  simp only [transpose_mul,kron_trans,transpose_one,rootTranspose,level_symm,
    ← level_comm,swap_columns,transpose_smul,transpose_transpose] at hf
  exact hf

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Output
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I]

abbrev pack (I A : Type) : I × (A → I) ≃ (Option A → I) :=
  (Equiv.piOptionEquivProd (β:=fun _ : Option A => I)).symm

abbrev splitAtSet (I : Type) (S : Finset (Option A)) :
    I × (A → I) ≃ Words I S × Words I Sᶜ :=
  (pack I A).trans (cutWords I S)

def allSlots (v a : I → ℝ) : Option A → I → ℝ := Option.rec v (fun _ => a)

def tensor (A : Type) [Fintype A] (a : I → ℝ) := product (fun _ : A => a)

omit [Fintype I] in
lemma productSplit (z : A → I → ℝ) (S : Finset A) (f : A → I) :
    product z f = product (fun i : S => z i.val) (fun i => f i.val) *
      product (fun i : ↥Sᶜ => z i.val) (fun i => f i.val) := by
  simp only [product]
  rw [prod_coe_sort S (fun i => z i (f i)),prod_coe_sort Sᶜ (fun i => z i (f i)),prod_mul_prod_compl]

lemma split_prod (v a : I → ℝ) (S : Finset (Option A)) :
    push (splitAtSet I S) *ᵥ prodVec v (tensor A a) =
      prodVec (product (fun i : S => allSlots v a i.val))
        (product (fun i : ↥Sᶜ => allSlots v a i.val)) := by
  ext i
  obtain ⟨⟨k,f⟩,rfl⟩ := (splitAtSet I S).surjective i
  rw [push_apply,Equiv.symm_apply_apply]
  change v k * (∏ j, a (f j)) = _
  refine Eq.trans (b:=product (allSlots v a) (pack I A (k,f))) ?_ ?_
  · rw [product,Fintype.prod_option]
    rfl
  exact productSplit _ S _

lemma split_square (S : Finset (Option A)) (v a : I → ℝ)
    (hv : vnorm v = 1) (ha : vnorm a = 1) (H : Mat (Words I S)) :
    vnorm (((H ⊗ₖ (1:Mat (Words I Sᶜ))) * push (splitAtSet I S)) *ᵥ
      prodVec v (tensor A a)) =
      vnorm (H *ᵥ product (fun i : S => allSlots v a i.val)) := by
  rw [← mulVec_mulVec,split_prod,kron_prodVec,one_mulVec,vnorm_prod,product_norm]
  have he : ∏ i : ↥Sᶜ, vnorm (allSlots v a i.val) = 1 := by
    exact prod_eq_one fun i _ => by cases i.val <;> simp [allSlots,hv,ha]
  rw [he,mul_one]

lemma split_card (S : Finset (Option A)) :
    Fintype.card I * Fintype.card (A → I) =
      Fintype.card (Words I S) * Fintype.card (Words I Sᶜ) := by
  simpa only [Fintype.card_prod] using Fintype.card_congr (splitAtSet I S)

omit [Fintype A] in
lemma word_card (S : Finset A) :
    Fintype.card (Words I S) = Fintype.card I ^ S.card := by
  unfold Words
  rw [Fintype.card_fun,Fintype.card_coe]

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.SlotTest
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {A I W Y : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype W] [Fintype Y] [DecidableEq Y] (j : Option A)
  (w : Words I {j} → ℝ)

def readSlot (j : Option A) (w : Words I {j} → ℝ) (i : I) := w (fun _ => i)

def slotTest (j : Option A) (w : Words I {j} → ℝ) :=
  let M := push (splitAtSet I {j})
  Mᵀ * (projector w ⊗ₖ (1:Mat (Words I ({j}ᶜ : Finset (Option A))))) * M

omit [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] in
lemma read_eq (x : Option A → I) :
    w (fun i => x i.val) = readSlot j w (x j) := by
  unfold readSlot
  congr 1
  ext i
  rw [mem_singleton.mp i.property]

omit [Fintype A] [DecidableEq I] in
lemma read_sq :
    readSlot j w ⬝ᵥ readSlot j w = w ⬝ᵥ w := by
  let e : I ≃ Words I {j} :=
    ⟨fun i _ => i,fun z => z ⟨j,mem_singleton_self _⟩,fun _ => rfl,fun z =>
      funext fun i => congrArg z (Subtype.ext (mem_singleton.mp i.property).symm)⟩
  exact e.sum_comp fun z => w z * w z

lemma slot_entry (x y : I × (A → I)) :
    slotTest j w x y =
      readSlot j w (pack I A x j) * readSlot j w (pack I A y j) *
        (if ∀ k, k ≠ j → pack I A x k = pack I A y k then 1 else 0) := by
  have he : (splitAtSet I {j} x).2 = (splitAtSet I {j} y).2 ↔
      ∀ k, k ≠ j → pack I A x k = pack I A y k := by
    refine ⟨fun h k hk => congrFun h ⟨k,by simpa using hk⟩,fun h => ?_⟩
    exact funext fun k => h k.val (fun e => mem_compl.mp k.property (mem_singleton.mpr e))
  rw [slotTest]
  rw [mul_push_apply,push_perm,push_mul_apply,Equiv.symm_symm,kron_entry,
    Matrix.one_apply,if_congr he rfl rfl,projector,vecMulVec_apply]
  exact congrArg (· * _) (congrArg₂ (· * ·) (read_eq j w (pack I A x)) (read_eq j w (pack I A y)))

lemma slot_left (w : Words I ({none} : Finset (Option A)) → ℝ) :
    slotTest none w = projector (readSlot none w) ⊗ₖ (1:Mat (A → I)) := by
  ext x y
  have he : (∀ k, k ≠ (none:Option A) → pack I A x k = pack I A y k) ↔ x.2 = y.2 := by
    refine ⟨fun h => funext fun k => h (some k) (by simp),fun h k hk => ?_⟩
    cases k with
    | none => simp at hk
    | some i => exact congrFun h i
  rw [slot_entry,kron_entry,Matrix.one_apply,if_congr he rfl rfl]
  rfl

lemma slot_right (a : A) (w : Words I {some a} → ℝ) :
    ∃ F : Mat (A → I), slotTest (some a) w = (1:Mat I) ⊗ₖ F := by
  let v := readSlot (some a) w
  refine ⟨Matrix.of fun x y =>
    v (x a) * v (y a) * (if ∀ k, k ≠ a → x k = y k then 1 else 0),?_⟩
  ext x y
  have he : (∀ k, k ≠ some a → pack I A x k = pack I A y k) ↔
      x.1 = y.1 ∧ ∀ k, k ≠ a → x.2 k = y.2 k := by
    refine ⟨fun h => ⟨h none (by simp),fun k hk => h (some k) (by simpa using hk)⟩,
      fun h k hk => ?_⟩
    cases k with
    | none => exact h.1
    | some i => exact h.2 i (by simpa using hk)
  rw [slot_entry,kron_entry,Matrix.one_apply,if_congr he rfl rfl]
  by_cases h : x.1 = y.1
  · simp only [h,true_and,ite_true,one_mul]
    rfl
  simp [h]

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Mixture
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {X A I : Type} [Fintype X] [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  {μ : Law X} {k : ℝ} (u : Signal μ I) (S : Finset (Option A))

def axis (i : I) (j : I) : ℝ := if i = j then 1 else 0

lemma axis_unit (i : I) : vnorm (axis i) = 1 := by
  simp [vnorm,dotProduct,axis]

def entries (i : I) (x : X) (j : S) := allSlots (axis i) (u.v x) j.val

def listed (i : I) (j : S) : Mat I :=
  if j.val = none then projector (axis i) else second μ u.v

def mixed (j : S) : Mat I :=
  if j.val = none then (1/(Fintype.card I:ℝ)) • (1:Mat I) else second μ u.v

omit [Fintype A] [DecidableEq A] in
lemma listed_independent (i : I) :
    ScaleCuts.independent μ (entries u S i) = tensorMap (listed u S i) := by
  ext v w
  simp only [ScaleCuts.independent,tensorMap,of_apply]
  refine prod_congr rfl fun j _ => ?_
  unfold entries listed
  cases j.val with
  | none => simp [allSlots,projector,vecMulVec_apply,Law.E_const]
  | some b => simp [allSlots,second,Matrix.sum_apply,projector,vecMulVec_apply,Law.E]

omit [Fintype A] [DecidableEq A] in
lemma listed_eq (i : I) (j : S) (h : j.val ≠ none) :
    listed u S i j = mixed u S j := by simp [listed,mixed,h]

omit [Fintype A] [DecidableEq A] in
lemma sum_listed :
    ∑ i, ScaleCuts.independent μ (entries u S i) =
      (Fintype.card I:ℝ) • tensorMap (mixed u S) := by
  simp_rw [listed_independent]
  have hd := PowersBlocks.Second.dimension u.ensemble.state
  by_cases hm : none ∈ S
  · let j : S := ⟨none,hm⟩
    ext v w
    have he (i : I) : ∏ k, listed u S i k (v k) (w k) =
        listed u S i j (v j) (w j) *
          ∏ k ∈ ({j}ᶜ : Finset S), mixed u S k (v k) (w k) := by
      rw [Fintype.prod_eq_mul_prod_compl j]
      congr 1
      refine prod_congr rfl fun k hk => ?_
      have hn : k ≠ j := by simpa using hk
      rw [listed_eq u S i k (fun h => hn (Subtype.ext h))]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,tensorMap,of_apply,he,
      ← Finset.sum_mul]
    rw [Fintype.prod_eq_mul_prod_compl j (fun k => mixed u S k (v k) (w k)),← mul_assoc]
    congr 1
    simp [listed,mixed,j,projector,vecMulVec_apply,axis,Matrix.one_apply,eq_comm,mul_ite,
      Nat.cast_ne_zero.mpr hd.ne']
  · have he (i : I) : listed u S i = mixed u S :=
      funext fun j => listed_eq u S i j (fun h => hm (h ▸ j.property))
    simp only [he,sum_const,card_univ,Nat.cast_smul_eq_nsmul]

omit [Fintype A] in
lemma mixed_dom (h : u.ensemble.Isotropic 2) :
    Dom (tensorMap (mixed u S))
      (((2/(Fintype.card I:ℝ))^S.card) • (1:Mat (Words I S))) := by
  have hp (j : S) : (mixed u S j).PosSemidef := by
    unfold mixed
    split
    · exact PosSemidef.one.smul (by positivity)
    exact second_psd _ _
  have hu (j : S) : Dom (mixed u S j) ((2/(Fintype.card I:ℝ)) • (1:Mat I)) := by
    unfold mixed
    split
    · intro v
      rw [quad_smul,quad_smul,quad_one]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (dot_nn _)
    intro v
    rw [quad_smul,quad_one]
    exact (iso_spread h).quad _
  have he := tensorMap_mono hp (fun _ => PosSemidef.one.smul (by positivity)) hu
  rw [tensorMap_smul,tensorMap_one,prod_const,card_univ,Fintype.card_coe] at he
  exact he

omit [Fintype A] [DecidableEq A] in
lemma entries_unit (i : I) (x : X) (hx : 0 < μ x) (j : S) :
    vnorm (entries u S i x j) ≤ 1 := by
  unfold entries
  cases j.val <;> simp [allSlots,axis_unit,norm_unit u x hx]

omit [Fintype A] [DecidableEq A] in
lemma entries_scalar (h : Scalar μ k 1 u.v) (i : I) (j : S) :
    Scalar μ k 1 (fun x => entries u S i x j) := by
  unfold entries
  cases j.val with
  | some => exact h
  | none =>
    intro F _ r hr
    simp only [allSlots,Law.E_const,sub_self,abs_zero,not_lt_of_ge hr.le,Law.prob,
      ite_false,sum_const_zero]
    positivity

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Probe
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

variable {X I V Z : Type} [Fintype X] [Fintype I] [Fintype V] [Fintype Z]
  [DecidableEq I] [DecidableEq V] {μ : Law X} (a : Signal μ V)

lemma root_tensor :
    let C := (1:Mat I) ⊗ₖ bucketRoot a.ensemble.state
    Dom (C*Cᵀ) ((4:ℝ) • ((1:Mat I) ⊗ₖ second μ a.v) +
      (1/(Fintype.card V:ℝ)) • (1:Mat (I × V))) := by
  dsimp only
  rw [kron_trans,transpose_one,← mul_kronecker_mul,Matrix.one_mul]
  have hp : (bucketRoot a.ensemble.state * (bucketRoot a.ensemble.state)ᵀ).PosSemidef :=
    by simpa only [transpose_transpose] using gram_psd (bucketRoot a.ensemble.state)ᵀ
  have he := kron_dom (PosSemidef.one : (1:Mat I).PosSemidef) hp PosSemidef.one
    ((a.ensemble.state.psd.smul (by norm_num : (0:ℝ) ≤ 4)).add
      (PosSemidef.one.smul (by positivity : (0:ℝ) ≤ 1/(Fintype.card V:ℝ))))
    (Dom.refl _) (rootUpper a.ensemble.state)
  rw [kronecker_add,kronecker_smul,kronecker_smul,one_kronecker_one] at he
  exact he

omit [DecidableEq V] in
lemma axis_full :
    (1:Mat I) ⊗ₖ second μ a.v =
      ∑ i : I, second μ (fun x => prodVec (axis i) (a.v x)) := by
  ext p q
  simp only [kron_entry,second,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    projector,vecMulVec_apply,prodVec]
  rw [sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp [axis,Matrix.one_apply,ite_mul,mul_ite,eq_comm]

lemma probe (M : Matrix Z (I × V) ℝ) :
    hs2 (M * ((1:Mat I) ⊗ₖ bucketRoot a.ensemble.state)) ≤
      4 * (∑ i : I, μ.E (fun x => vnorm (M *ᵥ prodVec (axis i) (a.v x))^2)) +
      (1/(Fintype.card V:ℝ)) * hs2 M := by
  have hh := (root_tensor (I:=I) a).pair (gram_psd M)
  rw [Matrix.add_mul,trace_add,Matrix.smul_mul,trace_smul,smul_eq_mul,Matrix.smul_mul,
    trace_smul,smul_eq_mul,Matrix.one_mul,← hs2_tr,trace_mul_comm _ (Mᵀ*M),
    trace_mul_comm _ (Mᵀ*M),axis_full,Matrix.mul_sum,trace_sum] at hh
  rw [hs2_trace,transpose_mul,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,Matrix.mul_assoc (Mᵀ*M)]
  simp only [vnorm_sq,← quad_gram,trace_second]
  exact hh

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Many
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleCuts
variable {X A I V : Type} [Fintype X] [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype V] {μ : Law X} {k D C ε t δ : ℝ} {u : Signal μ I} {S : Finset (Option A)}
  {L : ℕ}

lemma compare_energy {F : X → V → ℝ} {H R Δ : Mat V}
    (h : Dom (second μ F) (t • R + Δ)) (hh : Op H 1)
    (hd : Δ.PosSemidef) (ht : Δ.trace ≤ δ) :
    μ.E (fun x => vnorm (H *ᵥ F x)^2) ≤ t * (R * (Hᵀ*H)).trace + δ := by
  have hu := h.pair (gram_psd H)
  rw [trace_mul_comm,Matrix.add_mul,trace_add,Matrix.smul_mul,trace_smul,smul_eq_mul] at hu
  have he := hh.gram_dom.pair hd
  rw [trace_mul_comm,one_pow,one_smul,Matrix.one_mul] at he
  simp only [vnorm_sq,← quad_gram,trace_second]
  exact hu.trans (add_le_add le_rfl (he.trans ht))

structure ManyParams (I : Type) [Fintype I] (j : ℕ) (k D ε : ℝ) (L : ℕ) : Prop where
  base : 2 ≤ k
  size : 1 ≤ D
  pos : 0 < ε
  small : ε ≤ 1
  room : (2+D+j+1+log (2/ε))^L ≤ log k
  output : (Fintype.card I:ℝ)^j ≤ k^D

def coeff (C D : ℝ) (j : ℕ) := 2*(multiplier C D 1)^(2*j)

omit [Fintype A] in
lemma marked_many (g : ManyParams I S.card k D ε L)
    (hm : Multi C L) (hc : Scalar μ k 1 u.v) (i : I)
    {H : Mat (Words I S)} (h : Op H 1) :
    μ.E (fun x => vnorm (H *ᵥ product (entries u S i x))^2) ≤
      coeff C D S.card * (ScaleCuts.independent μ (entries u S i) * (Hᵀ*H)).trace +
        2*ε^2 := by
  have hx : (Fintype.card (Words I S):ℝ) ≤ k^D := by
    rw [word_card,Nat.cast_pow]
    exact g.output
  have room : (2+D+Fintype.card S+1/(1:ℝ)+log (2/ε))^L ≤ log k := by
    simpa only [Fintype.card_coe,div_one] using g.room
  have hq := hm (X:=X) (I:=↥S) (U:=fun _ => I) g.base g.size
    (by norm_num : (0:ℝ) < 1) le_rfl g.pos g.small room
  have eq : (fun i j : S => Classical.propDecidable (i=j)) = (inferInstance : DecidableEq S) :=
    Subsingleton.elim _ _
  rw [eq] at hq
  obtain ⟨Δ,hd,ht,hr⟩ := hq hx μ (entries u S i) (entries_unit u S i) (entries_scalar u S hc i)
  rw [Fintype.card_coe] at hr
  exact compare_energy (H:=H) hr h hd ht

omit [Fintype A] in
theorem many (g : ManyParams I S.card k D ε L)
    (hm : Multi C L) (hc : Scalar μ k 1 u.v) (hu : u.ensemble.Isotropic 2)
    {H : Mat (Words I S)} (h : Op H 1) :
    ∑ i, μ.E (fun x => vnorm (H *ᵥ product (entries u S i x))^2) ≤
      (Fintype.card I:ℝ) *
        (coeff C D S.card * (2/(Fintype.card I:ℝ))^S.card * hs2 H + 2*ε^2) := by
  refine (sum_le_sum (s:=univ) fun i _ => marked_many g hm hc i h).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum,← trace_sum,← Matrix.sum_mul,
    sum_listed,Matrix.smul_mul,trace_smul,smul_eq_mul,sum_const,nsmul_eq_mul,
    card_univ,mul_add,mul_left_comm,mul_assoc (coeff _ _ _)]
  have ht := (mixed_dom u S hu).pair (gram_psd H)
  rw [Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul,← hs2_tr] at ht
  gcongr
  unfold coeff multiplier
  positivity

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Selected
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

open ScaleCuts
variable {X I V W Y : Type} [Fintype X] [Fintype I] [Fintype V] [Fintype W] [Fintype Y]
  [DecidableEq I] [DecidableEq V] {μ : Law X} {u : Signal μ I}
  {m L : ℕ} {k D C P ε δ b : ℝ} {U : ℝ} {l : Outcome U}

lemma view_test (a : Signal μ V) (M : Matrix (W × Y) (I × V) ℝ)
    (H : Mat W) (hl : exp (score l) ≤ P) :
    let ρ := (u.prod a).ensemble.state
    let d := (Fintype.card I:ℝ)
    let T := view d (M * level ρ l)
    μ.E (fun x => vnorm (project ((1:Mat I) ⊗ₖ H) T *ᵥ a.v x)^2) ≤
      P^2 * hs2 (((H ⊗ₖ (1:Mat Y)) * M) *
        ((1:Mat I) ⊗ₖ bucketRoot a.ensemble.state)) / d := by
  intro ρ d T
  refine ((root_cov u a).energy _ _).trans ?_
  rw [view_left,view_hs _ (Nat.cast_nonneg _),Matrix.mul_assoc M,level_comm,
    ← Matrix.mul_assoc M,← Matrix.mul_assoc,← Matrix.mul_assoc,second_marginal]
  exact div_le_div_of_nonneg_right (((level_op ρ l).mono hl).hs_right _) (Nat.cast_nonneg _)

def plainOne (A : Type) : Mat A := 1

lemma plainOne_eq (A : Type) [DecidableEq A] : plainOne A = 1 := by
  ext i j
  by_cases h : i = j <;> simp [plainOne,Matrix.one_apply,h]

abbrev selection (I : Type) [Fintype I] (S : Finset (Option (Fin m)))
    (H : Mat (Words I S)) :=
  (H ⊗ₖ plainOne (Words I Sᶜ)) * push (splitAtSet I S)

variable {S : Finset (Option (Fin m))}

omit [DecidableEq I] in
lemma selected_hs (H : Mat (Words I S)) :
    hs2 (selection I S H) = hs2 H * Fintype.card (Words I Sᶜ) := by
  have he := push_gram (splitAtSet I S).symm.injective
  rw [← push_perm,transpose_transpose] at he
  rw [selection,plainOne_eq,hs2_right he,hs2_tr,kron_trans,transpose_one,← mul_kronecker_mul,
    Matrix.one_mul,trace_kronecker,trace_one,hs2_tr]

lemma selected_mean (H : Mat (Words I S)) (u : Signal μ I) (i : I) :
    μ.E (fun x => vnorm (selection I S H *ᵥ prodVec (axis i) ((u.copies m).v x))^2) =
      μ.E (fun x => vnorm (H *ᵥ product (entries u S i x))^2) := by
  rw [selection,plainOne_eq]
  refine μ.E_congr fun x hx => ?_
  change vnorm (_ *ᵥ prodVec (axis i) (tensor (Fin m) (u.v x)))^2 = _
  rw [← mulVec_mulVec,split_prod,kron_prodVec,one_mulVec,vnorm_prod,product_norm]
  have he : ∏ j : ↥Sᶜ, vnorm (allSlots (axis i) (u.v x) j.val) = 1 := by
    exact prod_eq_one fun j _ => by cases j.val <;> simp [allSlots,axis_unit,norm_unit u x hx]
  rw [he,mul_one]
  rfl

def gain (C D : ℝ) (j : ℕ) := 4 * coeff C D j * 2^j + 1

lemma arithmetic {d v w y x B t ε : ℝ} {j : ℕ}
    (hd : 0 < d) (hv : 0 < v) (he : d*v = w*y) (hw : w = d^j)
    (ht : t ≤ d*(B*(2/d)^j*x+2*ε^2)) :
    4*t+1/v*(x*y) ≤ d*((4*B*2^j+1)/d^j*x+8*ε^2) := by
  have hy : y = d*v/d^j := by
    rw [eq_div_iff (by positivity),mul_comm,he,hw]
  rw [hy]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num)) le_rfl) ?_
  rw [div_pow]
  field_simp
  exact le_of_eq (by ring)

lemma selected_probe (g : ManyParams I S.card k D ε L)
    (hm : Multi C L) (hc : Scalar μ k 1 u.v) (hu : u.ensemble.Isotropic 2)
    {H : Mat (Words I S)} (h : Op H 1) :
    let d := (Fintype.card I:ℝ)
    hs2 (selection I S H * ((1:Mat I) ⊗ₖ bucketRoot (u.copies m).ensemble.state)) ≤
      d*(gain C D S.card/d^S.card * hs2 H + 8*ε^2) := by
  intro d
  refine (probe (u.copies m) (selection I S H)).trans ?_
  simp_rw [selected_mean,selected_hs]
  refine arithmetic (w:=(Fintype.card (Words I S):ℝ)) (Nat.cast_pos.mpr (dimension u.ensemble.state))
    (Nat.cast_pos.mpr (dimension (u.copies m).ensemble.state)) ?_ ?_ (many g hm hc hu h)
  · unfold d
    exact_mod_cast split_card (I:=I) S
  unfold d
  exact_mod_cast word_card (I:=I) S

def program (u : Signal μ I) (S : Finset (Option (Fin m))) (l : Outcome U) :=
  view (Fintype.card I:ℝ)
    (push (splitAtSet I S) * level (u.prod (u.copies m)).ensemble.state l)

lemma coarse (g : ManyParams I S.card k D ε L)
    (hm : Multi C L) (hc : Scalar μ k 1 u.v) (hu : u.ensemble.Isotropic 2)
    (hl : exp (score l) ≤ P)
    (hb : P^2 * (gain C D S.card / (Fintype.card I:ℝ)^S.card) ≤ b/2)
    (he : P^2 * (8*ε^2) ≤ δ^2/4) :
    Coarse (u.copies m) (program u S l) b δ := by
  intro H hH
  let d := (Fintype.card I:ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr (dimension u.ensemble.state)
  have hv := view_test (u:=u) (u.copies m) (push (splitAtSet I S)) H hl
  have hp := selected_probe g hm hc hu hH
  dsimp only at hv hp
  refine hv.trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (sq_nonneg P)) hd.le).trans ?_
  rw [← mul_assoc,mul_right_comm,mul_div_cancel_right₀ _ hd.ne',mul_add,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right hb (hs2_nn _)) he

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Pinch
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

variable {X I V W Y Z : Type} [Fintype X] [Fintype I] [Fintype V]
  [Fintype W] [Fintype Y] [Fintype Z] [DecidableEq I] [DecidableEq V] {μ : Law X}
  (ρ : State (I × V))

def pinch := ∑ j, Compression.block ρ (Second.test ρ) j

omit [DecidableEq I] in
lemma pinched_slices (ξ : State V) :
    ∑ j, (slices ξ).F j * ξ.A * (slices ξ).F j = ξ.A := by
  have he (j : Bin V) : (slices ξ).F j * ξ.A = ξ.A * (slices ξ).F j := by
    rw [← PowersBlocks.Spectrum.ofState_mat ξ]
    let s := PowersBlocks.Spectrum.ofState ξ
    change s.rot _ * s.rot _ = s.rot _ * s.rot _
    rw [s.rot_mul,s.rot_mul]
    exact congrArg s.rot (funext fun _ => mul_comm _ _)
  simp only [he,Matrix.mul_assoc,Measurement.idem,← Matrix.mul_sum,Measurement.total,
    Matrix.mul_one]

lemma pinch_ptr : ptr (pinch ρ) = ptr ρ.A := by
  have he (j : Bin V) :
      ptr (Compression.block ρ (Second.test ρ) j) =
        (slices ρ.marginal).F j * ρ.marginal.A * (slices ρ.marginal).F j := by
    let Q := (slices ρ.marginal).F j
    change ptr (embedMat Q * ρ.A * embedMat Q) = Q * ptr ρ.A * Q
    apply ip_ext
    intro M
    rw [ip,ip,← trace_embed,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,
      ← embed_mul,← embed_mul,trace_embed,← Matrix.mul_assoc,trace_mul_cycle Mᵀ,← Matrix.mul_assoc]
  have hp : ptr (pinch ρ) = ∑ j, ptr (Compression.block ρ (Second.test ρ) j) := by
    ext i k
    simp only [ptr,pinch,Matrix.sum_apply,of_apply]
    exact sum_comm
  rw [hp]
  simp only [he,pinched_slices]
  rfl

lemma pinch_left (A : Mat I) :
    (((A ⊗ₖ (1:Mat V))*pinch ρ).trace) = ((A ⊗ₖ (1:Mat V))*ρ.A).trace := by
  let P := Second.test ρ
  let M := A ⊗ₖ (1:Mat V)
  have he (j : Bin V) : P.F j * M = M * P.F j := by
    change embedMat ((slices ρ.marginal).F j) * M = M * embedMat _
    rw [← lift_eq]
    unfold M
    rw [← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.one_mul,
      Matrix.mul_one,Matrix.mul_one]
  have hh (j : Bin V) :
      (M * Compression.block ρ P j).trace = (M * P.F j * ρ.A).trace := by
    rw [Compression.block,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm _ (P.F j),
      ← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.mul_assoc M (P.F j) (P.F j),P.idem]
  change (M * ∑ j, Compression.block ρ P j).trace = (M * ρ.A).trace
  rw [Matrix.mul_sum,trace_sum]
  simp only [hh,← trace_sum,← Matrix.sum_mul,← Matrix.mul_sum,P.total,Matrix.mul_one]

lemma pinch_right (A : Mat V) :
    ((((1:Mat I) ⊗ₖ A)*pinch ρ).trace) = (((1:Mat I) ⊗ₖ A)*ρ.A).trace := by
  rw [lift_eq,trace_embed,trace_embed,pinch_ptr]

lemma pinched_cov (u : Signal μ I) (a : Signal μ V) :
    joinCols (filtered u a) * (joinCols (filtered u a))ᵀ = pinch (u.prod a).ensemble.state := by
  rw [join_product]
  exact sum_congr rfl fun j _ => filtered_cov u a j

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.SlotTrace
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

variable {A I W Y V : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype W] [Fintype Y] [Fintype V] [DecidableEq Y]

lemma inspection (F : Matrix (W × Y) V ℝ) (w : W → ℝ) :
    hs2 (inspectFront F w) = (((projector w) ⊗ₖ (1:Mat Y))*(F*Fᵀ)).trace := by
  let T := CubeJets.inject w (1:Mat Y)
  have he : inspectFront F w = Tᵀ * F := by
    ext i v
    simp [T,inspectFront,Matrix.mul_apply,Fintype.sum_prod_type,CubeJets.inject,
      Matrix.one_apply,mul_ite,ite_mul]
  have ht : T*Tᵀ = projector w ⊗ₖ (1:Mat Y) := by
    ext i j
    simp [T,CubeJets.inject,Matrix.mul_apply,Matrix.one_apply,projector,vecMulVec_apply,
      mul_ite,ite_mul,eq_comm]
  rw [he,← ht,hs2_trace,transpose_mul,transpose_transpose,← Matrix.mul_assoc,trace_mul_cycle]
  simp only [Matrix.mul_assoc]

variable (j : Option A) (w : Words I {j} → ℝ)

lemma slot_inspect (F : Matrix (I × (A → I)) V ℝ) :
    hs2 (inspectFront (push (splitAtSet I {j}) * F) w) =
      (slotTest j w * (F*Fᵀ)).trace := by
  rw [inspection,slotTest,transpose_mul,← Matrix.mul_assoc,← Matrix.mul_assoc _ Fᵀ,trace_mul_cycle]
  simp only [Matrix.mul_assoc]

lemma slot_pinch (ρ : State (I × (A → I))) :
    (slotTest j w * pinch ρ).trace = (slotTest j w * ρ.A).trace := by
  cases j with
  | none => rw [slot_left,pinch_left]
  | some i =>
    obtain ⟨L,hL⟩ := slot_right i w
    rw [hL,pinch_right]

lemma slot_quad (v : I → ℝ) (h : vnorm v = 1) :
    quad (slotTest j w) (prodVec v (tensor A v)) = (v ⬝ᵥ readSlot j w)^2 := by
  rw [slotTest,quad_compress,split_prod]
  let f : Option A → I → ℝ := allSlots v v
  have hf (i) : f i = v := by cases i <;> rfl
  let x : Words I {j} → ℝ := product (fun i : ↥({j}:Finset (Option A)) => f i.val)
  let y : Words I ({j}ᶜ : Finset (Option A)) → ℝ :=
    product (fun i : ↥({j}ᶜ:Finset (Option A)) => f i.val)
  have hy : y ⬝ᵥ y = 1 := by
    rw [← vnorm_sq,show vnorm y = _ from product_norm (fun i : ↥({j}ᶜ:Finset (Option A)) => f i.val)]
    simp [hf,h]
  have hx : w ⬝ᵥ x = v ⬝ᵥ readSlot j w := by
    let e : I ≃ Words I {j} :=
      ⟨fun i _ => i,fun z => z ⟨j,mem_singleton_self _⟩,fun _ => rfl,fun z =>
        funext fun i => congrArg z (Subtype.ext (mem_singleton.mp i.property).symm)⟩
    rw [dotProduct,← e.sum_comp]
    refine sum_congr rfl fun i _ => ?_
    have hx : x (e i) = v i := by
      simp [x,product,e,hf]
    rw [hx,mul_comm]
    rfl
  have hp : quad (projector w ⊗ₖ (1:Mat (Words I ({j}ᶜ : Finset (Option A))))) (prodVec x y) =
      quad (projector w) x * (y ⬝ᵥ y) := by
    rw [quad,kron_prodVec,one_mulVec,quad]
    simp only [prodVec,dotProduct,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  refine hp.trans ?_
  rw [hy,mul_one,quad_projector,hx]

variable {X : Type} [Fintype X] {μ : Law X} {m : ℕ}
  {u : Signal μ I} {S : Finset (Option (Fin m))}

lemma slot_bound (h : u.ensemble.Isotropic 2) (hs : S.card = 1) :
    Single (push (splitAtSet I S) * joinCols (filtered u (u.copies m))) (2/Fintype.card I) := by
  obtain ⟨i,rfl⟩ := card_eq_one.mp hs
  intro z
  rw [slot_inspect,pinched_cov,slot_pinch,← Ensemble.mean_test]
  have hu := iso_spread h (readSlot i z)
  rw [read_sq] at hu
  refine le_trans (le_of_eq ?_) hu
  refine μ.E_congr fun x hx => ?_
  exact slot_quad i z _ (norm_unit u x hx)

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Program
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

open ScaleCuts
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {μ : Law X}
  {u : Signal μ I} {m L : ℕ} {U P r t k D R C : ℝ} {l : Outcome U} {S : Finset (Option (Fin m))}

lemma program_op (u : Signal μ I) (S : Finset (Option (Fin m))) (hl : exp (score l) ≤ P) :
    Op (program u S l) P := by
  have hd : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr (dimension u.ensemble.state)
  exact view_op ((Op.push (splitAtSet I S).injective).on_left ((level_op _ _).mono hl))
    hd le_rfl

lemma program_row (u : Signal μ I) (hl : exp (score l) ≤ P)
    (hr : (Fintype.card I:ℝ)^S.card * P^2 ≤ r*Fintype.card I) :
    RowCap (program u S l) r := by
  refine view_cap ((Op.push (splitAtSet I S).injective).on_left ((level_op _ _).mono hl))
    (Nat.cast_pos.mpr (dimension u.ensemble.state)) ?_
  rw [word_card,Nat.cast_pow]
  exact hr

theorem program_flat (hu : u.ensemble.Isotropic 2) (hl : l ≠ 0) (hs : S.card = 1) :
    Flat (u.copies m) (program u S l) 2 := by
  let a := u.copies m
  let d := (Fintype.card I:ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr (dimension u.ensemble.state)
  obtain ⟨F,G,_,hg,_,he⟩ := factorization u a hl
  rw [← plainOne_eq] at hg
  have hx := single (d:=d) (A:=push (splitAtSet I S) * level (u.prod a).ensemble.state l)
    (root_cov u a) hd (slot_bound hu hs) hg (by
      rw [Matrix.mul_assoc,he,Matrix.mul_smul,← Matrix.mul_assoc])
  have hd' : d * (2/(Fintype.card I:ℝ)) = 2 := by change d * (2/d) = 2; field_simp
  rwa [hd'] at hx

theorem program_energy (hu : u.ensemble.Isotropic 2) (hl : l ≠ 0)
    {J : Mat (I × Words I S)} (h : Window J t)
    (g : PencilParams I (Words I S) (Fintype.card I) k t D R L)
    (hop : Operator C L) (hc : Scalar μ k 1 u.v) :
    μ.E (fun x => vnorm (project J (program u S l) *ᵥ (u.copies m).v x)^2) ≤
      (2*multiplier C D 1)^2 + (Fintype.card I:ℝ) * exp (-(k^(1/2:ℝ))) := by
  let a := u.copies m
  have hd : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr (dimension u.ensemble.state)
  obtain ⟨F,G,hf,_,he,_⟩ := factorization u a hl
  refine h.energy g hop hc (iso_spread hu) (by positivity) (by exact le_of_eq (by field_simp))
    (hf.comp (Op.push (splitAtSet I S).injective)) (root_cov u a) hd (anchor_op a) ?_
  rw [Matrix.mul_assoc,he,Matrix.mul_smul,← Matrix.mul_assoc]

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Deviation
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleSigns
variable {X V S : Type} [Fintype X] [Fintype V] [Fintype S]
  {μ ν : Law X} {a : Signal μ V} {k c r : ℝ} {A : Mat V} {F : S → Mat V} {p : ℕ}

lemma changed_square (hk : 2 ≤ k) (hl : 384 ≤ log k) (hs : Scalar μ k 1 a.v)
    (hg : Change μ ν (k^(1/2:ℝ))) (h : Op A r) :
    ν.E (fun x => (test A a.v a.v x - μ.E (test A a.v a.v))^2) ≤ 4*k^(-(1/6:ℝ)) * r^2 := by
  have hu := unit a
  have hm : Mixed μ k 1 a.v a.v := hs
  have ht := mixed_abs hk (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (by norm_num; exact hl) hu hu hm
    (show Change μ ν (k^(1-(1/2:ℝ))) by norm_num; exact hg) h
  have hh := (μ.abs_E_le _).trans (μ.E_le_of_forall_le (test_bound h hu hu))
  have hr := h.nn
  calc
    _ ≤ ν.E (fun x => 2*r*|test A a.v a.v x - μ.E (test A a.v a.v)|) := by
      refine ν.E_mono fun x hx => ?_
      rw [← sq_abs,sq]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
        (by linarith only [hh,test_bound h hu hu x (hg.ac x hx)])) (abs_nonneg _)
    _ ≤ _ := by
      rw [Law.E_mul_left]
      rw [show -(1/2)/3 = -(1/6:ℝ) by ring] at ht
      exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*r)).trans_eq (by ring)

lemma changed_energy (μ ν : Law X) (F : S → Mat V) (u : X → V → ℝ) :
    let f := fun x => ScaleSigns.block F (u x) (u x)
    ν.E (fun x => vnorm (f x - mean μ f)^2) =
      (signs S).E (fun b =>
        ν.E (fun x => (test (series F b) u u x - μ.E (test (series F b) u u))^2)) := by
  dsimp only
  simp only [sign_energy,sub_dotProduct,mean_dot,block_dot]
  rw [Law.E_comm]
  rfl

theorem changed_variance (hk : 2 ≤ k) (hl : 384 ≤ log k) (hs : Scalar μ k 1 a.v)
    (hg : Change μ ν (k^(1/2:ℝ))) (hc : 0 < c)
    (hf : SquareSum F c) (ht : SquareSum (fun s => (F s)ᵀ) c)
    (hp : 1 ≤ p) (hi : (Fintype.card V : ℝ) + Fintype.card V ≤ 4^p) :
    let f := fun x => ScaleSigns.block F (a.v x) (a.v x)
    ν.E (fun x => vnorm (f x - mean μ f)^2) ≤ 128*p*c*k^(-(1/6:ℝ)) := by
  obtain ⟨B,hb,he⟩ := khintchine hc hf ht hp hi
  dsimp only
  rw [changed_energy]
  calc
    _ ≤ (signs S).E (fun b => 4*k^(-(1/6:ℝ)) * B b) := by
      refine Law.E_mono _ fun b _ => ?_
      simpa only [Real.sq_sqrt (hb b).1] using changed_square hk hl hs hg (hb b).2
    _ ≤ _ := by
      have : 0 < k := by linarith
      rw [Law.E_mul_left]
      exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*k^(-(1/6:ℝ)))).trans_eq (by ring)

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Restore
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {I W Y V : Type} [Fintype I] [Fintype W] [Fintype Y] [Fintype V]
  {d P R t : ℝ} {J : Mat (I × W)} {T : Matrix ((I × W) × Y) V ℝ}

def aligned (T : Matrix ((I × W) × Y) V ℝ) : Matrix V (I × W × Y) ℝ :=
  Matrix.of fun v iwy => T ((iwy.1,iwy.2.1),iwy.2.2) v

omit [Fintype I] [Fintype W] [Fintype Y] in
lemma aligned_gram : (aligned T)ᵀ * aligned T =
    pull (Equiv.prodAssoc I W Y).symm (T*Tᵀ) := rfl

omit [Fintype W] [Fintype Y] in
lemma aligned_ptr :
    ptr (pull (Equiv.prodAssoc I W Y).symm (J ⊗ₖ (1:Mat Y))) = ptr J ⊗ₖ 1 := by
  ext i j
  simp only [ptr,pull,via,submatrix_apply,of_apply,kron_entry,Finset.sum_mul]
  rfl

variable [DecidableEq W]

lemma Window.dom (h : Window J t) (ht : Op T P) :
    Dom (project J T * (project J T)ᵀ) (P^2 • (J ⊗ₖ (1:Mat Y))) := by
  have hd := ht.transpose.gram_dom.compress (J ⊗ₖ (1:Mat Y))
  rw [transpose_transpose,kron_trans,h.symm,transpose_one,Matrix.mul_smul,Matrix.mul_one,
      Matrix.smul_mul,← mul_kronecker_mul,h.square,Matrix.one_mul] at hd
  rw [project,transpose_mul,kron_trans,h.symm,transpose_one]
  simpa only [Matrix.mul_assoc] using hd

lemma Window.unfolded (h : Window J t) (ht : Op T P) (hn : 0 ≤ t) :
    Dom (ptr ((aligned (project J T))ᵀ * aligned (project J T)))
      ((P^2*t) • (1:Mat (W × Y))) := by
  rw [aligned_gram]
  refine (ptr_dom (dom_pull _ (h.dom ht))).trans ?_
  have hj : J.PosSemidef := by
    simpa only [h.symm,h.square] using gram_psd J
  have hh := kron_dom (ptr_psd hj) (PosSemidef.one : (1:Mat Y).PosSemidef)
    (PosSemidef.one.smul hn) PosSemidef.one h.traced (Dom.refl _)
  rw [smul_kronecker,one_kronecker_one] at hh
  rw [pull_smul,ptr_scale,aligned_ptr,← smul_smul]
  exact hh.scale (sq_nonneg _)

lemma Window.restore (h : Window J t) (ht : Op T P) (hn : 0 ≤ t) (hd : 0 ≤ d)
    (hr : 0 ≤ R) (hg : d * (P^2*t) ≤ R^2) :
    Op (Cut.restore d (project J T)) R :=
  reflect_scaled (h.unfolded ht hn) hd hr hg

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Response
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleSigns
variable {I V Z : Type} [Fintype I] [Fintype V] [Fintype Z]
  {R : ℝ} {B : Matrix Z (I × V) ℝ} {H : Mat (I × V)}

def response (B : Matrix Z (I × V) ℝ) (v : V → ℝ) : Matrix Z I ℝ :=
  Matrix.of fun z i => ∑ j, B z (i,j)*v j

omit [Fintype Z] in
lemma response_apply (B : Matrix Z (I × V) ℝ) (v : V → ℝ) (w : I → ℝ) :
    response B v *ᵥ w = B *ᵥ prodVec w v := by
  ext z
  simp only [response,mulVec_apply,dotProduct,Fintype.sum_prod_type,
    Matrix.row_apply,of_apply,prodVec,Finset.sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma response_op (h : Op B R) (v : V → ℝ) (hv : vnorm v ≤ 1) :
    Op (response B v) R := by
  refine ⟨h.nn,fun w => ?_⟩
  rw [response_apply]
  apply h.eval
  rw [vnorm_prod]
  exact mul_le_of_le_one_right (vnorm_nn _) hv

def blocks (H : Mat (I × V)) (p : I × I) : Mat V :=
  H.submatrix (Prod.mk p.1) (Prod.mk p.2)

omit [Fintype I] in
lemma gram_entry_response (B : Matrix Z (I × V) ℝ) (v : V → ℝ) (i j : I) :
    ((response B v)ᵀ * response B v) i j =
      ScaleSigns.block (blocks (Bᵀ * B)) v v (i,j) := by
  simp only [response,Matrix.mul_apply,transpose_apply,of_apply,ScaleSigns.block,blocks,
    submatrix_apply,mulVec_apply,dotProduct,Matrix.row_apply,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun r _ => by ring

lemma blocks_square (h : Op H R) :
    SquareSum (blocks H) (Fintype.card I * R^2) := by
  intro v
  rw [Fintype.sum_prod_type,sum_comm,mul_assoc]
  refine le_trans (b:=∑ _j : I, R^2 * vnorm v^2) ?_
    (by rw [sum_const,card_univ,nsmul_eq_mul])
  refine sum_le_sum fun j _ => ?_
  have he (i : I) (r : V) :
      (blocks H (i,j) *ᵥ v) r = (H *ᵥ embedVec j v) (i,r) := by
    simp [blocks,mulVec_apply,dotProduct,Fintype.sum_prod_type,embedVec,mul_ite]
  have hh := h.quad (embedVec j v)
  rw [embed_sq] at hh
  simp only [vnorm_sq,dot_sq,Fintype.sum_prod_type,he] at hh ⊢
  exact hh

lemma tr_blocks_square (h : Op H R) :
    SquareSum (fun p => (blocks H p)ᵀ) (Fintype.card I * R^2) := by
  intro v
  have hh := blocks_square h.transpose v
  rw [Fintype.sum_prod_type,sum_comm]
  rw [Fintype.sum_prod_type] at hh
  exact hh

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.GramError
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {X I V Z : Type} [Fintype X] [Fintype I] [Fintype V] [Fintype Z]
  {μ ν : Law X} {a : Signal μ V} {R k δ : ℝ} {p : ℕ}
  {B : Matrix Z (I × V) ℝ}

def gram (B : Matrix Z (I × V) ℝ) (v : V → ℝ) := (response B v)ᵀ * response B v
def baseline (a : Signal μ V) (B : Matrix Z (I × V) ℝ) :=
  ∑ x, μ x • gram B (a.v x)

omit [Fintype I] in
lemma baseline_psd (a : Signal μ V) (B : Matrix Z (I × V) ℝ) :
    (baseline a B).PosSemidef :=
  posSemidef_sum _ fun x _ => (gram_psd _).smul (μ.nn x)

lemma baseline_trace (a : Signal μ V) (B : Matrix Z (I × V) ℝ) :
    (baseline a B).trace = μ.E (fun x => hs2 (response B (a.v x))) := by
  simp only [baseline,gram,trace_sum,trace_smul,smul_eq_mul,Law.E,hs2_tr]

lemma deviation (a : Signal μ V) (B : Matrix Z (I × V) ℝ) (x : X) :
    let f := fun x => ScaleSigns.block (blocks (Bᵀ*B)) (a.v x) (a.v x)
    hs2 (gram B (a.v x) - baseline a B) = vnorm (f x - mean μ f)^2 := by
  simp only [hs2,Matrix.sub_apply,baseline,gram,gram_entry_response,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,vnorm_sq,dot_sq,Fintype.sum_prod_type,Pi.sub_apply,
    mean,Finset.sum_apply,Pi.smul_apply]

structure GramParams (V : Type) [Fintype V] (k R δ : ℝ) (p : ℕ) : Prop where
  base : 2 ≤ k
  large : 384 ≤ log k
  scale : 0 < R
  order : 1 ≤ p
  dimension : (Fintype.card V:ℝ)+Fintype.card V ≤ 4^p
  error : 128*p*(R^2)^2*k^(-(1/6:ℝ)) < δ^4

theorem gram_error (g : GramParams V k R δ p)
    (hs : Scalar μ k 1 a.v) (h : Op B R) (hd : 0 < (Fintype.card I:ℝ)) :
    μ.prob (fun x => (Fintype.card I:ℝ)*δ^4 < hs2 (gram B (a.v x) - baseline a B)) ≤
      exp (-(k^(1/2:ℝ))) := by
  by_contra! hu
  obtain ⟨ν,hν,he⟩ := Shift.on_set hu.le
  have ht : Op (Bᵀ*B) (R^2) := by rw [sq]; exact h.transpose.comp h
  have hc : 0 < (Fintype.card I:ℝ)*(R^2)^2 := by
    have hr := g.scale
    positivity
  have hv := changed_variance g.base g.large hs hν.change hc (blocks_square ht)
    (tr_blocks_square ht) g.order g.dimension
  have hm := ν.le_E_of_forall_le (fun x hx => (he x hx).le)
  simp_rw [deviation] at hm
  have hl := hm.trans hv
  exact (not_lt_of_ge hl) (by
    refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left g.error hd)
    ring)

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Contract
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {W I V X Y : Type} [Fintype W] [Fintype I] [Fintype V] [Fintype X] [Fintype Y]
  {μ : Law X} {d : ℝ} {y : Y → ℝ}

def contractY (W : Type) [DecidableEq W] (y : Y → ℝ) : Matrix W (W × Y) ℝ :=
  Matrix.of fun w wy => if wy.1 = w then y wy.2 else 0

variable [DecidableEq W]

omit [Fintype Y] in
lemma transpose_contract (y : Y → ℝ) (w : W → ℝ) :
    (contractY W y)ᵀ *ᵥ w = prodVec w y := by
  ext i
  simp [contractY,mulVec_apply,dotProduct,prodVec,mul_comm]

lemma contract_op (W : Type) [Fintype W] [DecidableEq W] (h : vnorm y ≤ 1) :
    Op (contractY W y) 1 := by
  rw [← transpose_transpose (contractY W y)]
  apply Op.transpose
  refine ⟨zero_le_one,fun w => ?_⟩
  rw [transpose_contract,vnorm_prod,one_mul]
  exact mul_le_of_le_one_right (vnorm_nn _) h

variable (T : Matrix ((I × W) × Y) V ℝ) (v : V → ℝ)

omit [Fintype W] [Fintype I] [Fintype Y] [DecidableEq W] in
lemma response_restore (d : ℝ) (w : W) (j : Y) (i : I) :
    response (restore d T) v (w,j) i = √d * (T *ᵥ v) ((i,w),j) := by
  simp only [response,restore,unfoldMark,mulVec_apply,of_apply,Matrix.smul_apply,
    smul_eq_mul,dotProduct,Matrix.row_apply,Finset.mul_sum,mul_assoc]

omit [DecidableEq W] in
lemma restore_norm (hd : 0 ≤ d) :
    hs2 (response (restore d T) v) = d * vnorm (T *ᵥ v)^2 := by
  simp only [hs2,vnorm_sq,dot_sq,Fintype.sum_prod_type,response_restore,mul_pow,sq_sqrt hd,
    Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

omit [DecidableEq W] in
lemma restore_cost (hd : 0 ≤ d) (a : Signal μ V) :
    (baseline a (restore d T)).trace = d * μ.E (fun x => vnorm (T *ᵥ a.v x)^2) := by
  simp only [baseline_trace,restore_norm _ _ hd,Law.E_mul_left]

omit [Fintype I] in
lemma contract_entry (d : ℝ) (y : Y → ℝ) (w : W) (i : I) :
    (contractY W y * response (restore d T) v) w i =
      √d * (block T v *ᵥ y) (i,w) := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,contractY,of_apply,ite_mul,
    zero_mul,response_restore]
  simp only [← ite_sum_zero, sum_ite_eq',mem_univ,ite_true]
  rw [mulVec_apply (block T v) y,dotProduct,mul_sum]
  simp only [Matrix.row_apply,block,asMat,of_apply]
  exact sum_congr rfl fun _ _ => by ring

lemma contract_norm (hd : 0 ≤ d) (y : Y → ℝ) :
    hs2 (contractY W y * response (restore d T) v) =
      d * vnorm (block T v *ᵥ y)^2 := by
  simp only [hs2,vnorm_sq,dot_sq,Fintype.sum_prod_type,contract_entry,mul_pow,sq_sqrt hd,
    Finset.mul_sum]
  exact sum_comm

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.ClipGram
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {I Z : Type} [Fintype I] [Fintype Z] [DecidableEq I]
  {H : Mat I} {A : Matrix Z I ℝ} {δ L R : ℝ}

omit [DecidableEq I] in
lemma small_trace {Δ Q : Mat I} (h : hs2 Δ ≤ Fintype.card I * δ^4) (hq : Op Q 1) :
    (Δ*Q).trace ≤ Fintype.card I * δ^2 := by
  have hh := hs2_cs Δᵀ Q
  rw [transpose_transpose,hs2_transpose] at hh
  apply le_of_sq_le_sq _ (by positivity)
  have he : hs2 Q ≤ Fintype.card I := by simpa using hq.hs_bound
  exact hh.trans ((mul_le_mul h he (hs2_nn _) (by positivity)).trans_eq (by ring))

theorem clip_gram (h : hs2 (Aᵀ*A-H) ≤ Fintype.card I * δ^4)
    (hh : Dom H (L • (1:Mat I))) (hl : 0 ≤ L) (hr : 0 ≤ R) (hlr : 2*L ≤ R^2) :
    ∃ B : Matrix Z I ℝ, Op B R ∧ hs2 (A-B) ≤ 2*Fintype.card I*δ^2 := by
  let J := High.make (gram_psd A) (by positivity : 0 ≤ 2*L)
  refine ⟨A*(1-J.Q),op_of_gram ?_ hr hlr,?_⟩
  · rw [transpose_mul,transpose_sub,transpose_one,J.symm,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ Aᵀ]
    exact J.upper
  · have hj : J.Q.PosSemidef := by
      simpa only [J.symm,J.square] using gram_psd J.Q
    have hl := J.lower.pair hj
    rw [Matrix.smul_mul,J.square,trace_smul,smul_eq_mul] at hl
    have hu := hh.pair hj
    rw [Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul] at hu
    have he := small_trace h J.op
    rw [Matrix.sub_mul,trace_sub] at he
    rw [Matrix.mul_sub,Matrix.mul_one,sub_sub_cancel,hs2_tr,transpose_mul,J.symm,
      ← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,J.square,Matrix.mul_assoc,trace_mul_comm]
    linarith only [hl,hu,he]

theorem corrected (h : hs2 (Aᵀ*A-H) ≤ Fintype.card I * δ^4)
    {M : Mat I} (hm : Op M 1) (hh : Dom (Mᵀ * H * M) (L • (1:Mat I)))
    (hl : 0 ≤ L) (hr : 0 ≤ R) (hlr : 2*L ≤ R^2) :
    ∃ B : Matrix Z I ℝ, Op B R ∧ hs2 (A*M-B) ≤ 2*Fintype.card I*δ^2 := by
  refine clip_gram ?_ hh hl hr hlr
  rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Aᵀ,← Matrix.sub_mul,
    ← Matrix.mul_sub]
  have hi := hm.hs_right (Mᵀ*(Aᵀ*A-H))
  have hj := hm.transpose.hs_left (Aᵀ*A-H)
  rw [one_pow,one_mul] at hi hj
  exact hi.trans (hj.trans h)

end LogRank.TangentArity.Cut
end
