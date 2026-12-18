import Conjectures.LogRank.SzQuarter.Part13

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.TangentPoint.Spec
noncomputable section
namespace LogRank.TangentPoint
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower TangentBudget
open TangentCoarse (rate Trial gain)
open scoped Classical Matrix Kronecker ComplexOrder

variable {X Y U V : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]

def Approx (p : Plan) (K : ℝ) (ν : Law X) (W : Matrix (X × U) X ℝ) (f : X → V → ℝ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (M : Matrix (U × V) A ℝ),
    (p.N:ℝ)*p.T*Fintype.card A ≤ K^(-rate)*(K^(rate/2) * Fintype.card V) ∧
    Mᵀ * M = 1 ∧
    ∀ x, 0 < ν x → vnorm (action W f x) ≤ p.G ∧
      vnorm (action W f x - M *ᵥ (Mᵀ *ᵥ action W f x)) ≤ p.G * p.ε

def Growth (p : Plan) (η : Law X) (W : Matrix (X × U) X ℝ) (y : X → Y → ℝ) : Prop :=
  ∀ M : Mat Y, Small M →
    rms η (action W (fun t => M *ᵥ y t)) ≤ p.G₀ * rms η (fun t => M *ᵥ y t) + p.ε

def Pointwise : Prop :=
  ∀ {X Y U V I : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype I]
      {E : I → Type} [∀ i, Fintype (E i)]
      {p : Plan} {K C₀ C a : ℝ} {D L₀ L B H J m : ℕ}
      {ν ρ : Law X} {y : X → Y → ℝ} {Z : X → U × Y → ℝ},
    Checks p K C₀ C D L₀ L B H J → 2 ≤ K → p.possible B m →
    K^rate ≤ (Fintype.card U:ℝ) →
    Trial ν y Z K p.D₀ p.δ p.σ a C m L B H → Change ν ρ (K^(a-17*p.σ)) →
    (Fintype.card Y:ℝ) ≤ K^p.D₀ → Bdd ρ y 1 →
    ∀ (f : ∀ i, X → E i → ℝ) (g : X → V → ℝ) (z : Matrix (X × U) X ℝ → X → ℝ),
    (Fintype.card I:ℝ) ≤ 4*((p.n:ℝ)+1) →
    (∀ i, (Fintype.card (E i):ℝ) ≤ K^p.D₀) → (∀ i, Bdd ρ (f i) 1) →
    (Fintype.card V:ℝ) ≤ K^p.D₀ → Bdd ρ g 1 →
    (∀ (η : Law X) (W : Matrix (X × U) X ℝ),
      Change ρ η (K^(2*rate)) → (∀ x i t, ρ t = 0 → W (x,i) t = 0) →
      gain K p.D₀ p.δ B ≤ η.E (fun x => Z x ⬝ᵥ action W y x) →
      rms η (action W y) ≤ 3*p.G₀/2 → Growth p η W y →
      3*p.w ≤ η.E (z W) ∧ η.E (fun x => z W x ^ 2) ≤ (3*p.G₀)^2) →
    ∃ (τ : Law X) (W : Matrix (X × U) X ℝ),
      Change ρ τ (p.toll K) ∧ (∀ x i t, ρ t = 0 → W (x,i) t = 0) ∧
      (∀ x, 0 < τ x → p.w ≤ z W x ∧ vnorm (action W y x) ≤ p.G/2 ∧
        vnorm (leibniz W g g x) ≤ p.G * (m:ℝ)^(-0.225:ℝ)) ∧
      ∀ i, Approx p K τ W (f i)

end LogRank.TangentPoint
end

-- LogRank.TangentArray.Pack
noncomputable section
namespace LogRank.TangentArray
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock TangentSpan TangentQuantum ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype I]
    [Fintype J] {μ ν : Law X} {f : X → V → ℝ} {g : X → W → ℝ} {r s c : ℝ}
    {A : Matrix (X × U) X ℝ} {n j : ℕ}

def pack (Y : Matrix (U × I) V ℝ) (i : U × I × V) := Y (i.1,i.2.1) i.2.2

def unroll (v : U × I × V → ℝ) : Matrix (U × I) V ℝ :=
  Matrix.of fun i j => v (i.1,i.2,j)

omit [Fintype U] [Fintype I] [Fintype V] in
lemma pack_unroll (v : U × I × V → ℝ) : pack (unroll v) = v := rfl

omit [Fintype U] [Fintype I] [Fintype V] in
lemma unroll_pack (Y : Matrix (U × I) V ℝ) : unroll (pack Y) = Y := rfl

omit [Fintype U] [Fintype I] [Fintype V] in
lemma pack_sub (Y Z : Matrix (U × I) V ℝ) : pack (Y-Z) = pack Y - pack Z := rfl

omit [Fintype U] [Fintype I] [Fintype V] in
lemma pack_scale (a : ℝ) (Y : Matrix (U × I) V ℝ) : pack (a • Y) = a • pack Y := rfl

lemma associate (v : U × I × V → ℝ) :
    push (Equiv.prodAssoc U I V).symm *ᵥ v = coords (unroll v) := by
  funext i
  rw [push_apply]
  rfl

lemma packed_dot (Y Z : Matrix (U × I) V ℝ) : pack Y ⬝ᵥ pack Z = ip Y Z := by
  have he := push_mulVec_dot (Equiv.prodAssoc U I V).symm.injective (pack Y) (pack Z)
  rwa [associate,associate,coords_dot,unroll_pack,unroll_pack,eq_comm] at he

lemma packed_norm (Y : Matrix (U × I) V ℝ) : vnorm (pack Y) = fnorm Y := by
  rw [vnorm,packed_dot,ip_self,fnorm]

lemma unroll_norm (v : U × I × V → ℝ) : fnorm (unroll v) = vnorm v := (packed_norm _).symm

omit [Fintype U] [Fintype I] [Fintype V] in
lemma at_mark (Y : Matrix (U × I) V ℝ) (u : U) :
    (fun i => pack Y (u,i)) = coords (face Y u) := rfl

lemma width_unroll {y : X → U × I × V → ℝ} (h : Width μ y r) :
    Width μ (fun x => coords (unroll (y x))) r := by
  apply (h.map (push (Equiv.prodAssoc U I V).symm)).congr
  intro x _
  exact (associate _).symm

lemma norm_fibres (v : U × V → ℝ) :
    vnorm v ^ 2 = ∑ u, vnorm (fun i => v (u,i)) ^ 2 := by
  simp only [vnorm_sq,dotProduct,Fintype.sum_prod_type]

lemma norm_marks (Y : Matrix (U × I) V ℝ) :
    fnorm Y ^ 2 = ∑ u, fnorm (face Y u) ^ 2 := by
  rw [← packed_norm,norm_fibres]
  exact sum_congr rfl fun u _ => by rw [at_mark,coords_norm]

end LogRank.TangentArray
end

-- LogRank.TangentArray.Mark
noncomputable section
namespace LogRank.TangentArray
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock TangentSpan TangentQuantum ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype I]
    [Fintype J] {μ ν : Law X} {f : X → V → ℝ} {g : X → W → ℝ} {r s c : ℝ}
    {A : Matrix (X × U) X ℝ} {n j : ℕ}

def onMark (U : Type) (M : Matrix W V ℝ) := (1 : Mat U) ⊗ₖ M

omit [Fintype W] in
lemma mark_apply (M : Matrix W V ℝ) (v : U × V → ℝ) (u : U) (w : W) :
    (onMark U M *ᵥ v) (u,w) = (M *ᵥ (fun i => v (u,i))) w := by
  simp [onMark,mulVec_apply,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]

omit [Fintype W] in
lemma mark_row (M : Matrix W V ℝ) (v : U × V → ℝ) (u : U) :
    (fun w => (onMark U M *ᵥ v) (u,w)) = M *ᵥ (fun i => v (u,i)) :=
  funext (mark_apply _ _ _)

lemma mark_op (U : Type) [Fintype U] {M : Matrix W V ℝ} (h : Op M r) : Op (onMark U M) r := by
  simpa only [onMark,one_mul] using (Op.one U).kron h

lemma mark_small (U : Type) [Fintype U] {M : Matrix W V ℝ} (h : Small M) :
    Small (onMark U M) := (mark_op U (Op.of_small h)).small

lemma mark_dot {M : Matrix W V ℝ} (h : ∀ v, Mᵀ *ᵥ (M *ᵥ v) = v) (x y : U × V → ℝ) :
    (onMark U M *ᵥ x) ⬝ᵥ (onMark U M *ᵥ y) = x ⬝ᵥ y := by
  rw [mv_dot]
  congr 1
  funext ⟨u,i⟩
  rw [show (onMark U M)ᵀ = onMark U Mᵀ by rw [onMark,onMark,kron_trans,transpose_one],
    mark_apply,mark_row,h]

lemma mark_norm {M : Matrix W V ℝ} (h : ∀ v, Mᵀ *ᵥ (M *ᵥ v) = v) (x : U × V → ℝ) :
    vnorm (onMark U M *ᵥ x) = vnorm x := by rw [vnorm,mark_dot h,vnorm]

def Supported (μ : Law X) (A : Matrix (X × U) X ℝ) : Prop :=
  ∀ x i t, μ t = 0 → A (x,i) t = 0

omit [Fintype U] [Fintype V] in
lemma Supported.congr (h : Supported μ A) {g : X → V → ℝ}
    (e : ∀ t, 0 < μ t → f t = g t) : action A f = action A g := by
  funext x i
  apply sum_congr rfl
  intro t _
  rcases (μ.nn t).eq_or_lt with ht|ht
  · rw [h x i.1 t ht.symm,zero_mul,zero_mul]
  rw [e t ht]

omit [Fintype W] in
lemma act_map (A : Matrix (X × U) X ℝ) (M : Matrix W V ℝ) (f : X → V → ℝ) (x : X) :
    action A (fun t => M *ᵥ f t) x = onMark U M *ᵥ action A f x := by
  funext ⟨u,w⟩
  rw [mark_apply]
  simp only [action,mulVec_apply,dotProduct,row_apply,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype U] [Fintype V] in
lemma act_scale (A : Matrix (X × U) X ℝ) (a : ℝ) (f : X → V → ℝ) (x : X) :
    action A (fun t => a • f t) x = a • action A f x := by
  funext i
  simp only [action,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype W] in
lemma Supported.image (h : Supported μ A) {M : Matrix W V ℝ}
    (he : ∀ t, 0 < μ t → g t = r • (M *ᵥ f t)) (x : X) :
    action A g x = r • (onMark U M *ᵥ action A f x) := by
  rw [h.congr he,act_scale,act_map]

end LogRank.TangentArray
end

-- LogRank.TangentArray.Forward
noncomputable section
namespace LogRank.TangentArray
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock TangentSpan TangentQuantum ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype I]
    [Fintype J] {μ ν : Law X} {f : X → V → ℝ} {g : X → W → ℝ} {r s c : ℝ}
    {A : Matrix (X × U) X ℝ} {n j : ℕ}

def forward (A : Matrix (X × U) X ℝ) (F : X → Matrix I V ℝ) (x : X) :=
  unroll (action A (fun t => coords (F t)) x)

omit [Fintype U] [Fintype I] [Fintype V] in
lemma forward_apply (A : Matrix (X × U) X ℝ) (F : X → Matrix I V ℝ) (x : X)
    (u : U) (i : I) (v : V) :
    forward A F x (u,i) v = ∑ t, A (x,u) t * F t i v := rfl

omit [Fintype U] [Fintype I] [Fintype V] in
lemma forward_pack (A : Matrix (X × U) X ℝ) (F : X → Matrix I V ℝ) (x : X) :
    pack (forward A F x) = action A (fun t => coords (F t)) x := rfl

omit [Fintype U] [Fintype I] [Fintype J] in
lemma forward_right (A : Matrix (X × U) X ℝ) (F : X → Matrix I V ℝ) (C : Matrix V J ℝ) (x : X) :
    forward A (fun t => F t * C) x = forward A F x * C := by
  ext ⟨u,i⟩ j
  simp only [forward_apply,Matrix.mul_apply,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

omit [Fintype J] [Fintype V] in
lemma forward_left (A : Matrix (X × U) X ℝ) (F : X → Matrix I V ℝ) (C : Matrix J I ℝ) (x : X) :
    forward A (fun t => C * F t) x = onMark U C * forward A F x := by
  ext ⟨u,j⟩ v
  change (∑ t, A (x,u) t * (C * F t) j v) = (onMark U C *ᵥ (forward A F x).col v) (u,j)
  rw [mark_apply]
  simp only [Matrix.mul_apply,mul_sum,mulVec_apply,dotProduct,row_apply,col_apply,forward_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype U] [Fintype V] [Fintype I] in
lemma Supported.forward_eq (h : Supported μ A) {F G : X → Matrix I V ℝ}
    (he : ∀ t, 0 < μ t → F t = G t) (x : X) : forward A F x = forward A G x := by
  have hg : action A (fun t => coords (F t)) = action A (fun t => coords (G t)) :=
    h.congr fun t ht => congrArg coords (he t ht)
  rw [forward,forward,hg]

omit [Fintype V] in
lemma forward_grade (A : Matrix (X × U) X ℝ) (F : X → Matrix (Mono W n) V ℝ)
    (x : X) (j : ℕ) :
    forward A (fun t => grade j (F t)) x = part j (forward A F x) := by
  ext ⟨u,w⟩ v
  by_cases h : w.deg = j <;>
    simp [forward_apply,part,TangentFock.grade,TangentFock.slice_entry,h]

omit [Fintype U] [Fintype V] [Fintype I] in
lemma Supported.forward_zero (h : Supported μ A) {F : X → Matrix I V ℝ}
    (he : ∀ t, 0 < μ t → F t = 0) (x : X) : forward A F x = 0 := by
  rw [h.forward_eq (G := fun _ => 0) he x]
  ext ⟨u,i⟩ j
  simp [forward_apply]

end LogRank.TangentArray
end

-- LogRank.TangentArray.Jet
noncomputable section
namespace LogRank.TangentArray
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock TangentSpan TangentQuantum ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype I]
    [Fintype J] {μ ν : Law X} {f : X → V → ℝ} {g : X → W → ℝ} {r s c : ℝ}
    {A : Matrix (X × U) X ℝ} {n j : ℕ}

def both (v : V → ℝ) (r : U × V → ℝ) (i : U × V × V) :=
  r (i.1,i.2.1)*v i.2.2 + v i.2.1*r (i.1,i.2.2)

omit [Fintype V] [Fintype U] in
lemma both_row (v : V → ℝ) (r : U × V → ℝ) (u : U) :
    (fun i => both v r (u,i)) = prodVec (fun j => r (u,j)) v + prodVec v (fun j => r (u,j)) := rfl

omit [Fintype V] [Fintype U] in
lemma both_sub (v : V → ℝ) (r t : U × V → ℝ) : both v (r-t) = both v r - both v t := by
  funext i
  simp only [both,Pi.sub_apply,sub_mul,mul_sub]
  abel

lemma both_norm (v : V → ℝ) (r : U × V → ℝ) :
    vnorm (both v r) ≤ 2 * vnorm v * vnorm r := by
  have hn := vnorm_nn v
  have ht := vnorm_nn r
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,norm_fibres,norm_fibres r,mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [both_row,← mul_pow]
  apply pow_le_pow_left₀ (vnorm_nn _)
  refine (vnorm_add _ _).trans_eq ?_
  rw [vnorm_prod,vnorm_prod]
  ring

omit [Fintype W] in
lemma both_map (M : Matrix W V ℝ) (a : ℝ) (v : V → ℝ) (r : U × V → ℝ) :
    both (a • (M *ᵥ v)) (a • (onMark U M *ᵥ r)) =
      a^2 • (onMark U (M ⊗ₖ M) *ᵥ both v r) := by
  funext ⟨u,i⟩
  refine congrFun (show (fun i => both (a • (M *ᵥ v)) (a • (onMark U M *ᵥ r)) (u,i)) =
    a^2 • (fun i => (onMark U (M ⊗ₖ M) *ᵥ both v r) (u,i)) from ?_) i
  have he : (fun j => (a • (onMark U M *ᵥ r)) (u,j)) =
      a • (M *ᵥ fun j => r (u,j)) := by
    funext j
    simp only [Pi.smul_apply,mark_apply]
  rw [both_row,he,mark_row,both_row,mulVec_add,kron_prodVec,kron_prodVec,
    prodVec_scale,prodVec_scale,sq,smul_add]

omit [Fintype U] [Fintype V] in
lemma defect (A : Matrix (X × U) X ℝ) (f : X → V → ℝ) (x : X) :
    leibniz A f f x = action A (fun t => prodVec (f t) (f t)) x - both (f x) (action A f x) := by
  funext i
  simp only [leibniz,Pi.sub_apply,both,sub_add_eq_sub_sub]

omit [Fintype W] in
lemma Supported.product (h : Supported μ A) {M : Matrix W V ℝ}
    (he : ∀ t, 0 < μ t → g t = r • (M *ᵥ f t)) {x : X} (hx : 0 < μ x) :
    leibniz A g g x = r^2 • (onMark U (M ⊗ₖ M) *ᵥ leibniz A f f x) := by
  have hp (t : X) (ht : 0 < μ t) :
      prodVec (g t) (g t) = r^2 • ((M ⊗ₖ M) *ᵥ prodVec (f t) (f t)) := by
    rw [he t ht,prodVec_scale,kron_prodVec,sq]
  rw [defect,defect,h.image hp x,h.image he x,he x hx,both_map,mulVec_sub,smul_sub]

end LogRank.TangentArray
end

-- LogRank.TangentArray.Products
noncomputable section
namespace LogRank.TangentArray
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock TangentSpan TangentQuantum ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype I]
    [Fintype J] {μ ν : Law X} {f : X → V → ℝ} {g : X → W → ℝ} {r s c : ℝ}
    {A : Matrix (X × U) X ℝ} {n j : ℕ}

open TangentAlgebra
variable {F : X → Matrix (Mono W n) V ℝ} {P : Mat (V × V)} {R : Matrix (U × Mono W n) V ℝ}

lemma first_map (P : Mat (V × V)) (Y : Matrix (Mono W n) V ℝ)
    (R : Matrix (U × Mono W n) V ℝ) :
    pack (firstOrder P Y R) =
      onMark U (mix W n P) *ᵥ both (coords Y) (pack R) := by
  funext ⟨u,i⟩
  rw [mark_apply,both_row,at_mark,mulVec_add,mix_apply,mix_apply]
  rfl

omit [Fintype X] in
lemma bad_field (P : Mat (V × V)) (F : X → Matrix (Mono W n) V ℝ) :
    (fun t => coords (bad P (F t))) =
      fun t => mix W n P *ᵥ prodVec (coords (F t)) (coords (F t)) := by
  funext t
  rw [mix_apply]
  rfl

lemma first_error (P : Mat (V × V)) (A : Matrix (X × U) X ℝ) (F : X → Matrix (Mono W n) V ℝ)
    (R : Matrix (U × Mono W n) V ℝ) (x : X) :
    pack (forward A (fun t => bad P (F t)) x - firstOrder P (F x) R) =
      onMark U (mix W n P) *ᵥ
        (leibniz A (fun t => coords (F t)) (fun t => coords (F t)) x +
          both (coords (F x)) (pack (forward A F x - R))) := by
  rw [pack_sub,first_map,forward_pack,bad_field,act_map,defect,pack_sub,forward_pack,both_sub,
    sub_add_sub_cancel, mulVec_sub]

theorem first_estimate (hp : Small P) (A : Matrix (X × U) X ℝ) (F : X → Matrix (Mono W n) V ℝ)
    (R : Matrix (U × Mono W n) V ℝ) (x : X) :
    fnorm (forward A (fun t => bad P (F t)) x - firstOrder P (F x) R) ≤
      productBound n * (vnorm (leibniz A (fun t => coords (F t)) (fun t => coords (F t)) x) +
        2 * fnorm (F x) * fnorm (forward A F x - R)) := by
  rw [← packed_norm,first_error]
  apply ((mark_op U (mix_op W n hp)).apply _).trans
  refine mul_le_mul_of_nonneg_left ((vnorm_add _ _).trans (add_le_add_right ?_ _))
    (TangentResidual.productBound_pos n).le
  rw [← coords_norm,← packed_norm]
  exact both_norm _ _

lemma part_le {Z Y : Matrix (U × Mono W n) V ℝ} (j : ℕ) :
    fnorm (part j Z) ≤ fnorm (part j Y) + fnorm (Y-Z) := by
  have h : part j Z = part j Y - part j (Y-Z) := by
    simp [part,TangentFock.slice,Matrix.mul_sub]
  rw [h]
  exact (fnorm_sub _ _).trans (add_le_add_right (slice_le _ _ _) _)

end LogRank.TangentArray
end

-- LogRank.TangentArray.Decode
noncomputable section
namespace LogRank.TangentArray
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock TangentSpan TangentQuantum ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype I]
    [Fintype J] {μ ν : Law X} {f : X → V → ℝ} {g : X → W → ℝ} {r s c : ℝ}
    {A : Matrix (X × U) X ℝ} {n j : ℕ}

open TangentBudget
open TangentCoarse (rate)
variable {p : Plan} {K C₀ C : ℝ} {D L₀ L B H J' l j k : ℕ}

open TangentPoint

variable {t : Storage μ f r} {a : ℝ}

lemma decoded_action (ht : Supported μ A) (ha : 0 ≤ a) (hf : Bdd μ f a)
    (t : Storage μ f r) (x : X) :
    action A f x = a • (onMark U t.A *ᵥ action A (t.unitField a) x) :=
  ht.image (fun i hi => (t.decode ha hf i hi).symm) x

lemma decoded_defect (ht : Supported μ A) (ha : 0 ≤ a) (hf : Bdd μ f a)
    (t : Storage μ f r) {x : X} (hx : 0 < μ x) :
    vnorm (leibniz A f f x) ≤ vnorm (leibniz A (t.unitField a) (t.unitField a) x) * a^2 := by
  rw [ht.product (fun i hi => (t.decode ha hf i hi).symm) hx,vnorm_scale,
    abs_of_nonneg (sq_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right
    (vnorm_small (mark_small U (small_kron t.small t.small)) _) (sq_nonneg _)

lemma action_bound (ht : Supported μ A) (ha : 0 ≤ a) (hf : Bdd μ f a)
    (h : Approx p K ν A (t.unitField a)) {x : X} (hx : 0 < ν x) :
    vnorm (action A f x) ≤ p.G*a := by
  obtain ⟨_,_,_,_,_,hh⟩ := h
  rw [decoded_action ht ha hf t x,vnorm_scale,abs_of_nonneg ha,mark_norm t.iso,mul_comm]
  exact mul_le_mul_of_nonneg_right (hh x hx).1 ha

lemma project_small [DecidableEq I] {M : Matrix W I ℝ} (h : Mᵀ * M = 1) :
    Small M := by
  intro v
  rw [← quad_gram,h,quad_one]

theorem decode_projection (q : Checks p K C₀ C D L₀ L B H J') (hk : 2 ≤ K)
    (ht : Supported μ A) (ha : 0 ≤ a) (ha' : a ≤ p.H) (hf : Bdd μ f a)
    (hr : r ≤ limit K D j) (h : Approx p K ν A (t.unitField a)) :
    ∃ z : X → U × V → ℝ, Width ν z (quota p K D (j+1)) ∧
      ∀ x, 0 < ν x → vnorm (z x) ≤ vnorm (action A f x) ∧
        vnorm (action A f x - z x) ≤ p.ε₁ := by
  obtain ⟨E,_,M,hm,hg,he⟩ := h
  let y x := action A (t.unitField a) x
  let z x := M *ᵥ (Mᵀ *ᵥ y x)
  have hw : Width ν z (quota p K D (j+1)) :=
    ⟨E,inferInstance,M,fun x => Mᵀ *ᵥ y x,quota_le q hk (t.size.trans hr) hm,fun _ _ => rfl⟩
  refine ⟨_,(hw.map (onMark U t.A)).scale a,?_⟩
  intro x hx
  rw [decoded_action ht ha hf t x]
  change vnorm (a • (onMark U t.A *ᵥ z x)) ≤ vnorm (a • (onMark U t.A *ᵥ y x)) ∧
    vnorm (a • (onMark U t.A *ᵥ y x) - a • (onMark U t.A *ᵥ z x)) ≤ p.ε₁
  rw [← smul_sub,← mulVec_sub,vnorm_scale,vnorm_scale,vnorm_scale,
    mark_norm t.iso,mark_norm t.iso,mark_norm t.iso,abs_of_nonneg ha]
  constructor
  · have hs := project_small hg
    exact mul_le_mul_of_nonneg_left ((vnorm_small hs _).trans (vnorm_small hs.transpose _)) ha
  · refine (mul_le_mul ha' (he x hx).2 (vnorm_nn _) q.H_pos.le).trans ?_
    rw [← mul_assoc,mul_comm p.H]
    exact q.compress

end LogRank.TangentArray
end

-- LogRank.TangentArray.Combine
noncomputable section
namespace LogRank.TangentArray
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock TangentSpan TangentQuantum ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype I]
    [Fintype J] {μ ν : Law X} {f : X → V → ℝ} {g : X → W → ℝ} {r s c : ℝ}
    {A : Matrix (X × U) X ℝ} {n j : ℕ}

def combine (Z : Fin (n+1) → X → Matrix (U × Mono W n) V ℝ) (x : X) :=
  ∑ i, part i.val (Z i x)

omit [Fintype V] [Fintype X] in
lemma part_combine (Z : Fin (n+1) → X → Matrix (U × Mono W n) V ℝ) (x : X)
    (j : Fin (n+1)) : part j (combine Z x) = part j (Z j x) := by
  ext i v
  rw [part,part,TangentFock.slice_entry,TangentFock.slice_entry]
  by_cases h : i.2.deg = j
  · have h' (k : Fin (n+1)) : j.val = k.val ↔ j = k := Fin.ext_iff.symm
    simp [combine,Matrix.sum_apply,part,TangentFock.slice_entry,h,h']
  simp [h]

lemma part_contract (j : ℕ) (R : Matrix (U × Mono W n) V ℝ) :
    fnorm (part j R) ≤ fnorm R := slice_le _ _ _

lemma difference (j : ℕ) (Y Z : Matrix (U × Mono W n) V ℝ) :
    fnorm (part j (Y-Z)) ≤ fnorm (part j Y - Z) := by
  have he : part j (Y-Z) = part j (part j Y - Z) := by
    ext i v
    by_cases h : i.2.deg = j <;>
      simp [part,TangentFock.slice_entry,Matrix.sub_apply,h]
  rw [he]
  exact part_contract _ _

omit [Fintype X] in
lemma glued_error (Z : Fin (n+1) → X → Matrix (U × Mono W n) V ℝ) (x : X)
    (Y : Matrix (U × Mono W n) V ℝ)
    (he : ∀ i : Fin (n+1), fnorm (part i Y - Z i x) ≤ r) :
    fnorm (Y - combine Z x) ≤ ((n:ℝ)+1)*r := by
  have ht := fnorm_total (fun i : Fin (n+1) => part i (Y - combine Z x))
  rw [part_all] at ht
  refine ht.trans ((sum_le_sum (g := fun _ => r) ?_).trans_eq (by simp))
  intro i _
  have eq : part i (Y - combine Z x) = part i (Y - Z i x) := by
    have he' (B : Matrix (U × Mono W n) V ℝ) : part i (Y-B) = part i Y - part i B :=
      Matrix.mul_sub _ _ _
    rw [he',he',part_combine]
  rw [eq]
  exact (difference _ _ _).trans (he i)

end LogRank.TangentArray
end

-- LogRank.TangentArray.Pieces
noncomputable section
namespace LogRank.TangentArray
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock TangentSpan TangentQuantum ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype I]
    [Fintype J] {μ ν : Law X} {f : X → V → ℝ} {g : X → W → ℝ} {r s c : ℝ}
    {A : Matrix (X × U) X ℝ} {n j : ℕ}

open TangentBudget
open TangentCoarse (rate)
variable {p : Plan} {K C₀ C : ℝ} {D L₀ L B H J' l j k : ℕ}

open TangentPoint

variable {F : X → Matrix (Mono W p.n) V ℝ} {P : Mat (V × V)}

variable {m : ℕ} {R : X → Matrix (U × Mono W p.n) V ℝ}

abbrev CoordsA (p : Plan) (K : ℝ) (D l : ℕ) (μ : Law X) (F : X → Matrix (Mono W p.n) V ℝ)
    (j : Fin (p.n+1)) :=
  Storage μ (fun x => coords (grade j (F x))) (cap p K D l j)

abbrev CoordsB (p : Plan) (K : ℝ) (P : Mat (V × V)) (μ : Law X)
    (F : X → Matrix (Mono W p.n) V ℝ) (k : Fin (2*p.n+1)) :=
  Storage μ (fun x => coords (grade k (bad P (F x)))) (K^p.D₀)

abbrev CoordsX (p : Plan) (K : ℝ) (D : ℕ) (μ : Law X) (F : X → Matrix (Mono W p.n) V ℝ) :=
  Storage μ (fun x => coords (F x)) (total p K D)

def Piece (p : Plan) (K : ℝ) (D l : ℕ) (ν : Law X) (A : Matrix (X × U) X ℝ)
    (F : X → Matrix (Mono W p.n) V ℝ) (j : Fin (p.n+1))
    (Z : X → Matrix (U × Mono W p.n) V ℝ) : Prop :=
  Width ν (fun x => coords (Z x)) (quota p K D (j+1)) ∧
    ∀ x, 0 < ν x →
      fnorm (Z x) ≤ fnorm (part j (forward A F x)) ∧
      fnorm (part j (forward A F x)) ≤ p.G * √(p.a l j) ∧
      fnorm (part j (forward A F x) - Z x) ≤ p.ε₁

theorem exists_piece (q : Checks p K C₀ C D L₀ L B H J') (hk : 2 ≤ K) (hl : l ≤ p.N*p.T)
    (h : Control p K D l P μ F) (ht : Supported μ A)
    {j : Fin (p.n+1)} {t : CoordsA p K D l μ F j}
    (ha : Approx p K ν A (t.unitField (√(p.a l j)))) :
    ∃ Z, Piece p K D l ν A F j Z := by
  have hj : j.val ≤ p.n := by omega
  have hle : √(p.a l j) ≤ p.H := sqrt_le_iff.mpr ⟨q.H_pos.le,q.a_le hl hj⟩
  obtain ⟨z,hz,he⟩ := decode_projection q hk ht (sqrt_nonneg _) hle (h.bound_a hj)
    (cap_le q hk hl j) ha
  refine ⟨fun x => unroll (z x),width_unroll hz,fun x hx => ?_⟩
  have hu := action_bound ht (sqrt_nonneg _) (h.bound_a hj) ha hx
  have hv := he x hx
  have eq : part j (forward A F x) =
      unroll (action A (fun i => coords (grade j (F i))) x) := (forward_grade A F x j).symm
  rw [eq]
  exact ⟨by rw [unroll_norm,unroll_norm]; exact hv.1,
    by rw [unroll_norm]; exact hu,
    by rw [← packed_norm,pack_sub,pack_unroll,pack_unroll]; exact hv.2⟩

lemma bad_action (h : Control p K D l P μ F) (ht : Supported μ A)
    {k : Fin (2*p.n+1)} {t : CoordsB p K P μ F k}
    (ha : Approx p K ν A (t.unitField (√(p.b l k)))) {x : X} (hx : 0 < ν x) :
    fnorm (part k (forward A (fun t => bad P (F t)) x)) ≤ p.G * √(p.b l k) := by
  rw [← forward_grade,← packed_norm,forward_pack]
  exact action_bound ht (sqrt_nonneg _) (h.bound_b (by omega)) ha hx

end LogRank.TangentArray
end

-- LogRank.TangentArray.Rows
noncomputable section
namespace LogRank.TangentArray
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock TangentSpan TangentQuantum ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype I]
    [Fintype J] {μ ν : Law X} {f : X → V → ℝ} {g : X → W → ℝ} {r s c : ℝ}
    {A : Matrix (X × U) X ℝ} {n j : ℕ}

open TangentBudget
open TangentCoarse (rate)
variable {p : Plan} {K C₀ C : ℝ} {D L₀ L B H J' l j k : ℕ}

open TangentPoint

variable {F : X → Matrix (Mono W p.n) V ℝ} {P : Mat (V × V)}

variable {m : ℕ} {R : X → Matrix (U × Mono W p.n) V ℝ}

variable {Z : Fin (p.n+1) → X → Matrix (U × Mono W p.n) V ℝ}
    (hz : ∀ i, Piece p K D l ν A F i (Z i))
include hz

lemma combine_space (hj : j < p.n) :
    Width ν (fun x => coords (part j (combine Z x))) (quota p K D (j+1)) := by
  let i : Fin (p.n+1) := ⟨j,by omega⟩
  have hw := Width.rows (TangentFock.cut (fun r : U × Mono W p.n => r.2.deg) j) (hz i).1
  apply hw.congr
  intro x _
  exact congrArg coords (part_combine Z x i)

lemma combine_short (q : Checks p K C₀ C D L₀ L B H J') (hk : 2 ≤ K)
    (hl : l ≤ p.N*p.T) (h : Control p K D l P μ F) (ht : Supported μ A)
    (x : X) (hx : 0 < ν x) : Short (combine Z x) := by
  let i : Fin (p.n+1) := Fin.last _
  have he : part i (forward A F x) = 0 := by
    rw [← forward_grade]
    exact ht.forward_zero (h.top q hk hl) x
  have ha := ((hz i).2 x hx).1
  rw [he,fnorm_zero.mpr rfl] at ha
  have hb : Z i x = 0 := fnorm_zero.mp (le_antisymm ha (fnorm_nn _))
  apply top_short
  change part i (combine Z x) = 0
  rw [part_combine,hb]
  exact Matrix.mul_zero _

lemma combine_norm (hj : j ≤ p.n) (x : X) (hx : 0 < ν x) :
    fnorm (part j (combine Z x)) ≤ p.G * √(p.a l j) := by
  let i : Fin (p.n+1) := ⟨j,by omega⟩
  obtain ⟨h,h',_⟩ := (hz i).2 x hx
  change fnorm (part i (combine Z x)) ≤ _
  rw [part_combine]
  exact (part_contract _ _).trans (h.trans h')

lemma combine_error (x : X) (hx : 0 < ν x) :
    fnorm (forward A F x - combine Z x) ≤ ((p.n:ℝ)+1)*p.ε₁ :=
  glued_error Z x _ (fun i => ((hz i).2 x hx).2.2)

end LogRank.TangentArray
end

-- LogRank.TangentArray.Realize
noncomputable section
namespace LogRank.TangentArray
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock TangentSpan TangentQuantum ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype I]
    [Fintype J] {μ ν : Law X} {f : X → V → ℝ} {g : X → W → ℝ} {r s c : ℝ}
    {A : Matrix (X × U) X ℝ} {n j : ℕ}

open TangentBudget
open TangentCoarse (rate)
variable {p : Plan} {K C₀ C : ℝ} {D L₀ L B H J' l j k : ℕ}

open TangentPoint

variable {F : X → Matrix (Mono W p.n) V ℝ} {P : Mat (V × V)}

variable {m : ℕ} {R : X → Matrix (U × Mono W p.n) V ℝ}

variable (q : Checks p K C₀ C D L₀ L B H J') (hl : l ≤ p.N*p.T) (hp : Small P)
    (h : Control p K D l P μ F) (ht : Supported μ A)
    {t : CoordsX p K D μ F} {x : X}
include q hl hp h ht

lemma product_error (hx : 0 < μ x)
    (hle : vnorm (leibniz A (t.unitField p.H) (t.unitField p.H) x) ≤ p.G * (m:ℝ)^(-0.225:ℝ))
    (he : fnorm (forward A F x - R x) ≤ ((p.n:ℝ)+1)*p.ε₁) :
    fnorm (forward A (fun t => bad P (F t)) x - firstOrder P (F x) (R x)) ≤ fee p m := by
  have hd := (decoded_defect ht q.H_pos.le (h.bounded q hl) t hx).trans
    (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
  have hy := h.norm q hl x hx
  refine (first_estimate hp A F (R x) x).trans ?_
  unfold fee
  apply mul_le_mul_of_nonneg_left _ (TangentResidual.productBound_pos _).le
  exact add_le_add hd (mul_le_mul (mul_le_mul_of_nonneg_left hy (by norm_num)) he
    (fnorm_nn _) (by have := q.H_pos; positivity))

lemma first_bound {k : Fin (2*p.n+1)} {b : CoordsB p K P μ F k}
    (hb : Approx p K ν A (b.unitField (√(p.b l k)))) (hx : 0 < μ x) (hx' : 0 < ν x)
    (hle : vnorm (leibniz A (t.unitField p.H) (t.unitField p.H) x) ≤ p.G * (m:ℝ)^(-0.225:ℝ))
    (he : fnorm (forward A F x - R x) ≤ ((p.n:ℝ)+1)*p.ε₁) :
    fnorm (part k (firstOrder P (F x) (R x))) ≤ p.G * √(p.b l k) + fee p m :=
  (part_le k).trans (add_le_add (bad_action h ht hb hx') (product_error q hl hp h ht hx hle he))

theorem realize (hk : 2 ≤ K) (hs : Shift μ ν c)
    {a : ∀ i, CoordsA p K D l μ F i} {b : ∀ k, CoordsB p K P μ F k}
    (ha : ∀ i, Approx p K ν A ((a i).unitField (√(p.a l i))))
    (hb : ∀ k, Approx p K ν A ((b k).unitField (√(p.b l k))))
    (hle : ∀ x, 0 < ν x →
      vnorm (leibniz A (t.unitField p.H) (t.unitField p.H) x) ≤ p.G * (m:ℝ)^(-0.225:ℝ)) :
    ∃ R, Update p K D l m P ν F R ∧
      ∀ x, 0 < ν x → fnorm (forward A F x - R x) ≤ ((p.n:ℝ)+1)*p.ε₁ := by
  obtain ⟨Z,hz⟩ := Classical.axiomOfChoice (fun i : Fin (p.n+1) =>
    exists_piece (j := i) (t := a i) q hk hl h ht (ha i))
  refine ⟨combine Z,⟨fun j => combine_space (j := j) hz,combine_short hz q hk hl h ht,
    fun j => combine_norm (j := j) hz,?_⟩,combine_error hz⟩
  intro k hk x hx
  let i : Fin (2*p.n+1) := ⟨k,by omega⟩
  exact first_bound (t := t) (R := combine Z) (k := i) (b := b i) q hl hp h ht (hb i) (hs.support hx) hx (hle x hx) (combine_error hz x hx)

end LogRank.TangentArray
end

-- LogRank.TangentQuantum.Rms
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def flatten (μ : Law X) (h : X → Y → ℝ) (i : X × Y) : ℝ := √(μ i.1) * h i.1 i.2

lemma flatten_dot (μ : Law X) (h g : X → Y → ℝ) :
    flatten μ h ⬝ᵥ flatten μ g = μ.E fun x => h x ⬝ᵥ g x := by
  simp only [flatten, dotProduct, Fintype.sum_prod_type, Law.E, Finset.mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (μ.nn x)]

lemma rms_eq (μ : Law X) (h : X → Y → ℝ) :
    rms μ h = vnorm (flatten μ h) := by
  simp only [rms, vnorm_sq]
  rw [vnorm, flatten_dot]

lemma rms_nn (μ : Law X) (h : X → Y → ℝ) : 0 ≤ rms μ h := Real.sqrt_nonneg _

lemma rms_sq (μ : Law X) (h : X → Y → ℝ) :
    rms μ h ^ 2 = μ.E (fun x => vnorm (h x)^2) := sq_sqrt (μ.E_nonneg fun _ => sq_nonneg _)

lemma rms_dot (μ : Law X) (h : X → Y → ℝ) :
    rms μ h ^ 2 = μ.E (fun x => h x ⬝ᵥ h x) := by simp only [rms_sq, vnorm_sq]

lemma rms_cs (μ : Law X) (h g : X → Y → ℝ) :
    |μ.E (fun x => h x ⬝ᵥ g x)| ≤ rms μ h * rms μ g := by
  rw [rms_eq, rms_eq, ← flatten_dot]
  exact dot_bound _ _

lemma rms_add (μ : Law X) (h g : X → Y → ℝ) :
    rms μ (fun x => h x + g x) ≤ rms μ h + rms μ g := by
  simp only [rms_eq, show flatten μ (fun x => h x + g x) = flatten μ h + flatten μ g from by
    ext i; simp [flatten, mul_add]]
  exact vnorm_add _ _

lemma rms_sub (μ : Law X) (h g : X → Y → ℝ) :
    rms μ (fun x => h x - g x) ≤ rms μ h + rms μ g := by
  simp only [rms_eq, show flatten μ (fun x => h x - g x) = flatten μ h - flatten μ g from by
    ext i; simp [flatten, mul_sub]]
  exact vnorm_sub _ _

lemma rms_smul (μ : Law X) (h : X → Y → ℝ) (a : ℝ) :
    rms μ (fun x => a • h x) = |a| * rms μ h := by
  simp only [rms, vnorm_scale, mul_pow, Law.E_mul_left, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, abs_abs]

lemma rms_le {h : X → Y → ℝ} {a : ℝ} (ha : 0 ≤ a) (hh : Bdd μ h a) :
    rms μ h ≤ a := by
  exact Real.sqrt_le_iff.mpr ⟨ha, μ.E_le_of_forall_le fun x hx =>
    pow_le_pow_left₀ (vnorm_nn _) (hh x hx) _⟩

lemma rms_comp {h : X → Y → ℝ} {g : X → Z → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hh : ∀ x, 0 < μ x → vnorm (h x) ≤ a * vnorm (g x)) :
    rms μ h ≤ a * rms μ g := by
  rw [rms, rms, ← Real.sqrt_sq ha, ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [← Law.E_mul_left]
  exact μ.E_mono fun x hx => by rw [← mul_pow]; exact pow_le_pow_left₀ (vnorm_nn _) (hh x hx) _

lemma rms_map {A : Matrix Z Y ℝ} {a : ℝ} (hA : Op A a) (μ : Law X) (h : X → Y → ℝ) :
    rms μ (fun x => A *ᵥ h x) ≤ a * rms μ h := rms_comp hA.nn fun _ _ => hA.apply _

lemma signal_norm (s : Signal μ S) {x : X} (hx : 0 < μ x) : vnorm (s.v x) = 1 := by
  rw [vnorm, s.unit x hx, Real.sqrt_one]

lemma signal_bdd (s : Signal μ S) : Bdd μ s.v 1 := fun _ hx => (signal_norm s hx).le

lemma signal_rms (s : Signal μ S) : rms μ s.v = 1 := by
  rw [rms, μ.E_congr (g := fun _ => 1) (fun x hx => by rw [signal_norm s hx, one_pow]),
    μ.E_const, Real.sqrt_one]

lemma pair_bdd {h : X → Y → ℝ} {g : X → Z → ℝ} {a b : ℝ}
    (hh : Bdd μ h a) (hg : Bdd μ g b) : Bdd μ (fun x => prodVec (h x) (g x)) (a*b) :=
  fun x hx => by
    rw [vnorm_prod]
    exact mul_le_mul (hh _ hx) (hg _ hx) (vnorm_nn _) ((vnorm_nn _).trans (hh _ hx))

end LogRank.TangentQuantum
end

-- LogRank.TangentBudget.Markov
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleModel ScaleTransfer

variable {X I : Type} [Fintype X] [Fintype I] {μ : Law X}

private lemma restrict_mass (z : X → ℝ) (bad : I → X → ℝ)
    {S e : ℝ} (hs : 0 < S) (hz : 3 ≤ μ.E z)
    (hz2 : μ.E (fun x => z x ^ 2) ≤ S)
    (hb : ∀ i, μ.E (fun x => (bad i x)^2) ≤ e^2)
    (he : S * ((Fintype.card I : ℝ) * e^2) ≤ 1) :
    1 / S ≤ μ.prob (fun x => 1 ≤ z x ∧ ∀ i, bad i x ≤ 1) := by
  let P (x : X) := 1 ≤ z x ∧ ∀ i, bad i x ≤ 1
  let F (x : X) := ∑ i, (bad i x)^2
  have hF : S * μ.E F ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hs.le) he
    unfold F
    rw [Law.E_sum μ (fun i x => bad i x ^ 2)]
    exact (sum_le_sum fun i _ => hb i).trans_eq (by simp)
  have ho : μ.E (fun x => 2*S*z x) ≤
      μ.E (fun x => 2*S + z x ^ 2 + S^2*((if P x then 1 else 0) + F x)) := by
    apply μ.E_mono
    intro x _
    have hf : 0 ≤ F x := sum_nonneg fun _ _ => sq_nonneg _
    by_cases h : 1 ≤ z x
    · have hi : 1 ≤ (if P x then (1:ℝ) else 0) + F x := by
        split
        · exact le_add_of_nonneg_right hf
        · next hn =>
          obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, bad i x ≤ 1 from fun h' => hn ⟨h,h'⟩)
          rw [zero_add]
          exact (one_le_pow₀ (le_of_not_ge hi)).trans
            (single_le_sum (f := fun i => bad i x ^ 2) (fun i _ => sq_nonneg _) (mem_univ i))
      nlinarith only [sq_nonneg (z x - S), mul_le_mul_of_nonneg_left hi (sq_nonneg S), hs]
    rw [ite_eq_right (show ¬ P x from fun h' => h h'.1),zero_add]
    nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) hs.le,
      sq_nonneg (z x),mul_nonneg (sq_nonneg S) hf]
  rw [Law.E_mul_left,Law.E_add,Law.E_add,Law.E_const,Law.E_mul_left,Law.E_add] at ho
  let T x := if P x then (1:ℝ) else 0
  have hT : μ.E T = μ.prob P := by
    rw [Law.prob_E]
    congr 1
    ext x
    by_cases h : P x <;> simp [T,h]
  change 2*S*μ.E z ≤ (2*S+μ.E (fun x => z x ^ 2)) + S^2*(μ.E T + μ.E F) at ho
  rw [hT] at ho
  change 1 / S ≤ μ.prob P
  rw [div_le_iff₀ hs]
  apply le_of_mul_le_mul_left _ hs
  linarith only [ho,hz2,mul_le_mul_of_nonneg_left hF hs.le,
    mul_le_mul_of_nonneg_left hz hs.le,hs]

namespace Checks

variable {p : Plan} {K C₀ C : ℝ} {D L₀ L B U J : ℕ}
  (q : Checks p K C₀ C D L₀ L B U J)
include q

private lemma budget_bad (hI : (Fintype.card I : ℝ) ≤ 10^4*((p.n:ℝ)+1)) :
    (3*p.G₀/p.w)^2 * ((Fintype.card I:ℝ) * ((10^5*(2+p.D₀)^(2*B)*p.G₀)/p.G)^2) ≤ 1 ∧
    3*p.G₀/p.w ≤ 10^4*p.G/p.w := by
  let X := (2+p.D₀)^B
  let N := (p.n:ℝ)+1
  let d := 10^6*N*X*p.G₀/p.w
  have hd : d^8 ≤ p.G := q.markov
  have hN : 1 ≤ N := by simp [N]
  have hX : 1 ≤ X := one_le_pow₀ (by linarith [q.D₀_ge])
  have hG := q.G₀_ge
  have hD := q.D₀_ge
  have hw := q.w_pos
  have hw' := q.w_le
  have ht : 10^6*N*X*p.G₀ ≤ d :=
    le_div_self (by positivity) hw hw'
  have hct : 10^4*N ≤ d := by
    refine le_trans ?_ ht
    calc
      _ ≤ 10^6*N := by gcongr <;> norm_num
      _ ≤ _ := (le_mul_of_one_le_right (by positivity) hX).trans
        (le_mul_of_one_le_right (by positivity) hG)
  have hd1 : 1 ≤ d := by linarith only [hN,hct]
  have hd2 : d ≤ d^2 := le_self_pow₀ hd1 (by decide)
  have hdG : d ≤ p.G := (le_self_pow₀ hd1 (by decide)).trans hd
  have hct' : 10^5 * X * p.G₀ ≤ d := by
    refine le_trans ?_ ht
    gcongr
    linarith only [hN]
  have hX' : X ≤ d := by
    refine le_trans ?_ hct'
    exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 10^5)).trans
      (le_mul_of_one_le_right (by positivity) hG)
  have hV : 3*p.G₀/p.w ≤ d := by
    unfold d
    gcongr
    exact le_trans (by linarith only [hN]) (le_mul_of_one_le_right (by positivity) hX)
  constructor
  · rw [div_pow (10^5 * _ * _),← mul_div_assoc,← mul_div_assoc,
      div_le_one (sq_pos_of_pos q.G_pos)]
    have hc : 10^5*(2+p.D₀)^(2*B)*p.G₀ ≤ d^2 := by
      rw [mul_comm 2 B,pow_mul]
      change 10^5 * X ^ 2 * p.G₀ ≤ d^2
      convert mul_le_mul hct' hX' (by positivity) (by positivity) using 1 <;> ring
    calc
      _ ≤ d^2 * (d^2 * (d^2)^2) := by
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hV _)
          (mul_le_mul (hI.trans (hct.trans hd2)) (pow_le_pow_left₀ (by positivity) hc _)
            (sq_nonneg _) (sq_nonneg _)) (by positivity) (sq_nonneg _)
      _ = d^8 := by ring
      _ ≤ _ := hd.trans (le_self_pow₀ q.G_ge (by decide))
  · refine hV.trans (hdG.trans ?_)
    have := q.G_pos
    exact le_trans (le_mul_of_one_le_left this.le (by norm_num))
      (le_div_self (by positivity) hw hw')

lemma keep (z : X → ℝ) (bad : I → X → ℝ)
    (hI : (Fintype.card I : ℝ) ≤ 10^4*((p.n:ℝ)+1))
    (hz : 3*p.w ≤ μ.E z)
    (hz2 : μ.E (fun x => z x ^ 2) ≤ (3*p.G₀)^2)
    (hb : ∀ i, μ.E (fun x => (bad i x)^2) ≤ ((10^5*(2+p.D₀)^(2*B)*p.G₀)/p.G)^2) :
    ∃ ν, Change μ ν (2 * log (10^4*p.G/p.w)) ∧
      ∀ x, 0 < ν x → p.w ≤ z x ∧ ∀ i, bad i x ≤ 1 := by
  obtain ⟨hs,ht⟩ := q.budget_bad hI
  have hw := q.w_pos
  have hG := q.G_pos
  have hG₀ := q.G₀_pos
  let f (x : X) := p.w⁻¹ * z x
  have hf : 3 ≤ μ.E f := by
    unfold f
    rw [Law.E_mul_left,le_inv_mul_iff₀ hw,mul_comm]
    exact hz
  have hf2 : μ.E (fun x => f x ^ 2) ≤ (3*p.G₀/p.w)^2 := by
    simp only [f,mul_pow p.w⁻¹,Law.E_mul_left]
    rw [div_pow,div_eq_inv_mul,inv_pow]
    exact mul_le_mul_of_nonneg_left hz2 (by positivity)
  have he : exp (-(2 * log (10^4*p.G/p.w))) ≤ 1/(3*p.G₀/p.w)^2 := by
    rw [exp_neg,two_mul,exp_add,exp_log (by positivity),← sq,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) ht 2)
  obtain ⟨ν,hν,hv⟩ := Shift.on_set (he.trans (restrict_mass f bad (by positivity) hf hf2 hb hs))
  refine ⟨ν,hν,fun x hx => ⟨?_,(hv x hx).2⟩⟩
  simpa only [mul_one] using (le_inv_mul_iff₀ hw).mp (hv x hx).1

end Checks
end LogRank.TangentBudget
end

-- LogRank.TangentPoint.Main
noncomputable section
namespace LogRank.TangentPoint
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower TangentBudget
open TangentCoarse (rate Trial gain)
open scoped Classical Matrix Kronecker ComplexOrder

variable {X Y U V I : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype I]
  {E : I → Type} [∀ i, Fintype (E i)]
  {p : Plan} {K C₀ C a : ℝ} {D L₀ L B H J m : ℕ}
  {ν ρ η : Law X} {y : X → Y → ℝ} {Z : X → U × Y → ℝ}

private lemma scale_bad {d e t : ℝ} {v : X → Y → ℝ} (hd : 0 < d) (ht : 0 < t)
    (hv : rms η v ≤ e*t) :
    η.E (fun x => (vnorm (v x)/(d*t))^2) ≤ (e/d)^2 := by
  calc
    _ = (rms η v / (d*t))^2 := by
      simp only [div_eq_inv_mul,mul_pow,Law.E_mul_left,rms_sq]
    _ ≤ (e*t / (d*t))^2 := pow_le_pow_left₀ (div_nonneg (rms_nn _ _) (by positivity))
      (div_le_div_of_nonneg_right hv (by positivity)) _
    _ = _ := by rw [mul_div_mul_right _ _ ht.ne']

private lemma card_bound (q : Checks p K C₀ C D L₀ L B H J)
    (hI : (Fintype.card I:ℝ) ≤ 4*((p.n:ℝ)+1)) :
    (Fintype.card (Option I):ℝ) ≤ 10^8*(p.D₀+1)^2 ∧
    (Fintype.card (Bool × Option I):ℝ) ≤ 10^4*((p.n:ℝ)+1) := by
  simp only [Fintype.card_prod,Fintype.card_option,Fintype.card_bool,Nat.cast_add,
    Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_self_pow₀ (show 1 ≤ p.D₀+1 by
        linarith only [q.D₀_ge]) (by decide)) (by norm_num))
    rw [q.D₀_eq]
    rw [q.n_eq] at hI
    push_cast at hI
    linarith only [hI,Nat.cast_nonneg (α := ℝ) D]
  · linarith only [hI,Nat.cast_nonneg (α := ℝ) p.n]

private lemma rank_bound (hk : 2 ≤ K)
    (hu : K^rate ≤ (Fintype.card U:ℝ)) {r : ℝ} (hr : (p.N:ℝ)*p.T*r ≤ K^(rate/2))
    {A : Type} [Fintype A] (ha : (Fintype.card A:ℝ) ≤ r * Fintype.card Y / Fintype.card U) :
    (p.N:ℝ)*p.T*Fintype.card A ≤ K^(-rate)*(K^(rate/2) * Fintype.card Y) := by
  have hk' : 0 < K := by linarith
  have hu' : 0 < (Fintype.card U:ℝ) := (rpow_pos_of_pos hk' _).trans_le hu
  calc
    _ ≤ (p.N:ℝ)*p.T*(r * Fintype.card Y / Fintype.card U) := by gcongr
    _ = ((p.N:ℝ)*p.T*r) * Fintype.card Y / Fintype.card U := by ring
    _ ≤ K^(rate/2) * (Fintype.card Y : ℝ) / K^rate := by gcongr
    _ = _ := by rw [rpow_neg hk'.le,div_eq_inv_mul]

private lemma dim_bound (q : Checks p K C₀ C D L₀ L B H J) (hk : 2 ≤ K)
    (hy : (Fintype.card Y:ℝ) ≤ K^p.D₀) : (Fintype.card Y:ℝ) ≤ K^(5*p.D₀) :=
  hy.trans (rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [q.D₀_ge]))

private lemma action_bound (q : Checks p K C₀ C D L₀ L B H J)
    {W : Matrix (X × U) X ℝ} {e : ℝ} (he : e ≤ p.ε) (hy : Bdd η y 1)
    (h : rms η (action W y) ≤ growth C (5*p.D₀) rate * rms η y + e) :
    rms η (action W y) ≤ 3*p.G₀/2 := by
  rw [← q.growth] at h
  linarith only [h,he,q.ε_le,q.w_le,q.G₀_ge,
    mul_le_mul_of_nonneg_left (rms_le zero_le_one hy) q.G₀_pos.le]

private lemma estimates (q : Checks p K C₀ C D L₀ L B H J) (hk : 2 ≤ K)
    (hm : p.possible B m) (hu : K^rate ≤ (Fintype.card U:ℝ))
    (ht : Trial ν y Z K p.D₀ p.δ p.σ a C m L B H) (hρ : Change ν ρ (K^(a-17*p.σ)))
    (hY : (Fintype.card Y:ℝ) ≤ K^p.D₀) (hy : Bdd ρ y 1)
    (f : ∀ i, X → E i → ℝ) (g : X → V → ℝ)
    (hI : (Fintype.card I:ℝ) ≤ 4*((p.n:ℝ)+1))
    (hE : ∀ i, (Fintype.card (E i):ℝ) ≤ K^p.D₀) (hf : ∀ i, Bdd ρ (f i) 1)
    (hV : (Fintype.card V:ℝ) ≤ K^p.D₀) (hg : Bdd ρ g 1) :
    ∃ (η : Law X) (W : Matrix (X × U) X ℝ),
      Change ρ η (K^(2*rate)) ∧ (∀ x i t, ρ t = 0 → W (x,i) t = 0) ∧
      gain K p.D₀ p.δ B ≤ η.E (fun x => Z x ⬝ᵥ action W y x) ∧
      rms η (action W y) ≤ 3*p.G₀/2 ∧ Growth p η W y ∧
      rms η (leibniz W g g) ≤ (10^5*(2+p.D₀)^(2*B)*p.G₀)*(m:ℝ)^(-0.225:ℝ) ∧
      ∀ i, rms η (action W (f i)) ≤ 3*p.G₀/2 ∧
        ∃ (A : Type) (_ : Fintype A) (M : Matrix (U × E i) A ℝ),
          (p.N:ℝ)*p.T*Fintype.card A ≤ K^(-rate)*(K^(rate/2) * Fintype.card (E i)) ∧
          Mᵀ * M = 1 ∧
          rms η (fun x => action W (f i) x - M *ᵥ (Mᵀ *ᵥ action W (f i) x)) ≤ p.ε := by
  let R : Option I → Type := Option.rec (motive := fun _ => Type) V E
  let ι : ∀ j : Option I, Fintype (R j) := Option.rec (motive := fun j => Fintype (R j))
    (inferInstanceAs (Fintype V)) (fun i => inferInstanceAs (Fintype (E i)))
  let r : ∀ j, X → R j → ℝ := Option.rec (motive := fun j => X → R j → ℝ) g f
  have hR : ∀ j : Option I, (@Fintype.card (R j) (ι j):ℝ) ≤ K^p.D₀ := by
    rintro (_|i)
    · exact hV
    · exact hE i
  have hr : ∀ j : Option I, @Bdd X (R j) _ (ι j) ρ (r j) 1 := by
    rintro (_|i)
    · exact hg
    · exact hf i
  obtain ⟨η,P,hP,v,u,W,b,T,e,hη,hb,hb',_,_,he,he',hw,hny,hn,hgap⟩ :=
    @ht ρ hρ (Option I) _ R ι r p.ε (card_bound q hI).1 hR hr q.ε_pos q.ε_one (q.trial m hm)
  have hs : Shift ρ η (K^(2*rate)) := hη
  have hsupp : ∀ x i t, ρ t = 0 → W (x,i) t = 0 := by
    intro x i t ht
    apply hw.support
    exact le_antisymm ((hs t).trans_eq (by rw [ht,mul_zero])) (η.nn t)
  have hy' := hy.shift hs
  have hg' := hg.shift hs
  refine ⟨η,W,hη,hsupp,hgap, action_bound q he' hy' (hw.relative y (dim_bound q hk hY)
    hy' hny),?_,?_,?_⟩
  · intro M hM
    have hbM : Bdd η (fun t => M *ᵥ y t) 1 := fun x hx =>
      (vnorm_small hM _).trans (hy' x hx)
    obtain ⟨N,hN,hfy⟩ := hny
    have hnM : Named η u.v (fun t => M *ᵥ y t) b :=
      ⟨M * N,(Op.of_small hM).on_left hN,fun x hx => by simp only [hfy x hx,mulVec_mulVec]⟩
    have hd := hw.relative _ (dim_bound q hk hY) hbM hnM
    rw [← q.growth] at hd
    exact hd.trans (add_le_add_right he' _)
  · refine (hw.product g g hg' (hn none) hg' (hn none)).trans ?_
    rw [error,← q.growth,mul_comm 2 B,pow_mul]
    have hD := q.D₀_ge
    have hG := q.G₀_ge
    have hd : 1 ≤ (2+p.D₀)^B := one_le_pow₀ (by linarith)
    have hL : 1 ≤ ((2+p.D₀)^B)^2 * p.G₀ :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) hG
    have hM : p.G₀ * b^2 ≤ ((2+p.D₀)^B)^2 * p.G₀ := by rw [mul_comm]; gcongr
    have ht' : 0 ≤ (m:ℝ)^(-0.225:ℝ) := by positivity
    linarith only [mul_le_mul_of_nonneg_right hM ht',he'.trans (q.precision m hm).1,
      mul_le_mul_of_nonneg_right hL ht',ht']
  intro i
  have hf' := (hf i).shift hs
  have hdim := dim_bound q hk (hE i)
  refine ⟨action_bound q he' hf' (hw.relative _ hdim hf' (hn (some i))),?_⟩
  obtain ⟨A,hA,M,hc,horth,hrms⟩ := hw.compress _ hdim hf' (hn (some i))
  exact ⟨A,hA,M,rank_bound hk hu (q.rank m hm e he he') hc,horth,hrms.trans he'⟩

theorem pointwise : Pointwise := by
  intro X Y U V I _ _ _ _ _ E _ p K C₀ C a D L₀ L B H J m ν ρ y Z
    q hk hm hu ht hρ hY hy f g z hI hE hf hV hg hz
  obtain ⟨η,W,hη,hw,hgap,hy',hrel,hg',hall⟩ :=
    estimates q hk hm hu ht hρ hY hy f g hI hE hf hV hg
  obtain ⟨hz,hz2⟩ := hz η W hη hw hgap hy' hrel
  choose A ι M hc horth hrms using fun i => (hall i).2
  let F (i : I) := action W (f i)
  let R (i : I) (x : X) := F i x - M i *ᵥ ((M i)ᵀ *ᵥ F i x)
  let d := (m:ℝ)^(-0.225:ℝ)
  let e := 10^5*(2+p.D₀)^(2*B)*p.G₀
  let bad (j : Bool × Option I) (x : X) : ℝ :=
    match j with
    | (false,none) => vnorm (action W y x) / (p.G * (1/2))
    | (true,none) => vnorm (leibniz W g g x) / (p.G * d)
    | (false,some i) => vnorm (F i x) / (p.G * 1)
    | (true,some i) => vnorm (R i x) / (p.G * p.ε)
  have hG := q.G_pos
  have he := q.ε_pos
  have hd : 0 < d := he.trans_le (q.precision m hm).1
  have he' : 3*p.G₀ ≤ e := by
    exact mul_le_mul_of_nonneg_right ((by norm_num : (3:ℝ) ≤ 10^5).trans
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by linarith only [q.D₀_ge]))))
        q.G₀_pos.le
  have hb : ∀ j, η.E (fun x => (bad j x)^2) ≤ (e/p.G)^2 := by
    rintro ⟨(_|_),(_|i)⟩
    · exact scale_bad (v := action W y) hG (by norm_num : (0:ℝ) < 1/2)
        (by linarith only [hy',he'])
    · exact scale_bad (v := F i) hG zero_lt_one (by
        unfold F
        linarith only [(hall i).1,he',q.G₀_ge])
    · exact scale_bad (v := leibniz W g g) hG hd hg'
    · exact scale_bad (v := R i) hG he ((hrms i).trans
        (le_mul_of_one_le_left he.le (by linarith only [he',q.G₀_ge])))
  obtain ⟨τ,hτ,hkeep⟩ := q.keep (z W) bad (card_bound q hI).2 hz hz2 hb
  refine ⟨τ,W,Shift.trans hη hτ,hw,?_,?_⟩
  · intro x hx
    obtain ⟨h1,h2⟩ := hkeep x hx
    exact ⟨h1,by simpa only [mul_one_div] using
        (div_le_one (by positivity : 0 < p.G * (1/2))).mp (h2 (false,none)),
      (div_le_one (mul_pos hG hd)).mp (h2 (true,none))⟩
  · intro i
    refine ⟨A i,ι i,M i,hc i,horth i,?_⟩
    intro x hx
    have h := (hkeep x hx).2
    exact ⟨by simpa only [mul_one] using
        (div_le_one (by positivity : 0 < p.G * 1)).mp (h (false,some i)),
      (div_le_one (mul_pos hG he)).mp (h (true,some i))⟩

end LogRank.TangentPoint
end

-- LogRank.TangentArray.Main
noncomputable section
namespace LogRank.TangentArray
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock TangentSpan TangentQuantum ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype I]
    [Fintype J] {μ ν : Law X} {f : X → V → ℝ} {g : X → W → ℝ} {r s c : ℝ}
    {A : Matrix (X × U) X ℝ} {n j : ℕ}

open TangentBudget
open TangentCoarse (rate)
variable {p : Plan} {K C₀ C : ℝ} {D L₀ L B H J' l j k : ℕ}

open TangentPoint

variable {F : X → Matrix (Mono W p.n) V ℝ} {P : Mat (V × V)}

variable {m : ℕ} {R : X → Matrix (U × Mono W p.n) V ℝ}

open TangentCoarse (Trial gain)
variable {Y : Type} [Fintype Y] {y : X → Y → ℝ} {Z : X → U × Y → ℝ}
    {a : ℝ} {z : Matrix (X × U) X ℝ → X → ℝ}

def Pairing (p : Plan) (K : ℝ) (B : ℕ) (μ : Law X) (y : X → Y → ℝ)
    (Z : X → U × Y → ℝ) (z : Matrix (X × U) X ℝ → X → ℝ) : Prop :=
  ∀ (η : Law X) (W : Matrix (X × U) X ℝ), Change μ η (K^(2*rate)) → Supported μ W →
    gain K p.D₀ p.δ B ≤ η.E (fun x => Z x ⬝ᵥ action W y x) →
    rms η (action W y) ≤ 3*p.G₀/2 → Growth p η W y →
    3*p.w ≤ η.E (z W) ∧ η.E (fun x => z W x ^ 2) ≤ (3*p.G₀)^2

theorem trial (q : Checks p K C₀ C D L₀ L B H J') (hk : 2 ≤ K) (hl : l ≤ p.N*p.T)
    (hp : Small P) (h : Control p K D l P μ F)
    (hm : p.possible B m) (hu : K^rate ≤ (Fintype.card U:ℝ))
    (ht : Trial ν y Z K p.D₀ p.δ p.σ a C m L B H) (hs : Change ν μ (K^(a-17*p.σ)))
    (hY : (Fintype.card Y:ℝ) ≤ K^p.D₀) (hy : Bdd μ y 1) (hz : Pairing p K B μ y Z z) :
    ∃ (τ : Law X) (A : Matrix (X × U) X ℝ) (R : X → Matrix (U × Mono W p.n) V ℝ),
      Change μ τ (p.toll K) ∧ Supported μ A ∧
      Control p K D (l+1) P τ (fun x => step p.s (F x) (R x)) ∧
      ∀ x, 0 < τ x → p.w ≤ z A x ∧ vnorm (action A y x) ≤ p.G/2 ∧
        Short (R x) ∧ fnorm (forward A F x - R x) ≤ ((p.n:ℝ)+1)*p.ε₁ := by
  let u (i : Fin (p.n+1)) : CoordsA p K D l μ F i := (h.span i.val (by omega)).storage
  let v (i : Fin (2*p.n+1)) : CoordsB p K P μ F i := (h.width_bad q hk hl i.val).storage
  let t : CoordsX p K D μ F := (h.width q hk hl).storage
  let E : Fin (p.n+1) ⊕ Fin (2*p.n+1) → Type :=
    Sum.elim (fun i => (u i).space) (fun i => (v i).space)
  let inst : ∀ i, Fintype (E i) := fun
    | .inl i => (u i).finite
    | .inr i => (v i).finite
  let f : ∀ i, X → E i → ℝ := fun
    | .inl i => (u i).unitField (√(p.a l i))
    | .inr i => (v i).unitField (√(p.b l i))
  have hI : (Fintype.card (Fin (p.n+1) ⊕ Fin (2*p.n+1)):ℝ) ≤ 4*((p.n:ℝ)+1) := by
    simp only [Fintype.card_sum,Fintype.card_fin]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) p.n]
  have hE : ∀ i, (Fintype.card (E i):ℝ) ≤ K^p.D₀ := by
    rintro (i|i)
    · exact (u i).size.trans (grade_le q hk hl _)
    exact (v i).size
  have hf : ∀ i, Bdd μ (f i) 1 := by
    rintro (i|i)
    · exact (u i).unit_bound (sqrt_nonneg _) (h.bound_a (by omega))
    exact (v i).unit_bound (sqrt_nonneg _) (h.bound_b (by omega))
  have hg := t.unit_bound q.H_pos.le (h.bounded q hl)
  obtain ⟨τ,A,hτ,hs',hall,hap⟩ := pointwise (E := E) q hk hm hu ht hs hY hy f
    (t.unitField p.H) z hI hE hf (t.size.trans (total_le q hk)) hg hz
  obtain ⟨R,hr,he⟩ := realize (t := t) (a := u) (b := v) q hl hp h hs' hk hτ
    (fun i => hap (.inl i)) (fun i => hap (.inr i)) (fun x hx => (hall x hx).2.2)
  refine ⟨τ,A,R,hτ,hs',hr.advance (h.shift hτ) q hl hm hp,fun x hx => ?_⟩
  exact ⟨(hall x hx).1,(hall x hx).2.1,hr.short x hx,he x hx⟩

end LogRank.TangentArray
end

-- LogRank.TangentClip.Gram
noncomputable section
namespace LogRank.TangentClip
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget TangentPoint ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V I J Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype I]
    [Fintype J] [Fintype Y] {μ ν ρ η : Law X} {y : X → Y → ℝ} {Z : X → U × Y → ℝ}
    {A : Matrix (X × U) X ℝ} {p : Plan} {K C₀ C : ℝ} {D L₀ L B H J' : ℕ}

lemma square_root {M : Matrix I Y ℝ} (hM : Small M) :
    ∃ N : Mat Y, Small N ∧ ∀ v, vnorm (N *ᵥ v) = vnorm (M *ᵥ v) := by
  let N := root (gram_psd M)
  have he (v : Y → ℝ) : (N *ᵥ v) ⬝ᵥ (N *ᵥ v) = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    unfold N
    rw [← quad_gram,← quad_gram,root_gram]
  exact ⟨N,fun v => (he v).trans_le (hM v),fun v => by rw [vnorm,he,vnorm]⟩

lemma per_mark {M : Matrix I Y ℝ} {N : Matrix J Y ℝ}
    (he : ∀ v, vnorm (N *ᵥ v) = vnorm (M *ᵥ v)) (w : U × Y → ℝ) :
    vnorm (onMark U N *ᵥ w) = vnorm (onMark U M *ᵥ w) := by
  apply (sq_eq_sq₀ (vnorm_nn _) (vnorm_nn _)).mp
  rw [norm_fibres,norm_fibres]
  apply sum_congr rfl
  intro u _
  rw [mark_row,mark_row,he]

lemma rectangular (h : Growth p η A y) {M : Matrix I Y ℝ} (hm : Small M) :
    rms η (action A (fun t => M *ᵥ y t)) ≤ p.G₀ * rms η (fun t => M *ᵥ y t) + p.ε := by
  obtain ⟨N,hn,he⟩ := square_root hm
  have hh := h N hn
  simpa only [rms,act_map,per_mark he,he] using hh

lemma rms_on {f : X → I → ℝ} {g : X → J → ℝ}
    (h : ∀ x, 0 < η x → vnorm (f x) = vnorm (g x)) : rms η f = rms η g := by
  exact congrArg Real.sqrt (η.E_congr (fun x hx => congrArg (· ^ 2) (h x hx)))

lemma relative (h : Growth p η A y) (hs : Supported ρ A) {c : ℝ} (hr : Shift ρ η c)
    {f : X → I → ℝ} {M : Matrix I Y ℝ} (hm : Small M)
    (he : ∀ x, 0 < ρ x → f x = (2:ℝ) • (M *ᵥ y x)) :
    rms η (action A f) ≤ p.G₀ * rms η f + 2*p.ε := by
  let g := fun x => M *ᵥ y x
  have h₁ : action A f = fun x => (2:ℝ) • action A g x := by
    rw [hs.congr (g := fun x => (2:ℝ) • g x) he]
    exact funext (act_scale _ _ _)
  have h₂ : rms η f = rms η (fun x => (2:ℝ) • g x) :=
    rms_on fun x hx => congrArg vnorm (he x (hr.support hx))
  rw [h₁,h₂,rms_smul,rms_smul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have ha : rms η (action A g) ≤ p.G₀ * rms η g + p.ε := rectangular h hm
  linarith only [ha]

end LogRank.TangentClip
end

-- LogRank.TangentSeed.Robust
noncomputable section
namespace LogRank.TangentSeed
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets ScaleAlgebra TangentAlgebra
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq V]
  {Θ D Q C A : Mat V} {X : Matrix U V ℝ}

variable {p : ℝ} {ht : Θ.PosSemidef} {Ω : State V}

lemma root_bound (ht : Θ.PosSemidef) (htr : Θ.trace ≤ 4) :
    fnorm (root ht) ≤ 2 := by
  rw [fnorm,hs2_tr,root_gram,sqrt_le_iff]
  exact ⟨by norm_num,htr.trans (by norm_num)⟩

lemma perturb (ht : Θ.PosSemidef) (htr : Θ.trace ≤ 4) (Y B : Matrix W V ℝ) :
    nuclear (Y * root ht) ≤ nuclear (B * root ht) + 2 * fnorm (B-Y) := by
  have h := variation (B * root ht) (Y * root ht)
  rw [← Matrix.sub_mul] at h
  have hh := h.trans ((schatten' _ _).trans
    (mul_le_mul_of_nonneg_left (root_bound ht htr) (fnorm_nn _)))
  linarith only [(abs_le.mp hh).1]

variable {R ε w G : ℝ} {Z : Matrix W V ℝ}

theorem Metric.robust (h : Metric X ht p A Ω) (htr : Θ.trace ≤ 4)
    (hl : 1/2 ≤ nuclear (X * root ht)) (hz : Controlled Z Ω R ε)
    (hr : 0 < R) (he : 0 ≤ ε) (hw : 0 ≤ w) (he' : ε*G ≤ w/2)
    {Y B : Matrix W V ℝ} (hg : fnorm (Y*A) ≤ G) (htest : w ≤ ip Z (Y*A))
    (hb : 16 * R * fnorm (B-Y) ≤ w) :
    nuclear (X * root ht) * (w/(4*R)) ≤ nuclear (B * root ht) := by
  have hh := h.gain hz hr he hw he' hg htest
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hh,hb,mul_le_mul_of_nonneg_right hl hw,
    mul_le_mul_of_nonneg_left (perturb ht htr Y B) hr.le]

end LogRank.TangentSeed
end

-- LogRank.TangentResidual.Upper
noncomputable section
namespace LogRank.TangentResidual
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function TangentAlgebra

open ScaleModel
variable {X Y W V : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {ν : Law X} {μ : Law Y} {s : Y → V → ℝ} {n : ℕ}
  {f : X → Matrix (Graded W n) V ℝ} {M η H κ ζ : ℝ}

lemma mean_square_error (ν : Law X) (f : X → Matrix (Graded W n) V ℝ)
    (T : Matrix Y (V × V) ℝ) :
    nuclear (matMean ν (fun x => square (f x)) * Tᵀ) ≤
      productBound n * fnorm (weightedStack ν f)^2 * fnorm T := by
  rw [← matMean_mul,weightedStack_fnorm]
  refine (matMean_nuclear _ _).trans ?_
  have he : ν.E (fun x => productBound n * fnorm (f x)^2 * fnorm T) =
      productBound n * ν.E (fun x => fnorm (f x)^2) * fnorm T := by
    rw [← ν.E_mul_left]
    simp only [Law.E,Finset.sum_mul,mul_assoc]
  rw [← he]
  exact ν.E_mono fun x _ => (schatten _ _).trans
    (mul_le_mul_of_nonneg_right (square_fnorm _) (fnorm_nn _))

lemma mean_square_nuclear (ν : Law X) (f : X → Matrix (Graded W n) V ℝ) :
    nuclear (matMean ν (fun x => square (f x))) ≤
      productBound n * nuclear (weightedStack ν f)^2 := by
  refine (matMean_nuclear _ _).trans ?_
  refine (ν.E_mono fun x _ => square_nuclear (f x)).trans ?_
  rw [ν.E_mul_left]
  exact mul_le_mul_of_nonneg_left (stacked_nuclear _ _) (productBound_pos n).le

theorem square_upper [DecidableEq V] (h : Relative μ s M η) (ν : Law X)
    (f : X → Matrix (Graded W n) V ℝ) :
    nuclear (matMean ν (fun x => square (f x)) * (doubleSample μ s)ᵀ) ≤
      productBound n * √M * pairing μ s ν f ^ 2 +
      productBound n * fnorm (weightedStack ν f)^2 * η := by
  obtain ⟨R,hr,he⟩ := h.whiten
  let D := thetaRoot μ s ⊗ₖ thetaRoot μ s
  let B := matMean ν (fun x => square (f x))
  have ht : B * (doubleSample μ s)ᵀ =
      B * (R*D)ᵀ + B * (doubleSample μ s - R*D)ᵀ := by
    rw [transpose_sub,Matrix.mul_sub,add_sub_cancel]
  change nuclear (B * (doubleSample μ s)ᵀ) ≤ _
  rw [ht]
  refine (ScaleNuclear.triangle _ _).trans (add_le_add ?_ ?_)
  · have hrp : 0 < √M := sqrt_pos.mpr (zero_lt_one.trans_le h.hM)
    have hd : Dᵀ = D := by rw [show D = _ by rfl,kron_trans,thetaRoot_transpose]
    have hb : B * D = matMean ν (fun x => square (f x * thetaRoot μ s)) := by
      simp only [square_mul,matMean_mul]
      rfl
    rw [transpose_mul,hd,← Matrix.mul_assoc,hb]
    refine (op_nuclear_right hr.transpose hrp _).trans ?_
    refine (mul_le_mul_of_nonneg_left (mean_square_nuclear _ _) hrp.le).trans_eq ?_
    rw [weightedStack_mul,pairing,mul_left_comm,mul_assoc]
  exact (mean_square_error _ _ _).trans (mul_le_mul_of_nonneg_left he
    (mul_nonneg (productBound_pos _).le (sq_nonneg _)))

theorem centered_upper [DecidableEq V] (h : Relative μ s M η)
    (hf : fnorm (weightedStack ν f) ≤ H) :
    nuclear ((matMean ν (fun x => square (f x)) - square (matMean ν f)) *
      (doubleSample μ s)ᵀ) ≤ productBound n * √M * pairing μ s ν (center ν f)^2 +
        productBound n * H^2 * η := by
  rw [← mean_center_square]
  refine (square_upper h ν (center ν f)).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (fnorm_nn _) ((center_fnorm _ _).trans hf) _)
    (productBound_pos _).le) h.hη

theorem projected_upper {P : Mat (V × V)} {T : Matrix Y (V × V) ℝ}
    (hf : fnorm (weightedStack ν f) ≤ H)
    (hp : Pᵀ = P) (ht : fnorm T ≤ 9) (hk : fnorm (T - T*P) ≤ κ)
    (hz : ∀ x, 0 < ν x → fnorm (square (f x) * P) ≤ ζ) :
    nuclear (matMean ν (fun x => square (f x)) * Tᵀ) ≤
      9*ζ + productBound n * H^2 * κ := by
  let B := matMean ν (fun x => square (f x))
  have he : B * Tᵀ = B * P * Tᵀ + B * (T - T*P)ᵀ := by
    rw [transpose_sub,transpose_mul,hp,Matrix.mul_sub,← Matrix.mul_assoc,add_sub_cancel]
  change nuclear (B * Tᵀ) ≤ _
  rw [he]
  refine (ScaleNuclear.triangle _ _).trans (add_le_add ?_ ?_)
  · dsimp only [B]
    rw [← matMean_mul,← matMean_mul]
    refine (matMean_nuclear _ _).trans (ν.E_le_of_forall_le fun x hx => ?_)
    rw [mul_comm (9:ℝ)]
    exact (schatten _ _).trans (mul_le_mul (hz x hx) ht (fnorm_nn _)
      ((fnorm_nn _).trans (hz x hx)))
  exact (mean_square_error _ _ _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fnorm_nn _) hf _) (productBound_pos _).le)
    hk (fnorm_nn _) (mul_nonneg (productBound_pos _).le (sq_nonneg _)))

end LogRank.TangentResidual
end

-- LogRank.TangentResidual.Criterion
noncomputable section
namespace LogRank.TangentResidual
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function TangentAlgebra

variable {X Y W V : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W] [DecidableEq V]
  {ν : Law X} {μ : Law Y} {s : Y → V → ℝ} {n : ℕ}
  {f : X → Matrix (Graded W n) V ℝ} {M η H l : ℝ}

lemma centered_triangle (μ : Law Y) (s : Y → V → ℝ) (ν : Law X)
    (f : X → Matrix (Graded W n) V ℝ) :
    pairing μ s ν f ≤ pairing μ s ν (center ν f) + nuclear (matMean ν f * thetaRoot μ s) := by
  have h := weightedStack_lower ν (fun x => f x * thetaRoot μ s)
  rw [center_mul,matMean_mul,weightedStack_mul,weightedStack_mul] at h
  exact h

private lemma bounds (n : ℕ) (hM : 1 ≤ M) :
    16 * residualGain n M ≤ polynomialGain n M ∧
    16 * productBound n * residualGain n M ≤ polynomialGain n M ∧
    16 * productBound n * √M * residualGain n M ^ 2 ≤ polynomialGain n M := by
  have hs : 1 ≤ √M := (one_le_sqrt.mpr hM)
  have hp := productBound_one n
  have he := residualGain_budget n hM
  have hg := residualGain_pos n M
  have hu := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
    (show (0:ℝ) ≤ 16 * productBound n by positivity) hs) hg.le).trans he
  refine ⟨(mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hp)
    hg.le).trans hu,hu,?_⟩
  exact (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one hg.le (residualGain_le_one _ _) (by decide : 2 ≠ 0))
    (by positivity : 0 ≤ 16 * productBound n * √M)).trans he

private lemma scalar_contradiction {a e L : ℝ} (hM : 1 ≤ M)
    (hl : 0 < l) (hl' : l ≤ L) (he : e ≤ residualGain n M * L)
    (ht : L ≤ e + a) :
    residualGain n M * l^2 ≤ polynomialGain n M * a^2 ∧
    ∀ (_ : 0 ≤ e), residualGain n M * l^2 +
        (productBound n * √M * e^2 + productBound n * (residualGain n M * l^2)) <
      polynomialGain n M * a^2 := by
  obtain ⟨hu,hv,hw⟩ := bounds n hM
  have hL := hl.trans_le hl'
  have h₀ := (polynomialGain_pos n M)
  have h₁ := residualGain_pos n M
  have h₂ := productBound_one n
  have hx : L ≤ 2*a := by
    linarith only [he,ht,mul_le_mul_of_nonneg_right (residualGain_half n M) hL.le]
  have hy : L^2 ≤ 4*a^2 := by nlinarith only [pow_le_pow_left₀ hL.le hx 2]
  have hz : 0 < polynomialGain n M * L^2 := by positivity
  have hA := mul_le_mul_of_nonneg_right hu (sq_nonneg L)
  have hB := mul_le_mul_of_nonneg_right hv (sq_nonneg L)
  have hC := mul_le_mul_of_nonneg_right hw (sq_nonneg L)
  have hD := mul_le_mul_of_nonneg_left hy h₀.le
  have hE := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hl' 2) h₁.le
  refine ⟨by linarith only [hz,hA,hD,hE],fun h₃ => ?_⟩
  have hF := mul_le_mul_of_nonneg_left hE (zero_le_one.trans h₂)
  have hG := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₃ he 2)
    (by positivity : 0 ≤ productBound n * √M)
  linarith only [hz,hA,hB,hC,hD,hE,hF,hG]

theorem criterion_of_one_sided (h : OneSided) : Criterion := by
  intro X Y V W _ _ _ _ _ n M η H l μ s ν f hn hr hs _ hf hl hl' hη ht
  by_contra! he
  obtain ⟨hsmall,hlo⟩ := scalar_contradiction hr.hM hl hl' he (centered_triangle μ s ν f)
  have hb := h hn hr (matMean_symm hs)
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (fnorm_nn _)
      ((matMean_fnorm _ _).trans hf) 2) hr.hη).trans (hη.trans hsmall))
  let B := matMean ν (fun x => square (f x))
  let A := square (matMean ν f)
  let T := (doubleSample μ s)ᵀ
  have hc := centered_upper hr hf
  have hu : nuclear (A*T) ≤ nuclear (B*T) + nuclear ((B-A)*T) := by
    rw [Matrix.sub_mul]
    apply le_trans _ (ScaleNuclear.sub_le _ _)
    rw [sub_sub_cancel]
  have hv := hb.trans (hu.trans (add_le_add ht hc))
  apply (hlo (ScaleNuclear.nonneg _)).not_ge
  exact hv.trans (add_le_add le_rfl (add_le_add le_rfl (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hη (productBound_pos _).le)))

theorem projected_of_criterion (h : Criterion) : Projected := by
  intro X Y V W _ _ _ _ _ n M η H l κ ζ μ s ν f P hn hr hs hH hf hl hl' hη hp ht hk hz he
  exact h hn hr hs hH hf hl hl' hη ((projected_upper hf hp ht hk hz).trans he)

end LogRank.TangentResidual
end

-- LogRank.ScaleAlgebra.Exchange
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A B W : Type}

def parallel (p : Equiv.Perm A × Equiv.Perm B) : Equiv.Perm (A ⊕ B) :=
  p.1.sumCongr p.2

lemma parallel_left (p : Equiv.Perm A × Equiv.Perm B) (i : A) :
    parallel p (.inl i) = .inl (p.1 i) := rfl

lemma parallel_right (p : Equiv.Perm A × Equiv.Perm B) (i : B) :
    parallel p (.inr i) = .inr (p.2 i) := rfl

lemma parallel_injective :
    Function.Injective (parallel (A := A) (B := B)) := by
  intro p q h
  apply Prod.ext
  · apply Equiv.ext
    intro i
    exact Sum.inl.inj (congrArg (fun σ : Equiv.Perm (A ⊕ B) => σ (.inl i)) h)
  apply Equiv.ext
  intro i
  exact Sum.inr.inj (congrArg (fun σ : Equiv.Perm (A ⊕ B) => σ (.inr i)) h)

variable [DecidableEq A]

def exchange (S : Finset A) : Equiv.Perm (A ⊕ A) :=
  let f := Sum.elim (fun i => if i ∈ S then Sum.inl i else Sum.inr i)
    (fun i => if i ∈ S then Sum.inr i else Sum.inl i)
  have h : Function.Involutive f := by
    rintro (i|i) <;> by_cases h : i ∈ S <;> simp [f,h]
  ⟨f,f,h,h⟩

lemma exchange_left (S : Finset A) (i : A) :
    exchange S (.inl i) = if i ∈ S then Sum.inl i else Sum.inr i := rfl

lemma exchange_right (S : Finset A) (i : A) :
    exchange S (.inr i) = if i ∈ S then Sum.inr i else Sum.inl i := rfl

lemma exchange_exchange (S : Finset A) (i : A ⊕ A) : exchange S (exchange S i) = i :=
  (exchange S).left_inv i

variable [Fintype A]

omit [DecidableEq A] in
lemma parallel_of_sides (σ : Equiv.Perm (A ⊕ A)) (h : ∀ i, (σ i).isLeft = i.isLeft) :
    ∃ p : Equiv.Perm A × Equiv.Perm A, σ = parallel p := by
  let l := fun i => Sum.elim id id (σ (.inl i))
  let r := fun i => Sum.elim id id (σ (.inr i))
  have hl (i : A) : σ (.inl i) = .inl (l i) := by
    have hh := h (.inl i)
    unfold l
    cases e : σ (.inl i) <;> simp [e] at hh ⊢
  have hr (i : A) : σ (.inr i) = .inr (r i) := by
    have hh := h (.inr i)
    unfold r
    cases e : σ (.inr i) <;> simp [e] at hh ⊢
  have il : Function.Injective l := by
    intro i j hij
    exact Sum.inl.inj (σ.injective ((hl i).trans ((congrArg _ hij).trans (hl j).symm)))
  have ir : Function.Injective r := by
    intro i j hij
    exact Sum.inr.inj (σ.injective ((hr i).trans ((congrArg _ hij).trans (hr j).symm)))
  refine ⟨(Equiv.ofBijective l (Finite.injective_iff_bijective.mp il),
    Equiv.ofBijective r (Finite.injective_iff_bijective.mp ir)),?_⟩
  apply Equiv.ext
  rintro (i|i)
  · exact hl i
  · exact hr i

omit [DecidableEq A] in
lemma align_sides (σ : Equiv.Perm (A ⊕ A)) :
    ∃ τ : Equiv.Perm A, ∀ i, (σ (.inr (τ i))).isLeft = !(σ (.inl i)).isLeft := by
  let x (i : A) := (σ (.inl i)).isLeft
  let y (i : A) := (σ (.inr i)).isLeft
  suffices ∃ τ : Equiv.Perm A, y ∘ τ = (fun i => !(x i)) from by
    obtain ⟨τ,hτ⟩ := this
    exact ⟨τ,congrFun hτ⟩
  apply perm_of_count
  intro q
  have hs := Equiv.sum_comp σ (fun i => q i.isLeft)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at hs
  apply Nat.add_left_cancel (n := ∑ i, q (x i))
  rw [show ∑ i, q (x i) + ∑ i, q (y i) = _ from hs]
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by cases x i <;> simp [add_comm]

theorem exchange_normal (σ : Equiv.Perm (A ⊕ A)) :
    ∃ (S : Finset A) (p q : Equiv.Perm A × Equiv.Perm A),
      σ * parallel p = parallel q * exchange S := by
  obtain ⟨τ,hτ⟩ := align_sides σ
  let S := univ.filter fun i : A => (σ (.inl i)).isLeft
  let p : Equiv.Perm A × Equiv.Perm A := (1,τ)
  let ρ := σ * parallel p * exchange S
  have hr (x : A ⊕ A) : (ρ x).isLeft = x.isLeft := by
    rcases x with i|i <;> by_cases h : (σ (.inl i)).isLeft <;>
      simp [ρ,p,exchange_left,exchange_right,S,h,parallel_left,parallel_right,hτ]
  obtain ⟨q,hq⟩ := parallel_of_sides ρ hr
  refine ⟨S,p,q,?_⟩
  rw [← hq]
  apply Equiv.ext
  intro i
  unfold ρ
  rw [Equiv.Perm.mul_apply _ (exchange S),Equiv.Perm.mul_apply _ (exchange S),
    exchange_exchange]

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Slots
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A B C W V : Type}

def splitWord (W : Type) (e : B ⊕ C ≃ A) : (A → W) ≃ (B → W) × (C → W) :=
  (Equiv.arrowCongr e.symm (Equiv.refl W)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

lemma splitWord_apply (e : B ⊕ C ≃ A) (x : A → W) :
    splitWord W e x = (fun i => x (e (.inl i)),fun i => x (e (.inr i))) := rfl

lemma splitWord_symm_left (e : B ⊕ C ≃ A) (x : B → W) (y : C → W) (i : B) :
    (splitWord W e).symm (x,y) (e (.inl i)) = x i := by
  have ht := (splitWord W e).apply_symm_apply (x,y)
  exact congrFun (congrArg Prod.fst ht) i

lemma splitWord_symm_right (e : B ⊕ C ≃ A) (x : B → W) (y : C → W) (i : C) :
    (splitWord W e).symm (x,y) (e (.inr i)) = y i := by
  have ht := (splitWord W e).apply_symm_apply (x,y)
  exact congrFun (congrArg Prod.snd ht) i

def shuffle (W : Type) (σ : Equiv.Perm (A ⊕ A)) : Equiv.Perm ((A → W) × (A → W)) :=
  let e := Equiv.sumArrowEquivProdArrow A A W
  e.symm.trans ((Equiv.arrowCongr σ.symm (Equiv.refl W)).trans e)

lemma shuffle_apply (σ : Equiv.Perm (A ⊕ A)) (x y : A → W) :
    shuffle W σ (x,y) =
      (fun i => Sum.elim x y (σ (.inl i)),fun i => Sum.elim x y (σ (.inr i))) := rfl

lemma shuffle_mul (σ τ : Equiv.Perm (A ⊕ A)) (x : (A → W) × (A → W)) :
    shuffle W (σ * τ) x = shuffle W τ (shuffle W σ x) := by
  let e := Equiv.sumArrowEquivProdArrow A A W
  change e _ = e ((e.symm (e _)) ∘ _)
  rw [Equiv.symm_apply_apply]
  rfl

lemma shuffle_parallel (p : Equiv.Perm A × Equiv.Perm A) (x : (A → W) × (A → W)) :
    shuffle W (parallel p) x = (x.1 ∘ p.1,x.2 ∘ p.2) := rfl

abbrev Words (W : Type) (S : Finset A) := ↥S → W

variable [Fintype A] [DecidableEq A]

def halves (S : Finset A) : ↥S ⊕ ↥(Sᶜ) ≃ A :=
  let e : ↥(Sᶜ) ≃ {i // i ∉ S} :=
    ⟨fun i => ⟨i.val,mem_compl.mp i.property⟩,
      fun i => ⟨i.val,mem_compl.mpr i.property⟩,fun _ => rfl,fun _ => rfl⟩
  (Equiv.sumCongr (Equiv.refl ↥S) e).trans (Equiv.sumCompl (· ∈ S))

lemma halves_inl (S : Finset A) (i : S) : halves S (.inl i) = i.val := rfl

lemma halves_inr (S : Finset A) (i : ↥(Sᶜ)) : halves S (.inr i) = i.val := rfl

abbrev cutWords (W : Type) (S : Finset A) :
    (A → W) ≃ Words W S × Words W (Sᶜ) := splitWord W (halves S)

lemma cutWords_apply (S : Finset A) (x : A → W) :
    cutWords W S x = (fun i => x i.val,fun i => x i.val) := rfl

lemma exchange_cut_left (S : Finset A) (x y : A → W) :
    cutWords W S (shuffle W (exchange S) (x,y)).1 =
      ((cutWords W S x).1,(cutWords W S y).2) := by
  apply Prod.ext
  · funext i
    simp [cutWords_apply,shuffle_apply,exchange_left]
  · funext i
    simp [cutWords_apply,shuffle_apply,exchange_left,mem_compl.mp i.property]

lemma exchange_cut_right (S : Finset A) (x y : A → W) :
    cutWords W S (shuffle W (exchange S) (x,y)).2 =
      ((cutWords W S y).1,(cutWords W S x).2) := by
  apply Prod.ext
  · funext i
    simp [cutWords_apply,shuffle_apply,exchange_right]
  · funext i
    simp [cutWords_apply,shuffle_apply,exchange_right,mem_compl.mp i.property]

variable [Fintype B] [DecidableEq B]

def cutAt (S : Finset A) (T : Finset B) (F : Matrix (A → W) (B → V) ℝ) :
    Matrix (Words W S × Words W (Sᶜ)) (Words V T × Words V (Tᶜ)) ℝ :=
  F.submatrix (cutWords W S).symm (cutWords V T).symm

lemma cutAt_apply (S : Finset A) (T : Finset B) (F : Matrix (A → W) (B → V) ℝ)
    (x : A → W) (y : B → V) :
    cutAt S T F (cutWords W S x) (cutWords V T y) = F x y := by
  rw [cutAt,Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Partition
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

abbrev Blocks (A : Type) := Finset (Finset A)

variable {A : Type} {p q r : Blocks A} {C D S T : Finset A}

structure Packing (p : Blocks A) : Prop where
  nonempty : ∀ C ∈ p, C.Nonempty
  disjoint : ∀ C ∈ p, ∀ D ∈ p, C ≠ D → Disjoint C D

lemma packing_empty : Packing (∅ : Blocks A) := by
  constructor <;> simp

lemma packing_single (h : C.Nonempty) : Packing {C} := by
  constructor <;> simp [h]

lemma Packing.sub (h : Packing p) (h' : q ⊆ p) : Packing q :=
  ⟨fun _ hc => h.nonempty _ (h' hc),fun _ hc _ hd => h.disjoint _ (h' hc) _ (h' hd)⟩

variable [DecidableEq A]

def covered (p : Blocks A) := p.biUnion id

@[simp] lemma covered_empty : covered (∅ : Blocks A) = ∅ := by simp [covered]
@[simp] lemma covered_single (C : Finset A) : covered {C} = C := by simp [covered]

lemma covered_union (p q : Blocks A) : covered (p ∪ q) = covered p ∪ covered q :=
  union_biUnion

lemma covered_insert (p : Blocks A) (C : Finset A) :
    covered (insert C p) = C ∪ covered p := biUnion_insert

lemma subset_covered (h : C ∈ p) : C ⊆ covered p :=
  fun _ hx => mem_biUnion.mpr ⟨C,h,hx⟩

lemma covered_mono (h : p ⊆ q) : covered p ⊆ covered q := by
  rw [covered,biUnion_subset_iff_forall_subset]
  exact fun C hc => subset_covered (h hc)

omit [DecidableEq A] in
lemma Packing.ne_empty (h : Packing p) (hc : C ∈ p) : C ≠ ∅ :=
  (h.nonempty _ hc).ne_empty

lemma Packing.empty_iff (h : Packing p) : covered p = ∅ ↔ p = ∅ := by
  refine ⟨fun he => eq_empty_iff_forall_notMem.mpr fun C hc => ?_,by rintro rfl; simp⟩
  obtain ⟨x,hx⟩ := h.nonempty C hc
  have ht := subset_covered hc hx
  rw [he] at ht
  exact notMem_empty _ ht

lemma Packing.card (h : Packing p) : (covered p).card = ∑ C ∈ p, C.card := by
  apply card_biUnion (t := id)
  exact fun C hc D hd => h.disjoint C hc D hd

lemma packing_disjoint (h : Packing p) (h' : Disjoint (covered p) (covered q)) :
    Disjoint p q := by
  rw [Finset.disjoint_left]
  intro C hp hq
  obtain ⟨x,hx⟩ := h.nonempty C hp
  exact Finset.disjoint_left.mp h' (subset_covered hp hx) (subset_covered hq hx)

lemma Packing.separate (h : Packing p) (hq : q ⊆ p) (hr : r ⊆ p) (hd : Disjoint q r) :
    Disjoint (covered q) (covered r) := by
  rw [covered,covered,disjoint_biUnion_left]
  intro C hc
  rw [disjoint_biUnion_right]
  exact fun D hD => h.disjoint _ (hq hc) _ (hr hD)
    (Finset.disjoint_iff_ne.mp hd C hc D hD)

lemma Packing.join (hp : Packing p) (hq : Packing q) (h : Disjoint (covered p) (covered q)) :
    Packing (p ∪ q) := by
  constructor
  · intro C hc
    exact (mem_union.mp hc).elim (hp.nonempty C) (hq.nonempty C)
  intro C hc D hd hn
  rcases mem_union.mp hc with hc|hc <;> rcases mem_union.mp hd with hd|hd
  · exact hp.disjoint _ hc _ hd hn
  · exact Disjoint.mono (subset_covered hc) (subset_covered hd) h
  · exact Disjoint.mono (subset_covered hc) (subset_covered hd) h.symm
  · exact hq.disjoint _ hc _ hd hn

lemma Packing.diff (hp : Packing p) (h : q ⊆ p) :
    covered (p \ q) = covered p \ covered q := by
  have hd : Disjoint q (p \ q) := Finset.disjoint_left.mpr fun _ hq ht => (mem_sdiff.mp ht).2 hq
  have hs := hp.separate h sdiff_subset hd
  rw [← union_sdiff_cancel_left hs,← covered_union,union_sdiff_of_subset h]

lemma Packing.insert_iff {C : Finset A} (h : C ∉ p) :
    Packing (insert C p) ↔ C.Nonempty ∧ Packing p ∧ Disjoint C (covered p) := by
  constructor
  · intro hp
    have hd : Disjoint ({C} : Blocks A) p := by simp [h]
    have ht := hp.separate (singleton_subset_iff.mpr (mem_insert_self _ _))
      (subset_insert _ _) hd
    rw [covered_single] at ht
    exact ⟨hp.nonempty C (mem_insert_self _ _),hp.sub (subset_insert _ _),ht⟩
  rintro ⟨hc,hp,hd⟩
  simpa only [singleton_union] using (packing_single hc).join hp (by simpa)

variable [Fintype A]

def parts (S : Finset A) : Finset (Blocks A) :=
  univ.filter (fun p => Packing p ∧ covered p = S)

@[simp] lemma mem_parts : p ∈ parts S ↔ Packing p ∧ covered p = S := by simp [parts]

lemma parts_empty : parts (∅ : Finset A) = {∅} := by
  ext p
  rw [mem_parts,mem_singleton]
  refine ⟨fun h => h.1.empty_iff.mp h.2,?_⟩
  rintro rfl
  exact ⟨packing_empty,covered_empty⟩

lemma remaining_disjoint (h : q ∈ parts (S \ covered p)) :
    Disjoint (covered p) (covered q) := by
  rw [(mem_parts.mp h).2]
  exact Finset.disjoint_left.mpr fun _ hp ht => (mem_sdiff.mp ht).2 hp

lemma remaining_join (hp : Packing p) (hs : covered p ⊆ S)
    (hq : q ∈ parts (S \ covered p)) : p ∪ q ∈ parts S := by
  refine mem_parts.mpr ⟨hp.join (mem_parts.mp hq).1 (remaining_disjoint hq),?_⟩
  rw [covered_union,(mem_parts.mp hq).2,union_sdiff_of_subset hs]

lemma sum_containing {M : Type} [AddCommMonoid M] (hp : Packing p) (hs : covered p ⊆ S)
    (f : Blocks A → M) :
    ∑ r ∈ parts S with p ⊆ r, f r = ∑ q ∈ parts (S \ covered p), f (p ∪ q) := by
  refine sum_bij' (fun r _ => r \ p) (fun q _ => p ∪ q) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨hr,hp'⟩ := mem_filter.mp hr
    obtain ⟨h,e⟩ := mem_parts.mp hr
    exact mem_parts.mpr ⟨h.sub sdiff_subset,by rw [h.diff hp',e]⟩
  · intro q hq
    exact mem_filter.mpr ⟨remaining_join hp hs hq,subset_union_left⟩
  · exact fun _ hr => union_sdiff_of_subset (mem_filter.mp hr).2
  · exact fun _ hq => union_sdiff_cancel_left (packing_disjoint hp (remaining_disjoint hq))
  · intro r hr
    rw [union_sdiff_of_subset (mem_filter.mp hr).2]

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Split
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A : Type} [Fintype A] [DecidableEq A]
  {p q r : Blocks A} {C S : Finset A}

def Mixed (S C : Finset A) : Prop := (C ∩ S).Nonempty ∧ (C ∩ Sᶜ).Nonempty

lemma Mixed.compl (h : Mixed S C) : Mixed Sᶜ C := by
  rw [Mixed,compl_compl]
  exact h.symm

lemma Mixed.outside (h : Mixed S C) : ¬ C ⊆ S := by
  obtain ⟨i,hi⟩ := h.2
  exact fun hs => mem_compl.mp (mem_inter.mp hi).2 (hs (mem_inter.mp hi).1)

lemma mixed_or (S C : Finset A) : Mixed S C ∨ C ⊆ S ∨ C ⊆ Sᶜ := by
  by_cases hl : C ⊆ S
  · exact .inr (.inl hl)
  by_cases hr : C ⊆ Sᶜ
  · exact .inr (.inr hr)
  simp only [Finset.subset_iff,not_forall,exists_prop,mem_compl,not_not] at hl hr
  obtain ⟨i,hi,hni⟩ := hl
  obtain ⟨j,hj,hnj⟩ := hr
  exact .inl ⟨⟨j,mem_inter.mpr ⟨hj,hnj⟩⟩,⟨i,mem_inter.mpr ⟨hi,mem_compl.mpr hni⟩⟩⟩

def crossings (S : Finset A) : Finset (Blocks A) :=
  univ.filter fun p => Packing p ∧ ∀ C ∈ p, Mixed S C

@[simp] lemma mem_crossings :
    p ∈ crossings S ↔ Packing p ∧ ∀ C ∈ p, Mixed S C := by simp [crossings]

lemma empty_crossings (S : Finset A) : ∅ ∈ crossings S :=
  mem_crossings.mpr ⟨packing_empty,by simp⟩

lemma crossings_compl (h : p ∈ crossings S) : p ∈ crossings Sᶜ :=
  mem_crossings.mpr ⟨(mem_crossings.mp h).1,fun C hc => ((mem_crossings.mp h).2 C hc).compl⟩

omit [Fintype A] in
def inside (S : Finset A) (p : Blocks A) : Blocks A := p.filter (· ⊆ S)

def mixedBlocks (S : Finset A) (p : Blocks A) : Blocks A := p.filter (Mixed S)

lemma mixedBlocks_mem (S : Finset A) (hp : Packing p) : mixedBlocks S p ∈ crossings S :=
  mem_crossings.mpr ⟨hp.sub (filter_subset _ _),fun _ hc => (mem_filter.mp hc).2⟩

lemma mixedBlocks_compl (S : Finset A) (p : Blocks A) :
    mixedBlocks Sᶜ p = mixedBlocks S p := by
  ext C
  simp only [mixedBlocks,mem_filter,Mixed,compl_compl]
  tauto

lemma split_family (S : Finset A) (p : Blocks A) :
    mixedBlocks S p ∪ (inside S p ∪ inside Sᶜ p) = p := by
  ext C
  simp only [mem_union,mixedBlocks,inside,mem_filter]
  have := mixed_or S C
  tauto

lemma inside_mem (S : Finset A) (h : p ∈ parts univ) :
    inside S p ∈ parts (S \ covered (mixedBlocks S p)) := by
  obtain ⟨hp,he⟩ := mem_parts.mp h
  refine mem_parts.mpr ⟨hp.sub (filter_subset _ _),?_⟩
  have hd : Disjoint (inside S p) (mixedBlocks S p) := by
    exact Finset.disjoint_left.mpr fun _ hc ht =>
      (mem_filter.mp ht).2.outside (mem_filter.mp hc).2
  have hh := hp.separate (filter_subset (· ⊆ S) p) (filter_subset (Mixed S) p) hd
  ext i
  rw [mem_sdiff]
  constructor
  · intro hi
    refine ⟨?_,Finset.disjoint_left.mp hh hi⟩
    obtain ⟨C,hc,hic⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hc).2 hic
  · rintro ⟨hi,hn⟩
    obtain ⟨C,hc,hic⟩ := mem_biUnion.mp (show i ∈ covered p by rw [he]; simp)
    refine mem_biUnion.mpr ⟨C,mem_filter.mpr ⟨hc,?_⟩,hic⟩
    rcases mixed_or S C with hm|hl|hr
    · exact (hn (subset_covered (show C ∈ mixedBlocks S p from mem_filter.mpr ⟨hc,hm⟩) hic)).elim
    · exact hl
    · exact (mem_compl.mp (hr hic) hi).elim

lemma inside_right_mem (S : Finset A) (h : p ∈ parts univ) :
    inside Sᶜ p ∈ parts (Sᶜ \ covered (mixedBlocks S p)) := by
  simpa only [mixedBlocks_compl] using inside_mem Sᶜ h

lemma rejoin_parts (hq : q ∈ parts (S \ covered p)) (hr : r ∈ parts (Sᶜ \ covered p)) :
    q ∪ r ∈ parts (univ \ covered p) := by
  obtain ⟨hq,eq⟩ := mem_parts.mp hq
  obtain ⟨hr,er⟩ := mem_parts.mp hr
  refine mem_parts.mpr ⟨hq.join hr ?_,?_⟩
  · rw [eq,er]
    exact Disjoint.mono sdiff_subset sdiff_subset disjoint_compl_right
  rw [covered_union,eq,er]
  ext i
  simp only [mem_sdiff,mem_union,mem_compl,mem_univ]
  tauto

lemma confined_subset (hq : q ∈ parts (S \ covered p)) (hc : C ∈ q) : C ⊆ S := by
  have h := subset_covered hc
  rw [(mem_parts.mp hq).2] at h
  exact h.trans sdiff_subset

lemma rejoin_mixed (hp : p ∈ crossings S)
    (hq : q ∈ parts (S \ covered p)) (hr : r ∈ parts (Sᶜ \ covered p)) :
    mixedBlocks S (p ∪ (q ∪ r)) = p := by
  ext C
  rw [mixedBlocks,mem_filter,mem_union,mem_union]
  constructor
  · rintro ⟨hc|hc|hc,hm⟩
    · exact hc
    · exact (hm.outside (confined_subset hq hc)).elim
    · exact (hm.compl.outside (confined_subset hr hc)).elim
  exact fun hc => ⟨.inl hc,(mem_crossings.mp hp).2 C hc⟩

lemma rejoin_left (hp : p ∈ crossings S)
    (hq : q ∈ parts (S \ covered p)) (hr : r ∈ parts (Sᶜ \ covered p)) :
    inside S (p ∪ (q ∪ r)) = q := by
  ext C
  rw [inside,mem_filter,mem_union,mem_union]
  constructor
  · rintro ⟨hc|hc|hc,hs⟩
    · exact ((mem_crossings.mp hp).2 C hc).outside hs |>.elim
    · exact hc
    · obtain ⟨i,hi⟩ := (mem_parts.mp hr).1.nonempty C hc
      exact (mem_compl.mp (confined_subset hr hc hi) (hs hi)).elim
  exact fun hc => ⟨.inr (.inl hc),confined_subset hq hc⟩

lemma rejoin_right (hp : p ∈ crossings S)
    (hq : q ∈ parts (S \ covered p)) (hr : r ∈ parts (Sᶜ \ covered p)) :
    inside Sᶜ (p ∪ (q ∪ r)) = r := by
  rw [union_comm q]
  exact rejoin_left (crossings_compl hp) hr (by simpa only [compl_compl])

lemma sum_mixed {M : Type} [AddCommMonoid M] (hp : p ∈ crossings S) (f : Blocks A → M) :
    ∑ u ∈ parts univ with mixedBlocks S u = p, f u =
      ∑ q ∈ parts (S \ covered p), ∑ r ∈ parts (Sᶜ \ covered p), f (p ∪ (q ∪ r)) := by
  rw [← sum_product' (f := fun q r => f (p ∪ (q ∪ r)))]
  refine sum_bij' (fun u _ => (inside S u,inside Sᶜ u))
    (fun z _ => p ∪ (z.1 ∪ z.2)) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨hu',rfl⟩ := mem_filter.mp hu
    exact mem_product.mpr ⟨inside_mem S hu',inside_right_mem S hu'⟩
  · intro z hz
    obtain ⟨hq,hr⟩ := mem_product.mp hz
    exact mem_filter.mpr ⟨remaining_join (mem_crossings.mp hp).1
      (subset_univ _) (rejoin_parts hq hr),rejoin_mixed hp hq hr⟩
  · intro u hu
    rw [← (mem_filter.mp hu).2,split_family]
  · intro z hz
    obtain ⟨hq,hr⟩ := mem_product.mp hz
    exact Prod.ext (rejoin_left hp hq hr) (rejoin_right hp hq hr)
  · intro u hu
    rw [← (mem_filter.mp hu).2,split_family]

theorem sum_splitting {M : Type} [AddCommMonoid M] (S : Finset A) (f : Blocks A → M) :
    ∑ u ∈ parts univ, f u = ∑ p ∈ crossings S,
      ∑ q ∈ parts (S \ covered p), ∑ r ∈ parts (Sᶜ \ covered p), f (p ∪ (q ∪ r)) := by
  rw [← sum_fiberwise_of_maps_to (g := mixedBlocks S)
    (fun p hp => mixedBlocks_mem S (mem_parts.mp hp).1) f]
  exact sum_congr rfl fun _ hp => sum_mixed hp f

def sliced (S : Finset A) (p : Blocks A) := p.image (· ∩ S)

lemma sliced_inj (hp : p ∈ crossings S) : Set.InjOn (fun C => C ∩ S) (↑p : Set (Finset A)) := by
  intro C hc D hd he
  obtain ⟨i,hi⟩ := ((mem_crossings.mp hp).2 C hc).1
  change C ∩ S = D ∩ S at he
  have hi' : i ∈ D ∩ S := he ▸ hi
  by_contra hn
  exact Finset.disjoint_left.mp ((mem_crossings.mp hp).1.disjoint _ hc _ hd hn)
    (mem_inter.mp hi).1 (mem_inter.mp hi').1

omit [Fintype A] in
lemma covered_sliced (S : Finset A) (p : Blocks A) :
    covered (sliced S p) = covered p ∩ S := by
  ext i
  simp only [covered,sliced,mem_biUnion,mem_image,id_eq,mem_inter]
  constructor
  · rintro ⟨_,⟨C,hc,rfl⟩,hi⟩
    exact ⟨⟨C,hc,(mem_inter.mp hi).1⟩,(mem_inter.mp hi).2⟩
  rintro ⟨⟨C,hc,hi⟩,hs⟩
  exact ⟨_,⟨C,hc,rfl⟩,mem_inter.mpr ⟨hi,hs⟩⟩

lemma packing_sliced (hp : p ∈ crossings S) : Packing (sliced S p) := by
  constructor
  · intro _ hc
    obtain ⟨C,hcp,rfl⟩ := mem_image.mp hc
    exact ((mem_crossings.mp hp).2 C hcp).1
  intro _ hc _ hd hn
  obtain ⟨C,hcp,rfl⟩ := mem_image.mp hc
  obtain ⟨D,hdp,rfl⟩ := mem_image.mp hd
  exact Disjoint.mono inter_subset_left inter_subset_left
    ((mem_crossings.mp hp).1.disjoint _ hcp _ hdp (fun h => hn (by rw [h])))

lemma sliced_card (hp : p ∈ crossings S) : (sliced S p).card = p.card :=
  card_image_of_injOn (sliced_inj hp)

lemma within_parts (hp : p ∈ crossings S) (hq : q ∈ parts (S \ covered p)) :
    sliced S p ∪ q ∈ parts S := by
  have h : covered (sliced S p) ⊆ S := (covered_sliced S p) ▸ inter_subset_right
  apply remaining_join (packing_sliced hp) h
  rwa [covered_sliced,show S \ (covered p ∩ S) = S \ covered p by
    ext; simp]

end LogRank.ScaleAlgebra
end
