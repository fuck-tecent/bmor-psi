import Conjectures.LogRank.SzQuarter.Part27

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.TangentOptimize.Series
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {K D W η : ℝ} {A : X → Mat V} {Y' : X → Matrix V Z ℝ}
    {C : Matrix V Z ℝ}

lemma finite_series (hk : 0 < K) (hW : 0 ≤ W)
    (ha : Realizes μ A K (1-η) D) (hc : Op C (η*W))
    (hb : ∀ x, 0 < μ x → Op (Y' x) W)
    (he : ∀ x, 0 < μ x → Y' x = A x * Y' x + C) (k : ℕ) :
    ∃ G : X → Matrix V Z ℝ, Realizes μ G K W ((k:ℝ)*D) ∧
      ∀ x, 0 < μ x → Op (Y' x-G x) ((1-η)^k * W) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,zero_mul,pow_zero,one_mul]
    exact ⟨_,Realizes.const μ K ((Op.zero Z V).mono hW),
      fun x hx => by simpa only [sub_zero] using hb x hx⟩
  | succ k ih =>
    obtain ⟨G,hg,hr⟩ := ih
    refine ⟨fun x => A x * G x + C,?_,fun x hx => ?_⟩
    · have ht := (ha.comp hg hk).add_const hc
      rw [show (1-η)*W + η*W = W by ring,
        show D + (k:ℝ)*D = (↑(k+1):ℝ)*D by push_cast; ring] at ht
      exact ht
    · have ht := (ha.bound hx).comp (hr x hx)
      rw [show (1-η)*((1-η)^k*W) = (1-η)^(k+1)*W by rw [pow_succ']; ring] at ht
      dsimp only
      rw [he _ hx,add_sub_add_right_eq_sub,← Matrix.mul_sub]
      exact ht

lemma decay_le (hη : 0 ≤ η) (hη' : η ≤ 1) (k : ℕ) :
    (1-η)^k * (k*η) ≤ 1 := by
  calc
    _ ≤ (1-η)^k * (1+η)^k := mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left zero_le_one).trans (one_add_mul_le_pow (by linarith) _))
      (pow_nonneg (by linarith) _)
    _ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)

lemma decay_target (hη : 0 ≤ η) (hη' : η ≤ 1) {δ : ℝ} (hd : 0 < δ)
    {k : ℕ} (hk : W ≤ k*η*δ) : (1-η)^k * W ≤ δ := by
  refine (mul_le_mul_of_nonneg_left hk (pow_nonneg (by linarith) _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hd.le (decay_le hη hη' _)

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Length
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def step (R : ℝ) := 1 / (R^9)^2
def length (R δ : ℝ) := ⌈(2*R^3)/(step R/2 * δ)⌉₊
def mapCost (D R : ℝ) := (2+D+R)^32

variable {R D δ : ℝ}

lemma step_pos (hr : 100 ≤ R) : 0 < step R := by unfold step; positivity

lemma step_le (hr : 100 ≤ R) : step R ≤ 1 :=
  div_le_one_of_le₀ (one_le_pow₀ (one_le_pow₀ (by linarith))) (sq_nonneg _)

lemma length_target (hr : 100 ≤ R) (hd : 0 < δ) :
    (1-step R/2)^(length R δ) * (2*R^3) ≤ δ := by
  have hp := step_pos hr
  refine decay_target (by positivity) (by linarith only [step_le hr]) hd ?_
  rw [mul_assoc]
  exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)

lemma length_bound (hr : 100 ≤ R) (hd : 0 < δ) (hd' : δ ≤ 1) (hD : 1 ≤ D) :
    (length R δ:ℝ)*(5*D) ≤ mapCost D R / δ := by
  have hp := step_pos hr
  let N := 2+D+R
  have hn : 2 ≤ N := by unfold N; linarith
  have hR : PowerLimit N 1 R := PowerLimit.basic hn (by linarith) (by unfold N; linarith)
  have hD' : PowerLimit N 1 D := PowerLimit.basic hn (by linarith) (by unfold N; linarith)
  have h5 : PowerLimit N 1 5 := PowerLimit.basic hn (by norm_num) (by unfold N; linarith)
  have h4 := h5.mono (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have h : PowerLimit N 23 (4*R^21 + 1) := (h4.mul (hR.pow 21)).add (PowerLimit.one hn)
  rw [le_div_iff₀ hd,mul_right_comm]
  refine le_trans ?_ ((h.mul (h5.mul hD')).inc (by decide : 23+(1+1) ≤ 32)).le
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 2*R^3/(step R/2*δ))).le hd.le).trans ?_
  rw [add_mul,one_mul,div_mul_eq_div_div,div_mul_cancel₀ _ hd.ne']
  refine add_le_add ?_ hd'
  unfold step
  exact le_of_eq (by field_simp; ring)

lemma twice_cube (hr : 100 ≤ R) (hD : 1 ≤ D) :
    2*R^3 ≤ mapCost D R := by
  have hn : 2 ≤ 2+D+R := by linarith
  have h := PowerLimit.basic hn (by linarith : 0 ≤ R) (by linarith)
  exact (((h.mono (by norm_num : (0:ℝ) ≤ 2) (by linarith)).mul (h.pow 3)).inc
    (by decide : 1+1*3 ≤ 32)).le

lemma stepCost_bound (hr : 100 ≤ R) (hD : 1 ≤ D) :
    4*mapCost D R*(4*mapCost D R) ≤ stepCost D R := by
  have hn : 2 ≤ 2+D+R := by linarith
  have h4 := PowerLimit.basic hn (by norm_num : (0:ℝ) ≤ 4) (by linarith)
  have h : PowerLimit (2+D+R) 32 (mapCost D R) := ⟨hn,by unfold mapCost; positivity,le_rfl⟩
  exact (((h4.mul h).mul (h4.mul h)).inc (by decide : 1+32+(1+32) ≤ 100)).le

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Inverse
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {K D H R : ℝ} {T : Matrix Z V ℝ} {J : X → Matrix Y V ℝ}

lemma model_solve (hk : 2 ≤ K) (hd : 1 ≤ D) (hr : 100 ≤ R) (hh : 1 ≤ H) (hh' : H ≤ R)
    (ht : Op T R)
    {s : Signal μ S} (hs : (Fintype.card S : ℝ) ≤ K^(5*D))
    {B : Matrix Y (V × S) ℝ} (hb : Op B (R^3))
    (he : ∀ x, 0 < μ x → ∀ v, B *ᵥ prodVec v (s.v x) = J x *ᵥ v) :
    Models μ (fun x => solve H T (J x)) K (mapCost D R) := by
  let η := step R
  let P x := relax H η T (J x)
  let C := η • (H^2 • Tᵀ)
  let A x := solve H T (J x)
  have hp : 0 < η := step_pos hr
  have hs' : Op (T ⊗ₖ (1 : Mat S)) R := by simpa only [mul_one] using ht.kron (Op.one S)
  have ha : Realizes μ P K (1-η/2) (5*D) := by
    refine ⟨S,_,s,relax H η (T ⊗ₖ (1 : Mat S)) B,hs,
      relax_op hp (step_le hr) ?_ (normal_op hr hh hh' hs' hb),fun x hx => ?_⟩
    · rw [show η = 1/(R^9)^2 from rfl, div_mul_cancel₀ _ (by positivity)]
    · exact (relax_eval (s.unit x hx) (he x hx) H η T).symm
  have hc : Op C (η/2*(2*R^3)) := by
    refine ((ht.transpose.scale (sq_nonneg H)).scale hp.le).mono ?_
    rw [show η/2*(2*R^3) = η*(R^2*R) by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hh' _) (by positivity)) hp.le
  have hl : H^2 ≤ 2*R^3 := by
    refine (pow_le_pow_left₀ (by linarith) hh' _).trans ?_
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ R) (by decide : 2 ≤ 3)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hl' := hl.trans (twice_cube hr hd)
  have hlow : 2 ≤ mapCost D R := le_trans
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by linarith))) (twice_cube hr hd)
  have heq (x : X) : A x = P x * A x + C := by
    simp only [A,P,relax,C,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,normal_solve,
      sub_add_cancel]
  refine ⟨hlow,fun x _ => (solve_op T (J x) hh).mono hl',fun δ hδ hδ' => ?_⟩
  obtain ⟨G,hg,her⟩ := finite_series (by linarith only [hk]) (by positivity)
    ha hc (Y' := A) (fun x _ => (solve_op T (J x) hh).mono hl)
    (fun x _ => heq x) (length R δ)
  exact ⟨G,hg.mono (by linarith only [hk]) (twice_cube hr hd)
    (length_bound hr hδ hδ' hd),fun x hx => (her _ hx).mono (length_target hr hδ)⟩

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Stationary
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

structure Point (X Y Z V : Type) where
  Q : Matrix Y (V × V) ℝ
  F : Matrix Y V ℝ
  T : Matrix Z V ℝ
  x : X → V → ℝ
  h : X → Y → ℝ
  c : V → ℝ
  d : Z → ℝ

namespace Point

variable (g : Point X Y Z V)

def J (z : X) := jac g.Q g.F (g.x z)

def remainder (H : ℝ) (z : X) :=
  H^2 • ((g.J z)ᵀ *ᵥ g.h z) - (penaltyMap g.T *ᵥ g.x z + g.c)

def output (H : ℝ) : Route X Y Z where
  I := V
  variableField := normalized H g.x
  residual := g.h
  aux z := solve H g.T (g.J z)
  old z := g.J z * solve H g.T (g.J z)

structure Good (μ : Law X) (u : X → Y → ℝ) (y : X → Z → ℝ)
    (K D H R A β : ℝ) : Prop where
  base : 2 ≤ K
  dim : 1 ≤ D
  dimV : (Fintype.card V : ℝ) ≤ K^(4*D)
  dimY : (Fintype.card Y : ℝ) ≤ K^(3*D)
  low : 100 ≤ R
  oneH : 1 ≤ H
  hH : H ≤ R
  oneA : 1 ≤ A
  hA : A ≤ R
  normQ : Op g.Q A
  normF : Op g.F R
  normT : Op g.T R
  normX : Bdd μ g.x H
  normH : Bdd μ g.h 1
  normC : vnorm g.c ≤ R^3
  normD : vnorm g.d ≤ R^3
  residual : ∀ z, 0 < μ z → g.h z = u z - polynomial g.Q g.F (g.x z)
  next : ∀ z, 0 < μ z → y z = g.T *ᵥ g.x z - g.d
  error : Bdd μ (g.remainder H) (2*R^3*β)
  precision : 0 < β

end Point

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Pair
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def pair (μ : Law X) (f g : X → V → ℝ) := μ.E (fun x => f x ⬝ᵥ g x)

lemma pair_cs (μ : Law X) (f g : X → V → ℝ) :
    |pair μ f g| ≤ rms μ f * rms μ g := rms_cs _ _ _

lemma pair_sub (μ : Law X) (f g h : X → V → ℝ) :
    pair μ f (g-h) = pair μ f g - pair μ f h := by
  simp only [pair,Pi.sub_apply,dotProduct_sub,Law.E_sub]

lemma pair_sub_left (μ : Law X) (f g h : X → V → ℝ) :
    pair μ (f-g) h = pair μ f h - pair μ g h := by
  simp only [pair,Pi.sub_apply,sub_dotProduct,Law.E_sub]

lemma pair_add (μ : Law X) (f g h : X → V → ℝ) :
    pair μ f (g+h) = pair μ f g + pair μ f h := by
  simp only [pair,Pi.add_apply,dotProduct_add,Law.E_add]

lemma pair_smul (μ : Law X) (f g : X → V → ℝ) (c : ℝ) :
    pair μ f (c • g) = c * pair μ f g := by
  simp only [pair,Pi.smul_apply,dotProduct_smul,smul_eq_mul,Law.E_mul_left]

lemma pair_bound {μ : Law X} {f g : X → V → ℝ} {a b : ℝ}
    (hh : rms μ f ≤ a) (hg : rms μ g ≤ b) : |pair μ f g| ≤ a*b :=
  (pair_cs _ _ _).trans (mul_le_mul hh hg (rms_nn _ _) ((rms_nn _ _).trans hh))

lemma pair_move (μ : Law X) (f : X → U × Y → ℝ) (g : X → U × V → ℝ)
    (A : X → Matrix Y V ℝ) :
    pair μ f (move A g) = pair μ (move (fun x => (A x)ᵀ) f) g := by
  simp only [pair,move_apply,mv_dot,marked,kron_trans,transpose_one]

lemma pair_adjoint (μ : Law X) (f : X → U × V → ℝ) (g : X → U × Y → ℝ)
    (A : X → Matrix Y V ℝ) :
    pair μ f (move (fun x => (A x)ᵀ) g) = pair μ (move A f) g := by
  rw [pair_move]
  simp only [transpose_transpose]

lemma rms_move {A : X → Matrix Y V ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hA : ∀ x, 0 < μ x → Op (A x) a) (g : X → U × V → ℝ) :
    rms μ (move A g) ≤ a * rms μ g := by
  refine rms_comp ha fun x hx => ?_
  rw [move_apply]
  exact (marked_op _ (hA _ hx)).apply _

omit [Fintype X] [Fintype Y] [Fintype U] in
lemma move_comp (A : X → Matrix Y V ℝ) (B : X → Matrix V Z ℝ) (g : X → U × Z → ℝ) :
    move (fun x => A x * B x) g = move A (move B g) := by
  ext x i
  exact congrFun (congrFun (lift_move (A x) B g).symm x) i

omit [Fintype X] [Fintype Y] [Fintype U] in
lemma move_sub (A : X → Matrix Y V ℝ) (g h : X → U × V → ℝ) :
    move A (g-h) = move A g - move A h := by
  ext x i
  simp [move,liftField,mul_sub,Finset.sum_sub_distrib]

omit [Fintype X] [Fintype Y] [Fintype U] in
lemma move_plus (A B : X → Matrix Y V ℝ) (g : X → U × V → ℝ) :
    move (A+B) g = move A g + move B g := by
  ext x i
  simp [move,liftField,add_mul,Finset.sum_add_distrib]

omit [Fintype X] [Fintype Y] [Fintype U] in
lemma move_smul (A : X → Matrix Y V ℝ) (g : X → U × V → ℝ) (c : ℝ) :
    move (c • A) g = c • move A g := by
  ext x i
  simp [move,liftField,mul_assoc,Finset.mul_sum]

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Linear
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable (W : Matrix (X × U) X ℝ)

omit [Fintype U] [Fintype V] in
lemma action_congr (hw : ∀ x i y, μ y = 0 → W (x,i) y = 0)
    {f g : X → V → ℝ} (h : ∀ x, 0 < μ x → f x = g x) : action W f = action W g := by
  ext x i
  apply sum_congr rfl
  intro y _
  rcases (μ.nn y).eq_or_lt with hy|hy
  · rw [hw x i.1 y hy.symm,zero_mul,zero_mul]
  rw [h y hy]

omit [Fintype U] [Fintype V] in
lemma action_sub (f g : X → V → ℝ) :
    action W (f-g) = action W f - action W g := by
  ext x i
  simp [action,mul_sub,Finset.sum_sub_distrib]

omit [Fintype U] [Fintype V] in
lemma action_add (f g : X → V → ℝ) :
    action W (f+g) = action W f + action W g := by
  ext x i
  simp [action,mul_add,Finset.sum_add_distrib]

omit [Fintype U] [Fintype V] in
lemma action_smul (f : X → V → ℝ) (c : ℝ) :
    action W (c • f) = c • action W f := by
  ext x i
  simp only [action,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype U] [Fintype Y] in
lemma action_linear (F : Matrix Y V ℝ) (f : X → V → ℝ) :
    action W (fun x => F *ᵥ f x) = move (fun _ => F) (action W f) := by
  ext x i
  simp only [action,move,liftField,mulVec,dotProduct,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma action_constant {a ε : ℝ} (h : rms μ (action W (fun _ (_ : Unit) => 1)) ≤ ε)
    {c : V → ℝ} (hc : vnorm c ≤ a) :
    rms μ (action W fun _ => c) ≤ a * ε := by
  have he : action W (fun _ => c) =
      fun x => prodVec (fun u => action W (fun _ (_ : Unit) => 1) x (u,())) c := by
    ext x i
    simp [action,prodVec,Finset.sum_mul]
  have ha := (vnorm_nn _).trans hc
  rw [he]
  refine (rms_comp ha (g := action W (fun _ (_ : Unit) => 1)) ?_).trans
    (mul_le_mul_of_nonneg_left h ha)
  intro x _
  rw [vnorm_prod,mul_comm]
  have hh (v : U × Unit → ℝ) : vnorm (fun u => v (u,())) = vnorm v := by
    simp [vnorm,dotProduct,Fintype.sum_prod_type]
  rw [hh]
  exact mul_le_mul_of_nonneg_right hc (vnorm_nn _)

omit [Fintype X] in
lemma adjoint_formula (D : Matrix Y (Z × V) ℝ) (a : X → Z → ℝ) (h : X → Y → ℝ) (x : X) :
    adjointField D a h x = (ScaleModel.slice D (a x))ᵀ *ᵥ h x := by
  ext i
  simp only [adjointField,ScaleModel.slice,mulVec,dotProduct,transpose_apply,
    Matrix.mul_apply,inject,Matrix.of_apply,Fintype.sum_prod_type,Matrix.one_apply]
  rw [sum_comm]
  simp [Finset.sum_mul,mul_assoc]

end LogRank.TangentOptimize
end

-- LogRank.TangentCoarse.Pairing
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {t : Tools} {p : Plan t} {m d : ℕ} {a K σ ε : ℝ}
  {X U V P Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype P] [Fintype Y]
  {μ ν η : Law X} {v : Signal η V} {f : Signal η P} {W : Matrix (X × V) X ℝ}

abbrev response (η : Law X) (z : X → V × Y → ℝ) (W : Matrix (X × V) X ℝ)
    (g : X → Y → ℝ) := TangentOptimize.pair η z (action W g)

lemma response_sub (η : Law X) (z : X → V × U → ℝ) (W : Matrix (X × V) X ℝ)
    (u : X → U → ℝ) (D : Matrix U Y ℝ) (y : X → Y → ℝ) :
    response η z W u - response η (liftField Dᵀ z) W y =
    response η z W (u - fun x => D *ᵥ y x) := by
  rw [response,response,response,action_sub,pair_sub,action_linear,pair_move]
  rfl

lemma response_seed (η : Law X) (W : Matrix (X × V) X ℝ) (u : X → V → ℝ) :
    response η (seed X V) W u =
      (η.E fun x => ∑ i, action W u x (i,i)) / √(Fintype.card V:ℝ) := by
  simp only [response,TangentOptimize.pair,TangentOptimize.seed,dotProduct,Fintype.sum_prod_type,
    ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,ite_true,← Finset.mul_sum,
    Law.E_mul_left,div_eq_mul_inv,mul_comm]

lemma response_scale (η : Law X) (z : X → V × Y → ℝ) (W : Matrix (X × V) X ℝ)
    (y : X → Y → ℝ) (c : ℝ) : response η (c • z) W y = c * response η z W y := by
  simp only [response,TangentOptimize.pair,Pi.smul_apply,smul_dotProduct,smul_eq_mul,Law.E_mul_left]

namespace Plan

abbrev Applies (p : Plan t) (v : Signal η V) (f : Signal η P)
    (W : Matrix (X × V) X ℝ) (m : ℕ) (ε : ℝ) :=
  Estimates v f W p.K (5*p.D) rate p.b m p.T ε t.C t.L

lemma mismatch_pos (q : p.Costs) : 0 < p.mismatch :=
  (add_pos_of_pos_of_nonneg q.terminal.slack.lpos (by positivity))

set_option maxRecDepth 4096 in
lemma Costs.mismatch_le (q : p.Costs) : p.mismatch ≤ 1 := by
  have hm := le_mul_of_one_le_left (mismatch_pos q).le p.g_one
  linarith only [hm,p.β_pos,q.mismatch]

lemma Costs.pull (q : p.Costs) (hm : p.m₀ ≤ m) (hm' : (m:ℝ) ≤ p.cap)
    {u : X → U → ℝ} {D : Matrix U Y ℝ} {y : X → Y → ℝ} {z : X → V × U → ℝ}
    (he : Bdd η (u - fun x => D *ᵥ y x) (tiny p.K p.σ^18))
    (hz : Bdd η z p.top) (hW : p.Applies v f W m ε) :
    response η z W u - response η (liftField Dᵀ z) W y ≤ p.charge := by
  rw [response_sub]
  have hi := p.m1.trans (Nat.cast_le.mpr hm)
  have hx := rms_le (pow_nonneg q.terminal.slack.lpos.le _) he
  have hr : 0 ≤ TangentQuantum.raw p.b m := by unfold TangentQuantum.raw; positivity
  have hb := (hW.bound _).trans (mul_le_mul_of_nonneg_left hx hr)
  exact (le_abs_self _).trans
    ((pair_bound (rms_le (zero_le_one.trans p.top_one) hz) hb).trans (q.raw _ hi hm'))

lemma Costs.first (q : p.Costs) {u : X → U → ℝ} {A : Matrix V U ℝ}
    (hv : 0 < Fintype.card V) (hd : (Fintype.card V:ℝ) ≤ p.K^p.D)
    (he : Bdd η (v.v - fun x => A *ᵥ u x) p.mismatch)
    (hn : Named η f.v (v.v - fun x => A *ᵥ u x) p.b)
    (hW : p.Applies v f W m ε) (hε : ε ≤ p.β) :
    0.05 ≤ response η (liftField Aᵀ (seed X V)) W u := by
  have hs : 0.06 ≤ response η (seed X V) W v.v := by rw [response_seed]; exact hW.self
  have hb : Bdd η (seed X V) 1 := fun x _ => (seed_norm X V hv x).le
  have hd' := hd.trans (rpow_le_rpow_of_exponent_le p.k1 (by linarith only [p.hd] :
    p.D ≤ 5*p.D))
  have hr := (hW.relative _ hd' (he.mono q.mismatch_le) hn).trans
    (add_le_add (mul_le_mul_of_nonneg_left (rms_le (mismatch_pos q).le he)
      (zero_le_one.trans p.g_one)) hε)
  have hh := (le_abs_self _).trans (pair_bound (rms_le zero_le_one hb) hr)
  rw [one_mul,← response,← response_sub] at hh
  exact le_trans (by norm_num : (0.05:ℝ) ≤ 0.06-0.01)
    (sub_le_iff_le_add.mpr (by linarith only [hs,hh.trans q.mismatch]))

lemma Costs.overhead (q : p.Costs) {A : ℝ} (hm : p.m₀ ≤ m) (hm' : (m:ℝ) ≤ p.cap)
    (hA : 0 ≤ A) (hA' : A ≤ (p.J:ℝ)*(m:ℝ)^(0.005:ℝ)) (hε : ε ≤ p.β) :
    loss p.penalty₀ p.R A p.top p.β p.b m p.G₀ ε p.β ≤ p.charge := by
  refine le_trans ?_ (q.transport m A (by exact_mod_cast hm) hm' hA hA')
  unfold Plan.overhead TangentOptimize.loss
  have hr : 0 ≤ TangentQuantum.raw p.b m := by unfold TangentQuantum.raw; positivity
  gcongr

end Plan
end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Chain
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {t : Tools} {p : Plan t} {m d : ℕ}
  {X U V Y Z : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Y] [Fintype Z]
  {μ ν : Law X} {v : Signal ν V} {u : X → U → ℝ} {y : X → Y → ℝ}

structure Chain (X V Y : Type) where
  z : X → V × Y → ℝ
  fields : Batch (Slot X)
  probes : Batch (Probe X V)

namespace Chain

structure Valid (c : Chain X V Y) (p : Plan t) (v : Signal ν V) (y : X → Y → ℝ)
    (m d : ℕ) : Prop where
  fields : c.fields.All (Slot.Valid ν (p.K^(4*p.D)))
  probes : c.probes.All (Probe.Valid ν p.K (p.K^(5*p.D)) (p.measure d))
  count : c.fields.count ≤ 2*d+1
  count' : c.probes.count ≤ d
  bdd : Bdd ν c.z (p.amp d)
  cert : Certificate ν c.z p.K (p.measure d)
  responds : ∀ {η : Law X} (hη : η.AC ν) {P : Type} [Fintype P] (f : Signal η P)
      {W : Matrix (X × V) X ℝ} {ε : ℝ}, 0 ≤ ε → ε ≤ p.β →
      p.Applies (restrictSignal v hη) f W m ε →
      c.fields.All (Slot.Read η f.v p.b) → c.probes.All (Probe.Ready η p.T p.β) →
      p.credit d ≤ response η c.z W y

lemma mismatch {s : ℝ} {B : Matrix U Y ℝ}
    (he : Bdd ν (u - fun x => B *ᵥ y x) s) {η : Law X} (hη : η.AC ν) :
    Bdd η (u - fun x => B *ᵥ y x) s := fun x hx => he x (hη x hx)

def last (u : X → U → ℝ) (v : X → V → ℝ) (A : Matrix V U ℝ) (D : Matrix U Y ℝ) :
    Chain X V Y :=
  ⟨liftField Dᵀ (liftField Aᵀ (seed X V)),
    (Batch.empty _).push ⟨V,v - fun x => A *ᵥ u x⟩,Batch.empty _⟩

theorem final_step (q : p.Costs) (hm : p.m₀ ≤ m) (hm' : (m:ℝ) ≤ p.cap)
    {A : Matrix V U ℝ} {D : Matrix U Y ℝ}
    (hv : 0 < Fintype.card V) (hd : (Fintype.card V:ℝ) ≤ p.K^p.D)
    (hA : Op A 2) (hD : Op D p.normalizer)
    (he : Bdd ν (v.v - fun x => A *ᵥ u x) p.mismatch)
    (hy : Bdd ν (u - fun x => D *ᵥ y x) (tiny p.K p.σ^18)) :
    (last u v.v A D).Valid p v y m 0 := by
  have hseed : Bdd ν (seed X V) 1 := fun x _ => (seed_norm X V hv x).le
  have hb := lift_bdd hA.transpose hseed
  rw [mul_one] at hb
  have ht := (Certificate.start X V ν p.hk hv).fixed (by norm_num : (1:ℝ) ≤ 2) hA.transpose
  refine ⟨?_,fun i => Empty.elim i,?_,?_,?_,?_,?_⟩
  · exact Batch.all_push.mpr ⟨⟨he.mono q.mismatch_le,
      hd.trans (rpow_le_rpow_of_exponent_le p.k1 (by linarith only [p.hd]))⟩,
      fun i => Empty.elim i⟩
  · change ((Batch.empty (Slot X)).push _).count ≤ _
    rw [Batch.count_push]
    norm_num [Batch.count,Batch.empty]
  · change (Batch.empty (Probe X V)).count ≤ _
    simp [Batch.count,Batch.empty]
  · exact (lift_bdd hD.transpose hb).mono (by rw [mul_comm]; exact p.amp_zero)
  · refine (ht.fixed p.normalizer_one hD.transpose).mono ?_
    linarith only [p.measure_zero]
  intro η hη P hP f W ε _ hε hW hfields _
  have hn := (Batch.all_push.mp hfields).1
  have h₁ := q.first (v := restrictSignal v hη) hv hd (mismatch he hη) hn hW hε
  have hsize : 2 ≤ p.top :=
    p.normalizer_ge.trans ((by linarith only [p.normalizer_ge,p.amp_zero] :
      p.normalizer ≤ p.amp 0).trans (p.amp_le (Nat.zero_le _)))
  have h₂ := q.pull hm hm' (mismatch hy hη) ((show Bdd η _ _ from fun x hx => hb x (hη x hx)).mono hsize) hW
  change 0.04 - (0:ℕ)*(2*p.charge) ≤ response η (liftField Dᵀ (liftField Aᵀ (seed X V))) W y
  push_cast
  linarith only [h₁,h₂,p.charge_le]

end Chain
end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Pull
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {t : Tools} {p : Plan t} {m d : ℕ} {A : ℝ}
  {X U V Y Z : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Y] [Fintype Z]
  {μ ν : Law X} {v : Signal ν V} {u : X → U → ℝ} {y : X → Y → ℝ}
  {z : X → Z → ℝ} {r : Route X U Z}

namespace Chain

def pull (c : Chain X V Z) (r : Route X U Z) (D : Matrix U Y ℝ) : Chain X V Y :=
  ⟨liftField Dᵀ (move r.old c.z),
    (c.fields.push ⟨r.I,r.variableField⟩).push ⟨U,r.residual⟩,
    c.probes.push ⟨r.I,move r.aux c.z⟩⟩

lemma old_bound (c : Chain X V Z)
    (hc : c.Valid p v z m d) (hν : ν.AC μ)
    (hr : r.Valid μ u z p.K p.D p.penalty₀ p.R A p.β) :
    Bdd ν (move r.old c.z) (p.penalty₀^2*p.amp d) :=
  move_bdd (fun x hx => hr.oldBound x (hν x hx)) hc.bdd

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4096 in
theorem Valid.pull_step {c : Chain X V Z} (hc : c.Valid p v z m d)
    (q : p.Costs) (hm : p.m₀ ≤ m) (hm' : (m:ℝ) ≤ p.cap) (hd : d+1 ≤ levels p.D)
    (hν : ν.AC μ) (hv : (Fintype.card V:ℝ) ≤ p.K^p.D)
    (hu : (Fintype.card U:ℝ) ≤ p.K^p.D)
    {D : Matrix U Y ℝ} (hD : Op D p.normalizer)
    (hy : Bdd ν (u - fun x => D *ᵥ y x) (tiny p.K p.σ^18))
    (hr : r.Valid μ u z p.K p.D p.penalty₀ p.R A p.β)
    (hA : 0 ≤ A) (hA' : A ≤ (p.J:ℝ)*(m:ℝ)^(0.005:ℝ)) :
    (c.pull r D).Valid p v y m (d+1) := by
  have haux := hr.certAux hν hc.cert
  have hold := hr.certOld hν hc.cert
  have hb := old_bound c hc hν hr
  have hp := p.hd
  have hu' := hu.trans (rpow_le_rpow_of_exponent_le p.k1 (by linarith : p.D ≤ 4*p.D))
  have hi' := hr.dim.trans (rpow_le_rpow_of_exponent_le p.k1 (by linarith : 4*p.D ≤ 5*p.D))
  refine ⟨?_,?_,?_,?_,(lift_bdd hD.transpose hb).mono (p.amp_step d),
    (hold.fixed p.normalizer_one hD.transpose).mono (p.measure_step d),?_⟩
  · refine Batch.all_push.mpr ⟨⟨?_,hu'⟩,Batch.all_push.mpr ⟨⟨?_,hr.dim⟩,hc.fields⟩⟩
    · exact fun x hx => hr.res x (hν x hx)
    · exact fun x hx => hr.var x (hν x hx)
  · exact Batch.all_push.mpr ⟨⟨haux.mono (p.aux_le d),hi'⟩,
      hc.probes.imp (fun _ h => h.mono (p.previous_le d))⟩
  · simp only [Chain.pull,Batch.count_push,Nat.cast_add,Nat.cast_one]
    linarith only [hc.count]
  · simp only [Chain.pull,Batch.count_push,Nat.cast_add,Nat.cast_one]
    linarith only [hc.count']
  intro η hη P hP f W ε hε hε' hW hn ht
  obtain ⟨hres,hn⟩ := Batch.all_push.mp hn
  obtain ⟨hvar,hn⟩ := Batch.all_push.mp hn
  obtain ⟨haux',ht⟩ := Batch.all_push.mp ht
  have h₀ := hc.responds hη f hε hε' hW hn ht
  have hη' : η.AC μ := fun x hx => hν x (hη x hx)
  have hv' := hv.trans (rpow_le_rpow_of_exponent_le p.k1 (by linarith : p.D ≤ 5*p.D))
  have hh : Bdd η c.z p.top := fun x hx =>
    (hc.bdd x (hη x hx)).trans (p.amp_le (Nat.le_of_succ_le hd))
  have h₁ : response η c.z W z - response η (move r.old c.z) W u ≤ p.charge := by
    have h := hr.transport hη' hv' p.b_one hε p.β_pos.le p.top_one hW hvar hres hh haux'
    exact (le_abs_self _).trans (h.trans (q.overhead hm hm' hA hA' hε'))
  have hh' : Bdd η (move r.old c.z) p.top :=
    fun x hx => (hb x (hη x hx)).trans (p.old_le hd)
  have h₂ := q.pull hm hm' (mismatch hy hη) hh' hW
  rw [p.credit_step]
  change _ ≤ response η (liftField Dᵀ (move r.old c.z)) W y
  linarith only [h₀,h₁,h₂]

end Chain
end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Dimension
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {t : Tools} {p : Plan t} {m i k : ℕ} {a : ℝ}

lemma ratio_lt_levels {D : ℝ} (hd : 2 ≤ D) : ratio D < (2:ℝ)^levels D := by
  have hr : 1 ≤ ratio D := by unfold ratio rate; linarith
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hl := (div_le_iff₀ h₂).mp (Nat.le_ceil (log (100*ratio D) / log 2))
  apply lt_of_lt_of_le (by linarith only [hr] : ratio D < 100*ratio D)
  rw [← log_le_log_iff (by linarith only [hr] : 0 < 100*ratio D) (by positivity),log_pow]
  rw [levels,Nat.cast_add]
  exact hl.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) h₂.le)

namespace Plan

def budget (p : Plan t) (k : ℕ) := p.D/(k:ℝ) + 0.001
def degree (p : Plan t) (k : ℕ) := p.m₀^(k^(t.A+16))

lemma room (p : Plan t) (hi : i ≤ levels p.D) (ha : 0.11 - 12*(i:ℝ)*p.σ ≤ a) :
    0.09 ≤ a := by
  have hh := (le_div_iff₀ (by positivity)).mp p.hσ'
  have hs := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) p.hσ.le
  linarith only [hs,hh,p.hσ,ha]

lemma realized (hi : 1 ≤ k) (h : p.K^(0.01:ℝ) ≤ p.K^(p.budget k)) :
    (k:ℝ) ≤ ratio p.D := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast hi
  have he := (rpow_le_rpow_left_iff (by linarith only [p.hk] : 1 < p.K)).mp h
  have hd : 0.009 ≤ p.D/(k:ℝ) := by
    unfold budget at he
    linarith only [he]
  unfold ratio rate
  linarith only [(le_div_iff₀ hk).mp hd,p.hd]

lemma divide (p : Plan t) (k : ℕ) (j : Index p.J) :
    p.budget k*(1/(j.val.val:ℝ))+0.0005 ≤ p.budget (k*j.val.val) := by
  rw [budget,budget,Nat.cast_mul,add_mul,
    show p.D/(k:ℝ)*(1/(j.val.val:ℝ)) = p.D/((k:ℝ)*(j.val.val:ℝ)) by ring]
  linarith only [inv_index j]

lemma shrink {d : ℝ} (q : p.Level m) (hd : 0 ≤ d)
    (hle : d ≤ p.K^(p.budget k)) (j : Index p.J) :
    p.markDim m d j ≤ p.K^(p.budget (k*j.val.val)) :=
  (q.space hd hle j).trans (rpow_le_rpow_of_exponent_le p.k1 (p.divide k j))

lemma degree_ge (p : Plan t) (hk : 1 ≤ k) : p.m₀ ≤ p.degree k :=
  le_self_pow₀ p.hm (pow_ne_zero _ (Nat.ne_of_gt hk))

lemma degree_bound (p : Plan t) (hk : (k:ℝ) ≤ ratio p.D) :
    (p.degree k:ℝ) ≤ p.cap := by
  rw [degree,Nat.cast_pow,cap,← rpow_natCast]
  refine rpow_le_rpow_of_exponent_le p.m1 ?_
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hk _).trans ?_
  have h : t.A+16 ≤ p.capExp := by
    unfold capExp
    nlinarith only [t.hA]
  exact pow_le_pow_right₀ p.ratio_one h

lemma degree_step (p : Plan t) (k j : ℕ) :
    p.degree (k*j) = advance t.A (p.degree k) j := by
  simp only [degree,advance,mul_pow,pow_mul]

lemma advance_ge {A j : ℕ} (hm : 1 ≤ m) (hj : 2 ≤ j) :
    m ≤ advance A m j := le_self_pow₀ hm (pow_ne_zero _ (by omega))

lemma coefficient_le (p : Plan t) (hm : 1 ≤ m) (j : Index p.J) :
    p.coeff m j ≤ (advance t.A m j.val.val:ℝ)^(0.005:ℝ) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hj : (2:ℝ) ≤ j.val.val := by exact_mod_cast j.property
  have hj' : (2:ℝ)^12 ≤ (j.val.val:ℝ)^12 := pow_le_pow_left₀ (by norm_num) hj _
  rw [coeff,price,← pow_mul,advance,Nat.cast_pow]
  conv_lhs => rw [← rpow_natCast]
  conv_rhs => rw [← rpow_natCast,← rpow_mul (Nat.cast_nonneg _)]
  refine rpow_le_rpow_of_exponent_le hm' ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,show t.A+16 = t.A+4+12 by omega,pow_add _ (t.A+4) 12]
  push_cast
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hj']

lemma coefficient_future (p : Plan t) (hm : 1 ≤ m) (j : Index p.J)
    (hl : advance t.A m j.val.val ≤ i) :
    (p.J:ℝ)*p.coeff m j ≤ (p.J:ℝ)*(i:ℝ)^(0.005:ℝ) :=
  mul_le_mul_of_nonneg_left ((p.coefficient_le hm j).trans
    (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hl) (by norm_num)))
    (Nat.cast_nonneg _)

structure PathChecks (p : Plan t) : Prop where
  cost : p.Costs
  levels : ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ ratio p.D → p.Level (p.degree k)

end Plan
end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Descent
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {t : Tools} {p : Plan t} {m d i k r : ℕ} {a : ℝ}
  {X U V Y Z : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Y] [Fintype Z]
  {μ τ ρ : Law X} {u : Signal τ U} {y : X → Y → ℝ} {z : X → Z → ℝ}
  {D : Matrix U Y ℝ}

namespace Plan

def Reaches (p : Plan t) (μ : Law X) (y : X → Y → ℝ) (a : ℝ) (m r : ℕ) : Prop :=
  ∃ (ν : Law X) (V : Type) (_ : Fintype V) (v : Signal ν V)
    (m' : ℕ) (a' : ℝ) (d : ℕ) (c : Chain X V Y),
    d ≤ r ∧ m ≤ m' ∧ (m':ℝ) ≤ p.cap ∧ a-12*(d:ℝ)*p.σ ≤ a' ∧ a' ≤ a ∧
    Shift μ ν (p.K^(a-p.σ)/2) ∧ Ready v p.K p.D p.σ a' (p.Q m') ∧
    LowGap v m' ∧ c.Valid p v y m' d

structure Bin (p : Plan t) (μ : Law X) (y : X → Y → ℝ) (a : ℝ)
    (u : Signal τ U) (D : Matrix U Y ℝ) : Prop where
  shift : Shift μ τ 1
  input : Input u p.K p.D p.σ a
  dim : Fintype.card U ≤ Fintype.card Y
  op : Op D p.normalizer
  close : Bdd τ (u.v - fun x => D *ᵥ y x) (tiny p.K p.σ^18)

lemma Costs.bin (q : p.Costs) (hy : Target μ y p.K p.D p.δ a)
    (ha : 0.09 ≤ a) (ha' : a ≤ 0.20) :
    ∃ (τ : Law X) (U : Type) (_ : Fintype U) (u : Signal τ U)
      (D : Matrix U Y ℝ), p.Bin μ y a u D := by
  obtain ⟨τ,U,hU,u,A,w,hτ,hu,hd,hA,hw,_,he⟩ :=
    hy.flatten q.terminal.slack p.hd p.hδ ha ha' q.scale
  have hp := lowerScale_pos p.hk p.hd p.hδ
  have hw' := hp.trans_le hw
  refine ⟨τ,U,hU,u,w⁻¹ • A,hτ,hu,hd,?_,?_⟩
  · refine (hA.scale (inv_nonneg.mpr hw'.le)).mono ?_
    rw [mul_one,normalizer]
    exact le_trans (by simpa only [one_div] using one_div_le_one_div_of_le hp hw :
      w⁻¹ ≤ (lowerScale p.K p.D p.δ)⁻¹) (le_add_of_nonneg_left (by norm_num))
  · intro x hx
    rw [Pi.sub_apply,smul_mulVec]
    exact he x hx

lemma Costs.stop (q : p.Costs) (ha : 0.09 ≤ a) (hm : p.m₀ ≤ m) (hm' : (m:ℝ) ≤ p.cap)
    (hb : p.Bin μ y a u D) (ht : p.Terminal a m u) : p.Reaches μ y a m r := by
  obtain ⟨ν,V,hV,v,A,hν,hv,hg,hA,he⟩ := ht
  have hk := q.terminal.slack
  have hsize : 0 < Fintype.card V :=
    Nat.cast_pos.mp ((rpow_pos_of_pos p.k0 _).trans_le hv.lower)
  refine ⟨ν,V,hV,v,m,a,0,Chain.last u.v v.v A D,Nat.zero_le _,le_rfl,hm',
    by simp,le_rfl,hb.shift.step hν ?_,hv,hg,
    Chain.final_step q hm hm' hsize hv.dim hA hb.op he (hb.close.shift hν)⟩
  have hcost := hk.pay (by linarith only [hk.lle] : 4*tiny p.K p.σ ≤ 1)
    (by linarith : a-2*p.σ+p.σ ≤ a-p.σ)
  linarith only [hcost,one_le_rpow p.k1 (by linarith only [ha,hk.le] : 0 ≤ a-2*p.σ)]

lemma Costs.return_step (q : p.Costs) (ha : 0.09 ≤ a) (hm : p.m₀ ≤ m)
    (hr : r+1 ≤ levels p.D) (hb : p.Bin μ y a u D)
    (hρ : Shift τ ρ (p.K^(a-2*p.σ)))
    {j : Index p.J} {R : Route X U Z}
    (hR : R.Valid ρ u.v z p.K p.D p.penalty₀ p.R ((p.J:ℝ)*p.coeff m j) p.β)
    (hn : p.Reaches ρ z (a-12*p.σ) (advance t.A m j.val.val) r) :
    p.Reaches μ y a m (r+1) := by
  obtain ⟨ν,V,hV,v,m',a',d,c,hd,hmm,hm',ha₁,ha₂,hν,hv,hg,hc⟩ := hn
  have hm₀ := p.hm.trans hm
  have hl := (advance_ge (A := t.A) hm₀ j.property).trans hmm
  have hd' := Nat.succ_le_succ hd
  have hh : 0 ≤ (p.J:ℝ)*p.coeff m j :=
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (p.coeff_ge hm₀ _))
  have hk := q.terminal.slack
  refine ⟨ν,V,hV,v,m',a',d+1,c.pull R D,hd',hl,hm',?_,?_,
    (hb.shift.trans hρ).step hν ?_,hv,hg,?_⟩
  · rw [Nat.cast_add,Nat.cast_one]
    linarith only [ha₁]
  · linarith only [ha₂,p.hσ]
  · have hcost := hk.pay (by linarith only [hk.lle] : 6*tiny p.K p.σ ≤ 1)
      (by linarith : a-2*p.σ+p.σ ≤ a-p.σ)
    have hu := one_le_rpow p.k1 (by linarith only [ha,hk.le] : 0 ≤ a-2*p.σ)
    have hv := rpow_le_rpow_of_exponent_le p.k1
      (by linarith only [p.hσ] : a-12*p.σ-p.σ ≤ a-2*p.σ)
    linarith only [hcost,hu,hv]
  · exact hc.pull_step q (hm.trans hl) hm' (hd'.trans hr) hν.change.ac hv.dim
      hb.input.dim hb.op (hb.close.shift (hρ.trans hν)) hR hh (p.coefficient_future hm₀ j hmm)

end Plan
end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Path
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {t : Tools} {p : Plan t} {m i k r : ℕ} {a : ℝ}
  {X U Y : Type} [Fintype X] [Fintype U] [Fintype Y]
  {μ τ : Law X} {u : Signal τ U} {y : X → Y → ℝ} {D : Matrix U Y ℝ}

namespace Plan

def Reachable (p : Plan t) (X : Type) [Fintype X] (r : ℕ) : Prop :=
  ∀ {Y : Type} [Fintype Y] {μ : Law X} {y : X → Y → ℝ} {a : ℝ} {i k : ℕ},
    i+r = TangentCoarse.levels p.D → 2^i ≤ k → 0.11-12*(i:ℝ)*p.σ ≤ a → a ≤ 0.20 →
    Target μ y p.K p.D p.δ a → (Fintype.card Y:ℝ) ≤ p.K^(p.budget k) →
    p.Reaches μ y a (p.degree k) r

lemma Bin.realizable (hb : p.Bin μ y a u D)
    (hd : (Fintype.card Y:ℝ) ≤ p.K^(p.budget k)) (hk : 1 ≤ k) : (k:ℝ) ≤ ratio p.D :=
  realized hk (hb.input.lower.trans ((Nat.cast_le.mpr hb.dim).trans hd))

set_option maxHeartbeats 650000 in
theorem PathChecks.reachable (q : p.PathChecks) (X : Type) [Fintype X] (r : ℕ) :
    p.Reachable X r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro Y hY μ y a i k hi hk ha ha' hy hd
    have hi' : i ≤ TangentCoarse.levels p.D := by omega
    have ha₀ := p.room hi' ha
    have hk₁ : 1 ≤ k := (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))).trans hk
    obtain ⟨τ,U,hU,u,D,hb⟩ := q.cost.bin hy ha₀ ha'
    have hsize := hb.realizable hd hk₁
    have hl := q.levels k hk₁ hsize
    have hm := p.degree_ge hk₁
    rcases hl.loop.finish hb.input ha₀ ha' with ht|hf
    · exact q.cost.stop ha₀ hm (p.degree_bound hsize) hb ht
    obtain ⟨ρ,j,Z,hZ,z,R,hρ,hz,hd',hR⟩ := hl.smaller hb.input ha₀ ha' hf
    cases r with
    | zero =>
      rw [Nat.add_zero] at hi
      have hh : (2:ℝ)^TangentCoarse.levels p.D ≤ (k:ℝ) := by rw [← hi]; exact_mod_cast hk
      exact ((ratio_lt_levels p.hd).not_ge (hh.trans hsize)).elim
    | succ r =>
      have hi'' : (i+1)+r = TangentCoarse.levels p.D := by omega
      have hk' : 2^(i+1) ≤ k*j.val.val := by
        rw [pow_succ]
        exact Nat.mul_le_mul hk j.property
      have ha₁ : 0.11-12*((i+1:ℕ):ℝ)*p.σ ≤ a-12*p.σ := by
        rw [Nat.cast_add,Nat.cast_one]
        linarith only [ha]
      have ha₂ : a-12*p.σ ≤ 0.20 := by linarith only [ha',p.hσ]
      have hdim := hd'.trans
        (shrink hl (Nat.cast_nonneg _) ((Nat.cast_le.mpr hb.dim).trans hd) j)
      have hh := ih r (Nat.lt_succ_self r) hi'' hk' ha₁ ha₂ hz hdim
      rw [degree_step] at hh
      exact q.cost.return_step ha₀ hm (by omega : r+1 ≤ TangentCoarse.levels p.D) hb hρ hR hh

theorem PathChecks.path (q : p.PathChecks)
    (ha : 0.11 ≤ a) (ha' : a ≤ 0.20) (hy : Target μ y p.K p.D p.δ a) :
    p.Reaches μ y a p.m₀ (TangentCoarse.levels p.D) := by
  have hd := hy.dim.trans (rpow_le_rpow_of_exponent_le p.k1
    (by norm_num [budget] : p.D ≤ p.budget 1))
  have hh := q.reachable X (TangentCoarse.levels p.D) (zero_add _) (by norm_num : (2:ℕ)^0 ≤ 1)
    (by simpa using ha) ha' hy hd
  simpa only [degree,one_pow,pow_one] using hh

end Plan
end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Choice
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {t : Tools} {p : Plan t} {m B H : ℕ} {a ε : ℝ}
  {X U V Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Y]
  {μ ν ρ : Law X} {v : Signal μ V}

namespace Plan

structure Checks (p : Plan t) (B H : ℕ) : Prop where
  path : p.PathChecks
  cap_bound : p.cap ≤ (p.m₀:ℝ)^(ratio p.D ^ B)
  name_bound : p.b ≤ (2+p.D)^B
  gain_bound : gain p.K p.D p.δ B * p.top ≤ 0.03
  name_dim : (2+p.names)*tiny p.K p.σ ≤ 1
  name_deg : p.b^1000 ≤ p.m₀
  prep : (prepSize p.K p.D p.M p.β + 1/p.σ)^t.N ≤ log p.K
  scalar : (2 + log 3 + log (2*(2*p.D)) + 1/p.σ)^t.G ≤ log p.K
  prog : ∀ m : ℝ, 1 ≤ m → m ≤ p.cap → programSize p.D m ^ t.G ≤ log p.K
  quantum : ∀ m ε : ℝ, p.m₀ ≤ m → m ≤ p.cap → 0 < ε → ε ≤ 1 →
    let S := work p.K p.D p.δ p.σ m ε ^ H
    exp (-S) ≤ p.β*ε ∧
      (TangentQuantum.size p.K (5*p.D) rate m p.T (p.β*ε) + 1/(p.σ/10^5))^t.L ≤ S

lemma Checks.β_le (q : p.Checks B H) : p.β ≤ 1 :=
  q.path.cost.βle.trans (by norm_num)

lemma Checks.ε_le (q : p.Checks B H) (he : 0 < ε) : p.β*ε ≤ ε :=
  mul_le_of_le_one_left he.le q.β_le

lemma Checks.later (q : p.Checks B H) (ha : 0.09 ≤ a)
    (hρ : Shift μ ρ (p.K^(a-9*p.σ)/2)) (hν : Shift ρ ν (p.K^(2*rate))) :
    Shift μ ν (p.K^(a-9*p.σ)) := by
  have hk := q.path.cost.terminal.slack
  have hh := hk.pay (by linarith only [hk.lle] : 2*tiny p.K p.σ ≤ 1)
    (by unfold rate; linarith only [ha,hk.le] : 2*rate+p.σ ≤ a-9*p.σ)
  exact hρ.step hν (by linarith only [hh])

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
theorem Checks.choose (q : p.Checks B H) (ha : 0.09 ≤ a) (ha' : a ≤ 0.20)
    (hm : p.m₀ ≤ m) (hm' : (m:ℝ) ≤ p.cap)
    (hv : Ready v p.K p.D p.σ a (p.Q m)) (hg : LowGap v m)
    (hρ : Shift μ ρ (p.K^(a-9*p.σ)/2)) (F : Batch (Slot X))
    (hc : F.count+1 ≤ p.names) (hf : F.All (Slot.Valid ρ (p.K^(4*p.D))))
    (he : 0 < ε) (he' : ε ≤ 1) (hw : work p.K p.D p.δ p.σ m ε ^ H ≤ log p.K) :
    ∃ (ν : Law X) (P : Type) (_ : Fintype P) (f : Signal ν P) (W : Matrix (X × V) X ℝ)
        (hν : Shift ρ ν (p.K^(2*rate))),
      p.Applies (restrictSignal v (hρ.trans hν).change.ac) f W m (p.β*ε) ∧
      F.All (Slot.Read ν f.v p.b) := by
  have ht := q.path.cost.terminal
  have hk := ht.slack
  have hm₀ : (p.m₀:ℝ) ≤ m := by exact_mod_cast hm
  have hm₁ := p.m1.trans hm₀
  let G := F.push ⟨V,v.v⟩
  have hG : G.All (Slot.Valid ρ (p.K^(4*p.D))) :=
    Batch.all_push.mpr ⟨⟨(signal_bdd v).shift hρ,hv.dim.trans
      (rpow_le_rpow_of_exponent_le p.k1 (by linarith only [p.hd]))⟩,hf⟩
  have hc' : G.count ≤ p.names := by unfold G; rwa [Batch.count_push]
  obtain ⟨P,hP,f,hp,hd,hconst,hn⟩ := G.program hG
    (show 4*(2 + G.count) ≤ p.b by unfold b; linarith only [hc'])
  obtain ⟨hvn,hn⟩ := Batch.all_push.mp hn
  have hd' : (Fintype.card P:ℝ) ≤ p.K^(5*p.D) := by
    refine hd.trans (le_trans ?_ (program_bound q.name_dim hk))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc' (rpow_nonneg p.k0.le _))
  obtain ⟨ν,hν,hvc,hfc,hcc⟩ := regularize_program p (restrictSignal v hρ.change.ac)
    f hv.dim hd' (q.prog m hm₁ hm')
  have hμ := q.later ha hρ hν
  have hh := ht.data hm ha ha' hv hg hμ (restrictSignal f hν.change.ac) hd' hp
    (hvn.restrict hν.change.ac) (by
      obtain ⟨A,hA,he⟩ := hconst
      exact ⟨A,hA,fun x hx => he _ (hν.support hx)⟩) hvc hfc hcc
  have hlog := ht.log_lower.trans (log_le_log (zero_lt_one.trans_le p.m1) hm₀)
  have hβ := p.β_pos
  have hs := p.hσ
  obtain ⟨W,hW⟩ := t.tangent _ _ p.hk (by linarith only [p.hd]) (by norm_num [rate])
    (by norm_num [rate]) (by positivity) (by linarith only [hk.le]) p.b_one p.T_ge
    (by positivity) ((q.ε_le he).trans he') hlog (q.name_deg.trans hm₀)
    ((q.quantum m ε hm₀ hm' he he').2.trans hw) hh
  exact ⟨ν,P,hP,_,W,hν,hW,hn.imp fun _ h => h.restrict hν.change.ac⟩

end Plan
end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Trial
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {t : Tools} {p : Plan t} {m B H d : ℕ} {a : ℝ}
  {X V Y : Type} [Fintype X] [Fintype V] [Fintype Y]
  {μ ν ρ : Law X} {v : Signal μ V} {y : X → Y → ℝ} {c : Chain X V Y}

namespace Plan

lemma Checks.request (q : p.Checks B H)
    (hν : Shift μ ν (p.K^(a-9*p.σ)/4)) (hρ : Change ν ρ (p.K^(a-17*p.σ))) :
    Shift μ ρ (p.K^(a-9*p.σ)/2) := by
  have hk := q.path.cost.terminal.slack
  have hh := hk.pay (by linarith only [hk.lle] : 4*tiny p.K p.σ ≤ 1)
    (by linarith only [p.hσ] : a-17*p.σ+p.σ ≤ a-9*p.σ)
  exact hν.step hρ (by linarith only [hh])

set_option maxRecDepth 4096 in
lemma Checks.respond (q : p.Checks B H) (hd : d ≤ levels p.D)
    (hc : c.Valid p v y m d)
    {η : Law X} (hη : η.AC μ) {P : Type} [Fintype P] {f : Signal η P}
    {W : Matrix (X × V) X ℝ} {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hW : p.Applies (restrictSignal v hη) f W m (p.β*ε))
    (hn : c.fields.All (Slot.Read η f.v p.b)) (ht : c.probes.All (Probe.Ready η p.T p.β)) :
    gain p.K p.D p.δ B ≤ response η (p.top⁻¹ • c.z) W y := by
  have hh := hc.responds hη f (mul_nonneg p.β_pos.le hε.le)
    (mul_le_of_le_one_right p.β_pos.le hε') hW hn ht
  rw [response_scale,le_inv_mul_iff₀ (zero_lt_one.trans_le p.top_one),mul_comm]
  exact q.gain_bound.trans ((p.credit_le hd).trans hh)

set_option maxHeartbeats 800000 in
theorem Checks.trial (q : p.Checks B H)
    (ha : 0.09 ≤ a) (ha' : a ≤ 0.20) (hm : p.m₀ ≤ m) (hm' : (m:ℝ) ≤ p.cap)
    (hv : Ready v p.K p.D p.σ a (p.Q m)) (hg : LowGap v m)
    (hd : d ≤ levels p.D) (hc : c.Valid p v y m d)
    (hν : Shift μ ν (p.K^(a-9*p.σ)/4)) (ht : c.probes.All (Probe.Ready ν p.T p.β))
    (hy : Bdd μ y 1) (hY : (Fintype.card Y:ℝ) ≤ p.K^p.D) :
    Trial ν y (p.top⁻¹ • c.z) p.K p.D p.δ p.σ a t.C m t.L B H := by
  intro ρ hρ I hI Z hZ g ε hi hz hb he he' hw
  have hμ := q.request hν hρ
  let extra : Batch (Slot X) := ⟨I,fun i => ⟨Z i,g i⟩⟩
  let F : Batch (Slot X) := (c.fields.join extra).push ⟨Y,y⟩
  have hd' : p.K^p.D ≤ p.K^(4*p.D) := rpow_le_rpow_of_exponent_le p.k1
    (by linarith only [p.hd])
  have hf : F.All (Slot.Valid ρ (p.K^(4*p.D))) :=
    Batch.all_push.mpr ⟨⟨hy.shift hμ,hY.trans hd'⟩,Batch.all_join.mpr
      ⟨hc.fields.imp (fun _ h => h.restrict hμ.change.ac),fun i => ⟨hb i,(hz i).trans hd'⟩⟩⟩
  have hsize : F.count+1 ≤ p.names := by
    have he : extra.count ≤ 10^8*(p.D+1)^2 := hi
    unfold F names
    rw [Batch.count_push,Batch.count_join]
    linarith only [he,hc.count,(Nat.cast_le (α := ℝ)).mpr hd]
  obtain ⟨η,P,hP,f,W,hη,hW,hn⟩ :=
    q.choose ha ha' hm hm' hv hg hμ F hsize hf he he' hw
  have hρ' : Shift ν ρ (p.K^(a-17*p.σ)) := hρ
  obtain ⟨hyn,hn⟩ := Batch.all_push.mp hn
  obtain ⟨hn,hgn⟩ := Batch.all_join.mp hn
  have ht' := ht.imp fun _ h => h.restrict (hρ'.trans hη).change.ac
  have hm₀ : (p.m₀:ℝ) ≤ m := by exact_mod_cast hm
  exact ⟨η,P,hP,restrictSignal v (hμ.trans hη).change.ac,f,W,p.b,p.T,p.β*ε,hη,
    p.b_one,q.name_bound,q.name_deg.trans hm₀,p.T_ge,(q.quantum m ε hm₀ hm' he he').1,
    q.ε_le he,hW,hyn,fun i => hgn i,q.respond hd hc (hμ.trans hη).change.ac he he' hW hn ht'⟩

end Plan
end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Assembly
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {t : Tools} {p : Plan t} {m B H d : ℕ} {a α : ℝ}
  {X V Y : Type} [Fintype X] [Fintype V] [Fintype Y]
  {μ ν ρ : Law X} {v : Signal μ V} {y : X → Y → ℝ} {c : Chain X V Y}

namespace Plan

set_option maxRecDepth 4096 in
lemma Checks.prepare (q : p.Checks B H)
    (ha : 0.09 ≤ a) (ha' : a ≤ 0.20)
    (hv : Ready v p.K p.D p.σ a (p.Q m)) (hd : d ≤ levels p.D)
    (hc : c.Valid p v y m d) :
    ∃ ρ : Law X, Shift μ ρ (p.K^(a-10*p.σ)) ∧ c.probes.All (Probe.Ready ρ p.T p.β) := by
  have hV : 0 < Fintype.card V :=
    Nat.cast_pos.mp ((rpow_pos_of_pos p.k0 _).trans_le hv.lower)
  have hv' := hv.dim.trans (rpow_le_rpow_of_exponent_le p.k1
    (by linarith only [p.hd] : p.D ≤ 5*p.D))
  have ht : c.probes.count ≤ p.M := by
    unfold M
    linarith only [p.measure_ge (levels p.D),hc.count',(Nat.cast_le (α := ℝ)).mpr hd]
  have hs := q.path.cost.terminal.slack.le
  have hp := p.hσ
  obtain ⟨ρ,hρ,hprobe⟩ := t.prepare (fun i => (c.probes.get i).z)
    (μ := μ) (α := a-11*p.σ) p.hk p.d1 p.M_two p.β_pos q.β_le
    (by linarith) (by linarith) p.hσ (by linarith) q.prep hV hv' ht
    (fun i => (hc.probes i).2) (fun i => (hc.probes i).1.mono (p.measure_le hd))
  rw [show a-11*p.σ+p.σ = a-10*p.σ by ring] at hρ
  exact ⟨ρ,hρ,hprobe⟩

lemma Checks.normalize (q : p.Checks B H) (ha : 0.09 ≤ a) (ha' : a ≤ 0.20)
    (hv : Ready v p.K p.D p.σ a (p.Q m)) (hd : d ≤ levels p.D)
    (hc : c.Valid p v y m d) (hY : (Fintype.card Y:ℝ) ≤ p.K^p.D) :
    ∃ ν : Law X, Shift μ ν (p.K^(a-9*p.σ)/4) ∧ c.probes.All (Probe.Ready ν p.T p.β) ∧
      Bdd ν (p.top⁻¹ • c.z) 1 ∧ Scalar ν p.K (a-14*p.σ) (p.top⁻¹ • c.z) := by
  obtain ⟨ρ,hρ,ht⟩ := q.prepare ha ha' hv hd hc
  have hk := q.path.cost.terminal.slack
  have hs := hk.le
  have hp := p.hσ
  have hn : Bdd ρ (p.top⁻¹ • c.z) 1 := by
    have htop := zero_lt_one.trans_le p.top_one
    refine (((hc.bdd.mono (p.amp_le hd)).shift hρ).smul p.top⁻¹).mono ?_
    rw [abs_of_pos (inv_pos.mpr htop),inv_mul_cancel₀ htop.ne']
  have hdim : (Fintype.card (V × Y):ℝ) ≤ p.K^(2*p.D) := by
    rw [Fintype.card_prod,Nat.cast_mul,two_mul,rpow_add p.k0]
    exact mul_le_mul hv.dim hY (Nat.cast_nonneg _) (rpow_nonneg p.k0.le _)
  obtain ⟨ν,hν,hz⟩ := reg_one t.reg p.hk (by linarith only [p.hd] : 1 ≤ 2*p.D)
    (by linarith : 0 < a-14*p.σ) (by linarith : a-14*p.σ < a-13*p.σ)
    (by linarith) (by ring) q.scalar hdim hn
  refine ⟨ν,hρ.step hν ?_,ht.imp (fun _ h => h.restrict hν.change.ac),hn.shift hν,hz⟩
  have hh := hk.pay (by linarith only [hk.lle] : 8*tiny p.K p.σ ≤ 1)
    (by linarith : a-10*p.σ+p.σ ≤ a-9*p.σ)
  have hl := rpow_le_rpow_of_exponent_le p.k1 (by linarith : a-13*p.σ ≤ a-10*p.σ)
  linarith only [hh,hl]

theorem Checks.solve (q : p.Checks B H) (ha : 0.11 ≤ α) (ha' : α ≤ 0.20)
    (hy : Target ν y p.K p.D p.δ α) :
    ∃ (ρ : Law X) (a : ℝ) (V : Type) (_ : Fintype V) (m : ℕ) (Z : X → V × Y → ℝ),
      Change ν ρ (p.K^(α-p.σ)) ∧ Test ρ y Z p.K p.D α p.δ p.σ a t.C p.m₀ m t.L B H := by
  obtain ⟨μ,V,hV,v,m,a,d,c,hd,hm,hm',hl,hu,hμ,hv,hg,hc⟩ := q.path.path ha ha' hy
  have ha₁ := p.room hd (by linarith only [ha,hl] : 0.11-12*(d:ℝ)*p.σ ≤ a)
  have ha₂ := hu.trans ha'
  obtain ⟨ρ,hρ,ht,hb,hs⟩ := q.normalize ha₁ ha₂ hv hd hc hy.dim
  refine ⟨ρ,a,V,hV,m,p.top⁻¹ • c.z,(hμ.step hρ ?_).change,?_,hu,hv.lower,hv.dim,
    hm,hm'.trans q.cap_bound,hb,hs,q.trial ha₁ ha₂ hm hm' hv hg hd hc hρ ht
      (hy.bounded.shift hμ) hy.dim⟩
  · have hh := rpow_le_rpow_of_exponent_le p.k1 (by linarith only [hu,p.hσ] :
      a-9*p.σ ≤ α-p.σ)
    linarith only [hh,rpow_nonneg p.k0.le (α-p.σ)]
  · linarith only [hl,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) p.hσ.le]

end Plan

def Calibrated (t : Tools) (B H : ℕ) : Prop :=
  ∀ p : Plan t, size p.K p.D p.δ ^ H ≤ log p.m₀ →
    (size p.K p.D p.δ + log p.m₀ + 1/p.σ)^H ≤ log p.K → p.Checks B H

theorem search_of_calibrated (h : Calibrated t B H) : Search t.C t.L B H := by
  intro X Y hX hY μ y K D α δ σ m₀ hk hd ha ha' he he' hs hs' hm hl hu hY hb hc hmixed hv
  let p : Plan t := ⟨K,D,σ,δ,m₀,hk,hd,hs,hs',he,he',hm⟩
  refine (h p hl hu).solve ha ha' ⟨hY,hb,hc,hmixed,?_⟩
  exact le_trans (by change (δ/10)^2 ≤ δ^2; nlinarith only [sq_nonneg δ]) hv

end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Threshold
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open Filter
variable {t : Tools}

namespace Plan
variable (p : Plan t)

def small := size p.K p.D p.δ
def total := p.small + log p.m₀ + 1/p.σ

lemma logK_nn : 0 ≤ log p.K := log_nonneg p.k1
lemma logM_nn : 0 ≤ log p.m₀ := log_nonneg p.m1
lemma loglog_nn : 0 ≤ log (2+log p.K) :=
  log_nonneg (by linarith only [p.logK_nn])

lemma logδ_nn : 0 ≤ log (2/p.δ) := log_nonneg (by
  rw [le_div_iff₀ p.hδ]
  linarith only [p.hδ'])

lemma small_ge : p.D ≤ p.small := by
  unfold small size
  linarith only [p.loglog_nn,p.logδ_nn]

lemma small_two : 2 ≤ p.small := p.hd.trans p.small_ge
lemma small_one : 1 ≤ p.small := p.d1.trans p.small_ge

lemma total_ge : p.small ≤ p.total := by
  have hs := p.hσ
  exact (le_add_of_nonneg_right p.logM_nn).trans (le_add_of_nonneg_right (by positivity))

lemma total_two : 2 ≤ p.total := p.small_two.trans p.total_ge
lemma total_one : 1 ≤ p.total := p.small_one.trans p.total_ge

lemma σ_le : p.σ ≤ 1/10^4 := by
  exact p.hσ'.trans (one_div_le_one_div_of_le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (by simp)))

def Large (n : ℕ) := p.small^n ≤ log p.m₀ ∧ p.total^n ≤ log p.K

lemma Large.down {p : Plan t} {i j : ℕ} (h : p.Large j) (hle : i ≤ j) : p.Large i :=
  ⟨(pow_le_pow_right₀ p.small_one hle).trans h.1,
    (pow_le_pow_right₀ p.total_one hle).trans h.2⟩

end Plan

def high (t : Tools) : Filter (Plan t) where
  sets := {S | ∃ n : ℕ, ∀ p : Plan t, p.Large n → p ∈ S}
  univ_sets := ⟨0,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨n,h⟩ hs
    exact ⟨n,fun p hp => hs (h p hp)⟩
  inter_sets := by
    rintro _ _ ⟨n,h⟩ ⟨m,g⟩
    exact ⟨n+m,fun p hp =>
      ⟨h p (hp.down (Nat.le_add_right _ _)),g p (hp.down (Nat.le_add_left _ _))⟩⟩

lemma high_iff {P : Plan t → Prop} :
    (∀ᶠ p in high t, P p) ↔ ∃ n : ℕ, ∀ p : Plan t, p.Large n → P p := Iff.rfl

lemma high_pow (n : ℕ) : ∀ᶠ p in high t, p.Large n :=
  high_iff.mpr ⟨n,fun _ h => h⟩

structure Base (t : Tools) where
  val : Plan t → ℝ
  ge : ∀ p, 2 ≤ val p

def arityBase (t : Tools) : Base t := ⟨fun p => 2+p.D,fun p => le_add_of_nonneg_right p.d0.le⟩
def seedBase (t : Tools) : Base t := ⟨Plan.small,Plan.small_two⟩
def trialBase (t : Tools) : Base t := ⟨Plan.total,Plan.total_two⟩

lemma Base.one (w : Base t) (p : Plan t) : 1 ≤ w.val p := by linarith only [w.ge p]

structure Poly (w : Base t) (f : Plan t → ℝ) : Prop where
  nn : ∀ᶠ p in high t, 0 ≤ f p
  bound : ∃ n : ℕ, ∀ᶠ p in high t, f p ≤ w.val p ^ n

structure Factor (w : Base t) (f : Plan t → ℝ) : Prop where
  ge : ∀ᶠ p in high t, 1 ≤ f p
  cost : Poly w (fun p => log (f p))

abbrev SmallCost := Factor (seedBase t)
abbrev Moderate := Factor (trialBase t)

variable {w w' : Base t} {f g : Plan t → ℝ} {k : Plan t → ℕ} {a : ℝ}

namespace Poly

lemma cnst (w : Base t) (ha : 0 ≤ a) : Poly w (fun _ => a) := by
  refine ⟨Eventually.of_forall fun _ => ha,⌈a⌉₊,Eventually.of_forall fun p =>
    (Nat.le_ceil a).trans ?_⟩
  have h : (⌈a⌉₊:ℝ) ≤ (2:ℝ)^⌈a⌉₊ := by exact_mod_cast Nat.lt_two_pow_self.le
  exact h.trans (pow_le_pow_left₀ (by norm_num) (w.ge p) _)

lemma le (h : Poly w g) (hf : ∀ᶠ p in high t, 0 ≤ f p) (hle : ∀ᶠ p in high t, f p ≤ g p) :
    Poly w f := by
  obtain ⟨n,hn⟩ := h.bound
  exact ⟨hf,n,(hle.and hn).mono fun _ hh => hh.1.trans hh.2⟩

lemma below (h : Poly w g) (hf : ∀ p, 0 ≤ f p) (hle : ∀ p, f p ≤ g p) : Poly w f :=
  h.le (Eventually.of_forall hf) (Eventually.of_forall hle)

lemma basic (w : Base t) : Poly w w.val :=
  ⟨Eventually.of_forall fun p => zero_le_one.trans (w.one p),1,
    Eventually.of_forall fun _ => (pow_one _).ge⟩

lemma add (h : Poly w f) (g' : Poly w g) : Poly w (fun p => f p + g p) := by
  obtain ⟨n,hn⟩ := h.bound
  obtain ⟨m,hm⟩ := g'.bound
  refine ⟨(h.nn.and g'.nn).mono fun _ hh => add_nonneg hh.1 hh.2,n+m+1,?_⟩
  filter_upwards [hn,hm] with p h₁ h₂
  have h₁' := h₁.trans (pow_le_pow_right₀ (w.one p) (Nat.le_add_right n m))
  have h₂' := h₂.trans (pow_le_pow_right₀ (w.one p) (Nat.le_add_left m n))
  rw [pow_succ]
  linarith only [h₁',h₂',mul_le_mul_of_nonneg_left (w.ge p)
    (pow_nonneg (zero_le_one.trans (w.one p)) (n+m))]

lemma mul (h : Poly w f) (g' : Poly w g) : Poly w (fun p => f p * g p) := by
  obtain ⟨n,hn⟩ := h.bound
  obtain ⟨m,hm⟩ := g'.bound
  refine ⟨(h.nn.and g'.nn).mono fun _ hh => mul_nonneg hh.1 hh.2,n+m,?_⟩
  filter_upwards [hn,hm,g'.nn] with p h₁ h₂ hg
  rw [pow_add]
  exact mul_le_mul h₁ h₂ hg (pow_nonneg (zero_le_one.trans (w.one p)) _)

lemma pow (h : Poly w f) (n : ℕ) : Poly w (fun p => f p ^ n) := by
  obtain ⟨m,hm⟩ := h.bound
  refine ⟨h.nn.mono fun _ hh => pow_nonneg hh _,m*n,?_⟩
  filter_upwards [hm,h.nn] with p h₁ h₂
  rw [pow_mul]
  exact pow_le_pow_left₀ h₂ h₁ n

lemma enlarge (h : Poly w f) (hg : Poly w' w.val) : Poly w' f := by
  obtain ⟨n,hn⟩ := h.bound
  exact (hg.pow n).le h.nn hn

lemma div (h : Poly w f) (ha : 0 ≤ a) : Poly w (fun p => f p/a) := by
  simpa only [div_eq_mul_inv] using h.mul (cnst w (inv_nonneg.mpr ha))

lemma ceil (h : Poly w f) : Poly w (fun p => (⌈f p⌉₊:ℝ)) :=
  (h.add (cnst w zero_le_one)).le (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (h.nn.mono fun _ hh => (Nat.ceil_lt_add_one hh).le)

lemma factor (h : Poly w f) (h₁ : ∀ᶠ p in high t, 1 ≤ f p) : Factor w f :=
  ⟨h₁,h.le (h₁.mono fun _ hh => log_nonneg hh) (h₁.mono fun _ hh =>
    (log_le_sub_one_of_pos (zero_lt_one.trans_le hh)).trans (sub_le_self _ zero_le_one))⟩

lemma exp (h : Poly w f) : Factor w (fun p => Real.exp (f p)) :=
  ⟨h.nn.mono fun _ hh => one_le_exp_iff.mpr hh,by simpa only [log_exp] using h⟩

lemma small (h : Poly (arityBase t) f) : Poly (seedBase t) f := by
  refine h.enlarge (((cnst (seedBase t) (by norm_num : (0:ℝ) ≤ 2)).add
    (basic (seedBase t))).below (fun p => ?_) (fun p => ?_))
  · exact zero_le_one.trans ((arityBase t).one p)
  · exact add_le_add le_rfl p.small_ge

lemma big (h : Poly (seedBase t) f) : Poly (trialBase t) f :=
  h.enlarge ((basic _).below (fun p => zero_le_one.trans p.small_one) Plan.total_ge)

lemma first (h : Poly (seedBase t) f) : ∀ᶠ p in high t, f p ≤ log p.m₀ := by
  obtain ⟨n,hn⟩ := h.bound
  filter_upwards [hn,high_pow n] with p hh hp
  exact hh.trans hp.1

lemma second (h : Poly (trialBase t) f) : ∀ᶠ p in high t, f p ≤ log p.K := by
  obtain ⟨n,hn⟩ := h.bound
  filter_upwards [hn,high_pow n] with p hh hp
  exact hh.trans hp.2

end Poly
end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Factor
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open Filter
variable {t : Tools} {w : Base t} {f g : Plan t → ℝ} {k : Plan t → ℕ} {a : ℝ}

namespace Poly

lemma agree (h : Poly w f) (e : ∀ᶠ p in high t, f p = g p) : Poly w g :=
  h.le ((h.nn.and e).mono fun _ hh => hh.1.trans_eq hh.2)
    (e.mono fun _ he => he.ge)

lemma sigma : Poly (trialBase t) (fun p => 1 / p.σ) := by
  refine (basic _).below (fun p => div_nonneg zero_le_one p.hσ.le) ?_
  exact fun p => le_add_of_nonneg_left (add_nonneg (zero_le_one.trans p.small_one) p.logM_nn)

lemma logM : Poly (trialBase t) (fun p => log p.m₀) := by
  refine (basic _).below Plan.logM_nn ?_
  intro p
  have hs := p.hσ
  exact (le_add_of_nonneg_left (zero_le_one.trans p.small_one)).trans
    (le_add_of_nonneg_right (by positivity))

lemma loglog : Poly (seedBase t) (fun p => log (2+log p.K)) := by
  refine (basic _).below Plan.loglog_nn ?_
  intro p
  exact (le_add_of_nonneg_left p.d0.le).trans (le_add_of_nonneg_right p.logδ_nn)

lemma dim : Poly (arityBase t) (fun p => p.D) :=
  (basic _).below (fun p => p.d0.le) (fun _ => le_add_of_nonneg_left (by norm_num))

end Poly

namespace Factor

lemma pos (h : Factor w f) : ∀ᶠ p in high t, 0 < f p :=
  h.ge.mono fun _ hh => zero_lt_one.trans_le hh

lemma cnst (w : Base t) (ha : 1 ≤ a) : Factor w (fun _ => a) :=
  (Poly.cnst w (zero_le_one.trans ha)).factor (Eventually.of_forall fun _ => ha)

lemma le (h : Factor w g) (hf : ∀ᶠ p in high t, 1 ≤ f p)
    (hle : ∀ᶠ p in high t, f p ≤ g p) : Factor w f :=
  ⟨hf,h.cost.le (hf.mono fun _ hh => log_nonneg hh)
    ((hf.and hle).mono fun _ hh => log_le_log (zero_lt_one.trans_le hh.1) hh.2)⟩

lemma below (h : Factor w g) (hf : ∀ p, 1 ≤ f p) (hle : ∀ p, f p ≤ g p) : Factor w f :=
  h.le (Eventually.of_forall hf) (Eventually.of_forall hle)

lemma agree (h : Factor w f) (e : ∀ᶠ p in high t, f p = g p) : Factor w g :=
  h.le ((h.ge.and e).mono fun _ hh => hh.1.trans_eq hh.2)
    (e.mono fun _ he => he.ge)

lemma mul (h : Factor w f) (g' : Factor w g) : Factor w (fun p => f p * g p) := by
  refine ⟨(h.ge.and g'.ge).mono fun _ hh => one_le_mul_of_one_le_of_one_le hh.1 hh.2,?_⟩
  exact (h.cost.add g'.cost).agree ((h.pos.and g'.pos).mono fun _ hh =>
    (log_mul hh.1.ne' hh.2.ne').symm)

lemma add (h : Factor w f) (g' : Factor w g) : Factor w (fun p => f p + g p) := by
  refine ((cnst w (by norm_num : (1:ℝ) ≤ 2)).mul (h.mul g')).le
    ((h.ge.and g'.pos).mono fun _ hh => hh.1.trans (le_add_of_nonneg_right hh.2.le)) ?_
  filter_upwards [h.ge,g'.ge] with p hf hg
  linarith only [le_mul_of_one_le_left (zero_le_one.trans hg) hf,
    le_mul_of_one_le_right (zero_le_one.trans hf) hg]

lemma ceil (h : Factor w f) : Factor w (fun p => (⌈f p⌉₊:ℝ)) :=
  (h.add (cnst w le_rfl)).le (h.ge.mono fun _ hh => hh.trans (Nat.le_ceil _))
    (h.pos.mono fun _ hh => (Nat.ceil_lt_add_one hh.le).le)

lemma power (h : Factor w f) (hk : Poly w (fun p => (k p:ℝ))) : Factor w (fun p => f p ^ k p) :=
  ⟨h.ge.mono fun _ hh => one_le_pow₀ hh,by simpa only [log_pow] using hk.mul h.cost⟩

lemma pow (h : Factor w f) (n : ℕ) : Factor w (fun p => f p ^ n) :=
  h.power (k := fun _ => n) (Poly.cnst w (by positivity))

lemma rpow (h : Factor w f) (hg : Poly w g) : Factor w (fun p => f p ^ g p) :=
  ⟨(h.ge.and hg.nn).mono fun _ hh => one_le_rpow hh.1 hh.2,
    (hg.mul h.cost).agree (h.pos.mono fun p hh => (log_rpow hh (g p)).symm)⟩

lemma big (h : SmallCost f) : Moderate f := ⟨h.ge,h.cost.big⟩

lemma fit (h : SmallCost f) (ha : 0 < a) : ∀ᶠ p in high t, f p ≤ (p.m₀:ℝ)^a := by
  filter_upwards [(h.cost.div ha.le).first,h.pos] with p hh hp
  rw [← log_le_log_iff hp (rpow_pos_of_pos (zero_lt_one.trans_le p.m1) _),
    log_rpow (zero_lt_one.trans_le p.m1),mul_comm]
  exact (div_le_iff₀ ha).mp hh

lemma fit_one (h : SmallCost f) : ∀ᶠ p in high t, f p ≤ (p.m₀:ℝ) := by
  simpa only [rpow_one] using h.fit zero_lt_one

lemma tiny (h : Moderate f) : ∀ᶠ p in high t, f p*TangentCoarse.tiny p.K p.σ ≤ 1 := by
  have hh := (((Poly.cnst _ (by norm_num : (0:ℝ) ≤ 10^5)).mul h.cost).mul Poly.sigma).second
  filter_upwards [hh,h.pos] with p hl hp
  rw [TangentCoarse.tiny,neg_div,rpow_neg p.k0.le,← div_eq_mul_inv,
    div_le_one (rpow_pos_of_pos p.k0 _),← log_le_log_iff hp (rpow_pos_of_pos p.k0 _),
    log_rpow p.k0]
  have hs := p.hσ
  rw [← mul_div_assoc,mul_one,div_le_iff₀ hs] at hl
  linarith only [hl]

end Factor

lemma high_first (t : Tools) (a : ℝ) (ha : 0 ≤ a) :
    ∀ᶠ p in high t, a ≤ log p.m₀ :=
  (Poly.cnst _ ha).first

lemma high_slack (t : Tools) : ∀ᶠ p in high t, Slack p.K p.σ := by
  filter_upwards [((Poly.cnst _ (by norm_num : (0:ℝ) ≤ 10^15)).mul Poly.sigma).second]
    with p hp
  exact ⟨p.hk,p.hσ,p.σ_le,by simpa only [← mul_div_assoc,mul_one] using hp⟩

end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Ranges
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open Filter TangentOptimize
variable {t : Tools} {w : Base t} {f g : Plan t → ℝ}

namespace Poly

lemma plan_ratio : Poly (arityBase t) (fun p => ratio p.D) :=
  (cnst _ (by norm_num : (0:ℝ) ≤ 2)).add (dim.div (by norm_num [rate] : 0 ≤ rate))

lemma plan_J : Poly (arityBase t) (fun p => (p.J:ℝ)) := (plan_ratio.pow t.B).ceil

lemma plan_levels : Poly (arityBase t) (fun p => (levels p.D:ℝ)) := by
  have h : Poly (arityBase t) (fun p => log (100*ratio p.D)) :=
    (((cnst _ (by norm_num : (0:ℝ) ≤ 100)).mul plan_ratio).factor
      (Eventually.of_forall fun p => by linarith only [p.ratio_one])).cost
  simp only [levels,Nat.cast_add,Nat.cast_ofNat]
  exact (cnst _ (by norm_num : (0:ℝ) ≤ 10)).add ((h.div (log_nonneg (by norm_num))).ceil)

lemma plan_names : Poly (arityBase t) (fun p => p.names) :=
  (((cnst _ (by norm_num : (0:ℝ) ≤ 10^8)).mul
    ((dim.add (cnst _ zero_le_one)).pow 2)).add
    ((cnst _ (by norm_num : (0:ℝ) ≤ 2)).mul plan_levels)).add (cnst _ (by norm_num))

lemma plan_b : Poly (arityBase t) (fun p => p.b) :=
  (cnst _ (by norm_num : (0:ℝ) ≤ 4)).mul
    ((cnst _ (by norm_num : (0:ℝ) ≤ 2)).add plan_names)

lemma inv_charge : Poly (arityBase t) (fun p => p.charge⁻¹) := by
  simp only [Plan.charge,one_div,inv_inv]
  exact (cnst _ (by norm_num : (0:ℝ) ≤ 1000)).mul (plan_levels.add (cnst _ zero_le_one))

lemma to_small (h : Poly (arityBase t) f) (h₁ : ∀ p, 1 ≤ f p) : SmallCost f :=
  h.small.factor (Eventually.of_forall h₁)

end Poly

namespace Factor

lemma logK : SmallCost (fun p : Plan t => log p.K) := by
  have h : SmallCost (fun p : Plan t => 2+log p.K) :=
    ⟨Eventually.of_forall fun p => by linarith only [p.logK_nn],Poly.loglog⟩
  refine h.le ?_ (Eventually.of_forall fun _ => le_add_of_nonneg_left (by norm_num))
  exact (high_pow 1).mono fun p hp => p.total_one.trans (by simpa using hp.2)

lemma logM : SmallCost (fun p : Plan t => log p.m₀) := by
  refine logK.le (high_first t 1 zero_le_one) ?_
  exact (high_pow 1).mono fun p hp => by
    have hh : log p.m₀ ≤ p.total := by
      have hs := p.hσ
      exact (le_add_of_nonneg_left (zero_le_one.trans p.small_one)).trans
        (le_add_of_nonneg_right (by positivity))
    exact hh.trans (by simpa using hp.2)

lemma m₀ : Moderate (fun p : Plan t => (p.m₀:ℝ)) :=
  ⟨Eventually.of_forall Plan.m1,Poly.logM⟩

lemma dim : SmallCost (fun p : Plan t => p.D) := Poly.dim.to_small Plan.d1

lemma plan_J : SmallCost (fun p : Plan t => (p.J:ℝ)) :=
  Poly.plan_J.to_small fun p => by
    have hh : (2:ℝ) ≤ p.J := by exact_mod_cast p.arity
    linarith only [hh]

lemma plan_levels : SmallCost (fun p : Plan t => (levels p.D:ℝ)) :=
  Poly.plan_levels.to_small fun p => by
    rw [levels,Nat.cast_add,Nat.cast_ofNat]
    exact (by norm_num : (1:ℝ) ≤ 10).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

lemma plan_names : SmallCost (fun p : Plan t => p.names) :=
  Poly.plan_names.to_small fun p => by
    unfold Plan.names
    linarith only [sq_nonneg (p.D+1),Nat.cast_nonneg (α := ℝ) (levels p.D)]

lemma plan_b : SmallCost (fun p : Plan t => p.b) := Poly.plan_b.to_small Plan.b_one

lemma inv_charge : SmallCost (fun p : Plan t => p.charge⁻¹) :=
  Poly.inv_charge.to_small fun p =>
    (one_le_inv₀ p.charge_pos).mpr (p.charge_le.trans (by norm_num))

lemma cap : Moderate (fun p : Plan t => p.cap) :=
  m₀.rpow (Poly.plan_ratio.small.big.pow ((t.B+4)*(t.A+20)))

lemma log_cap : SmallCost (fun p : Plan t => log p.cap) := by
  have h := ((Poly.plan_ratio (t := t)).to_small Plan.ratio_one).pow ((t.B+4)*(t.A+20))
  refine (h.mul logM).agree (Eventually.of_forall fun p => ?_)
  exact (log_rpow (zero_lt_one.trans_le p.m1) (ratio p.D^p.capExp)).symm

lemma inverse_beta : Moderate (fun p : Plan t => p.β⁻¹) := by
  simp only [Plan.β,inv_inv]
  exact cap.pow _

lemma rounds : Moderate (fun p : Plan t => (p.rounds:ℝ)) := by
  simp only [Plan.rounds,Nat.cast_add,Nat.cast_one]
  exact (cap.pow 2).ceil.add (cnst _ le_rfl)

lemma inv_delta : SmallCost (fun p : Plan t => p.δ⁻¹) := by
  have h : SmallCost (fun p : Plan t => 2/p.δ) := by
    refine ⟨Eventually.of_forall (fun p => ?_), (Poly.basic _).below Plan.logδ_nn ?_⟩
    · rw [le_div_iff₀ p.hδ]
      linarith only [p.hδ']
    · exact fun p => le_add_of_nonneg_left (add_nonneg p.d0.le p.loglog_nn)
  exact h.below (fun p => (one_le_inv₀ p.hδ).mpr (p.hδ'.trans (by norm_num)))
    (fun p => by rw [← one_div]; exact div_le_div_of_nonneg_right (by norm_num) p.hδ.le)

lemma inv_lower : SmallCost (fun p : Plan t => (lowerScale p.K p.D p.δ)⁻¹) := by
  have hc := cnst (seedBase t) (by norm_num : (1:ℝ) ≤ 1000)
  have h₁ := cnst (seedBase t) le_rfl (a := 1)
  refine (((hc.mul (dim.add h₁)).mul (h₁.add logK)).mul inv_delta).agree
    (Eventually.of_forall fun p => ?_)
  rw [lowerScale,inv_div,div_eq_mul_inv]

lemma normalizer : SmallCost (fun p : Plan t => p.normalizer) :=
  (cnst _ (by norm_num : (1:ℝ) ≤ 2)).add inv_lower

lemma growth : SmallCost (fun p : Plan t => p.G₀) := by
  have hc := Poly.cnst (seedBase t) (zero_le_one.trans t.hC)
  have he := (hc.mul (((Poly.cnst _ (by norm_num : (0:ℝ) ≤ 5)).mul Poly.dim.small).add
    (Poly.cnst _ zero_le_one))).div (by norm_num [rate] : 0 ≤ rate)
  exact (cnst _ (by norm_num : (1:ℝ) ≤ 10000)).mul he.exp

lemma inverse_score : SmallCost (fun p : Plan t => p.s⁻¹) := by
  simp only [Plan.s,inv_inv]
  exact ((cnst _ (by norm_num : (1:ℝ) ≤ 10^6)).mul growth).pow 4

end Factor
end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Penalty
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open Filter TangentOptimize
variable {t : Tools}

namespace Plan
variable (p : Plan t)

def units := 10^6*((p.J:ℝ)+1)*p.s⁻¹
def linearCost := p.units*p.penalty₀
def coefficient := 100*(p.J:ℝ)^2*p.penalty₀^4

lemma penalty_eq : p.penalty₀ = p.units * log (p.units*p.cap) := by
  unfold penalty₀ TangentOptimize.penalty units
  rw [show 10^6*((p.J:ℝ)+1)*p.cap/p.s =
    10^6*((p.J:ℝ)+1)*p.s⁻¹*p.cap by ring]
  ring

lemma R_eq : p.R = p.linearCost*p.cap := by
  unfold R linearCost units rangeCost penalty₀
  ring

lemma units_ge : 1 ≤ p.units := by
  have hs := (one_le_inv₀ p.score_pos).mpr (p.score_size.trans (by norm_num))
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (by simp)) hs

lemma penalty_nn : 0 ≤ p.penalty₀ := by
  rw [p.penalty_eq]
  exact mul_nonneg (zero_le_one.trans p.units_ge)
    (log_nonneg (one_le_mul_of_one_le_of_one_le p.units_ge p.cap_one))

lemma linearCost_nn : 0 ≤ p.linearCost :=
  mul_nonneg (zero_le_one.trans p.units_ge) p.penalty_nn

lemma R_nn : 0 ≤ p.R := by
  rw [p.R_eq]
  exact mul_nonneg p.linearCost_nn p.cap_pos.le

end Plan

namespace Factor

lemma units : SmallCost (fun p : Plan t => p.units) :=
  ((cnst _ (by norm_num : (1:ℝ) ≤ 10^6)).mul
    (plan_J.add (cnst _ le_rfl))).mul inverse_score

lemma penalty : SmallCost (fun p : Plan t => p.penalty₀) := by
  have hl : SmallCost (fun p : Plan t => log (p.units*p.cap)) := by
    refine (units.add log_cap).le ?_ (Eventually.of_forall fun p => ?_)
    · filter_upwards [log_cap.ge] with p hp
      exact hp.trans (log_le_log p.cap_pos (le_mul_of_one_le_left p.cap_pos.le p.units_ge))
    · have hh := zero_lt_one.trans_le p.units_ge
      rw [log_mul hh.ne' p.cap_pos.ne']
      linarith only [log_le_sub_one_of_pos hh]
  exact (units.mul hl).agree (Eventually.of_forall fun p => p.penalty_eq.symm)

lemma linearCost : SmallCost (fun p : Plan t => p.linearCost) := units.mul penalty

lemma R : Moderate (fun p : Plan t => p.R) :=
  (linearCost.big.mul cap).agree (Eventually.of_forall fun p => p.R_eq.symm)

lemma coefficient : SmallCost (fun p : Plan t => p.coefficient) :=
  ((cnst _ (by norm_num : (1:ℝ) ≤ 100)).mul (plan_J.pow 2)).mul (penalty.pow 4)

lemma stepCost : Moderate (fun p : Plan t => TangentOptimize.stepCost p.D p.R) :=
  (((cnst _ (by norm_num : (1:ℝ) ≤ 2)).add dim.big).add R).pow _

lemma jump : SmallCost (fun p : Plan t => p.jump) :=
  normalizer.mul ((cnst _ (by norm_num : (1:ℝ) ≤ 2)).add (penalty.pow 2))

lemma complexity : Moderate (fun p : Plan t => p.complexity) :=
  jump.big.mul ((cnst _ le_rfl).add stepCost)

lemma top : SmallCost (fun p : Plan t => p.top) :=
  (cnst _ (by norm_num : (1:ℝ) ≤ 2)).mul
    (jump.power (k := fun p => levels p.D + 1)
      (by simpa only [Nat.cast_add,Nat.cast_one] using
        Poly.plan_levels.small.add (Poly.cnst _ zero_le_one)))

lemma M : Moderate (fun p : Plan t => p.M) :=
  (((cnst _ (by norm_num : (1:ℝ) ≤ 4)).mul
    (complexity.power (k := fun p => levels p.D + 1)
      (by simpa only [Nat.cast_add,Nat.cast_one] using
        Poly.plan_levels.small.big.add (Poly.cnst _ zero_le_one)))).add
          plan_levels.big).add (cnst _ (by norm_num))

lemma prep : Poly (trialBase t) (fun p => prepSize p.K p.D p.M p.β) := by
  have hh : Moderate (fun p : Plan t => 2*p.M/p.β) := by
    simp only [div_eq_mul_inv]
    exact ((cnst _ (by norm_num : (1:ℝ) ≤ 2)).mul M).mul inverse_beta
  exact (((Poly.cnst _ (by norm_num : (0:ℝ) ≤ 2)).add Poly.dim.small.big).add
    Poly.loglog.big).add hh.cost

lemma T : Moderate (fun p : Plan t => p.T) := (prep.pow t.N).exp

lemma one_score : SmallCost (fun p : Plan t => 1/p.s) := by
  simpa only [one_div] using inverse_score (t := t)

lemma one_beta : Moderate (fun p : Plan t => 1/p.β) := by
  simpa only [one_div] using inverse_beta (t := t)

lemma opt : Poly (trialBase t) (fun p => optSize p.K p.D p.J p.cap p.s p.β p.σ) :=
  (((((((Poly.cnst _ (by norm_num : (0:ℝ) ≤ 2)).add Poly.dim.small.big).add
    Poly.plan_J.small.big).add Poly.loglog.big).add cap.cost).add
    one_score.cost.big).add one_beta.cost).add Poly.sigma

end Factor
end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Prices
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open Filter TangentOptimize
variable {t : Tools} {p : Plan t} {k m : ℕ}

lemma copies_ge_m (hm : 1 ≤ m) : (m:ℝ) ≤ (copiesAt m:ℝ) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hh := rpow_le_rpow_of_exponent_le hm' (by norm_num : (1:ℝ) ≤ 1.02)
  rw [rpow_one] at hh
  exact hh.trans (Nat.le_ceil _)

lemma copies_le_sq (hm : 1 ≤ m) : (copiesAt m:ℝ) ≤ (m:ℝ)^2 := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [← Nat.cast_pow,Nat.cast_le]
  refine Nat.ceil_le.mpr ?_
  rw [Nat.cast_pow,← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hm' (by norm_num)

namespace Plan

lemma arity_cost (p : Plan t) : (p.J:ℝ) ≤ ratio p.D^(t.B+1) := by
  rw [pow_succ]
  have h := one_le_pow₀ p.ratio_one (n := t.B)
  exact (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans (by
    linarith only [h,mul_le_mul_of_nonneg_left p.ratio_two (zero_le_one.trans h)])

lemma coeff_budget (p : Plan t) (hk : (k:ℝ) ≤ ratio p.D) (j : Index p.J) :
    p.coeff (p.degree k) j ≤ p.cap := by
  have hj : (j.val.val:ℝ) ≤ ratio p.D^(t.B+1) :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ j.val.isLt)).trans p.arity_cost
  have hr : (6:ℝ) ≤ ratio p.D^2 := by
    have hh : 3 ≤ ratio p.D := by unfold ratio rate; linarith only [p.hd]
    nlinarith only [hh]
  have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg _) hk (t.A+16)
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) hj (t.A+4)
  have h₃ : (k:ℝ)^(t.A+16) * (j.val.val:ℝ)^(t.A+4) * 6 ≤ ratio p.D^p.capExp := by
    refine (mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (pow_nonneg
      (zero_le_one.trans p.ratio_one) _)) hr (by norm_num) ?_).trans ?_
    · exact mul_nonneg (pow_nonneg (zero_le_one.trans p.ratio_one) _)
        (pow_nonneg (pow_nonneg (zero_le_one.trans p.ratio_one) _) _)
    rw [← pow_mul,← pow_add,← pow_add]
    apply pow_le_pow_right₀ p.ratio_one
    unfold capExp
    nlinarith only [t.hA,t.hB]
  rw [coeff,price,degree,Nat.cast_pow,← pow_mul,← pow_mul,cap,← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le p.m1 (by push_cast; rwa [mul_assoc] at h₃)

lemma price_budget (p : Plan t) (hk : 1 ≤ k) (hk' : (k:ℝ) ≤ ratio p.D)
    (j : Index p.J) : p.price (p.degree k) j ≤ p.cap :=
  (le_self_pow₀ (p.price_ge (p.hm.trans (p.degree_ge hk)) j) (by decide : 6 ≠ 0)).trans
    (p.coeff_budget hk' j)

lemma ticket (p : Plan t) (hm : 3 ≤ (m:ℝ)) (j : Index p.J) :
    3*(copiesAt m:ℝ)^(j.val.val^t.A) ≤ p.price m j := by
  have hm₁ : 1 ≤ (m:ℝ) := by linarith
  have hj := j.property
  have h₁ := one_le_pow₀ (by omega : 1 ≤ j.val.val) (n := t.A)
  have h₂ : 3 ≤ j.val.val^4 := by
    exact le_trans (by decide : 3 ≤ (2:ℕ)^4) (Nat.pow_le_pow_left hj _)
  have hh : 2*j.val.val^t.A + 1 ≤ j.val.val^(t.A+4) := by
    rw [pow_add]
    exact le_trans (by omega : 2*j.val.val^t.A + 1 ≤ j.val.val^t.A*3)
      (Nat.mul_le_mul_left _ h₂)
  refine (mul_le_mul hm (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (copies_le_sq (by exact_mod_cast hm₁ : 1 ≤ m)) _) (by positivity) (by positivity)).trans ?_
  rw [← pow_mul,mul_comm,← pow_succ]
  exact pow_le_pow_right₀ hm₁ hh

def maxCopies (p : Plan t) := 2*(⌈(p.cap^2)^(ratio p.D^t.B)⌉₊:ℝ)

lemma max_copies (p : Plan t) (hm : 1 ≤ m) (hm' : (m:ℝ) ≤ p.cap) :
    (p.Q m:ℝ) ≤ p.maxCopies := by
  rw [Q,Nat.cast_mul,Nat.cast_ofNat,maxCopies]
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.ceil_mono ?_)) (by norm_num)
  exact rpow_le_rpow (Nat.cast_nonneg _)
    ((copies_le_sq hm).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hm' _))
    (pow_nonneg (zero_le_one.trans p.ratio_one) _)

lemma maxCopies_ge (p : Plan t) : 1 ≤ p.maxCopies := by
  have h := one_le_rpow (one_le_pow₀ p.cap_one (n := 2))
    (pow_nonneg (zero_le_one.trans p.ratio_one) t.B)
  unfold maxCopies
  linarith only [h.trans (Nat.le_ceil _)]

end Plan

namespace Factor

lemma maxCopies : Moderate (fun p : Plan t => p.maxCopies) :=
  (cnst _ (by norm_num : (1:ℝ) ≤ 2)).mul
    (((cap.pow 2).rpow (Poly.plan_ratio.small.big.pow t.B)).ceil)

lemma power_size : Poly (trialBase t) (fun p => regSize p.D p.maxCopies p.σ) := by
  have c₁ := cnst (trialBase t) (a := 1) le_rfl
  have c₂ := cnst (trialBase t) (by norm_num : (1:ℝ) ≤ 2)
  have h₁ := c₂.add (maxCopies.add c₂)
  have h₂ := c₂.mul ((maxCopies.add c₁).mul dim.big)
  exact (((Poly.cnst _ (by norm_num : (0:ℝ) ≤ 2)).add h₁.cost).add h₂.cost).add Poly.sigma

lemma inverse_size : Poly (trialBase t) (fun p => 2+p.D/rate+log (p.cap^2)) :=
  Poly.plan_ratio.small.big.add (cap.pow 2).cost

lemma inverse_threshold : Poly (seedBase t) (fun p => 2+p.D/rate+log (2+log p.K)) :=
  Poly.plan_ratio.small.add Poly.loglog

end Factor
end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Loop
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open Filter TangentOptimize
variable {t : Tools} {p : Plan t} {m : ℕ}

lemma high_degree (t : Tools) (a : ℝ) (ha : 0 ≤ a) :
    ∀ᶠ p in high t, a ≤ (p.m₀:ℝ) :=
  (high_first t a ha).mono fun p hh => by
    linarith only [hh,log_le_sub_one_of_pos (zero_lt_one.trans_le p.m1)]

lemma high_beta (t : Tools) : ∀ᶠ p in high t, p.β ≤ 1/1000 := by
  filter_upwards [high_degree t 1000 (by norm_num)] with p hp
  have h := (p.degree_bound (k := 1) (by simpa using p.ratio_one))
  simp only [Plan.degree,one_pow,pow_one] at h
  rw [Plan.β,← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    ((hp.trans h).trans (le_self_pow₀ p.cap_one (by decide)))

lemma high_reg (t : Tools) {c : ℝ} (hc : 1 ≤ c) :
    ∀ᶠ p in high t, (2 + log 3 + log (2*(c*p.D)) + 1/p.σ)^t.G ≤ log p.K := by
  have hd := ((Factor.cnst (trialBase t) (by norm_num : (1:ℝ) ≤ 2)).mul
    ((Factor.cnst _ hc).mul Factor.dim.big)).cost
  have hi := Poly.cnst (trialBase t)
    (show 0 ≤ 2+log 3 by linarith only [log_nonneg (by norm_num : (1:ℝ) ≤ 3)])
  exact (((hi.add hd).add Poly.sigma).pow t.G).second

lemma regSize_mono (p : Plan t) {Q Q' : ℝ} (hQ : 0 ≤ Q) (hle : Q ≤ Q') :
    regSize p.D Q p.σ ^ t.G ≤ regSize p.D Q' p.σ ^ t.G := by
  have hn := p.hσ
  have hd := p.d1
  have h₁ : 1 ≤ 2+(Q+2) := by linarith
  have h₂ : 1 ≤ 2*((Q+1)*p.D) :=
    one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_mul_of_one_le_of_one_le (by linarith) hd)
  have he : 0 ≤ regSize p.D Q p.σ := by
    unfold regSize
    linarith only [log_nonneg h₁,log_nonneg h₂,one_div_pos.mpr hn]
  refine pow_le_pow_left₀ he ?_ _
  exact add_le_add (add_le_add (add_le_add le_rfl
    (log_le_log (zero_lt_one.trans_le h₁) (by linarith)))
    (log_le_log (zero_lt_one.trans_le h₂) (by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (add_le_add hle le_rfl) p.d0.le) (by norm_num)))) le_rfl

lemma high_loop (t : Tools) :
    ∀ᶠ p in high t, ∀ m : ℕ, p.m₀ ≤ m → (m:ℝ) ≤ p.cap →
      (∀ j, p.price m j ≤ p.cap) → p.Loop m := by
  have hcost := ((Factor.cnst (trialBase t) (by norm_num : (1:ℝ) ≤ 32)).mul Factor.rounds).tiny
  filter_upwards [high_slack t,high_degree t 3 (by norm_num),high_reg t (c := 1) le_rfl,
    (Factor.power_size.pow t.G).second,Factor.maxCopies.tiny,
    (Factor.inverse_threshold.pow t.H).first,(Factor.inverse_size.pow t.H).second,
    hcost] with p hs hd hr hp hQ hl hu hc
  intro m hm hm' ht
  have hm₁ := p.hm.trans hm
  have hm₂ : (p.m₀:ℝ) ≤ m := by exact_mod_cast hm
  have hh := p.max_copies hm₁ hm'
  refine ⟨hs,hm₁,by simpa only [one_mul] using hr,?_,?_,?_,?_,p.ticket (hd.trans hm₂),ht,hc⟩
  · exact (regSize_mono p (Nat.cast_nonneg _) hh).trans hp
  · exact (mul_le_mul_of_nonneg_right hh hs.lpos.le).trans hQ
  · exact hl.trans (log_le_log (zero_lt_one.trans_le p.m1) (hm₂.trans (copies_ge_m hm₁)))
  · have hn : 1 ≤ (copiesAt m:ℝ) := by exact_mod_cast copies_ge hm₁
    have hl' := log_le_log (zero_lt_one.trans_le hn)
      ((copies_le_sq hm₁).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hm' _))
    refine (pow_le_pow_left₀ ?_ (add_le_add le_rfl hl') t.H).trans hu
    exact add_nonneg (zero_le_one.trans p.ratio_one) (log_nonneg hn)

lemma high_marginal (t : Tools) :
    ∀ᶠ p in high t, ∀ m : ℕ, 1 ≤ m → (∀ j, p.price m j ≤ p.cap) →
      ∀ j, 3*tiny p.K p.σ*p.price m j^12 ≤ p.marg := by
  have hh := ((((Factor.cnst (trialBase t) (by norm_num : (1:ℝ) ≤ 3)).mul
    (Factor.cap.pow 12)).mul Factor.coefficient.big).mul (Factor.inverse_score.big.pow 2)).tiny
  filter_upwards [hh,Factor.coefficient.ge,high_slack t] with p ht hC hs
  intro m hm hp j
  have hs' := p.score_pos
  have hc := zero_lt_one.trans_le hC
  change _ ≤ p.s^2/p.coefficient
  rw [le_div_iff₀ hc]
  have hn := hs.lpos
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (p.price_ge hm j)) (hp j) 12)
      (by positivity : 0 ≤ 3*tiny p.K p.σ)) hc.le).trans ?_
  rw [inv_pow,mul_right_comm _ (_⁻¹),← div_eq_mul_inv,div_le_one (by positivity)] at ht
  linarith only [ht]

lemma high_room (t : Tools) :
    ∀ᶠ p in high t, p.cap^3 ≤ p.K^(0.0005:ℝ) := by
  filter_upwards [(Factor.cap.pow 3).tiny,high_slack t] with p hh hs
  have ht := hs.pay hh (by linarith only [hs.le] : (0:ℝ)+p.σ ≤ 0.0005)
  simpa only [rpow_zero,mul_one] using ht

lemma high_levels (t : Tools) : ∀ᶠ p in high t, ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ ratio p.D →
    p.Level (p.degree k) := by
  filter_upwards [high_loop t,high_beta t,(Factor.opt.pow t.N).second,
    high_marginal t,high_room t] with p hq hβ ho hm hr
  intro k hk hk'
  have hp := p.price_budget hk hk'
  have h := p.degree_ge hk
  have hi := p.hm.trans h
  refine ⟨hq _ h (p.degree_bound hk') hp,hβ.trans (by norm_num),ho,p.coeff_budget hk',
    hm _ hi hp,fun j => ?_⟩
  exact (pow_le_pow_left₀ (zero_le_one.trans (p.price_ge hi j)) (hp j) 3).trans hr

end LogRank.TangentCoarse
end
