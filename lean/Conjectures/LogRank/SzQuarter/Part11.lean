import Conjectures.LogRank.SzQuarter.Part10

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.ScaleModel.AtomSplit
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

variable {X V I : Type} [Fintype X] [Fintype V] [Fintype I]
  {μ : Law X} {a : Allowance} {f z : X → V → ℝ} {D σ θ τ : ℝ}

lemma Bdd.transform {A : Matrix I V ℝ} (hf : Bdd μ f D) (ha : Op A 1) :
    Bdd μ (fun x => A *ᵥ f x) D :=
  fun x hx => (vnorm_small ha.small _).trans (hf x hx)

lemma projection_term {A : Matrix V I ℝ} (ha : Op A 1)
    (hD : 0 < D) (hf : Bdd μ f D)
    (hd : 2 ≤ a.d) (he : (Fintype.card I:ℝ) ≤ a.e)
    (hp : padFactor a.q*D ≤ a.P) (hs : 2 ≤ a.S) :
    a.term μ (fun x => (A*Aᵀ) *ᵥ f x) := by
  have hA : Op (D • A) D := by simpa only [mul_one] using ha.scale hD.le
  have hy : Bdd μ (D⁻¹ • fun x => Aᵀ *ᵥ f x) 1 := by
    simpa only [abs_of_pos (inv_pos.mpr hD),inv_mul_cancel₀ hD.ne']
      using (hf.transform ha.transpose).smul D⁻¹
  have ht := a.admit_linear hA hy hd he hp hs
  apply Expressed.congr ht
  intro x _
  rw [Pi.smul_apply,smul_mulVec,Matrix.mulVec_smul,smul_smul,mul_inv_cancel₀ hD.ne',
    one_smul,mulVec_mulVec]

theorem split_test (hz : Bdd μ z 1) (hD : 0 < D) (hf : Bdd μ f D)
    (hσ : 0 < σ) (hd : 2 ≤ a.d) (he : σ ≤ a.e)
    (hp : padFactor a.q*D ≤ a.P) (hs : 2 ≤ a.S)
    (ht : θ ≤ μ.E (fun x => z x ⬝ᵥ f x)) (τ : ℝ) :
    (∃ y, a.term μ y ∧ τ ≤ μ.E (fun x => z x ⬝ᵥ y x)) ∨
    (∃ G : Mat V, Op G 1 ∧ Spread μ (fun x => G *ᵥ z x) σ⁻¹ ∧
      θ-τ ≤ μ.E (fun x => G *ᵥ z x ⬝ᵥ f x)) := by
  obtain ⟨I,fi,A,hi,ha,hg,hv⟩ := spectral_split μ z hz hσ
  by_cases hh : τ ≤ μ.E (fun x => z x ⬝ᵥ ((A*Aᵀ) *ᵥ f x))
  · exact Or.inl ⟨_,projection_term ha hD hf hd (hi.trans he) hp hs,hh⟩
  refine Or.inr ⟨_,hg,hv,?_⟩
  simp only [sub_mulVec, one_mulVec, sub_dotProduct, Law.E_sub]
  have h' (x : X) : (A*Aᵀ) *ᵥ z x ⬝ᵥ f x = z x ⬝ᵥ ((A*Aᵀ) *ᵥ f x) := by
    rw [mv_dot,transpose_mul,transpose_transpose]
  simp only [h']
  linarith only [ht,hh]

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Stage
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts

structure Stage where
  K : ℝ
  D : ℝ
  α : ℝ
  C : ℝ
  ξ : ℝ
  L : ℕ
  J : ℕ
  hk : 2 ≤ K
  hd : 1 ≤ D
  hξ : 0 < ξ
  hξ' : ξ ≤ 1
  estimates : Estimates α C L
  reg : Regularization J

namespace Stage
variable (s : Stage)

def a := gaugeRate s.α
def T := s.K^s.α
def M := multiplier s.C s.D s.a

lemma hk' : 1 ≤ s.K := (by norm_num : (1:ℝ) ≤ 2).trans s.hk
lemma hk0 : 0 < s.K := zero_lt_one.trans_le s.hk'
lemma hd0 : 0 < s.D := zero_lt_one.trans_le s.hd
lemma hα : 0 < s.α := s.estimates.1
lemma hc : 1 ≤ s.C := s.estimates.2.2.1
lemma hL : 1 ≤ s.L := s.estimates.2.2.2.1
lemma ha0 : 0 < s.a := mul_pos (by norm_num) s.hα
lemma ha1 : s.a ≤ base/100 := s.estimates.2.1
lemma ha : s.a ≤ 1 := s.ha1.trans (by norm_num [base])
lemma ht : 1 ≤ s.T := one_le_rpow s.hk' s.hα.le
lemma hm : 1 ≤ s.M := by
  have := s.hc
  have := s.hd
  have := s.ha0
  exact Real.one_le_exp_iff.mpr (by positivity)
lemma extract : Extract s.α s.C s.L := s.estimates.2.2.2.2.1
lemma cover : Cover s.C s.L := s.estimates.2.2.2.2.2.1
lemma operator : Operator s.C s.L := s.estimates.2.2.2.2.2.2.1
lemma relative : Relative s.C s.L := s.estimates.2.2.2.2.2.2.2.1
lemma multi : Multi s.C s.L := s.estimates.2.2.2.2.2.2.2.2

def CoverSize (R : ℝ) := (2+s.D+1/s.a+log (2*R))^s.L ≤ log s.K
def RegSize (a b i : ℝ) := RegBudget s.K s.D a b i s.J
def CutSize (R τ i j : ℝ) := CutBudget s.K s.D R s.ξ τ i j s.L

structure PairSize (d e z t P R δ ε : ℝ) : Prop where
  hR : 4 ≤ R
  he : 0 < ε
  he' : ε ≤ 1
  hg : 192/finalRate ≤ log s.K
  hl : (2+log 3+log (2*s.D)+1/(base/64-finalRate))^s.J ≤ log s.K
  hl' : (2+s.D+1/finalRate+log (2*R/ε))^s.L ≤ log s.K
  hdU : 2*d+1 ≤ s.K^s.D
  hdH : 2*e ≤ s.K^s.D
  hdV : z ≤ s.K^s.D
  ht : 0 < t
  hp : 4*P ≤ R
  hδ : 0 ≤ δ
  small : (multiplier s.C s.D finalRate)^2 *
    ((4*s.K^(-finalRate/6))^2 * t⁻¹ * (z * R^2)) + ε^2 ≤ δ^2

variable {s}

lemma PairSize.preparation {d e z t P R δ ε : ℝ} {X U V H : Type}
    [Fintype X] [Fintype U] [Fintype V] [Fintype H]
    (h : s.PairSize d e z t P R δ ε)
    (hU : (Fintype.card U:ℝ) ≤ d) (hH : (Fintype.card H:ℝ) ≤ e)
    (hV : (Fintype.card V:ℝ) ≤ z) :
    PairPreparation X U H V s.K t P δ := by
  have := h.ht
  apply pair_preparation s.reg s.relative s.hk s.hd h.hR h.he h.he' h.hg h.hl h.hl'
    _ _ (hV.trans h.hdV) h.ht h.hp h.hδ
  · refine le_trans ?_ h.small
    gcongr
  · simp only [RealSpace,Fintype.card_sum,Nat.cast_add]
    linarith only [hU,h.hdU]
  · simp only [RealSpace,Fintype.card_sum,Nat.cast_add]
    linarith only [hH,h.hdH]

end Stage
end LogRank.ScaleModel
end

-- LogRank.ScaleModel.GroupResponse
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
variable {X V U H Z G I : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype H] [Fintype Z]
  [Fintype G] [Fintype I] {p q : ℕ} {μ : Law X} {P S B M e : ℝ}
  {A : Coeff p U (H × G) Z} {L : Matrix V (RealSpace Z) ℝ}
  {s : X → Word U p × G → ℂ} {h : X → H → ℂ} {y : X → I → ℝ} {D : Matrix H I ℂ}

lemma AcceptedGroup.cap {z : Word U p × G → ℂ} (hs : AcceptedGroup A P S B z) :
    COp (cslice (grouped (canonical A)) z) P := by
  obtain ⟨u,g,ha,hg,rfl⟩ := hs.decomp
  refine ⟨ha.bound.nn,fun w => ?_⟩
  rw [grouped_applyC]
  apply (ha.bound.apply _).trans
  rw [cnorm_pair]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (cnorm_nn _) hg) ha.bound.nn

lemma centered_response_bdd {F : Matrix Z (U × H) ℝ} {u : X → U → ℂ}
    (hs : ∀ x, 0 < μ x → COp (cslice F (u x)) B)
    (hb : 0 ≤ B) (hl : Op L M) (hh : CBdd μ h 1) :
    Bdd μ (fun x => response F L (u x - cmean μ u) (h x)) (M*(B+B)) := by
  intro x hx
  apply hl.eval
  rw [encode_norm,cslice_sub]
  simpa only [mul_one] using
    ((hs x hx).sub (cslice_mean_op hb hs)).eval (hh x hx)

lemma group_expr (hs : ∀ x, 0 < μ x → AcceptedGroup A P S B (s x))
    (ha : Op (canonical A) (P*S^p)) (hl : Op L M) (hD : COp D 2)
    (hp : 0 ≤ P) (hS : 1 ≤ S) (hy : Bdd μ y 1) :
    Expressed μ (p+p)
      (fun x => response (grouped (canonical A)) L (s x) (D *ᵥ lift (y x)))
      (p*(2*Fintype.card U)+1) (Fintype.card I * (2*Fintype.card G))
      (M*(realFactor p*P*4)) (slotFactor p*S) := by
  choose u g hu using fun x hx => (hs x hx).decomp
  let v := fun x => if hx : 0 < μ x then u x hx else 0
  let a := fun x => if hx : 0 < μ x then g x hx else 0
  let z := fun x => prodVec (y x) (encode (a x))
  have hD' : COp (D ⊗ₖ decode G) 4 := by
    simpa only [show (2:ℝ)*2 = 4 by norm_num] using hD.kron (decode_op G)
  have hz : Bdd μ z 1 := by
    intro x hx
    simp only [z,a,dite_eq_left hx,vnorm_prod,encode_norm]
    exact (mul_le_of_le_one_right (vnorm_nn _) (hu x hx).2.1).trans (hy x hx)
  have hv (x : X) (hx : 0 < μ x) : Accepted A P S (v x) := by
    simpa only [v,dite_eq_left hx] using (hu x hx).1
  have he := (Accepted.expressed hv ha hD' hp hS hz).output hl
  have hcard : (Fintype.card (I × RealSpace G) : ℝ) =
      Fintype.card I * (2*(Fintype.card G:ℝ)) := by simp [RealSpace,two_mul]
  rw [hcard] at he
  refine he.congr fun x hx => ?_
  simp only [response,v,z,a,dite_eq_left hx,(hu x hx).2.2,grouped_applyC,
    lift_pair,kron_pair,decode_encode]

def groupCap (p q : ℕ) (M P : ℝ) := 2*(padFactor q * (M*(realFactor p*P*4)))

theorem group_expr_center (hs : ∀ x, 0 < μ x → AcceptedGroup A P S B (s x))
    (ha : Op (canonical A) (P*S^p)) (hl : Op L M) (hD : COp D 2)
    (hp : 0 ≤ P) (hS : 1 ≤ S) (hy : Bdd μ y 1) (hq : p+p ≤ q)
    (he : (Fintype.card I:ℝ) ≤ e) (he' : Fintype.card I * (2*(Fintype.card G:ℝ)) ≤ e) :
    Expressed μ q
      (fun x => response (grouped (canonical A)) L (s x - cmean μ s) (D *ᵥ lift (y x)))
      (responseWidth p (Fintype.card U)) (2*e) (groupCap p q M P) (responseSlope p S) := by
  have hd : 1 ≤ p*(2*(Fintype.card U:ℝ))+1 := le_add_of_nonneg_left (by positivity)
  have hs' := one_le_mul_of_one_le_of_one_le
    ((by norm_num : (1:ℝ) ≤ 2).trans (slotFactor_ge p)) hS
  have hm := cslice_mean_op hp (fun x hx => (hs x hx).cap)
  have hu := (group_expr hs ha hl hD hp hS hy).mono le_rfl he' le_rfl
    (zero_le_one.trans hs') le_rfl
  have hv := expressed_mean_response hm hl hD hy hd (slotFactor p*S)
  have hM := hl.nn
  have hr := realFactor_ge p
  have hP : M*(P*2) ≤ M*(realFactor p*P*4) := by
    apply mul_le_mul_of_nonneg_left _ hM
    exact mul_le_mul (le_mul_of_one_le_left hp hr) (by norm_num) (by norm_num) (by positivity)
  have ht := (hv.mono le_rfl he hP (zero_le_one.trans hs') le_rfl).pad hs'
    (Nat.zero_le q)
  have hr' := padFactor_one q
  have he₀ := (Nat.cast_nonneg _).trans he
  apply ((hu.pad hs' hq).sub ht (by positivity) he₀ (by positivity) (by positivity)).congr
  intro x _
  exact response_left _ _ _ _ _

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.OneGroup
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
variable {X V U H Z G : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype H] [Fintype Z]
  [Fintype G] {p q : ℕ} {μ ν : Law X} {P S B M e t δ R N c ε : ℝ}
  {A : Coeff p U (H × G) Z} {L : Matrix V (RealSpace Z) ℝ}
  {s : X → Word U p × G → ℂ} {h : X → H → ℂ}

def LastSize (H G : Type) [Fintype H] [Fintype G] (t e : ℝ) : Prop :=
  ((Fintype.card G:ℝ) ≤ 1 ∧ 2*t ≤ e) ∨
  ((2*Fintype.card H:ℝ) ≤ e ∧ (2*Fintype.card H:ℝ) * (2*Fintype.card G) ≤ e)

lemma small_partner (hlast : LastSize H G t e)
    (ha : Op (canonical A) (P*S^p)) (hl : Op L M) (hh : CBdd μ h 1)
    (ht : 0 < t) (hd : 0 ≤ δ) (hr : M*((P*S^p)*4) ≤ R)
    (hp : PairError μ (fun x => encode (s x)) (RealSpace H) V t R δ) :
    ∃ (I : Type) (_ : Fintype I) (D : Matrix H I ℂ) (y : X → I → ℝ),
      (Fintype.card I:ℝ) ≤ e ∧ Fintype.card I*(2*(Fintype.card G:ℝ)) ≤ e ∧
      COp D 2 ∧ Bdd μ y 1 ∧ CBdd μ (fun x => D *ᵥ lift (y x)) 1 ∧
      μ.E (fun x => vnorm (response (grouped (canonical A)) L (s x - cmean μ s) (h x) -
        response (grouped (canonical A)) L (s x - cmean μ s) (D *ᵥ lift (y x)))) ≤ δ := by
  rcases hlast with ⟨hg,he⟩ | ⟨hg,he⟩
  · obtain ⟨I,fi,D,y,hi,hD,hy,hy',herr⟩ := project_response ha.grouped hl hh ht hr hp
    have ht' : (Fintype.card I:ℝ) * (2*Fintype.card G) ≤ t*(2*1) := by gcongr
    exact ⟨I,fi,D,y,by linarith only [hi,ht,he], by linarith only [ht',he],
      hD,hy,hy',herr⟩
  · have hcard : (Fintype.card (RealSpace H):ℝ) = 2*Fintype.card H := by
      simp [RealSpace,two_mul]
    refine ⟨RealSpace H,inferInstance,decode H,fun x => encode (h x),hcard.le.trans hg,
      by rwa [hcard],decode_op H,hh.encode,?_,?_⟩
    · simpa only [decode_encode] using hh
    · simpa only [decode_encode,sub_self,vnorm_zero,Law.E_const] using hd

lemma one_group (hlast : LastSize H G t e)
    (ha : Op (canonical A) (P*S^p)) (hl : Op L M) (hh : CBdd μ h 1)
    (ht : 0 < t) (hd : 0 ≤ δ) (hr : M*((P*S^p)*4) ≤ R)
    (hp : PairError μ (fun x => encode (s x)) (RealSpace H) V t R δ)
    (hs : ∀ x, 0 < μ x → AcceptedGroup A P S B (s x))
    (hP : 0 ≤ P) (hS : 1 ≤ S) (hB : 0 ≤ B) (hq : p+p ≤ q) :
    ∃ f : X → V → ℝ, Expressed μ q f (responseWidth p (Fintype.card U)) (2*e)
      (groupCap p q M P) (responseSlope p S) ∧ Bdd μ f (M*(B+B)) ∧
      μ.E (fun x => vnorm (response (grouped (canonical A)) L (s x - cmean μ s) (h x) -
        f x)) ≤ δ := by
  obtain ⟨I,fi,D,y,hi,hg,hD,hy,hy',herr⟩ := small_partner hlast ha hl hh ht hd hr hp
  exact ⟨_,group_expr_center hs ha hl hD hP hS hy hq hi hg,
    centered_response_bdd (fun x hx => (hs x hx).value) hB hl hy',herr⟩

lemma Allowance.Orthogonal.map {a : Allowance} {z : X → V → ℝ}
    (h : a.Orthogonal μ z c ε) {A : Mat V} (ha : Op A 1) :
    a.Orthogonal μ (fun x => A *ᵥ z x) c ε := by
  intro ν hn f hf
  have hh := h ν hn _ (a.contractive hf Aᵀ ha.transpose.small)
  simpa only [mv_dot Aᵀ,transpose_transpose] using hh

lemma Allowance.Orthogonal.approx {a : Allowance} {z f g : X → V → ℝ}
    {d e P S : ℝ} (h : a.Orthogonal μ z c ε) (hn : Shift μ ν c) (hz : Bdd ν z 1)
    (hf : Expressed ν a.q f d e P S)
    (hb : Bdd ν f R) (herr : ν.E (fun x => vnorm (g x-f x)) ≤ δ)
    (hR : 0 < N) (hRN : R ≤ N)
    (hd : d ≤ a.d) (he : e ≤ a.e) (hp : P ≤ N*a.P) (hs : 0 ≤ S) (hS : S ≤ a.S) :
    |ν.E (fun x => z x ⬝ᵥ g x)| ≤ N*ε+δ := by
  have hh := h.test hn (hf.mono hd he hp hs hS) (hb.mono hRN) hR
  have hl := pairing_error hz herr
  have ht := (abs_sub_abs_le_abs_sub _ _).trans hl
  linarith only [hh,ht]

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Last
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

variable {I X U : Type} [Fintype I] [DecidableEq I] [Fintype U] {T : I → Type}
  [∀ i, Fintype (T i)]

abbrev Rest (i : I) := {j : I // j ≠ i}

omit [Fintype I] in
def toLast (T : I → Type) (i : I) :
    (∀ j, T j) ≃ (∀ j : Rest i, T j.val) × T i :=
  (Equiv.piSplitAt i T).trans (Equiv.prodComm _ _)

omit [Fintype I] [∀ i, Fintype (T i)] in
lemma toLast_apply (i : I) (x : ∀ j, T j) :
    toLast T i x = (fun j : Rest i => x j.val,x i) := rfl

omit [∀ i, Fintype (T i)] in
def restProd {𝕜 : Type} [CommMonoid 𝕜] (i : I) (v : ∀ j, T j → 𝕜) :=
  product (fun j : Rest i => v j.val)

lemma split_prod {𝕜 : Type} [CommMonoid 𝕜] (i : I) (f : I → 𝕜) :
    (∏ j : Rest i, f j.val) * f i = ∏ j, f j := by
  rw [mul_comm,← Finset.prod_subtype (univ.erase i) (by simp) f]
  exact Finset.mul_prod_erase _ _ (mem_univ i)

omit [∀ i, Fintype (T i)] in
lemma split_product {𝕜 : Type} [CommMonoid 𝕜] (i : I) (v : ∀ j, T j → 𝕜) (x : ∀ j, T j) :
    restProd i v (fun j => x j.val) * v i (x i) = product v x :=
  split_prod i (fun j => v j (x j))

lemma product_last (i : I) (v : ∀ j, T j → ℝ) :
    push (toLast T i).symm *ᵥ prodVec (restProd i v) (v i) = product v := by
  funext x
  rw [push_apply]
  exact split_product i v x

lemma cproduct_last (i : I) (v : ∀ j, T j → ℂ) :
    opC (push (toLast T i).symm) (pair (restProd i v) (v i)) = product v := by
  funext x
  rw [opC_push]
  exact split_product i v x

omit [∀ i, Fintype (T i)] in
lemma restProd_congr {𝕜 : Type} [CommMonoid 𝕜] (i : I) {v w : ∀ j, T j → 𝕜}
    (h : ∀ j, j ≠ i → v j = w j) :
    restProd i v = restProd i w := by
  unfold restProd
  congr 1
  exact funext fun j => h j.val j.property

def powerOrder (I U : Type) [Fintype I] : Word U (Fintype.card I) ≃ (I → U) :=
  (Fintype.equivFin I).symm.arrowCongr (Equiv.refl U)

omit [DecidableEq I] in
lemma power_order_apply (v : U → ℝ) :
    push (powerOrder I U) *ᵥ power (Fintype.card I) v = product (fun _ : I => v) := by
  funext x
  rw [push_apply,power_apply]
  exact Equiv.prod_comp (Fintype.equivFin I).symm (fun i => v (x i))

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Reduced
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer
variable {X U H Z V I : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype Z]
  [Fintype V] [Fintype I] [DecidableEq I] {μ : Law X}
  {d e R N : ℝ} {m q : ℕ} {f : X → Z → ℝ}

def Reduced (μ : Law X) (f : X → Z → ℝ) (d : ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (A : Matrix Z U ℝ) (u : X → U → ℝ),
    (Fintype.card U:ℝ) ≤ d ∧ Op A 1 ∧ Bdd μ u 1 ∧ ∀ x, f x = A *ᵥ u x

lemma Reduced.mono (h : Reduced μ f d) (hd : d ≤ e) : Reduced μ f e := by
  obtain ⟨U,fi,A,u,hu,ha,hb,hf⟩ := h
  exact ⟨U,fi,A,u,hu.trans hd,ha,hb,hf⟩

lemma Reduced.bdd (h : Reduced μ f d) : Bdd μ f 1 := by
  obtain ⟨U,fi,A,u,_,ha,hb,hf⟩ := h
  exact fun x hx => (hf x).symm ▸ (hb.transform ha x hx)

lemma Reduced.projection {A : Matrix Z U ℝ} (h : Bdd μ f 1)
    (hd : (Fintype.card U:ℝ) ≤ d) (ha : Op A 1) :
    Reduced μ (fun x => (A*Aᵀ) *ᵥ f x) d :=
  ⟨U,inferInstance,A,_,hd,ha,h.transform ha.transpose,fun _ => (mulVec_mulVec _ _ _).symm⟩

lemma Reduced.constant {z : Z → ℝ} (μ : Law X) (hz : vnorm z ≤ 1) (hd : 1 ≤ d) :
    Reduced μ (fun _ => z) d := by
  let w : Unit → ℝ := fun _ => 1
  have hw : vnorm w ≤ 1 := by simp [w,vnorm,dotProduct]
  refine ⟨Unit,inferInstance,_,fun _ => w,by simpa using hd,
    (Op.outer hz hw).mono (by norm_num),fun _ _ => hw,fun _ => ?_⟩
  simp [outer_apply,w,dotProduct]

lemma reduced_product {f : I → X → Z → ℝ} (h : ∀ i, Reduced μ (f i) d)
    (hd : 0 ≤ d) (hn : 1 ≤ N) (hi : (Fintype.card I:ℝ) ≤ N) :
    ∃ (U : Type) (_ : Fintype U)
      (A : Matrix (I → Z) (Word U (Fintype.card I)) ℝ) (u : X → U → ℝ),
      (Fintype.card U:ℝ) ≤ N*d ∧ Op A (N^Fintype.card I) ∧ Bdd μ u 1 ∧
      ∀ x, A *ᵥ power (Fintype.card I) (u x) = product (fun i => f i x) := by
  unfold Reduced at h
  choose T fi B w hh using h
  let U := Σ i, T i
  let u := fun x => joinVec (fun _ => N⁻¹) (fun i => w i x)
  let A : I → Matrix Z U ℝ := fun i => B i * (N • pick T i)
  have hA (i : I) : Op (A i) N :=
    (hh i).2.1.on_left (((pick_op T i).scale (zero_le_one.trans hn)).mono (by rw [mul_one]))
  have hop := Op.product (a := fun _ => N) hA
  rw [prod_const,card_univ] at hop
  refine ⟨U,inferInstance,tensorMap A * push (powerOrder I U),u,
    sum_dim hd hi (fun i => (hh i).1),hop.on_right (Op.push (powerOrder I U).injective),
    fun x hx => joinVec_unit hn hi (fun i => (hh i).2.2.1 x hx),?_⟩
  intro x
  rw [← mulVec_mulVec,power_order_apply,tensorMap_apply]
  congr 1
  funext i
  simp only [A,u,← mulVec_mulVec,pick_join_scaled _ _ (zero_lt_one.trans_le hn)]
  exact ((hh i).2.2.2 x).symm

def productCap (m q : ℕ) (N R : ℝ) := padFactor q * (2^m*(R*N^m))

lemma expressed_product {f : I → X → Z → ℝ} {h : X → H → ℝ}
    {A : Matrix V ((I → Z) × H) ℝ}
    (hf : ∀ i, Reduced μ (f i) d) (hh : Reduced μ h e) (ha : Op A R)
    (hd : 0 ≤ d) (hn : 1 ≤ N) (hi : (Fintype.card I:ℝ) ≤ N)
    (hI : Fintype.card I ≤ m) (hq : m ≤ q) :
    Expressed μ q (fun x => A *ᵥ prodVec (product (fun i => f i x)) (h x))
      (N*d+1) e (productCap m q N R) 2 := by
  obtain ⟨U,fu,B,u,hu,hb,hu',he⟩ := reduced_product hf hd hn hi
  obtain ⟨T,ft,C,v,hT,hc,hv,hg⟩ := hh
  have hbc := hb.kron hc
  rw [mul_one] at hbc
  have hop := ha.comp hbc
  have hR := ha.nn
  have ht : Expressed μ (Fintype.card I)
      (fun x => A *ᵥ prodVec (product (fun i => f i x)) (h x))
      (N*d) e (2^m*(R*N^m)) 1 := by
    refine ⟨U,T,fu,ft,A*(B ⊗ₖ C),u,v,hu,hT,hu',hv,fun x hx => ?_⟩
    refine ⟨(hop.caps (hu' x hx) le_rfl).mono ?_ zero_le_one le_rfl,?_⟩
    · gcongr; norm_num
    · rw [atPower,slice_apply,← mulVec_mulVec,kron_prodVec,he,← hg]
  simpa only [productCap,one_mul] using ht.pad le_rfl (hI.trans hq)

lemma expressed_one_large {f : I → X → Z → ℝ} {A : Matrix V (I → Z) ℝ} (j : I)
    (hf : ∀ i, i ≠ j → Reduced μ (f i) d) (hh : Reduced μ (f j) e) (ha : Op A R)
    (hd : 0 ≤ d) (hn : 1 ≤ N) (hi : (Fintype.card I:ℝ) ≤ N)
    (hI : Fintype.card I ≤ m) (hq : m ≤ q) :
    Expressed μ q (fun x => A *ᵥ product (fun i => f i x))
      (N*d+1) e (productCap m q N R) 2 := by
  let T := fun _ : I => Z
  have hcard : Fintype.card (Rest j) ≤ Fintype.card I := Fintype.card_subtype_le _
  have ht := expressed_product (f := fun i : Rest j => f i.val)
    (fun i => hf i.val i.property) hh (ha.on_right (Op.push (toLast T j).symm.injective))
    hd hn ((Nat.cast_le.mpr hcard).trans hi) (hcard.trans hI) hq
  refine ht.congr fun x _ => ?_
  rw [← mulVec_mulVec,← product_last j (fun i => f i x)]
  rfl

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.TwoBound
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleCuts
variable {X Z V I : Type} [Fintype X] [Fintype Z] [Fintype V]
  [Fintype I] [DecidableEq I] {μ : Law X} {K C D r R A δ ε σ : ℝ} {L : ℕ}

omit [Fintype Z] in
lemma product_add {𝕜 : Type} [CommSemiring 𝕜] (u v : I → Z → 𝕜) :
    product (fun i => u i + v i) =
      ∑ s : Finset I, product (fun i => if i ∈ s then u i else v i) := by
  funext x
  simp only [product, Pi.add_apply,Finset.sum_apply]
  rw [Finset.prod_add (fun i => u i (x i)) (fun i => v i (x i)),powerset_univ]
  refine sum_congr rfl fun s _ => ?_
  conv_rhs => rw [← prod_sdiff (subset_univ s), mul_comm]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [ite_eq_left hi]
  · exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_sdiff.mp hi).2]

lemma unit_spread {u : X → Z → ℝ} (hu : Bdd μ u 1) : Spread μ u 1 := by
  simpa only [one_pow] using hu.spread

lemma Spread.contract {u : X → Z → ℝ} {A : Matrix V Z ℝ} (h : Spread μ u σ)
    (hs : 0 ≤ σ) (ha : Op A 1) : Spread μ (fun x => A *ᵥ u x) σ := by
  simpa only [one_pow,mul_one] using h.map hs ha

def TwoBound (μ : Law X) (I Z V : Type) [Fintype I] [DecidableEq I] [Fintype Z] [Fintype V]
    (K r A R δ : ℝ) : Prop :=
  ∀ (f : I → X → Z → ℝ), (∀ i, Bdd μ (f i) 1) → (∀ i, Scalar μ K r (f i)) →
    ∀ (i j : I) (a b : ℝ), i ≠ j → 0 ≤ a → 0 ≤ b → a*b ≤ A →
    Spread μ (f i) a → Spread μ (f j) b →
    ∀ B : Matrix V (I → Z) ℝ, Op B R →
      μ.E (fun x => vnorm (B *ᵥ product (fun i => f i x))) ≤ δ

lemma two_bound (hm : Multi C L) (hK : 2 ≤ K) (hD : 1 ≤ D) (hr : 0 < r)
    (hr' : r ≤ 1) (he : 0 < ε) (he' : ε ≤ 1)
    (hlarge : (2+D+Fintype.card I+1/r+log (2/ε))^L ≤ log K)
    (hZ : (Fintype.card (I → Z):ℝ) ≤ K^D) (hd : 0 ≤ δ)
    (hsmall : (2*(multiplier C D r)^(2*Fintype.card I)*A*Fintype.card V+2*ε^2)*R^2 ≤ δ^2) :
    TwoBound μ I Z V K r A R δ := by
  intro f hf hs i j a b hne ha hb hab hi hj B hB
  let g := fun k => (if k=i then a else 1)*(if k=j then b else 1)
  have hn (k : I) : 0 ≤ g k := by unfold g; split_ifs <;> positivity
  have hg (k : I) : Spread μ (f k) (g k) := by
    by_cases hx : k=i
    · subst k
      simpa only [g,ite_true,ite_eq_right hne,mul_one] using hi
    by_cases hy : k=j
    · subst k
      simpa only [g,ite_true,ite_eq_right hx,one_mul] using hj
    simpa only [g,ite_eq_right hx,ite_eq_right hy,one_mul] using unit_spread (hf k)
  have hp : ∏ k, g k = a*b := by
    unfold g
    rw [prod_mul_distrib,Fintype.prod_ite_eq' i (fun _ => a),Fintype.prod_ite_eq' j (fun _ => b)]
  have hh := product_image (U := fun _ : I => Z) (u := fun x k => f k x) (a := g)
    hm hK hD hr hr' he he' hlarge hZ (fun x hx k => hf k x hx) hs hn hg hB
  rw [hp] at hh
  apply E_root hd
  refine hh.trans (le_trans ?_ hsmall)
  have : 0 ≤ multiplier C D r := (exp_pos _).le
  gcongr

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.PartialWord
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer
variable {X Z V I : Type} [Fintype X] [Fintype Z] [Fintype V]
  [Fintype I] [DecidableEq I] {μ : Law X} {K r t d : ℝ}

def word {𝕜 : Type} [CommMonoid 𝕜] (f : I → X → Z → 𝕜) (x : X) : (I → Z) → 𝕜 :=
  product (fun i => f i x)

omit [Fintype Z] [Fintype X] in
lemma word_update {𝕜 : Type} [CommMonoid 𝕜] (f : I → X → Z → 𝕜) (i : I)
    (g : X → Z → 𝕜) (x : X) (z : I → Z) :
    word (Function.update f i g) x z =
      (∏ j : Rest i, f j.val x (z j.val)) * g x (z i) := by
  rw [word, product, ← split_prod i]
  simp only [Function.update_self]
  congr 1
  exact Fintype.prod_congr _ _ fun j => by rw [Function.update_of_ne j.property]

omit [Fintype Z] [Fintype X] in
lemma word_here {𝕜 : Type} [CommMonoid 𝕜] (f : I → X → Z → 𝕜) (i : I)
    (x : X) (z : I → Z) :
    word f x z = (∏ j : Rest i, f j.val x (z j.val)) * f i x (z i) :=
  (split_prod i (fun k => f k x (z k))).symm

omit [Fintype Z] [Fintype X] in
lemma word_sub {𝕜 : Type} [CommRing 𝕜] (f : I → X → Z → 𝕜) (i : I)
    (g : X → Z → 𝕜) (x : X) :
    word f x - word (Function.update f i g) x =
      word (Function.update f i (f i - g)) x := by
  funext z
  rw [Pi.sub_apply,word_here f i,word_update,word_update]
  simp only [Pi.sub_apply,mul_sub]

omit [Fintype Z] [Fintype X] in
lemma word_add {𝕜 : Type} [CommSemiring 𝕜] (f : I → X → Z → 𝕜) (i : I)
    (g h : X → Z → 𝕜) (x : X) :
    word (Function.update f i (g+h)) x =
      word (Function.update f i g) x + word (Function.update f i h) x := by
  funext z
  simp only [word_update,Pi.add_apply,mul_add]

omit [Fintype Z] [Fintype X] in
lemma word_scale {𝕜 : Type} [CommSemiring 𝕜] (f : I → X → Z → 𝕜) (i : I)
    (g : X → Z → 𝕜) (a : 𝕜) (x : X) :
    word (Function.update f i (a • g)) x = a • word (Function.update f i g) x := by
  funext z
  simp only [word_update,Pi.smul_apply,smul_eq_mul,mul_left_comm a]

structure Tested (μ : Law X) (K r : ℝ) (f : X → Z → ℝ) : Prop where
  bdd : Bdd μ f 1
  scalar : Scalar μ K r f

def Inherits (μ : Law X) (f g : X → Z → ℝ) : Prop :=
  ∀ σ : ℝ, 0 ≤ σ → Spread μ f σ → Spread μ g σ

lemma Tested.split {f : X → Z → ℝ} (h : Tested μ K r f) (hd : 0 < d) :
    ∃ g : X → Z → ℝ, Reduced μ g d ∧ Tested μ K r g ∧ Tested μ K r (f-g) ∧
      Spread μ (f-g) d⁻¹ ∧ Inherits μ f g ∧ Inherits μ f (f-g) := by
  obtain ⟨J,fj,A,hj,ha,hb,hs⟩ := spectral_split μ f h.bdd hd
  have hp := ha.on_left ha.transpose
  let g := fun x => (A*Aᵀ) *ᵥ f x
  have he : f-g = fun x => (1 - A*Aᵀ) *ᵥ f x := by
    funext x
    rw [sub_mulVec,one_mulVec]
    rfl
  refine ⟨g,Reduced.projection h.bdd hj ha,
    ⟨h.bdd.transform hp,hp.scalar h.scalar⟩,?_,?_,fun _ hσ h' => h'.contract hσ hp,?_⟩
  · rw [he]
    exact ⟨h.bdd.transform hb,hb.scalar h.scalar⟩
  · rwa [he]
  · rw [he]
    exact fun _ hσ h' => h'.contract hσ hb

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Near
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer
variable {X I Z V : Type} [Fintype X] [Fintype I] [DecidableEq I] [Fintype Z] [Fintype V]
  {μ ν : Law X} {R N δ ε t d c r K σ D : ℝ} {a : Allowance}
  {z g : X → V → ℝ} {f : I → X → Z → ℝ} {B : Matrix V (I → Z) ℝ}

def Allowance.Near (a : Allowance) (μ : Law X) (g : X → V → ℝ) (N δ : ℝ) : Prop :=
  ∃ f, Expressed μ a.q f a.d a.e (N*a.P) a.S ∧ Bdd μ f N ∧
    μ.E (fun x => vnorm (g x - f x)) ≤ δ

lemma Allowance.Near.of_small (h : μ.E (fun x => vnorm (g x)) ≤ δ)
    (hn : 0 ≤ N) : a.Near μ g N δ := by
  refine ⟨0, Expressed.zero _ _ _ (zero_le_one.trans a.hd) (zero_le_one.trans a.he)
    (mul_nonneg hn (zero_le_one.trans a.hP)) (zero_le_one.trans a.hS),?_,?_⟩
  · exact fun x _ => by simpa using hn
  · simpa only [Pi.zero_apply,sub_zero] using h

lemma Allowance.Orthogonal.near (h : a.Orthogonal μ z c ε) (hn : Shift μ ν c)
    (hz : Bdd ν z 1) (hN : 0 < N) (hg : a.Near ν g N δ) :
    |ν.E (fun x => z x ⬝ᵥ g x)| ≤ N*ε+δ := by
  obtain ⟨f,hf,hb,he⟩ := hg
  exact h.approx hn hz hf hb he hN le_rfl le_rfl le_rfl le_rfl (zero_le_one.trans a.hS) le_rfl

lemma word_bdd (hf : ∀ i, Bdd μ (f i) 1) : Bdd μ (word f) 1 :=
  fun x hx => product_unit (fun i => hf i x hx)

lemma word_apply_bdd (hf : ∀ i, Bdd μ (f i) 1) (hb : Op B R) :
    Bdd μ (fun x => B *ᵥ word f x) R := by
  intro x hx
  simpa only [mul_one] using hb.eval (word_bdd hf x hx)

omit [Fintype I] in
lemma test_update (hf : ∀ i, Tested μ K r (f i)) (i : I) {g : X → Z → ℝ}
    (hg : Tested μ K r g) (j : I) :
    Tested μ K r (Function.update f i g j) := by
  by_cases he : j=i
  · rw [he,Function.update_self]; exact hg
  · rw [Function.update_of_ne he]; exact hf _

structure ManyPlan (a : Allowance) (m : ℕ) (d t R N : ℝ) : Prop where
  low : m*d+1 ≤ a.d
  high : t ≤ a.e
  degree : m ≤ a.q
  cap : productCap m a.q m R ≤ N*a.P
  slope : 2 ≤ a.S
  hd : 0 < d
  ht : 0 < t
  hm : 1 ≤ m
  hR : R ≤ N

lemma word_near {m : ℕ} (hplan : ManyPlan a m d t R N)
    (hI : Fintype.card I ≤ m)
    (htwo : TwoBound μ I Z V K r D R δ)
    (hs : 0 ≤ σ) (hprod : t⁻¹*σ ≤ D)
    (hf : ∀ i, Tested μ K r (f i)) (i j : I) (hne : i ≠ j)
    (hj : Spread μ (f j) σ) (hred : ∀ k, k ≠ i → Reduced μ (f k) d)
    (hb : Op B R) : a.Near μ (fun x => B *ᵥ word f x) N δ := by
  obtain ⟨y,hy,ht,hz,hv,_,_⟩ := (hf i).split hplan.ht
  let v := Function.update f i y
  let w := Function.update f i (f i - y)
  have hv' : ∀ k, Tested μ K r (v k) := test_update hf i ht
  have hw' : ∀ k, Tested μ K r (w k) := test_update hf i hz
  have hiw : Spread μ (w i) t⁻¹ := by simpa only [w,Function.update_self] using hv
  have hjw : Spread μ (w j) σ := by simpa only [w,Function.update_of_ne hne.symm] using hj
  have hsmall := htwo w (fun k => (hw' k).bdd) (fun k => (hw' k).scalar)
    i j _ _ hne (inv_nonneg.mpr hplan.ht.le) hs hprod hiw hjw B hb
  have hv0 (k : I) (hk : k ≠ i) : Reduced μ (v k) d := by
    rw [show v k = f k from Function.update_of_ne hk _ _]
    exact hred k hk
  have hv1 : Reduced μ (v i) t := by simpa only [v,Function.update_self] using hy
  have he := expressed_one_large i hv0 hv1 hb hplan.hd.le
    (by exact_mod_cast hplan.hm : (1:ℝ) ≤ m) (by exact_mod_cast hI) hI hplan.degree
  refine ⟨fun x => B *ᵥ word v x,
    he.mono hplan.low hplan.high hplan.cap (by norm_num) hplan.slope,
    (word_apply_bdd (fun k => (hv' k).bdd) hb).mono hplan.hR,?_⟩
  simp only [← Matrix.mulVec_sub,v,word_sub]
  exact hsmall

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Many
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer
variable {X I Z V : Type} [Fintype X] [Fintype I] [DecidableEq I] [Fintype Z] [Fintype V]
  {μ ν : Law X} {R N δ ε t d c r K σ D : ℝ} {a : Allowance} {m : ℕ}
  {z : X → V → ℝ} {f : I → X → Z → ℝ} {B : Matrix V (I → Z) ℝ}

omit [Fintype I] [DecidableEq I] in
lemma subset_single_or_pair (i₀ : I) (s : Finset I) :
    (∃ i, ∀ j, j ≠ i → j ∉ s) ∨ ∃ i ∈ s, ∃ j ∈ s, i ≠ j := by
  by_cases hs : s.Nonempty
  · obtain ⟨i,hi⟩ := hs
    by_cases ht : ∃ j ∈ s, i ≠ j
    · exact Or.inr ⟨i,hi,ht⟩
    · exact Or.inl ⟨i,fun j hj hk => ht ⟨j,hk,hj.symm⟩⟩
  exact Or.inl ⟨i₀,fun j _ hj => hs ⟨j,hj⟩⟩

def TwoSpread (μ : Law X) (f : I → X → Z → ℝ) (σ : ℝ) : Prop :=
  ∃ i j, i ≠ j ∧ Spread μ (f i) σ ∧ Spread μ (f j) σ

omit [Fintype I] [DecidableEq I] in
lemma TwoSpread.other (h : TwoSpread μ f σ) (i : I) :
    ∃ j, i ≠ j ∧ Spread μ (f j) σ := by
  obtain ⟨a,b,hab,ha,hb⟩ := h
  by_cases ht : i=a
  · exact ⟨b,ht.symm ▸ hab,hb⟩
  exact ⟨a,ht,ha⟩

lemma many_near (hplan : ManyPlan a m d t R N)
    (hI : Fintype.card I ≤ m) (htwo : TwoBound μ I Z V K r D R δ)
    (hs : 0 ≤ σ) (hprod : t⁻¹*σ ≤ D) (hprod' : d⁻¹*d⁻¹ ≤ D)
    (hf : ∀ i, Tested μ K r (f i)) (hsp : TwoSpread μ f σ) (hb : Op B R) :
    ∃ g : Finset I → X → V → ℝ,
      (∀ s, a.Near μ (g s) N δ) ∧ ∀ x, B *ᵥ word f x = ∑ s, g s x := by
  choose y hy ht hz hv hi _hj using fun i => (hf i).split hplan.hd
  let k := fun s : Finset I => fun i => if i ∈ s then f i-y i else y i
  refine ⟨fun s x => B *ᵥ word (k s) x,?_,?_⟩
  · intro s
    have hk (i : I) : Tested μ K r (k s i) := by
      unfold k
      split
      · exact hz i
      · exact ht i
    have hm (i : I) (his : i ∈ s) : Spread μ (k s i) d⁻¹ := by
      rw [show k s i = f i-y i from ite_eq_left his]
      exact hv i
    have other := hsp.other
    obtain ⟨i₀,_⟩ := hsp
    rcases subset_single_or_pair i₀ s with ⟨i,hi'⟩ | ⟨i,hit,j,hjt,hne⟩
    · obtain ⟨j,hne,hj'⟩ := other i
      have hv' : Spread μ (k s j) σ := by
        rw [show k s j = y j from ite_eq_right (hi' j hne.symm)]
        exact hi j σ hs hj'
      apply word_near hplan hI htwo hs hprod hk i j hne hv' _ hb
      intro l hl
      rw [show k s l = y l from ite_eq_right (hi' l hl)]
      exact hy l
    · have hd := inv_nonneg.mpr hplan.hd.le
      have hh := htwo (k s) (fun i => (hk i).bdd) (fun i => (hk i).scalar)
        i j _ _ hne hd hd hprod' (hm i hit) (hm j hjt) B hb
      exact Allowance.Near.of_small hh (hb.nn.trans hplan.hR)
  intro x
  have hh := product_add (fun i => f i x-y i x) (fun i => y i x)
  simp only [sub_add_cancel] at hh
  rw [word,hh,Matrix.mulVec_sum]
  refine sum_congr rfl fun s _ => ?_
  congr 2
  funext i
  simp only [k,ite_apply, Pi.sub_apply]

theorem many_bound (hplan : ManyPlan a m d t R N)
    (hI : Fintype.card I ≤ m) (htwo : TwoBound ν I Z V K r D R δ)
    (hs : 0 ≤ σ) (hprod : t⁻¹*σ ≤ D) (hprod' : d⁻¹*d⁻¹ ≤ D)
    (hf : ∀ i, Tested ν K r (f i)) (hsp : TwoSpread ν f σ) (hb : Op B R)
    (ho : a.Orthogonal μ z c ε) (hn : Shift μ ν c) (hz : Bdd ν z 1) (hN : 0 < N) :
    |ν.E (fun x => z x ⬝ᵥ (B *ᵥ word f x))| ≤ 2^Fintype.card I * (N*ε+δ) := by
  obtain ⟨g,hg,he⟩ := many_near hplan hI htwo hs hprod hprod' hf hsp hb
  simp only [he,dotProduct_sum,Law.E_sum_finset]
  apply (abs_sum_le_sum_abs _ _).trans
  have hh := sum_le_sum (s := univ) (fun s _ => ho.near hn hz hN (hg s))
  simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat]
    using hh

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Freeze
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
variable {X U H Z I : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype Z]
  [Fintype I] [DecidableEq I] {T : I → Type} [∀ i, Fintype (T i)]
  {μ : Law X} {a b R : ℝ} {u : X → U → ℂ} {v : X → H → ℂ}

def CSpread (μ : Law X) (u : X → U → ℂ) (a : ℝ) :=
  Spread μ (fun x => encode (u x) - mean μ (fun x => encode (u x))) (a^2)

lemma bilinear_mean {A : Matrix Z (U × H) ℝ} (ha : Op A R)
    (h : CSpread μ u a) (hv : CBdd μ v b) (ha' : 0 ≤ a) (hb : 0 ≤ b) :
    cnorm (cmean μ (fun x => cslice A (u x) *ᵥ v x) -
      cslice A (cmean μ u) *ᵥ cmean μ v) ≤ (R*4)*(a*b) := by
  have ht := ha.bilinear.eval (Spread.mean_product h ha' hv.encode hb)
  rw [← centered_product,Matrix.mulVec_sub,← mean_matrix] at ht
  simp only [bilinear_apply,← encode_cmean] at ht
  rw [← encode_norm,encode_sub]
  exact ht

omit [Fintype U] in
lemma cmean_const (μ : Law X) (z : U → ℂ) : cmean μ (fun _ => z) = z := by
  funext i
  rw [cmean,← Finset.sum_mul,← Complex.ofReal_sum,μ.total,Complex.ofReal_one,one_mul]

lemma cnorm_triangle (u v w : U → ℂ) :
    cnorm (u-w) ≤ cnorm (u-v)+cnorm (v-w) := by
  simpa only [← encode_norm,encode_sub] using vnorm_triangle (encode u) (encode v) (encode w)

lemma cproduct_bound {v : ∀ i, T i → ℂ} (hv : ∀ i, cnorm (v i) ≤ b) :
    cnorm (product v) ≤ b^Fintype.card I := by
  rw [cproduct_norm]
  simpa only [prod_const,card_univ] using prod_le_prod₀
    (s := univ) (f := fun i => cnorm (v i)) (g := fun _ => b)
    (fun _ _ => cnorm_nn _) (fun i _ => hv i)

lemma cproduct_unit {v : ∀ i, T i → ℂ} (hv : ∀ i, cnorm (v i) ≤ 1) :
    cnorm (product v) ≤ 1 := (cproduct_bound hv).trans (by rw [one_pow])

lemma cproduct_first (i : I) (v : ∀ j, T j → ℂ) :
    cslice (push (Equiv.piSplitAt i T).symm) (v i) *ᵥ restProd i v = product v := by
  funext x
  rw [cslice_apply,opC_push]
  change v i (x i) * restProd i v (fun j : Rest i => x j.val) = _
  rw [mul_comm,split_product]

lemma freeze_slot (f g : X → ∀ i, T i → ℂ) (i : I)
    (he : ∀ x j, j ≠ i → f x j = g x j)
    (hm : ∀ x, g x i = cmean μ (fun x => f x i))
    (hu : ∀ x, 0 < μ x → ∀ i, cnorm (f x i) ≤ 1)
    (hs : CSpread μ (fun x => f x i) a) (ha : 0 ≤ a) :
    cnorm (cmean μ (fun x => product (f x)) - cmean μ (fun x => product (g x))) ≤ 4*a := by
  let A := push (Equiv.piSplitAt i T).symm
  let w := fun x => restProd i (f x)
  have hw : CBdd μ w 1 := fun x hx => cproduct_unit (fun j => hu x hx j.val)
  have h := bilinear_mean (Op.push (Equiv.piSplitAt i T).symm.injective) hs hw ha zero_le_one
  have h1 (x : X) : cslice A (f x i) *ᵥ w x = product (f x) := cproduct_first i _
  have h2 (x : X) : cslice A (cmean μ (fun x => f x i)) *ᵥ w x = product (g x) := by
    rw [← hm x,← cproduct_first i (g x)]
    unfold w
    rw [restProd_congr i (he x)]
  rw [cmean_map] at h
  unfold A at h1 h2
  simpa only [h1,h2,mul_one,one_mul] using h

lemma cmean_product {f : X → ∀ i, T i → ℂ}
    (hf : ∀ x, 0 < μ x → ∀ i, cnorm (f x i) ≤ 1)
    (hs : ∀ i, CSpread μ (fun x => f x i) a) (ha : 0 ≤ a) :
    cnorm (cmean μ (fun x => product (f x)) -
      product (fun i => cmean μ (fun x => f x i))) ≤ Fintype.card I*(4*a) := by
  let w := fun i => cmean μ (fun x => f x i)
  let g := fun s : Finset I => fun x i => if i ∈ s then f x i else w i
  have hw (i : I) : cnorm (w i) ≤ 1 :=
    CBdd.mean (f := fun x => f x i) (fun x hx => hf x hx i)
  have h (s : Finset I) :
      cnorm (cmean μ (fun x => product (g s x)) - product w) ≤ s.card*(4*a) := by
    induction s using Finset.induction_on with
    | empty => simp [g,cmean_const,cnorm_zero]
    | @insert i s hi ih =>
      refine (cnorm_triangle _ (cmean μ (fun x => product (g s x))) _).trans ?_
      have hh : cnorm (cmean μ (fun x => product (g (insert i s) x)) -
          cmean μ (fun x => product (g s x))) ≤ 4*a := by
        refine freeze_slot _ _ i ?_ ?_ ?_ ?_ ha
        · intro x j hj
          simp [g,hj]
        · intro x
          simp [g,hi,w]
        · intro x hx j
          unfold g
          split
          · exact hf x hx j
          · exact hw j
        · simpa only [g,mem_insert_self,ite_true] using hs i
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      exact add_le_add ih hh
  simpa only [g,mem_univ,ite_true,card_univ] using h univ

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Pin
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

variable {I U H V Z : Type} [Fintype I] [DecidableEq I] [Fintype U] [Fintype H]
  [Fintype V] [Fintype Z] {T : I → Type} [∀ i, Fintype (T i)] {R δ : ℝ}

def cfixLeft (u : U → ℂ) (H : Type) : Matrix (U × H) H ℂ :=
  Matrix.of fun i j => if i.2=j then u i.1 else 0

omit [Fintype U] in
lemma cfixLeft_apply (u : U → ℂ) (v : H → ℂ) :
    cfixLeft u H *ᵥ v = pair u v := by
  funext i
  simp [cfixLeft,pair,mulVec_apply,dotProduct]

lemma cfixLeft_op (u : U → ℂ) (H : Type) [Fintype H] :
    COp (cfixLeft u H) (cnorm u) :=
  ⟨cnorm_nn _,fun v => by rw [cfixLeft_apply,cnorm_pair]⟩

def pin (v : ∀ i, T i → ℂ) (i : I) : Matrix (∀ i, T i) (T i) ℂ :=
  (push (toLast T i).symm).map Complex.ofReal * cfixLeft (restProd i v) (T i)

lemma pin_apply (v : ∀ i, T i → ℂ) (i : I) :
    pin v i *ᵥ v i = product v := by
  rw [pin,← mulVec_mulVec,cfixLeft_apply]
  exact cproduct_last _ _

lemma pin_of_eq (i : I) {v w : ∀ i, T i → ℂ} (h : ∀ j, j ≠ i → v j = w j) :
    pin v i *ᵥ w i = product w := by
  rw [pin,restProd_congr i h]
  exact pin_apply w i

lemma pin_op {v : ∀ i, T i → ℂ} (hv : ∀ i, cnorm (v i) ≤ R)
    (hr : 1 ≤ R) (i : I) : COp (pin v i) (R^Fintype.card I) := by
  apply COp.mono ((Op.push (toLast T i).symm.injective).lift.comp
    (cfixLeft_op (restProd i v) (T i)))
  rw [one_mul]
  have h : cnorm (restProd i v) ≤ R^Fintype.card (Rest i) :=
    cproduct_bound fun j => hv j.val
  exact h.trans (pow_le_pow_right₀ hr (Fintype.card_subtype_le _))

lemma product_gap {v w : ∀ i, T i → ℂ} (hv : ∀ i, cnorm (v i) ≤ R)
    (hw : ∀ i, cnorm (w i) ≤ R) (hd : ∀ i, cnorm (v i-w i) ≤ δ) (hr : 1 ≤ R) :
    cnorm (product v-product w) ≤ Fintype.card I*(R^Fintype.card I*δ) := by
  let f := fun s : Finset I => fun i => if i ∈ s then v i else w i
  have h (s : Finset I) :
      cnorm (product (f s) - product w) ≤ s.card*(R^Fintype.card I*δ) := by
    induction s using Finset.induction_on with
    | empty => simp [f,cnorm_zero]
    | @insert i s hi ih =>
      have h1 : pin (f s) i *ᵥ v i = product (f (insert i s)) := by
        have he (j : I) (hj : j ≠ i) : f s j = f (insert i s) j := by simp [f,hj]
        simpa only [f,mem_insert_self,ite_true] using pin_of_eq i he
      have h2 : pin (f s) i *ᵥ w i = product (f s) := by
        simpa only [f,ite_eq_right hi] using pin_apply (f s) i
      have hb (j : I) : cnorm (f s j) ≤ R := by
        unfold f
        split
        · exact hv _
        · exact hw _
      have ht := (pin_op hb hr i).eval (hd i)
      rw [Matrix.mulVec_sub,h1,h2] at ht
      refine (cnorm_triangle _ (product (f s)) _).trans ?_
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      exact add_le_add ih ht
  simpa only [f,mem_univ,ite_true,card_univ] using h univ

def tensorEncode (I Z : Type) [Fintype I] [Fintype Z] :
    Matrix (RealSpace (I → Z)) (I → RealSpace Z) ℝ :=
  blockReal (ctensor (fun _ : I => decode Z))

omit [Fintype Z] [DecidableEq I] in
lemma lift_product (v : I → Z → ℝ) :
    lift (product v) = product (fun i => lift (v i)) := by
  funext x
  simp [lift,product,Complex.ofReal_prod]

lemma tensorEncode_apply (v : I → Z → ℂ) :
    tensorEncode I Z *ᵥ product (fun i => encode (v i)) = encode (product v) := by
  unfold tensorEncode
  rw [blockReal_apply,lift_product,ctensor_apply]
  simp only [decode_encode]

lemma tensorEncode_op (I Z : Type) [Fintype I] [DecidableEq I] [Fintype Z] :
    Op (tensorEncode I Z) (4^Fintype.card I) := by
  have h := COp.product (a := fun _ : I => 2) (fun _ => decode_op Z)
  apply h.real.mono
  rw [prod_const,card_univ,← mul_pow]
  norm_num

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Remainder
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

variable {I Z V X : Type} [Fintype I] [DecidableEq I] [Fintype Z] [Fintype V] [Fintype X]

def higher (I : Type) [Fintype I] [DecidableEq I] : Finset (Finset I) :=
  univ.filter fun s => 2 ≤ s.card

lemma sum_split_sets {M : Type} [AddCommMonoid M] (f : Finset I → M) :
    (∑ s : Finset I, f s) = f ∅ + (∑ i, f {i}) + ∑ s ∈ higher I, f s := by
  let A := (univ : Finset (Finset I)).filter (fun s => ¬2 ≤ s.card)
  have hA : A = insert ∅ (univ.image fun i => ({i} : Finset I)) := by
    ext s
    simp only [A,mem_filter,mem_univ,true_and,mem_insert,mem_image]
    conv => rhs; rhs; enter [1,a]; rw [eq_comm]
    rw [← card_eq_one,← card_eq_zero]
    omega
  have hu : (∑ s ∈ higher I, f s) + ∑ s ∈ A, f s = ∑ s, f s :=
    sum_filter_add_sum_filter_not _ _ _
  rw [← hu,hA,sum_insert,sum_image singleton_injective.injOn,add_comm]
  simp

def centeredPart (m x : I → Z → ℂ) (s : Finset I) :=
  product (fun i => if i ∈ s then x i - m i else m i)

omit [Fintype Z] in
lemma centeredPart_empty (m x : I → Z → ℂ) :
    centeredPart m x ∅ = product m := by simp [centeredPart]

lemma centeredPart_singleton (m x : I → Z → ℂ) (i : I) :
    centeredPart m x {i} = pin m i *ᵥ (x i - m i) := by
  let w := fun j => if j ∈ ({i} : Finset I) then x j-m j else m j
  have h (j : I) (hj : j ≠ i) : m j = w j := by simp [w,hj]
  have he := pin_of_eq i h
  rw [show w i = x i-m i by simp [w]] at he
  exact he.symm

omit [Fintype Z] in
lemma centeredPart_sum (m x : I → Z → ℂ) :
    product x = ∑ s : Finset I, centeredPart m x s := by
  simpa only [centeredPart,sub_add_cancel] using product_add (fun i => x i - m i) m

def remainder (m x y : I → Z → ℂ) : (I → Z) → ℂ :=
  product x - ∑ i, pin m i *ᵥ y i

theorem remainder_eq (m x y : I → Z → ℂ) :
    remainder m x y =
      (product m - ∑ _i : I, product m) +
      ∑ i, pin m i *ᵥ (x i-y i) +
      ∑ s ∈ higher I, centeredPart m x s := by
  rw [remainder,centeredPart_sum m x,sum_split_sets]
  simp only [centeredPart_empty,centeredPart_singleton,Matrix.mulVec_sub,
    pin_apply,sum_sub_distrib]
  abel

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Recenter
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
variable {I Z V X : Type} [Fintype I] [DecidableEq I] [Fintype Z] [Fintype V] [Fintype X]
  {f : I → X → Z → ℂ} {μ ν : Law X} {ε c K r B σ R N d t D δ M : ℝ} {m : ℕ}

lemma scalar_constant (μ : Law X) (K r : ℝ) (z : Z → ℝ) :
    Scalar μ K r (fun _ => z) := by
  intro A _ t ht
  simp only [Law.E_const,sub_self,abs_zero,Law.prob,not_lt.mpr ht.le,ite_false,sum_const_zero]
  positivity

omit [Fintype Z] in
lemma mean_smul_real (μ : Law X) (f : X → Z → ℝ) (a : ℝ) :
    mean μ (fun x => a • f x) = a • mean μ f := by
  simp only [mean,smul_sum,smul_comm a]

def scaled (B : ℝ) (u : X → Z → ℂ) (x : X) := B⁻¹ • encode (u x)

lemma CBdd.scaled {u : X → Z → ℂ} (h : CBdd μ u B) (hB : 0 < B) :
    Bdd μ (ScaleModel.scaled B u) 1 := by
  have hh := h.encode.smul B⁻¹
  rw [abs_of_pos (by positivity : 0 < B⁻¹),inv_mul_cancel₀ hB.ne'] at hh
  exact hh

def mixFields (μ : Law X) (B : ℝ) (f : I → X → Z → ℂ) (s : Finset I) (i : I) :=
  if i ∈ s then centered μ (scaled B (f i)) else
    fun _ => (1/4:ℝ) • mean μ (scaled B (f i))

structure Recenter (μ : Law X) (K r σ : ℝ) (f : X → Z → ℝ) : Prop where
  bdd : Bdd μ f 1
  pad : Scalar μ K r (fun x => padVec (f x))
  spread : Spread μ (fun x => f x - mean μ f) σ

omit [Fintype I] in
lemma mixFields_tested (h : ∀ i, Recenter μ K r σ (scaled B (f i))) (s : Finset I) (i : I) :
    Tested μ K r (mixFields μ B f s i) := by
  unfold mixFields
  split
  · exact ⟨centered_unit (h i).bdd,scalar_centered (h i).bdd (h i).pad⟩
  · refine ⟨fun _ _ => ?_,scalar_constant μ K r _⟩
    rw [vnorm_scale,abs_of_pos (by norm_num : (0:ℝ)<1/4)]
    linarith only [(h i).bdd.mean]

omit [Fintype I] in
lemma mixFields_two (h : ∀ i, Recenter μ K r σ (scaled B (f i))) (hσ : 0 ≤ σ)
    {s : Finset I} (hs : 2 ≤ s.card) : TwoSpread μ (mixFields μ B f s) σ := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hs
  refine ⟨i,j,hij,?_,?_⟩
  · simpa only [mixFields,ite_eq_left hi] using centered_spread (h i).spread hσ
  · simpa only [mixFields,ite_eq_left hj] using centered_spread (h j).spread hσ

omit [Fintype Z] [Fintype I] in
lemma mixFields_scale (μ : Law X) (f : I → X → Z → ℂ) (hB : 0 < B)
    (s : Finset I) (i : I) (x : X) :
    (4*B) • mixFields μ B f s i x =
      encode (if i ∈ s then f i x - cmean μ (f i) else cmean μ (f i)) := by
  have hh : 4*B*((1/4)*B⁻¹) = 1 := by field_simp
  have e : scaled B (f i) = fun x => B⁻¹ • encode (f i x) := rfl
  by_cases hi : i ∈ s
  · simp only [mixFields,ite_eq_left hi,centered,e,mean_smul_real,encode_sub,encode_cmean,
      ← smul_sub,smul_smul,hh,one_smul]
  · simp only [mixFields,ite_eq_right hi,e,mean_smul_real,encode_cmean,
      smul_smul,hh,one_smul]

omit [Fintype Z] [DecidableEq I] in
lemma product_smul_all (f : I → Z → ℝ) (a : ℝ) :
    product (fun i => a • f i) = a^Fintype.card I • product f := by
  funext z
  simp only [product,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,card_univ]

lemma mixFields_encode (μ : Law X) (f : I → X → Z → ℂ) (hB : 0 < B)
    (s : Finset I) (x : X) :
    (4*B)^Fintype.card I • tensorEncode I Z *ᵥ word (mixFields μ B f s) x =
      encode (centeredPart (fun i => cmean μ (f i)) (fun i => f i x) s) := by
  rw [centeredPart,← tensorEncode_apply,← Matrix.mulVec_smul,word,
    ← product_smul_all]
  simp only [mixFields_scale μ f hB]

theorem centeredPart_bound {a : Allowance} {z : X → V → ℝ}
    {L : Matrix V (RealSpace (I → Z)) ℝ}
    (hplan : ManyPlan a m d t R N)
    (hI : Fintype.card I ≤ m) (htwo : TwoBound ν I (RealSpace Z) V K r D R δ)
    (hs : 0 ≤ σ) (hprod : t⁻¹*σ ≤ D) (hprod' : d⁻¹*d⁻¹ ≤ D)
    (hf : ∀ i, Recenter ν K r σ (scaled B (f i)))
    (hL : Op L M) (hB : 0 < B) (hR : (4*B)^Fintype.card I*(M*4^Fintype.card I) ≤ R)
    (ho : a.Orthogonal μ z c ε) (hn : Shift μ ν c) (hz : Bdd ν z 1) (hN : 0 < N)
    {s : Finset I} (h : 2 ≤ s.card) :
    |ν.E (fun x => z x ⬝ᵥ (L *ᵥ encode (centeredPart (fun i => cmean ν (f i))
      (fun i => f i x) s)))| ≤ 2^Fintype.card I*(N*ε+δ) := by
  have hb := ((hL.comp (tensorEncode_op I Z)).scale
    (by positivity : 0 ≤ (4*B)^Fintype.card I)).mono hR
  have hh := many_bound hplan hI htwo hs hprod hprod' (mixFields_tested hf s)
    (mixFields_two hf hs h) hb ho hn hz hN
  simpa only [smul_mulVec,← mulVec_mulVec,← Matrix.mulVec_smul L,
    mixFields_encode ν f hB] using hh

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Expansion
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
variable {I Z V X : Type} [Fintype I] [DecidableEq I] [Fintype Z] [Fintype V] [Fintype X]
  {f y : I → X → Z → ℂ} {μ ν : Law X} {ε c K r B σ R N d t D δ M : ℝ} {m : ℕ}
  {z : X → V → ℝ} {a : Allowance} {L : Matrix V (RealSpace (I → Z)) ℝ}

lemma Allowance.Orthogonal.constant (h : a.Orthogonal μ z c ε) (hn : Shift μ ν c)
    (hd : 2 ≤ a.d) (hp : padFactor a.q ≤ a.P) (hs : 2 ≤ a.S)
    {v : V → ℝ} (hv : vnorm v ≤ N) (hN : 0 < N) :
    |ν.E (fun x => z x ⬝ᵥ v)| ≤ N*ε := by
  have hc := (Expressed.constant ν hv (le_refl 1) a.he 1).pad (le_refl 1) (Nat.zero_le a.q)
  refine h.test hn (hc.mono ?_ le_rfl ?_ (by norm_num) ?_) (fun x _ => hv) hN
  · linarith only [hd]
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hp hN.le
  · rwa [one_mul]

lemma abs_sum_bound {J : Type} (s : Finset J) {f : J → ℝ} (h : ∀ j ∈ s, |f j| ≤ B) :
    |∑ j ∈ s, f j| ≤ s.card*B := by
  rw [← nsmul_eq_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ h)

lemma remainder_pair {u : I → Z → ℂ}
    (h₀ : |ν.E (fun x => z x ⬝ᵥ (L *ᵥ encode (product u)))| ≤ N)
    (h₁ : ∀ i, |ν.E (fun x => z x ⬝ᵥ (L *ᵥ encode (pin u i *ᵥ (f i x-y i x))))| ≤ N)
    (h₂ : ∀ s, 2 ≤ Finset.card s →
      |ν.E (fun x => z x ⬝ᵥ (L *ᵥ encode (centeredPart u (fun i => f i x) s)))| ≤
        2^Fintype.card I * N) (hn : 0 ≤ N) :
    |ν.E (fun x => z x ⬝ᵥ (L *ᵥ encode (remainder u (fun i => f i x) (fun i => y i x))))| ≤
      (1+2*(Fintype.card I:ℝ)+4^Fintype.card I)*N := by
  simp only [remainder_eq,encode_add,encode_sub,encode_sum,Matrix.mulVec_add,
    Matrix.mulVec_sub,Matrix.mulVec_sum,dotProduct_add,dotProduct_sub,dotProduct_sum,
    Law.E_add,Law.E_sub,Law.E_sum_finset]
  have hh : |∑ _i : I, ν.E (fun x => z x ⬝ᵥ L *ᵥ encode (product u))| ≤
      Fintype.card I*N := by
    simpa only [card_univ] using abs_sum_bound (univ : Finset I) (fun _ _ => h₀)
  have hs := abs_sum_bound (univ : Finset I) (fun i _ => h₁ i)
  simp only [card_univ,Matrix.mulVec_sub,encode_sub,dotProduct_sub,Law.E_sub] at hs
  have hm := abs_sum_bound (higher I) (fun s h => h₂ s (mem_filter.mp h).2)
  have hc : ((higher I).card : ℝ) ≤ 2^Fintype.card I := by
    exact_mod_cast (card_le_univ _).trans (Fintype.card_finset (α := I)).le
  have hb := hm.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [← mul_assoc,← mul_pow,show (2:ℝ)*2=4 by norm_num] at hb
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h₀ hh)) hs)) hb).trans ?_)
  exact le_of_eq (by ring)

theorem remainder_pair_bound
    (hplan : ManyPlan a m d t R N) (hd : 2 ≤ a.d) (hp : padFactor a.q ≤ a.P)
    (hI : Fintype.card I ≤ m) (htwo : TwoBound ν I (RealSpace Z) V K r D R δ)
    (hs : 0 ≤ σ) (hprod : t⁻¹*σ ≤ D) (hprod' : d⁻¹*d⁻¹ ≤ D)
    (hf : ∀ i, Recenter ν K r σ (scaled B (f i))) (hb : ∀ i, CBdd ν (f i) B)
    (hL : Op L M) (hB : 0 < B) (hR : (4*B)^Fintype.card I*(M*4^Fintype.card I) ≤ R)
    (ho : a.Orthogonal μ z c ε) (hn : Shift μ ν c) (hz : Bdd ν z 1) (hN : 0 < N)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (h₁ : ∀ i, |ν.E (fun x => z x ⬝ᵥ (L *ᵥ encode
      (pin (fun j => cmean ν (f j)) i *ᵥ (f i x-y i x))))| ≤ N*ε+δ) :
    |ν.E (fun x => z x ⬝ᵥ (L *ᵥ encode (remainder (fun i => cmean ν (f i))
      (fun i => f i x) (fun i => y i x))))| ≤
      (1+2*(Fintype.card I:ℝ)+4^Fintype.card I)*(N*ε+δ) := by
  refine remainder_pair ?_ h₁ (fun _ h => centeredPart_bound hplan hI htwo hs hprod
    hprod' hf hL hB hR ho hn hz hN h) (by positivity)
  apply le_add_of_le_of_nonneg _ hδ
  apply ho.constant hn hd hp hplan.slope _ hN
  apply (hL.apply _).trans
  rw [encode_norm]
  refine (mul_le_mul_of_nonneg_left (cproduct_bound (fun i => (hb i).mean)) hL.nn).trans
    (le_trans ?_ (hR.trans hplan.hR))
  rw [mul_pow]
  have hm := hL.nn
  have h := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := Fintype.card I)
  calc
    _ = (1*B^Fintype.card I)*(M*1) := by ring
    _ ≤ _ := by gcongr

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.WeakPlan
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts

structure WeakPlan (s : Stage) (a : Allowance) (p : ℕ)
    (d e z P S B t R θ δ : ℝ) : Prop where
  hp : 1 ≤ p
  hd : 1 ≤ d
  he : 1 ≤ e
  hz : 1 ≤ z
  hP : 1 ≤ P
  hS : 1 ≤ S
  hB : 1 ≤ B
  ht : 0 < t
  hδ : 0 < δ
  hδ' : δ ≤ θ/4
  spread : t⁻¹ * s.T ≤ 1
  dimension : e * t⁻¹ ≤ s.T^2
  cover : s.CoverSize R
  cut : s.CutSize R (θ/4) p 1
  dimH : d^p*e ≤ s.K^s.D
  dimZ : d^p*z ≤ s.K^s.D
  raw : (P*S^p)*(P*S^p) ≤ R
  list : log (2+2^p * exp (s.K^s.a)) ≤ s.K^(10*s.a)
  pair : s.PairSize (d^p) e e t ((s.M*B)*(P*S^p*4)) R δ (δ/2)
  mean : (s.M*B)*(P*S^p*s.K^(-(base/128))) ≤ δ
  restrict : log ((s.M*B)*(P*S^p*2)/(4*δ)) + s.K^(base/64) ≤ s.K^(base/32)
  prec : 8*δ ≤ precision s.C s.D R s.ξ (θ/4) p 1
  reg : s.RegSize base (2*base) 3
  regCost : log 2 + s.K^(5*base) + s.K^(2*base) ≤ s.K^(10*base-3*base)
  actCost : s.K^(2*base) + (s.K^(base/2) + s.K^(base/32)) ≤ s.K^(4*base)
  size : 192/(3*base) ≤ log s.K
  stable : P*S^p*(P*S^p)*(2*s.K^(-(3*base)/3)) ≤ θ/4
  degree : p+p ≤ a.q
  width : responseWidth p d ≤ a.d
  high : 2*t ≤ a.e
  cap : responseCap p a.q (s.M*B) (s.M*P) ≤ a.P
  slope : responseSlope p S ≤ a.S
  project : padFactor a.q * (P+B*P) ≤ a.P

namespace WeakPlan
variable {s : Stage} {a : Allowance} {p : ℕ} {d e z P S B t R θ δ : ℝ}
  (q : WeakPlan s a p d e z P S B t R θ δ)
  {X U H Z : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype Z]
  {μ : Law X} {u : X → U → ℝ} {h : X → H → ℝ} {A F : Coeff p U H Z}

include q

lemma hW : 1 ≤ P*S^p := one_le_mul_of_one_le_of_one_le q.hP (one_le_pow₀ q.hS)

lemma hWR : P*S^p ≤ R :=
  (le_mul_of_one_le_right (zero_le_one.trans q.hW) q.hW).trans q.raw

lemma dimU : d^p ≤ s.K^s.D :=
  (le_mul_of_one_le_right (zero_le_one.trans (one_le_pow₀ q.hd)) q.he).trans q.dimH

lemma dimH' : e ≤ s.K^s.D :=
  (le_mul_of_one_le_left (zero_le_one.trans q.he) (one_le_pow₀ q.hd)).trans q.dimH

lemma dimZ' : z ≤ s.K^s.D :=
  (le_mul_of_one_le_left (zero_le_one.trans q.hz) (one_le_pow₀ q.hd)).trans q.dimZ

lemma hwidth : 2 ≤ a.d := by
  have := q.hd
  refine le_trans ?_ q.width
  unfold responseWidth
  linarith only [show 0 ≤ (p:ℝ)*(2*d) by positivity]

lemma hslope : 2 ≤ a.S := by
  have h := mul_le_mul_of_nonneg_left q.hS (zero_le_two.trans (slotFactor_ge p))
  apply le_trans _ q.slope
  unfold responseSlope
  linarith only [h,slotFactor_ge p]

lemma gauges (hd : (Fintype.card U:ℝ) ≤ d) (he : (Fintype.card H:ℝ) ≤ e)
    (hz : (Fintype.card Z:ℝ) ≤ z)
    (hf : Op F (P*S^p)) (ha : Op (canonical A) (P*S^p)) :
    ∃ N Q : Gauge (Word U p), N.cost R (s.K^(10*gaugeRate s.α)) ∧
      Q.cost R (s.K^(10*gaugeRate s.α)) ∧ TestsPencil N F B s.M ∧
      TestsSlots Q A P S s.M := by
  have hu := (word_card_le q.hd hd (le_rfl : p ≤ p)).trans q.dimU
  obtain ⟨N,hn,hn'⟩ := pencil_gauge s.cover s.hk s.hd q.pair.hR s.ha0 s.ha q.cover hu
    (he.trans q.dimH') (hz.trans q.dimZ') (hf.mono q.hWR) q.hB
  have h1 (i : ℕ) (hi : i ≤ p) :
      (Fintype.card (Word U i):ℝ)*Fintype.card H ≤ s.K^s.D :=
    (mul_le_mul (word_card_le q.hd hd hi) he (by positivity)
      (zero_le_one.trans (one_le_pow₀ q.hd))).trans q.dimH
  have h2 (i : ℕ) (hi : i ≤ p) :
      (Fintype.card (Word U i):ℝ)*Fintype.card Z ≤ s.K^s.D :=
    (mul_le_mul (word_card_le q.hd hd hi) hz (by positivity)
      (zero_le_one.trans (one_le_pow₀ q.hd))).trans q.dimZ
  obtain ⟨Q,hq,hq'⟩ := slot_gauge s.cover s.hk s.hd q.pair.hR s.ha0 s.ha q.cover hu
    h1 h2 q.hp q.hP q.hS (ha.mono q.hWR)
  have hm := le_mul_of_one_le_left (exp_pos (s.K^s.a)).le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := p))
  exact ⟨N,Q,(hn.mono le_rfl hm).cost q.list,hq.cost q.list,hn',hq'⟩

end WeakPlan
end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Diffuse
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
namespace WeakPlan
variable {s : Stage} {a : Allowance} {p : ℕ} {d e z P S B t R θ δ : ℝ}
  (q : WeakPlan s a p d e z P S B t R θ δ)
  {X U H Z : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype Z]
  {μ : Law X} {u : X → U → ℝ} {h w : X → H → ℝ} {A F : Coeff p U H Z}

include q

theorem diffuse (hd : (Fintype.card U:ℝ) ≤ d) (he : (Fintype.card H:ℝ) ≤ e)
    (hz : (Fintype.card Z:ℝ) ≤ z)
    (hF : Op F (P*S^p)) (hA : Op (canonical A) (P*S^p))
    (hu : Bdd μ u 1) (hh : Bdd μ h 1) (hw : Bdd μ w 1)
    (hf : ∀ x, 0 < μ x → Op (atPower F (u x)) B)
    (ha : ∀ x, 0 < μ x → Caps A (u x) P S)
    {G : Mat H} (hG : Op G 1)
    (hv : Scalar μ s.K base (fun x => G *ᵥ w x))
    (hu' : Scalar μ s.K base (fun x => power p (u x)))
    (hvh : Mixed μ s.K base (fun x => G *ᵥ w x) h)
    (hs : Spread μ (fun x => G *ᵥ w x) t⁻¹)
    (ht : θ/4 ≤ signedCut μ F A u (fun x => G *ᵥ w x) h) :
    ∃ (ν : Law X) (y : X → H → ℝ), Shift μ ν (s.K^(base/2)+s.K^(base/32)) ∧
      a.term ν y ∧ δ ≤ ν.E (fun x => w x ⬝ᵥ y x) := by
  obtain ⟨N,Q,hn,hq,hn',hq'⟩ := q.gauges hd he hz hF hA
  have hU := word_card_le q.hd hd (le_rfl : p ≤ p)
  have hHU : (Fintype.card H:ℝ)*Fintype.card (Word U p) ≤ s.K^s.D := by
    rw [mul_comm]
    exact (mul_le_mul hU he (by positivity) (zero_le_one.trans (one_le_pow₀ q.hd))).trans q.dimH
  have hp := q.ht
  have hσ := (mul_le_mul_of_nonneg_right he (inv_nonneg.mpr hp.le)).trans q.dimension
  obtain ⟨ν,T,r,g,hν,hT,hr,hg,hacc,hst,hlo⟩ :=
    single_cut s.extract q.cut (he.trans q.dimH') (hU.trans q.dimU) hHU
      hA hF q.raw hn hq hn' hq' hu hh hw hG hf ha hv hu' hvh hs (by positivity)
      q.spread hσ ht
  have hM := s.hm
  have hP := q.hP
  have hS := q.hS
  have hB := q.hB
  have hA' := hA.mono (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (zero_le_one.trans hP) hM) (pow_nonneg (zero_le_one.trans hS) p))
  obtain ⟨ρ,y,hρ,hy,hpair⟩ := postprocess (q.pair.preparation hU he he) q.ht q.hδ
    (by positivity) (by positivity) le_rfl q.restrict q.mean (by positivity) hS q.degree
    hA' hA hT (hw.shift hν) hr hg hacc hst (q.prec.trans hlo.le)
  have hwid : responseWidth p (Fintype.card U) ≤ a.d := by
    refine le_trans ?_ q.width
    unfold responseWidth
    gcongr
  have hsl : 0 ≤ responseSlope p S := by
    have := slotFactor_ge p
    unfold responseSlope
    positivity
  exact ⟨ρ,y,hν.trans hρ,a.admit_term hy hwid q.high q.cap hsl q.slope,hpair⟩

end WeakPlan
end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Weak
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
namespace WeakPlan
variable {s : Stage} {a : Allowance} {p : ℕ} {d e z P S B t R θ δ ε Λ : ℝ}
  (q : WeakPlan s a p d e z P S B t R θ δ)
  {X U H Z : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {h w : X → H → ℝ} {A F : Coeff p U H Z}

include q

lemma positive (hd : (Fintype.card U:ℝ) ≤ d) (he : (Fintype.card H:ℝ) ≤ e)
    (hz : (Fintype.card Z:ℝ) ≤ z)
    (hF : Op F (P*S^p)) (hA : Op (canonical A) (P*S^p))
    (hu : Bdd μ u 1) (hh : Bdd ν h 1) (hw : Bdd ν w 1)
    (hf : ∀ x, 0 < ν x → Op (atPower F (u x)) B)
    (ha : ∀ x, 0 < μ x → Caps A (u x) P S)
    (hreg : Scalar μ s.K (10*base) (fun x => power p (u x)))
    (hν : Shift μ ν (log 2+s.K^(5*base)))
    (hD : Bdd ν (deviation μ F A u h) (P+B*P))
    (ht : ∀ x, 0 < ν x → θ ≤ w x ⬝ᵥ deviation μ F A u h x) :
    ∃ (ρ : Law X) (y : X → H → ℝ), Shift ν ρ (s.K^(4*base)) ∧
      a.term ρ y ∧ δ ≤ ρ.E (fun x => w x ⬝ᵥ y x) := by
  have hU := (word_card_le q.hd hd (le_rfl : p ≤ p)).trans q.dimU
  obtain ⟨ρ,hρ,hr,hz',hzh⟩ := refresh_three s.reg q.reg le_rfl hU (he.trans q.dimH')
    ((hu.power p).shift hν) hw hh
  have hpair : θ ≤ ρ.E (fun x => w x ⬝ᵥ deviation μ F A u h x) :=
    ρ.le_E_of_forall_le fun x hx => ht x (hρ.support hx)
  have hP := q.hP
  have hB := q.hB
  have htime := s.hk0
  rcases split_test (hw.shift hρ) (by positivity : 0 < P+B*P) (hD.shift hρ)
      q.ht q.hwidth (by linarith only [q.high,q.ht]) q.project q.hslope hpair δ
    with ⟨y,hy,hlo⟩ | ⟨G,hG,hs,hlo⟩
  · exact ⟨ρ,y,hρ.mono ((le_add_of_nonneg_right (by positivity)).trans q.actCost),hy,hlo⟩
  have hc := hν.step hρ q.regCost
  have hb := (signedCut_stable hreg hu s.hk
    (by norm_num [base] : 0 < 3*base) (by norm_num [base]) q.size hc hA hF
    (zero_lt_one.trans_le q.hW) ((hw.shift hρ).transform hG) (hh.shift hρ)).trans q.stable
  have hn : θ/4 ≤ signedCut ρ F A u (fun x => G *ᵥ w x) h := by
    linarith only [hlo,hb,q.hδ',q.hδ]
  have hm : Mixed ρ s.K base (fun x => G *ᵥ w x) h := by
    simpa only [one_mulVec] using hG.mixed (Op.one H) hzh
  obtain ⟨σ,y,hσ,hy,hθ⟩ := q.diffuse hd he hz hF hA (hu.shift hc)
    (hh.shift hρ) (hw.shift hρ) (fun x hx => hf x (hρ.support hx))
    (fun x hx => ha x (hc.support hx)) hG (hG.scalar hz') hr hm hs hn
  exact ⟨σ,y,hρ.step hσ q.actCost,hy,hθ⟩

theorem weak (hd : (Fintype.card U:ℝ) ≤ d) (he : (Fintype.card H:ℝ) ≤ e)
    (hz : (Fintype.card Z:ℝ) ≤ z)
    (hF : Op F (P*S^p)) (hA : Op (canonical A) (P*S^p))
    (hu : Bdd μ u 1) (hh : Bdd ν h 1)
    (hf : ∀ x, 0 < ν x → Op (atPower F (u x)) B)
    (ha : ∀ x, 0 < μ x → Caps A (u x) P S)
    (hreg : Scalar μ s.K (10*base) (fun x => power p (u x)))
    (hν : Shift μ ν (log 2))
    (hD : Bdd ν (deviation μ F A u h) (P+B*P))
    (ht : θ = ε/a.P) (hΛ : 0 ≤ Λ) (hl : 4*θ ≤ Λ*δ) :
    (a.full X H).Weak ν (deviation μ F A u h) (s.K^(5*base)) (s.K^(4*base)) Λ ε := by
  intro ρ hρ w hw hp
  obtain ⟨σ,y,hσ,hy,hθ⟩ := q.positive hd he hz hF hA hu (hh.shift hρ) hw
    (fun x hx => hf x (hρ.support hx)) ha hreg (hν.trans hρ) (hD.shift hρ)
    (by rw [ht]; exact hp)
  refine ⟨σ,y,hσ,a.full_iff.mpr hy,?_⟩
  rw [← ht]
  exact hl.trans (mul_le_mul_of_nonneg_left hθ hΛ)

end WeakPlan
end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Correct
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
namespace WeakPlan
variable {s : Stage} {a : Allowance} {p : ℕ} {d e z P S B t R θ δ ε Λ N : ℝ}
  (q : WeakPlan s a p d e z P S B t R θ δ)
  {X U H Z : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {h : X → H → ℝ} {A F : Coeff p U H Z}

def FitReady (s : Stage) (a : Allowance) (θ δ ε Λ N : ℝ) : Prop :=
  θ = ε/a.P ∧ 4*θ ≤ Λ*δ ∧ 2 ≤ Λ ∧ 0 < ε ∧ ε ≤ 1 ∧
    Dictionary.expense a.P Λ ε (Dictionary.testCost a.P (s.K^(4*base)) Λ ε) +
      2 * log 2 ≤ s.K^(5*base) ∧ (Dictionary.count a.P Λ ε:ℝ) ≤ N

include q

lemma fitted (hr : FitReady s a θ δ ε Λ N)
    (hd : (Fintype.card U:ℝ) ≤ d) (he : (Fintype.card H:ℝ) ≤ e)
    (hz : (Fintype.card Z:ℝ) ≤ z)
    (hF : Op F (P*S^p)) (hA : Op (canonical A) (P*S^p))
    (hu : Bdd μ u 1) (hh : Bdd ν h 1)
    (hf : ∀ x, 0 < ν x → Op (atPower F (u x)) B)
    (ha : ∀ x, 0 < μ x → Caps A (u x) P S)
    (hreg : Scalar μ s.K (10*base) (fun x => power p (u x)))
    (hν : Shift μ ν (log 2)) (hD : Bdd ν (deviation μ F A u h) (P+B*P)) :
    ∃ (ρ : Law X) (y : X → H → ℝ), Shift ν ρ (s.K^(5*base)) ∧
      Expressed ρ a.q y (N*a.d) (N*a.e) (Λ*a.P) (a.S*N) ∧
      Bdd ρ (deviation μ F A u h - y) (2*√ε) := by
  obtain ⟨ht,hl,hΛ,he₀,he₁,hcost,hN⟩ := hr
  have hk := s.hk0
  have hP := q.hP
  have hB := q.hB
  have hΛ' : 0 < Λ := by linarith only [hΛ]
  have hw := q.weak hd he hz hF hA hu hh hf ha hreg hν hD ht hΛ'.le hl
  have hp : P+B*P ≤ a.P := (le_mul_of_one_le_left (by positivity)
    (padFactor_one _)).trans q.project
  obtain ⟨ρ,y,hρ,hy,he'⟩ := Dictionary.correction_fit hw a.hP hΛ
    (by positivity) he₀ he₁ (hD.mono hp) hcost
  exact ⟨ρ,y,hρ,a.aggregate hy hΛ' ((count_ge _ _ _).trans hN) hN,he'⟩

lemma cover_main : (2+s.D+1/(10*base)+log (2*R))^s.L ≤ log s.K := by
  have h1 : s.a ≤ 10*base := s.ha1.trans (by norm_num [base])
  have h2 := s.ha0
  have h3 := s.hd
  have h4 := q.pair.hR
  refine le_trans ?_ q.cover
  have h5 : 0 < 10*base := by norm_num [base]
  have h6 : 0 ≤ log (2*R) := log_nonneg (by linarith only [h4])
  gcongr

lemma normalized {M : Normalization μ (fun x => atPower A (u x))}
    (hr : FitReady s a θ δ ε Λ N)
    (hd : (Fintype.card U:ℝ) ≤ d) (he : (Fintype.card H:ℝ) ≤ e)
    (hz : (Fintype.card Z:ℝ) ≤ z)
    (hu : Bdd μ u 1) (hh : Bdd μ h 1)
    (ha : ∀ x, 0 < μ x → Caps A (u x) P S)
    (hA : Op A (P*S^p))
    (hreg : Scalar μ s.K (10*base) (fun x => power p (u x)))
    (hB : 2*multiplier s.C s.D (10*base) ≤ B) :
    ∃ (ρ : Law X) (y : X → H → ℝ), Shift μ ρ (log 2+s.K^(5*base)) ∧
      (∀ x, 0 < ρ x → Op (M.L x) B) ∧
      Expressed ρ a.q y (N*a.d) (N*a.e) (Λ*a.P) (a.S*N) ∧
      Bdd ρ (M.correction h - y) (2*√ε) := by
  have hU := (word_card_le q.hd hd (le_rfl : p ≤ p)).trans q.dimU
  obtain ⟨ν,hν,hL⟩ := Normalization.pencil (F := A) (u := fun x => power p (u x))
    s.operator s.hk s.hd q.pair.hR (by norm_num [base] : 0 < 10*base)
    (by norm_num [base]) q.cover_main hU (he.trans q.dimH') (hz.trans q.dimZ')
    (hA.mono q.hWR) (hu.power p) hreg M
  have hL' (x : X) (hx : 0 < ν x) := (hL x hx).mono hB
  have hD := M.correction_bound (hh.shift hν) (zero_le_one.trans q.hP)
    (fun x hx => (ha x hx).value) hL' hν
  let F := A * ((1 : Mat (Word U p)) ⊗ₖ M.E)
  have hF : Op F (P*S^p) := hA.on_right (by
    simpa only [one_mul] using (Op.one (Word U p)).kron M.contract)
  have hFL (x : X) : atPower F (u x) = M.L x := atPower_input _ _ _
  have hcorr : deviation μ F A u h = M.correction h := by
    funext x
    simp only [deviation,Normalization.correction,hFL]
  obtain ⟨ρ,y,hρ,hy,he'⟩ := q.fitted hr hd he hz hF hA.canonical hu (hh.shift hν)
    (fun x hx => (hFL x).symm ▸ hL' x hx) ha hreg hν (hcorr.symm ▸ hD)
  rw [hcorr] at he'
  exact ⟨ρ,y,hν.trans hρ, fun x hx => hL' x (hρ.support hx),hy,he'⟩

end WeakPlan
end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Corrects
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts

def value {p : ℕ} {U H Z X : Type} (A : Coeff p U H Z) [Fintype U] [Fintype H]
    (u : X → U → ℝ) (h : X → H → ℝ) (x : X) :=
  atPower A (u x) *ᵥ h x

def Corrects (p q : ℕ) (d e z P S B d' e' P' S' ε c : ℝ) : Prop :=
  ∀ {X U H Z : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype Z]
    {μ : Law X} {u : X → U → ℝ} {h : X → H → ℝ} {A : Coeff p U H Z} {b : ℝ},
    (Fintype.card U:ℝ) ≤ d → (Fintype.card H:ℝ) ≤ e → (Fintype.card Z:ℝ) ≤ z →
    Bdd μ u 1 → Bdd μ h 1 → (∀ x, 0 < μ x → Caps A (u x) P S) →
    Bdd μ (value A u h) b →
      ∃ (ν : Law X) (F : Coeff p U H Z) (v y : X → H → ℝ), Shift μ ν c ∧
        Op F (P*S^p) ∧
        (∀ x, 0 < ν x → Caps F (u x) P S ∧ Op (atPower F (u x)) B) ∧
        Bdd ν v (B*b+1) ∧ Expressed ν q y d' e' P' S' ∧
        Bdd ν (value A u h - (value F u v + value F u y)) ε

variable {s : Stage} {a : Allowance} {p q : ℕ} {d e z P S B t R θ δ ε Λ N : ℝ}

theorem WeakPlan.corrects (r : WeakPlan s a p d e z P S B t R θ δ)
    (hr : WeakPlan.FitReady s a θ δ ε Λ N)
    (hB : 2*multiplier s.C s.D (10*base) ≤ B)
    (hsize : s.RegSize (10*base) (11*base) 1) :
    Corrects p a.q d e z P S B (N*a.d) (N*a.e) (Λ*a.P) (a.S*N) (B*(2*√ε))
      (s.K^(11*base)+(log 2+s.K^(5*base))) := by
  intro X U H Z _ _ _ _ μ u h A b hd he hz hu hh ha hf
  have hU := (word_card_le r.hd hd (le_rfl : p ≤ p)).trans r.dimU
  obtain ⟨ρ,hρ,hreg,_⟩ := refresh_one s.reg hsize le_rfl hU (hu.power p)
  let G := canonical A
  let M := Normalization.make ρ (fun x => atPower G (u x))
  have hA : Op G (P*S^p) := by
    obtain ⟨x,hx⟩ := μ.exists_pos
    exact (ha x hx).raw
  obtain ⟨ν,y,hν,hL,hy,herr⟩ :=
    r.normalized (M := M) hr hd he hz (hu.shift hρ) (hh.shift hρ)
      (fun x hx => (ha x (hρ.support hx)).canonical) hA hreg hB
  have hc := hρ.trans hν
  let F := G * ((1 : Mat (Word U p)) ⊗ₖ M.E)
  have hF : Op F (P*S^p) := hA.on_right (by
    simpa only [one_mul] using (Op.one (Word U p)).kron M.contract)
  have hFL (x : X) : atPower F (u x) = M.L x := atPower_input _ _ _
  have hp (x : X) : atPower G (u x) = atPower A (u x) := canonical_power A _
  have hfg : Bdd ν (fun x => atPower G (u x) *ᵥ h x) b :=
    fun x hx => by simpa only [hp,value] using hf x (hc.support hx)
  refine ⟨ν,F,M.active h,y,hc,hF,?_,M.active_bound (hh.shift hc) hfg hL,hy,?_⟩
  · intro x hx
    have ht := (ha x (hc.support hx)).canonical.input M.contract
    rw [mul_one] at ht
    exact ⟨ht,(hFL x).symm ▸ hL x hx⟩
  intro x hx
  rw [Pi.sub_apply,Pi.add_apply,value,value,value,← hp,hFL,M.exact_split,Matrix.mulVec_add, add_sub_add_left_eq_sub,← Matrix.mulVec_sub]
  exact (hL x hx).eval (herr x hx)

lemma Corrects.mono {d' e' P' S' d'' e'' P'' S'' c c' ε' : ℝ}
    (h : Corrects p q d e z P S B d' e' P' S' ε c)
    (hd : d' ≤ d'') (he : e' ≤ e'') (hp : P' ≤ P'') (hs : 0 ≤ S') (hs' : S' ≤ S'')
    (hε : ε ≤ ε') (hc : c ≤ c') :
    Corrects p q d e z P S B d'' e'' P'' S'' ε' c' := by
  intro X U H Z _ _ _ _ μ u g A b hu hh hz hv hg ha hf
  obtain ⟨ν,F,v,y,hν,hF,hL,hv',hy,herr⟩ := h hu hh hz hv hg ha hf
  exact ⟨ν,F,v,y,hν.mono hc,hF,hL,hv',hy.mono hd he hp hs hs',herr.mono hε⟩

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.NumericStep
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleCuts

def halfSize (n : ℕ) := (n+2)/2
def arity (n : ℕ) := 100*n^2
def Stage.bound (s : Stage) := 2*s.M

lemma Stage.bound_ge (s : Stage) : 1 ≤ s.bound := by
  unfold Stage.bound
  linarith only [s.hm]

structure Tier where
  B : ℝ
  P : ℝ
  S : ℝ
  W : ℝ
  hB : 1 ≤ B
  hP : 1 ≤ P
  hS : 1 ≤ S
  hW : 1 ≤ W

structure Step where
  s : Stage
  n : ℕ
  m : ℕ
  k : ℕ
  start : Tier
  finish : Tier
  rate : ℝ
  gap : ℝ
  η : ℝ
  hn : 21 ≤ n
  hm : n ≤ m
  hk : halfSize n < k
  hk' : k ≤ n
  heta : 0 < η
  heta' : η ≤ 1

structure ReplaceData where
  s : Stage
  m : ℕ
  p : ℕ
  d : ℝ
  e : ℝ
  h : ℝ
  z : ℝ
  t : ℝ
  l : ℝ
  B₀ : ℝ
  B₁ : ℝ
  P : ℝ
  S : ℝ
  a : Allowance
  ω : ℝ
  η : ℝ
  rate : ℝ
  gap : ℝ

structure Work where
  τ : ℝ
  d₀ : ℝ
  e₀ : ℝ
  P₀ : ℝ
  S₀ : ℝ
  d₁ : ℝ
  e₁ : ℝ
  P₁ : ℝ
  S₁ : ℝ
  d₂ : ℝ
  e₂ : ℝ
  P₂ : ℝ
  S₂ : ℝ
  a : Allowance
  ω : ℝ

def wordLoss (m : ℕ) (B : ℝ) := (10*(m+1:ℝ)*(B+1))^(10*(m+1))

namespace Step
variable (b : Step)

def p := arity (b.n+b.m)
def q := b.p+b.p
def l := b.s.T^halfSize b.n
def t := b.s.T^(b.k-1)
def z := b.s.T^(b.n+1)
def d := b.start.W*b.l
def e := b.start.W*b.s.T^b.k
def M := b.s.bound
def B₀ := b.M*b.start.B+1
def B₁ := 10*(b.B₀+1)*(b.M+1)
def midCap (P : ℝ) := (b.p+1:ℝ)*(b.q+1)*(b.M*P)

def replacement (w : Work) : ReplaceData :=
  ⟨b.s,b.m,b.p,w.d₁,w.e₁,b.e,b.z,b.t,b.l,b.B₀,b.B₁,w.P₁,w.S₁,w.a,w.ω,
    b.η/3,b.rate,b.gap⟩

end Step

def Work.N (w : Work) : ℝ := Dictionary.count 1 (4/w.ω) w.ω

structure NumericStep (check : ReplaceData → Prop) (b : Step) (w : Work) : Prop where
  hτ : 0 < w.τ
  hτ' : w.τ ≤ 1
  hω : 0 < w.ω
  hω' : w.ω ≤ 1
  d₀ : 0 ≤ w.d₀
  e₀ : 0 ≤ w.e₀
  P₀ : 1 ≤ w.P₀
  S₀ : b.start.S ≤ w.S₀
  correction : Corrects b.p b.q b.d b.e b.z b.start.P b.start.S b.M
    w.d₀ w.e₀ w.P₀ w.S₀ w.τ (b.s.K^(12*base))
  compress₁ : Compress (b.p+b.q) b.p (b.d+w.d₀) b.z (b.midCap w.P₀)
    (b.start.P*w.S₀*2) w.S₁ w.τ (b.s.K^(4*base))
  dim₁ : b.d+w.d₀+1 ≤ w.d₁
  high₁ : w.e₀ ≤ w.e₁
  cap₁ : truncationFactor b.p * b.midCap w.P₀ ≤ w.P₁
  P₁ : b.start.P ≤ w.P₁
  S₁ : b.start.S ≤ w.S₁
  arity : w.a.q = b.q
  fitCost : Dictionary.expense 1 (4/w.ω) w.ω (b.s.K^b.rate) ≤ b.s.K^(b.rate+b.gap)
  comparison : check (b.replacement w)
  S₂ : 1 ≤ w.S₂
  dim₂ : w.d₁+1 ≤ w.d₂
  high₂ : w.e₁ ≤ w.e₂
  cap₂ : padFactor (b.p+b.q)*w.P₁ ≤ w.P₂
  slope₂ : w.S₁*2 ≤ w.S₂
  mix : b.start.S ≤ w.a.S*w.N
  mixDim : b.d+w.N*w.a.d ≤ w.d₂
  mixHigh : w.N*w.a.e ≤ w.e₂
  mixCap : b.B₀*b.midCap (4/w.ω*w.a.P) ≤ w.P₂
  mixSlope : b.start.P*(w.a.S*w.N)*2 ≤ w.S₂
  compress₂ : Compress (b.p+b.q) b.p (2*w.d₂) b.z (2*w.P₂) (w.S₂*2)
    b.finish.S w.τ (b.s.K^(4*base))
  dim : 2*w.d₂+1 ≤ b.finish.W*b.l
  high : 2*w.e₂ ≤ b.finish.W*b.t
  cap : truncationFactor b.p*(2*w.P₂) ≤ b.finish.P
  value : b.start.B+3+b.M*b.B₀ ≤ b.finish.B
  growP : b.start.P ≤ b.finish.P
  growS : b.start.S ≤ b.finish.S
  growW : b.start.W ≤ b.finish.W
  loss : wordLoss b.m b.B₁*(2*w.τ) ≤ b.η/3
  cost : b.s.K^(12*base) + b.s.K^(4*base) + b.s.K^(b.rate+b.gap) +
    b.s.K^(b.rate-3*b.gap) + b.s.K^(4*base) ≤ b.s.K^(b.rate+2*b.gap)
  future : b.s.K^(4*base)+b.s.K^(b.rate-10*b.gap) ≤ b.s.K^(b.rate-6*b.gap)
  robust : b.s.K^(b.rate-3*b.gap)+b.s.K^(b.rate-6*b.gap) ≤ b.s.K^b.rate

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.ReplaceSpec
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleCuts

namespace ReplaceData
variable (b : ReplaceData)

def Q : ℕ := 100*(b.m+b.p+2)^3
def width : ℝ := 100*(b.m+2:ℝ)*(b.d+b.e+b.h+b.z+1)
def baseCost : ℝ := 100*(b.m+b.p+2:ℝ)*(b.s.M+b.B₁+1)
def rate₀ : ℝ := b.rate-4*b.gap
def rate₁ : ℝ := b.rate-3*b.gap
def late : ℝ := b.rate-6*b.gap
def gain := multiplier b.s.C b.s.D finalRate
def variance := (4*b.s.K^(-finalRate/6))^2

structure Checks (G R τ δ κ ε : ℝ) : Prop where
  hm : 1 ≤ b.m
  hp : b.m ≤ b.p
  hd : 1 ≤ b.d
  he : 1 ≤ b.e
  hh : 1 ≤ b.h
  hz : 1 ≤ b.z
  hl : 1 ≤ b.l
  ht : b.l ≤ b.t
  ht' : b.t⁻¹ * b.s.T ≤ 1
  dimension : b.h * b.t⁻¹ ≤ b.s.T^2
  hB₀ : 1 ≤ b.B₀
  hB₁ : 10*(b.B₀+1)*(b.s.bound+1) ≤ b.B₁
  hP : 1 ≤ b.P
  hS : 1 ≤ b.S
  hω : 0 < b.ω
  hω' : b.ω ≤ 1
  hη : 0 < b.η
  hη' : b.η ≤ 1
  hgap : 0 < b.gap
  hgap' : b.gap ≤ 1/1000
  hrate : 1/10 ≤ b.rate
  hrate' : b.rate ≤ 1/5
  hG : b.baseCost^b.Q ≤ G
  hR : (G*b.P*b.S^b.p)^b.Q ≤ R
  hdim : b.width^b.Q ≤ b.s.K^b.s.D
  degree : b.a.q = b.p+b.p
  low : responseWidth b.p b.d ≤ b.a.d
  many : b.m*b.l+1 ≤ b.a.d
  high : 8*max b.e b.t ≤ b.a.e
  cap : 10*padFactor b.a.q*realFactor b.p*b.s.M*b.P ≤ b.a.P
  slope : responseSlope b.p b.S ≤ b.a.S
  hτ : 0 < τ
  step : G^4*τ ≤ b.η
  hδ : 0 < δ
  hδ' : δ ≤ τ
  prec : 100*δ ≤ precision b.s.C b.s.D R b.s.ξ τ b.Q b.Q
  fit : G^4*√b.ω ≤ δ
  hκ : 0 < κ
  small : R^4*κ ≤ b.ω
  hε : 0 < ε
  hε' : ε ≤ 1
  main : b.s.RegSize b.rate₀ b.rate₁ 1
  fresh : b.s.RegSize finalRate (base/64) (10*(b.m+1:ℝ))
  gap : 192/b.gap ≤ log b.s.K
  rate : 192/finalRate ≤ log b.s.K
  spare : R^4*b.s.K^base ≤ b.s.K^b.rate₀
  shift : b.s.K^(-b.gap/3) ≤ κ
  center : 4*b.s.K^(-finalRate/6) ≤ κ
  cover : b.s.CoverSize R
  list : log (2+((2^b.p+1)*exp (b.s.K^b.s.a)+1)^b.m) ≤ b.s.K^(10*b.s.a)
  cut : b.s.CutSize R τ b.Q b.Q
  cost : log (R/δ)+b.s.K^(base/64) ≤ b.s.K^(base/32)
  robust : b.s.K^b.rate₁ + (b.s.K^(base/2)+b.s.K^(base/32)) ≤ b.s.K^b.rate
  rel : (2+b.s.D+1/finalRate+log (2*R/ε))^b.s.L ≤ log b.s.K
  multi : (2+b.s.D+b.m+1/finalRate+log (2/ε))^b.s.L ≤ log b.s.K
  pair : b.gain^2 * (b.variance*b.t⁻¹*(b.h*R^2)) + ε^2 ≤ κ^2
  product : (2*b.gain^(2*b.m)*(b.variance*b.t⁻¹+b.l⁻¹*b.l⁻¹)*b.h+2*ε^2)*R^2 ≤ κ^2

end ReplaceData

def replacementCheck (b : ReplaceData) : Prop :=
  ∃ G R τ δ κ ε : ℝ, b.Checks G R τ δ κ ε

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Channel
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
variable {Z X V : Type} [Fintype Z] [Fintype X] [Fintype V] {p : ℕ}
  {μ ν : Law X} {A B M P S c R δ ε t N e : ℝ} {a : Allowance} {z : X → V → ℝ}

structure Channel (Z : Type) (p : ℕ) where
  U : Type
  H : Type
  J : Type
  fu : Fintype U
  fh : Fintype H
  fj : Fintype J
  coeff : Coeff p U (H × J) Z

instance {Z : Type} {p : ℕ} (obj : Channel Z p) : Fintype obj.U := obj.fu
instance {Z : Type} {p : ℕ} (obj : Channel Z p) : Fintype obj.H := obj.fh
instance {Z : Type} {p : ℕ} (obj : Channel Z p) : Fintype obj.J := obj.fj

namespace Channel
variable (T : Channel Z p)

abbrev Low := Word T.U p × T.J

def matrix := grouped (canonical T.coeff)

def output (u : T.Low → ℂ) (w : T.H → ℂ) := cslice T.matrix u *ᵥ w

def tested (P S B : ℝ) (u : T.Low → ℂ) : Prop := AcceptedGroup T.coeff P S B u

variable {T} {u : X → T.Low → ℂ} {w : X → T.H → ℂ}

lemma tested.bound {y : T.Low → ℂ} (h : T.tested P S B y) :
    COp (cslice T.matrix y) B := h.value

lemma tested.unit {y : T.Low → ℂ} (h : T.tested P S B y) : cnorm y ≤ 1 := by
  obtain ⟨v,g,⟨d,f,hd,rfl⟩,hg,rfl⟩ := h.decomp
  rw [cnorm_pair,cnorm_real_smul,abs_of_nonneg (pow_nonneg hd.nn _)]
  apply (mul_le_of_le_one_right (mul_nonneg (pow_nonneg hd.nn _) (cnorm_nn _)) hg).trans
  exact (mul_le_of_le_one_right (pow_nonneg hd.nn _) (cword_unit hd.unit)).trans
    (pow_le_one₀ hd.nn hd.le_one)

lemma tested.output_unit {y : T.Low → ℂ} {v : T.H → ℂ} (h : T.tested P S B y)
    (hv : cnorm v ≤ 1) : cnorm (T.output y v) ≤ B := by
  simpa only [output,mul_one] using h.bound.eval hv

lemma output_bdd (hu : ∀ x, 0 < μ x → T.tested P S B (u x)) (hw : CBdd μ w 1) :
    CBdd μ (fun x => T.output (u x) (w x)) B :=
  fun x hx => (hu x hx).output_unit (hw x hx)

lemma output_mean (hu : ∀ x, 0 < μ x → T.tested P S B (u x))
    (hB : 0 ≤ B) {v : T.H → ℂ} (hv : cnorm v ≤ 1) :
    cnorm (T.output (cmean μ u) v) ≤ B := by
  simpa only [output,mul_one] using
    (cslice_mean_op hB (fun x hx => (hu x hx).bound)).eval hv

lemma one (hlast : LastSize T.H T.J t e)
    (ha : Op (canonical T.coeff) (P*S^p))
    {L : Matrix V (RealSpace Z) ℝ} (hl : Op L M)
    (hu : ∀ x, 0 < ν x → T.tested P S B (u x)) (hw : CBdd ν w 1)
    (ht : 0 < t) (hd : 0 ≤ δ) (hr : M*((P*S^p)*4) ≤ R)
    (hp : PairError ν (fun x => encode (u x)) (RealSpace T.H) V t R δ)
    (hP : 0 ≤ P) (hS : 1 ≤ S) (hB : 0 ≤ B) (hq : p+p ≤ a.q)
    (ho : a.Orthogonal μ z c ε) (hn : Shift μ ν c) (hz : Bdd ν z 1) (hN : 0 < N)
    (hM : M*(B+B) ≤ N) (hU : responseWidth p (Fintype.card T.U) ≤ a.d)
    (he : 2*e ≤ a.e) (hcap : groupCap p a.q M P ≤ N*a.P)
    (hsl : responseSlope p S ≤ a.S) :
    |ν.E (fun x => z x ⬝ᵥ L *ᵥ encode (T.output (u x) (w x) -
      T.output (cmean ν u) (w x)))| ≤ N*ε+δ := by
  obtain ⟨f,hf,hb,hh⟩ := one_group hlast ha hl hw ht hd hr hp hu hP hS hB hq
  have hs : 0 ≤ responseSlope p S := by
    have := zero_le_one.trans hS
    unfold responseSlope slotFactor
    positivity
  have ht := ho.approx hn hz hf hb hh hN hM hU he hcap hs hsl
  simpa only [response,output,matrix,cslice_sub,sub_mulVec] using ht

end Channel

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Joint
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

open ScaleCuts
namespace Channel
variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z] {p : ℕ}

def interleave (T : I → Channel Z p) :
    ((∀ i, (T i).H) × (∀ i, (T i).Low)) ≃ (∀ i, (T i).Low × (T i).H) where
  toFun := fun z i => (z.2 i,z.1 i)
  invFun := fun z => (fun i => (z i).2,fun i => (z i).1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def joint (T : I → Channel Z p) :
    Matrix (I → Z) ((∀ i, (T i).H) × (∀ i, (T i).Low)) ℝ :=
  tensorMap (fun i => (T i).matrix) * push (interleave T)

lemma joint_op {T : I → Channel Z p} {R : ℝ}
    (h : ∀ i, Op (T i).matrix R) : Op (joint T) (R^Fintype.card I) := by
  refine (Op.product (a := fun _ => R) h).on_right (Op.push (interleave T).injective) |>.mono ?_
  rw [prod_const,card_univ]

omit [Fintype Z] in
lemma joint_apply (T : I → Channel Z p)
    (w : ∀ i, (T i).H → ℝ) (u : ∀ i, (T i).Low → ℝ) :
    joint T *ᵥ prodVec (product w) (product u) =
      product (fun i => slice (T i).matrix (u i) *ᵥ w i) := by
  simp only [joint,← mulVec_mulVec,slice_apply]
  rw [← tensorMap_apply]
  congr 1
  funext x
  rw [push_apply]
  change (∏ i, w i (x i).2) * (∏ i, u i (x i).1) = ∏ i, u i (x i).1 * w i (x i).2
  rw [prod_mul_distrib,mul_comm]

omit [Fintype Z] in
lemma joint_applyC (T : I → Channel Z p)
    (w : ∀ i, (T i).H → ℂ) (u : ∀ i, (T i).Low → ℂ) :
    opC (joint T) (pair (product w) (product u)) =
      product (fun i => (T i).output (u i) (w i)) := by
  simp only [joint,opC_mul,output,cslice_apply]
  simp only [opC,← ctensor_real]
  rw [← ctensor_apply]
  congr 1
  funext x
  change opC (push (interleave T)) _ _ = _
  rw [opC_push]
  change (∏ i, w i (x i).2) * (∏ i, u i (x i).1) = ∏ i, u i (x i).1 * w i (x i).2
  rw [prod_mul_distrib,mul_comm]

def mixedOutputs (T : I → Channel Z p) (u : ∀ i, (T i).Low → ℂ)
    (w v : ∀ i, (T i).H → ℂ) (j : I) : (I → Z) → ℂ :=
  product (fun i => (T i).output (u i) (if i=j then w i else v i))

lemma mixedOutputs_pin (T : I → Channel Z p) (u : ∀ i, (T i).Low → ℂ)
    (w v : ∀ i, (T i).H → ℂ) (j : I) :
    mixedOutputs T u w v j =
      pin (fun i => (T i).output (u i) (v i)) j *ᵥ (T j).output (u j) (w j) := by
  let g := fun i => (T i).output (u i) (if i=j then w i else v i)
  have he (i : I) (hi : i ≠ j) : (T i).output (u i) (v i) = g i := by simp [g,hi]
  simpa only [mixedOutputs,g,ite_true] using (pin_of_eq j he).symm

end Channel
end LogRank.ScaleModel
end
