import Conjectures.LogRank.SzQuarter.Part32

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.ScalePrice.Rates
noncomputable section
namespace LogRank.ScalePrice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer ScaleCuts ScaleAssemble

variable {K D R p q ξ τ c A C α B a d κ Q : ℝ} {L Lp Lr Lt : ℕ}

lemma base_positive : 0 < base := by norm_num [base]

lemma gauge_room (h : Room K a B) (hq : 0 ≤ q) (hq' : q ≤ B) (hc : 11*a ≤ c*base) :
    log (q+1) + K^(10*a) ≤ K^(c*base) := by
  have hk : 0 < K := by linarith [h.two]
  have ha : 2 ≤ K^a := by
    linarith only [h.four,h.ge (show a/64 ≤ a by linarith [h.pos])]
  have hm : log (q+1) ≤ K^(10*a) := by
    have hs := h.ge (show a/64 ≤ 10*a by linarith [h.pos])
    linarith only [log_le_sub_one_of_pos (by linarith : 0 < q+1),h.four,hq',hs]
  calc
    _ ≤ 2*K^(10*a) := by linarith only [hm]
    _ ≤ K^a*K^(10*a) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ ≤ _ := by
      rw [← rpow_add hk]
      exact rpow_le_rpow_of_exponent_le (by linarith [h.two]) (by linarith only [hc])

lemma compose_room (h : Room K a B) (ha : a ≤ base/100) :
    K^(base/3) + (K^(base/3)+4) + K^(base/8) ≤ K^(base/2) := by
  have hk : 0 < K := by linarith [h.two]
  have hb := base_positive
  have hi : 4 ≤ K^(base/6) := by
    linarith only [h.four,h.ge (show a/64 ≤ base/6 by linarith)]
  have hj : 4 ≤ K^(base/3) := hi.trans (rpow_le_rpow_of_exponent_le
    (by linarith [h.two]) (by linarith))
  have hu := rpow_le_rpow_of_exponent_le (by linarith [h.two] : 1 ≤ K)
    (show base/8 ≤ base/3 by linarith)
  have he : K^(base/2) = K^(base/3)*K^(base/6) := by
    rw [← rpow_add hk,show base/3+base/6 = base/2 by ring]
  rw [he]
  linarith only [hj,hu,mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ K^(base/3))]

lemma condition_room (h : Room K a B) (ha : a ≤ base/100)
    (hq : 0 ≤ q) (hq' : q ≤ B) (ht : 0 < τ) (hQ : 0 < Q)
    (hl : log (2*Q/(τ/2)) ≤ B) :
    Q * (exp (-(K^(base/3))) + q * exp (-(K^(base/2)))) ≤ τ/4 := by
  have hb := base_positive
  have hk : 0 < K := by linarith [h.two]
  have hu := rpow_le_rpow_of_exponent_le (by linarith [h.two] : 1 ≤ K)
    (show base/3 ≤ base/2 by linarith)
  have he : exp (-(K^(base/2))) ≤ exp (-(K^(base/3))) := exp_le_exp.mpr (neg_le_neg hu)
  have hc : 2*Q/(τ/2) * (q+1) ≤ exp (K^(base/3)) := by
    rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity)]
    linarith only [hl,hq',h.four,log_le_sub_one_of_pos (by linarith : 0 < q+1),
      h.ge (show a/64 ≤ base/3 by linarith)]
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hq))
    hQ.le).trans
  rw [exp_neg,← one_add_mul,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have heq : Q * (1+q) = τ/4 * (2*Q/(τ/2)*(q+1)) := by field_simp; ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

end LogRank.ScalePrice
end

-- LogRank.ScalePrice.Margins
noncomputable section
namespace LogRank.ScalePrice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer ScaleCuts ScaleAssemble

variable {K D R p q ξ τ c A C α B a d κ Q : ℝ} {L Lp Lr Lt : ℕ}

lemma rate_pos (hα : 0 < α) : 0 < gaugeRate α := by
  unfold gaugeRate
  positivity

lemma Space.budget (h : Space D p q ξ τ (gaugeRate α) Q B)
    (hroom : Room K (gaugeRate α) B) (hα : 0 < α) (ha : gaugeRate α ≤ base/100)
    (hd : 1 ≤ D) (hq : 4 ≤ Q) (hr : B^Lr ≤ log K) :
    ScaleWeight.Budget K (gaugeRate α) base B D Q (K^α) Lr := by
  have hk : 1 ≤ K := by linarith only [hroom.two]
  refine ⟨hroom,?_,?_,hd,h.dim,hq,h.op,one_le_rpow hk hα.le,?_,?_⟩
  · norm_num [base] at ha
    linarith only [ha]
  · linarith only [ha,base_positive]
  · apply rpow_le_rpow_of_exponent_le hk
    unfold gaugeRate
    linarith only [hα]
  · apply le_trans _ hr
    apply pow_le_pow_left₀ _ h.reg
    exact add_nonneg (add_nonneg (add_nonneg (by norm_num) (log_nonneg (by norm_num)))
      (log_nonneg (by linarith only [hd]))) (one_div_pos.mpr hroom.pos).le

lemma Data.margins (h : Data D R p q ξ τ)
    (hα : 0 < α) (ha : gaugeRate α ≤ base/100) (hc : 11*gaugeRate α ≤ c*base)
    (hA : 0 ≤ A) (hC : sufficient A ≤ C) (hk : 2 ≤ K)
    (hb : factor (gaugeRate α) C * size D R p q ξ τ ^ 2 ≤ B)
    (h16 : B^16 ≤ log K) (hr : B^Lr ≤ log K) (hp : B^Lp ≤ log K) (ht : B^Lt ≤ log K) :
    Margins K D R p q ξ τ α c A B (target D R p q ξ τ C) (tolerance D R p q ξ τ C)
      (enlarged R (tolerance D R p q ξ τ C) q) Lr Lp Lt := by
  have hlarge := sufficient_nonneg hA hC
  have h₀ : 0 ≤ C := by linarith only [hlarge]
  have hh := h.space (rate_pos hα) hlarge hb
  have hroom : Room K (gaugeRate α) B := ⟨hk,rate_pos hα,hh.four,hh.inv,h16⟩
  obtain ⟨h₁,h₂,h₃⟩ := all_costs h.op h.qnn (h.small_pos C) (h.small_le h₀)
  have hQ := h.op.trans h₃
  have hQ' := h.enlarged_pos C
  refine ⟨hh.budget hroom hα ha h.dim hQ hr,h₃,h.tpos,h.tle,h.xpos,h.xle,
    h.positive _,h.small_pos _,h.small_le h₀,h₁,h₂,h.small_first h₀,h.small_loss C,?_,?_,
    gauge_room hroom h.qnn hh.count hc,condition_room hroom ha h.qnn hh.count h.tpos hQ' hh.cond,
    compose_room hroom ha,h.accuracy hA hC⟩
  · exact (pow_le_pow_left₀ (by linarith only [h.dim,h.qnn]) hh.prod _).trans hp
  · apply le_trans _ ht
    apply pow_le_pow_left₀ _ hh.trans
    have hl := log_nonneg (show 1 ≤ 2 * enlarged R (tolerance D R p q ξ τ C) q / (τ/2) from
      (one_le_div (by linarith only [h.tpos])).mpr (by linarith only [hQ,h.tle]))
    linarith only [h.dim,h.pnn,h.qnn,one_div_pos.mpr base_positive,
      one_div_pos.mpr (show 0 < ξ/1000 by linarith only [h.xpos]),hl]

end LogRank.ScalePrice
end

-- LogRank.ScalePrice.Extract
noncomputable section
namespace LogRank.ScalePrice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer ScaleCuts ScaleAssemble

variable {K D R p q ξ τ c A C α B a d κ Q : ℝ} {L Lp Lr Lt : ℕ}

theorem extraction (h : Transfer c A Lt) (hA : 0 ≤ A) (hC : sufficient A ≤ C)
    (hα : 0 < α) (ha : gaugeRate α ≤ base/100) (hc : 11*gaugeRate α ≤ c*base) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → Extract α C L := by
  obtain ⟨Lr,hr⟩ := regularization
  obtain ⟨Lp,hp⟩ := ScaleProduct.regular_products
  obtain ⟨L₀,h₀⟩ := exponent (rate_pos hα) (sufficient_nonneg hA hC) Lr Lp Lt
  refine ⟨L₀,?_⟩
  intro L hl X V U I J _ _ _ _ _ W S _ _ K D R ξ τ hk hd hR hx hx' ht ht' hsize
    hv hu hi μ F N M v u w t hF hN hM hs hreg hdisc
  have hh : Data D R (Fintype.card I) (Fintype.card J) ξ τ :=
    ⟨hd,hR,by positivity,by positivity,hx,hx',ht,ht'⟩
  obtain ⟨B,hb,h16,hr',hp',ht''⟩ := h₀ L hl hh.size_low hsize
  have hm := hh.margins hα ha hc hA hC hk hb h16 hr' hp' ht''
  exact extract_point hm hr hp (ScaleJoin.joined h) hv hu hi
    ⟨by linarith only [hR],hF⟩ hN hM hs hreg hdisc

end LogRank.ScalePrice
end

-- LogRank.ScalePrice.Main
noncomputable section
namespace LogRank.ScalePrice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer ScaleCuts ScaleAssemble

variable {K D R p q ξ τ c A C α B a d κ Q : ℝ} {L Lp Lr Lt : ℕ}

lemma choose_rate (hc : 0 < c) :
    ∃ α, 0 < α ∧ gaugeRate α ≤ base/100 ∧ 11*gaugeRate α ≤ c*base := by
  have := base_positive
  let b := min (base/100) (c*base/11)
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  refine ⟨b/10^9,by positivity,?_⟩
  rw [show gaugeRate (b/10^9) = b by unfold gaugeRate; ring]
  exact ⟨min_le_left _ _,by unfold b; linarith only [min_le_right (base/100) (c*base/11)]⟩

theorem estimates {E : ℝ} {Ll : ℕ}
    (h : Transfer c A Lt) (hc : 0 < c) (hA : 0 ≤ A)
    (hl : LinearTransfer E Ll) (hE : 0 ≤ E) :
    ∃ (α C : ℝ) (L : ℕ), Estimates α C L := by
  obtain ⟨α,hα,ha,hg⟩ := choose_rate hc
  obtain ⟨P,l,hP,hn,hp⟩ := pencils hl hE
  let C := max P (sufficient A)
  have he : P ≤ C := le_max_left _ _
  obtain ⟨m,hm⟩ := extraction h hA (show sufficient A ≤ C from le_max_right _ _) hα ha hg
  exact ⟨α,C,max l m,hα,ha,hP.trans he,hn.trans (le_max_left _ _),
    hm _ (le_max_right _ _),hp he (le_max_left _ _)⟩

end LogRank.ScalePrice
end

-- LogRank.ScalePrice.Complete
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer

theorem all_estimates : ∃ (α C : ℝ) (L : ℕ), Estimates α C L := by
  obtain ⟨c,hc,_,A,hA,L,hp,hl⟩ := transfer
  exact ScalePrice.estimates hp hc (zero_le_one.trans hA) hl (zero_le_one.trans hA)

theorem extract : ∃ (α C : ℝ) (L : ℕ),
    0 < α ∧ gaugeRate α ≤ base/100 ∧ 1 ≤ C ∧ 1 ≤ L ∧ Extract α C L := by
  obtain ⟨α,C,L,ha,hg,hC,hL,he,_⟩ := all_estimates
  exact ⟨α,C,L,ha,hg,hC,hL,he⟩

end LogRank.ScaleCuts
end

-- LogRank.TangentQuantum.Main
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

theorem tangent {C : ℝ} {n : ℕ} (hc : 1 ≤ C) (hop : Operator C n) :
    Tangent (2*C) (level n) := by
  intro X U P _ _ _ μ u p K D e σ b T δ m hk hd he he' hσ _ hb ht hδ hδ' hm hbm hsize h
  have hm' : 1 ≤ m := Nat.one_le_cast.mp ((one_le_pow₀ hb).trans hbm)
  have hh : Budget K D e σ b T δ m n :=
    ⟨⟨hk,hd,he,he',hm',ht,hδ,hδ'⟩,hσ,hb,hbm,hm,hsize⟩
  exact hh.produce hc hop u p h

theorem quantum : ∃ (C : ℝ) (L : ℕ), 1 ≤ C ∧ 1 ≤ L ∧ Tangent C L ∧ Rotations L := by
  obtain ⟨_,C,n,_,_,hc,_,_,_,hop,_⟩ := ScaleCuts.all_estimates
  exact ⟨2*C,level n,by linarith,le_trans (by decide) (level_large n),tangent hc hop,
    rotations (level_large n)⟩

end LogRank.TangentQuantum
end

-- LogRank.TangentCoarse.Conditional
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentArity TangentOptimize

theorem search_from
    (hi : ∃ B H A : ℕ, 1 ≤ B ∧ 1 ≤ H ∧ 1 ≤ A ∧ Inverse B H A ∧ SmallInverse B H A)
    (ho : ∃ n : ℕ, 1 ≤ n ∧ Optimize n ∧ Prepare n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ L B H : ℕ, Search C L B H := by
  obtain ⟨B,H,A,hB,_,hA,_,inv⟩ := hi
  obtain ⟨N,_,opt,prep⟩ := ho
  obtain ⟨G,reg⟩ := ScaleTransfer.regularization
  obtain ⟨C,L,hC,_,tan,_⟩ := TangentQuantum.quantum
  obtain ⟨B',H',h⟩ := calibrated_search
    ⟨B,H,A,N,G,C,L,hB,hA,hC,inv,opt,prep,reg,tan⟩
  exact ⟨C,hC,L,B',H',h⟩

end LogRank.TangentCoarse
end

-- LogRank.TangentArity.Inspect
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {Z Y V : Type} [Fintype Z] [Fintype Y] [Fintype V]
  [DecidableEq Z] {P : ℝ}

def exchange (Z Y : Type) : Equiv.Perm (Z × Z × Y) where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def inspect (T : Matrix (Z × Y) V ℝ) : Mat (Z × V) :=
  ((1 : Mat Z) ⊗ₖ Tᵀ) * push (exchange Z Y) * ((1 : Mat Z) ⊗ₖ T)

lemma inspect_op {T : Matrix (Z × Y) V ℝ} (h : Op T P) :
    Op (inspect T) (P^2) := by
  simpa only [inspect,one_mul,sq] using
    ((((Op.one Z).kron h.transpose).on_right (Op.push (exchange Z Y).injective)).comp
      ((Op.one Z).kron h))

variable (T : Matrix (Z × Y) V ℝ)

def block (v : V → ℝ) := asMat (T *ᵥ v)

def detector (v : V → ℝ) : Matrix (Z × V) Z ℝ :=
  Matrix.of fun ib j => ∑ y, block T v ib.1 y * T (j,y) ib.2

lemma inspect_act (z : Z → ℝ) (v : V → ℝ) :
    inspect T *ᵥ prodVec z v = detector T v *ᵥ z := by
  rw [inspect,← mulVec_mulVec,← mulVec_mulVec,kron_prodVec,Matrix.one_mulVec]
  funext i
  rw [mulVec_apply,dotProduct,Fintype.sum_prod_type,mulVec_apply,dotProduct]
  rw [sum_eq_single i.1]
  · simp only [Matrix.row_apply,kron_entry,Matrix.one_apply_eq,one_mul,
      push_apply,prodVec,transpose_apply,detector,of_apply,block,asMat,Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun j _ => sum_congr rfl fun y _ => ?_
    change T (j,y) i.2 * (z j * (T *ᵥ v) (i.1,y)) = _
    ring
  · intro j _ h
    simp [h.symm]
  · simp

omit [DecidableEq Z] in
lemma detector_dot (z : Z → ℝ) (v : V → ℝ) :
    prodVec z v ⬝ᵥ (detector T v *ᵥ z) = vnorm ((block T v)ᵀ *ᵥ z)^2 := by
  have hw (i : Z) :
      v ⬝ᵥ (fun b => (detector T v *ᵥ z) (i,b)) =
        (block T v *ᵥ ((block T v)ᵀ *ᵥ z)) i := by
    simp only [dotProduct,mulVec_apply,Matrix.row_apply,detector,of_apply,
      transpose_apply,Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [block,asMat,of_apply,of_apply,mulVec_apply T _ (j,y),dotProduct]
    simp only [Matrix.row_apply,Finset.sum_mul,Finset.mul_sum]
    exact sum_congr rfl fun b _ => by ring
  rw [vnorm_sq,← mv_dot]
  conv_lhs => rw [dotProduct,Fintype.sum_prod_type]
  conv_rhs => rw [dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [← hw i,dotProduct,mul_sum]
  exact sum_congr rfl fun b _ => by rw [prodVec,mul_assoc]

omit [DecidableEq Z] in
lemma detector_op {T : Matrix (Z × Y) V ℝ} (h : Op T P) {v : V → ℝ}
    (hv : vnorm v ≤ 1) : Op (detector T v) (P^2) := by
  refine ⟨sq_nonneg _,fun z => ?_⟩
  rw [← inspect_act]
  refine (inspect_op h).eval ?_
  rw [vnorm_prod]
  exact mul_le_of_le_one_right (vnorm_nn _) hv

def rowMap (y : Y → ℝ) : Matrix Z V ℝ :=
  Matrix.of fun j b => ∑ i, y i * T (j,i) b

def RowCap (r : ℝ) : Prop :=
  ∀ y, hs2 (rowMap T y) ≤ r * (y ⬝ᵥ y)

omit [DecidableEq Z] in
lemma detector_hs (v : V → ℝ) :
    hs2 (detector T v) = ∑ i, hs2 (rowMap T ((block T v) i)) := by
  simp only [hs2,detector,rowMap,of_apply,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_comm

omit [DecidableEq Z] in
lemma RowCap.detector_bound {T : Matrix (Z × Y) V ℝ} {r : ℝ}
    (h : RowCap T r) (hr : 0 ≤ r) (ht : Op T P)
    {v : V → ℝ} (hv : v ⬝ᵥ v = 1) : hs2 (detector T v) ≤ r * P^2 := by
  rw [detector_hs]
  refine (sum_le_sum fun i _ => h ((block T v) i)).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hr
  have hs := ht.quad v
  rw [hv,mul_one,← asMat_cost] at hs
  simpa only [block,dot_sq,hs2] using hs

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Regular
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V Y : Type} [Fintype X] [Fintype V] [Fintype Y] {μ ν : Law X}
  {a : Signal μ V} {k D P α : ℝ} {A : Matrix Y V ℝ}

lemma norm_unit (a : Signal μ V) (x : X) (hx : 0 < μ x) :
    vnorm (a.v x) = 1 := by rw [vnorm,a.unit x hx,sqrt_one]

lemma unit (a : Signal μ V) : Bdd μ a.v 1 :=
  fun x hx => (norm_unit a x hx).le

lemma cap [DecidableEq V] (h : Scalar μ k α a.v) :
    a.ensemble.Cap 2 1 (k^α) := by
  intro F hf t ht
  rw [neg_one_mul]
  refine (μ.prob_mono ?_).trans (h F (effect_norm hf) t ht)
  intro x hx
  exact (lt_sub_iff_add_lt'.mpr hx).trans_le (le_abs_self _)

lemma small_gram (h : Op A 1) : Small (Aᵀ * A) :=
  (h.transpose.on_left h).small

lemma normalize (h : Op A P) (hp : 0 < P) :
    Op (P⁻¹ • A) 1 := (h.scale (inv_pos.mpr hp).le).mono (inv_mul_cancel₀ hp.ne').le

lemma normalize_quad (A : Matrix Y V ℝ) (hp : 0 < P) (v : V → ℝ) :
    vnorm (A *ᵥ v)^2 = P^2 * quad ((P⁻¹ • A)ᵀ * (P⁻¹ • A)) v := by
  rw [quad_gram,smul_mulVec,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,vnorm_sq]
  field_simp

lemma stable (hk : 2 ≤ k) (hl : 384 ≤ log k)
    (h : Scalar μ k 1 a.v) (ht : Change μ ν (k^(1/2:ℝ)))
    (hA : Op A P) (hp : 0 < P) :
    ν.E (fun x => vnorm (A *ᵥ a.v x)^2) ≤
      μ.E (fun x => vnorm (A *ᵥ a.v x)^2) + P^2*(2*k^(-(1/6:ℝ))) := by
  have hh := small_gram (normalize hA hp)
  have he := (h _ hh).stable (fun x hx => (TangentShift.bounded_quad hh
    (unit a x hx)).trans (by norm_num : (1:ℝ) ≤ 4)) hk
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) (by norm_num; exact hl)
    (by rw [show (1:ℝ)-1/2 = 1/2 by ring]; exact ht)
  rw [show (-(1/2)/3:ℝ) = -(1/6) by ring] at he
  simp_rw [normalize_quad A hp,Law.E_mul_left]
  rw [← mul_add,add_comm (μ.E _)]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (le_trans (le_abs_self _) he))
    (sq_nonneg _)

lemma norm_tail (h : Scalar μ k 1 a.v) (hA : Op A P) (hp : 0 < P)
    {δ : ℝ} (hd : 0 < δ) :
    μ.prob (fun x => μ.E (fun y => vnorm (A *ᵥ a.v y)^2) + δ < vnorm (A *ᵥ a.v x)^2) ≤
      2*exp (-k * (δ/P^2)^2) := by
  have hh := h _ (small_gram (normalize hA hp)) _ (div_pos hd (pow_pos hp 2))
  rw [rpow_one] at hh
  refine (μ.prob_mono ?_).trans hh
  intro x hx
  simp_rw [normalize_quad A hp,Law.E_mul_left] at hx
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  rw [div_lt_iff₀' (pow_pos hp _),mul_sub]
  exact lt_sub_iff_add_lt'.mpr hx

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Hit
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {Z Y V R : Type} [Fintype Z] [Fintype Y] [Fintype V] [Fintype R]
  {T : Matrix (Z × Y) V ℝ} {v : V → ℝ} {z : Z → ℝ} {δ : ℝ}

def Hit (T : Matrix (Z × Y) V ℝ) (δ : ℝ) (v : V → ℝ) (z : Z → ℝ) : Prop :=
  ∃ (y : Y → ℝ) (t : ℝ), vnorm y ≤ 1 ∧ δ ≤ t ∧ block T v *ᵥ y = t • z

lemma witness (hd : 0 < δ) (h : ¬Op (block T v) δ) :
    ∃ z : Z → ℝ, z ⬝ᵥ z = 1 ∧ Hit T δ v z := by
  have he : ∃ y, vnorm y ≤ 1 ∧ δ < vnorm (block T v *ᵥ y) := by
    by_contra! hn
    refine h ⟨hd.le,fun u => ?_⟩
    obtain ⟨y,hy,he⟩ := unit_direction u
    conv_lhs => rw [he,mulVec_smul,vnorm_scale,abs_of_nonneg (vnorm_nn _),mul_comm]
    exact mul_le_mul_of_nonneg_right (hn y hy) (vnorm_nn _)
  obtain ⟨y,hy,ht⟩ := he
  let w := block T v *ᵥ y
  have hw : 0 < vnorm w := hd.trans ht
  let z := (vnorm w)⁻¹ • w
  have hz : vnorm z = 1 := by
    rw [show z = _ from rfl,vnorm_scale,abs_of_pos (inv_pos.mpr hw),inv_mul_cancel₀ hw.ne']
  refine ⟨z,by rw [← vnorm_sq,hz,one_pow],y,vnorm w,hy,ht.le,?_⟩
  exact (smul_inv_smul₀ hw.ne' w).symm

lemma Hit.detected (h : Hit T δ v z) (hz : z ⬝ᵥ z = 1) :
    δ ≤ vnorm ((block T v)ᵀ *ᵥ z) := by
  obtain ⟨y,t,hy,ht,he⟩ := h
  have hw : z ⬝ᵥ (block T v *ᵥ y) = t := by
    rw [he,dotProduct_smul,smul_eq_mul,hz,mul_one]
  rw [mv_dot] at hw
  rw [← hw] at ht
  exact ht.trans ((le_abs_self _).trans ((dot_bound _ _).trans
    (mul_le_of_le_one_right (vnorm_nn _) hy)))

lemma Hit.success [DecidableEq Z] (h : Hit T δ v z) (hd : 0 < δ) (hz : z ⬝ᵥ z = 1)
    (hv : v ⬝ᵥ v = 1) :
    δ^4 ≤ vnorm (inspect T *ᵥ prodVec z v)^2 := by
  have hp : vnorm (prodVec z v) = 1 := by rw [vnorm_prod,vnorm,vnorm,hz,hv,sqrt_one,one_mul]
  have hw := pow_le_pow_left₀ hd.le (h.detected hz) 2
  rw [inspect_act]
  rw [← detector_dot] at hw
  have he := hw.trans ((le_abs_self _).trans (dot_bound _ _))
  rw [hp,one_mul] at he
  rw [show 4 = 2*2 by norm_num,pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) he 2

lemma hs_action (D : Matrix R Y ℝ) {u : Y → ℝ} (hu : vnorm u ≤ 1) :
    vnorm (D *ᵥ u)^2 ≤ hs2 D := by
  rw [vnorm_sq,dot_sq,hs2]
  refine sum_le_sum fun i _ => ?_
  simp only [mulVec_apply,← dot_sq]
  have hv := dot_cs (D i) u
  rw [← vnorm_sq u] at hv
  exact hv.trans (mul_le_of_le_one_right (dot_nn _) (pow_le_one₀ (vnorm_nn _) hu))

lemma Hit.image (h : Hit T δ v z) (hd : 0 < δ) (D : Matrix R Z ℝ) :
    δ^2 * vnorm (D *ᵥ z)^2 ≤ hs2 (D * block T v) := by
  obtain ⟨y,t,hy,ht,he⟩ := h
  have hv := hs_action (D * block T v) hy
  rw [← mulVec_mulVec,he,mulVec_smul,vnorm_scale,mul_pow,sq_abs] at hv
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le ht 2) (sq_nonneg _)).trans hv

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Flat
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V Z Y W : Type} [Fintype X] [Fintype V] [Fintype Z] [Fintype Y] [Fintype W]
  {μ ν : Law X} {a : Signal μ V} {T : Matrix (Z × Y) V ℝ}
  {k P c r δ : ℝ}

def Flat (a : Signal μ V) (T : Matrix (Z × Y) V ℝ) (c : ℝ) : Prop :=
  ∀ z, μ.E (fun x => vnorm ((block T (a.v x))ᵀ *ᵥ z)^2) ≤ c*(z ⬝ᵥ z)

lemma Flat.image (h : Flat a T c) (D : Matrix W Z ℝ) :
    μ.E (fun x => hs2 (D * block T (a.v x))) ≤ c * hs2 D := by
  have he {M : Matrix W Y ℝ} : hs2 M = ∑ i, M i ⬝ᵥ M i := by simp [hs2,dot_sq]
  have hf (x : X) (i : W) :
      (D * block T (a.v x)) i = (block T (a.v x))ᵀ *ᵥ (D i) := by
    rw [mulVec_transpose]
    rfl
  simp_rw [he,hf,← vnorm_sq]
  rw [Law.E_sum]
  refine (sum_le_sum fun i _ => h (D i)).trans (le_of_eq ?_)
  simp only [← Finset.mul_sum,hs2,dot_sq]

lemma Flat.lift (h : Flat a T c) (D : Matrix W Z ℝ) :
    μ.E (fun x => vnorm (((D ⊗ₖ (1:Mat Y)) * T) *ᵥ a.v x)^2) ≤ c*hs2 D := by
  simpa only [← mulVec_mulVec,vnorm_sq,← asMat_cost,asMat_mul,transpose_one,
    Matrix.mul_one,block] using h.image D

lemma Flat.shift (h : Flat a T c)
    (hk : 2 ≤ k) (hl : 384 ≤ log k) (hc : Scalar μ k 1 a.v)
    (ht : Change μ ν (k^(1/2:ℝ))) (hT : Op T P) (hp : 0 < P)
    {D : Matrix W Z ℝ} (hD : Op D (P^2)) :
    ν.E (fun x => hs2 (D * block T (a.v x))) ≤
      c*hs2 D + P^6*(2*k^(-(1/6:ℝ))) := by
  have hd := ((hD.kron (Op.one Y)).comp hT).mono
    (show P^2*1*P ≤ P^3 by exact le_of_eq (by ring))
  have he := stable hk hl hc ht hd (by positivity)
  have hh := he.trans (add_le_add (h.lift D) le_rfl)
  simpa only [← mulVec_mulVec,vnorm_sq,← asMat_cost,asMat_mul,transpose_one,
    Matrix.mul_one,block,← pow_mul,show 3*2 = 6 by decide] using hh

theorem Flat.independent [DecidableEq Z] (h : Flat a T c)
    (hk : 2 ≤ k) (hl : 384 ≤ log k) (hc : Scalar μ k 1 a.v)
    (ht : Change μ ν (k^(1/2:ℝ))) (hT : Op T P) (hp : 0 < P)
    (hR : RowCap T r) (hr : 0 ≤ r) (hn : 0 ≤ c) (hd : 0 < δ)
    (b : Signal ν Z) (hb : ∀ x, 0 < ν x → Hit T δ (a.v x) (b.v x))
    {v : V → ℝ} (hv : v ⬝ᵥ v = 1) :
    δ^2 * ν.E (fun x => vnorm (inspect T *ᵥ prodVec (b.v x) v)^2) ≤
      c * (r * P^2) + P^6*(2*k^(-(1/6:ℝ))) := by
  have hw : vnorm v ≤ 1 := by rw [vnorm,hv,sqrt_one]
  refine le_trans ?_ ((h.shift hk hl hc ht hT hp (detector_op hT hw)).trans ?_)
  · rw [← Law.E_mul_left]
    refine ν.E_mono fun x hx => ?_
    rw [inspect_act]
    exact (hb x hx).image hd _
  exact add_le_add (mul_le_mul_of_nonneg_left (hR.detector_bound hr hT hv) hn) le_rfl

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.High
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {V : Type} [Fintype V] [DecidableEq V] {F : Mat V} {c : ℝ}

structure High (F : Mat V) (c : ℝ) where
  Q : Mat V
  symm : Qᵀ = Q
  square : Q*Q = Q
  lower : Dom (c • Q) F
  upper : Dom ((1-Q) * F * (1-Q)) (c • (1 : Mat V))
  contract : Dom (Q * F * Q) F
  factor : ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (U : Matrix V I ℝ), Uᵀ * U = 1 ∧ Q = U * Uᵀ

namespace High

lemma factor_iff (e : Frame V) (s : Finset V) :
    ∃ U : Matrix V s ℝ, Uᵀ * U = 1 ∧
      e.op (fun i => if i ∈ s then 1 else 0) = U*Uᵀ := by
  let T := push ((↑) : s → V)
  have he : T*Tᵀ = diagonal (fun i => if i ∈ s then (1:ℝ) else 0) := by
    ext i j
    by_cases hi : i ∈ s
    · let k : s := ⟨i,hi⟩
      rw [Matrix.mul_apply,sum_eq_single k]
      · simp [T,push,k,diagonal_apply,hi,eq_comm]
      · intro l _ hl
        have hn : (l:V) ≠ i := fun h => hl (Subtype.ext h)
        simp [T,push,hn]
      · simp
    · have hn : ∀ l : s, (l:V) ≠ i := fun l h => hi (h ▸ l.property)
      simp [T,Matrix.mul_apply,push,hn,diagonal_apply,hi]
  refine ⟨e.U*T,?_,?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc e.Uᵀ,e.left,Matrix.one_mul]
    exact push_gram Subtype.val_injective
  · rw [Frame.op,← he,transpose_mul]
    simp only [Matrix.mul_assoc]

def make (h : F.PosSemidef) (hc : 0 ≤ c) : High F c := by
  let e := frame h.isHermitian
  let s := univ.filter fun i => c < h.isHermitian.eigenvalues i
  let f : V → ℝ := fun i => if i ∈ s then 1 else 0
  have he : e.op h.isHermitian.eigenvalues = F := spectral _
  refine ⟨e.op f,e.op_symm _,?_,?_,?_,?_,?_⟩
  · rw [e.op_mul]
    congr 1
    ext i
    unfold f
    split <;> simp
  · rw [e.op_scale,← he]
    refine e.op_dom fun i => ?_
    by_cases hi : i ∈ s
    · simpa [f,hi] using (mem_filter.mp hi).2.le
    · simpa [f,hi] using spectral_nn h i
  · rw [← e.op_one,e.op_sub,e.op_scale,← he,e.op_mul,e.op_mul]
    refine e.op_dom fun i => ?_
    by_cases hi : i ∈ s
    · simpa [f,hi] using hc
    · have hl : h.isHermitian.eigenvalues i ≤ c :=
        le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
      simpa [f,hi] using hl
  · rw [← he,e.op_mul,e.op_mul]
    refine e.op_dom fun i => ?_
    by_cases hi : i ∈ s
    · simp [f,hi]
    · simpa [f,hi] using spectral_nn h i
  · exact ⟨s,inferInstance,inferInstance,factor_iff e s⟩

variable (h : High F c)

lemma project_op {Q : Mat V} (hs : Qᵀ = Q) (hq : Q*Q = Q) : Op Q 1 := by
  refine Op.of_small fun v => ?_
  have ht : Qᵀ * (1-Q) = 0 := by rw [hs,Matrix.mul_sub,Matrix.mul_one,hq,sub_self]
  have hz : (Q *ᵥ v) ⬝ᵥ ((1-Q) *ᵥ v) = 0 := by
    rw [← hs,← mv_dot Q,hs,mulVec_mulVec,show Q * (1-Q) = 0 by rwa [hs] at ht,zero_mulVec,dotProduct_zero]
  have hh := dot_nn ((1-Q) *ᵥ v)
  rw [sub_mulVec,one_mulVec,dotProduct_sub] at hz
  rw [sub_mulVec,one_mulVec,dot_sub_sq,dotProduct_comm v (Q *ᵥ v)] at hh
  linarith

lemma op : Op h.Q 1 := project_op h.symm h.square

lemma comp_op : Op (1-h.Q) 1 := by
  apply project_op
  · rw [transpose_sub,transpose_one,h.symm]
  · rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h.square,sub_self,sub_zero]

lemma budget :
    ∃ (I : Type) (_ : Fintype I) (U : Matrix V I ℝ), Op U 1 ∧ h.Q = U * Uᵀ ∧
      c * (Fintype.card I:ℝ) ≤ F.trace := by
  obtain ⟨I,fI,dI,U,hU,he⟩ := h.factor
  refine ⟨I,fI,U,Op.of_small ?_,he,?_⟩
  · intro v
    rw [← quad_gram,hU,quad_one]
  · have hl := h.lower.trace_le
    simpa only [he,trace_smul,smul_eq_mul,trace_mul_comm U Uᵀ,hU,trace_one] using hl

end High
end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Front
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V Z Y W : Type} [Fintype X] [Fintype V] [Fintype Z] [Fintype Y] [Fintype W]
  {μ : Law X} {P c r : ℝ} (a : Signal μ V) (T : Matrix (Z × Y) V ℝ)

def front : Mat Z :=
  ∑ x, μ x • (block T (a.v x) * (block T (a.v x))ᵀ)

omit [Fintype Z] in
lemma front_psd : (front a T).PosSemidef := by
  refine posSemidef_sum _ fun x _ => ?_
  exact (by simpa only [transpose_transpose] using
    gram_psd (block T (a.v x))ᵀ : (block T (a.v x) * (block T (a.v x))ᵀ).PosSemidef).smul
      (μ.nn x)

lemma front_quad (z : Z → ℝ) :
    quad (front a T) z = μ.E (fun x => vnorm ((block T (a.v x))ᵀ *ᵥ z)^2) := by
  simp only [front,quad_sum,Law.E]
  refine sum_congr rfl fun x _ => ?_
  rw [quad_smul,vnorm_sq,← quad_gram,transpose_transpose]

lemma flat_iff [DecidableEq Z] : Flat a T c ↔ Dom (front a T) (c • (1:Mat Z)) := by
  simp only [Flat,Dom,front_quad,quad_smul,quad_one]

lemma front_image (A : Matrix W Z ℝ) :
    (Aᵀ * A * front a T).trace = μ.E (fun x => hs2 (A * block T (a.v x))) := by
  simp only [front,Matrix.mul_sum,trace_sum,Law.E]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,hs2_tr,transpose_mul]
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_cycle,← Matrix.mul_assoc]

lemma front_trace :
    (front a T).trace = μ.E (fun x => vnorm (T *ᵥ a.v x)^2) := by
  simp only [front,trace_sum,Law.E]
  exact sum_congr rfl fun x _ => by
    rw [trace_smul,smul_eq_mul,← hs2_trace,block,asMat_cost,vnorm_sq]

variable {T} {a}

lemma front_bound (h : Op T P) : (front a T).trace ≤ P^2 := by
  rw [front_trace]
  refine μ.E_le_of_forall_le fun x hx => ?_
  simpa only [vnorm_sq,a.unit x hx,mul_one] using h.quad (a.v x)

def project (A : Matrix W Z ℝ) (T : Matrix (Z × Y) V ℝ) :=
  (A ⊗ₖ (1:Mat Y))*T

omit [Fintype W] in
lemma project_block (A : Matrix W Z ℝ) (v : V → ℝ) :
    block (project A T) v = A * block T v := by
  rw [project,block,← mulVec_mulVec,asMat_mul,transpose_one,Matrix.mul_one,block]

omit [Fintype W] in
lemma project_front (A : Matrix W Z ℝ) :
    front a (project A T) = A * front a T * Aᵀ := by
  simp only [front,project_block,transpose_mul,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

lemma project_op {A : Matrix W Z ℝ} (ha : Op A 1) (ht : Op T P) :
    Op (project A T) P := by
  exact (ha.kron (Op.one Y) |>.mono (by norm_num : (1:ℝ)*1 ≤ 1)).on_left ht

lemma project_energy (A : Matrix W Z ℝ) :
    μ.E (fun x => vnorm (project A T *ᵥ a.v x)^2) =
      μ.E (fun x => hs2 (A * block T (a.v x))) := by
  rw [← front_trace,project_front,← front_image,trace_mul_cycle]

omit [Fintype V] [Fintype W] in
lemma project_row (A : Matrix W Z ℝ) (y : Y → ℝ) :
    rowMap (project A T) y = A * rowMap T y := by
  ext i b
  simp only [rowMap,of_apply,project,Matrix.mul_apply,Fintype.sum_prod_type,
    kron_entry,Matrix.one_apply,ite_mul,mul_ite,mul_zero,zero_mul,Finset.mul_sum]
  rw [sum_comm]
  simp [mul_left_comm]

lemma RowCap.project {A : Matrix W Z ℝ} (h : RowCap T r) (ha : Op A 1) :
    RowCap (Cut.project A T) r := by
  intro y
  rw [project_row]
  simpa only [one_pow,one_mul] using (ha.hs_left (rowMap T y)).trans
    (mul_le_mul_of_nonneg_left (h y) (sq_nonneg 1))

lemma High.flat [DecidableEq Z] (h : High (front a T) c) :
    Flat a (project (1-h.Q) T) c := by
  rw [flat_iff,project_front,transpose_sub,transpose_one,h.symm]
  exact h.upper

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Partial
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V I W Y : Type} [Fintype X] [Fintype V] [Fintype I] [Fintype W] [Fintype Y]
  [DecidableEq I] {μ : Law X} {P c r : ℝ} {a : Signal μ V}
  {T : Matrix ((I × W) × Y) V ℝ}

omit [Fintype I] [Fintype W] in
lemma lift_eq (H : Mat W) : (1 : Mat I) ⊗ₖ H = embedMat H := by
  ext i j
  simp [Matrix.one_apply,embedMat,ite_mul]

lemma ptr_dom {A B : Mat (I × W)} (h : Dom A B) : Dom (ptr A) (ptr B) := by
  intro x
  rw [quad_ptr,quad_ptr]
  exact sum_le_sum fun i _ => h _

omit [DecidableEq I] [Fintype W] in
lemma ptr_scale (F : Mat (I × W)) (a : ℝ) : ptr (a • F) = a • ptr F := by
  ext i j
  simp [ptr,Finset.mul_sum]

lemma ptr_project (H : Mat W) (w : W → ℝ) :
    quad (ptr (front a (project ((1:Mat I) ⊗ₖ H) T))) w =
      quad (ptr (front a T)) (Hᵀ *ᵥ w) := by
  rw [project_front,lift_eq,quad_ptr,quad_ptr]
  refine sum_congr rfl fun i _ => ?_
  rw [← PowersBlocks.Second.embed_apply,embed_transpose]
  exact (by simpa only [transpose_transpose] using
    quad_compress (embedMat H)ᵀ (front a T) (embedVec i w))

lemma ptr_energy (H : Mat W) :
    μ.E (fun x => vnorm (project ((1:Mat I) ⊗ₖ H) T *ᵥ a.v x)^2) =
      (Hᵀ * H * ptr (front a T)).trace := by
  rw [project_energy,← front_image,lift_eq,← embed_transpose,← embed_mul,trace_embed]

variable {Z : Type} [Fintype Z] [DecidableEq Z] {F : Mat Z}

lemma High.fix (h : High F c) (hc : 0 < c) (H : Mat Z)
    (hF : F * H = F) :
    h.Q * H = h.Q := by
  have hh (v : Z → ℝ) : h.Q *ᵥ ((1-H) *ᵥ v) = 0 := by
    have ht := h.lower ((1-H) *ᵥ v)
    have hz : quad F ((1-H) *ᵥ v) = 0 := by
      rw [quad,mulVec_mulVec,Matrix.mul_sub,Matrix.mul_one,hF,sub_self,zero_mulVec,dotProduct_zero]
    rw [quad_smul,hz] at ht
    apply dot_eq_zero.mp
    refine le_antisymm ?_ (dot_nn _)
    rw [← quad_gram,h.symm,h.square]
    exact nonpos_of_mul_nonpos_right ht hc
  refine sub_eq_zero.mp ?_
  apply Matrix.mulVec_injective
  ext v i
  have hz := congrFun (hh v) i
  rw [mulVec_mulVec,Matrix.mul_sub,Matrix.mul_one,sub_mulVec,Pi.sub_apply,Pi.zero_apply] at hz
  rw [sub_mulVec,Pi.sub_apply,zero_mulVec,Pi.zero_apply]
  linarith

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Compare
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open TangentStates

variable {X V Z Y W : Type} [Fintype X] [Fintype V] [Fintype Z] [Fintype Y] [Fintype W]
  [DecidableEq Z] [DecidableEq V] {μ ν : Law X}
  {a : Signal μ V} {T : Matrix (Z × Y) V ℝ}
  {k P c r δ M α : ℝ}

lemma compare (b : Signal μ Z) (a : Signal μ V) (D : Matrix W (Z × V) ℝ)
    (hD : Op D P) (hp : 0 < P)
    (h : Rare (b.prod a).ensemble.state (b.independent a).ensemble.state M α)
    (hi : μ.E (fun y => μ.E (fun x => vnorm (D *ᵥ prodVec (b.v x) (a.v y))^2)) ≤
      P^2 * (1/M)) :
    μ.E (fun x => vnorm (D *ᵥ prodVec (b.v x) (a.v x))^2) ≤ P^2 * M^(-α) := by
  let G := (P⁻¹ • D)ᵀ * (P⁻¹ • D)
  have hg : Contractive G := of_dom_one (gram_psd _) (fun v => by
    rw [quad_one]
    unfold G
    rw [quad_gram]
    exact (normalize hD hp).small _)
  simp_rw [normalize_quad D hp,Law.E_mul_left] at hi ⊢
  have ht : (G * (b.independent a).ensemble.state.A).trace ≤ 1/M := by
    rw [← (b.independent a).ensemble.mean_test]
    change (μ.samples Bool).E (fun w => quad G (prodVec (b.v (w true)) (a.v (w false)))) ≤ _
    rw [samples_bool μ (fun x y => quad G (prodVec (b.v x) (a.v y)))]
    exact le_of_mul_le_mul_left hi (pow_pos hp 2)
  have hw := h G hg ht
  rw [← (b.prod a).ensemble.mean_test] at hw
  exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)

def relaw (a : Signal μ V) (ht : Change μ ν c) : Signal ν V where
  v := a.v
  unit x hx := a.unit x ((show Shift μ ν c from ht).support hx)

theorem no_hits (h : Flat a T c)
    (hk : 2 ≤ k) (hl : 384 ≤ log k) (hc : Scalar μ k 1 a.v)
    (ht : Change μ ν (k^(1/2:ℝ))) (hT : Op T P) (hp : 0 < P)
    (hR : RowCap T r) (hr : 0 ≤ r) (hn : 0 ≤ c) (hd : 0 < δ)
    (b : Signal ν Z) (hb : ∀ x, 0 < ν x → Hit T δ (a.v x) (b.v x))
    (hrare : Rare (b.prod (relaw a ht)).ensemble.state
      (b.independent (relaw a ht)).ensemble.state M α)
    (hx : c*(r*P^2) + P^6*(2*k^(-(1/6:ℝ))) ≤ δ^2 * ((P^2)^2*(1/M)))
    (hy : (P^2)^2 * M^(-α) < δ^4) : False := by
  let u := relaw a ht
  have hhi (x) (hs : 0 < ν x) :
      δ^4 ≤ vnorm (inspect T *ᵥ prodVec (b.v x) (u.v x))^2 :=
    (hb x hs).success hd (b.unit _ hs) (u.unit _ hs)
  have hh := compare b u _ (inspect_op hT) (pow_pos hp 2) hrare
  refine (not_le_of_gt hy) ((ν.le_E_of_forall_le hhi).trans (hh ?_))
  refine ν.E_le_of_forall_le fun y hs => ?_
  exact le_of_mul_le_mul_left ((h.independent hk hl hc ht hT hp hR hr hn hd b hb
    (u.unit y hs)).trans hx) (pow_pos hd 2)

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Low
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open TangentStates

variable {X V Z Y : Type} [Fintype X] [Fintype V] [Fintype Z] [Fintype Y]
  {μ ν : Law X} {a : Signal μ V} {T : Matrix (Z × Y) V ℝ}
  {k P c r δ M D : ℝ} {L m : ℕ}

structure LowParams (V Z : Type) [Fintype V] [Fintype Z]
    (k P c r δ M D : ℝ) (L m : ℕ) : Prop where
  reg : RegBudget k D (1/16) (1/8) 1 L
  level : 384 ≤ log k
  count : 1 ≤ m
  left : (Fintype.card Z:ℝ) ≤ (k^(1/16:ℝ))^D
  right : (Fintype.card V:ℝ) ≤ (k^(1/16:ℝ))^(D*m)
  compare : exponent D ≤ log (k^(1/16:ℝ))
  scale : (2*(m:ℝ))^(exponent D) ≤ M
  budget : M ≤ (k^(1/16:ℝ))^(4*(D+1))
  error : c*(r*P^2) + P^6*(2*k^(-(1/6:ℝ))) ≤ δ^2 * ((P^2)^2*(1/M))
  threshold : (P^2)^2 * M^(-TangentStates.rate D) < δ^4
  mark : 0 < P
  positive : 0 < δ
  front : 0 ≤ c
  rows : 0 ≤ r

lemma level_lower (hk : 2 ≤ k) (hl : 384 ≤ log k) : 2 ≤ k^(1/16:ℝ) := by
  rw [rpow_def_of_pos (by linarith only [hk] : 0 < k)]
  exact le_trans (by linarith only [hl]) (add_one_le_exp _)

lemma double_cost (hk : 2 ≤ k) (hl : 384 ≤ log k) :
    k^(1/8:ℝ) + k^(1/8:ℝ) ≤ k^(1/2:ℝ) := by
  have hp : 0 < k := by linarith
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right (level_lower hk hl)
    (by positivity : 0 ≤ k^(1/8:ℝ))).trans ?_
  rw [← rpow_add hp]
  exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

lemma choose_hit (h : ∀ x, 0 < ν x → ¬ Op (block T (a.v x)) δ) (hd : 0 < δ) :
    ∃ b : Signal ν Z, ∀ x, 0 < ν x → Hit T δ (a.v x) (b.v x) := by
  have hw (x : X) : ∃ z, 0 < ν x → z ⬝ᵥ z = 1 ∧ Hit T δ (a.v x) z := by
    by_cases hx : 0 < ν x
    · obtain ⟨z,hz,hh⟩ := witness hd (h x hx)
      exact ⟨z,fun _ => ⟨hz,hh⟩⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose z hz using hw
  exact ⟨⟨z,fun x hx => (hz x hx).1⟩,fun x hx => (hz x hx).2⟩

theorem low (h : LowParams V Z k P c r δ M D L m) (hreg : Regularization L)
    (hc : Scalar μ k 1 a.v) (hT : Op T P) (hR : RowCap T r) (hF : Flat a T c) :
    μ.prob (fun x => ¬ Op (block T (a.v x)) δ) ≤ exp (-(k^(1/8:ℝ))) := by
  by_contra! hu
  obtain ⟨ν,hν,he⟩ := Shift.on_set hu.le
  obtain ⟨z,hz⟩ := choose_hit he h.positive
  have hh := level_lower h.reg.hK h.level
  have hx := h.left.trans (rpow_le_rpow (by positivity)
    (rpow_le_self_of_one_le (by linarith only [h.reg.hK]) (by norm_num)) (by linarith only [h.reg.hD]))
  obtain ⟨ρ,hρ,hs,_⟩ := refresh_one hreg h.reg le_rfl hx (unit z)
  have ht := hν.step hρ (double_cost h.reg.hK h.level)
  let b := relaw z hρ.change
  have hb (x : X) (hy : 0 < ρ x) : Hit T δ (a.v x) (b.v x) :=
    hz x (hρ.support hy)
  have hb' : b.ensemble.Cap 2 1 (k^(1/16:ℝ)) := cap hs
  exact no_hits hF h.reg.hK h.level hc ht.change hT h.mark hR h.rows h.front h.positive b hb
    (comparison _ _ h.reg.hD hh h.count h.compare h.left h.right hb' h.scale h.budget)
    h.error h.threshold

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Stages
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V I W Y : Type} [Fintype X] [Fintype V] [Fintype I] [Fintype W] [Fintype Y]
  [DecidableEq I] [DecidableEq W] {μ : Law X} {P c b r k D M δ t : ℝ} {a : Signal μ V}
  {T : Matrix ((I × W) × Y) V ℝ} {L m : ℕ}

def Coarse (a : Signal μ V) (T : Matrix ((I × W) × Y) V ℝ) (b δ : ℝ) : Prop :=
  ∀ H : Mat W, Op H 1 →
    μ.E (fun x => vnorm (project ((1:Mat I) ⊗ₖ H) T *ᵥ a.v x)^2) ≤
      b/2 * hs2 H + δ^2/4

def Kept (H : Mat W) : Mat (I × W) := (1:Mat I) ⊗ₖ (1-H)

def Traced (J : Mat (I × W)) (t : ℝ) : Prop :=
  Dom (ptr J) (t • (1:Mat W))

variable (H : High (ptr (front a T)) b)

lemma kept_symm : (Kept (I:=I) H.Q)ᵀ = Kept H.Q := by
  rw [Kept,lift_eq,← embed_transpose,transpose_sub,transpose_one,H.symm]

lemma kept_square : Kept (I:=I) H.Q * Kept H.Q = Kept H.Q := by
  rw [Kept,lift_eq,← embed_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    H.square,sub_self,sub_zero]

lemma kept_op : Op (Kept (I:=I) H.Q) 1 := High.project_op (kept_symm H) (kept_square H)

lemma discard_eq : 1 - Kept (I:=I) H.Q = (1:Mat I) ⊗ₖ H.Q := by
  rw [sub_eq_iff_eq_add',Kept,← kronecker_add,sub_add_cancel,one_kronecker_one]

lemma discard_mean (g : Coarse a T b δ) :
    μ.E (fun x => vnorm (project (1 - Kept (I:=I) H.Q) T *ᵥ a.v x)^2) ≤ δ^2/2 := by
  have hl := H.lower.pair (gram_psd H.Q)
  have hu := g H.Q H.op
  rw [hs2_tr,H.symm,H.square,ptr_energy,H.symm,H.square] at hu
  rw [H.symm,H.square,Matrix.smul_mul,H.square,trace_smul,smul_eq_mul,
    trace_mul_comm _ H.Q] at hl
  rw [discard_eq,ptr_energy,H.symm,H.square]
  linarith

lemma discard_prob (g : Coarse a T b δ) (hc : Scalar μ k 1 a.v)
    (hT : Op T P) (hp : 0 < P) (hd : 0 < δ) :
    μ.prob (fun x => δ < vnorm (project (1-Kept H.Q) T *ᵥ a.v x)) ≤
      2 * exp (-k*((δ^2/2)/P^2)^2) := by
  have hu : Op (1-Kept (I:=I) H.Q) 1 := by
    rw [discard_eq]
    simpa only [one_mul] using (Op.one I).kron H.op
  refine (μ.prob_mono ?_).trans (norm_tail hc (project_op hu hT) hp
    (by positivity : 0 < δ^2/2))
  intro x hx
  exact lt_of_le_of_lt (by linarith only [discard_mean H g] : _ ≤ δ^2)
    (sq_lt_sq' (by linarith only [hx,hd]) hx)

lemma kept_cap : Dom (ptr (front a (project (Kept H.Q) T))) (b • (1:Mat W)) := by
  intro w
  rw [Kept,ptr_project,transpose_sub,transpose_one,H.symm]
  have h := H.upper w
  have he := quad_compress (1-H.Q) (ptr (front a T)) w
  rw [transpose_sub,transpose_one,H.symm] at he
  rwa [he] at h

variable (J : High (front a (project (Kept H.Q) T)) c)

lemma traced (hc : 0 < c) (ht : b ≤ c*t) : Traced J.Q t := by
  have hd := (ptr_dom J.lower).trans (kept_cap H)
  rw [ptr_scale] at hd
  intro w
  have h := hd w
  rw [quad_smul,quad_smul,quad_one] at h
  rw [quad_smul,quad_one]
  apply le_of_mul_le_mul_left _ hc
  rw [← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right ht (dot_nn _))

lemma high_fix (hc : 0 < c) : J.Q * Kept H.Q = J.Q := by
  apply J.fix hc
  rw [project_front,kept_symm H,Matrix.mul_assoc _ (Kept H.Q),kept_square H]

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.SpectralCut
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V Z I W Y : Type} [Fintype X] [Fintype V] [Fintype Z] [Fintype I]
  [Fintype W] [Fintype Y] [DecidableEq I] [DecidableEq W] {μ : Law X}
  {P c b r k D M δ t : ℝ} {a : Signal μ V} {T : Matrix ((I × W) × Y) V ℝ} {L m : ℕ}

lemma block_op {A : Matrix (Z × Y) V ℝ} {v : V → ℝ} (h : vnorm (A *ᵥ v) ≤ δ) :
    Op (block A v) δ := by
  refine (Op.frob _).mono ?_
  simpa only [fnorm,block,asMat_cost,vnorm] using h

structure Window (J : Mat (I × W)) (t : ℝ) : Prop where
  op : Op J 1
  symm : Jᵀ = J
  square : J * J = J
  traced : Traced J t

lemma combine {J H : Mat (I × W)} (h : J * H = J) {v : V → ℝ}
    (hd : vnorm (project (1-H) T *ᵥ v) ≤ δ)
    (hl : Op (block (project (1-J) (project H T)) v) δ) :
    Op (block T v - block (project J T) v) (2*δ) := by
  have hs := (block_op hd).add hl
  rw [project_block,project_block,project_block,Matrix.sub_mul,Matrix.sub_mul,
    Matrix.one_mul,Matrix.one_mul,← Matrix.mul_assoc J,h] at hs
  rw [project_block,two_mul]
  convert hs using 1
  abel

theorem cut (h : LowParams V (I × W) k P c r δ M D L m)
    (hb : 0 ≤ b) (hc : 0 < c) (ht : b ≤ c*t) (hreg : Regularization L)
    (ha : Scalar μ k 1 a.v) (hT : Op T P) (hR : RowCap T r) (g : Coarse a T b δ) :
    ∃ J : Mat (I × W), Window J t ∧
      μ.prob (fun x => ¬ Op (block T (a.v x) - block (project J T) (a.v x)) (2*δ)) ≤
        2 * exp (-k*((δ^2/2)/P^2)^2) + exp (-(k^(1/8:ℝ))) := by
  let H := High.make (ptr_psd (front_psd a T)) hb
  let A := project (Kept H.Q) T
  let J := High.make (front_psd a A) hc.le
  have hp := project_op (kept_op H) hT
  have hh := project_op J.comp_op hp
  have hl := low h hreg ha hh ((hR.project (kept_op H)).project J.comp_op) J.flat
  have hd := discard_prob H g ha hT h.mark h.positive
  refine ⟨J.Q,⟨J.op,J.symm,J.square,traced H J hc ht⟩,
    (μ.prob_mono ?_).trans ((prob_union _ _ _).trans (add_le_add hd hl))⟩
  intro x hx
  refine or_iff_not_imp_left.mpr fun h₀ h₁ => hx ?_
  exact combine (high_fix H J hc) (le_of_not_gt h₀) h₁

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Adjoint
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {X I Z W : Type} [Fintype X] [Fintype I] [Fintype Z] [Fintype W]
  {μ : Law X} {t d b R : ℝ} {a : Signal μ I}

lemma iso_spread (h : a.ensemble.Isotropic 2) :
    Spread μ a.v (2/(Fintype.card I:ℝ)) := by
  rw [spread_iff]
  intro v
  rw [quad_smul,quad_one,div_mul_eq_mul_div]
  exact a.ensemble.iso_quad h _

lemma op_of_gram [DecidableEq W] {A : Matrix Z W ℝ} (h : Dom (Aᵀ*A) (t • (1:Mat W))) (hr : 0 ≤ R)
    (ht : t ≤ R^2) : Op A R := by
  refine ⟨hr,fun w => ?_⟩
  rw [vnorm_iff (mul_nonneg hr (vnorm_nn _)),mul_pow,vnorm_sq,← quad_gram]
  exact (h w).trans (by rw [quad_smul,quad_one]; exact mul_le_mul_of_nonneg_right ht (dot_nn _))

def reflect (A : Matrix Z (I × W) ℝ) : Matrix W (I × Z) ℝ :=
  Matrix.of fun w iz => A iz.2 (iz.1,w)

variable (A : Matrix Z (I × W) ℝ)

omit [Fintype W] in
lemma reflect_gram : reflect A * (reflect A)ᵀ = ptr (Aᵀ*A) := by
  ext i j
  simp only [reflect,ptr,Matrix.mul_apply,of_apply,Fintype.sum_prod_type,transpose_apply]

omit [Fintype W] in
lemma reflect_act (v : I → ℝ) (z : Z → ℝ) :
    reflect A *ᵥ prodVec v z = (asMat (Aᵀ *ᵥ z))ᵀ *ᵥ v := by
  ext i
  simp only [mulVec_apply,dotProduct,Matrix.row_apply,reflect,prodVec,Fintype.sum_prod_type,
    transpose_apply,asMat,of_apply,Finset.sum_mul]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

lemma reflect_slice (v : I → ℝ) :
    ScaleModel.slice (reflect A) v = (ScaleModel.slice A v)ᵀ := by
  ext i j
  rw [slice_entry,transpose_apply,slice_entry]
  rfl

variable {A}

lemma reflect_op [DecidableEq W] (h : Dom (ptr (Aᵀ*A)) (t • (1:Mat W))) (hr : 0 ≤ R)
    (ht : t ≤ R^2) : Op (reflect A) R := by
  rw [← transpose_transpose (reflect A)]
  apply Op.transpose
  exact op_of_gram (by rwa [transpose_transpose,reflect_gram]) hr ht

lemma reflect_scaled [DecidableEq W] (h : Dom (ptr (Aᵀ*A)) (t • (1:Mat W))) (hd : 0 ≤ d) (hr : 0 ≤ R)
    (ht : d*t ≤ R^2) : Op (√d • reflect A) R := by
  rw [← transpose_transpose (√d • reflect A)]
  apply Op.transpose
  have hu := h.scale hd
  rw [smul_smul] at hu
  apply op_of_gram _ hr ht
  rw [transpose_transpose,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,mul_self_sqrt hd,reflect_gram]
  exact hu

lemma reflect_mean (h : Op A 1) (hs : Spread μ a.v b)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (z : Z → ℝ) :
    μ.E (fun x => vnorm ((√d • reflect A) *ᵥ prodVec (a.v x) z)^2) ≤
      d * b * (z ⬝ᵥ z) := by
  simp only [smul_mulVec,vnorm_scale,abs_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt hd,
    reflect_act,Law.E_mul_left]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hs.image _).trans ?_) hd
  rw [hs2_transpose,asMat_cost]
  exact mul_le_mul_of_nonneg_left (h.transpose.small z) hb

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Fold
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {I W Y V : Type} [Fintype I] [Fintype W] [Fintype Y] [Fintype V]
  {d P : ℝ} {A : Matrix (W × Y) (I × V) ℝ}

def fold (A : Matrix (W × Y) (I × V) ℝ) : Matrix ((I × W) × Y) V ℝ :=
  Matrix.of fun iwy v => A (iwy.1.2,iwy.2) (iwy.1.1,v)

def unfoldMark (T : Matrix ((I × W) × Y) V ℝ) : Matrix (W × Y) (I × V) ℝ :=
  Matrix.of fun wy iv => T ((iv.1,wy.1),wy.2) iv.2

def view (d : ℝ) (A : Matrix (W × Y) (I × V) ℝ) := (√d)⁻¹ • fold A

def restore (d : ℝ) (T : Matrix ((I × W) × Y) V ℝ) := √d • unfoldMark T

variable (A) (T : Matrix ((I × W) × Y) V ℝ)

lemma fold_hs : hs2 (fold A) = hs2 A := by
  simp only [hs2,fold,of_apply,Fintype.sum_prod_type]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

lemma unfold_hs : hs2 (unfoldMark T) = hs2 T := (fold_hs (unfoldMark T)).symm

lemma view_hs (hd : 0 ≤ d) : hs2 (view d A) = hs2 A/d := by
  rw [view,hs2_scale,fold_hs,inv_pow,sq_sqrt hd,inv_mul_eq_div]

lemma restore_hs (hd : 0 ≤ d) : hs2 (restore d T) = d*hs2 T := by
  rw [restore,hs2_scale,unfold_hs,sq_sqrt hd]

omit [Fintype I] [Fintype W] [Fintype Y] [Fintype V] in
lemma restore_view (hd : 0 < d) : restore d (view d A) = A := by
  ext i j
  simp [restore,unfoldMark,view,fold,(sqrt_pos.mpr hd).ne']

omit [Fintype W] [Fintype Y] in
lemma view_right [DecidableEq I] (C : Mat V) :
    view d A * C = view d (A * ((1:Mat I) ⊗ₖ C)) := by
  rw [view,view,Matrix.smul_mul]
  congr 1
  ext i j
  simp [fold,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite]

omit [Fintype V] in
lemma view_left [DecidableEq I] (H : Mat W) :
    project ((1:Mat I) ⊗ₖ H) (view d A) = view d ((H ⊗ₖ (1:Mat Y))*A) := by
  rw [project,view,view,Matrix.mul_smul]
  congr 1
  ext i j
  simp [fold,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite]

omit [Fintype W] [Fintype Y] in
lemma fold_act [DecidableEq I] (v : V → ℝ) (i : I) (w : W) (y : Y) :
    (fold A *ᵥ v) ((i,w),y) = (A *ᵥ embedVec i v) (w,y) := by
  simp [fold,mulVec_apply,dotProduct,embedVec,Fintype.sum_prod_type,mul_ite]

lemma embed_sq [DecidableEq I] (v : V → ℝ) (i : I) :
    embedVec i v ⬝ᵥ embedVec i v = v ⬝ᵥ v := by
  simp [dot_sq,embedVec,Fintype.sum_prod_type,ite_pow]

variable {A}

lemma view_op (h : Op A P) (hd : 0 < d) (hi : (Fintype.card I:ℝ) ≤ d) :
    Op (view d A) P := by
  refine ⟨h.nn,fun v => ?_⟩
  rw [vnorm_iff (mul_nonneg h.nn (vnorm_nn _)),mul_pow,vnorm_sq,view,
    smul_mulVec,dot_scale,inv_pow,sq_sqrt hd.le,inv_mul_eq_div,div_le_iff₀ hd]
  simp only [dot_sq (fold A *ᵥ v),Fintype.sum_prod_type,fold_act]
  calc
    _ ≤ ∑ _i : I, P^2*(v ⬝ᵥ v) := by
      refine sum_le_sum fun i _ => ?_
      simpa only [embed_sq,dot_sq (A *ᵥ embedVec i v),Fintype.sum_prod_type]
        using h.quad (embedVec i v)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,mul_comm]
      exact mul_le_mul_of_nonneg_left hi (mul_nonneg (sq_nonneg _) (dot_nn _))

omit [Fintype I] [Fintype V] in
lemma row_entry [DecidableEq W] (y : Y → ℝ) (i : I) (w : W) (v : V) :
    rowMap (view d A) y (i,w) v = (√d)⁻¹ * (Aᵀ *ᵥ embedVec w y) (i,v) := by
  simp [rowMap,view,fold,mulVec_apply,dotProduct,Fintype.sum_prod_type,
    embedVec,Finset.mul_sum,mul_assoc,mul_comm]

lemma view_cap (h : Op A P) (hd : 0 < d) {r : ℝ} (hr : Fintype.card W * P^2 ≤ r*d) :
    RowCap (view d A) r := by
  intro y
  simp only [hs2,Fintype.sum_prod_type,row_entry,mul_pow,← Finset.mul_sum,inv_pow,
    sq_sqrt hd.le]
  rw [inv_mul_eq_div,div_le_iff₀ hd,sum_comm]
  calc
    _ ≤ ∑ _w : W, P^2*(y ⬝ᵥ y) := by
      refine sum_le_sum fun w _ => ?_
      simpa only [embed_sq,dot_sq (Aᵀ *ᵥ embedVec w y),Fintype.sum_prod_type]
        using h.transpose.quad (embedVec w y)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,← mul_assoc,mul_right_comm r]
      exact mul_le_mul_of_nonneg_right hr (dot_nn _)

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Upper
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {X I W Y V Z : Type} [Fintype X] [Fintype I] [Fintype W] [Fintype Y] [Fintype V]
  [Fintype Z] {d : ℝ} {μ : Law X} {a : Signal μ V}
  {C : Mat V} {T : Matrix (Z × Y) V ℝ}

def Upper (a : Signal μ V) (C : Mat V) : Prop := Dom (second μ a.v) (C*Cᵀ)

lemma Upper.image (h : Upper a C) (A : Matrix Z V ℝ) :
    μ.E (fun x => vnorm (A *ᵥ a.v x)^2) ≤ hs2 (A*C) := by
  have hg := h.pair (gram_psd A)
  rw [trace_mul_comm,trace_mul_comm (C*Cᵀ)] at hg
  rw [← Matrix.mul_assoc _ C,trace_mul_cycle _ _ Cᵀ] at hg
  simpa only [vnorm_sq,← quad_gram,trace_second,hs2_tr,transpose_mul,
    Matrix.mul_assoc] using hg

lemma Upper.energy [DecidableEq I] (h : Upper a C)
    (A : Matrix (W × Y) (I × V) ℝ) (J : Mat (I × W)) :
    μ.E (fun x => vnorm (project J (view d A) *ᵥ a.v x)^2) ≤
      hs2 (project J (view d (A * ((1:Mat I) ⊗ₖ C)))) := by
  rw [← view_right,project,project,← Matrix.mul_assoc]
  exact h.image _

def inspectFront (T : Matrix (Z × Y) V ℝ) (z : Z → ℝ) : Matrix Y V ℝ :=
  Matrix.of fun y v => ∑ i, z i * T (i,y) v

omit [Fintype Y] in
lemma inspectFront_act (T : Matrix (Z × Y) V ℝ) (z : Z → ℝ) (v : V → ℝ) :
    inspectFront T z *ᵥ v = (block T v)ᵀ *ᵥ z := by
  ext y
  simp only [inspectFront,block,asMat,of_apply,mulVec_apply,dotProduct,transpose_apply,
    Matrix.row_apply,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by ring

omit [Fintype Y] in
lemma inspectFront_comp (T : Matrix (Z × Y) V ℝ) (z : Z → ℝ) (C : Mat V) :
    inspectFront (T*C) z = inspectFront T z * C := by
  ext i j
  simp only [inspectFront,of_apply,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  simp only [mul_assoc]

lemma Upper.front (h : Upper a C) (z : Z → ℝ) :
    μ.E (fun x => vnorm ((block T (a.v x))ᵀ *ᵥ z)^2) ≤ hs2 (inspectFront (T*C) z) := by
  rw [inspectFront_comp]
  simpa only [inspectFront_act] using h.image (inspectFront T z)

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Room
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleCuts
variable {k q : ℝ} {Z I X : Type} [Fintype Z] [Fintype I] [Fintype X]
  {μ : Law X}

structure Room (k q : ℝ) : Prop where
  size : 100 ≤ q
  large : q^100000 ≤ k

namespace Room
variable (h : Room k q)
include h

lemma one : 1 ≤ q := by linarith only [h.size]
lemma pos : 0 < q := by linarith only [h.size]
lemma mono {m n : ℕ} (hm : m ≤ n) : q^m ≤ q^n := pow_le_pow_right₀ h.one hm

lemma next (m : ℕ) : 100*q^m ≤ q^(m+1) := by
  rw [pow_succ',mul_comm q]
  exact (mul_le_mul_of_nonneg_right h.size (pow_nonneg h.pos.le m)).trans_eq (mul_comm _ _)

lemma gridBound {n : ℕ} (hn : (n:ℝ) ≤ q^25) :
    ((width n (q^16) : ℝ))^n ≤ exp (q^100) := by
  have hq := h.pos
  have hx : (width n (q^16) : ℝ) ≤ q^45 := by
    refine (width_le _ (by positivity)).trans ?_
    have hs : (n:ℝ)+1 ≤ 2*q^25 := by linarith only [hn,one_le_pow₀ (n:=25) h.one]
    refine (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity)) le_rfl).trans ?_
    rw [show 2*(2*q^25)*q^16 = 4*q^41 by ring]
    exact le_trans (by linarith only [one_le_pow₀ (n:=41) h.one])
      ((h.next 41).trans (h.mono (by decide : 42 ≤ 45)))
  have hp : 0 < (width n (q^16):ℝ) := by unfold width; positivity
  rw [← log_le_iff_le_exp (by positivity),log_pow]
  refine (mul_le_mul_of_nonneg_left
    (((log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)).trans hx)
    (Nat.cast_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ q^45)).trans ?_
  rw [← pow_add]
  exact h.mono (by decide)

theorem grid (hz : (Fintype.card Z:ℝ) ≤ q^25)
    (B : (Z → ℝ) → Prop) (hB : ∀ u, B u → vnorm u ≤ 1) :
    ∃ (J : Type) (_ : Fintype J) (w : J → Z → ℝ),
      (Fintype.card J:ℝ) ≤ exp (q^100) ∧ (∀ i, B (w i)) ∧
      ∀ z, B z → ∃ i, vnorm (w i - z) ≤ 1/q^16 := by
  have hp := h.pos
  obtain ⟨J,fJ,w,hw,hb,hz'⟩ := net (pow_pos hp 16) B hB
  refine ⟨J,fJ,w,le_trans ?_ (h.gridBound hz),hb,fun z hz => ?_⟩
  · exact_mod_cast hw
  obtain ⟨i,hi⟩ := hz' z hz
  exact ⟨i,(le_div_iff₀' (by positivity)).mpr hi⟩

lemma gridCost :
    exp (q^100) * (2*exp (-k*((1/q^8)/q^2)^2)) ≤ exp (-(q^80000)) := by
  have hp := h.pos
  have he : q^90001 ≤ k*((1/q^8)/q^2)^2 := by
    rw [show 1/q^8/q^2 = 1/q^10 by ring,div_pow,one_pow,← pow_mul,
      mul_one_div,le_div_iff₀ (by positivity),← pow_add]
    exact (h.mono (by decide)).trans h.large
  have ht : 100*q^90000 ≤ q^90001 := h.next 90000
  rw [mul_left_comm,← exp_add]
  refine (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1] :
    (2:ℝ) ≤ exp 1) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,neg_mul]
  linarith only [he,ht,h.mono (by decide : 100 ≤ 90000),
    h.mono (by decide : 80000 ≤ 90000),one_le_pow₀ (n:=90000) h.one]

end Room
end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Directional
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V Z Y E : Type} [Fintype X] [Fintype V] [Fintype Z] [Fintype Y] [Fintype E]
  {μ : Law X} {a : Signal μ V} {P q k : ℝ} {T : Matrix (Z × Y) V ℝ}
  {A : Matrix Y E ℝ} {U : Matrix Z E ℝ}

lemma inspectFront_op (h : Op T q) (z : Z → ℝ) (hz : vnorm z ≤ 1) :
    Op (inspectFront T z) q := by
  refine ⟨h.nn,fun v => ?_⟩
  rw [inspectFront_act]
  simpa only [mul_one] using (block_op (h.apply v)).transpose.eval hz

lemma norm_lip (h : Room k q) (g : Op A q) {v w : E → ℝ}
    (hv : vnorm v ≤ 1) (hw : vnorm w ≤ 1) (hd : vnorm (v-w) ≤ 1/q^16) :
    |vnorm (A *ᵥ v)^2 - vnorm (A *ᵥ w)^2| ≤ 1/q^8 := by
  have hp := h.pos
  have he (x y : Y → ℝ) : vnorm x^2 - vnorm y^2 = (x-y) ⬝ᵥ (x+y) := by
    rw [vnorm_sq,vnorm_sq,sub_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm x y]
    ring
  rw [he]
  refine (dot_bound _ _).trans ?_
  rw [← mulVec_sub,← mulVec_add]
  refine (mul_le_mul (g.eval hd) (g.eval ((vnorm_add _ _).trans (add_le_add hv hw)))
    (vnorm_nn _) (by positivity)).trans ?_
  have hq : 2 ≤ q^6 := (by linarith only [h.size] : 2 ≤ q).trans
    (by simpa using h.mono (show 1 ≤ 6 by decide))
  field_simp
  linarith only [hq]

def direction (T : Matrix (Z × Y) V ℝ) (U : Matrix Z E ℝ) (a : Signal μ V)
    (w : E → ℝ) (x : X) := vnorm ((block T (a.v x))ᵀ *ᵥ (U *ᵥ w))^2

lemma direction_lip (h : Room k q) (ht : Op T q) (hu : Op U 1) {v w : E → ℝ}
    (hv : vnorm v ≤ 1) (hw : vnorm w ≤ 1) (hd : vnorm (v-w) ≤ 1/q^16)
    (x : X) (hx : 0 < μ x) :
    |direction T U a v x - direction T U a w x| ≤ 1/q^8 := by
  have hb := block_op (ht.apply (a.v x))
  rw [norm_unit a x hx,mul_one] at hb
  simpa only [direction,← mulVec_mulVec] using norm_lip h (hb.transpose.on_right hu) hv hw hd

lemma direction_tail (h : Room k q) (ht : Op T q) (hu : Op U 1) (hc : Scalar μ k 1 a.v)
    {w : E → ℝ} (hw : vnorm w ≤ 1) :
    μ.prob (fun x => μ.E (direction T U a w) + 1/q^8 < direction T U a w x) ≤
      2 * exp (-k*((1/q^8)/q^2)^2) := by
  have hp := h.pos
  have hv : vnorm (U *ᵥ w) ≤ 1 := by simpa using hu.eval hw
  unfold direction
  simpa only [inspectFront_act] using norm_tail hc (inspectFront_op ht _ hv) hp
    (by positivity : 0 < 1/q^8)

def Accurate (T : Matrix (Z × Y) V ℝ) (U : Matrix Z E ℝ) (a : Signal μ V) (q : ℝ)
    (x : X) : Prop :=
  ∀ w, vnorm w ≤ 1 → direction T U a w x ≤ μ.E (direction T U a w) + 1/q^6

lemma direction_uniform (h : Room k q) (he : (Fintype.card E:ℝ) ≤ q^25)
    (ht : Op T q) (hu : Op U 1) (hc : Scalar μ k 1 a.v) :
    μ.prob (fun x => ¬ Accurate T U a q x) ≤ exp (-(q^80000)) := by
  obtain ⟨I,fI,w,hI,hw,hs⟩ := h.grid he (fun z => vnorm z ≤ 1) (fun _ hz => hz)
  let bad := fun i x => μ.E (direction T U a (w i)) + 1/q^8 < direction T U a (w i) x
  have hp := h.pos
  have hg := Stretched.prob_union_le μ univ bad fun i _ => direction_tail h ht hu hc (hw i)
  rw [card_univ] at hg
  refine (Stretched.prob_mono_on μ ?_).trans ((hg.trans
    (mul_le_mul_of_nonneg_right hI (by positivity))).trans h.gridCost)
  intro x hx hn
  by_contra! hb
  apply hn
  intro v hv
  obtain ⟨i,hi⟩ := hs v hv
  have hl := direction_lip (a:=a) h ht hu (hw i) hv hi
  have hm : μ.E (direction T U a (w i)) ≤ μ.E (direction T U a v) + 1/q^8 := by
    rw [← μ.E_const (1/q^8),← Law.E_add]
    refine μ.E_mono fun y hy => ?_
    exact sub_le_iff_le_add'.mp (abs_le.mp (hl y hy)).2
  have hr : 3*(1/q^8) ≤ 1/q^6 := by
    have hq : 3 ≤ q^2 := (by linarith only [h.size] : 3 ≤ q).trans
      (by simpa using h.mono (show 1 ≤ 2 by decide))
    field_simp
    exact hq
  have hh : direction T U a (w i) x ≤ μ.E (direction T U a (w i)) + 1/q^8 :=
    le_of_not_gt (hb i (mem_univ _))
  linarith only [hh,hm,hr,(abs_le.mp (hl x hx)).1]

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Check
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V Z Y E : Type} [Fintype X] [Fintype V] [Fintype Z] [Fintype Y] [Fintype E]
  {μ : Law X} {a : Signal μ V} {c P r q k M D δ : ℝ} {T : Matrix (Z × Y) V ℝ}
  {A : Matrix Y E ℝ} {U : Matrix Z E ℝ} {L m : ℕ}

lemma unit_test (hp : 0 ≤ P) (h : ∀ v, vnorm v ≤ 1 → vnorm (A *ᵥ v) ≤ P) : Op A P := by
  refine ⟨hp,fun u => ?_⟩
  obtain ⟨v,hv,he⟩ := unit_direction u
  conv_lhs => rw [he,mulVec_smul,vnorm_scale,abs_of_nonneg (vnorm_nn _),mul_comm]
  exact mul_le_mul_of_nonneg_right (h v hv) (vnorm_nn _)

def Checked (a : Signal μ V) (T : Matrix (Z × Y) V ℝ) (Q : Mat Z) (q : ℝ) (x : X) : Prop :=
  ∀ z, vnorm z ≤ 1 →
    vnorm ((block T (a.v x))ᵀ *ᵥ (Q *ᵥ z))^2 ≤ quad (front a T) z + 1/q^6

variable [DecidableEq Z]

lemma High.check (h : High (front a T) c) (g : Room k q) (hc : 0 < c)
    (hp : Op T P) (ht : P ≤ q) (hd : P^2 ≤ c*q^25) (hs : Scalar μ k 1 a.v) :
    μ.prob (fun x => ¬ Checked a T h.Q q x) ≤ exp (-(q^80000)) := by
  obtain ⟨I,fI,B,hB,he,hl⟩ := h.budget
  have hi := le_of_mul_le_mul_left (hl.trans ((front_bound hp).trans hd)) hc
  refine (μ.prob_mono ?_).trans (direction_uniform g hi (hp.mono ht) hB hs)
  intro x hx h₁
  apply hx
  intro z hz
  have hz' : vnorm (Bᵀ *ᵥ z) ≤ 1 := by simpa only [one_mul] using hB.transpose.eval hz
  have hu := h₁ _ hz'
  unfold direction at hu
  have heq : B *ᵥ Bᵀ *ᵥ z = h.Q *ᵥ z := by rw [mulVec_mulVec,he]
  simp only [heq,← front_quad] at hu
  have hm := h.contract z
  have hh := quad_compress h.Q (front a T) z
  rw [h.symm] at hh
  rw [hh] at hm
  exact hu.trans (add_le_add hm le_rfl)

omit [DecidableEq Z] in
lemma Checked.op {Q : Mat Z} {x : X} (h : Checked a T Q q x)
    (hf : Flat a T 2) (hq : 1 ≤ q) :
    Op (Qᵀ * block T (a.v x)) 2 := by
  rw [← transpose_transpose (Qᵀ * _)]
  apply Op.transpose
  rw [transpose_mul,transpose_transpose]
  refine unit_test (by norm_num) fun z hz => ?_
  rw [← mulVec_mulVec]
  have he := h z hz
  rw [front_quad] at he
  refine le_of_sq_le_sq (he.trans ?_) (by norm_num)
  have hv := hf z
  have hu := (vnorm_iff zero_le_one).mp hz
  have ht := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (n:=6) hq)
  linarith only [hv,hu,ht]

theorem first_limit (h : LowParams V Z k P c r δ M D L m) (g : Room k q)
    (hreg : Regularization L) (hc : 0 < c) (ht : P ≤ q) (hd : P^2 ≤ c*q^25) (he : δ ≤ 1)
    (hs : Scalar μ k 1 a.v) (hp : Op T P) (hr : RowCap T r) (hf : Flat a T 2) :
    μ.prob (fun x => ¬ Op (block T (a.v x)) 3) ≤
      exp (-(q^80000)) + exp (-(k^(1/8:ℝ))) := by
  let J := High.make (front_psd a T) hc.le
  have hh := J.check g hc hp ht hd hs
  have hl := low h hreg hs (project_op J.comp_op hp) (hr.project J.comp_op) J.flat
  refine (μ.prob_mono ?_).trans ((prob_union _ _ _).trans (add_le_add hh hl))
  intro x hx
  refine or_iff_not_imp_left.mpr fun h₀ h₁ => hx ?_
  have hm := (not_not.mp h₀).op hf g.one
  rw [J.symm] at hm
  rw [project_block,Matrix.sub_mul,Matrix.one_mul] at h₁
  have ho := (h₁.add hm).mono (by linarith only [he] : δ+2 ≤ 3)
  rwa [sub_add_cancel] at ho

end LogRank.TangentArity.Cut
end

-- LogRank.TangentFactor.Companion
noncomputable section
namespace LogRank.TangentArity.Prune
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

open Cut
variable {U V W Z : Type} [Fintype U] [Fintype V] [Fintype W] [Fintype Z]

def test (T : Matrix (V × W) U ℝ) (x : U → ℝ) (z : V → ℝ) :=
  (block T x)ᵀ *ᵥ z

omit [Fintype W] in
lemma test_apply (T : Matrix (V × W) U ℝ) (x : U → ℝ) (z : V → ℝ) (w : W) :
    test T x z w = ∑ v, z v * (T *ᵥ x) (v,w) := by
  simp only [test,Cut.block,asMat,mulVec_apply,dotProduct,Matrix.row_apply,transpose_apply,of_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma test_pair (T : Matrix (V × W) U ℝ) (x : U → ℝ) (z : V → ℝ) (w : W → ℝ) :
    test T x z ⬝ᵥ w = (T *ᵥ x) ⬝ᵥ prodVec z w := by
  rw [dotProduct,dotProduct,Fintype.sum_prod_type]
  simp only [test_apply,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun b _ => by rw [prodVec]; ring

lemma test_size (T : Matrix (V × W) U ℝ) (x : U → ℝ) [DecidableEq V] :
    ∑ i : V, vnorm (test T x (Pi.single i 1))^2 = vnorm (T *ᵥ x)^2 := by
  simp only [test,mulVec_single_one,vnorm_sq,dot_sq,Fintype.sum_prod_type,
    Matrix.col_apply,transpose_apply,Cut.block,asMat,of_apply]

lemma test_project (T : Matrix (V × W) U ℝ) (A : Matrix V Z ℝ)
    (x : U → ℝ) (z : Z → ℝ) :
    test (project Aᵀ T) x z = test T x (A *ᵥ z) := by
  rw [test,project_block,transpose_mul,transpose_transpose,← mulVec_mulVec,test]

def arrange (T : Matrix (V × W) U ℝ) : Matrix W (V × U) ℝ :=
  Matrix.of fun w i => T (i.1,w) i.2

omit [Fintype W] in
lemma arrange_act (T : Matrix (V × W) U ℝ) (x : U → ℝ) (z : V → ℝ) :
    arrange T *ᵥ prodVec z x = test T x z := by
  funext w
  rw [test_apply,mulVec_apply,dotProduct,Fintype.sum_prod_type]
  simp only [arrange,Matrix.row_apply,of_apply,prodVec,mulVec_apply,dotProduct,mul_sum]
  exact sum_congr rfl fun v _ => sum_congr rfl fun b _ => by ring

def compress (T : Matrix (V × W) U ℝ) : Matrix (V × (V × U)) U ℝ :=
  Matrix.of fun i u => root (gram_psd (arrange T)) i.2 (i.1,u)

set_option maxRecDepth 4096 in
lemma arrange_compress (T : Matrix (V × W) U ℝ) :
    arrange (compress T) = root (gram_psd (arrange T)) := by ext i j; rfl

lemma compress_test (T : Matrix (V × W) U ℝ) (x : U → ℝ) (z : V → ℝ) :
    vnorm (test (compress T) x z)^2 = vnorm (test T x z)^2 := by
  rw [← arrange_act,← arrange_act,arrange_compress,vnorm_sq,← quad_gram,
    root_gram,quad_gram,vnorm_sq]

lemma compress_small {T : Matrix (V × W) U ℝ} (h : Small T) : Small (compress T) := by
  intro v
  refine le_trans ?_ (h v)
  rw [← vnorm_sq,← vnorm_sq,← test_size,← test_size]
  exact le_of_eq (sum_congr rfl fun _ _ => compress_test _ _ _)

lemma test_bdd {T : Matrix (V × W) U ℝ} (ht : Small T) {x : U → ℝ} {z : V → ℝ}
    (hx : vnorm x ≤ 1) (hz : vnorm z ≤ 1) : vnorm (test T x z) ≤ 1 := by
  refine le_of_sq_le_sq ((Cut.hs_action (block T x)ᵀ hz).trans ?_) zero_le_one
  rw [hs2_transpose,Cut.block,asMat_cost,← vnorm_sq]
  exact pow_le_pow_left₀ (vnorm_nn _) ((vnorm_small ht _).trans hx) _

lemma achieve (T : Matrix (V × W) U ℝ) (x : U → ℝ) (z : V → ℝ) :
    ∃ w : W → ℝ, vnorm w ≤ 1 ∧ x ⬝ᵥ Tᵀ *ᵥ prodVec z w = vnorm (test T x z) := by
  let u := test T x z
  by_cases hu : vnorm u = 0
  · refine ⟨0,by simp,?_⟩
    rw [mv_dot,transpose_transpose,← test_pair]
    change u ⬝ᵥ 0 = vnorm u
    rw [hu,dotProduct_zero]
  have hp : 0 < vnorm u := (vnorm_nn _).lt_of_ne (Ne.symm hu)
  refine ⟨(vnorm u)⁻¹ • u,?_,?_⟩
  · rw [vnorm_scale,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hu]
  rw [mv_dot,transpose_transpose,← test_pair]
  change u ⬝ᵥ (vnorm u)⁻¹ • u = vnorm u
  rw [dotProduct_smul,smul_eq_mul,← vnorm_sq,sq,inv_mul_cancel_left₀ hu]

end LogRank.TangentArity.Prune
end

-- LogRank.TangentFactor.Thin
noncomputable section
namespace LogRank.TangentArity.Prune
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

open Cut
variable {U V W Z : Type} [Fintype U] [Fintype V] [Fintype W] [Fintype Z]
  {T : Matrix (V × W) U ℝ} {δ : ℝ}

def frontRows (T : Matrix (V × W) U ℝ) : Matrix (W × U) V ℝ :=
  Matrix.of fun i v => T (v,i.1) i.2

lemma frontRows_trace (T : Matrix (V × W) U ℝ) :
    ((frontRows T)ᵀ * frontRows T).trace = hs2 T := by
  rw [← hs2_tr,← hs2_transpose]
  simp only [hs2,frontRows,transpose_apply,of_apply,Fintype.sum_prod_type]

lemma frontRows_quad (T : Matrix (V × W) U ℝ) (z : V → ℝ) :
    quad ((frontRows T)ᵀ * frontRows T) z = hs2 (inspectFront T z) := by
  rw [quad_gram,dot_sq,Fintype.sum_prod_type]
  simp only [frontRows,inspectFront,hs2,mulVec_apply,dotProduct,Matrix.row_apply,of_apply]
  simp only [mul_comm]

lemma low_test (T : Matrix (V × W) U ℝ) (δ : ℝ)
    (h : High ((frontRows T)ᵀ * frontRows T) (δ^2))
    {x : U → ℝ} {z : V → ℝ} (hx : vnorm x ≤ 1) (hz : vnorm z ≤ 1) (he : 0 ≤ δ) :
    vnorm (test T x ((1-h.Q) *ᵥ z)) ≤ δ := by
  have hl := h.upper z
  rw [quad_smul,quad_one,← vnorm_sq] at hl
  have hs : (1-h.Q)ᵀ = 1-h.Q := by rw [transpose_sub,transpose_one,h.symm]
  have hw : quad ((1-h.Q)*((frontRows T)ᵀ*frontRows T)*(1-h.Q)) z =
      hs2 (inspectFront T ((1-h.Q) *ᵥ z)) := by
    rw [← frontRows_quad,quad,quad,← mulVec_mulVec,← mulVec_mulVec,mv_dot,hs]
  rw [hw] at hl
  apply le_of_sq_le_sq _ he
  rw [test,← inspectFront_act]
  exact (hs_action _ hx).trans (hl.trans
    (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (vnorm_nn _) hz)))

structure Thin (T : Matrix (V × W) U ℝ) (δ : ℝ) where
  Z : Type
  [fin : Fintype Z]
  A : Matrix V Z ℝ
  op : Op A 1
  size : δ^2 * Fintype.card Z ≤ (Fintype.card U:ℝ)
  lost : ∀ {x : U → ℝ} {z : V → ℝ}, vnorm x ≤ 1 → vnorm z ≤ 1 →
    vnorm (test T x (z - A *ᵥ (Aᵀ *ᵥ z))) ≤ δ

instance {T : Matrix (V × W) U ℝ} {δ : ℝ} (obj : Thin T δ) : Fintype obj.Z := obj.fin

def thin (ht : Small T) (he : 0 ≤ δ) : Thin T δ := by
  let H := High.make (gram_psd (frontRows T)) (sq_nonneg δ)
  apply Classical.choice
  obtain ⟨Z,hZ,A,hA,hQ,hsize⟩ := H.budget
  refine ⟨⟨Z,A,hA,?_,?_⟩⟩
  · rw [frontRows_trace] at hsize
    have hb := (Op.of_small ht).transpose.hs_bound
    rw [hs2_transpose,one_pow,mul_one] at hb
    exact hsize.trans hb
  · intro x z hx hz
    have hl := low_test T δ H hx hz he
    rwa [sub_mulVec,one_mulVec,hQ,← mulVec_mulVec] at hl

end LogRank.TangentArity.Prune
end

-- LogRank.TangentFactor.Split
noncomputable section
namespace LogRank.TangentArity.Prune
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

open Cut
variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] {W : I → Type}
  [∀ i, Fintype (W i)] {F : Matrix (∀ i, W i) U ℝ}

abbrev Other (W : I → Type) (i : I) := ∀ j : Rest i, W j.val

def face (F : Matrix (∀ i, W i) U ℝ) (i : I) : Matrix (W i × Other W i) U ℝ :=
  push (Equiv.piSplitAt i W) * F

lemma face_small (h : Small F) (i : I) : Small (face F i) :=
  ((Op.push (Equiv.piSplitAt i W).injective).on_left (Op.of_small h)).small

lemma face_test (F : Matrix (∀ i, W i) U ℝ) (i : I) (x : U → ℝ) (z : W i → ℝ) :
    test (face F i) x z = contract i z (F *ᵥ x) := by
  funext w
  rw [test_apply,face,← mulVec_mulVec]
  exact sum_congr rfl fun _ _ => by rw [push_apply]

lemma face_pair (F : Matrix (∀ i, W i) U ℝ) (i : I) (x : U → ℝ)
    (b : ∀ j, W j → ℝ) :
    test (face F i) x (b i) ⬝ᵥ restProd i b = (F *ᵥ x) ⬝ᵥ product b := by
  rw [test_pair,face,← mulVec_mulVec,dotProduct_comm,mv_dot,dotProduct_comm]
  congr 1
  funext y
  rw [push_tr_apply]
  exact (mul_comm _ _).trans (split_product i b y)

lemma pair_change (F : Matrix (∀ i, W i) U ℝ) (i : I) (x : U → ℝ)
    {b c : ∀ j, W j → ℝ} (hb : ∀ j, vnorm (b j) ≤ 1)
    (he : ∀ j, j ≠ i → b j = c j) :
    |(F *ᵥ x) ⬝ᵥ product b - (F *ᵥ x) ⬝ᵥ product c| ≤
      vnorm (test (face F i) x (b i - c i)) := by
  rw [← face_pair _ i _ b,← face_pair _ i _ c,← restProd_congr i he,← sub_dotProduct]
  have hr : vnorm (restProd i b) ≤ 1 := product_unit (fun j => hb j.val)
  unfold test
  rw [mulVec_sub]
  exact (dot_bound _ _).trans (mul_le_of_le_one_right (vnorm_nn _) hr)

lemma telescope (F : Matrix (∀ i, W i) U ℝ) (x : U → ℝ)
    {b c : ∀ j, W j → ℝ} (hb : ∀ j, vnorm (b j) ≤ 1) (hc : ∀ j, vnorm (c j) ≤ 1) :
    |(F *ᵥ x) ⬝ᵥ product b - (F *ᵥ x) ⬝ᵥ product c| ≤
      ∑ i, vnorm (test (face F i) x (b i - c i)) := by
  suffices ∀ s : Finset I, (∀ j ∉ s, b j = c j) →
      |(F *ᵥ x) ⬝ᵥ product b - (F *ᵥ x) ⬝ᵥ product c| ≤
        ∑ i ∈ s, vnorm (test (face F i) x (b i - c i)) from this univ (by simp)
  intro s
  induction s using Finset.induction_on generalizing b with
  | empty =>
    intro hs
    have he := funext (fun i => hs i (notMem_empty _))
    simp [he]
  | @insert i s hi ih =>
    intro hs
    let w := Function.update b i (c i)
    have hw (j : I) : vnorm (w j) ≤ 1 := by
      by_cases he : j = i
      · subst j; simpa [w] using hc i
      · simpa [w,he] using hb j
    have he (j : I) (hj : j ∉ s) : w j = c j := by
      by_cases he : j = i
      · subst j; simp [w]
      · simpa [w,he] using hs j (by simp [hj,he])
    have hd : ∀ j, j ≠ i → b j = w j :=
      fun _ h => (Function.update_of_ne h _ _).symm
    rw [sum_insert hi]
    refine (abs_sub_le _ ((F *ᵥ x) ⬝ᵥ product w) _).trans (add_le_add ?_ ?_)
    · simpa [w] using pair_change F i x hb hd
    · refine (ih hw he).trans_eq (sum_congr rfl fun j hj => ?_)
      have hji : j ≠ i := by rintro rfl; exact hi hj
      simp [w,hji]

end LogRank.TangentArity.Prune
end

-- LogRank.TangentArity.Faces
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open Prune

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I]
  {W : J → Type} [∀ j, Fintype (W j)] {G : Matrix (∀ j, W j) I ℝ} {R : ℝ}

lemma axis_op (h : Op G R) (i : J) : Op (face G i) R :=
  (Op.push (Equiv.piSplitAt i W).injective).on_left h

lemma tensor_unit {A : ∀ i, Mat (W i)} (h : ∀ i, Op (A i) 1) :
    Op (tensorMap A) 1 := by
  simpa only [prod_const_one] using (Op.product (a:=fun _ => 1) h)

def otherMap (A : ∀ i, Mat (W i)) (i : J) : Mat (Other W i) :=
  tensorMap (fun j : Rest i => A j.val)

lemma other_unit {A : ∀ i, Mat (W i)} (h : ∀ i, Op (A i) 1) (i : J) :
    Op (otherMap A i) 1 := tensor_unit (fun j : Rest i => h j.val)

lemma face_commute (A : ∀ i, Mat (W i)) (i : J) :
    push (Equiv.piSplitAt i W) * tensorMap A =
      (A i ⊗ₖ otherMap A i) * push (Equiv.piSplitAt i W) := by
  ext x y
  obtain ⟨x,rfl⟩ := (Equiv.piSplitAt i W).surjective x
  rw [push_mul_apply,Equiv.symm_apply_apply,mul_push_apply,kron_entry]
  exact (ScaleModel.split_prod i (fun j => A j (x j) (y j))).symm.trans (mul_comm _ _)

omit [Fintype I] in
lemma face_tensor (G : Matrix (∀ j, W j) I ℝ) (A : ∀ i, Mat (W i)) (i : J) :
    face (tensorMap A * G) i = (A i ⊗ₖ otherMap A i) * face G i := by
  rw [face,← Matrix.mul_assoc,face_commute,Matrix.mul_assoc,face]

lemma test_tensor (G : Matrix (∀ j, W j) I ℝ) (A : ∀ i, Mat (W i)) (i : J)
    (x : I → ℝ) (z : W i → ℝ) :
    test (face (tensorMap A * G) i) x z =
      otherMap A i *ᵥ test (face G i) x ((A i)ᵀ *ᵥ z) := by
  rw [face_tensor,test,test,block,← mulVec_mulVec,asMat_mul,transpose_mul,
    transpose_mul,transpose_transpose,← mulVec_mulVec,← mulVec_mulVec]
  rfl

lemma test_tensor_le (G : Matrix (∀ j, W j) I ℝ) {A : ∀ i, Mat (W i)}
    (h : ∀ i, Op (A i) 1) (i : J)
    (x : I → ℝ) (z : W i → ℝ) :
    vnorm (test (face (tensorMap A * G) i) x z) ≤
      vnorm (test (face G i) x ((A i)ᵀ *ᵥ z)) := by
  rw [test_tensor]
  simpa only [one_mul] using (other_unit h i).apply (test (face G i) x ((A i)ᵀ *ᵥ z))

variable {X : Type} [Fintype X] {μ : Law X} {u : Signal μ I}
  {q δ : ℝ} {A : ∀ i, Mat (W i)}

lemma face_estimate (i : J) (z : W i → ℝ) :
    quad (front u (face G i)) z =
      μ.E (fun x => vnorm (contract i z (G *ᵥ u.v x))^2) := by
  rw [front_quad]
  exact μ.E_congr fun x _ => by rw [← face_test]; rfl

lemma compress_axis (h : ∀ i, Op (A i) 1) (i : J)
    (hh : High (front u (face G i)) q) (he : A i = 1-hh.Q) (z : W i → ℝ) :
    μ.E (fun x => vnorm (contract i z ((tensorMap A * G) *ᵥ u.v x))^2) ≤
      q * vnorm z^2 := by
  have hu := hh.upper z
  rw [quad_smul,quad_one,← vnorm_sq,← he] at hu
  have hs : (A i)ᵀ = A i := by rw [he,transpose_sub,transpose_one,hh.symm]
  have hq := quad_compress (A i) (front u (face G i)) z
  rw [hs] at hq
  rw [hq,front_quad] at hu
  refine le_trans ?_ hu
  refine μ.E_mono fun x _ => ?_
  rw [← face_test]
  have ht := test_tensor_le G h i (u.v x) z
  rw [hs] at ht
  exact pow_le_pow_left₀ (vnorm_nn _) ht 2

lemma compressed (h : ∀ i, Op (A i) 1)
    (hn : ∀ i, ∃ H : High (front u (face G i)) q, A i = 1-H.Q)
    (hr : 1 ≤ R) (i : J) (z : W i → ℝ) :
    μ.E (fun x => vnorm (contract i z ((R⁻¹ • (tensorMap A * G)) *ᵥ u.v x))^2) ≤
      q * vnorm z^2 := by
  obtain ⟨H,he⟩ := hn i
  refine le_trans ?_ (compress_axis h i H he z)
  refine μ.E_mono fun x _ => ?_
  have hh : contract i z ((R⁻¹ • (tensorMap A * G)) *ᵥ u.v x) =
      R⁻¹ • contract i z ((tensorMap A * G) *ᵥ u.v x) := by
    ext a
    simp only [contract,smul_mulVec,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm]
  have hr' : 0 < R := by linarith
  rw [hh,vnorm_scale,abs_of_pos (inv_pos.mpr hr')]
  exact pow_le_pow_left₀ (mul_nonneg (inv_pos.mpr hr').le (vnorm_nn _))
    (mul_le_of_le_one_left (vnorm_nn _) (inv_le_one_of_one_le₀ hr)) 2

end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Usual
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

variable {k q : ℝ} {X T : Type} [Fintype X] {μ : Law X} {s r : ℕ}
  {P Q : X → Prop}

def Usual (μ : Law X) (q : ℝ) (s : ℕ) (P : X → Prop) : Prop :=
  μ.prob (fun x => ¬ P x) ≤ exp (-(q^s))

namespace Room
variable (g : Room k q)
include g

lemma loss (h : 100 ≤ s) :
    exp (q^100) * exp (-(q^(s+1))) ≤ exp (-(q^s)) := by
  rw [← exp_add,exp_le_exp]
  linarith only [g.next s,g.mono h,one_le_pow₀ (n:=s) g.one]

lemma pair (s : ℕ) :
    exp (-(q^(s+1))) + exp (-(q^(s+1))) ≤ exp (-(q^s)) := by
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1] :
    (2:ℝ) ≤ exp 1) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [g.next s,one_le_pow₀ (n:=s) g.one]

lemma tiny {a : ℝ} (ha : (1/8:ℝ) ≤ a) : exp (-(k^a)) ≤ exp (-(q^12000)) := by
  have hk : 1 ≤ k := (one_le_pow₀ g.one).trans g.large
  rw [exp_le_exp,neg_le_neg_iff]
  have he := Real.rpow_le_rpow (by positivity : 0 ≤ q^100000) g.large (by norm_num : (0:ℝ) ≤ 1/8)
  rw [← Real.rpow_natCast_mul (by linarith only [g.pos]),
    show (↑(100000:ℕ):ℝ)*(1/8) = ↑(12500:ℕ) by norm_num,Real.rpow_natCast] at he
  exact (g.mono (by decide : 12000 ≤ 12500)).trans
    (he.trans (rpow_le_rpow_of_exponent_le hk ha))

lemma short_power (h : s ≤ 100) : q^s ≤ exp (q^100) :=
  (g.mono h).trans (by linarith only [add_one_le_exp (q^100)])

lemma short : q ≤ exp (q^100) := by simpa using g.short_power (by decide : 1 ≤ 100)

end Room

namespace Usual

lemma mono (h : Usual μ q s P) (hq : ∀ x, 0 < μ x → P x → Q x) :
    Usual μ q s Q :=
  (Stretched.prob_mono_on μ (fun x hx h' hp => h' (hq x hx hp))).trans h

lemma weaken (h : Usual μ q s P) (g : Room k q) (hr : r ≤ s) :
    Usual μ q r P := le_trans h (exp_le_exp.mpr (neg_le_neg (g.mono hr)))

lemma and (h : Usual μ q (s+1) P) (h' : Usual μ q (s+1) Q) (g : Room k q) :
    Usual μ q s (fun x => P x ∧ Q x) :=
  (μ.prob_mono (fun _ hx => not_and_or.mp hx)).trans
    ((Stretched.prob_or μ _ _).trans ((add_le_add h h').trans (g.pair s)))

lemma all {F : T → X → Prop} (g : Room k q) (hs : 100 ≤ s) {u : Finset T}
    (hu : (u.card:ℝ) ≤ exp (q^100)) (h : ∀ t ∈ u, Usual μ q (s+1) (F t)) :
    Usual μ q s (fun x => ∀ t ∈ u, F t x) := by
  refine (μ.prob_mono ?_).trans ((Stretched.prob_union_le μ u (fun t x => ¬ F t x) h).trans
    ((mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans (g.loss hs)))
  intro x hx
  push Not at hx
  exact hx

lemma every [Fintype T] {F : T → X → Prop} (g : Room k q) (hs : 100 ≤ s)
    (hu : (Fintype.card T:ℝ) ≤ exp (q^100)) (h : ∀ t, Usual μ q (s+1) (F t)) :
    Usual μ q s (fun x => ∀ t, F t x) := by
  simpa only [mem_univ,forall_true_left] using all g hs (u:=univ) (by simpa using hu)
    (fun t _ => h t)

lemma everywhere (h : ∀ x, 0 < μ x → P x) : Usual μ q s P := by
  have hv := Stretched.prob_mono_on μ (P:=fun x => ¬ P x) (Q:=fun _ => False)
    (fun x hx hn => hn (h x hx))
  exact hv.trans (by rw [Law.prob_E]; simp [le_of_lt (exp_pos _)])

end Usual
end LogRank.TangentArity.Cut
end

-- LogRank.TangentArity.Failure
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open Prune

variable {X I : Type} [Fintype X] [Fintype I] {μ : Law X} {u : Signal μ I}
  {k q K D e R δ : ℝ} {b p m₀ A B t : ℕ}
  {W : Fin t → Type} [∀ i, Fintype (W i)]
  {G : Matrix (∀ i, W i) I ℝ}

def NoProduct (u : Signal μ I) (q : ℝ) (p b m₀ A : ℕ) : Prop :=
  ∀ {t : ℕ} {W : Fin t → Type} [∀ i, Fintype (W i)],
    2 ≤ t → t ≤ p → (∀ i, Fintype.card (W i) ≤ Fintype.card I ^ b) →
    ∀ G : Matrix (∀ i, W i) I ℝ, Op G 1 →
      (∀ i (z : W i → ℝ), μ.E (fun x => vnorm (contract i z (G *ᵥ u.v x))^2) ≤
        (1/q) * vnorm z^2) →
      Usual μ q 20000 (fun x => ∀ b : ∀ i, W i → ℝ,
        (∀ i, vnorm (b i) ≤ 1) → |(G *ᵥ u.v x) ⬝ᵥ product b| ≤ 1/(m₀:ℝ)^(t^A))

lemma failure (h : ¬ ProductWitness u K D e m₀ B A) (hk : 0 < K)
    (hp : (p:ℝ) ≤ (2+D/e)^B) (hb : b ≤ ⌈(m₀:ℝ)^((2+D/e)^B)⌉₊) :
    NoProduct u (K^(e/10^5)) p b m₀ A := by
  intro t W fW ht ht' hd G hg hm
  have hi : 0 < Fintype.card I := PowersEntropy.State.rank_pos u.ensemble.state
    |>.trans_le (rank_le_card_height _)
  have he : K^(-e/10^5) = 1/K^(e/10^5) := by rw [neg_div,rpow_neg hk.le,one_div]
  have hq : (K^(e/10^5))^20000 = K^(e/5) := by
    rw [← rpow_mul_natCast hk.le]
    congr 1
    norm_num
    ring
  rw [Usual,hq]
  by_contra! h'
  refine h ⟨t,W,fW,G,ht,(Nat.cast_le.mpr ht').trans hp,
    fun i => (hd i).trans (Nat.pow_le_pow_right hi hb),hg.small,by rwa [he],?_⟩
  refine h'.le.trans (μ.prob_mono ?_)
  intro x hx
  obtain ⟨v,hv,hv'⟩ := hx
  exact ⟨v,hv,hv'.le⟩

lemma NoProduct.bound (h : NoProduct u q p b m₀ A) (ht : 2 ≤ t) (hp : t ≤ p)
    (hd : ∀ i, Fintype.card (W i) ≤ Fintype.card I ^ b)
    (hg : Op G R) (hr : 1 ≤ R)
    {P : ∀ i, Mat (W i)} (hs : ∀ i, Op (P i) 1)
    (ha : ∀ i, ∃ H : High (front u (face G i)) (1/q), P i = 1-H.Q) :
    Usual μ q 20000 (fun x => ∀ v : ∀ i, W i → ℝ,
      (∀ i, vnorm (v i) ≤ 1) →
      |((tensorMap P * G) *ᵥ u.v x) ⬝ᵥ product v| ≤ R/(m₀:ℝ)^(t^A)) := by
  have hr' : 0 < R := by linarith
  have hu := h ht hp hd _ (normalize ((tensor_unit hs).on_left hg) hr')
    (compressed hs ha hr)
  refine hu.mono fun x _ hx v hv => ?_
  have he := hx _ hv
  rw [smul_mulVec,smul_dotProduct,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hr'),
    inv_mul_le_iff₀ hr',mul_one_div] at he
  exact he

def Restricted (u : Signal μ I) (G : Matrix (∀ i, W i) I ℝ) (δ R : ℝ) (x : X) : Prop :=
  ∀ v : ∀ i, W i → ℝ, (∀ i, vnorm (v i) ≤ 1) →
    (∀ i, quad (front u (face G i)) (v i) ≤ 100*δ^2) →
    |(G *ᵥ u.v x) ⬝ᵥ product v| ≤ R

lemma check_small (g : Room k q) (hd : 1/q ≤ δ)
    {i : Fin t} {v : W i → ℝ} {x : X} {Q : Mat (W i)}
    (h : Checked u (face G i) Q q x) (hv : vnorm v ≤ 1)
    (he : quad (front u (face G i)) v ≤ 100*δ^2) :
    vnorm (test (face G i) (u.v x) (Q *ᵥ v)) ≤ 20*δ := by
  have hq := g.pos
  have hp : 0 ≤ δ := (by positivity : 0 ≤ 1/q).trans hd
  have h₁ : 1/q^6 ≤ δ^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hd 2)
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) (g.mono (by decide))
  exact le_of_sq_le_sq ((h _ hv).trans (by nlinarith only [h₁,he,sq_nonneg δ])) (by positivity)

lemma restricted_pair (g : Room k q) (hd : 1/q ≤ δ)
    (H : ∀ i, High (front u (face G i)) (1/q))
    {x : X} (h : ∀ i, Checked u (face G i) (H i).Q q x)
    (he : ∀ v : ∀ i, W i → ℝ, (∀ i, vnorm (v i) ≤ 1) →
      |((tensorMap (fun i => 1-(H i).Q) * G) *ᵥ u.v x) ⬝ᵥ product v| ≤ R) :
    Restricted u G δ (R + t*(20*δ)) x := by
  intro v hv ht
  let P := fun i => 1-(H i).Q
  let w := fun i => P i *ᵥ v i
  have hw (i) : vnorm (w i) ≤ 1 := by simpa only [one_mul] using (H i).comp_op.eval (hv i)
  have hh : |(G *ᵥ u.v x) ⬝ᵥ product w| ≤ R := by
    have hs (i) : (P i)ᵀ = P i := by unfold P; rw [transpose_sub,transpose_one,(H i).symm]
    have he' := he v hv
    change |((tensorMap P * G) *ᵥ u.v x) ⬝ᵥ product v| ≤ R at he'
    rwa [← mulVec_mulVec,dotProduct_comm,mv_dot,tensorMap_transpose,funext hs,
      tensorMap_apply,dotProduct_comm] at he'
  have h₀ := telescope G (u.v x) hv hw
  have hl : ∑ i, vnorm (test (face G i) (u.v x) (v i - w i)) ≤ t * (20*δ) := by
    refine le_trans (b:=∑ _i : Fin t, 20*δ) (sum_le_sum fun i _ => ?_)
      (by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin])
    have hi : v i - w i = (H i).Q *ᵥ v i := by
      unfold w P
      rw [sub_mulVec,one_mulVec,sub_sub_cancel]
    rw [hi]
    exact check_small g hd (h i) (hv i) (ht i)
  have ha := abs_sub_abs_le_abs_sub ((G *ᵥ u.v x) ⬝ᵥ product v) ((G *ᵥ u.v x) ⬝ᵥ product w)
  linarith only [ha,h₀,hl,hh]

theorem NoProduct.restrict (g : Room k q) (h : NoProduct u q p b m₀ A)
    (hc : Scalar μ k 1 u.v) (ht : 2 ≤ t) (hp : t ≤ p) (hq : (t:ℝ) ≤ q)
    (hd : ∀ i, Fintype.card (W i) ≤ Fintype.card I ^ b)
    (hg : Op G R) (hr : 1 ≤ R) (hs : R ≤ q) (he : 1/q ≤ δ) :
    Usual μ q 19999 (Restricted u G δ (R/(m₀:ℝ)^(t^A) + t*(20*δ))) := by
  have hq' := g.pos
  have hδ : 0 < 1/q := by positivity
  let H := fun i => High.make (front_psd u (face G i)) hδ.le
  have hd' : R^2 ≤ (1/q)*q^25 := by
    refine (pow_le_pow_left₀ hg.nn hs 2).trans ?_
    rw [pow_succ' q 24,one_div,← mul_assoc,inv_mul_cancel₀ hq'.ne',one_mul]
    exact g.mono (by decide)
  have hu : Usual μ q 20000 (fun x => ∀ i, Checked u (face G i) (H i).Q q x) := by
    have h₀ := (Nat.cast_le.mpr (Fintype.card_fin t).le).trans hq
    refine Usual.every g (by decide) (h₀.trans g.short) fun i => ?_
    exact ((H i).check g hδ (axis_op hg i) hs hd' hc).trans
      (exp_le_exp.mpr (neg_le_neg (g.mono (by decide))))
  have hv := h.bound ht hp hd hg hr (P:=fun i => 1-(H i).Q) (fun i => (H i).comp_op)
    (fun i => ⟨H i,rfl⟩)
  exact (hu.and hv g).mono fun x _ hx => restricted_pair g he H hx.1 hx.2

end LogRank.TangentArity.Cut
end
