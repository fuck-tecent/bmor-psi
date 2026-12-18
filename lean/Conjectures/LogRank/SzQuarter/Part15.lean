import Conjectures.LogRank.SzQuarter.Part14

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.ScaleAlgebra.Comparison
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J : Type} [Fintype I] [Fintype J]
variable {R : Mat (I × J)} {E X : Mat I} {F Y : Mat J} {c : ℝ}

lemma response_extreme (hr : R.PosSemidef) (hx : X ∈ coneBall I) (hy : Y.PosSemidef)
    (hm : ∀ U ∈ coneBall I, probe R U Y ≤ probe R X Y) :
    response R Y = probe R X Y • X := by
  rw [probe_response]
  apply cone_extreme (response_psd hr hy) hx
  intro U hu
  simpa only [probe_response] using hm U hu

lemma compare_ball (hr : R.PosSemidef) (hc : 0 ≤ c) (he : E.PosDef) (hf : F.PosDef)
    (hl : ∀ U : Mat I, U.PosSemidef → probe R U F ≤ c * ip U E)
    (hk : ∀ V : Mat J, V.PosSemidef → probe R E V ≤ c * ip V F)
    (hx : X ∈ coneBall I) (hy : Y ∈ coneBall J) : probe R X Y ≤ c := by
  obtain ⟨⟨U,V⟩,⟨hu,hv⟩,hm⟩ := (coneBall_compact.prod coneBall_compact).exists_isMaxOn
    (coneBall_nonempty.prod coneBall_nonempty) (probe_continuous R).continuousOn
  have hm' {A : Mat I} {B : Mat J} (ha : A ∈ coneBall I) (hb : B ∈ coneBall J) :
      probe R A B ≤ probe R U V := hm (a := (A,B)) ⟨ha,hb⟩
  refine (hm' hx hy).trans ?_
  have hu' : response R V = probe R U V • U :=
    response_extreme hr hu hv.1 (fun W hw => hm' hw hv)
  have hv' : response (turn R) U = probe R U V • V := by
    rw [probe_comm]
    apply response_extreme (turn_psd hr) hv hu.1
    intro W hw
    rw [← probe_comm,← probe_comm]
    exact hm' hu hw
  have hlu := hl U hu.1
  have hkv := hk V hv.1
  rw [probe_response_right,hv',ip_smul_right,ip_comm F V] at hlu
  rw [probe_response,hu',ip_smul_right,ip_comm E U] at hkv
  by_cases hz : U = 0
  · rw [probe_response,hz,ip_zero]
    exact hc
  have hp := add_pos_of_pos_of_nonneg (ip_pos hu.1 hz he) (ip_nonneg hv.1 hf.posSemidef)
  apply le_of_mul_le_mul_right _ hp
  rw [mul_add,mul_add,add_comm (c * _)]
  exact add_le_add hkv hlu

open scoped ComplexOrder

lemma cone_normalize (hx : X.PosSemidef) (hx' : 0 < fnorm X) :
    (fnorm X)⁻¹ • X ∈ coneBall I := by
  refine ⟨hx.smul (by positivity),?_⟩
  rw [fnorm_scale,abs_of_pos (by positivity),inv_mul_cancel₀ hx'.ne']

theorem compare_probe (hr : R.PosSemidef) (hc : 0 ≤ c) (he : E.PosDef) (hf : F.PosDef)
    (hl : ∀ U : Mat I, U.PosSemidef → probe R U F ≤ c * ip U E)
    (hk : ∀ V : Mat J, V.PosSemidef → probe R E V ≤ c * ip V F)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    probe R X Y ≤ c * fnorm X * fnorm Y := by
  by_cases h : X = 0
  · rw [probe_response,h,ip_zero,fnorm_zero.mpr rfl,mul_zero,zero_mul]
  by_cases k : Y = 0
  · rw [probe_response_right,k,ip_zero,fnorm_zero.mpr rfl,mul_zero]
  have hx' := fnorm_pos.mpr h
  have hy' := fnorm_pos.mpr k
  have hm := compare_ball hr hc he hf hl hk (cone_normalize hx hx') (cone_normalize hy hy')
  rw [probe_smul,inv_mul_le_iff₀ hx',inv_mul_le_iff₀ hy'] at hm
  exact hm.trans_eq (by ring)

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Sandwich
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped ComplexOrder

variable {I J : Type} [Fintype I] [Fintype J]
variable {R : Mat (I × J)} {E X : Mat I} {F Y : Mat J}

def cost (E X : Mat I) : ℝ := (E * X * E * X).trace

lemma cost_comm (E X : Mat I) : cost E X = cost X E := by
  rw [cost,cost,trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma cost_transport (A : Mat I) (B : Mat J) (P : Matrix J I ℝ) :
    cost A (Pᵀ * B * P) = cost B (P * A * Pᵀ) := by
  rw [cost_comm B]
  simp only [cost,Matrix.mul_assoc]
  rw [trace_mul_comm P]
  simp only [Matrix.mul_assoc]

lemma close_zero {f : ℝ → ℝ} (c : ℝ) (hf : Continuous f)
    (h : ∀ t : ℝ, 0 < t → c ≤ f t) : c ≤ f 0 := by
  have hk : Set.Ioi 0 ⊆ {t | c ≤ f t} := fun t ht => h t ht
  have hh := closure_minimal hk (isClosed_le continuous_const hf)
  rw [closure_Ioi] at hh
  exact hh (show (0:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl)

variable [DecidableEq I] [DecidableEq J]

lemma cost_fnorm (he : E.PosSemidef) (hx : X.PosSemidef) :
    cost E X = fnorm (root he * X * root he) ^ 2 := by
  rw [fnorm_sq,hs2_trace,transpose_mul,transpose_mul,root_symm,symm_of_psd hx,cost]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (root he)]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (root he) (root he),root_mul,
    Matrix.mul_assoc _ (root he) (root he),root_mul,trace_mul_comm _ E]
  simp only [Matrix.mul_assoc]

lemma cost_nonneg (he : E.PosSemidef) (hx : X.PosSemidef) : 0 ≤ cost E X := by
  rw [cost_fnorm he hx]
  exact sq_nonneg _

lemma restore (he : E.PosDef) (X : Mat I) :
    ((root he.posSemidef)⁻¹)ᵀ * (root he.posSemidef * X * root he.posSemidef) *
      (root he.posSemidef)⁻¹ = X := by
  rw [inv_symm (root_pd he),← Matrix.mul_assoc,← Matrix.mul_assoc,
    left_inv (root_pd he),Matrix.one_mul,Matrix.mul_assoc,right_inv (root_pd he),Matrix.mul_one]

lemma inv_root_act (he : E.PosDef) :
    (root he.posSemidef)⁻¹ * E = root he.posSemidef := by
  calc
    _ = (root he.posSemidef)⁻¹ * (root he.posSemidef * root he.posSemidef) := by rw [root_mul]
    _ = _ := by rw [← Matrix.mul_assoc,left_inv (root_pd he),Matrix.one_mul]

lemma inv_root_act' (he : E.PosDef) :
    E * ((root he.posSemidef)⁻¹)ᵀ = root he.posSemidef := by
  have ht := congrArg Matrix.transpose (inv_root_act he)
  rwa [transpose_mul,pd_symm he,root_symm] at ht

lemma inv_root_upper (he : E.PosDef) {A : Mat I} (ha : Dom A (E * E)) (hx : X.PosSemidef) :
    ip (((root he.posSemidef)⁻¹)ᵀ * X * (root he.posSemidef)⁻¹) A ≤ ip X E := by
  let P := (root he.posSemidef)⁻¹
  rw [ip,ip,symm_of_psd (psd_compress hx P),symm_of_psd hx,trace_mul_comm]
  refine (ha.pair (psd_compress hx P)).trans_eq ?_
  change (E * E * (Pᵀ * X * P)).trace = _
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc E E Pᵀ,inv_root_act' he,
    trace_mul_comm _ P,← Matrix.mul_assoc,← Matrix.mul_assoc,
    inv_root_act he,root_mul,trace_mul_comm]

lemma sandwich_pd (hr : R.PosSemidef) (he : E.PosDef) (hf : F.PosDef)
    (ha : Dom (ptr (turn R)) (E * E)) (hb : Dom (ptr R) (F * F))
    (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    probe R X Y ^ 2 ≤ cost E X * cost F Y := by
  let P := (root he.posSemidef)⁻¹
  let Q := (root hf.posSemidef)⁻¹
  let S := (P ⊗ₖ Q) * R * (P ⊗ₖ Q)ᵀ
  have hs : S.PosSemidef := by
    simpa only [transpose_transpose] using psd_compress hr (P ⊗ₖ Q)ᵀ
  have hl (U : Mat I) (hu : U.PosSemidef) : probe S U F ≤ 1 * ip U E := by
    unfold S
    rw [probe_compress,inv_root_congr hf,probe_one,one_mul]
    exact inv_root_upper he ha hu
  have hk (V : Mat J) (hv : V.PosSemidef) : probe S E V ≤ 1 * ip V F := by
    unfold S
    rw [probe_compress,inv_root_congr he,probe_one_left,one_mul]
    exact inv_root_upper hf hb hv
  have hx' : (root he.posSemidef * X * root he.posSemidef).PosSemidef := by
    simpa only [root_symm] using psd_compress hx (root he.posSemidef)
  have hy' : (root hf.posSemidef * Y * root hf.posSemidef).PosSemidef := by
    simpa only [root_symm] using psd_compress hy (root hf.posSemidef)
  have h := compare_probe hs zero_le_one he hf hl hk hx' hy'
  unfold S at h
  rw [probe_compress,restore he,restore hf,one_mul] at h
  rw [cost_fnorm he.posSemidef hx,cost_fnorm hf.posSemidef hy,← mul_pow]
  exact pow_le_pow_left₀ (probe_nonneg hr hx hy) h _

lemma square_reg (he : E.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    Dom (E * E) ((t • (1 : Mat I) + E) * (t • (1 : Mat I) + E)) := by
  apply Dom.of_psd
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,← add_assoc _ (E * (t • 1)),add_sub_cancel_right]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  exact (((PosSemidef.one.smul ht).smul ht).add (he.smul ht)).add (he.smul ht)

omit [DecidableEq I] [DecidableEq J] in

theorem sandwich (hr : R.PosSemidef) (he : E.PosSemidef) (hf : F.PosSemidef)
    (ha : Dom (ptr (turn R)) (E * E)) (hb : Dom (ptr R) (F * F))
    (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    probe R X Y ^ 2 ≤ cost E X * cost F Y := by
  let f (t : ℝ) := cost (t • (1 : Mat I) + E) X * cost (t • (1 : Mat J) + F) Y
  have h (t : ℝ) (ht : 0 < t) : probe R X Y ^ 2 ≤ f t :=
    sandwich_pd hr ((PosDef.one.smul ht).add_posSemidef he)
      ((PosDef.one.smul ht).add_posSemidef hf) (ha.trans (square_reg he ht.le))
      (hb.trans (square_reg hf ht.le)) hx hy
  have hc : Continuous f := by unfold f cost; fun_prop
  simpa [f] using close_zero _ hc h

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.DualCut
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped ComplexOrder

variable {I J K L U V : Type}
  [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype U] [Fintype V]

lemma ip_cogram (Z : Matrix I U ℝ) (X : Mat I) :
    ip (Z * Zᵀ) X = ip Z (X * Z) := by
  rw [ip,ip,transpose_mul,transpose_transpose,Matrix.mul_assoc,trace_mul_comm,
    Matrix.mul_assoc]

lemma probe_cogram (Z : Matrix (I × J) U ℝ) (P : Matrix K I ℝ) (Q : Matrix L J ℝ) :
    hs2 ((P ⊗ₖ Q) * Z) = probe (Z * Zᵀ) (Pᵀ * P) (Qᵀ * Q) := by
  rw [probe,mul_kronecker_mul,← kron_trans,ip_cogram,← ip_self,ip_adjoint,
    Matrix.mul_assoc]

omit [Fintype K] in
lemma tr_congr (P : Matrix K I ℝ) {S : Mat I} (hs : S.PosSemidef) :
    (P * S * Pᵀ).PosSemidef := by
  simpa only [transpose_transpose] using psd_compress hs Pᵀ

lemma gram_tr {S : Mat I} (hs : S.PosSemidef) :
    fnorm (root hs)^2 = S.trace := by rw [fnorm_sq,hs2_tr,root_gram]

lemma real_square_of_square_le {x y : ℝ} (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y :=
  (abs_le_of_sq_le_sq' h hy).2

variable {S : Mat I} {T : Mat J} {c : ℝ}
variable [DecidableEq K] [DecidableEq L]

lemma inv_cost {C X : Mat K} (hc : C.PosSemidef) (hx : X.PosDef)
    (hd : Dom C (X * X)) : cost X⁻¹ C ≤ C.trace := by
  have h := hd.compress X⁻¹
  rw [inv_symm hx,← Matrix.mul_assoc X⁻¹ X,left_inv hx,Matrix.one_mul,right_inv hx] at h
  rw [cost]
  exact (h.pair hc).trans_eq (by rw [Matrix.one_mul])

lemma inv_pair (Z : Matrix (K × L) U ℝ) (w : Matrix (I × J) U ℝ)
    (P : Matrix K I ℝ) (Q : Matrix L J ℝ)
    {X : Mat K} {Y : Mat L} (hx : X.PosDef) (hy : Y.PosDef) :
    ip ((X ⊗ₖ Y) * Z) (((X⁻¹ * P) ⊗ₖ (Y⁻¹ * Q)) * w) = ip Z ((P ⊗ₖ Q) * w) := by
  rw [ip_adjoint,kron_trans,pd_symm hx,pd_symm hy,← Matrix.mul_assoc,
    ← mul_kronecker_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,right_inv hx,right_inv hy,
    Matrix.one_mul,Matrix.one_mul]

omit [Fintype I] in
lemma inv_gram {X : Mat K} (hx : X.PosDef) (P : Matrix K I ℝ) :
    ((root hx.posSemidef)⁻¹ * P)ᵀ * ((root hx.posSemidef)⁻¹ * P) = Pᵀ * X⁻¹ * P := by
  rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Pᵀ,inv_root_gram hx]

lemma dual_cut_pd (Z : Matrix (K × L) U ℝ) (w : Matrix (I × J) U ℝ)
    (P : Matrix K I ℝ) (Q : Matrix L J ℝ)
    (hs : S.PosSemidef) (ht : T.PosSemidef)
    (ha : Dom (ptr (turn (w * wᵀ))) (S * S)) (hb : Dom (ptr (w * wᵀ)) (T * T))
    (hz : ∀ X : Mat K, X.PosSemidef → ∀ Y : Mat L, Y.PosSemidef →
      probe (Z * Zᵀ) X Y ≤ c * fnorm X * fnorm Y)
    {X : Mat K} {Y : Mat L} (hx : X.PosDef) (hy : Y.PosDef)
    (hp : Dom (P * S * Pᵀ) (X * X)) (hq : Dom (Q * T * Qᵀ) (Y * Y)) :
    (ip Z ((P ⊗ₖ Q) * w)^2)^2 ≤
      (c * fnorm X * fnorm Y)^2 * ((P * S * Pᵀ).trace * (Q * T * Qᵀ).trace) := by
  let A := root hx.posSemidef
  let B := root hy.posSemidef
  let z := (A ⊗ₖ B) * Z
  let v := ((A⁻¹ * P) ⊗ₖ (B⁻¹ * Q)) * w
  have hz' : hs2 z ≤ c * fnorm X * fnorm Y := by
    unfold z A B
    rw [probe_cogram,root_gram,root_gram]
    exact hz _ hx.posSemidef _ hy.posSemidef
  have hv : (hs2 v)^2 ≤ (P * S * Pᵀ).trace * (Q * T * Qᵀ).trace := by
    unfold v A B
    rw [probe_cogram,inv_gram hx,inv_gram hy]
    have hp' := psd_compress hx.inv.posSemidef P
    have hq' := psd_compress hy.inv.posSemidef Q
    refine (sandwich (cogram_psd w) hs ht ha hb hp' hq').trans ?_
    have hn := cost_nonneg ht hq'
    rw [cost_transport] at hn
    rw [cost_transport,cost_transport T]
    exact mul_le_mul (inv_cost (tr_congr P hs) hx hp) (inv_cost (tr_congr Q ht) hy hq)
      hn (tr_congr P hs).trace_nonneg
  have he : ip z v = ip Z ((P ⊗ₖ Q) * w) := inv_pair Z w P Q (root_pd hx) (root_pd hy)
  rw [← he]
  refine (pow_le_pow_left₀ (sq_nonneg _) (hs2_cs z v) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (hs2_nn _) hz' 2) hv (sq_nonneg _) (sq_nonneg _)

omit [DecidableEq K] [DecidableEq L] in

theorem dual_cut (Z : Matrix (K × L) U ℝ) (w : Matrix (I × J) U ℝ)
    (P : Matrix K I ℝ) (Q : Matrix L J ℝ)
    (hc : 0 ≤ c) (hs : S.PosSemidef) (ht : T.PosSemidef)
    (ha : Dom (ptr (turn (w * wᵀ))) (S * S)) (hb : Dom (ptr (w * wᵀ)) (T * T))
    (hz : ∀ X : Mat K, X.PosSemidef → ∀ Y : Mat L, Y.PosSemidef →
      probe (Z * Zᵀ) X Y ≤ c * fnorm X * fnorm Y) :
    ip Z ((P ⊗ₖ Q) * w)^2 ≤ c * (P * S * Pᵀ).trace * (Q * T * Qᵀ).trace := by
  let C := P * S * Pᵀ
  let D := Q * T * Qᵀ
  have hp : C.PosSemidef := tr_congr P hs
  have hq : D.PosSemidef := tr_congr Q ht
  let X (t : ℝ) := t • (1 : Mat K) + root hp
  let Y (t : ℝ) := t • (1 : Mat L) + root hq
  let f (t : ℝ) := (c * fnorm (X t) * fnorm (Y t))^2 * (C.trace * D.trace)
  have h (t : ℝ) (ht' : 0 < t) : (ip Z ((P ⊗ₖ Q) * w)^2)^2 ≤ f t := by
    have hx : (X t).PosDef := (PosDef.one.smul ht').add_posSemidef (root_psd hp)
    have hy : (Y t).PosDef := (PosDef.one.smul ht').add_posSemidef (root_psd hq)
    have hl := square_reg (root_psd hp) ht'.le
    have hk := square_reg (root_psd hq) ht'.le
    rw [root_mul] at hl hk
    exact dual_cut_pd Z w P Q hs ht ha hb hz hx hy hl hk
  have hf : Continuous f := by
    unfold f X Y fnorm
    simp only [hs2_trace]
    fun_prop
  have ht0 := close_zero _ hf h
  apply real_square_of_square_le (mul_nonneg (mul_nonneg hc hp.trace_nonneg) hq.trace_nonneg)
  refine ht0.trans_eq ?_
  simp only [f,X,Y,zero_smul,zero_add,mul_pow,gram_tr]
  ring

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Action
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J K L M N U V : Type}

def act [Fintype I] [Fintype J] (P : Matrix K I ℝ) (Q : Matrix L J ℝ)
    (X : Matrix I J ℝ) : Matrix K L ℝ := P * X * Qᵀ

def energy [Fintype I] [Fintype J] (X : Matrix I J ℝ) (P : Mat I) (Q : Mat J) :=
  ip X (act P Q X)

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma act_one [DecidableEq I] [DecidableEq J] (X : Matrix I J ℝ) : act 1 1 X = X := by
  rw [act,transpose_one,Matrix.one_mul,Matrix.mul_one]

lemma act_comp (P : Matrix M K ℝ) (Q : Matrix N L ℝ)
    (A : Matrix K I ℝ) (B : Matrix L J ℝ) (X : Matrix I J ℝ) :
    act P Q (act A B X) = act (P * A) (Q * B) X := by
  simp only [act,transpose_mul,Matrix.mul_assoc]

omit [Fintype K] [Fintype L] in
lemma act_tr (P : Matrix K I ℝ) (Q : Matrix L J ℝ) (X : Matrix I J ℝ) :
    (act P Q X)ᵀ = act Q P Xᵀ := by
  rw [act,act,transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc]

lemma act_adjoint (P : Matrix K I ℝ) (Q : Matrix L J ℝ)
    (X : Matrix I J ℝ) (Y : Matrix K L ℝ) :
    ip (act P Q X) Y = ip X (act Pᵀ Qᵀ Y) := by
  rw [ip,act_tr,act,act,ip,transpose_transpose,Matrix.mul_assoc,
    Matrix.mul_assoc Q,trace_mul_comm Q]
  simp only [Matrix.mul_assoc]

lemma act_pair (P A : Matrix K I ℝ) (Q B : Matrix L J ℝ) (X Y : Matrix I J ℝ) :
    ip (act P Q X) (act A B Y) = ip X (act (Pᵀ * A) (Qᵀ * B) Y) := by
  rw [act_adjoint,act_comp]

lemma act_norm (P : Matrix K I ℝ) (Q : Matrix L J ℝ) (X : Matrix I J ℝ) :
    hs2 (act P Q X) = energy X (Pᵀ * P) (Qᵀ * Q) := by
  rw [← ip_self,act_pair,energy]

omit [Fintype K] [Fintype L] in
lemma act_smul (a b : ℝ) (P : Matrix K I ℝ) (Q : Matrix L J ℝ) (X : Matrix I J ℝ) :
    act (a • P) (b • Q) X = (a * b) • act P Q X := by
  rw [act,act,transpose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

omit [Fintype K] [Fintype L] in
lemma act_scale (a : ℝ) (P : Matrix K I ℝ) (Q : Matrix L J ℝ) (X : Matrix I J ℝ) :
    act P Q (a • X) = a • act P Q X := by
  rw [act,act,Matrix.mul_smul,Matrix.smul_mul]

lemma energy_scale (X : Matrix I J ℝ) (P : Mat I) (Q : Mat J) (a b : ℝ) :
    energy X (a • P) (b • Q) = a * b * energy X P Q := by
  rw [energy,energy,act_smul,ip_smul_right]

lemma energy_flip (X : Matrix I J ℝ) (P : Mat I) (Q : Mat J) :
    energy X P Q = ip P (act X X Q) := by
  rw [energy,act,act,ip_comm X,ip,ip,transpose_mul,transpose_mul,transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm Q,Matrix.mul_assoc,trace_mul_comm Xᵀ]
  simp only [Matrix.mul_assoc]

lemma energy_tr (X : Matrix I J ℝ) (P : Mat I) (Q : Mat J) :
    energy Xᵀ Q P = energy X P Q := by
  rw [energy,energy,← act_tr,ip,ip,transpose_transpose,
    ← trace_transpose (X * _),transpose_mul,transpose_transpose,trace_mul_comm]

lemma energy_nonneg (X : Matrix I J ℝ) {P : Mat I} {Q : Mat J}
    (hp : P.PosSemidef) (hq : Q.PosSemidef) : 0 ≤ energy X P Q := by
  rw [energy_flip]
  exact ip_nonneg hp (tr_congr X hq)

lemma energy_mono_left (X : Matrix I J ℝ) {P P' : Mat I} {Q : Mat J}
    (hq : Q.PosSemidef) (he : Dom P P') : energy X P Q ≤ energy X P' Q := by
  have hs : (act X X Q)ᵀ = act X X Q := symm_of_psd (tr_congr X hq)
  rw [energy_flip,energy_flip,ip_comm,ip_comm P',ip,ip,hs,trace_mul_comm,trace_mul_comm _ P']
  exact he.pair (tr_congr X hq)

lemma energy_mono (X : Matrix I J ℝ) {P P' : Mat I} {Q Q' : Mat J}
    (hp : P'.PosSemidef) (hq : Q.PosSemidef) (he : Dom P P') (hf : Dom Q Q') :
    energy X P Q ≤ energy X P' Q' := by
  refine (energy_mono_left X hq he).trans ?_
  rw [← energy_tr,← energy_tr X P' Q']
  exact energy_mono_left Xᵀ hp hf

lemma act_kron (P : Matrix M I ℝ) (Q : Matrix N J ℝ) (A : Matrix U K ℝ)
    (B : Matrix V L ℝ) (X : Matrix I J ℝ) (Y : Matrix K L ℝ) :
    act (P ⊗ₖ A) (Q ⊗ₖ B) (X ⊗ₖ Y) = act P Q X ⊗ₖ act A B Y := by
  simp only [act,mul_kronecker_mul,kron_trans]

lemma energy_kron (X : Matrix I J ℝ) (Y : Matrix K L ℝ)
    (P : Mat I) (Q : Mat J) (A : Mat K) (B : Mat L) :
    energy (X ⊗ₖ Y) (P ⊗ₖ A) (Q ⊗ₖ B) = energy X P Q * energy Y A B := by
  simp only [energy,act_kron,ip,kron_trans,← mul_kronecker_mul,trace_kronecker]

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Realign
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J K L U V W T : Type}

def realign (X : Matrix (I × U) (J × V) ℝ) : Matrix (I × J) (U × V) ℝ :=
  Matrix.of fun p q => X (p.1,q.1) (p.2,q.2)

lemma realign_apply (X : Matrix (I × U) (J × V) ℝ) (i : I) (j : J) (u : U) (v : V) :
    realign X (i,j) (u,v) = X (i,u) (j,v) := rfl

lemma realign_invol (X : Matrix (I × U) (J × V) ℝ) :
    realign (realign X) = X := rfl

lemma realign_sub (X Y : Matrix (I × U) (J × V) ℝ) :
    realign (X - Y) = realign X - realign Y := rfl

lemma realign_smul (a : ℝ) (X : Matrix (I × U) (J × V) ℝ) :
    realign (a • X) = a • realign X := rfl

variable [Fintype I] [Fintype J] [Fintype U] [Fintype V]

lemma ip_realign (X Y : Matrix (I × U) (J × V) ℝ) :
    ip (realign X) (realign Y) = ip X Y := by
  simp only [ip_sum,Fintype.sum_prod_type,realign_apply]
  exact sum_congr rfl fun _ _ => sum_comm

lemma hs2_realign (X : Matrix (I × U) (J × V) ℝ) : hs2 (realign X) = hs2 X := by
  rw [← ip_self,ip_realign,ip_self]

lemma realign_act (P : Matrix K I ℝ) (Q : Matrix L J ℝ)
    (A : Matrix W U ℝ) (B : Matrix T V ℝ) (X : Matrix (I × U) (J × V) ℝ) :
    realign (act (P ⊗ₖ A) (Q ⊗ₖ B) X) = act (P ⊗ₖ Q) (A ⊗ₖ B) (realign X) := by
  ext ⟨k,l⟩ ⟨w,t⟩
  simp only [act,realign_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    transpose_apply,kron_entry,Finset.sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun j _ => ?_
  ring

def density (G : Matrix (I × U) (J × V) ℝ) (A : Mat U) (B : Mat V) : Mat (I × J) :=
  act (realign G) (realign G) (A ⊗ₖ B)

omit [Fintype I] [Fintype J] in
lemma density_psd (G : Matrix (I × U) (J × V) ℝ) {A : Mat U} {B : Mat V}
    (ha : A.PosSemidef) (hb : B.PosSemidef) : (density G A B).PosSemidef :=
  tr_congr _ (kron_psd ha hb)

lemma probe_density (G : Matrix (I × U) (J × V) ℝ)
    (A : Mat U) (B : Mat V) (X : Mat I) (Y : Mat J) :
    probe (density G A B) X Y = energy G (X ⊗ₖ A) (Y ⊗ₖ B) := by
  rw [energy,← ip_realign,realign_act,← energy,energy_flip,probe,density,ip_comm]

omit [Fintype I] [Fintype J] in
lemma density_sq (G : Matrix (I × U) (J × V) ℝ) (A : Mat U) (B : Mat V) :
    (realign G * (A ⊗ₖ B)ᵀ) * (realign G * (A ⊗ₖ B)ᵀ)ᵀ = density G (Aᵀ * A) (Bᵀ * B) := by
  rw [density,act,transpose_mul,transpose_transpose,mul_kronecker_mul,← kron_trans]
  simp only [Matrix.mul_assoc]

def interleave (X : Matrix (I × U) (J × V) ℝ) (Y : Matrix (K × W) (L × T) ℝ) :
    Matrix ((I × K) × (U × W)) ((J × L) × (V × T)) ℝ :=
  (X ⊗ₖ Y).submatrix (Equiv.prodProdProdComm _ _ _ _) (Equiv.prodProdProdComm _ _ _ _)

omit [Fintype I] [Fintype J] [Fintype U] [Fintype V] in
lemma realign_interleave (X : Matrix (I × U) (J × V) ℝ) (Y : Matrix (K × W) (L × T) ℝ) :
    realign (interleave X Y) = interleave (realign X) (realign Y) := rfl

omit [Fintype I] [Fintype J] [Fintype U] [Fintype V] in
lemma interleave_tr (X : Matrix (I × U) (J × V) ℝ) (Y : Matrix (K × W) (L × T) ℝ) :
    (interleave X Y)ᵀ = interleave Xᵀ Yᵀ := rfl

omit [Fintype I] [Fintype U] in
lemma interleave_mul {I' J' K' L' : Type} [Fintype L] [Fintype T]
    (X : Matrix (I × U) (J × V) ℝ) (Y : Matrix (K × W) (L × T) ℝ)
    (P : Matrix (J × V) (I' × J') ℝ) (Q : Matrix (L × T) (K' × L') ℝ) :
    interleave X Y * interleave P Q = interleave (X * P) (Y * Q) := by
  rw [interleave,interleave,interleave,Matrix.submatrix_mul_equiv,mul_kronecker_mul]

omit [Fintype I] [Fintype J] [Fintype U] [Fintype V] in
lemma interleave_kron (P : Matrix K I ℝ) (Q : Matrix L J ℝ)
    (A : Matrix W U ℝ) (B : Matrix T V ℝ) :
    interleave (P ⊗ₖ A) (Q ⊗ₖ B) = ((P ⊗ₖ Q) ⊗ₖ (A ⊗ₖ B)) := by
  ext i j
  simp only [interleave,Matrix.submatrix_apply,Equiv.prodProdProdComm_apply,kron_entry]
  ring

omit [Fintype I] [Fintype J] in
lemma interleave_ptr [Fintype W] (X : Mat (U × I)) (Y : Mat (W × J)) :
    ptr (interleave X Y) = ptr X ⊗ₖ ptr Y := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [ptr,of_apply,Fintype.sum_prod_type,interleave,Matrix.submatrix_apply,
    Equiv.prodProdProdComm_apply,kron_entry]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

omit [Fintype I] [Fintype J] [Fintype U] [Fintype V] in
lemma interleave_turn (X : Mat (I × U)) (Y : Mat (J × V)) :
    turn (interleave X Y) = interleave (turn X) (turn Y) := rfl

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Transport
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J K L M N U : Type}

def via (e : K ≃ I) (f : L ≃ J) (X : Matrix I J ℝ) : Matrix K L ℝ :=
  X.submatrix e f

def pull (e : K ≃ I) (X : Mat I) : Mat K := via e e X

lemma via_apply (e : K ≃ I) (f : L ≃ J) (X : Matrix I J ℝ) (i : K) (j : L) :
    via e f X i j = X (e i) (f j) := rfl

lemma pull_apply (e : K ≃ I) (X : Mat I) (i j : K) :
    pull e X i j = X (e i) (e j) := rfl

lemma via_comp (e : K ≃ I) (f : L ≃ J) (g : M ≃ K) (h : N ≃ L) (X : Matrix I J ℝ) :
    via g h (via e f X) = via (g.trans e) (h.trans f) X := rfl

lemma pull_comp (e : K ≃ I) (g : M ≃ K) (X : Mat I) :
    pull g (pull e X) = pull (g.trans e) X := rfl

@[simp] lemma via_cancel (e : K ≃ I) (f : L ≃ J) (X : Matrix I J ℝ) :
    via e.symm f.symm (via e f X) = X := by ext; simp [via_apply]

@[simp] lemma via_cancel' (e : K ≃ I) (f : L ≃ J) (X : Matrix K L ℝ) :
    via e f (via e.symm f.symm X) = X := by ext; simp [via_apply]

@[simp] lemma pull_cancel (e : K ≃ I) (X : Mat I) : pull e.symm (pull e X) = X :=
  via_cancel e e X

@[simp] lemma pull_cancel' (e : K ≃ I) (X : Mat K) : pull e (pull e.symm X) = X :=
  via_cancel' e e X

lemma pull_injective (e : K ≃ I) : Function.Injective (pull e) :=
  Function.LeftInverse.injective (pull_cancel e)

lemma via_injective (e : K ≃ I) (f : L ≃ J) : Function.Injective (via e f) :=
  Function.LeftInverse.injective (via_cancel e f)

lemma pull_tr (e : K ≃ I) (X : Mat I) : (pull e X)ᵀ = pull e Xᵀ := rfl

lemma pull_one [DecidableEq I] [DecidableEq K] (e : K ≃ I) :
    pull e (1 : Mat I) = 1 := Matrix.submatrix_one_equiv e

lemma pull_smul (e : K ≃ I) (a : ℝ) (X : Mat I) :
    pull e (a • X) = a • pull e X := rfl

lemma via_smul (e : K ≃ I) (f : L ≃ J) (a : ℝ) (X : Matrix I J ℝ) :
    via e f (a • X) = a • via e f X := rfl

lemma pull_sum (e : K ≃ I) (s : Finset U) (X : U → Mat I) :
    pull e (∑ i ∈ s, X i) = ∑ i ∈ s, pull e (X i) := by
  ext
  simp only [pull_apply,Matrix.sum_apply]

lemma pull_prod (e : K ≃ I) (f : L ≃ J) (X : Mat I) (Y : Mat J) :
    pull (e.prodCongr f) (X ⊗ₖ Y) = pull e X ⊗ₖ pull f Y := rfl

lemma via_prod {I' J' : Type} (e : K ≃ I) (f : L ≃ J) (g : M ≃ I') (h : N ≃ J')
    (X : Matrix I I' ℝ) (Y : Matrix J J' ℝ) :
    via (e.prodCongr f) (g.prodCongr h) (X ⊗ₖ Y) = via e g X ⊗ₖ via f h Y := rfl

lemma kron_sum_right (s : Finset U) (X : Mat I) (Y : U → Mat J) :
    X ⊗ₖ (∑ i ∈ s, Y i) = ∑ i ∈ s, X ⊗ₖ Y i := by
  ext
  simp only [kron_entry,Matrix.sum_apply,Finset.mul_sum]

lemma kron_sum_left (s : Finset U) (X : U → Mat I) (Y : Mat J) :
    (∑ i ∈ s, X i) ⊗ₖ Y = ∑ i ∈ s, X i ⊗ₖ Y := by
  ext
  simp only [kron_entry,Matrix.sum_apply,Finset.sum_mul]

lemma pull_psd (e : K ≃ I) {X : Mat I} (hx : X.PosSemidef) : (pull e X).PosSemidef :=
  hx.submatrix _

lemma pull_pd (e : K ≃ I) {X : Mat I} (hx : X.PosDef) : (pull e X).PosDef :=
  hx.submatrix e.injective

variable [Fintype I] [Fintype K]

lemma pull_mul (e : K ≃ I) (X Y : Mat I) :
    pull e (X * Y) = pull e X * pull e Y := (Matrix.submatrix_mul_equiv X Y e e e).symm

lemma pull_inv [DecidableEq I] [DecidableEq K] (e : K ≃ I) (X : Mat I) :
    pull e X⁻¹ = (pull e X)⁻¹ := (Matrix.inv_submatrix_equiv X e e).symm

lemma trace_pull (e : K ≃ I) (X : Mat I) : (pull e X).trace = X.trace :=
  PowersEntropy.trace_submatrix _ _

lemma dom_pull (e : K ≃ I) {X Y : Mat I} (h : Dom X Y) : Dom (pull e X) (pull e Y) := by
  intro v
  unfold pull via
  rw [quad_submatrix,quad_submatrix]
  exact h _

lemma pull_dom (e : K ≃ I) {X Y : Mat I} (h : Dom (pull e X) (pull e Y)) : Dom X Y := by
  simpa only [pull_cancel] using dom_pull e.symm h

lemma ptr_pull (e : K ≃ I) (f : L ≃ J) (X : Mat (I × J)) :
    ptr (pull (e.prodCongr f) X) = pull f (ptr X) := by
  ext i j
  exact e.sum_comp (fun k => X (k,f i) (k,f j))

variable [Fintype J] [Fintype L]

lemma via_act (e : K ≃ I) (f : L ≃ J) (P : Mat I) (Q : Mat J) (X : Matrix I J ℝ) :
    via e f (act P Q X) = act (pull e P) (pull f Q) (via e f X) := by
  simp only [pull,via,act,transpose_submatrix,Matrix.submatrix_mul_equiv]

lemma ip_via (e : K ≃ I) (f : L ≃ J) (X Y : Matrix I J ℝ) :
    ip (via e f X) (via e f Y) = ip X Y := by
  rw [via,via,ip,ip,transpose_submatrix,Matrix.submatrix_mul_equiv,
    PowersEntropy.trace_submatrix]

lemma energy_via (e : K ≃ I) (f : L ≃ J) (P : Mat I) (Q : Mat J) (X : Matrix I J ℝ) :
    energy (via e f X) (pull e P) (pull f Q) = energy X P Q := by
  rw [energy,← via_act,ip_via,energy]

lemma energy_pull (e : K ≃ I) (f : L ≃ J) (P : Mat K) (Q : Mat L) (X : Matrix I J ℝ) :
    energy (via e f X) P Q = energy X (pull e.symm P) (pull f.symm Q) := by
  rw [← energy_via e f,pull_cancel',pull_cancel']

lemma fnorm_via (e : K ≃ I) (f : L ≃ J) (X : Matrix I J ℝ) :
    fnorm (via e f X) = fnorm X := by
  simp only [fnorm,← ip_self,ip_via]

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Division
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A W : Type} {P Q E C D : Finset A}

def trim (h : C ⊆ E) (x : Words W E) : Words W C :=
  fun i => x ⟨i.val,h i.property⟩

def portionOf (C : Finset A) (x : A → W) : Words W C := fun i => x i.val

lemma trim_trim (h : C ⊆ D) (k : D ⊆ E) (x : Words W E) :
    trim h (trim k x) = trim (h.trans k) x := rfl

lemma trim_self (h : C ⊆ C) (x : Words W C) : trim h x = x := rfl

lemma trim_portion (h : C ⊆ D) (x : A → W) :
    trim h (portionOf D x) = portionOf C x := rfl

variable [DecidableEq A]

structure Division (E C D : Finset A) : Prop where
  disj : Disjoint C D
  join : C ∪ D = E

namespace Division

lemma left (h : Division E C D) : C ⊆ E := h.join ▸ subset_union_left
lemma right (h : Division E C D) : D ⊆ E := h.join ▸ subset_union_right

lemma symm (h : Division E C D) : Division E D C := ⟨h.disj.symm,(union_comm _ _).trans h.join⟩

lemma insert (hd : Disjoint C D) : Division (C ∪ D) C D := ⟨hd,rfl⟩

lemma remaining (hs : C ⊆ E) : Division E C (E \ C) :=
  ⟨Finset.disjoint_left.mpr fun _ hp ht => (mem_sdiff.mp ht).2 hp,union_sdiff_of_subset hs⟩

def slots (h : Division E C D) : ↥C ⊕ ↥D ≃ ↥E :=
  (Equiv.Finset.union C D h.disj).trans (Equiv.subtypeEquiv (Equiv.refl A)
    (by intro a; simp only [Equiv.refl_apply,h.join]))

def words (h : Division E C D) (W : Type) : Words W E ≃ Words W C × Words W D :=
  splitWord W h.slots

lemma words_apply (h : Division E C D) (x : Words W E) :
    h.words W x = (trim h.left x,trim h.right x) := rfl

lemma symm_words_left (h : Division E C D) (z : Words W C × Words W D) :
    trim h.left ((h.words W).symm z) = z.1 := congrArg Prod.fst ((h.words W).apply_symm_apply z)

lemma symm_words_right (h : Division E C D) (z : Words W C × Words W D) :
    trim h.right ((h.words W).symm z) = z.2 := congrArg Prod.snd ((h.words W).apply_symm_apply z)

def combine (h : Division E C D) (X : Mat (Words W C)) (Y : Mat (Words W D)) :
    Mat (Words W E) := pull (h.words W) (X ⊗ₖ Y)

lemma combine_apply (h : Division E C D) (X : Mat (Words W C)) (Y : Mat (Words W D))
    (x y : Words W E) : h.combine X Y x y =
      X (trim h.left x) (trim h.left y) * Y (trim h.right x) (trim h.right y) := rfl

lemma combine_psd (h : Division E C D) [Fintype W]
    {X : Mat (Words W C)} {Y : Mat (Words W D)} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    (h.combine X Y).PosSemidef := pull_psd _ (kron_psd hx hy)

lemma combine_pd (h : Division E C D) [Fintype W]
    {X : Mat (Words W C)} {Y : Mat (Words W D)} (hx : X.PosDef) (hy : Y.PosDef) :
    (h.combine X Y).PosDef := pull_pd _ (kron_pd hx hy)

lemma trace_combine (h : Division E C D) [Fintype W]
    (X : Mat (Words W C)) (Y : Mat (Words W D)) :
    (h.combine X Y).trace = X.trace * Y.trace := by
  rw [combine,trace_pull,trace_kronecker]

lemma combine_mul (h : Division E C D) [Fintype W]
    (X X' : Mat (Words W C)) (Y Y' : Mat (Words W D)) :
    h.combine X Y * h.combine X' Y' = h.combine (X * X') (Y * Y') := by
  rw [combine,combine,← pull_mul,← mul_kronecker_mul,combine]

variable [Fintype A]

lemma all (C : Finset A) : Division univ C Cᶜ := ⟨disjoint_compl_right,by simp⟩

lemma slices (E C : Finset A) : Division E (E ∩ C) (E ∩ Cᶜ) := by
  exact ⟨Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right,
    by rw [← inter_union_distrib_left]; simp⟩

lemma outside (E C : Finset A) : Division Eᶜ (C \ E) (Cᶜ \ E) := by
  refine ⟨Disjoint.mono sdiff_subset sdiff_subset disjoint_compl_right,?_⟩
  ext
  simp only [mem_union,mem_sdiff,mem_compl]
  tauto

omit [Fintype A] in
lemma remainder (C E : Finset A) : Division C (E ∩ C) (C \ E) := by
  refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
  · exact fun _ ht hs => (mem_sdiff.mp hs).2 (mem_inter.mp ht).1
  · ext
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto

end Division

variable [Fintype A]

omit [DecidableEq A] in
def allWords (A W : Type) [Fintype A] : (A → W) ≃ Words W (univ : Finset A) where
  toFun := portionOf univ
  invFun x := fun i => x ⟨i,mem_univ i⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma all_cut (C : Finset A) :
    (allWords A W).trans ((Division.all C).words W) = cutWords W C := Equiv.ext fun _ => rfl

lemma complement_eq (E : Finset A) : univ \ E = Eᶜ := by ext; simp

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Count
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A : Type} {p q : Blocks A} {C S : Finset A}

def pf (p : Blocks A) : ℝ := ∏ C ∈ p, (C.card.factorial : ℝ)

lemma pf_pos (p : Blocks A) : 0 < pf p := by
  exact prod_pos fun C _ => Nat.cast_pos.mpr (Nat.factorial_pos _)

lemma factorial_pair (i j : ℕ) :
    (i.factorial : ℝ) * j.factorial ≤ (i+j).factorial := by
  exact_mod_cast (show i.factorial * j.factorial ≤ (i+j).factorial by
    rw [← Nat.add_choose_mul_factorial_mul_factorial, mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega)))

variable [DecidableEq A]

lemma pf_le (h : Packing p) : pf p ≤ (covered p).card.factorial := by
  induction p using Finset.induction_on with
  | empty => simp [pf]
  | @insert C p hc ih =>
    obtain ⟨_,hp,hd⟩ := (Packing.insert_iff hc).mp h
    rw [covered_insert,card_union_of_disjoint hd,pf,prod_insert hc]
    exact (mul_le_mul_of_nonneg_left (ih hp) (Nat.cast_nonneg C.card.factorial)).trans
      (factorial_pair _ _)

private lemma sum_reflected (n : ℕ) : ∑ k ∈ range n, (2:ℝ)^(n-(k+1)) ≤ 2^n := by
  have hh := geom_sum_mul (2:ℝ) n
  simp only [show (2:ℝ)-1 = 1 by norm_num,mul_one] at hh
  simp_rw [add_comm _ 1,← Nat.sub_sub]
  rw [sum_range_reflect (fun k => (2:ℝ)^k),hh]
  linarith

omit [DecidableEq A] in
private lemma scalar_count (S : Finset A) :
    ∑ C ∈ S.powerset with C.Nonempty, (C.card.factorial:ℝ) *
        (2^(S.card-C.card) * (S.card-C.card).factorial) ≤
      2^S.card * S.card.factorial := by
  let f (k : ℕ) : ℝ := if 0 < k then
    k.factorial * (2^(S.card-k) * (S.card-k).factorial) else 0
  rw [sum_filter]
  simp_rw [← Finset.card_pos]
  change ∑ C ∈ S.powerset, f C.card ≤ _
  rw [sum_powerset]
  simp_rw [sum_powersetCard]
  rw [sum_range_succ',show f 0 = 0 by simp [f],smul_zero,add_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_reflected S.card)
    (Nat.cast_nonneg S.card.factorial))
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun k hk => by
    have h : k+1 ≤ S.card := mem_range.mp hk
    have hh : (S.card.choose (k+1):ℝ) * (k+1).factorial * (S.card-(k+1)).factorial =
        S.card.factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
    dsimp only [f]
    rw [nsmul_eq_mul,ite_eq_left (by omega),← hh]
    ring)

variable [Fintype A]

private lemma count_step (hs : S.Nonempty) :
    ∑ p ∈ parts S, pf p ≤ ∑ C ∈ S.powerset with C.Nonempty,
      (C.card.factorial:ℝ) * ∑ q ∈ parts (S \ C), pf q := by
  have hh (C : Finset A) (hc : C ∈ S.powerset.filter Finset.Nonempty) :
      ∑ p ∈ parts S with C ∈ p, pf p = (C.card.factorial:ℝ) * ∑ q ∈ parts (S \ C), pf q := by
    obtain ⟨hc,hn⟩ := mem_filter.mp hc
    have he : covered {C} ⊆ S := by rw [covered_single]; exact mem_powerset.mp hc
    have ht := sum_containing (packing_single hn) he pf
    simp only [singleton_subset_iff,covered_single] at ht
    rw [ht,mul_sum]
    refine sum_congr rfl fun q hq => ?_
    have hd : Disjoint (covered {C}) (covered q) :=
      remaining_disjoint (S := S) (by simpa only [covered_single])
    rw [pf,prod_union (packing_disjoint (packing_single hn) hd),prod_singleton]
    rfl
  rw [← sum_congr rfl hh]
  simp_rw [sum_filter (fun p => _ ∈ p) pf]
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp,he⟩ := mem_parts.mp hp
  obtain ⟨i,hi⟩ := hs
  rw [← he] at hi
  obtain ⟨C,hc,_⟩ := mem_biUnion.mp hi
  have hs' : C ⊆ S := he ▸ subset_covered hc
  have hmem : C ∈ S.powerset.filter Finset.Nonempty := mem_filter.mpr
    ⟨mem_powerset.mpr hs',hp.nonempty C hc⟩
  apply le_trans _ (single_le_sum (f := fun C => if C ∈ p then pf p else 0)
    (fun _ _ => by split; exact (pf_pos p).le; exact le_rfl) hmem)
  simp [hc]

theorem count_parts (S : Finset A) :
    ∑ p ∈ parts S, pf p ≤ 2^S.card * S.card.factorial := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simp [parts_empty,pf]
    refine (count_step hs).trans (le_trans ?_ (scalar_count S))
    refine sum_le_sum fun C hc => ?_
    obtain ⟨hc,hn⟩ := mem_filter.mp hc
    have ht := ih _ (sdiff_ssubset (mem_powerset.mp hc) hn)
    rw [card_sdiff_of_subset (mem_powerset.mp hc)] at ht
    exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Weights
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A : Type} {p q : Blocks A}

def penalty (n : ℕ) : ℝ := ((2:ℝ)^(14*n))⁻¹

def blockWeight (n s : ℕ) : ℝ := s.factorial * penalty n ^ (s-1)

def coeff (n : ℕ) (p : Blocks A) : ℝ := ∏ C ∈ p, blockWeight n C.card

def budget (s : ℕ) : ℝ := 2^s * (s.factorial:ℝ)^2

lemma penalty_pos (n : ℕ) : 0 < penalty n := by unfold penalty; positivity

lemma penalty_le_one (n : ℕ) : penalty n ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

lemma blockWeight_pos (n s : ℕ) : 0 < blockWeight n s :=
  mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (penalty_pos _) _)

lemma coeff_pos (n : ℕ) (p : Blocks A) : 0 < coeff n p :=
  prod_pos fun _ _ => blockWeight_pos _ _

lemma budget_pos (s : ℕ) : 0 < budget s :=
  mul_pos (by positivity) (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _)

@[simp] lemma coeff_empty (n : ℕ) : coeff n (∅ : Blocks A) = 1 := by simp [coeff]
@[simp] lemma blockWeight_zero (n : ℕ) : blockWeight n 0 = 1 := by simp [blockWeight]

@[simp] lemma coeff_single (n : ℕ) (S : Finset A) : coeff n {S} = blockWeight n S.card :=
  prod_singleton _ _

lemma coeff_le (n : ℕ) (p : Blocks A) : coeff n p ≤ pf p := by
  apply prod_le_prod₀ (fun _ _ => (blockWeight_pos _ _).le)
  exact fun _ _ => mul_le_of_le_one_right (Nat.cast_nonneg _)
    (pow_le_one₀ (penalty_pos n).le (penalty_le_one n))

variable [DecidableEq A]

lemma coeff_union (n : ℕ) (hd : Disjoint p q) :
    coeff n (p ∪ q) = coeff n p * coeff n q := prod_union hd

lemma Packing.card_le (hp : Packing p) : p.card ≤ (covered p).card := by
  rw [hp.card]
  simpa only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using
    (sum_le_sum (s := p) (f := fun _ => 1) (g := Finset.card)
      (fun C hc => Finset.card_pos.mpr (hp.nonempty C hc)))

lemma coeff_eq (n : ℕ) (hp : Packing p) :
    coeff n p = pf p * penalty n ^ ((covered p).card-p.card) := by
  unfold coeff blockWeight pf
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,hp.card]
  have hh := sum_tsub_distrib p (f := Finset.card) (g := fun _ => 1)
    (fun C hc => Finset.card_pos.mpr (hp.nonempty C hc))
  simp only [hh,sum_const,smul_eq_mul,mul_one]

variable [Fintype A] {S : Finset A}

theorem mass_bound (n : ℕ) (S : Finset A) :
    ∑ p ∈ parts S, coeff n p ^ 2 ≤ budget S.card := by
  calc
    _ ≤ ∑ p ∈ parts S, pf p * (S.card.factorial:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpp,rfl⟩ := mem_parts.mp hp
      rw [sq]
      exact mul_le_mul (coeff_le n p) ((coeff_le n p).trans (pf_le hpp))
        (coeff_pos n p).le (pf_pos p).le
    _ ≤ _ := by
      rw [← sum_mul,budget,sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (count_parts _) (Nat.cast_nonneg _)

lemma partition_card (C S : Finset A) :
    (C ∩ S).card + (C ∩ Sᶜ).card = C.card := by
  have hd : Disjoint (C ∩ S) (C ∩ Sᶜ) :=
    Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right
  rw [← card_union_of_disjoint hd,← inter_union_distrib_left]
  simp

lemma pf_sliced (hp : p ∈ crossings S) :
    pf p ≤ 2^(covered p).card * pf (sliced S p) * pf (sliced Sᶜ p) := by
  unfold pf sliced
  rw [prod_image (sliced_inj hp),prod_image (sliced_inj (crossings_compl hp)),
    (mem_crossings.mp hp).1.card,← prod_pow_eq_pow_sum,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun C _ => ?_
  have ht : C.card.choose (C ∩ Sᶜ).card * (C ∩ S).card.factorial * (C ∩ Sᶜ).card.factorial =
      C.card.factorial := by
    simpa only [partition_card] using Nat.add_choose_mul_factorial_mul_factorial
      (C ∩ S).card (C ∩ Sᶜ).card
  exact_mod_cast (show C.card.factorial ≤ 2^C.card * (C ∩ S).card.factorial *
      (C ∩ Sᶜ).card.factorial by
    rw [← ht]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)))

def ratio (n : ℕ) (S : Finset A) (p : Blocks A) : ℝ :=
  coeff n p ^ 2 / (coeff n (sliced S p) * coeff n (sliced Sᶜ p) *
    blockWeight n (covered p).card)

lemma ratio_pos (n : ℕ) (S : Finset A) (p : Blocks A) : 0 < ratio n S p :=
  div_pos (pow_pos (coeff_pos _ _) _) (mul_pos (mul_pos (coeff_pos _ _) (coeff_pos _ _))
    (blockWeight_pos _ _))

@[simp] lemma ratio_empty (n : ℕ) (S : Finset A) : ratio n S ∅ = 1 := by
  simp [ratio,sliced]

private lemma ratio_cancel (n : ℕ) (hp : p ∈ crossings S) (hn : p ≠ ∅) :
    ratio n S p = penalty n * pf p ^ 2 /
      (pf (sliced S p) * pf (sliced Sᶜ p) * (covered p).card.factorial) := by
  have hl := packing_sliced hp
  have hr := packing_sliced (crossings_compl hp)
  have hh := (mem_crossings.mp hp).1
  have he : (covered (sliced S p)).card + (covered (sliced Sᶜ p)).card = (covered p).card := by
    rw [covered_sliced,covered_sliced,partition_card]
  have h1 := hl.card_le
  have h2 := hr.card_le
  have h3 := hh.card_le
  have h4 := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hn)
  have h5 := sliced_card hp
  have h6 := sliced_card (crossings_compl hp)
  have he' : ((covered p).card-p.card)*2 = 1 +
      ((covered (sliced S p)).card-(sliced S p).card) +
      ((covered (sliced Sᶜ p)).card-(sliced Sᶜ p).card) + ((covered p).card-1) := by omega
  have hf := penalty_pos n
  have hfl := pf_pos (sliced S p)
  have hfr := pf_pos (sliced Sᶜ p)
  have hfc : 0 < ((covered p).card.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [ratio,coeff_eq n hh,coeff_eq n hl,coeff_eq n hr,blockWeight,
    mul_pow,← pow_mul,he',pow_add,pow_add,pow_add,pow_one]
  field_simp

theorem ratio_le (n : ℕ) (hp : p ∈ crossings S) (hn : p ≠ ∅) :
    ratio n S p ≤ penalty n * 2^(covered p).card * pf p / (covered p).card.factorial := by
  have hf := penalty_pos n
  have hfl := pf_pos (sliced S p)
  have hfr := pf_pos (sliced Sᶜ p)
  have hfc : 0 < ((covered p).card.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ht := pf_pos p
  rw [ratio_cancel n hp hn]
  field_simp
  rw [mul_comm _ (2^_),← mul_assoc]
  exact pf_sliced hp

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Loss
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private lemma fixed_support (n : ℕ) (S E : Finset A) :
    ∑ p ∈ (crossings S).erase ∅ with covered p = E, ratio n S p ≤
      penalty n * (4:ℝ)^E.card := by
  let t := ((crossings S).erase ∅).filter fun p => covered p = E
  calc
    _ ≤ ∑ p ∈ t, penalty n * 2^E.card * pf p / E.card.factorial := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp',rfl⟩ := mem_filter.mp hp
      exact ratio_le n (mem_erase.mp hp').2 (mem_erase.mp hp').1
    _ ≤ ∑ p ∈ parts E, penalty n * 2^E.card * pf p / E.card.factorial := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hp,he⟩ := mem_filter.mp hp
        exact mem_parts.mpr ⟨(mem_crossings.mp (mem_erase.mp hp).2).1,he⟩
      intro p _ _
      have := pf_pos p
      have := penalty_pos n
      positivity
    _ ≤ _ := by
      rw [← sum_div,← mul_sum]
      have ht := penalty_pos n
      have he : 0 < (E.card.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      apply le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (count_parts _) (by positivity)) he.le)
      rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
      exact le_of_eq (by field_simp)

lemma ratio_sum (n : ℕ) (S : Finset A) :
    ∑ p ∈ crossings S, ratio n S p ≤ 1 + penalty n * 5^Fintype.card A := by
  rw [← add_sum_erase _ _ (empty_crossings S),ratio_empty]
  apply add_le_add_right
  rw [← sum_fiberwise_of_maps_to (g := covered)
    (fun _ _ => mem_univ _) (ratio n S)]
  apply le_trans (sum_le_sum (fun E _ => fixed_support n S E))
  rw [← mul_sum]
  have h := prod_add (fun _ : A => (4:ℝ)) (fun _ => 1) univ
  simp only [prod_const,one_pow,mul_one,powerset_univ,card_univ,
    show (4:ℝ)+1 = 5 by norm_num] at h
  rw [h]

def amplification (n : ℕ) : ℝ := (2:ℝ)^(n+1)

def tolerance (n : ℕ) : ℝ := ((2:ℝ)^(2*n))⁻¹

lemma amplification_pos (n : ℕ) : 0 < amplification n := by unfold amplification; positivity

lemma tolerance_sq {n : ℕ} (hn : 0 < n) : tolerance n ^ 2 ≤ ((2:ℝ)^(2*n+1))⁻¹ := by
  rw [tolerance,inv_pow,← pow_mul]
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private lemma loss_scalar {n : ℕ} (hn : 0 < n) :
    amplification n * ((1 + penalty n * 5^n)^2 - 1) ≤ tolerance n := by
  have ht : penalty n * 5^n ≤ ((2:ℝ)^(11*n))⁻¹ := by
    rw [penalty,inv_mul_le_iff₀ (by positivity),← div_eq_mul_inv]
    refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5) (by norm_num : (5:ℝ) ≤ 2^3) n).trans ?_
    rw [le_div_iff₀ (by positivity),← pow_mul,← pow_add,show 3*n + 11*n = 14*n by omega]
  have hu : ((2:ℝ)^(11*n))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hf := penalty_pos n
  have hh : (1 + penalty n * 5^n)^2 - 1 ≤ 2^2 * ((2:ℝ)^(11*n))⁻¹ := by
    have hv := mul_nonneg (show 0 ≤ penalty n * 5^n by positivity)
      (sub_nonneg.mpr (ht.trans hu))
    linarith [show 0 ≤ penalty n * 5^n by positivity]
  refine (mul_le_mul_of_nonneg_left hh (amplification_pos n).le).trans ?_
  rw [amplification,tolerance,← mul_assoc,← pow_add,← div_eq_mul_inv,div_le_iff₀ (by positivity),
    inv_mul_eq_div,le_div_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def errors (S : Finset A) (T : Finset B) : Finset (Blocks A × Blocks B) :=
  (crossings S ×ˢ crossings T).erase (∅,∅)

theorem total_loss {n : ℕ} (hn : 0 < n) (ha : Fintype.card A ≤ n)
    (hb : Fintype.card B ≤ n) (S : Finset A) (T : Finset B) :
    ∑ z ∈ errors S T, amplification n * (ratio n S z.1 * ratio n T z.2) ≤ tolerance n := by
  rw [errors,← mul_sum,sum_erase_eq_sub (mem_product.mpr ⟨empty_crossings S,empty_crossings T⟩),
    ratio_empty,ratio_empty,one_mul,Finset.sum_product]
  simp_rw [← mul_sum,← sum_mul]
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub ?_ le_rfl) (amplification_pos n).le) (loss_scalar hn)
  rw [sq]
  have bound {I : Type} [Fintype I] [DecidableEq I] (hi : Fintype.card I ≤ n) (U : Finset I) :
      ∑ p ∈ crossings U, ratio n U p ≤ 1 + penalty n * 5^n :=
    (ratio_sum n U).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) (penalty_pos n).le) _)
  have := penalty_pos n
  exact mul_le_mul (bound ha S) (bound hb T) (sum_nonneg fun _ _ => (ratio_pos _ _ _).le)
    (by positivity)

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Constants
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

def portion (n : ℕ) : ℝ := (1 + (2:ℝ)^(2*n))⁻¹

def threshold (n s t : ℕ) : ℝ :=
  (portion n * blockWeight n s ^ 2 * blockWeight n t ^ 2)⁻¹

def gain (n s t : ℕ) : ℝ := blockWeight n s * blockWeight n t / amplification n

lemma portion_pos (n : ℕ) : 0 < portion n := by unfold portion; positivity

lemma threshold_pos (n s t : ℕ) : 0 < threshold n s t :=
  inv_pos.mpr (mul_pos (mul_pos (portion_pos n) (pow_pos (blockWeight_pos _ _) _))
    (pow_pos (blockWeight_pos _ _) _))

lemma gain_pos (n s t : ℕ) : 0 < gain n s t :=
  div_pos (mul_pos (blockWeight_pos _ _) (blockWeight_pos _ _)) (amplification_pos _)

lemma gain_threshold (n s t : ℕ) : gain n s t ^ 2 * (2 * threshold n s t) ≤ 1 := by
  have hs := blockWeight_pos n s
  have ht := blockWeight_pos n t
  have hp := portion_pos n
  have hf := amplification_pos n
  rw [gain,threshold]
  field_simp
  rw [portion,amplification]
  have hu : 1 ≤ (2:ℝ)^(2*n) := one_le_pow₀ (by norm_num)
  have h : 0 < 1 + (2:ℝ)^(2*n) := by positivity
  rw [← pow_mul,show (n+1)*2 = 2*n+2 by omega,pow_add]
  field_simp
  linarith

lemma threshold_bound (n s t : ℕ) :
    2 * threshold n s t ≤ (amplification n / (blockWeight n s * blockWeight n t))^2 := by
  have hg := gain_pos n s t
  rw [← inv_div,← gain,inv_pow,← one_div,le_div_iff₀ (by positivity),mul_comm]
  exact gain_threshold n s t

private lemma penalty_cost {a b n : ℕ} (hn : a+b = n) (hn' : 0 < n) :
    ((2:ℝ)^(40*n^2))⁻¹ * (2^a * 2^b) ≤
      ((penalty n ^ (a-1) * penalty n ^ (b-1)) / amplification n)^2 *
        ((2:ℝ)^(2*n+1))⁻¹ := by
  rw [penalty,amplification,inv_pow,inv_pow,← mul_inv,div_eq_mul_inv,← mul_inv,
    inv_pow,← mul_inv,inv_mul_eq_div,div_le_iff₀ (by positivity),
    inv_mul_eq_div,le_div_iff₀ (by positivity)]
  simp only [← pow_mul,← pow_add]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  have h1 : a-1 + (b-1) ≤ n := by omega
  have h2 := Nat.mul_le_mul_left (14*n) h1
  have h3 : n ≤ n^2 := by nlinarith
  nlinarith

lemma constant_bound {a b n : ℕ} (hn : a+b = n) (hn' : 0 < n) :
    ((2:ℝ)^(40*n^2))⁻¹ * (budget a * budget b) ≤
      gain n a b ^ 2 * ((2:ℝ)^(2*n+1))⁻¹ := by
  have ht := mul_le_mul_of_nonneg_right (penalty_cost hn hn')
    (sq_nonneg ((a.factorial:ℝ) * b.factorial))
  simpa only [gain,blockWeight,budget,div_pow,div_eq_mul_inv,mul_pow,mul_assoc,mul_comm,mul_left_comm]
    using ht

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Blocks
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped ComplexOrder

abbrev Family (A W : Type) := (E : Finset A) → Mat (Words W E)

variable {A W : Type} {E C L U : Finset A} {p q : Blocks A}

structure Admissible [DecidableEq A] [Fintype W] (D : Family A W) : Prop where
  pd : ∀ E, (D E).PosDef
  bound : ∀ E, fnorm (D E) ≤ 1

variable [DecidableEq A]

def blockEntry (D : Family A W) (E C : Finset A) (x y : Words W E) : ℝ :=
  if h : C ⊆ E then D C (trim h x) (trim h y) else 0

def blockTensor (D : Family A W) (E : Finset A) (p : Blocks A) : Mat (Words W E) :=
  Matrix.of fun x y => ∏ C ∈ p, blockEntry D E C x y

lemma blockEntry_of_subset (D : Family A W) (h : C ⊆ E) (x y : Words W E) :
    blockEntry D E C x y = D C (trim h x) (trim h y) := by
  simp [blockEntry,h]

lemma blockEntry_trim (D : Family A W) (h : C ⊆ L) (k : L ⊆ E) (x y : Words W E) :
    blockEntry D E C x y = blockEntry D L C (trim k x) (trim k y) := by
  rw [blockEntry_of_subset D (h.trans k),blockEntry_of_subset D h,trim_trim,trim_trim]

lemma blockTensor_apply (D : Family A W) (E : Finset A) (p : Blocks A) (x y : Words W E) :
    blockTensor D E p x y = ∏ C ∈ p, blockEntry D E C x y := rfl

@[simp] lemma blockTensor_empty (D : Family A W) [DecidableEq (Words W (∅ : Finset A))] :
    blockTensor D ∅ ∅ = 1 := by
  ext x y
  simp [blockTensor_apply,Matrix.one_apply,Subsingleton.elim x y]

@[simp] lemma blockTensor_single (D : Family A W) (C : Finset A) :
    blockTensor D C {C} = D C := by
  ext x y
  rw [blockTensor_apply,prod_singleton,blockEntry_of_subset D (subset_refl _),trim_self,trim_self]

lemma blockTensor_union (D : Family A W) (h : Division E L U)
    (hl : covered p = L) (hu : covered q = U) (hp : Packing p) :
    blockTensor D E (p ∪ q) = h.combine (blockTensor D L p) (blockTensor D U q) := by
  have hd : Disjoint p q := packing_disjoint hp (by rw [hl,hu]; exact h.disj)
  ext x y
  rw [blockTensor_apply,prod_union hd,Division.combine_apply,blockTensor_apply,blockTensor_apply]
  congr 1
  · exact prod_congr rfl fun C hc =>
      blockEntry_trim D (by rw [← hl]; exact subset_covered hc) h.left x y
  exact prod_congr rfl fun C hc =>
    blockEntry_trim D (by rw [← hu]; exact subset_covered hc) h.right x y

lemma blockTensor_insert (D : Family A W) (h : Division E C (covered p)) (hc : C.Nonempty) :
    blockTensor D E (insert C p) = h.combine (D C) (blockTensor D (covered p) p) := by
  rw [← singleton_union,blockTensor_union D h (covered_single C) rfl (packing_single hc),
    blockTensor_single]

variable [Fintype W] {D : Family A W}

lemma empty_norm : fnorm (1 : Mat (Words W (∅ : Finset A))) = 1 := by
  have hh : Fintype.card (Words W (∅ : Finset A)) = 1 := by
    simp [Words]
  rw [fnorm,← ip_self,ip,transpose_one,Matrix.one_mul,trace_one,hh]
  simp

lemma blockTensor_valid (h : Admissible D) (hp : Packing p) (he : covered p = E) :
    (blockTensor D E p).PosDef ∧ fnorm (blockTensor D E p) ≤ 1 := by
  induction p using Finset.induction_on generalizing E with
  | empty =>
    rw [← he,covered_empty,blockTensor_empty]
    exact ⟨PosDef.one,empty_norm.le⟩
  | @insert C p hc ih =>
    obtain ⟨hn,hp,hd⟩ := (Packing.insert_iff hc).mp hp
    have hu : Division E C (covered p) := ⟨hd,(covered_insert _ _).symm.trans he⟩
    obtain ⟨hp',hb⟩ := ih hp rfl
    rw [blockTensor_insert D hu hn]
    refine ⟨hu.combine_pd (h.pd C) hp',?_⟩
    rw [Division.combine,pull,fnorm_via,fnorm_kron]
    exact (mul_le_of_le_one_right (fnorm_nn _) hb).trans (h.bound C)

lemma blockTensor_pd (h : Admissible D) (hp : Packing p) (he : covered p = E) :
    (blockTensor D E p).PosDef := (blockTensor_valid h hp he).1

lemma blockTensor_bound (h : Admissible D) (hp : Packing p) (he : covered p = E) :
    fnorm (blockTensor D E p) ≤ 1 := (blockTensor_valid h hp he).2

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Assembly
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped ComplexOrder Matrix.Norms.Frobenius

variable {A W : Type} [DecidableEq A] {E L U : Finset A} {p q : Blocks A}

def weightedBlock (n : ℕ) (D : Family A W) (E : Finset A) (p : Blocks A) :=
  coeff n p ^ 2 • blockTensor D E p

lemma term_union (n : ℕ) (D : Family A W) (h : Division E L U)
    (hl : covered p = L) (hu : covered q = U) (hp : Packing p) :
    weightedBlock n D E (p ∪ q) = h.combine (weightedBlock n D L p) (weightedBlock n D U q) := by
  have hd : Disjoint p q := packing_disjoint hp (by rw [hl,hu]; exact h.disj)
  unfold weightedBlock
  rw [blockTensor_union D h hl hu hp,coeff_union n hd,mul_pow]
  ext
  simp only [Matrix.smul_apply,Division.combine_apply,smul_eq_mul]
  ring

lemma Division.diff (h : Division E L U) : E \ L = U := by
  rw [← h.join,union_sdiff_cancel_left h.disj]

variable [Fintype A]

def assemble (n : ℕ) (D : Family A W) (E : Finset A) :=
  ∑ p ∈ parts E, weightedBlock n D E p

def whole (n : ℕ) (D : Family A W) :=
  pull (allWords A W) (assemble n D univ)

lemma assemble_empty (n : ℕ) (D : Family A W) [DecidableEq (Words W (∅ : Finset A))] :
    assemble n D ∅ = 1 := by simp [assemble,parts_empty,weightedBlock]

lemma parts_nonempty (E : Finset A) : (parts E).Nonempty := by
  rcases E.eq_empty_or_nonempty with rfl|h
  · exact ⟨∅,mem_parts.mpr ⟨packing_empty,covered_empty⟩⟩
  exact ⟨{E},mem_parts.mpr ⟨packing_single h,covered_single E⟩⟩

lemma assembled_containing (n : ℕ) (D : Family A W) (h : Division E L U)
    (hp : Packing p) (he : covered p = L) :
    ∑ r ∈ parts E with p ⊆ r, weightedBlock n D E r =
      h.combine (weightedBlock n D L p) (assemble n D U) := by
  have hh : covered p ⊆ E := he ▸ h.left
  rw [sum_containing hp hh,he,h.diff,assemble,Division.combine,kron_sum_right,pull_sum]
  exact sum_congr rfl fun q hq => term_union n D h he (mem_parts.mp hq).2 hp

variable [Fintype W] {D : Family A W}

lemma term_pd (n : ℕ) (h : Admissible D) (hp : p ∈ parts E) :
    (weightedBlock n D E p).PosDef := by
  obtain ⟨hp,he⟩ := mem_parts.mp hp
  exact (blockTensor_pd h hp he).smul (pow_pos (coeff_pos _ _) _)

lemma assemble_pd (n : ℕ) (h : Admissible D) (E : Finset A) :
    (assemble n D E).PosDef := posDef_sum (parts_nonempty E) fun _ hp => term_pd n h hp

lemma whole_pd (n : ℕ) (h : Admissible D) :
    (whole n D).PosDef := pull_pd _ (assemble_pd _ h _)

lemma assemble_bound (n : ℕ) (h : Admissible D) (E : Finset A) :
    fnorm (assemble n D E) ≤ budget E.card := by
  rw [assemble,fnorm_eq_norm]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mass_bound n E))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp,he⟩ := mem_parts.mp hp
  rw [← fnorm_eq_norm,weightedBlock,fnorm_scale,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (blockTensor_bound h hp he)

lemma whole_bound (n : ℕ) (h : Admissible D) :
    fnorm (whole n D) ≤ budget (Fintype.card A) := by
  rw [whole,pull,fnorm_via,← card_univ]
  exact assemble_bound _ h _

lemma retain (n : ℕ) (d : Admissible D) (h : Division E L U)
    (hp : Packing p) (he : covered p = L) :
    Dom (h.combine (weightedBlock n D L p) (assemble n D U)) (assemble n D E) := by
  rw [← assembled_containing n D h hp he,assemble]
  intro v
  rw [quad_sum,quad_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q hq _ =>
    quad_nonneg (term_pd n d hq).posSemidef v

lemma retain_single (n : ℕ) (d : Admissible D) (h : Division E L U) (hl : L.Nonempty) :
    Dom (h.combine (blockWeight n L.card ^ 2 • D L) (assemble n D U))
      (assemble n D E) := by
  simpa only [weightedBlock,coeff_single,blockTensor_single] using
    retain n d h (packing_single hl) (covered_single L)

lemma retain_empty (n : ℕ) (d : Admissible D) (h : Division E ∅ U) :
    Dom (h.combine (1 : Mat (Words W (∅ : Finset A))) (assemble n D U))
      (assemble n D E) := by
  simpa only [weightedBlock,coeff_empty,blockTensor_empty,one_pow,one_smul] using
    retain n d h packing_empty covered_empty

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Expansion
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A W : Type} [Fintype A] [DecidableEq A] {E L U S : Finset A} {p q r : Blocks A}

lemma joined_mem (h : Division E L U) (hp : p ∈ parts L) (hq : q ∈ parts U) :
    p ∪ q ∈ parts E := by
  obtain ⟨hp,ep⟩ := mem_parts.mp hp
  obtain ⟨hq,eq⟩ := mem_parts.mp hq
  exact mem_parts.mpr ⟨hp.join hq (by rw [ep,eq]; exact h.disj),
    by rw [covered_union,ep,eq,h.join]⟩

lemma inside_join (h : Division E L U) (hp : p ∈ parts L) (hq : q ∈ parts U) :
    inside L (p ∪ q) = p := by
  obtain ⟨_,ep⟩ := mem_parts.mp hp
  obtain ⟨hq,eq⟩ := mem_parts.mp hq
  ext C
  rw [inside,mem_filter,mem_union]
  constructor
  · rintro ⟨hc|hc,hl⟩
    · exact hc
    obtain ⟨x,hx⟩ := hq.nonempty _ hc
    have hu : C ⊆ U := by rw [← eq]; exact subset_covered hc
    exact (Finset.disjoint_left.mp h.disj (hl hx) (hu hx)).elim
  exact fun hc => ⟨.inl hc,by rw [← ep]; exact subset_covered hc⟩

private lemma joined_inj (h : Division E L U) :
    Set.InjOn (fun z : Blocks A × Blocks A => z.1 ∪ z.2)
      (↑(parts L ×ˢ parts U) : Set (Blocks A × Blocks A)) := by
  intro x hx y hy he
  obtain ⟨hx1,hx2⟩ := mem_product.mp hx
  obtain ⟨hy1,hy2⟩ := mem_product.mp hy
  change x.1 ∪ x.2 = y.1 ∪ y.2 at he
  apply Prod.ext
  · rw [← inside_join h hx1 hx2,← inside_join h hy1 hy2,he]
  rw [← inside_join h.symm hx2 hx1,← inside_join h.symm hy2 hy1,union_comm,
    he,union_comm]

lemma assemble_pair (n : ℕ) (D : Family A W) (h : Division E L U) :
    h.combine (assemble n D L) (assemble n D U) =
      ∑ p ∈ parts L, ∑ q ∈ parts U, weightedBlock n D E (p ∪ q) := by
  rw [assemble,assemble,Division.combine,kron_sum_left,pull_sum]
  simp only [kron_sum_right,pull_sum]
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  exact (term_union n D h (mem_parts.mp hp).2 (mem_parts.mp hq).2 (mem_parts.mp hp).1).symm

lemma assemble_split [Fintype W] (n : ℕ) {D : Family A W} (d : Admissible D)
    (h : Division E L U) :
    Dom (h.combine (assemble n D L) (assemble n D U)) (assemble n D E) := by
  rw [assemble_pair n D h,← sum_product' (f := fun p q => weightedBlock n D E (p ∪ q)),
    ← sum_image (f := weightedBlock n D E) (joined_inj h),assemble]
  intro v
  rw [quad_sum,quad_sum]
  refine sum_le_sum_of_subset_of_nonneg ?_
    (fun _ hp _ => quad_nonneg (term_pd n d hp).posSemidef v)
  intro r hr
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
  exact joined_mem h (mem_product.mp hz).1 (mem_product.mp hz).2

def outsideSum (n : ℕ) (D : Family A W) (S L : Finset A) : Mat (Words W Lᶜ) :=
  (Division.outside L S).combine (assemble n D (S \ L)) (assemble n D (Sᶜ \ L))

def sideTerm (n : ℕ) (D : Family A W) (S : Finset A) (p : Blocks A) : Mat (A → W) :=
  pull (cutWords W (covered p))
    (weightedBlock n D (covered p) p ⊗ₖ outsideSum n D S (covered p))

def uncrossed (n : ℕ) (D : Family A W) (S : Finset A) : Mat (A → W) :=
  pull (cutWords W S) (assemble n D S ⊗ₖ assemble n D Sᶜ)

lemma sideTerm_eq (n : ℕ) (D : Family A W) (hp : p ∈ crossings S) :
    sideTerm n D S p =
      ∑ q ∈ parts (S \ covered p), ∑ r ∈ parts (Sᶜ \ covered p),
        pull (allWords A W) (weightedBlock n D univ (p ∪ (q ∪ r))) := by
  unfold sideTerm outsideSum
  rw [assemble_pair]
  simp only [kron_sum_right,pull_sum]
  refine sum_congr rfl fun q hq => sum_congr rfl fun r hr => ?_
  have hh := joined_mem (Division.outside (covered p) S) hq hr
  rw [term_union n D (Division.all (covered p)) rfl (mem_parts.mp hh).2
    (mem_crossings.mp hp).1,Division.combine,pull_comp,all_cut]

theorem whole_expansion (n : ℕ) (D : Family A W) (S : Finset A) :
    whole n D = ∑ p ∈ crossings S, sideTerm n D S p := by
  rw [whole,assemble,pull_sum,sum_splitting S]
  exact sum_congr rfl fun _ hp => (sideTerm_eq n D hp).symm

lemma sideTerm_empty (n : ℕ) (D : Family A W) (S : Finset A) :
    sideTerm n D S ∅ = uncrossed n D S := by
  rw [sideTerm_eq n D (empty_crossings S),covered_empty,sdiff_empty,sdiff_empty,
    uncrossed,← all_cut,← pull_comp,← Division.combine,assemble_pair]
  simp only [pull_sum,empty_union]

lemma uncrossed_dom [Fintype W] (n : ℕ) {D : Family A W} (d : Admissible D) (S : Finset A) :
    Dom (uncrossed n D S) (whole n D) := by
  rw [uncrossed,← all_cut,← pull_comp,whole]
  exact dom_pull _ (assemble_split n d (Division.all S))

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Root
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped Matrix.Norms.Frobenius

variable {I J : Type} [Fintype I] [DecidableEq I] {A B : Mat I}

lemma equal_of_dom (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : Dom A B) (k : Dom B A) : A = B := by
  have ht := ha.isHermitian.sub hb.isHermitian
  have he : ht.eigenvalues = fun _ => 0 := by
    funext i
    rw [← (frame ht).op_basis ht.eigenvalues i,spectral,quad_sub]
    exact sub_eq_zero.mpr (le_antisymm (h _) (k _))
  apply sub_eq_zero.mp
  rw [← spectral ht,he,Frame.op_zero]

private lemma quad_difference (ht : (A-B).IsHermitian) (i : I) :
    let v := (frame ht).U.col i
    quad (A * A - B * B) v =
      ht.eigenvalues i * quad A v + quad B v * ht.eigenvalues i := by
  let e := frame ht
  let f := ht.eigenvalues
  have he : e.op f = A - B := spectral ht
  have hh : A * A - B * B = e.op f * A + B * e.op f := by
    rw [he,Matrix.sub_mul,Matrix.mul_sub]
    abel
  dsimp only
  change quad _ (e.U.col i) = f i * quad _ (e.U.col i) + quad _ (e.U.col i) * f i
  rw [hh,quad_plus,← gram_entry,← gram_entry,← gram_entry,← gram_entry,
    ← Matrix.mul_assoc e.Uᵀ (e.op f),e.act_op,Matrix.mul_assoc (diagonal f),
    Matrix.mul_assoc (diagonal f),Matrix.diagonal_mul,
    ← Matrix.mul_assoc e.Uᵀ B,Matrix.mul_assoc (e.Uᵀ * B),e.op_act,
    ← Matrix.mul_assoc _ _ (diagonal f),Matrix.mul_diagonal]

lemma square_dom (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : Dom (A*A) (B*B)) : Dom A B := by
  have ht := ha.isHermitian.sub hb.isHermitian
  have he : ∀ i, ht.eigenvalues i ≤ 0 := by
    intro i
    let v := (frame ht).U.col i
    have he : ht.eigenvalues i = quad A v - quad B v := by
      rw [← (frame ht).op_basis ht.eigenvalues i,spectral,quad_sub]
    have hu := quad_difference ht i
    dsimp only at hu
    rw [quad_sub] at hu
    by_contra! hh
    have h0 : 0 ≤ quad B v := quad_nonneg hb _
    have h1 : 0 < quad A v := by linarith
    exact (not_lt_of_ge (h v)) (sub_pos.mp (hu.trans_gt
      (add_pos_of_pos_of_nonneg (mul_pos hh h1) (mul_nonneg h0 hh.le))))
  have hu := (frame ht).op_dom (g := fun _ => 0) he
  rw [spectral,Frame.op_zero] at hu
  intro v
  have hv := hu v
  rw [quad_sub] at hv
  simpa only [quad,Matrix.zero_mulVec,dotProduct_zero,sub_nonpos] using hv

lemma square_unique (ha : A.PosSemidef) (hb : B.PosSemidef) (h : A * A = B * B) :
    A = B := by
  exact equal_of_dom ha hb (square_dom ha hb (by rw [h]; exact Dom.refl _))
    (square_dom hb ha (by rw [h]; exact Dom.refl _))

lemma pull_root [Fintype J] [DecidableEq J] (e : J ≃ I) (ha : A.PosSemidef) :
    pull e (root ha) = root (pull_psd e ha) := by
  apply square_unique (pull_psd _ (root_psd _)) (root_psd _)
  rw [← pull_mul,root_mul,root_mul]

lemma root_ball (ha : A.PosSemidef) (h : A.trace ≤ 1) : root ha ∈ coneBall I := by
  refine ⟨root_psd _,?_⟩
  rw [fnorm_iff (by norm_num),hs2_tr,root_gram,one_pow]
  exact h

theorem continuous_root {T : Type} [TopologicalSpace T] {F : T → Mat I}
    (hf : Continuous F) (hp : ∀ t, (F t).PosSemidef) (hb : ∀ t, (F t).trace ≤ 1) :
    Continuous (fun t => root (hp t)) := by
  let : CompactSpace (coneBall I) := isCompact_iff_compactSpace.mp coneBall_compact
  let g : coneBall I → Mat I := fun X => X.val * X.val
  let f : T → coneBall I := fun t => ⟨_,root_ball (hp t) (hb t)⟩
  have hg : Continuous g := continuous_subtype_val.matrix_mul continuous_subtype_val
  have hi : Function.Injective g := fun x y h =>
    Subtype.ext (square_unique x.property.1 y.property.1 h)
  have hgt : g ∘ f = F := funext fun t => root_mul (hp t)
  have ht : Continuous f := (hg.isClosedEmbedding hi).isEmbedding.continuous_iff.mpr
    (by rw [hgt]; exact hf)
  exact continuous_subtype_val.comp ht

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Marginal
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J A W : Type}

lemma ptr_pd [Fintype I] [Nonempty I] {X : Mat (I × J)} (h : X.PosDef) :
    (ptr X).PosDef := by
  rw [ptr_eq_sum]
  exact posDef_sum univ_nonempty fun _ _ => h.submatrix (fun _ _ he => congrArg Prod.snd he)

lemma ptr_kron [Fintype I] (X : Mat I) (Y : Mat J) :
    ptr (X ⊗ₖ Y) = X.trace • Y := by
  ext i j
  simp only [ptr,Matrix.of_apply,kron_entry,trace,diag_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.sum_mul]

lemma turn_kron (X : Mat I) (Y : Mat J) : turn (X ⊗ₖ Y) = Y ⊗ₖ X := by
  ext i j
  exact mul_comm _ _

lemma turn_pull {K L : Type} (e : K ≃ I) (f : L ≃ J) (X : Mat (I × J)) :
    turn (pull (e.prodCongr f) X) = pull (f.prodCongr e) (turn X) := rfl

lemma ip_ext [Fintype I] [Fintype J] {X Y : Matrix I J ℝ}
    (h : ∀ Z, ip Z X = ip Z Y) : X = Y := by
  have ht : ip (X-Y) (X-Y) = 0 := by
    rw [ip,Matrix.mul_sub,trace_sub,sub_eq_zero]
    exact h _
  rw [fnorm_ip_self,sq_eq_zero_iff,fnorm_zero] at ht
  exact sub_eq_zero.mp ht

lemma ptr_pull_ip {K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
    (e : K ≃ I × J) (X : Mat J) (Z : Mat K) :
    ip X (ptr (pull e.symm Z)) = ip Z (pull e ((1 : Mat I) ⊗ₖ X)) := by
  rw [← probe_one_left,probe,← ip_via e e,pull,via_cancel']
  rfl

variable [Fintype A] [DecidableEq A] {S E L U : Finset A}

def extendOp [Fintype W] [DecidableEq W] (S : Finset A) (X : Mat (Words W S)) :
    Mat (A → W) := pull (cutWords W S) (X ⊗ₖ 1)

variable [Fintype W]

def marginal (S : Finset A) (Z : Mat (A → W)) : Mat (Words W S) :=
  ptr (turn (pull (cutWords W S).symm Z))

omit [Fintype A] [DecidableEq A] [Fintype W] in
lemma words_nonempty [Nonempty (A → W)] (S : Finset A) : Nonempty (Words W S) :=
  Nonempty.map (portionOf S) (inferInstance : Nonempty (A → W))

local instance {A W : Type} [Nonempty (A → W)] (S : Finset A) : Nonempty (Words W S) := words_nonempty S

lemma marginal_pd [Nonempty (A → W)] (S : Finset A) {Z : Mat (A → W)} (hz : Z.PosDef) :
    (marginal S Z).PosDef :=
  ptr_pd ((pull_pd _ hz).submatrix (Equiv.prodComm _ _).injective)

lemma marginal_trace (S : Finset A) (Z : Mat (A → W)) : (marginal S Z).trace = Z.trace := by
  rw [marginal,trace_ptr,show turn (pull (cutWords W S).symm Z) =
    pull (Equiv.prodComm _ _) (pull (cutWords W S).symm Z) by rfl,trace_pull,trace_pull]

lemma marginal_dom (S : Finset A) {Z Z' : Mat (A → W)} (h : Dom Z Z') :
    Dom (marginal S Z) (marginal S Z') := by
  intro v
  rw [marginal,marginal,quad_ptr,quad_ptr]
  exact sum_le_sum fun i _ =>
    dom_pull (Equiv.prodComm _ _) (dom_pull (cutWords W S).symm h) _

lemma marginal_tensor (S : Finset A) (X : Mat (Words W S)) (Y : Mat (Words W Sᶜ)) :
    marginal S (pull (cutWords W S) (X ⊗ₖ Y)) = Y.trace • X := by
  rw [marginal,pull_cancel,turn_kron,ptr_kron]

lemma marginal_scale (S : Finset A) (t : ℝ) (Z : Mat (A → W)) :
    marginal S (t • Z) = t • marginal S Z := by
  ext
  simp only [marginal,ptr,Matrix.of_apply,turn,Matrix.submatrix_apply,pull_apply,
    Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]

omit [Fintype W] in
lemma Division.split_complement (h : Division E L U) :
    Division Uᶜ L Eᶜ := by
  refine ⟨Disjoint.mono_left h.left disjoint_compl_right,?_⟩
  ext i
  rw [mem_union,mem_compl,mem_compl,← h.join,mem_union]
  have hh : i ∈ L → i ∉ U := fun h' => Finset.disjoint_left.mp h.disj h'
  tauto

omit [Fintype A] [Fintype W] in
lemma portion_eq (h : Division E L U) (x y : A → W) :
    portionOf E x = portionOf E y ↔
      portionOf L x = portionOf L y ∧ portionOf U x = portionOf U y := by
  rw [← (h.words W).injective.eq_iff,Division.words_apply,Division.words_apply,
    trim_portion,trim_portion,trim_portion,trim_portion,Prod.mk.injEq]

variable [DecidableEq W]

lemma extendOp_combine (h : Division E L U) (X : Mat (Words W U)) :
    extendOp E (h.combine 1 X) = extendOp U X := by
  ext x y
  change ((1 : Mat (Words W L)) (portionOf L x) (portionOf L y) *
      X (portionOf U x) (portionOf U y)) *
       (1 : Mat (Words W Eᶜ)) (portionOf Eᶜ x) (portionOf Eᶜ y) =
    X (portionOf U x) (portionOf U y) *
      (1 : Mat (Words W Uᶜ)) (portionOf Uᶜ x) (portionOf Uᶜ y)
  simp only [Matrix.one_apply,portion_eq h.split_complement x y]
  by_cases h₁ : portionOf L x = portionOf L y <;>
    by_cases h₂ : portionOf Eᶜ x = portionOf Eᶜ y <;> simp [h₁,h₂]

lemma marginal_ip (S : Finset A) (X : Mat (Words W S)) (Z : Mat (A → W)) :
    ip X (marginal S Z) = ip Z (extendOp S X) := by
  rw [marginal,← probe_one,probe,← ip_via (cutWords W S) (cutWords W S),extendOp,pull]
  rw [via_cancel']
  rfl

omit [DecidableEq W] in
lemma marginal_right (h : Division E L U) (Z : Mat (A → W)) :
    ptr (pull (h.words W).symm (marginal E Z)) = marginal U Z := by
  apply ip_ext
  intro X
  rw [ptr_pull_ip,marginal_ip,← extendOp_combine h,← marginal_ip,ip_comm]
  rfl

omit [DecidableEq W] in
lemma marginal_left (h : Division E L U) (Z : Mat (A → W)) :
    ptr (turn (pull (h.words W).symm (marginal E Z))) = marginal L Z := by
  have he : (Equiv.prodComm _ _).trans (h.words W).symm = (h.symm.words W).symm := by
    apply Equiv.symm_bijective.injective
    exact Equiv.ext fun _ => rfl
  change ptr (pull (Equiv.prodComm _ _) (pull (h.words W).symm _)) = _
  rw [pull_comp,he,marginal_right]

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Grid
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A W : Type} [DecidableEq A] {E L U C R C₁ C₂ R₁ R₂ : Finset A}

lemma Division.interchange (h : Division E L U) (v : Division E C R)
    (hl : Division L C₁ R₁) (hu : Division U C₂ R₂) (hc : Division C C₁ C₂)
    (hr : Division R R₁ R₂) (X : Mat (Words W C)) (Y : Mat (Words W R)) :
    pull (h.words W).symm (v.combine X Y) =
      pull ((hl.words W).prodCongr (hu.words W))
        (interleave (pull (hc.words W).symm X) (pull (hr.words W).symm Y)) := by
  apply pull_injective (h.words W)
  rw [pull_cancel']
  ext x y
  change X (trim v.left x) (trim v.left y) * Y (trim v.right x) (trim v.right y) =
    X ((hc.words W).symm (hc.words W (trim v.left x)))
      ((hc.words W).symm (hc.words W (trim v.left y))) *
    Y ((hr.words W).symm (hr.words W (trim v.right x)))
      ((hr.words W).symm (hr.words W (trim v.right y)))
  simp only [Equiv.symm_apply_apply]

lemma Division.ptr_combine [Fintype W] (h : Division E L U) (v : Division E C R)
    (hl : Division L C₁ R₁) (hu : Division U C₂ R₂) (hc : Division C C₁ C₂)
    (hr : Division R R₁ R₂) (X : Mat (Words W C)) (Y : Mat (Words W R)) :
    ptr (pull (h.words W).symm (v.combine X Y)) =
      hu.combine (ptr (pull (hc.words W).symm X)) (ptr (pull (hr.words W).symm Y)) := by
  rw [h.interchange v hl hu hc hr,ptr_pull,interleave_ptr,Division.combine]

lemma Division.turn_words (h : Division E L U) (X : Mat (Words W E)) :
    turn (pull (h.words W).symm X) = pull (h.symm.words W).symm X := by
  have he : (Equiv.prodComm _ _).trans (h.words W).symm = (h.symm.words W).symm := by
    apply Equiv.symm_bijective.injective
    exact Equiv.ext fun _ => rfl
  change pull (Equiv.prodComm _ _) (pull (h.words W).symm _) = _
  rw [pull_comp,he]

variable [Fintype A] {S : Finset A} {p : Blocks A}

lemma insert_crossings (hc : C ∉ p) (hp : insert C p ∈ crossings S) :
    Mixed S C ∧ p ∈ crossings S ∧ Disjoint C (covered p) := by
  obtain ⟨ht,hm⟩ := mem_crossings.mp hp
  obtain ⟨_,hh,hd⟩ := (Packing.insert_iff hc).mp ht
  exact ⟨hm C (mem_insert_self _ _),mem_crossings.mpr
    ⟨hh,fun _ hx => hm _ (mem_insert_of_mem hx)⟩,hd⟩

omit [Fintype A] in
lemma sliced_insert (S C : Finset A) (p : Blocks A) :
    sliced S (insert C p) = insert (C ∩ S) (sliced S p) := by simp [sliced]

omit [Fintype A] in
lemma Division.slice (v : Division E C R) (S : Finset A) :
    Division (E ∩ S) (C ∩ S) (R ∩ S) :=
  ⟨Disjoint.mono inter_subset_left inter_subset_left v.disj,
    by rw [← union_inter_distrib_right,v.join]⟩

omit [Fintype A] in
lemma slice_division (v : Division E C (covered p)) (S : Finset A) (hl : E ∩ S = L) :
    Division L (C ∩ S) (covered (sliced S p)) := by
  rw [covered_sliced,← hl]
  exact v.slice S

omit [Fintype A] in
lemma blockTensor_mul [Fintype W] (D : Family A W) (hp : Packing p) (he : covered p = E) :
    blockTensor D E p * blockTensor D E p =
      blockTensor (fun C => D C * D C) E p := by
  induction p using Finset.induction_on generalizing E with
  | empty => rw [← he,covered_empty,blockTensor_empty,blockTensor_empty,Matrix.one_mul]
  | @insert C p hc ih =>
    obtain ⟨hn,hp,hd⟩ := (Packing.insert_iff hc).mp hp
    have hu : Division E C (covered p) := ⟨hd,(covered_insert _ _).symm.trans he⟩
    rw [blockTensor_insert D hu hn,blockTensor_insert _ hu hn,Division.combine_mul,ih hp rfl]

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Cross
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J K L U V W T : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

structure MarginalBound (D : Mat (I × J)) (E : Mat I) (F : Mat J) : Prop where
  left : Dom (ptr (turn (Dᵀ * D))) (E * E)
  right : Dom (ptr (Dᵀ * D)) (F * F)

def ProductBound (P : Mat (I × J)) : Prop :=
  ∀ X : Mat I, X.PosSemidef → ∀ Y : Mat J, Y.PosSemidef →
    (P * (X ⊗ₖ Y) * Pᵀ).trace ≤ fnorm X * fnorm Y

lemma trace_action (P : Matrix K (I × J) ℝ) (X : Mat I) (Y : Mat J) :
    (P * (X ⊗ₖ Y) * Pᵀ).trace = probe (Pᵀ * P) X Y := by
  rw [probe,ip,symm_of_psd (gram_psd P),trace_mul_cycle]

variable [DecidableEq I] [DecidableEq J]

def crossed (D : Mat (I × J)) {E : Mat I} {F : Mat J} (he : E.PosDef) (hf : F.PosDef) :=
  D * ((root he.posSemidef)⁻¹ ⊗ₖ (root hf.posSemidef)⁻¹)

lemma crossed_cancel (D : Mat (I × J)) {E : Mat I} {F : Mat J}
    (he : E.PosDef) (hf : F.PosDef) :
    crossed D he hf * (root he.posSemidef ⊗ₖ root hf.posSemidef) = D := by
  rw [crossed,Matrix.mul_assoc,← mul_kronecker_mul,left_inv (root_pd he),
    left_inv (root_pd hf),one_kronecker_one,Matrix.mul_one]

lemma cost_inverse {X E : Mat I} (hx : X.PosSemidef) (he : E.PosDef) :
    cost E ((root he.posSemidef)⁻¹ * X * ((root he.posSemidef)⁻¹)ᵀ) = fnorm X ^ 2 := by
  let P := (root he.posSemidef)⁻¹
  have h := cost_transport E X Pᵀ
  rw [transpose_transpose,inv_root_congr he] at h
  rw [h,cost,Matrix.mul_one,Matrix.mul_one,fnorm_sq,hs2_trace,symm_of_psd hx]

lemma crossed_product {D : Mat (I × J)} {E : Mat I} {F : Mat J}
    (he : E.PosDef) (hf : F.PosDef) (h : MarginalBound D E F) :
    ProductBound (crossed D he hf) := by
  intro X hx Y hy
  let P := (root he.posSemidef)⁻¹
  let Q := (root hf.posSemidef)⁻¹
  have ht : (crossed D he hf)ᵀ * crossed D he hf =
      (Pᵀ ⊗ₖ Qᵀ) * (Dᵀ * D) * (Pᵀ ⊗ₖ Qᵀ)ᵀ := by
    rw [crossed,transpose_mul,← kron_trans,transpose_transpose]
    simp only [Matrix.mul_assoc]
    rfl
  rw [trace_action,ht,probe_compress,transpose_transpose,transpose_transpose]
  apply real_square_of_square_le (mul_nonneg (fnorm_nn _) (fnorm_nn _))
  have hh := sandwich (gram_psd D) he.posSemidef hf.posSemidef
    h.left h.right (tr_congr P hx) (tr_congr Q hy)
  rw [cost_inverse hx he,cost_inverse hy hf,← mul_pow] at hh
  exact hh

omit [DecidableEq I] in
lemma gram_marginal_norm (w : Matrix (I × J) K ℝ) :
    fnorm (root (ptr_psd (cogram_psd w))) = fnorm w := by
  rw [fnorm,hs2_tr,root_gram,trace_ptr,fnorm,hs2_trace]

omit [DecidableEq J] in
lemma gram_other_norm (w : Matrix (I × J) K ℝ) :
    fnorm (root (ptr_psd (turn_psd (cogram_psd w)))) = fnorm w := by
  rw [fnorm,hs2_tr,root_gram,trace_ptr,fnorm,hs2_trace]
  congr 1
  exact Equiv.sum_comp (Equiv.prodComm J I) (fun i => (w * wᵀ) i i)

variable [Fintype U] [Fintype V] [Fintype W] [Fintype T]

omit [DecidableEq I] [DecidableEq J] in

lemma product_cut {c : ℝ} (hc : 0 ≤ c)
    (Z : Matrix ((I × K) × (J × L)) ((U × W) × (V × T)) ℝ)
    (w : Matrix (I × J) (U × V) ℝ) (v : Matrix (K × L) (W × T) ℝ)
    {P : Mat (I × K)} {Q : Mat (J × L)} (hp : ProductBound P) (hq : ProductBound Q)
    (hz : ∀ X : Mat (I × K), X.PosSemidef → ∀ Y : Mat (J × L), Y.PosSemidef →
      probe (Z * Zᵀ) X Y ≤ c * fnorm X * fnorm Y) :
    ip Z ((P ⊗ₖ Q) * interleave w v)^2 ≤ c * hs2 w * hs2 v := by
  let X := root (ptr_psd (turn_psd (cogram_psd w)))
  let Y := root (ptr_psd (turn_psd (cogram_psd v)))
  let A := root (ptr_psd (cogram_psd w))
  let B := root (ptr_psd (cogram_psd v))
  have hx : X.PosSemidef := root_psd _
  have hy : Y.PosSemidef := root_psd _
  have ha : A.PosSemidef := root_psd _
  have hb : B.PosSemidef := root_psd _
  have hs := kron_psd hx hy
  have ht := kron_psd ha hb
  have hl : Dom (ptr (turn (interleave w v * (interleave w v)ᵀ))) ((X ⊗ₖ Y) * (X ⊗ₖ Y)) := by
    rw [interleave_tr,interleave_mul,interleave_turn,interleave_ptr,
      ← mul_kronecker_mul,root_mul,root_mul]
    exact Dom.refl _
  have hk : Dom (ptr (interleave w v * (interleave w v)ᵀ)) ((A ⊗ₖ B) * (A ⊗ₖ B)) := by
    rw [interleave_tr,interleave_mul,interleave_ptr,← mul_kronecker_mul,root_mul,root_mul]
    exact Dom.refl _
  refine (dual_cut Z _ P Q hc hs ht hl hk hz).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hp X hx Y hy) hc) (hq A ha B hb)
    (tr_congr Q ht).trace_nonneg (mul_nonneg hc (mul_nonneg (fnorm_nn _) (fnorm_nn _)))).trans_eq ?_
  rw [gram_other_norm,gram_other_norm,gram_marginal_norm,gram_marginal_norm,
    ← fnorm_sq w,← fnorm_sq v]
  ring

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Consistency
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A W : Type} [Fintype A] [DecidableEq A] [Fintype W]
  {E L U C S : Finset A} {p : Blocks A} {D : Family A W}

def Derived (D : Family A W) (Z : Mat (A → W)) : Prop := ∀ C, D C * D C = marginal C Z

def marginals (Z : Mat (A → W)) : Family A W := fun C => marginal C Z

lemma blockTensor_square {Z : Mat (A → W)} (hz : Derived D Z) (hp : Packing p)
    (he : covered p = E) :
    blockTensor D E p * blockTensor D E p = blockTensor (marginals Z) E p := by
  rw [blockTensor_mul D hp he]
  exact congrArg (fun d => blockTensor d E p) (funext hz)

private lemma ptr_empty (h : Division (∅ : Finset A) ∅ ∅) (D : Family A W) :
    ptr (pull (h.words W).symm (blockTensor D ∅ ∅)) = blockTensor D ∅ ∅ := by
  rw [blockTensor_empty,pull_one,← one_kronecker_one,ptr_kron,trace_one]
  have ht : Fintype.card (Words W (∅ : Finset A)) = 1 := by simp [Words]
  rw [ht,Nat.cast_one,one_smul]

theorem ptr_blocks (Z : Mat (A → W)) (hp : p ∈ crossings S)
    (h : Division E L U) (he : covered p = E) (hl : E ∩ S = L) (hu : E ∩ Sᶜ = U) :
    ptr (pull (h.words W).symm (blockTensor (marginals Z) E p)) =
      blockTensor (marginals Z) U (sliced Sᶜ p) := by
  induction p using Finset.induction_on generalizing E L U with
  | empty =>
    rw [covered_empty] at he
    subst E
    rw [empty_inter] at hl hu
    subst L U
    rw [show sliced Sᶜ ∅ = ∅ by simp [sliced]]
    exact ptr_empty h _
  | @insert C p hc ih =>
    obtain ⟨hm,hp',hd⟩ := insert_crossings hc hp
    have v : Division E C (covered p) := ⟨hd,(covered_insert _ _).symm.trans he⟩
    have hl' := slice_division v S hl
    have hu' := slice_division v Sᶜ hu
    have hr : Division (covered p) (covered (sliced S p)) (covered (sliced Sᶜ p)) := by
      rw [covered_sliced,covered_sliced]
      exact Division.slices _ _
    have hh := ih hp' hr rfl (covered_sliced _ _).symm (covered_sliced _ _).symm
    rw [blockTensor_insert _ v ((mem_crossings.mp hp).1.nonempty C (mem_insert_self _ _)),
      h.ptr_combine v hl' hu' (Division.slices C S) hr,hh,
      sliced_insert,blockTensor_insert _ hu' hm.2]
    exact congrArg (fun X => hu'.combine X _) (marginal_right (Division.slices C S) Z)

lemma ptr_blocks_left (Z : Mat (A → W)) (hp : p ∈ crossings S)
    (h : Division E L U) (he : covered p = E) (hl : E ∩ S = L) (hu : E ∩ Sᶜ = U) :
    ptr (turn (pull (h.words W).symm (blockTensor (marginals Z) E p))) =
      blockTensor (marginals Z) L (sliced S p) := by
  rw [Division.turn_words]
  simpa only [compl_compl] using ptr_blocks Z (crossings_compl hp) h.symm he hu
    (by simpa only [compl_compl])

def acrossBlocks (D : Family A W) (S : Finset A) (p : Blocks A) :=
  pull ((Division.slices (covered p) S).words W).symm (blockTensor D (covered p) p)

def onSlice (D : Family A W) (S : Finset A) (p : Blocks A) :=
  blockTensor D (covered p ∩ S) (sliced S p)

lemma acrossBlocks_pd (d : Admissible D) (hp : Packing p) (S : Finset A) :
    (acrossBlocks D S p).PosDef := pull_pd _ (blockTensor_pd d hp rfl)

lemma onSlice_pd (d : Admissible D) (hp : p ∈ crossings S) :
    (onSlice D S p).PosDef := blockTensor_pd d (packing_sliced hp) (covered_sliced _ _)

theorem across_marginals (d : Admissible D) {Z : Mat (A → W)} (hz : Derived D Z)
    (hp : p ∈ crossings S) :
    MarginalBound (acrossBlocks D S p) (onSlice D S p) (onSlice D Sᶜ p) := by
  have h := (mem_crossings.mp hp).1
  have hsym := symm_of_psd (acrossBlocks_pd d h S).posSemidef
  constructor
  · rw [hsym,acrossBlocks,← pull_mul,blockTensor_square hz h rfl,
      ptr_blocks_left Z hp _ rfl rfl rfl,onSlice,
      blockTensor_square hz (packing_sliced hp) (covered_sliced _ _)]
    exact Dom.refl _
  rw [hsym,acrossBlocks,← pull_mul,blockTensor_square hz h rfl,
    ptr_blocks Z hp _ rfl rfl rfl,onSlice,
    blockTensor_square hz (packing_sliced (crossings_compl hp)) (covered_sliced _ _)]
  exact Dom.refl _

variable [Nonempty (A → W)] [DecidableEq W] {Z : Mat (A → W)}

def derivedFamily (hz : Z.PosDef) : Family A W :=
  fun C => root (marginal_pd C hz).posSemidef

lemma derived_family (hz : Z.PosDef) : Derived (derivedFamily hz) Z :=
  fun _ => root_mul _

lemma derived_admissible (hz : Z.PosDef) (ht : Z.trace ≤ 1) :
    Admissible (derivedFamily hz) :=
  ⟨fun _ => root_pd (marginal_pd _ hz),fun C =>
    (root_ball (marginal_pd C hz).posSemidef (by rw [marginal_trace]; exact ht)).2⟩

end LogRank.ScaleAlgebra
end
