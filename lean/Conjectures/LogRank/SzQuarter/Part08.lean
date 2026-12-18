import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Conjectures.LogRank.SzQuarter.Part07

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.ScaleModel.HighOrder
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleCuts Stretched
open scoped ComplexOrder

variable {X U H Z : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype Z]
  {μ : Law X} {u : X → U → ℝ} {a b P S ε δ : ℝ}
  {p q i j m : ℕ} {A : Coeff p U H Z}

def centered (μ : Law X) (u : X → U → ℝ) (x : X) : U → ℝ :=
  (1/4:ℝ) • (u x - mean μ u)

lemma centered_unit (hu : Bdd μ u 1) : Bdd μ (centered μ u) 1 := by
  intro x hx
  rw [centered, vnorm_scale, abs_of_pos (by norm_num : (0:ℝ)<1/4)]
  linarith only [vnorm_sub (u x) (mean μ u), hu.mean, hu x hx]

lemma centered_spread (h : Spread μ (fun x => u x - mean μ u) a) (ha : 0 ≤ a) :
    Spread μ (centered μ u) a := by
  exact (h.smul (1/4)).mono (by linarith only [ha])

def PowerDom (μ : Law X) (u : X → U → ℝ) (m p : ℕ) (a b : ℝ) : Prop :=
  ∀ i, m ≤ i → i ≤ p → ∃ Δ : Mat (Word U i), Δ.PosSemidef ∧ Δ.trace ≤ b ∧
    Dom (second μ (fun x => power i (centered μ u x))) (a • (1 : Mat (Word U i)) + Δ)

lemma power_dom_of_multi {C D K r : ℝ} {L : ℕ} (hm : Multi C L)
    (hK : 2 ≤ K) (hD : 1 ≤ D) (hr : 0 < r) (hr' : r ≤ 1) (he : 0 < ε) (he' : ε ≤ 1)
    (hlarge : (2+D+p+1/r+log (2/ε))^L ≤ log K)
    (hU : ∀ i, i ≤ p → (Fintype.card (Word U i) : ℝ) ≤ K^D)
    (hu : Bdd μ u 1) (hs : Scalar μ K r (centered μ u)) (ha : 0 ≤ a)
    (h : Spread μ (fun x => u x - mean μ u) a)
    (hb : (multiplier C D r)^2 * a ≤ b) (hb' : b ≤ 1) :
    PowerDom μ u m p (2*b^m) (2*ε^2) := by
  have hb0 := (mul_nonneg (sq_nonneg _) ha).trans hb
  intro i hmi hip
  have hs' : (2+D+Fintype.card (Fin i)+1/r+log (2/ε))^L ≤ log K := by
    rw [Fintype.card_fin]
    apply le_trans _ hlarge
    gcongr
    exact add_nonneg (by positivity) (Real.log_nonneg
      ((one_le_div he).mpr (by linarith only [he'])))
  obtain ⟨Δ, hd, ht, hg⟩ := product_spread (μ := μ)
    (U := fun _ : Fin i => U) (u := fun x _ => centered μ u x) (a := fun _ => a)
    hm hK hD hr hr' he he' hs' (hU i hip)
    (fun x hx _ => centered_unit hu x hx) (fun _ => hs) (fun _ => ha)
    (fun _ => centered_spread h ha)
  refine ⟨Δ,hd,ht,hg.trans ?_⟩
  simp only [prod_const, card_univ, Fintype.card_fin, pow_mul, mul_assoc, ← mul_pow]
  apply Dom.plus _ (Dom.refl Δ)
  intro v
  rw [quad_smul,quad_smul,quad_one]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) ha) hb _).trans
      (pow_le_pow_of_le_one hb0 hb' hmi)) (by norm_num)) (dot_nn _)

omit [Fintype Z] in
lemma scaled_slice (B : Coeff i U H Z) (hj : j ≤ i) (x : X) :
    jet B (u x - mean μ u) j =
      slice (((i.choose j : ℝ)*4^(i-j)) • pop (canonical B) (Nat.sub_add_cancel hj))
        (power (i-j) (centered μ u x)) := by
  have he : u x - mean μ u = (4:ℝ) • centered μ u x := by
    rw [centered, smul_smul, show (4:ℝ)*(1/4)=1 by norm_num, one_smul]
  rw [jet_eq _ _ hj, he, atPower_smul, smul_smul, atPower, slice, slice, Matrix.smul_mul]

lemma scaled_slice_cost (hb : Caps A (mean μ u) (2*P) S) (hs : 1 ≤ S)
    (hi : i ≤ p) (hj : j ≤ i) :
    Op (((i.choose j : ℝ)*4^(i-j)) • pop (canonical (jet A (mean μ u) i)) (Nat.sub_add_cancel hj))
      (8^p * (2*P*S^p)) := by
  apply (((hb i hi).canonical.pop _).scale (by positivity)).mono
  have h1 := (choose_bound i j).trans (pow_le_pow_right₀ (by norm_num) hi)
  have h2 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) ((Nat.sub_le i j).trans hi)
  have h3 : (i.choose j : ℝ)*4^(i-j) ≤ 8^p := by
    simpa only [← mul_pow,show (2:ℝ)*4=8 by norm_num] using mul_le_mul h1 h2
      (by positivity) (by positivity)
  exact mul_le_mul h3 (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hi) hb.nn)
    (hb i hi).nn (by positivity)

lemma omitted_prob (hb : Caps A (mean μ u) (2*P) S) (hs : 1 ≤ S)
    (h : PowerDom μ u m p a b) (ha : 0 ≤ a)
    (hi : i ≤ p) (hj : j+m ≤ i) (he : 0 < ε) :
    μ.prob (fun x => ¬Op (jet (jet A (mean μ u) i) (u x-mean μ u) j) ε) ≤
      (4 * (a*Fintype.card Z + b) * (8^p * (2*P*S^p))^2) / ε^2 := by
  obtain ⟨Δ, hd, ht, hg⟩ := h (i-j) (by omega) (by omega)
  have hji : j ≤ i := by omega
  have eq : (fun a b : Word U (i-j) => Classical.propDecidable (a=b)) =
      (fun a b : Word U (i-j) => Fintype.decidablePiFintype a b) := Subsingleton.elim _ _
  rw [← eq] at hg
  obtain ⟨f,hf,hE⟩ := slice_error (μ := μ) (u := fun x => power (i-j) (centered μ u x))
    hd ha hg (scaled_slice_cost hb hs hi hji)
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (prob_markov μ (fun x => sq_nonneg (f x)) _ ?_).trans (hE.trans ?_)
  · intro x _ hx
    rw [scaled_slice _ hji] at hx
    exact pow_le_pow_left₀ he.le (le_of_not_ge (fun hle => hx ((hf x).mono hle))) _
  · gcongr

lemma retain_half {P : X → Prop} (h : μ.prob (fun x => ¬P x) ≤ 1/2) :
    ∃ ν, Shift μ ν (log 2) ∧ ∀ x, 0 < ν x → P x := by
  rw [prob_not] at h
  exact Shift.on_weight (by norm_num : (0:ℝ)<2) (by linarith only [h])

lemma tail_support (hb : Caps A (mean μ u) (2*P) S) (hs : 1 ≤ S)
    (h : PowerDom μ u m p a b) (ha : 0 ≤ a) (hb' : 0 ≤ b)
    (he : 0 < ε)
    (hsmall : (p+1:ℝ)^2 * ((4*(a*Fintype.card Z + b)*(8^p*(2*P*S^p))^2)/ε^2) ≤ 1/2) :
    ∃ ν, Shift μ ν (log 2) ∧ ∀ x, 0 < ν x → TailSmall A q m (mean μ u) (u x) ε := by
  let s := (range (p+1) ×ˢ range (p+1)).filter fun ij => q < ij.1 ∧ ij.2+m ≤ q
  let test : ℕ × ℕ → X → Prop := fun ij x =>
    ¬ Op (jet (jet A (mean μ u) ij.1) (u x-mean μ u) ij.2) ε
  have hh (ij : ℕ × ℕ) (hij : ij ∈ s) :
      μ.prob (test ij) ≤ (4*(a*Fintype.card Z + b)*(8^p*(2*P*S^p))^2)/ε^2 := by
    simp only [s, mem_filter, mem_product, mem_range] at hij
    exact omitted_prob hb hs h ha (by omega) (by omega) he
  apply retain_half
  refine le_trans (prob_mono_on μ (Q := fun x => ∃ ij ∈ s, test ij x) ?_)
    ((prob_union_le μ s test hh).trans (le_trans ?_ hsmall))
  · intro x _ hx
    unfold TailSmall at hx
    push Not at hx
    obtain ⟨i,hi,hip,j,hj,ho⟩ := hx
    refine ⟨(i,j),?_,ho⟩
    simp only [s, mem_filter, mem_product, mem_range]
    omega
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    have ht := Nat.cast_le (α := ℝ) |>.mpr
      (card_filter_le (range (p+1) ×ˢ range (p+1))
        (fun ij => q < ij.1 ∧ ij.2+m ≤ q))
    simpa only [s, card_product, card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one, sq] using ht

theorem compress_dom {D : ℝ} (hu : Bdd μ u 1)
    (hA : ∀ x, 0 < μ x → Caps A (u x) P S)
    (hmean : Spread μ (fun x => u x - mean μ u) (δ^2)) (hd : 0 ≤ δ)
    (h : PowerDom μ u m p a b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : q ≤ p) (hm : m ≤ q) (hp : 1 ≤ P) (hs : 1 ≤ S) (hD : S ≤ D)
    (hD' : ∀ j, q < j+m → S^q ≤ D^j)
    (he : 0 < ε) (he' : (p+1:ℝ)*ε ≤ 1) (h1 : 2^p * (P*S^p*(p*δ)) ≤ 1)
    (h2 : (p+1:ℝ)^2 * ((4*(a*Fintype.card Z + b)*(8^p*(2*P*S^p))^2)/ε^2) ≤ 1/2) :
    ∃ (ν : Law X) (B : Coeff q (Option U) H Z), Shift μ ν (log 2) ∧
      ∀ x, 0 < ν x → Caps B (padVec (u x)) (truncationFactor q*P) (4*D) ∧
        Op (atPower A (u x) - atPower B (padVec (u x))) ((p+1:ℝ)*ε) := by
  have hc := caps_mean hu hmean hd hp hs h1 hA
  obtain ⟨ν,hν,ht⟩ := tail_support (q := q) hc hs h ha hb he h2
  obtain ⟨B,hB⟩ := truncate A _ hc hu.mean hq hm hp hs hD he.le he' hD'
  exact ⟨ν,B,hν,fun x hx => hB _ (hu x (hν.support hx)) (hA x (hν.support hx)) (ht x hx)⟩

end LogRank.ScaleModel
end

-- LogRank.ScaleTransfer.Stack
noncomputable section
namespace LogRank.ScaleTransfer
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V U W I : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype W] [Fintype I]
  {μ : Law X} {K a L : ℝ}

def read (e : U ↪ V) : Matrix U V ℝ :=
  Matrix.of fun i j => if e i = j then 1 else 0

omit [Fintype U] in
lemma read_apply (e : U ↪ V) (v : V → ℝ) : read e *ᵥ v = v ∘ e := by
  ext i
  simp [read, mulVec, dotProduct]

lemma read_small (e : U ↪ V) : Small (read e) := by
  intro v
  rw [read_apply, dotProduct, dotProduct]
  have h : ∑ i ∈ univ.image e, v i * v i ≤ ∑ i, v i * v i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => mul_self_nonneg _
  rw [sum_image (Function.Injective.injOn e.injective)] at h
  exact h

lemma mixed_of_read {u : X → U → ℝ} {w : X → W → ℝ}
    {v : X → V → ℝ} (hL : 0 ≤ L)
    (h : ∀ F : Mat V, Small F → Tails μ K a (fun x => L * quad F (v x)))
    {e : U ↪ V} {g : W ↪ V}
    (hu : ∀ x, u x = √L • (v x ∘ e))
    (hw : ∀ x, w x = √L • (v x ∘ g)) :
    Mixed μ K a u w := by
  intro B hB
  let F := (read e)ᵀ * (B * read g)
  have he : (fun x => u x ⬝ᵥ (B *ᵥ w x)) = fun x => L * quad F (v x) := by
    funext x
    rw [hu,hw,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      ← mul_assoc, mul_self_sqrt hL,quad]
    simp only [F, ← mulVec_mulVec, mv_dot (read e)ᵀ, transpose_transpose, read_apply]
  rw [he]
  exact h _ ((read_small e).transpose.comp (hB.comp (read_small g)))

abbrev Packed (A : I → Type) := Bool ⊕ Sigma A

variable {A : I → Type} [∀ i, Fintype (A i)]

def slot (A : I → Type) (i : I) : A i ↪ Packed A where
  toFun j := Sum.inr ⟨i,j⟩
  inj' := by intro j k h; simpa using h

def constSlot (A : I → Type) : Unit ↪ Packed A where
  toFun _ := Sum.inl true
  inj' := fun _ _ _ => Subsingleton.elim _ _

def packedEnergy (I : Type) [Fintype I] : ℝ := 4 * (2 + (Fintype.card I : ℝ))

lemma energy_pos (I : Type) [Fintype I] : 0 < packedEnergy I := by
  unfold packedEnergy
  positivity

def pack (v : ∀ i, X → A i → ℝ) (x : X) (i : Packed A) : ℝ :=
  match i with
  | .inl true => 1
  | .inl false => √(packedEnergy I - 1 - ∑ j, v j x ⬝ᵥ v j x)
  | .inr ⟨j,k⟩ => v j x k

omit [Fintype X] in
lemma pack_size {v : ∀ i, X → A i → ℝ} {x : X}
    (hv : ∀ i, vnorm (v i x) ≤ 2) :
    pack v x ⬝ᵥ pack v x = packedEnergy I := by
  have hs : ∑ i, v i x ⬝ᵥ v i x ≤ ∑ _i : I, (2:ℝ)^2 :=
    sum_le_sum fun i _ => (vnorm_iff (by norm_num)).mp (hv i)
  have h : 0 ≤ packedEnergy I - 1 - ∑ j, v j x ⬝ᵥ v j x := by
    simp only [sum_const, card_univ, nsmul_eq_mul] at hs
    unfold packedEnergy
    linarith
  rw [dotProduct,Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_sigma]
  simp only [pack,mul_self_sqrt h,one_mul]
  unfold dotProduct
  ring

lemma regularize_exact (μ : Law X) (v : ∀ i, X → A i → ℝ)
    (hv : ∀ i x, 0 < μ x → vnorm (v i x) ≤ 2) (hK : 0 < K) (a : ℝ) :
    ∃ ν : Law X, Change μ ν (16*K^a * packedEnergy I ^ 2 * log (Fintype.card (Packed A) : ℝ)) ∧
    (∀ i, Scalar ν K a (v i)) ∧ (∀ i j, Mixed ν K a (v i) (v j)) ∧
    ∀ i, Mixed ν K a (v i) (fun _ (_ : Unit) => 1) := by
  have hL := energy_pos I
  let s : Signal μ (Packed A) := {
    v := fun x => (√(packedEnergy I))⁻¹ • pack v x
    unit := by
      intro x hx
      rw [dot_scale, inv_pow, sq_sqrt hL.le, pack_size (fun i => hv i x hx), inv_mul_cancel₀ hL.ne'] }
  have hs (x : X) : √(packedEnergy I) • s.v x = pack v x :=
    smul_inv_smul₀ (sqrt_pos.mpr hL).ne' _
  have hr (i : I) (x : X) : v i x = √(packedEnergy I) • (s.v x ∘ slot A i) := by
    funext j
    exact (congrFun (hs x) (slot A i j)).symm
  have hc (x : X) : (fun _ : Unit => (1:ℝ)) =
      √(packedEnergy I) • (s.v x ∘ constSlot A) := by
    funext j
    exact (congrFun (hs x) (constSlot A j)).symm
  obtain ⟨ν,hν,ht⟩ := select_tests (a := a) s hK hL
  exact ⟨ν,hν,fun i => mixed_of_read hL.le ht (hr i) (hr i),
    fun i j => mixed_of_read hL.le ht (hr i) (hr j),
    fun i => mixed_of_read hL.le ht (hr i) hc⟩

end LogRank.ScaleTransfer
end

-- LogRank.ScaleTransfer.Regularization
noncomputable section
namespace LogRank.ScaleTransfer
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X I : Type} [Fintype X] [Fintype I]
  {K a b d x r s : ℝ}

lemma log_le_twice_sqrt (h : 0 ≤ s) : log s ≤ 2 * √s := by
  have hs := log_le_rpow_div h (by norm_num : (0:ℝ)<1/2)
  rw [← Real.sqrt_eq_rpow] at hs
  linarith

lemma absorb_sqrt (hx : 2 ≤ x) (hr : 1 ≤ r * x)
    (hs : 0 ≤ s) (h : 3*x ≤ √s) :
    √s + log s ≤ r*s := by
  have hxp : 0 < x := by linarith
  have hrp : 0 ≤ r := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ r*x) hxp
  have he : 3 ≤ r * √s :=
    calc
      _ ≤ 3 * (r*x) := by linarith
      _ = r * (3*x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h hrp
  have hv := mul_le_mul_of_nonneg_right he (sqrt_nonneg s)
  rw [mul_assoc,mul_self_sqrt hs] at hv
  linarith only [hv, log_le_twice_sqrt hs]

lemma regular_cost {H D : ℝ} (hK : 2 ≤ K) (hd : 1 ≤ d) (hab : a < b)
    (hH : 2 ≤ H) (hD : 0 < D) (hDim : D ≤ H*K^d)
    (hs : (2 + log H + log (2*d) + 1/(b-a))^12 ≤ log K) :
    16 * K^a * (4*H)^2 * log D ≤ K^b := by
  have hk : 0 < K := by linarith
  have hkp := rpow_pos_of_pos hk a
  have hp : 0 < H := by linarith
  have hdp : 0 < d := by linarith
  have hr : 0 < b-a := by linarith
  have hh := log_nonneg (show 1 ≤ H by linarith)
  have ht := log_nonneg (show 1 ≤ 2*d by linarith)
  have hu : 0 ≤ 1/(b-a) := by positivity
  let x := 2 + log H + log (2*d) + 1/(b-a)
  have hx : 2 ≤ x := by unfold x; linarith
  have hx' : 0 < x := by linarith
  have hxr : 1 ≤ (b-a)*x := by
    rw [mul_comm, ← div_le_iff₀ hr]
    unfold x
    linarith
  have hl : 0 ≤ log K := log_nonneg (by linarith)
  have hn : 32*x ≤ √(log K) := by
    have h₁ : (32:ℝ) ≤ x^5 := by
      exact (show (32:ℝ) = 2^5 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) hx 5)
    refine (mul_le_mul_of_nonneg_right h₁ hx'.le).trans ?_
    rw [← pow_succ, le_sqrt (by positivity) hl, ← pow_mul]
    exact hs
  have hlog : 1 ≤ log K := by
    have h₁ : 2 ≤ √(log K) := by linarith
    exact le_trans (by norm_num : (1:ℝ) ≤ 2^2) ((pow_le_pow_left₀
      (by norm_num) h₁ 2).trans_eq (sq_sqrt hl))
  have hu' : log D ≤ H*d*log K := by
    have h₁ := log_le_log hD hDim
    rw [log_mul hp.ne' (rpow_pos_of_pos hk d).ne', log_rpow hk] at h₁
    have h₂ := one_le_mul_of_one_le_of_one_le hd hlog
    have h₃ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ H-1)
    linarith [log_le_sub_one_of_pos hp]
  refine (mul_le_mul_of_nonneg_left hu' (by positivity)).trans ?_
  rw [← log_le_log_iff (by positivity) (by positivity)]
  have ht' := absorb_sqrt hx hxr hl (by linarith)
  have hc : log (16:ℝ) ≤ 16 := log_le_self (by norm_num)
  have hc' : log (4:ℝ) ≤ 4 := log_le_self (by norm_num)
  have hdd := log_le_log hdp (by linarith : d ≤ 2*d)
  have hA : 0 < log K := by linarith
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) hp.ne',
    log_mul (by positivity) hA.ne', log_mul hp.ne' hdp.ne', log_rpow hk, log_rpow hk]
  push_cast
  unfold x at hn
  linarith

theorem regularization : ∃ L : ℕ, Regularization L := by
  refine ⟨12, ?_⟩
  intro X I _ _ A _ K d a b hk hd _ hab _ hs hdim μ v hv
  have hK : 0 < K := by linarith
  have hK' : 1 ≤ K^d := one_le_rpow (by linarith) (by linarith)
  obtain ⟨ν,hν,h⟩ := regularize_exact μ v hv hK a
  refine ⟨ν,hν.mono ?_,h⟩
  apply regular_cost hk hd hab (by simp) _ _ hs
  · rw [Fintype.card_sum,Fintype.card_bool,Nat.cast_add]
    positivity
  rw [Fintype.card_sum,Fintype.card_bool,Fintype.card_sigma,Nat.cast_add,Nat.cast_sum]
  have hv' := sum_le_sum (s := univ) fun i _ => hdim i
  rw [sum_const,card_univ,nsmul_eq_mul] at hv'
  push_cast
  linarith

end LogRank.ScaleTransfer
end

-- LogRank.ScaleTransfer.Stability
noncomputable section
namespace LogRank.ScaleTransfer
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X : Type} [Fintype X] {μ ν : Law X} {f : X → ℝ}
  {K a b B σ t : ℝ}

lemma Tails.shift (h : Tails μ K a f) (hv : ∀ x, 0 < μ x → |f x| ≤ B)
    (hg : Change μ ν b) (ht : 0 < t) :
    ν.E (fun x => |f x - μ.E f|) ≤ t + 4*B*exp (b - K^a*t^2) := by
  let A x := t < |f x - μ.E f|
  have hfm := (μ.abs_E_le f).trans (μ.E_le_of_forall_le hv)
  have hb : 0 ≤ B := (abs_nonneg _).trans hfm
  have h₁ : ν.E (fun x => |f x - μ.E f|) ≤ t + 2*B*ν.prob A := by
    rw [Law.prob_E, ← Law.E_mul_left, ← ν.E_const t, ← Law.E_add]
    refine ν.E_mono fun x hx => ?_
    split
    · rw [mul_one]
      have hfx := hv x (hg.ac x hx)
      linarith [abs_sub (f x) (μ.E f)]
    next hn => rw [mul_zero,add_zero]; exact le_of_not_gt hn
  refine h₁.trans (add_le_add le_rfl ?_)
  have h₂ := (hg.prob A).trans (mul_le_mul_of_nonneg_left (h t ht) (exp_pos _).le)
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*B)).trans_eq ?_
  rw [sub_eq_add_neg,exp_add,neg_mul]
  ring

lemma stability_factor {r q : ℝ} (hr : 64 ≤ r) (hq : 1 ≤ q) :
    16*exp (q-q*r) ≤ r⁻¹ := by
  have hrp : 0 < r := by linarith
  have hs : 8 ≤ √r := (le_sqrt (by norm_num) hrp.le).mpr (by norm_num; exact hr)
  have hh : 1 + 2 * log r ≤ r := by
    nlinarith [log_le_twice_sqrt hrp.le,sq_sqrt hrp.le]
  rw [← log_le_log_iff (by positivity) (by positivity), log_inv, log_mul (by norm_num)
    (exp_pos _).ne', log_exp]
  linarith [log_le_log (by norm_num) (show (16:ℝ) ≤ r by linarith),
    mul_nonneg (sub_nonneg.mpr hq) (by linarith : 0 ≤ r-1)]

lemma Tails.stable_abs (h : Tails μ K a f) (hv : ∀ x, 0 < μ x → |f x| ≤ 4)
    (hK : 2 ≤ K) (hσ : 0 < σ) (ha : σ ≤ a) (hs : 192/σ ≤ log K)
    (hg : Change μ ν (K^(a-σ))) :
    ν.E (fun x => |f x - μ.E f|) ≤ 2 * K^(-σ/3) := by
  have hk : 0 < K := by linarith
  have hr : 64 ≤ K^(σ/3) := by
    rw [rpow_def_of_pos hk]
    refine le_trans ?_ (add_one_le_exp _)
    linarith [(div_le_iff₀ hσ).mp hs]
  have hq : 1 ≤ K^(a-σ) := one_le_rpow (by linarith) (sub_nonneg.mpr ha)
  have hu := h.shift hv hg (rpow_pos_of_pos hk (-σ/3))
  rw [← rpow_mul_natCast hk.le, ← rpow_add hk,
    show a + -σ/3*(2:ℕ) = (a-σ) + σ/3 by push_cast; ring,
    rpow_add hk, show -σ/3 = -(σ/3) by ring, rpow_neg hk.le] at hu
  rw [show -σ/3 = -(σ/3) by ring, rpow_neg hk.le]
  linarith only [hu,stability_factor hr hq]

lemma Tails.stable (h : Tails μ K a f) (hv : ∀ x, 0 < μ x → |f x| ≤ 4)
    (hK : 2 ≤ K) (hσ : 0 < σ) (ha : σ ≤ a) (hs : 192/σ ≤ log K)
    (hg : Change μ ν (K^(a-σ))) :
    |ν.E f - μ.E f| ≤ 2 * K^(-σ/3) := by
  have hs' := ν.abs_E_le (fun x => f x - μ.E f)
  rw [Law.E_sub,Law.E_const] at hs'
  exact hs'.trans (h.stable_abs hv hK hσ ha hs hg)

end LogRank.ScaleTransfer
end

-- LogRank.ScaleModel.Regular
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer
open scoped ComplexOrder

variable {X U V Z H : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z] [Fintype H]
  {μ : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {K r a c : ℝ}

lemma Shift.change {ν : Law X} (h : Shift μ ν c) : Change μ ν c := h

lemma shift_zero (μ : Law X) (hc : 0 ≤ c) : Change μ μ c := (Shift.refl μ).mono hc

lemma Op.mixed {A : Matrix Z U ℝ} {B : Matrix H V ℝ}
    (ha : Op A 1) (hb : Op B 1) (h : Mixed μ K r u v) :
    Mixed μ K r (fun x => A *ᵥ u x) (fun x => B *ᵥ v x) := by
  intro C hc
  have hh := h (Aᵀ * (C * B)) (ha.transpose.on_left ((Op.of_small hc).on_right hb)).small
  simpa only [← mulVec_mulVec, mv_dot Aᵀ, transpose_transpose] using hh

lemma Op.scalar {A : Matrix Z U ℝ} (ha : Op A 1) (h : Scalar μ K r u) :
    Scalar μ K r (fun x => A *ᵥ u x) := by
  intro C hc
  have hh := h (Aᵀ * C * A) ((ha.transpose.on_left (Op.of_small hc)).on_right ha).small
  simpa only [quad_compress] using hh

lemma scalar_of_mixed (h : Mixed μ K r u u) : Scalar μ K r u := h

lemma tails_linear (hm : Mixed μ K r u (fun _ (_ : Unit) => 1)) {z : U → ℝ}
    (hz : vnorm z ≤ 1) : Tails μ K r (fun x => u x ⬝ᵥ z) := by
  let c : Unit → ℝ := fun _ => 1
  have hc : vnorm c ≤ 1 := by simp [c, vnorm, dotProduct]
  have ht := hm _ ((Op.outer hz hc).mono (by norm_num : (1:ℝ)*1 ≤ 1)).small
  simpa [outer_apply, c, dotProduct] using ht

lemma unit_direction (z : U → ℝ) :
    ∃ y : U → ℝ, vnorm y ≤ 1 ∧ z = vnorm z • y := by
  by_cases hz : vnorm z = 0
  · exact ⟨0, by simp, by simp [vnorm_eq_zero.mp hz]⟩
  have hp := lt_of_le_of_ne (vnorm_nn z) (Ne.symm hz)
  refine ⟨(vnorm z)⁻¹ • z, ?_, ?_⟩
  · rw [vnorm_scale, abs_of_pos (by positivity), inv_mul_cancel₀ hz]
  · rw [smul_smul, mul_inv_cancel₀ hz, one_smul]

lemma spread_unit (h : ∀ z, vnorm z ≤ 1 → μ.E (fun x => (u x ⬝ᵥ z)^2) ≤ a) :
    Spread μ u a := by
  intro z
  obtain ⟨y,hy,he⟩ := unit_direction z
  conv_lhs => rw [he]
  simp only [dotProduct_smul, smul_eq_mul, mul_pow, Law.E_mul_left]
  rw [mul_comm a, ← vnorm_sq]
  exact mul_le_mul_of_nonneg_left (h y hy) (sq_nonneg _)

lemma mean_dot (μ : Law X) (u : X → U → ℝ) (z : U → ℝ) :
    mean μ u ⬝ᵥ z = μ.E (fun x => u x ⬝ᵥ z) := by
  simp only [mean, sum_dotProduct, smul_dotProduct, smul_eq_mul, Law.E]

lemma linear_variance (hK : 2 ≤ K) (hr : 0 < r) (hs : 192/r ≤ log K)
    (hu : Bdd μ u 1) (hm : Mixed μ K r u (fun _ (_ : Unit) => 1)) :
    Spread μ (fun x => u x - mean μ u) (4*K^(-r/3)) := by
  apply spread_unit
  intro z hz
  have h (x : X) (hx : 0 < μ x) : |u x ⬝ᵥ z| ≤ 1 :=
    (dot_bound _ _).trans ((mul_le_of_le_one_right (vnorm_nn _) hz).trans (hu _ hx))
  have ht := (tails_linear hm hz).stable_abs (fun x hx => (h x hx).trans (by norm_num))
    hK hr le_rfl hs (shift_zero μ (by rw [sub_self, Real.rpow_zero]; norm_num))
  have hm' : |mean μ u ⬝ᵥ z| ≤ 1 := (dot_bound _ _).trans
    ((mul_le_of_le_one_right (vnorm_nn _) hz).trans hu.mean)
  calc
    _ ≤ μ.E (fun x => 2*|u x ⬝ᵥ z - mean μ u ⬝ᵥ z|) := by
      apply μ.E_mono
      intro x hx
      rw [sub_dotProduct, ← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right
        ((abs_sub _ _).trans (by linarith only [h x hx,hm'])) (abs_nonneg _)
    _ ≤ _ := by rw [Law.E_mul_left, mean_dot]; linarith only [ht]

lemma scalar_centered (hu : Bdd μ u 1) (h : Scalar μ K r (fun x => padVec (u x))) :
    Scalar μ K r (centered μ u) := by
  have hc := direction_op (tailCoord_op U) (scalarCoord_norm U) hu.mean
  have ha := (hc.scale (by norm_num : (0:ℝ) ≤ 1/4)).mono
    (by norm_num : (1/4:ℝ)*4 ≤ 1)
  have hh := ha.scalar h
  simp only [smul_mulVec, direction_apply, tailCoord_apply, scalarCoord_apply, one_smul] at hh
  exact hh

lemma spread_of_pad (hK : 2 ≤ K) (hr : 0 < r) (hs : 192/r ≤ log K) (hu : Bdd μ u 1)
    (hm : Mixed μ K r (fun x => padVec (u x)) (fun _ (_ : Unit) => 1)) :
    Spread μ (fun x => u x - mean μ u) ((4*K^(-r/6))^2) := by
  have hp : Bdd μ (fun x => padVec (u x)) 1 := fun x hx => padVec_unit (hu x hx)
  have h := (linear_variance hK hr hs hp hm).map (by positivity) (tailCoord_op U)
  simp only [Matrix.mulVec_sub, ← mean_matrix, tailCoord_apply] at h
  have hk : 0 < K := by linarith
  rw [mul_pow, ← Real.rpow_mul_natCast hk.le,
    show -r/6 * ((2:ℕ):ℝ) = -r/3 by push_cast; ring]
  convert h using 1
  ring

lemma regularize_centered {D s : ℝ} {L : ℕ} (h : Regularization L)
    (hK : 2 ≤ K) (hD : 1 ≤ D) (hr : 0 < r) (hrs : r < s) (hs : s ≤ 1)
    (hg : 192/r ≤ log K)
    (hl : (2+log 3+log (2*D)+1/(s-r))^L ≤ log K)
    (hd : (Fintype.card U:ℝ)+1 ≤ K^D)
    (hu : Bdd μ u 1) :
    ∃ ν, Shift μ ν (K^s) ∧ Scalar ν K r (centered ν u) ∧
      Spread ν (fun x => u x - mean ν u) ((4*K^(-r/6))^2) := by
  have hp : Bdd μ (fun x => padVec (u x)) 1 := fun x hx => padVec_unit (hu x hx)
  obtain ⟨ν, hν, hs', _, hm⟩ := h (I := Unit) (V := fun _ => Option U) hK hD hr hrs hs
    (by simpa [show (2:ℝ)+1=3 by norm_num] using hl) (fun _ => by simpa using hd) μ (fun _ x => padVec (u x))
    (fun _ x hx => (hp x hx).trans (by norm_num))
  have hn : Shift μ ν (K^s) := hν
  exact ⟨ν, hn, scalar_centered (hu.shift hn) (hs' ()), spread_of_pad hK hr hg
    (hu.shift hn) (hm ())⟩

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.PairSpread
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleCuts ScaleTransfer
variable {X U V H Z : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype H] [Fintype Z]
  {μ : Law X} {u : X → U → ℝ} {v : X → V → ℝ}
  {a b c K C D r R ε δ : ℝ} {L : ℕ}

lemma E_abs_dot {f g : X → V → ℝ} (hf : Bdd μ f 1) :
    |μ.E (fun x => f x ⬝ᵥ g x)| ≤ μ.E (fun x => vnorm (g x)) := by
  refine (μ.abs_E_le _).trans (μ.E_mono fun x hx => ?_)
  exact (dot_bound _ _).trans (mul_le_of_le_one_left (vnorm_nn _) (hf x hx))

lemma E_root {f : X → ℝ} (he : 0 ≤ ε) (h : μ.E (fun x => f x ^ 2) ≤ ε^2) :
    μ.E f ≤ ε := by
  nlinarith only [(E_square μ f).trans h,he]

lemma Spread.independent_pair (h : Spread μ u a) (g : Spread μ v b) (ha : 0 ≤ a)
    (hb : 0 ≤ b) {A : Matrix Z (U × V) ℝ} (hA : Op A R) :
    μ.E (fun x => μ.E (fun y => vnorm (A *ᵥ prodVec (u y) (v x))^2)) ≤
      a * b * (Fintype.card Z * R^2) := by
  rw [Law.E_comm, mul_comm a b, mul_assoc]
  simp only [← slice_apply]
  calc
    _ ≤ μ.E (fun y => b * hs2 (ScaleModel.slice A (u y))) := μ.E_mono fun _ _ => g.image _
    _ ≤ _ := by
      rw [Law.E_mul_left]
      exact mul_le_mul_of_nonneg_left ((h.slice A).trans
        (mul_le_mul_of_nonneg_left hA.hs_bound ha)) hb

lemma relative_pair (hrel : Relative C L) (hK : 2 ≤ K) (hD : 1 ≤ D)
    (hR : 4 ≤ R) (hr : 0 < r) (hr' : r ≤ 1) (he : 0 < ε) (he' : ε ≤ 1)
    (hl : (2+D+1/r+log (2*R/ε))^L ≤ log K)
    (hdU : (Fintype.card U:ℝ) ≤ K^D) (hdV : (Fintype.card V:ℝ) ≤ K^D)
    (hdZ : (Fintype.card Z:ℝ) ≤ K^D)
    (hu : Bdd μ u 1) (hv : Bdd μ v 1) (hs : Scalar μ K r u)
    (h : Spread μ u a) (g : Spread μ v b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {A : Matrix Z (U × V) ℝ} (hA : Op A R) (hd : 0 ≤ δ)
    (hsmall : (multiplier C D r)^2 * (a * b * (Fintype.card Z * R^2)) + ε^2 ≤ δ^2) :
    μ.E (fun x => vnorm (A *ᵥ prodVec (u x) (v x))) ≤ δ := by
  apply E_root hd
  exact (hrel hK hD hR hr hr' he he' hl hdU hdV hdZ μ u v A hA.bound
    (fun x hx => ⟨hu x hx,hv x hx⟩) hs).trans
    ((add_le_add_left (mul_le_mul_of_nonneg_left
      (h.independent_pair g ha hb hA) (sq_nonneg _)) _).trans hsmall)

def PairError (μ : Law X) (u : X → U → ℝ) (V Z : Type) [Fintype V] [Fintype Z]
    (t R δ : ℝ) : Prop :=
  ∀ v : X → V → ℝ, Bdd μ v 1 → Spread μ v t⁻¹ →
    ∀ A : Matrix Z (U × V) ℝ, Op A R →
    μ.E (fun x => vnorm (A *ᵥ prodVec (u x - mean μ u) (v x))) ≤ δ

lemma pair_error {t P : ℝ} (hrel : Relative C L) (hK : 2 ≤ K) (hD : 1 ≤ D)
    (hR : 4 ≤ R) (hr : 0 < r) (hr' : r ≤ 1) (he : 0 < ε) (he' : ε ≤ 1)
    (hl : (2+D+1/r+log (2*R/ε))^L ≤ log K)
    (hdU : (Fintype.card U:ℝ) ≤ K^D) (hdV : (Fintype.card V:ℝ) ≤ K^D)
    (hdZ : (Fintype.card Z:ℝ) ≤ K^D)
    (hu : Bdd μ u 1) (hs : Scalar μ K r (centered μ u))
    (h : Spread μ (fun x => u x - mean μ u) a) (ha : 0 ≤ a) (ht : 0 < t)
    (hp : 4*P ≤ R) (hd : 0 ≤ δ)
    (hsmall : (multiplier C D r)^2 * (a * t⁻¹ * (Fintype.card Z * R^2)) + ε^2 ≤ δ^2) :
    PairError μ u V Z t P δ := by
  intro v hv g A hA
  have hh := relative_pair hrel hK hD hR hr hr' he he' hl hdU hdV hdZ
    (centered_unit hu) hv hs (centered_spread h ha) g ha (by positivity)
    ((hA.scale (by norm_num : (0:ℝ) ≤ 4)).mono hp) hd hsmall
  have eq (x : X) : (4:ℝ) • prodVec (centered μ u x) (v x) =
      prodVec (u x - mean μ u) (v x) := by
    funext i
    simp only [prodVec, centered, Pi.smul_apply, smul_eq_mul]
    ring
  simpa only [smul_mulVec, ← Matrix.mulVec_smul, eq] using hh

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Stack
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

variable {I V X Z : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Z]
  {H U : I → Type} [∀ i, Fintype (H i)] [∀ i, Fintype (U i)] {D R L N : ℝ}

def pick (H : I → Type) (i : I) : Matrix (H i) (Σ j, H j) ℝ :=
  (push (Sigma.mk i))ᵀ

lemma pick_op (H : I → Type) [∀ i, Fintype (H i)] (i : I) : Op (pick H i) 1 :=
  (Op.push sigma_mk_injective).transpose

lemma pick_apply (i : I) (v : (Σ j, H j) → ℝ) (a : H i) :
    (pick H i *ᵥ v) a = v ⟨i,a⟩ :=
  push_tr_apply _ _ _

def joinVec (r : I → ℝ) (v : ∀ i, H i → ℝ) (z : Σ i, H i) : ℝ :=
  r z.1 * v z.1 z.2

lemma pick_join (i : I) (r : I → ℝ) (v : ∀ i, H i → ℝ) :
    pick H i *ᵥ joinVec r v = r i • v i := funext fun _ => pick_apply _ _ _

lemma pick_join_scaled (i : I) (v : ∀ i, H i → ℝ) (hn : 0 < N) :
    (N • pick H i) *ᵥ joinVec (fun _ => N⁻¹) v = v i := by
  rw [smul_mulVec, pick_join, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

lemma joinVec_norm (r : I → ℝ) (v : ∀ i, H i → ℝ) :
    vnorm (joinVec r v)^2 = ∑ i, (r i)^2 * vnorm (v i)^2 := by
  simp only [vnorm_sq, dot_sq, Fintype.sum_sigma, joinVec, mul_pow, Finset.mul_sum]

lemma joinVec_bound {r : I → ℝ} {v : ∀ i, H i → ℝ} (hr : ∑ i, (r i)^2 ≤ 1)
    (h : ∀ i, vnorm (v i) ≤ R) (hR : 0 ≤ R) :
    vnorm (joinVec r v) ≤ R := by
  rw [vnorm_iff hR, ← vnorm_sq, joinVec_norm]
  calc
    _ ≤ ∑ i, (r i)^2 * R^2 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (vnorm_nn _) (h i) _) (sq_nonneg _)
    _ ≤ R^2 := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left (sq_nonneg _) hr

lemma joinVec_unit {v : ∀ i, H i → ℝ} (hN : 1 ≤ N) (hn : (Fintype.card I : ℝ) ≤ N)
    (h : ∀ i, vnorm (v i) ≤ 1) : vnorm (joinVec (fun _ => N⁻¹) v) ≤ 1 := by
  refine joinVec_bound ?_ h zero_le_one
  rw [sum_const, card_univ, nsmul_eq_mul, inv_pow, ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (hn.trans (le_self_pow₀ hN (by decide)))

lemma pick_sum_sq (H : I → Type) [∀ i, Fintype (H i)] [DecidableEq V]
    (v : V × (Σ i, H i) → ℝ) :
    ∑ i, vnorm (((1 : Mat V) ⊗ₖ pick H i) *ᵥ v)^2 = vnorm v^2 := by
  have hv (i : I) (z : V) (a : H i) :
      (((1 : Mat V) ⊗ₖ pick H i) *ᵥ v) (z,a) = v (z,⟨i,a⟩) := by
    simp only [mulVec_apply, dotProduct, Matrix.row_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [sum_eq_single z]
    · simp only [ite_true]
      exact pick_apply (H := H) i (fun j => v (z,j)) a
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp only [vnorm_sq, dot_sq, Fintype.sum_prod_type, Fintype.sum_sigma, hv]
  exact sum_comm

variable {r : I → ℝ}

lemma weighted_sum_op {A : ∀ i, Matrix Z (V × H i) ℝ} [DecidableEq V]
    (hr : ∑ i, (r i)^2 ≤ 1) (hR : 0 ≤ R) (ha : ∀ i, Op (A i) R) :
    Op (∑ i, r i • (A i * ((1 : Mat V) ⊗ₖ pick H i))) R := by
  refine ⟨hR, fun v => ?_⟩
  rw [sum_mulVec]
  let w := fun i => vnorm (((1 : Mat V) ⊗ₖ pick H i) *ᵥ v)
  calc
    _ ≤ ∑ i, vnorm ((r i • (A i * ((1 : Mat V) ⊗ₖ pick H i))) *ᵥ v) := vnorm_sum _ _
    _ ≤ ∑ i, R * (|r i| * w i) := by
      refine sum_le_sum fun i _ => ?_
      rw [smul_mulVec, vnorm_scale, ← mulVec_mulVec, mul_left_comm R]
      exact mul_le_mul_of_nonneg_left ((ha i).apply _) (abs_nonneg _)
    _ ≤ R * vnorm v := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hR
      refine (le_abs_self _).trans ((dot_bound (fun i => |r i|) w).trans ?_)
      have ht : vnorm w = vnorm v := by
        apply (sq_eq_sq₀ (vnorm_nn _) (vnorm_nn _)).mp
        rw [vnorm_sq, dot_sq]
        exact pick_sum_sq H v
      rw [ht]
      refine mul_le_of_le_one_left (vnorm_nn _) ?_
      simpa only [vnorm_iff zero_le_one, dot_sq, sq_abs, one_pow] using hr

variable {p : ℕ} {S : ℝ}

def joinCoeff (r : I → ℝ) (A : ∀ i, Coeff p V (H i) Z) :
    Coeff p V (Σ i, H i) Z :=
  ∑ i, r i • (A i * ((1 : Mat (Word V p)) ⊗ₖ pick H i))

omit [Fintype Z] in
lemma atPower_join (r : I → ℝ) (A : ∀ i, Coeff p V (H i) Z) (v : V → ℝ) :
    atPower (joinCoeff r A) v = ∑ i, r i • (atPower (A i) v * pick H i) := by
  simp only [joinCoeff, atPower_sum, atPower_coef_smul, atPower_input]

omit [Fintype Z] in
lemma jet_at_join (r : I → ℝ) (A : ∀ i, Coeff p V (H i) Z) (u v : V → ℝ) (k : ℕ) (hk : k ≤ p) :
    atPower (jet (joinCoeff r A) u k) v =
      atPower (joinCoeff r (fun i => jet (A i) u k)) v := by
  refine jet_unique (g := fun k => atPower (joinCoeff r (fun i => jet (A i) u k)) v) ?_ hk
  intro t
  rw [atPower_join]
  simp only [atPower_join, atPower_line, Matrix.sum_mul, Matrix.smul_mul, Finset.smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => smul_comm _ _ _

lemma join_caps {A : ∀ i, Coeff p V (H i) Z} {u : V → ℝ}
    (hr : ∑ i, (r i)^2 ≤ 1) (hR : 0 ≤ R) (hs : 0 ≤ S)
    (ha : ∀ i, Caps (A i) u R S) : Caps (joinCoeff r A) u R S := by
  intro k hk
  have h : Op (joinCoeff r (fun i => jet (A i) u k)) (R*S^k) :=
    weighted_sum_op hr (by positivity) (fun i => ha i k hk)
  exact jet_bound (h.rep.congr fun v => (jet_at_join r A u v k hk).symm)

def rootWeights (w : I → ℝ) (L : ℝ) (i : I) := √(w i / L)

omit [Fintype I] in
lemma rootWeights_sq {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hl : 0 < L) (i : I) :
    rootWeights w L i ^ 2 = w i / L :=
  Real.sq_sqrt (div_nonneg (hw _) hl.le)

lemma rootWeights_sum {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hl : 0 < L) (h : ∑ i, w i ≤ L) :
    ∑ i, rootWeights w L i ^ 2 ≤ 1 := by
  simp only [rootWeights_sq hw hl, ← Finset.sum_div]
  exact (div_le_one hl).mpr h

def combine (A : ∀ i, Coeff p (U i) (H i) Z) (w : I → ℝ) (L N : ℝ) :
    Coeff p (Σ i, U i) (Σ i, H i) Z :=
  L • joinCoeff (rootWeights w L) (fun i => pre (A i) (N • pick U i))

lemma combine_caps {A : ∀ i, Coeff p (U i) (H i) Z} {v : ∀ i, U i → ℝ} {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hl : 0 < L) (h : ∑ i, w i ≤ L) (hn : 0 < N)
    (hR : 0 ≤ R) (hs : 0 ≤ S) (ha : ∀ i, Caps (A i) (v i) R S) :
    Caps (combine A w L N) (joinVec (fun _ => N⁻¹) v) (L*R) (S*N) := by
  apply Caps.scale _ hl.le
  refine join_caps (rootWeights_sum hw hl h) hR (mul_nonneg hs hn.le) ?_
  intro i
  apply Caps.pre
  · rw [pick_join_scaled _ _ hn]
    exact ha i
  · simpa only [mul_one] using (pick_op U i).scale hn.le

omit [Fintype Z] in
lemma combine_value {w : I → ℝ} (A : ∀ i, Coeff p (U i) (H i) Z)
    (v : ∀ i, U i → ℝ) (g : ∀ i, H i → ℝ) (hw : ∀ i, 0 ≤ w i) (hl : 0 < L) (hn : 0 < N) :
    atPower (combine A w L N) (joinVec (fun _ => N⁻¹) v) *ᵥ joinVec (rootWeights w L) g =
      ∑ i, w i • (atPower (A i) (v i) *ᵥ g i) := by
  rw [combine, atPower_coef_smul, atPower_join, smul_mulVec, sum_mulVec, Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, ← mulVec_mulVec, pick_join, Matrix.mulVec_smul, atPower_pre,
    pick_join_scaled _ _ hn, smul_smul (rootWeights _ _ _), ← sq, rootWeights_sq hw hl,
    smul_smul, mul_div_cancel₀ _ hl.ne']

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Expression
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

variable {X Z V U H : Type} [Fintype X] [Fintype Z] [Fintype V] [Fintype U] [Fintype H]
  {μ ν : Law X} {p q : ℕ} {f g : X → Z → ℝ}
  {d e d' e' P S P' S' c R N L : ℝ}

def Expressed (μ : Law X) (p : ℕ) (f : X → Z → ℝ) (d e P S : ℝ) : Prop :=
  ∃ (U H : Type) (_ : Fintype U) (_ : Fintype H)
    (A : Coeff p U H Z) (u : X → U → ℝ) (h : X → H → ℝ),
    (Fintype.card U : ℝ) ≤ d ∧ (Fintype.card H : ℝ) ≤ e ∧
    Bdd μ u 1 ∧ Bdd μ h 1 ∧
    ∀ x, 0 < μ x → Caps A (u x) P S ∧ f x = atPower A (u x) *ᵥ h x

namespace Expressed

lemma congr (h : Expressed μ p f d e P S) (he : ∀ x, 0 < μ x → g x = f x) :
    Expressed μ p g d e P S := by
  obtain ⟨U,H,_,_,A,u,v,hd,hH,hu,hv,h⟩ := h
  exact ⟨U,H,_,_,A,u,v,hd,hH,hu,hv,
    fun x hx => ⟨(h x hx).1,(he x hx).trans (h x hx).2⟩⟩

lemma shift (h : Expressed μ p f d e P S) (hc : Shift μ ν c) :
    Expressed ν p f d e P S := by
  obtain ⟨U,H,_,_,A,u,v,hd,hH,hu,hv,h⟩ := h
  exact ⟨U,H,_,_,A,u,v,hd,hH,hu.shift hc,hv.shift hc,fun x hx => h x (hc.support hx)⟩

lemma mono (h : Expressed μ p f d e P S) (hd : d ≤ d') (he : e ≤ e')
    (hP : P ≤ P') (hs : 0 ≤ S) (hS : S ≤ S') :
    Expressed μ p f d' e' P' S' := by
  obtain ⟨U,H,_,_,A,u,v,hU,hH,hu,hv,h⟩ := h
  exact ⟨U,H,_,_,A,u,v,hU.trans hd,hH.trans he,hu,hv,
    fun x hx => ⟨(h x hx).1.mono hP hs hS,(h x hx).2⟩⟩

lemma bdd (h : Expressed μ p f d e P S) : Bdd μ f P := by
  obtain ⟨U,H,_,_,A,u,v,_,_,_,hv,h⟩ := h
  intro x hx
  rw [(h x hx).2]
  simpa only [mul_one] using (h x hx).1.value.eval (hv x hx)

lemma output (h : Expressed μ p f d e P S) {B : Matrix V Z ℝ} (hb : Op B R) :
    Expressed μ p (fun x => B *ᵥ f x) d e (R*P) S := by
  obtain ⟨U,H,_,_,A,u,v,hU,hH,hu,hv,h⟩ := h
  refine ⟨U,H,_,_,B*A,u,v,hU,hH,hu,hv,fun x hx => ⟨(h x hx).1.output hb,?_⟩⟩
  change B *ᵥ f x = _
  rw [(h x hx).2, atPower_output, mulVec_mulVec]

lemma contract (h : Expressed μ p f d e P S) {B : Matrix V Z ℝ} (hb : Small B) :
    Expressed μ p (fun x => B *ᵥ f x) d e P S := by
  simpa only [one_mul] using h.output (Op.of_small hb)

lemma smul (h : Expressed μ p f d e P S) (r : ℝ) :
    Expressed μ p (r • f) d e (|r| * P) S := by
  obtain ⟨U,H,_,_,A,u,v,hU,hH,hu,hv,h⟩ := h
  refine ⟨U,H,_,_,r • A,u,v,hU,hH,hu,hv,fun x hx => ⟨(h x hx).1.smul r,?_⟩⟩
  rw [Pi.smul_apply, (h x hx).2, atPower_coef_smul, smul_mulVec]

lemma zero (μ : Law X) (p : ℕ) (Z : Type) [Fintype Z] (hd : 0 ≤ d) (he : 0 ≤ e)
    (hp : 0 ≤ P) (hs : 0 ≤ S) :
    Expressed μ p (0 : X → Z → ℝ) d e P S := by
  refine ⟨Empty,Empty,inferInstance,inferInstance,0,0,0,by simpa using hd,by simpa using he,?_,?_,?_⟩
  · intro x _
    simp
  · intro x _
    simp
  · intro x _
    refine ⟨fun i hi => ?_,by simp⟩
    rw [jet_eq _ _ hi]
    simp only [atPower, pop, canonical, slice, Matrix.zero_mul, smul_zero]
    exact (Op.zero _ _).mono (by positivity)

lemma linear {A : Matrix Z H ℝ} {v : X → H → ℝ} (ha : Op A P) (hv : Bdd μ v 1)
    (hd : 1 ≤ d) (he : (Fintype.card H:ℝ) ≤ e) (S : ℝ) :
    Expressed μ 0 (fun x => A *ᵥ v x) d e P S := by
  obtain ⟨B,_,hb⟩ := ha.rep_const Unit
  refine ⟨Unit,H,_,_,B,0,v,by simpa using hd,he,fun _ _ => by simp,hv,fun x _ =>
    ⟨?_,by rw [hb]⟩⟩
  intro i hi
  obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
  simp only [pow_zero, mul_one, op_jet_zero_iff, hb]
  exact ha

lemma constant (μ : Law X) {z : Z → ℝ} (hz : vnorm z ≤ P) (hd : 1 ≤ d) (he : 1 ≤ e)
    (S : ℝ) : Expressed μ 0 (fun _ => z) d e P S := by
  let v : Unit → ℝ := fun _ => 1
  have hv : vnorm v ≤ 1 := by simp [v,vnorm,dotProduct]
  have ha := Op.outer hz hv
  rw [mul_one] at ha
  apply (linear (μ := μ) (v := fun _ => v) ha (fun _ _ => hv) hd (by simpa using he) S).congr
  intro x _
  simp [outer_apply,v,dotProduct]

end Expressed

lemma sum_dim {I : Type} [Fintype I] {V : I → Type} [∀ i, Fintype (V i)]
    (hd : 0 ≤ d) (hn : (Fintype.card I:ℝ) ≤ N) (h : ∀ i, (Fintype.card (V i):ℝ) ≤ d) :
    (Fintype.card (Σ i, V i) : ℝ) ≤ N*d := by
  rw [Fintype.card_sigma, Nat.cast_sum]
  refine (sum_le_sum (s := univ) (fun i _ => h i)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hn hd

lemma Expressed.weighted {I : Type} [Fintype I] {f : I → X → Z → ℝ} {w : I → ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hp : 0 ≤ P) (hs : 0 ≤ S) (hl : 0 < L) (hN : 1 ≤ N)
    (hn : (Fintype.card I:ℝ) ≤ N) (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i ≤ L)
    (hf : ∀ i, Expressed μ p (f i) d e P S) :
    Expressed μ p (fun x => ∑ i, w i • f i x) (N*d) (N*e) (L*P) (S*N) := by
  unfold Expressed at hf
  choose U H hU hH A u g ht using hf
  let v := fun x => joinVec (fun _ => N⁻¹) (fun i => u i x)
  let l := fun x => joinVec (rootWeights w L) (fun i => g i x)
  refine ⟨Σ i, U i,Σ i, H i,inferInstance,inferInstance,combine A w L N,v,l,
    sum_dim hd hn (fun i => (ht i).1), sum_dim he hn (fun i => (ht i).2.1), ?_, ?_, ?_⟩
  · exact fun x hx => joinVec_unit hN hn (fun i => (ht i).2.2.1 x hx)
  · exact fun x hx => joinVec_bound (rootWeights_sum hw hl h)
      (fun i => (ht i).2.2.2.1 x hx) zero_le_one
  · intro x hx
    have hN' := zero_lt_one.trans_le hN
    refine ⟨combine_caps hw hl h hN' hp hs (fun i => ((ht i).2.2.2.2 x hx).1), ?_⟩
    unfold v l
    rw [combine_value _ _ _ hw hl hN']
    exact sum_congr rfl fun i _ => congrArg (w i • ·) ((ht i).2.2.2.2 x hx).2

lemma Expressed.add (hf : Expressed μ p f d e P S) (hg : Expressed μ p g d e P S)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hp : 0 ≤ P) (hs : 0 ≤ S) :
    Expressed μ p (f+g) (2*d) (2*e) (2*P) (S*2) := by
  let a : Bool → X → Z → ℝ := fun b => if b then g else f
  have ha : ∀ b, Expressed μ p (a b) d e P S := by
    intro b
    cases b
    · exact hf
    · exact hg
  have hh := Expressed.weighted (w := fun _ : Bool => 1) hd he hp hs
    (by norm_num : (0:ℝ)<2) (by norm_num : (1:ℝ)≤2)
    (by simp) (by simp) (by norm_num) ha
  exact hh.congr fun x _ => by simp [a, add_comm]

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Inflate
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

variable {X Z V U H : Type} [Fintype X] [Fintype Z] [Fintype V] [Fintype U] [Fintype H]
  {μ : Law X} {p q : ℕ} {f : X → Z → ℝ} {d e P S M : ℝ}

lemma Op.caps {A : Coeff p U H Z} (ha : Op A P) {u : U → ℝ} (hu : vnorm u ≤ 1)
    (hs : 1 ≤ S) : Caps A u (2^p * P) S := by
  intro i hi
  apply (ha.jet _ hi).mono
  have ht : vnorm u^(p-i) ≤ S^i :=
    (pow_le_one₀ (vnorm_nn _) hu).trans (one_le_pow₀ hs)
  rw [mul_assoc]
  exact mul_le_mul (choose_bound _ _) (mul_le_mul_of_nonneg_left ht ha.nn)
    (mul_nonneg ha.nn (pow_nonneg (vnorm_nn _) _)) (by positivity)

def padFactor (q : ℕ) := ((q:ℝ)+1)^2 * 4^q

lemma padFactor_one (q : ℕ) : 1 ≤ padFactor q :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp : (1:ℝ)≤q+1)) (one_le_pow₀ (by norm_num))

lemma Expressed.pad (h : Expressed μ p f d e P S) (hs : 1 ≤ S) (hq : p ≤ q) :
    Expressed μ q f (d+1) e (padFactor q * P) (S*2) := by
  obtain ⟨U,H,_,_,A,u,g,hU,hH,hu,hg,ha⟩ := h
  obtain ⟨B,hb,he⟩ := Rep.scalar (scalarCoord_norm U) (q-p) H
  let C := compose (pre A (tailCoord U)) B (Nat.add_sub_of_le hq)
  refine ⟨Option U,H,inferInstance,inferInstance,C,fun x => padVec (u x),g,?_,hH,
    fun x hx => padVec_unit (hu x hx),hg,?_⟩
  · simpa using add_le_add_left hU 1
  intro x hx
  have ht : Caps A (tailCoord U *ᵥ padVec (u x)) P S := by
    rw [tailCoord_apply]
    exact (ha x hx).1
  have hl := ht.pre (tailCoord_op U)
  have hr := hb.caps (padVec_unit (hu x hx)) (show 1 ≤ S*2 by linarith only [hs])
  refine ⟨(hl.mul hr (by positivity) (Nat.add_sub_of_le hq)).mono ?_ (by positivity) le_rfl, ?_⟩
  · rw [padFactor, ← mul_pow, show (2:ℝ)*2 = 4 by norm_num,
      mul_comm P, ← mul_assoc, sq]
    have ht' := ht.nn
    have h' := Nat.sub_le q p
    gcongr
    norm_num
  · unfold C
    simp only [atPower_compose, atPower_pre, tailCoord_apply, he, scalarCoord_apply,
      one_pow, one_smul, Matrix.mul_one]
    exact (ha x hx).2

def together (u : U → ℝ) (v : V → ℝ) : U ⊕ V → ℝ :=
  Sum.elim (fun i => u i / 2) (fun j => v j / 2)

def leftProj (U V : Type) : Matrix U (U ⊕ V) ℝ := (2:ℝ) • (push Sum.inl)ᵀ

def rightProj (U V : Type) : Matrix V (U ⊕ V) ℝ := (2:ℝ) • (push Sum.inr)ᵀ

lemma leftProj_op (U V : Type) [Fintype U] [Fintype V] : Op (leftProj U V) 2 := by
  unfold leftProj
  simpa only [mul_one] using (Op.push (f := (Sum.inl : U → U ⊕ V))
    Sum.inl_injective).transpose.scale (show (0:ℝ) ≤ 2 by norm_num)

lemma rightProj_op (U V : Type) [Fintype U] [Fintype V] : Op (rightProj U V) 2 := by
  unfold rightProj
  simpa only [mul_one] using (Op.push (f := (Sum.inr : V → U ⊕ V))
    Sum.inr_injective).transpose.scale (show (0:ℝ) ≤ 2 by norm_num)

lemma leftProj_apply (u : U → ℝ) (v : V → ℝ) :
    leftProj U V *ᵥ together u v = u := by
  funext i
  simp [leftProj, together, smul_mulVec, push_tr_apply]
  ring

lemma rightProj_apply (u : U → ℝ) (v : V → ℝ) :
    rightProj U V *ᵥ together u v = v := by
  funext i
  simp [rightProj, together, smul_mulVec, push_tr_apply]
  ring

lemma together_sq (u : U → ℝ) (v : V → ℝ) :
    vnorm (together u v)^2 = vnorm u^2/4 + vnorm v^2/4 := by
  simp only [vnorm_sq, dot_sq, Fintype.sum_sum_type, together, Sum.elim_inl, Sum.elim_inr,
    div_pow, Finset.sum_div]
  norm_num

lemma together_unit {u : U → ℝ} {v : V → ℝ} (hu : vnorm u ≤ 1) (hv : vnorm v ≤ 1) :
    vnorm (together u v) ≤ 1 := by
  rw [vnorm_iff zero_le_one, ← vnorm_sq, together_sq]
  linarith only [pow_le_one₀ (vnorm_nn _) hu (n := 2),pow_le_one₀ (vnorm_nn _) hv (n := 2)]

lemma Expressed.compose {A : Coeff p U H Z} {u : X → U → ℝ} {f : X → H → ℝ} {P' : ℝ}
    (h : Expressed μ q f d e P' S)
    (hu : Bdd μ u 1) (ha : ∀ x, 0 < μ x → Caps A (u x) P S)
    (hv : ∀ x, 0 < μ x → Op (atPower A (u x)) M)
    (hp : 1 ≤ P) (hs : 0 ≤ S) (hm : 1 ≤ M) :
    Expressed μ (p+q) (fun x => atPower A (u x) *ᵥ f x)
      ((Fintype.card U:ℝ)+d) e ((p+1:ℝ)*(q+1)*(M*P')) (P*S*2) := by
  obtain ⟨V,J,_,_,B,v,g,hV,hJ,hv',hg,hb⟩ := h
  let C := ScaleModel.compose (pre A (leftProj U V)) (pre B (rightProj U V)) rfl
  refine ⟨U ⊕ V,J,inferInstance,inferInstance,C,fun x => together (u x) (v x),g,?_,hJ,
    fun x hx => together_unit (hu x hx) (hv' x hx),hg,?_⟩
  · simpa only [Fintype.card_sum,Nat.cast_add,add_le_add_iff_right] using
      (add_le_add_right hV (Fintype.card U:ℝ))
  intro x hx
  have ht : Caps A (leftProj U V *ᵥ together (u x) (v x)) M (P*S) := by
    rw [leftProj_apply]
    exact (ha x hx).upgrade hp hs hm (hv x hx)
  have ht' : Caps B (rightProj U V *ᵥ together (u x) (v x)) P' (P*S) := by
    rw [rightProj_apply]
    exact (hb x hx).1.mono le_rfl hs (le_mul_of_one_le_left hs hp)
  refine ⟨(ht.pre (leftProj_op U V)).mul (ht'.pre (rightProj_op U V)) (by positivity) rfl, ?_⟩
  change atPower A (u x) *ᵥ f x = _
  unfold C
  rw [atPower_compose, atPower_pre, atPower_pre, leftProj_apply, rightProj_apply,
    (hb x hx).2, mulVec_mulVec]

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Compression
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleCuts

variable {p q m : ℕ} {K C D r s P S S' ε δ d z b : ℝ} {L J : ℕ}

def Compress (p q : ℕ) (d z P S S' ε c : ℝ) : Prop :=
  ∀ {X Z : Type} [Fintype X] [Fintype Z] {μ : Law X} {f : X → Z → ℝ} {e : ℝ},
    (Fintype.card Z:ℝ) ≤ z → Expressed μ p f d e P S →
      ∃ (ν : Law X) (g : X → Z → ℝ), Shift μ ν c ∧ Bdd ν (f-g) ε ∧
        Expressed ν q g (d+1) e (truncationFactor q*P) S'

lemma word_card_le {U : Type} [Fintype U] {i : ℕ} (hd : 1 ≤ d)
    (hU : (Fintype.card U:ℝ) ≤ d) (hi : i ≤ p) :
    (Fintype.card (Word U i):ℝ) ≤ d^p := by
  simp only [Word, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact (pow_le_pow_left₀ (by positivity) hU i).trans (pow_le_pow_right₀ hd hi)

theorem compression (hreg : Regularization J) (hmul : Multi C L)
    (hK : 2 ≤ K) (hD : 1 ≤ D) (hr : 0 < r) (hrs : r < s) (hs : s ≤ 1)
    (hg : 192/r ≤ log K)
    (hl : (2+log 3+log (2*D)+1/(s-r))^J ≤ log K)
    (hlarge : (2+D+p+1/r+log (2/δ))^L ≤ log K)
    (hd : 1 ≤ d) (hd' : d+1 ≤ K^D) (hdp : d^p ≤ K^D)
    (hq : q ≤ p) (hm : m ≤ q) (hP : 1 ≤ P) (hS : 1 ≤ S) (hSS : S ≤ S')
    (hS' : ∀ j, q < j+m → S^q ≤ S'^j)
    (he : 0 < ε) (he' : (p+1:ℝ)*ε ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hb : (multiplier C D r)^2 * (4*K^(-r/6))^2 ≤ b) (hb' : b ≤ 1)
    (h1 : 2^p * (P*S^p*(p*(4*K^(-r/6)))) ≤ 1)
    (h2 : (p+1:ℝ)^2 * ((4*(2*b^m*z + 2*δ^2)*(8^p*(2*P*S^p))^2)/ε^2) ≤ 1/2) :
    Compress p q d z P S (4*S') ((p+1:ℝ)*ε) (K^s+log 2) := by
  intro X Z _ _ μ f e hZ hf
  obtain ⟨U,H,_,_,A,u,v,hU,hH,hu,hv,hA⟩ := hf
  obtain ⟨ρ,hρ,hc,ht⟩ := regularize_centered hreg hK hD hr hrs hs hg hl
    ((add_le_add_left hU _).trans hd') hu
  have hbase := power_dom_of_multi (m := m) hmul hK hD hr (hrs.le.trans hs) hδ hδ' hlarge
    (fun _ hi => (word_card_le hd hU hi).trans hdp) (hu.shift hρ) hc (sq_nonneg _) ht hb hb'
  have hb0 := (mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans hb
  have h2' : (p+1:ℝ)^2 *
      ((4*(2*b^m*Fintype.card Z + 2*δ^2)*(8^p*(2*P*S^p))^2)/ε^2) ≤ 1/2 := by
    apply le_trans _ h2
    gcongr
  obtain ⟨ν,B,hν,hB⟩ := compress_dom (A := A) (hu.shift hρ)
    (fun x hx => (hA x (hρ.support hx)).1) ht (by positivity) hbase
    (by positivity) (by positivity) hq hm hP hS hSS hS' he he' h1 h2'
  have hshift := hρ.trans hν
  refine ⟨ν,fun x => atPower B (padVec (u x)) *ᵥ v x,hshift,?_,
    Option U,H,inferInstance,inferInstance,B,fun x => padVec (u x),v,?_,hH,
    fun x hx => padVec_unit (hu x (hshift.support hx)),hv.shift hshift,fun x hx =>
      ⟨(hB x hx).1,rfl⟩⟩
  · intro x hx
    have hh := (hB x hx).2.eval (hv x (hshift.support hx))
    rw [sub_mulVec, mul_one] at hh
    rw [Pi.sub_apply, (hA x (hshift.support hx)).2]
    exact hh
  · simpa using add_le_add_left hU 1

end LogRank.ScaleModel
end

-- LogRank.ScaleTransfer.Empirical
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H : Type} [Fintype H] {L : ℕ} {D : Set (H → ℂ)} {M : ℝ}

def avg (a : Fin L → H → ℂ) : H → ℂ :=
  (((L:ℝ)⁻¹:ℝ):ℂ) • ∑ i, a i

def thick (L : ℕ) (D : Set (H → ℂ)) : Set (H → ℂ) :=
  {y | ∃ a : Fin L → H → ℂ, (∀ i, a i ∈ D) ∧ cnorm (y-avg a) ≤ 1/8}

omit [Fintype H] in
lemma avg_const (hL : 0 < (L:ℝ)) (d : H → ℂ) :
    avg (fun _ : Fin L => d) = d := by
  rw [avg,sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  simp only [Complex.ofReal_inv,Complex.ofReal_natCast,inv_mul_cancel₀ (show (L:ℂ) ≠ 0 by
    exact_mod_cast hL.ne'),one_smul]

lemma thick_self (hL : 0 < (L:ℝ)) {d : H → ℂ} (hd : d ∈ D) : d ∈ thick L D := by
  refine ⟨fun _ => d,fun _ => hd,?_⟩
  rw [avg_const hL,sub_self,cnorm_zero]
  norm_num

lemma compact_thick (L : ℕ) (hD : IsCompact D) : IsCompact (thick L D) := by
  let A := {a : Fin L → H → ℂ | ∀ i, a i ∈ D}
  let B := {v : H → ℂ | cnorm v ≤ 1/8}
  have hA : IsCompact A := isCompact_pi_infinite (fun _ => hD)
  have hB : IsCompact B := compact_cball _ (by norm_num)
  have eq : thick L D = (fun p => avg p.1 + p.2) '' (A ×ˢ B) := by
    ext y
    constructor
    · rintro ⟨a,ha,hy⟩
      exact ⟨(a,y-avg a),⟨ha,hy⟩,add_sub_cancel _ _⟩
    rintro ⟨⟨a,v⟩,⟨ha,hv⟩,rfl⟩
    exact ⟨a,ha,by simpa only [add_sub_cancel_left] using (show cnorm v ≤ 1/8 from hv)⟩
  rw [eq]
  exact (hA.prod hB).image (by unfold avg; fun_prop)

lemma avg_bound (hL : 0 < (L:ℝ)) {a : Fin L → H → ℂ} (ha : ∀ i, cnorm (a i) ≤ M) :
    cnorm (avg a) ≤ M := by
  rw [avg,cnorm_real_smul,abs_of_pos (inv_pos.mpr hL)]
  calc
    _ ≤ (L:ℝ)⁻¹ * ∑ _ : Fin L, M := mul_le_mul_of_nonneg_left
      ((cnorm_sum _ _).trans (sum_le_sum fun i _ => ha i)) (by positivity)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ hL.ne']

lemma thick_bound (hL : 0 < (L:ℝ)) (hD : ∀ d ∈ D, cnorm d ≤ M-1)
    {y : H → ℂ} (hy : y ∈ thick L D) : cnorm y ≤ M := by
  obtain ⟨a,ha,h⟩ := hy
  have hu := avg_bound hL (a := a) fun i => hD _ (ha i)
  have hz := cnorm_add (y-avg a) (avg a)
  rw [sub_add_cancel] at hz
  linarith

omit [Fintype H] in
lemma avg_replace (a : Fin L → H → ℂ) (i : Fin L) (d : H → ℂ) :
    avg (Function.update a i d) = avg a + (((L:ℝ)⁻¹:ℝ):ℂ) • (d - a i) := by
  have he := sum_update_of_mem (mem_univ i) a (a i)
  rw [Function.update_eq_self] at he
  rw [avg,avg,sum_update_of_mem (mem_univ i),he,← smul_add]
  congr 1
  abel

lemma re_avg (x : H → ℂ) (a : Fin L → H → ℂ) :
    (x ⬝ᵥ avg a).re = (L:ℝ)⁻¹ * ∑ i, (x ⬝ᵥ a i).re := by
  rw [avg,dotProduct_smul,dotProduct_sum,smul_eq_mul,Complex.re_ofReal_mul,Complex.re_sum]

lemma upper_avg (hL : 0 < (L:ℝ)) {a : Fin L → H → ℂ} {x : H → ℂ} {b : ℝ}
    (ha : ∀ i, (x ⬝ᵥ a i).re ≤ b) : (x ⬝ᵥ avg a).re ≤ b := by
  rw [re_avg]
  calc
    _ ≤ (L:ℝ)⁻¹ * ∑ _ : Fin L, b := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ha i)
      (by positivity)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ hL.ne']

lemma lower_avg (hL : 0 < (L:ℝ)) {a : Fin L → H → ℂ} {x : H → ℂ} {b : ℝ}
    (ha : ∀ i, b ≤ (x ⬝ᵥ a i).re) : b ≤ (x ⬝ᵥ avg a).re := by
  rw [re_avg]
  calc
    _ = (L:ℝ)⁻¹ * ∑ _ : Fin L, b := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ hL.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ha i) (by positivity)

lemma radial_size {y o x : H → ℂ} (hx : x ⬝ᵥ y = 1)
    (hr : y-o = (((1/8:ℝ)/cnorm x:ℝ):ℂ) • star x) : cnorm (y-o) = 1/8 := by
  have hp : 0 < cnorm x := (cnorm_nn x).lt_of_ne fun h => by
    rw [cnorm_eq_zero.mp h.symm,zero_dotProduct] at hx
    exact zero_ne_one hx
  rw [hr,cnorm_real_smul,cnorm_star,abs_of_pos (by positivity),div_mul_cancel₀ _ hp.ne']

lemma shift_bound (hL : 0 < (L:ℝ)) (hML : 128*M^2 ≤ L)
    {x y o d : H → ℂ} (hu : cnorm x ≤ 1) (hx : x ⬝ᵥ y = 1)
    (hr : y-o = (((1/8:ℝ)/cnorm x:ℝ):ℂ) • star x)
    (hd : cnorm d ≤ 2*M)
    (hfar : 1/8 ≤ cnorm (y - (o + (((L:ℝ)⁻¹:ℝ):ℂ) • d))) :
    (x ⬝ᵥ d).re ≤ 1/4 := by
  have hp : 0 < cnorm x := (cnorm_nn x).lt_of_ne fun h => by
    rw [cnorm_eq_zero.mp h.symm,zero_dotProduct] at hx
    exact zero_ne_one hx
  let Δ := (((L:ℝ)⁻¹:ℝ):ℂ) • d
  have hf : 1/8 ≤ cnorm (Δ - (y-o)) := by
    rw [← cnorm_neg,neg_sub]
    rwa [sub_add_eq_sub_sub] at hfar
  have h2 := pow_le_pow_left₀ (by norm_num) hf 2
  rw [cnorm_sub_sq,radial_size hx hr,hr,star_smul,star_star,
    Complex.star_def,Complex.conj_ofReal,dotProduct_smul,smul_eq_mul,Complex.re_ofReal_mul] at h2
  unfold Δ at h2
  rw [smul_dotProduct,smul_eq_mul,Complex.re_ofReal_mul,dotProduct_comm d,cnorm_real_smul,
    abs_of_pos (inv_pos.mpr hL)] at h2
  have hi : (L:ℝ) * (x ⬝ᵥ d).re ≤ 4 * cnorm x * cnorm d^2 := by
    field_simp at h2
    linarith only [h2]
  rw [← mul_le_mul_iff_right₀ hL]
  have hd' := pow_le_pow_left₀ (cnorm_nn _) hd 2
  have hx' := mul_le_mul_of_nonneg_right hu (sq_nonneg (cnorm d))
  linarith only [hi,hd',hx',hML,sq_nonneg M]

theorem empirical_support (hL : 0 < (L:ℝ)) (hML : 128*M^2 ≤ L)
    (hD : ∀ d ∈ D, cnorm d ≤ M-1) {a : Fin L → H → ℂ} (ha : ∀ i, a i ∈ D)
    {x y : H → ℂ} (hu : cnorm x ≤ 1) (hx : x ⬝ᵥ y = 1)
    (hr : y-avg a = (((1/8:ℝ)/cnorm x:ℝ):ℂ) • star x)
    (hf : ∀ b : Fin L → H → ℂ, (∀ i, b i ∈ D) → 1/8 ≤ cnorm (y - avg b)) :
    (∀ i, 1/2 ≤ (x ⬝ᵥ a i).re) ∧ (∀ d ∈ D, (x ⬝ᵥ d).re ≤ 2) := by
  have h : ∀ d ∈ D, ∀ i, (x ⬝ᵥ d).re - (x ⬝ᵥ a i).re ≤ 1/4 := by
    intro d hd i
    rw [← Complex.sub_re,← dotProduct_sub]
    have hrep := hf (Function.update a i d) (by
      intro j
      by_cases h : j = i
      · simp [h,hd]
      simp [Function.update_of_ne h,ha])
    rw [avg_replace] at hrep
    exact shift_bound hL hML hu hx hr
      ((cnorm_sub _ _).trans (by linarith only [hD _ hd,hD _ (ha i)])) hrep
  have hc := (Complex.abs_re_le_norm _).trans (cs x (y-avg a))
  rw [radial_size hx hr,dotProduct_sub,hx,Complex.sub_re,Complex.one_re,abs_le] at hc
  constructor
  · intro i
    have hb := upper_avg hL (x := x) (a := a) (b := (x ⬝ᵥ a i).re + 1/4)
      (fun j => by linarith only [h _ (ha j) i])
    linarith only [hc.2,hb,hu]
  intro d hd
  have hb := lower_avg hL (x := x) (a := a) (b := (x ⬝ᵥ d).re - 1/4)
    (fun i => by linarith only [h _ hd i])
  linarith only [hc.1,hb,hu]

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Series
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Filter Topology

def Expansion (f : ℝ → ℂ) (a b c : ℂ) : Prop :=
  ∃ g : ℝ → ℂ, Continuous g ∧ ∀ t : ℝ, f t = a + t * (b + t * (c + t * g t))

namespace Expansion
variable {f g : ℝ → ℂ} {a b c d e k : ℂ}

lemma constant (a : ℂ) : Expansion (fun _ => a) a 0 0 :=
  ⟨fun _ => 0, continuous_const, fun _ => by simp⟩

lemma quadratic (a b c : ℂ) :
    Expansion (fun t : ℝ => a + t * b + (t:ℂ)^2 * c) a b c :=
  ⟨fun _ => 0, continuous_const, fun _ => by ring⟩

lemma add (h : Expansion f a b c) (l : Expansion g d e k) :
    Expansion (fun t => f t + g t) (a+d) (b+e) (c+k) := by
  obtain ⟨p,hp,hf⟩ := h
  obtain ⟨q,hq,hg⟩ := l
  exact ⟨_,hp.add hq,fun t => by simp only [hf,hg,Pi.add_apply]; ring⟩

lemma mul (h : Expansion f a b c) (l : Expansion g d e k) :
    Expansion (fun t => f t * g t) (a*d) (b*d+a*e) (c*d+b*e+a*k) := by
  obtain ⟨p,hp,hf⟩ := h
  obtain ⟨q,hq,hg⟩ := l
  refine ⟨fun t => p t * (d+t*(e+t*(k+t*q t))) + (a+t*(b+t*c))*q t +
    b*k + c*e + t*c*k, by fun_prop, fun t => ?_⟩
  simp only [hf,hg]
  ring

lemma scale (r : ℂ) (h : Expansion f a b c) :
    Expansion (fun t => r * f t) (r*a) (r*b) (r*c) := by
  simpa only [zero_mul,zero_add] using (constant r).mul h

lemma sum {I : Type} (s : Finset I) (f : I → ℝ → ℂ) (a b c : I → ℂ)
    (h : ∀ i, Expansion (f i) (a i) (b i) (c i)) :
    Expansion (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simpa using constant 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

lemma pow (a b c : ℂ) (n : ℕ) :
    Expansion (fun t : ℝ => (a + t * b + (t:ℂ)^2 * c)^(n+2)) (a^(n+2))
      ((n+2:ℂ)*a^(n+1)*b) ((n+2:ℂ)*a^(n+1)*c + ((n+2:ℂ)*(n+1)/2)*a^n*b^2) := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero,zero_add,pow_zero,pow_one,sq] using
      (show Expansion (fun t : ℝ => (a + t * b + (t:ℂ)^2 * c)^2)
        (a^2) (2*a*b) (2*a*c + 2*(1:ℂ)/2*1*b^2) by
        convert (quadratic a b c).mul (quadratic a b c) using 1
        · funext t
          exact sq _
        all_goals ring)
  | succ n ih =>
    convert ih.mul (quadratic a b c) using 1
    · funext t
      exact pow_succ _ _
    all_goals push_cast; ring

lemma real_value (h : Expansion f a b c) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t : ℝ, (f t).re = a.re + t * (b.re + t * (c.re + t*g t)) := by
  obtain ⟨p,hp,hf⟩ := h
  refine ⟨fun t => (p t).re,by fun_prop,fun t => ?_⟩
  simp only [hf, Complex.add_re, Complex.re_ofReal_mul]

lemma first (h : Expansion f a b c)
    (hmax : ∀ᶠ t : ℝ in 𝓝[>] 0, (f t).re ≤ a.re) : b.re ≤ 0 := by
  obtain ⟨p,hp,hf⟩ := h.real_value
  let g := fun t : ℝ => b.re + t * (c.re + t*p t)
  have ht : Tendsto g (𝓝[>] 0) (𝓝 b.re) := by
    have hh : Continuous g := by unfold g; fun_prop
    simpa [g] using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine le_of_tendsto ht ?_
  filter_upwards [hmax,self_mem_nhdsWithin] with t hb hx
  have hu : 0 < t := hx
  rw [hf, add_le_iff_nonpos_right] at hb
  exact nonpos_of_mul_nonpos_right hb hu

lemma second (h : Expansion f a b c) (hb : b.re = 0)
    (hmax : ∀ᶠ t : ℝ in 𝓝[>] 0, (f t).re ≤ a.re) : c.re ≤ 0 := by
  obtain ⟨p,hp,hf⟩ := h.real_value
  let g := fun t : ℝ => c.re + t*p t
  have ht : Tendsto g (𝓝[>] 0) (𝓝 c.re) := by
    have hh : Continuous g := by unfold g; fun_prop
    simpa [g] using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine le_of_tendsto ht ?_
  filter_upwards [hmax,self_mem_nhdsWithin] with t he hx
  have hu : 0 < t := hx
  rw [hf, hb,zero_add,add_le_iff_nonpos_right] at he
  exact nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right he hu) hu

end Expansion
end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Tensor
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype I] [Fintype J]

def pair (x : H → ℂ) (y : G → ℂ) : H × G → ℂ := fun a => x a.1 * y a.2

def pw (n : ℕ) (x : H → ℂ) : (Fin n → H) → ℂ := fun a => ∏ i, x (a i)

def mix (c : I → ℂ) (v : I → H → ℂ) : H → ℂ := ∑ i, c i • v i

def copies (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) := mix c (fun i => pw n (v i))

def partialPower (v : I → H → ℂ) (c : I → ℂ) (n j : ℕ) (y : H → ℂ) :=
  copies v (fun i => c i * (v i ⬝ᵥ y)^j) n

lemma dot_pair (x u : H → ℂ) (y w : G → ℂ) :
    pair x y ⬝ᵥ pair u w = (x ⬝ᵥ u) * (y ⬝ᵥ w) := by
  simp only [dotProduct, pair, Fintype.sum_prod_type, sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype H] [Fintype G] in
lemma star_pair (x : H → ℂ) (y : G → ℂ) :
    star (pair x y) = pair (star x) (star y) := by
  funext a
  simp [pair]

lemma cnorm_pair (x : H → ℂ) (y : G → ℂ) :
    cnorm (pair x y) = cnorm x * cnorm y := by
  refine (sq_eq_sq₀ (cnorm_nn _) (mul_nonneg (cnorm_nn _) (cnorm_nn _))).mp ?_
  rw [cnorm_eq, star_pair,dot_pair,cnorm_mul,cnorm_mul,← Complex.ofReal_mul,
    Complex.ofReal_re,mul_pow]

lemma dot_pw (x u : H → ℂ) (n : ℕ) : pw n x ⬝ᵥ pw n u = (x ⬝ᵥ u)^n := by
  change (∑ a : Fin n → H, (∏ i, x (a i)) * ∏ i, u (a i)) = _
  simp only [← prod_mul_distrib, ← Fintype.prod_sum (fun _ : Fin n => fun i : H => x i * u i),
    prod_const,card_univ,Fintype.card_fin]
  rfl

omit [Fintype H] in
lemma star_pw (n : ℕ) (x : H → ℂ) : star (pw n x) = pw n (star x) := by
  funext a
  simp only [pw,Pi.star_apply,Complex.star_def,map_prod]

lemma cnorm_pw (x : H → ℂ) (n : ℕ) : cnorm (pw n x) = cnorm x ^ n := by
  refine (sq_eq_sq₀ (cnorm_nn _) (pow_nonneg (cnorm_nn _) _)).mp ?_
  rw [cnorm_eq,star_pw,dot_pw,cnorm_mul,← Complex.ofReal_pow,Complex.ofReal_re,pow_right_comm]

lemma mix_dot (c : I → ℂ) (v : I → H → ℂ) (y : H → ℂ) :
    mix c v ⬝ᵥ y = ∑ i, c i * (v i ⬝ᵥ y) := by
  simp only [mix,sum_dotProduct,smul_dotProduct,smul_eq_mul]

lemma dot_mix (x : H → ℂ) (c : I → ℂ) (v : I → H → ℂ) :
    x ⬝ᵥ mix c v = ∑ i, c i * (x ⬝ᵥ v i) := by
  simp only [mix,dotProduct_sum,dotProduct_smul,smul_eq_mul]

omit [Fintype H] in
lemma star_mix (c : I → ℂ) (v : I → H → ℂ) :
    star (mix c v) = mix (star c) (fun i => star (v i)) := by
  simp only [mix,star_sum,star_smul,Pi.star_apply]

omit [Fintype H] in
lemma smul_mix (r : ℂ) (c : I → ℂ) (v : I → H → ℂ) :
    r • mix c v = mix (fun i => r*c i) v := by
  simp only [mix,Finset.smul_sum,smul_smul]

lemma mix_gram (c : I → ℂ) (v : I → H → ℂ) :
    cnorm (mix c v)^2 =
      (∑ i, c i * (∑ j, star (c j) * (v i ⬝ᵥ star (v j)))).re := by
  rw [cnorm_eq,star_mix,mix_dot]
  simp only [dot_mix,Pi.star_apply]

lemma norm_mix_eq {c : I → ℂ} {v : I → H → ℂ} {u : I → G → ℂ}
    (h : ∀ i j, v i ⬝ᵥ star (v j) = u i ⬝ᵥ star (u j)) :
    cnorm (mix c v) = cnorm (mix c u) := by
  apply (sq_eq_sq₀ (cnorm_nn _) (cnorm_nn _)).mp
  simp only [mix_gram,h]

lemma copies_gram (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) :
    cnorm (copies v c n)^2 =
      (∑ i, c i * (∑ j, star (c j) * (v i ⬝ᵥ star (v j))^n)).re := by
  simp only [copies,mix_gram,star_pw,dot_pw]

lemma copies_split (v : I → H → ℂ) (c : I → ℂ) (m n : ℕ) :
    cnorm (copies v c (m+n)) =
      cnorm (mix c fun i => pair (pw m (v i)) (pw n (v i))) := by
  apply norm_mix_eq
  intro i j
  rw [star_pair,dot_pair,star_pw,star_pw,star_pw,dot_pw,dot_pw,dot_pw,pow_add]

lemma copies_succ (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) :
    cnorm (copies v c (n+1)) =
      cnorm (mix c fun i => pair (v i) (pw n (v i))) := by
  apply norm_mix_eq
  intro i j
  rw [star_pair,dot_pair,star_pw,star_pw,dot_pw,dot_pw,pow_succ']

lemma partial_step (v : I → H → ℂ) (c : I → ℂ) (n j : ℕ) (y : H → ℂ) :
    cnorm (partialPower v c n (j+1) y) ≤ cnorm (partialPower v c (n+1) j y) * cnorm y := by
  refine cnorm_dual_bound fun u hu => ?_
  let z := mix (fun i => c i * (v i ⬝ᵥ y)^j) (fun i => pair (v i) (pw n (v i)))
  have he : partialPower v c n (j+1) y ⬝ᵥ u = z ⬝ᵥ pair y u := by
    simp only [z,partialPower,copies,mix_dot,dot_pair,pow_succ,mul_assoc]
  rw [he,partialPower,copies_succ]
  refine (cs _ _).trans (mul_le_mul_of_nonneg_left ?_ (cnorm_nn _))
  rw [cnorm_pair]
  exact mul_le_of_le_one_right (cnorm_nn _) hu

lemma partial_zero (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) (y : H → ℂ) :
    partialPower v c n 0 y = copies v c n := by simp [partialPower]

lemma partial_full (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) (y : H → ℂ) :
    cnorm (partialPower v c 0 n y) = ‖copies v c n ⬝ᵥ pw n y‖ := by
  rw [copies,mix_dot]
  simp only [partialPower,copies,dot_pw,cnorm,mix,Finset.sum_apply,Pi.smul_apply,
    pw,smul_eq_mul,Fintype.sum_unique,Finset.prod_empty,univ_eq_empty,mul_one,
    Real.sqrt_sq (norm_nonneg _)]

lemma continuous_partial (v : I → H → ℂ) (c : I → ℂ) (n j : ℕ) :
    Continuous (partialPower v c n j) := by
  unfold partialPower copies mix
  fun_prop

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Variation
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Filter Topology

variable {H I : Type} [Fintype H] [Fintype I]

def curve (y h g : H → ℂ) (t : ℝ) :=
  y + (t:ℂ) • h + (t:ℂ)^2 • g

def form (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) (y : H → ℂ) :=
  ∑ i, c i * (v i ⬝ᵥ y)^(n+2)

def slope (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) (y : H → ℂ) :=
  mix (fun i => c i * (v i ⬝ᵥ y)^(n+1)) v

def bend (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) (y : H → ℂ) :=
  mix (fun i => c i * (v i ⬝ᵥ y)^n) (fun i => pair (v i) (v i))

lemma scale_phase (z : ℂ) : ∃ a : ℂ, ‖a‖ = 1 ∧ a*z = (‖z‖:ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1,norm_one,by simp [hz]⟩
  refine ⟨(‖z‖:ℂ)/z,?_,div_mul_cancel₀ _ hz⟩
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hz)]

lemma sq_phase (z : ℂ) : ∃ a : ℂ, ‖a‖ = 1 ∧ a^2*z = (‖z‖:ℂ) := by
  obtain ⟨b,hb,he⟩ := scale_phase z
  obtain ⟨a,ha⟩ : ∃ a : ℂ, a^2 = b := ⟨_,Complex.cpow_nat_inv_pow b two_ne_zero⟩
  refine ⟨a,?_,by rw [ha,he]⟩
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [← norm_pow,ha,hb,one_pow]

variable (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) (y : H → ℂ)

lemma slope_y : slope v c n y ⬝ᵥ y = form v c n y := by
  simp only [slope,form,mix_dot]
  exact sum_congr rfl fun _ _ => by rw [mul_assoc,← pow_succ]

lemma bend_y (h : H → ℂ) :
    pair y h ⬝ᵥ bend v c n y = slope v c n y ⬝ᵥ h := by
  simp only [bend,slope,dot_mix,mix_dot,dot_pair,pow_succ]
  refine sum_congr rfl fun i _ => ?_
  rw [dotProduct_comm y, dotProduct_comm h]
  ring

lemma bend_symm (h k : H → ℂ) :
    pair h k ⬝ᵥ bend v c n y = pair k h ⬝ᵥ bend v c n y := by
  simp only [bend,dot_mix,dot_pair]
  exact sum_congr rfl fun _ _ => by ring

lemma form_curve (h g : H → ℂ) :
    Expansion (fun t => form v c n (curve y h g t)) (form v c n y)
      (((n+2:ℝ):ℂ) * (slope v c n y ⬝ᵥ h))
      (((n+2:ℝ):ℂ) * (slope v c n y ⬝ᵥ g) +
        (((n+2:ℝ)*(n+1)/2:ℝ):ℂ) * (pair h h ⬝ᵥ bend v c n y)) := by
  have ht := Expansion.sum univ _ _ _ _ (fun i =>
    Expansion.scale (c i) (Expansion.pow (v i ⬝ᵥ y) (v i ⬝ᵥ h) (v i ⬝ᵥ g) n))
  simp only [form,curve,dotProduct_add,dotProduct_smul,smul_eq_mul,slope,bend,
    mix_dot,dot_mix,dot_pair,Finset.mul_sum, ← sum_add_distrib]
  convert ht using 1
  · exact sum_congr rfl fun i _ => by push_cast; ring
  refine sum_congr rfl fun i _ => ?_
  rw [dotProduct_comm h]
  push_cast
  ring

lemma first_variation (h g : H → ℂ)
    (hmax : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (form v c n (curve y h g t)).re ≤ (form v c n y).re) :
    (slope v c n y ⬝ᵥ h).re ≤ 0 := by
  have he := (form_curve v c n y h g).first hmax
  rw [Complex.re_ofReal_mul] at he
  exact nonpos_of_mul_nonpos_right he (by positivity)

lemma second_variation (h g : H → ℂ) (ht : slope v c n y ⬝ᵥ h = 0)
    (hmax : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (form v c n (curve y h g t)).re ≤ (form v c n y).re) :
    (n+1 : ℝ) * (pair h h ⬝ᵥ bend v c n y).re ≤ -2 * (slope v c n y ⬝ᵥ g).re := by
  have he := (form_curve v c n y h g).second (by rw [ht,mul_zero,Complex.zero_re]) hmax
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at he
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<n+2)
  linarith only [he]

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Ball
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Filter Topology

variable {H I : Type} [Fintype H] [Fintype I]
  {v : I → H → ℂ} {c : I → ℂ} {n : ℕ} {y o x h d : H → ℂ} {r : ℝ}

structure Peak (v : I → H → ℂ) (c : I → ℂ) (n : ℕ)
    (y o : H → ℂ) (r : ℝ) : Prop where
  radius : 0 < r
  mem : cnorm (y-o) ≤ r
  unit : form v c n y = 1
  max : ∀ z, cnorm (z-o) ≤ r → (form v c n z).re ≤ 1

lemma segment_bound {z : H → ℂ} (hy : cnorm (y-o) ≤ r) (hz : cnorm (z-o) ≤ r)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    cnorm (curve y (z-y) 0 t - o) ≤ r := by
  have he : curve y (z-y) 0 t - o =
      ((1-t:ℝ):ℂ) • (y-o) + (t:ℂ) • (z-o) := by
    unfold curve
    push_cast
    module
  rw [he]
  refine (cnorm_add _ _).trans ?_
  rw [cnorm_real_smul,cnorm_real_smul,abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr hu)]
  linarith only [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hz ht]

lemma Peak.slope_pos (p : Peak v c n y o r) : 0 < cnorm (slope v c n y) := by
  refine (cnorm_nn _).lt_of_ne (Ne.symm fun he => ?_)
  have ht := (slope_y v c n y).trans p.unit
  rw [cnorm_eq_zero.mp he,zero_dotProduct] at ht
  exact zero_ne_one ht

lemma Peak.support (p : Peak v c n y o r) :
    r * cnorm (slope v c n y) ≤ (slope v c n y ⬝ᵥ (y-o)).re := by
  let x := slope v c n y
  let z := o + (r:ℂ) • unitDual x
  have hz : cnorm (z-o) ≤ r := by
    unfold z
    rw [add_sub_cancel_left,cnorm_real_smul,abs_of_pos p.radius,dual_one p.slope_pos,mul_one]
  have hi : (x ⬝ᵥ (z-y)).re ≤ 0 := by
    apply first_variation v c n y (z-y) 0
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with t ht
    rw [p.unit,Complex.one_re]
    exact p.max _ (segment_bound p.mem hz ht.1.le ht.2.le)
  unfold z at hi
  rw [dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,dual_pair,
    ← Complex.ofReal_mul,Complex.sub_re,Complex.add_re,Complex.ofReal_re] at hi
  change r * cnorm x ≤ (x ⬝ᵥ (y-o)).re
  rw [dotProduct_sub,Complex.sub_re]
  linarith only [hi]

lemma equality_radial (h : 0 < cnorm x) (hr : 0 < r)
    (hd : cnorm d ≤ r) (hs : r * cnorm x ≤ (x ⬝ᵥ d).re) :
    d = ((r/cnorm x:ℝ):ℂ) • star x := by
  let u := r/cnorm x
  have hu : 0 < u := div_pos hr h
  have he : u * cnorm x = r := div_mul_cancel₀ r h.ne'
  suffices h₀ : cnorm (d - (u:ℂ) • star x)^2 ≤ 0 by
    exact sub_eq_zero.mp (cnorm_eq_zero.mp (sq_eq_zero_iff.mp
      (h₀.antisymm (sq_nonneg _))))
  rw [cnorm_sub_sq,cnorm_real_smul,cnorm_star,abs_of_pos hu,he,
    star_smul,star_star,dotProduct_smul,smul_eq_mul,
    Complex.star_def,Complex.conj_ofReal,Complex.re_ofReal_mul,dotProduct_comm d]
  have ht := mul_le_mul_of_nonneg_left hs hu.le
  rw [mul_left_comm,he] at ht
  linarith only [ht,pow_le_pow_left₀ (cnorm_nn _) hd 2]

lemma Peak.radial (p : Peak v c n y o r) :
    y-o = ((r/cnorm (slope v c n y):ℝ):ℂ) • star (slope v c n y) :=
  equality_radial p.slope_pos p.radius p.mem p.support

lemma Peak.tangent (p : Peak v c n y o r) (ht : slope v c n y ⬝ᵥ h = 0) :
    h ⬝ᵥ star (y-o) = 0 := by
  rw [p.radial,star_smul,star_star,dotProduct_smul,dotProduct_comm h,ht,smul_zero]

def radialCorrection (d : H → ℂ) (r : ℝ) := ((-(r^2)⁻¹:ℝ):ℂ) • d

lemma tangent_curve (hr : 0 < r) (hd : cnorm (y-o) ≤ r)
    (htan : h ⬝ᵥ star (y-o) = 0) (hh : cnorm h ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ r) :
    cnorm (curve y h (radialCorrection (y-o) r) t - o) ≤ r := by
  have he : curve y h (radialCorrection (y-o) r) t - o =
      (t:ℂ) • h + ((1-t^2*(r^2)⁻¹:ℝ):ℂ) • (y-o) := by
    unfold curve radialCorrection
    push_cast
    module
  rw [he]
  refine le_of_sq_le_sq ?_ hr.le
  rw [cnorm_add_sq,cnorm_real_smul,cnorm_real_smul,mul_pow,mul_pow,sq_abs,sq_abs,
    star_smul,smul_dotProduct,dotProduct_smul,htan,smul_zero,smul_zero,Complex.zero_re]
  have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cnorm_nn _) hd 2)
    (sq_nonneg (1-t^2*(r^2)⁻¹))
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cnorm_nn _) hh 2) (sq_nonneg t)
  have hc : t^2 + (1-t^2*(r^2)⁻¹)^2 * r^2 ≤ r^2 := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hu 2) (sq_nonneg t)]
  linarith only [ha,hb,hc]

lemma Peak.quadratic (p : Peak v c n y o r) (hx : cnorm (slope v c n y) ≤ 1)
    (ht : slope v c n y ⬝ᵥ h = 0) (hh : cnorm h ≤ 1) :
    (n+1 : ℝ) * ‖pair h h ⬝ᵥ bend v c n y‖ ≤ 2/r := by
  obtain ⟨a,ha,he⟩ := sq_phase (pair h h ⬝ᵥ bend v c n y)
  let x := slope v c n y
  let g := radialCorrection (y-o) r
  have hs : x ⬝ᵥ (a • h) = 0 := by rw [dotProduct_smul,show x ⬝ᵥ h = 0 from ht,smul_zero]
  have hd := second_variation v c n y (a • h) g hs (by
    filter_upwards [Ioo_mem_nhdsGT p.radius] with t ht
    rw [p.unit,Complex.one_re]
    apply p.max
    exact tangent_curve p.radius p.mem (p.tangent hs)
      (by rw [cnorm_smul,ha,one_mul];exact hh) ht.1.le ht.2.le)
  have hpair : pair (a • h) (a • h) = (a^2) • pair h h := by
    funext i
    simp only [pair, Pi.smul_apply,smul_eq_mul]
    ring
  rw [hpair,smul_dotProduct,smul_eq_mul,he,Complex.ofReal_re] at hd
  have hr := p.radius
  have hg : cnorm g ≤ r⁻¹ := by
    unfold g radialCorrection
    rw [cnorm_real_smul,
      abs_neg,abs_of_nonneg (by positivity : 0 ≤ (r^2)⁻¹)]
    refine (mul_le_mul_of_nonneg_left p.mem (by positivity : 0 ≤ (r^2)⁻¹)).trans_eq ?_
    field_simp
  have hu := (Complex.abs_re_le_norm _).trans ((cs x g).trans
    (mul_le_mul hx hg (cnorm_nn _) zero_le_one))
  change _ ≤ -2 * (x ⬝ᵥ g).re at hd
  rw [div_eq_mul_inv]
  linarith only [hd,(abs_le.mp hu).1]

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Placed
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H I : Type} [Fintype H] [Fintype I] {n : ℕ}

def place (r : Fin (n+1)) (z x : H → ℂ) : (Fin (n+1) → H) → ℂ :=
  fun a => ∏ i, (if i = r then z else x) (a i)

def placed (r : Fin (n+1)) (z : H → ℂ) (v : I → H → ℂ) (c : I → ℂ) :=
  mix c (fun i => place r z (v i))

lemma dot_word {m : ℕ} (x y : Fin m → H → ℂ) :
    (fun a : Fin m → H => ∏ i, x i (a i)) ⬝ᵥ (fun a => ∏ i, y i (a i)) =
    ∏ i, x i ⬝ᵥ y i := by
  simp only [dotProduct, ← prod_mul_distrib, Fintype.prod_sum]

lemma dot_place_pw (r : Fin (n+1)) (z x y : H → ℂ) :
    place r z x ⬝ᵥ pw (n+1) y = (z ⬝ᵥ y) * (x ⬝ᵥ y)^n := by
  unfold place pw
  rw [dot_word (fun i => if i = r then z else x) (fun _ => y),
    ← mul_prod_erase _ _ (mem_univ r),ite_eq_left rfl]
  have he : ∀ i ∈ univ.erase r, (if i = r then z else x) ⬝ᵥ y = x ⬝ᵥ y :=
    fun _ hi => by rw [ite_eq_right (mem_erase.mp hi).1]
  rw [prod_eq_pow_card he,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  simp

lemma dot_pw_place (r : Fin (n+1)) (z x y : H → ℂ) :
    pw (n+1) y ⬝ᵥ place r z x = (y ⬝ᵥ z) * (y ⬝ᵥ x)^n := by
  rw [dotProduct_comm,dot_place_pw,dotProduct_comm z,dotProduct_comm x]

omit [Fintype H] in
lemma star_place (r : Fin (n+1)) (z x : H → ℂ) :
    star (place r z x) = place r (star z) (star x) := by
  funext a
  simp only [place, Pi.star_apply, Complex.star_def, map_prod]
  exact prod_congr rfl fun i _ => by split <;> rfl

lemma dot_place_same (r : Fin (n+1)) (z w x y : H → ℂ) :
    place r z x ⬝ᵥ place r w y = (z ⬝ᵥ w) * (x ⬝ᵥ y)^n := by
  unfold place
  rw [dot_word (fun i => if i = r then z else x) (fun i => if i = r then w else y),
    ← mul_prod_erase _ _ (mem_univ r), ite_eq_left rfl,ite_eq_left rfl]
  have he : ∀ i ∈ univ.erase r,
      (if i = r then z else x) ⬝ᵥ (if i = r then w else y) = x ⬝ᵥ y :=
    fun _ hi => by rw [ite_eq_right (mem_erase.mp hi).1,ite_eq_right (mem_erase.mp hi).1]
  rw [prod_eq_pow_card he,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  simp

lemma dot_place_distinct {r s : Fin (n+1)} (hrs : r ≠ s) (z w x y : H → ℂ) :
    place r z x ⬝ᵥ place s w y = (z ⬝ᵥ y) * (x ⬝ᵥ w) * (x ⬝ᵥ y)^(n-1) := by
  have hs := mem_erase.mpr ⟨Ne.symm hrs,mem_univ _⟩
  unfold place
  rw [dot_word (fun i => if i = r then z else x) (fun i => if i = s then w else y),
    ← mul_prod_erase _ _ (mem_univ r),ite_eq_left rfl,ite_eq_right hrs,
    ← mul_prod_erase _ _ hs,ite_eq_right (Ne.symm hrs),ite_eq_left rfl]
  have he : ∀ i ∈ (univ.erase r).erase s,
      (if i = r then z else x) ⬝ᵥ (if i = s then w else y) = x ⬝ᵥ y := by
    intro i hi
    rw [ite_eq_right (mem_erase.mp (mem_erase.mp hi).2).1,ite_eq_right (mem_erase.mp hi).1]
  rw [prod_eq_pow_card he,card_erase_of_mem hs,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin, Nat.add_sub_cancel, mul_assoc]

lemma placed_same (r : Fin (n+1)) (z : H → ℂ) (v : I → H → ℂ) (c : I → ℂ) :
    placed r z v c ⬝ᵥ star (placed r z v c) =
      ((cnorm z ^ 2 * cnorm (copies v c n)^2 : ℝ):ℂ) := by
  have he : cnorm (placed r z v c) = cnorm (mix c fun i => pair z (pw n (v i))) := by
    apply norm_mix_eq
    intro i j
    rw [star_place,star_pair,dot_place_same,dot_pair,star_pw,dot_pw]
  have hv : mix c (fun i => pair z (pw n (v i))) = pair z (copies v c n) := by
    funext a
    simp only [mix,pair,copies, Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [cnorm_mul,he,hv,cnorm_pair,mul_pow]

lemma placed_distinct {r s : Fin (n+1)} (hrs : r ≠ s) (z : H → ℂ)
    (v : I → H → ℂ) (c : I → ℂ) :
    placed r z v c ⬝ᵥ star (placed s z v c) =
      ((cnorm (copies v (fun i => c i * (v i ⬝ᵥ star z)) (n-1)) ^ 2:ℝ):ℂ) := by
  rw [← cnorm_mul]
  unfold placed copies
  rw [star_mix,star_mix,mix_dot,mix_dot]
  refine sum_congr rfl fun i _ => ?_
  simp only [dot_mix,Pi.star_apply,star_place,dot_place_distinct hrs,star_pw,dot_pw,
    Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [star_mul, dotProduct_comm (v j) (star z), ← star_dotProduct, dotProduct_comm (star (v j)) z]
  ring

lemma placed_pw (r : Fin (n+1)) (z y : H → ℂ) (v : I → H → ℂ) (c : I → ℂ) :
    pw (n+1) y ⬝ᵥ placed r z v c = (y ⬝ᵥ z) * (pw n y ⬝ᵥ copies v c n) := by
  simp only [placed,copies,dot_mix,dot_pw_place,dot_pw,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Slices
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G U I : Type} [Fintype H] [Fintype G] [Fintype U] [Fintype I]
  {T : H × G → ℂ} {b : ℝ}

def BilBound (T : H × G → ℂ) (b : ℝ) : Prop :=
  ∀ x y, ‖pair x y ⬝ᵥ T‖ ≤ b * cnorm x * cnorm y

def row (T : H × G → ℂ) (i : H) (a : G) := T (i,a)

def act (T : H × G → ℂ) (u : G → ℂ) : H → ℂ := fun i => u ⬝ᵥ row T i

lemma dot_rows (T U : H × G → ℂ) :
    T ⬝ᵥ U = ∑ i, row T i ⬝ᵥ row U i := Fintype.sum_prod_type _

lemma pair_act (x : H → ℂ) (y : G → ℂ) (T : H × G → ℂ) :
    pair x y ⬝ᵥ T = x ⬝ᵥ act T y := by
  simp only [pair,act,row,dotProduct,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

lemma BilBound.act_le (h : BilBound T b) (hb : 0 ≤ b) (u : G → ℂ) :
    cnorm (act T u) ≤ b * cnorm u := by
  refine cnorm_dual_bound fun v hv => ?_
  rw [dotProduct_comm, ← pair_act]
  exact (h v u).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hb hv) (cnorm_nn _))

lemma BilBound.conjugate (h : BilBound T b) : BilBound (star T) b := by
  intro x y
  have hc := h (star x) (star y)
  rwa [← star_pair,star_dotProduct,norm_star,cnorm_star,cnorm_star,dotProduct_comm] at hc

lemma cnorm_rows (T : H × G → ℂ) :
    cnorm T ^ 2 = ∑ i, cnorm (row T i)^2 := by
  simp only [cnorm_sq,row,Fintype.sum_prod_type]

lemma cnorm_cols (T : H × G → ℂ) :
    cnorm T ^ 2 = ∑ j, cnorm (fun i => T (i,j)) ^ 2 := by
  simp only [cnorm_sq,Fintype.sum_prod_type]
  rw [sum_comm]

lemma BilBound.tensor (h : BilBound T b) (hb : 0 ≤ b) (Z : G × U → ℂ) :
    cnorm (fun a : H × U => act T (fun j => Z (j,a.2)) a.1)^2 ≤ b^2 * cnorm Z^2 := by
  rw [cnorm_cols, cnorm_cols Z, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  change cnorm (act T (fun j => Z (j,i)))^2 ≤ (b * cnorm (fun j => Z (j,i)))^2
  exact pow_le_pow_left₀ (cnorm_nn _) (h.act_le hb (fun j => Z (j,i))) 2

lemma BilBound.contract_power (h : BilBound T b) (hb : 0 ≤ b)
    (v : I → G → ℂ) (c : I → ℂ) (n : ℕ) :
    (∑ a, cnorm (copies v (fun i => c i * (v i ⬝ᵥ row T a)) n)^2) ≤
      b^2 * cnorm (copies v c (n+1))^2 := by
  let Z := mix c fun i => pair (v i) (pw n (v i))
  have he := h.tensor hb Z
  rw [cnorm_rows] at he
  rw [copies_succ]
  refine le_trans (le_of_eq ?_) he
  refine sum_congr rfl fun a _ => congrArg (fun w => cnorm w ^ 2) ?_
  funext u
  simp only [copies,Z,mix,pair,row,act,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,dotProduct,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end LogRank.ScaleTransfer.Coord
end
