import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIIMajorDisks

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

noncomputable section
namespace LocalPolar
open Finset
open scoped ComplexConjugate
def dim (n : ℕ) := 4*n+1
def root (n : ℕ) := Complex.exp (2 * Real.pi * Complex.I / (dim n : ℂ))
def node (n j : ℕ) := root n ^ j

lemma root_unit (n : ℕ) : ‖root n‖ = 1 := by
  simp [root,Complex.norm_exp,Complex.div_re]
lemma node_unit (n j : ℕ) : ‖node n j‖ = 1 := by
  simp [node,norm_pow,root_unit]
lemma dim_pos (n : ℕ) : 0 < dim n := Nat.succ_pos _

lemma ortho (n i k : ℕ) (hi : i < dim n) (hk : k < dim n) :
    (∑ j ∈ range (dim n), node n j ^ i * conj (node n j ^ k)) =
      if i = k then (dim n : ℂ) else 0 := by
  have h : IsPrimitiveRoot (root n) (dim n) :=
    Complex.isPrimitiveRoot_exp _ (dim_pos n).ne'
  have he (j) : node n j ^ i * conj (node n j ^ k) =
      (root n ^ i / root n ^ k)^j := by
    rw [← Complex.inv_eq_conj (by simp [norm_pow,node_unit]),div_pow,div_eq_mul_inv]
    simp only [node,← pow_mul,Nat.mul_comm j]
  simp_rw [he]
  have hn : root n ^ k ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [root_unit]; simp))
  split_ifs with hik
  · simp [hik,div_self hn]
  · rw [geom_sum_eq (mt (div_eq_one_iff_eq hn).mp (mt (h.pow_inj hi hk) hik)),
      div_pow,← pow_mul,← pow_mul,Nat.mul_comm i,Nat.mul_comm k,pow_mul,pow_mul,
      h.pow_eq_one,one_pow,one_pow,div_one,sub_self,zero_div]

lemma parseval (n : ℕ) (a : ℕ → ℂ) :
    ∑ j ∈ range (dim n), ‖∑ i ∈ range (dim n), a i * node n j ^ i‖^2 =
      (dim n : ℝ) * ∑ i ∈ range (dim n), ‖a i‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,map_mul]
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm, sum_eq_single_of_mem i hi]
  · simp only [show ∀ j, a i * node n j ^ i * (conj (a i) * conj (node n j ^ i)) =
      (a i * conj (a i)) * (node n j ^ i * conj (node n j ^ i)) by intro j; ring,
      ← mul_sum,ortho n i i (mem_range.mp hi) (mem_range.mp hi),ite_true]
    ring
  · intro k hk hki
    simp only [show ∀ j, a k * node n j ^ k * (conj (a i) * conj (node n j ^ i)) =
      (a k * conj (a i)) * (node n j ^ k * conj (node n j ^ i)) by intro j; ring,
      ← mul_sum,ortho n k i (mem_range.mp hk) (mem_range.mp hi),ite_eq_right hki,mul_zero]

def hat (n k : ℕ) : ℝ := (min k (4*n-k) : ℕ)
def E (n : ℕ) := ∑ k ∈ range (dim n), hat n k ^ 2
lemma hat_nn (n k : ℕ) : 0 ≤ hat n k := Nat.cast_nonneg _
lemma E_low (n : ℕ) : (n : ℝ)^3 ≤ E n := by
  have h : Ico n (n+n) ⊆ range (dim n) := by
    intro k hk
    simp [dim] at hk ⊢
    omega
  calc
    _ = ∑ _k ∈ Ico n (n+n), (n : ℝ)^2 := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel_left]; ring
    _ ≤ ∑ k ∈ Ico n (n+n), hat n k ^ 2 := by
      apply sum_le_sum
      intro k hk
      apply pow_le_pow_left₀ (by positivity)
      unfold hat
      simp at hk
      exact_mod_cast (by omega : n ≤ min k (4*n-k))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

def poly (n : ℕ) (z : ℂ) := ∑ k ∈ range (dim n), (hat n k : ℂ) * z^k
def K (n : ℕ) (z : ℂ) (j : ℕ) := ‖poly n (z / node n j)‖^2
def mass (n : ℕ) : ℝ := dim n * E n
lemma mass_pos {n : ℕ} (hn : 0 < n) : 0 < mass n :=
  mul_pos (Nat.cast_pos.mpr (dim_pos _)) (lt_of_lt_of_le (by positivity) (E_low _))

lemma parseval' (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) (a : ℕ → ℝ) :
    ∑ j ∈ range (dim n), ‖∑ k ∈ range (dim n), (a k : ℂ) * (z / node n j)^k‖^2 =
      (dim n : ℝ) * ∑ k ∈ range (dim n), a k ^ 2 := by
  convert parseval n (fun k => (a k : ℂ) * conj z ^ k) using 1
  · apply sum_congr rfl
    intro j _
    rw [← Complex.norm_conj]
    simp only [map_sum,map_mul,map_pow,div_eq_mul_inv,Complex.inv_eq_conj (node_unit n j),
      Complex.conj_ofReal,starRingEnd_self_apply,mul_pow,mul_assoc]
  · simp [norm_pow,hz,Real.norm_eq_abs]
lemma K_mass (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∑ j ∈ range (dim n), K n z j = mass n := parseval' n hz (hat n)

def diff (n k : ℕ) := hat n k - hat n (k-1)
lemma diff_sq (n k : ℕ) : diff n k ^ 2 ≤ 1 := by
  have h : |diff n k| ≤ 1 := by
    unfold diff hat
    rw [abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add]
      exact_mod_cast (by omega : min (k-1) (4*n-(k-1)) ≤ min k (4*n-k) + 1)
    · rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : min k (4*n-k) ≤ 1 + min (k-1) (4*n-(k-1)))
  simpa using pow_le_pow_left₀ (abs_nonneg _) h 2

lemma poly_diff (n : ℕ) (z : ℂ) :
    poly n z * (1-z) = ∑ k ∈ range (dim n), (diff n k : ℂ) * z^k := by
  simp only [poly,diff,Complex.ofReal_sub,sub_mul,sum_sub_distrib,mul_sub,mul_one]
  congr 1
  unfold dim
  rw [sum_range_succ, sum_range_succ' (f := fun k => (hat n (k-1) : ℂ) * z^k)]
  simp [hat,sum_mul,pow_succ,mul_assoc]
end LocalPolar
end

/- KernelBound -/
noncomputable section
namespace LocalPolar
open Finset
open scoped ComplexConjugate

lemma K_nn (n : ℕ) (z : ℂ) (j : ℕ) : 0 ≤ K n z j := sq_nonneg _

lemma mod_node (n j : ℕ) (z : ℂ) : ‖1-z/node n j‖ = ‖z-node n j‖ := by
  have h := node_unit n j
  have h0 : node n j ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; simp)
  rw [one_sub_div h0,norm_div,h,div_one,norm_sub_rev]

theorem K_error {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : ‖z‖ = 1) :
    ∑ j ∈ range (dim n), K n z j * ‖z-node n j‖ ≤ 3*mass n/n := by
  let D j := ‖poly n (z/node n j)‖
  have h1 : ∑ j ∈ range (dim n), (D j * ‖z-node n j‖)^2 ≤ (dim n : ℝ)^2 := by
    calc
      _ = (dim n : ℝ) * ∑ k ∈ range (dim n), diff n k ^ 2 := by
        rw [← parseval' n hz (diff n)]
        simp only [D,← poly_diff,norm_mul,mod_node]
      _ ≤ (dim n : ℝ) * ∑ _k ∈ range (dim n), (1:ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => diff_sq n k) (by positivity)
      _ = _ := by simp [sq]
  have h2 := sum_mul_sq_le_sq_mul_sq (range (dim n)) D (fun j => D j * ‖z-node n j‖)
  have he : ∑ j ∈ range (dim n), D j ^ 2 = mass n := K_mass n hz
  simp only [← mul_assoc,← sq,he] at h2
  have hm := mass_pos hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : (dim n : ℝ) ≤ 9*n := by unfold dim; push_cast; nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  have h3 : (dim n : ℝ)^2 * (n:ℝ)^2 ≤ 9*mass n := by
    calc
      _ = (dim n : ℝ) * (dim n * (n:ℝ)^2) := by ring
      _ ≤ (dim n : ℝ) * (9*n * (n:ℝ)^2) := by gcongr
      _ = 9 * (dim n * (n:ℝ)^3) := by ring
      _ ≤ _ := by unfold mass; gcongr; exact E_low n
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,le_div_iff₀ (by positivity : 0 < (n:ℝ)^2)]
  exact (mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h1 hm.le))
    (sq_nonneg _)).trans (by nlinarith only [mul_le_mul_of_nonneg_left h3 hm.le])

def modes (n : ℕ) : Finset ℤ := Icc (-(4*n:ℤ)) (4*n:ℤ)

lemma modes_sum (n i : ℕ) (hi : i ∈ range (dim n)) (F : ℤ → ℂ) :
    ∑ k ∈ range (dim n), ‖F ((i:ℤ)-k)‖^2 ≤ ∑ m ∈ modes n, ‖F m‖^2 := by
  let f (k : ℕ) := (i:ℤ) - k
  have hh : Set.InjOn f (range (dim n) : Set ℕ) := by
    intro k _ l _ h
    simpa [f] using h
  have hs : (range (dim n)).image f ⊆ modes n := by
    intro m hm
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
    simp [dim,f,modes] at hi hk ⊢
    omega
  have h := sum_le_sum_of_subset_of_nonneg (f := fun m => ‖F m‖^2) hs (fun _ _ _ => sq_nonneg _)
  rw [sum_image hh] at h
  exact h

lemma node_ne (n j : ℕ) : node n j ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [node_unit]; simp)

def layer (n : ℕ) (F : ℤ → ℂ) (i j : ℕ) :=
  (node n j ^ i)⁻¹ * ∑ k ∈ range (dim n), ((hat n k:ℂ) * F ((i:ℤ)-k)) * node n j ^ k

lemma layer_sq (n : ℕ) (F : ℤ → ℂ) (i : ℕ) :
    ∑ j ∈ range (dim n), ‖layer n F i j‖^2 =
    (dim n : ℝ) * ∑ k ∈ range (dim n), (hat n k)^2 * ‖F ((i:ℤ)-k)‖^2 := by
  unfold layer
  simp only [norm_mul,norm_inv,norm_pow,node_unit,one_pow,inv_one,one_mul]
  rw [parseval]
  simp [mul_pow,Real.norm_eq_abs]

lemma layer_energy (n : ℕ) (F : ℤ → ℂ) :
    ∑ j ∈ range (dim n), ‖∑ i ∈ range (dim n), (hat n i:ℂ) * layer n F i j‖^2 ≤
      dim n * E n ^ 2 * ∑ m ∈ modes n, ‖F m‖^2 := by
  let a := range (dim n)
  have he (j) :
      ‖∑ i ∈ a, (hat n i:ℂ) * layer n F i j‖^2 ≤ E n * ∑ i ∈ a, ‖layer n F i j‖^2 := by
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le a _) _) ?_
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hat_nn _ _)]
    exact sum_mul_sq_le_sq_mul_sq a _ _
  refine (sum_le_sum (s := a) fun j _ => he j).trans ?_
  rw [← mul_sum,sum_comm]
  have ht (i : ℕ) : ∑ j ∈ a, ‖layer n F i j‖^2 =
      (dim n : ℝ) * ∑ k ∈ a, (hat n k)^2 * ‖F ((i:ℤ)-k)‖^2 := layer_sq n F i
  simp_rw [ht]
  rw [← mul_sum,sum_comm]
  have he' (k : ℕ) (hk : k ∈ a) :
      ∑ i ∈ a, hat n k ^ 2 * ‖F ((i:ℤ)-k)‖^2 ≤ hat n k ^ 2 * ∑ m ∈ modes n, ‖F m‖^2 := by
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have h := modes_sum n k hk (fun m => F (-m))
    simp only [neg_sub] at h
    refine h.trans_eq ?_
    exact sum_bij' (fun m _ => -m) (fun m _ => -m)
      (by intro m hm; simp [modes] at hm ⊢; omega)
      (by intro m hm; simp [modes] at hm ⊢; omega)
      (by simp) (by simp) (by simp)
  have hE : 0 ≤ E n := sum_nonneg fun _ _ => sq_nonneg _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sum_le_sum he') (Nat.cast_nonneg (α:=ℝ) (dim n))) hE).trans_eq ?_
  rw [← sum_mul]
  unfold E a
  ring

variable {α : Type*}
def trans (s : Finset α) (a : α → ℂ) (z : α → ℂ) (m : ℤ) :=
  ∑ w ∈ s, a w * z w ^ m

lemma K_layer (n j : ℕ) (s : Finset α) (a z : α → ℂ) (hz : ∀ w ∈ s, ‖z w‖ = 1) :
    (∑ w ∈ s, a w * (K n (z w) j : ℂ)) =
      ∑ i ∈ range (dim n), (hat n i:ℂ) * layer n (trans s a z) i j := by
  simp only [K,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,poly,map_sum,map_mul,
    Complex.conj_ofReal,layer,trans,sum_mul,mul_sum]
  have hswap (w : α) :
      (∑ i ∈ range (dim n), ∑ k ∈ range (dim n),
        a w * (↑(hat n k) * (z w / node n j) ^ k *
          (↑(hat n i) * conj ((z w / node n j) ^ i)))) =
      ∑ k ∈ range (dim n), ∑ i ∈ range (dim n),
        a w * (↑(hat n k) * (z w / node n j) ^ k *
          (↑(hat n i) * conj ((z w / node n j) ^ i))) := sum_comm
  simp_rw [hswap]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro w hw
  have hu : ‖(z w/node n j)^k‖ = 1 := by rw [norm_pow,norm_div,hz w hw,node_unit]; simp
  have hw' : z w ≠ 0 := norm_ne_zero_iff.mp (by rw [hz w hw]; simp)
  rw [← Complex.inv_eq_conj hu, zpow_sub₀ hw',zpow_natCast,zpow_natCast,div_pow,div_pow]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

theorem K_energy (n : ℕ) (s : Finset α) (a z : α → ℂ) (hz : ∀ w ∈ s, ‖z w‖ = 1) :
    ∑ j ∈ range (dim n), ‖∑ w ∈ s, a w * (K n (z w) j : ℂ)‖^2 ≤
      dim n * E n ^ 2 * ∑ m ∈ modes n, ‖trans s a z m‖^2 := by
  simp_rw [fun j => K_layer n j s a z hz]
  exact layer_energy n _
end LocalPolar
end

open NumberField Complex Filter Topology Finset
open CMGold MaynardIdealAnalytic
open scoped Classical nonZeroDivisors

noncomputable section

/-! ### Section 1: Polar test approximation on idealElemBall -/

def PolarTest (F : ℂ → ℂ) (D : ℝ) : Prop :=
  (∀ z, ‖F z‖ ≤ 1) ∧ ∀ z w, ‖F z - F w‖ ≤ D * ‖z - w‖

private def formRay (p : ℕ) (v : ℂ) (k : ℕ) : ℂ :=
  (Real.sqrt ((p : ℝ) * k) : ℂ) * v

private lemma formRay_norm {p : ℕ} {v : ℂ} (hv : ‖v‖ = 1) (k : ℕ) :
    ‖formRay p v (k + 1) - formRay p v k‖ =
      Real.sqrt ((p : ℝ) * (k + 1 : ℕ)) - Real.sqrt ((p : ℝ) * k) := by
  have hm : Real.sqrt ((p : ℝ) * k) ≤ Real.sqrt ((p : ℝ) * (k + 1 : ℕ)) := by
    apply Real.sqrt_le_sqrt
    gcongr
    exact Nat.le_succ k
  rw [formRay, formRay, ← sub_mul, norm_mul, hv, mul_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm)]

private def formUnitDir (D : ℕ) [NeZero D] :
    𝓞 (ImagQuad D) → ℂ :=
  fun w => emb w (imagQuadPlace D) / (‖emb w (imagQuadPlace D)‖ : ℂ)

private lemma formUnitDir_norm (D : ℕ) [NeZero D] :
    ∀ {w : 𝓞 (ImagQuad D)}, w ≠ 0 → ‖formUnitDir D w‖ = 1 := by
  intro w hw
  have hne : emb w (imagQuadPlace D) ≠ 0 := emb_ne_zero hw (imagQuadPlace D)
  rw [formUnitDir, norm_div, Complex.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hne)]

private lemma formUnitDir_zpow (D : ℕ) [NeZero D] :
    ∀ (w : 𝓞 (ImagQuad D)) (m : ℤ),
      formUnitDir D w ^ m = imagQuadMode D m (emb w) := by
  intro w m
  rfl

private lemma formRay_distance (D : ℕ) [NeZero D] {J : Ideal (𝓞 (ImagQuad D))} (hJ : J ≠ 0) :
    ∀ {w : 𝓞 (ImagQuad D)}, w ≠ 0 → w ∈ J → ∀ v : ℂ,
      ‖emb w (imagQuadPlace D) - formRay J.absNorm v (nrm w / J.absNorm)‖ =
        Real.sqrt ((J.absNorm : ℝ) * (nrm w / J.absNorm : ℕ)) * ‖formUnitDir D w - v‖ := by
  intro w hw hwJ v
  have hne : emb w (imagQuadPlace D) ≠ 0 := emb_ne_zero hw (imagQuadPlace D)
  have hnorm_pos : 0 < ‖emb w (imagQuadPlace D)‖ := norm_pos_iff.mpr hne
  have hJdvd : J.absNorm ∣ nrm w := by
    rw [← absNorm_spanI]
    exact Ideal.absNorm.map_dvd (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr hwJ))
  have hnorm_eq : ‖emb w (imagQuadPlace D)‖ =
      Real.sqrt ((J.absNorm : ℝ) * (nrm w / J.absNorm : ℕ)) := by
    have hsq := imagQuad_norm_emb_sq D w
    have hmul : J.absNorm * (nrm w / J.absNorm) = nrm w := Nat.mul_div_cancel' hJdvd
    rw [← Nat.cast_mul, hmul, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hne_c : (‖emb w (imagQuadPlace D)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  rw [formRay, ← hnorm_eq, formUnitDir,
    show emb w (imagQuadPlace D) - (‖emb w (imagQuadPlace D)‖ : ℂ) * v =
      (‖emb w (imagQuadPlace D)‖ : ℂ) * (emb w (imagQuadPlace D) / (‖emb w (imagQuadPlace D)‖ : ℂ) - v) by
      rw [mul_sub, mul_div_cancel₀ _ hne_c],
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]

private lemma radial_abel_ideal (D : ℕ) [NeZero D] (J : Ideal (𝓞 (ImagQuad D))) (hJ : J ≠ 0) :
    ∀ (a : 𝓞 (ImagQuad D) → ℂ) (F : ℕ → ℂ) (Y : ℕ),
      ∑ w ∈ idealElemBall D J Y, a w * F (nrm w / J.absNorm) =
        (∑ w ∈ idealElemBall D J Y, a w) * F Y -
        ∑ k ∈ range Y, (∑ w ∈ idealElemBall D J k, a w) * (F (k + 1) - F k) := by
  intro a F Y
  have hJp : 0 < J.absNorm := CMGold.absNorm_pos hJ
  have hsub (k : ℕ) (hk : k ∈ range Y) :
      idealElemBall D J k = (idealElemBall D J Y).filter (fun w => nrm w / J.absNorm ≤ k) := by
    ext w
    simp only [mem_filter, mem_idealElemBall D]
    constructor
    · rintro ⟨hw0, hwJ, hwn⟩
      have hdiv : nrm w / J.absNorm ≤ k := (Nat.div_le_iff_le_mul_add_pred hJp).mpr (by omega)
      exact ⟨⟨hw0, hwJ, hwn.trans (Nat.mul_le_mul_left _ (mem_range.mp hk).le)⟩, hdiv⟩
    · rintro ⟨⟨hw0, hwJ, _⟩, hdiv⟩
      have hJdvd : J.absNorm ∣ nrm w := by
        rw [← absNorm_spanI]
        exact Ideal.absNorm.map_dvd (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr hwJ))
      have hwn : nrm w ≤ J.absNorm * k := by
        rw [← Nat.mul_div_cancel' hJdvd]; exact Nat.mul_le_mul_left _ hdiv
      exact ⟨hw0, hwJ, hwn⟩
  have he : (∑ k ∈ range Y, (∑ w ∈ idealElemBall D J k, a w) * (F (k + 1) - F k)) =
      ∑ k ∈ range Y, ∑ w ∈ idealElemBall D J Y,
        if nrm w / J.absNorm ≤ k then a w * (F (k + 1) - F k) else 0 := by
    refine sum_congr rfl fun k hk => ?_
    rw [hsub k hk, sum_mul, sum_filter]
  rw [he, sum_comm, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun w hw => ?_
  have hwb := (mem_idealElemBall D).mp hw
  have hJdvd : J.absNorm ∣ nrm w := by
    rw [← absNorm_spanI]
    exact Ideal.absNorm.map_dvd (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr hwb.2.1))
  have hy : nrm w / J.absNorm ≤ Y := by
    have := hwb.2.2
    rw [← Nat.mul_div_cancel' hJdvd] at this
    exact Nat.le_of_mul_le_mul_left this hJp
  rw [← sum_filter, show (range Y).filter (fun k => nrm w / J.absNorm ≤ k) =
      Ico (nrm w / J.absNorm) Y by ext k; simp [and_comm],
    ← mul_sum, sum_Ico_eq_sub _ hy, sum_range_sub, sum_range_sub]
  ring

private lemma radial_bound_ideal (D : ℕ) [NeZero D] (J : Ideal (𝓞 (ImagQuad D))) (hJ : J ≠ 0) :
    ∀ {L B : ℝ} (hb : 0 ≤ B) {F : ℂ → ℂ} (hf : PolarTest F L)
      {v : ℂ} (hv : ‖v‖ = 1) {a : 𝓞 (ImagQuad D) → ℂ} {Y : ℕ}
      (_h : ∀ k ≤ Y, ‖∑ w ∈ idealElemBall D J k, a w‖ ≤ B),
      ‖∑ w ∈ idealElemBall D J Y, a w * F (formRay J.absNorm v (nrm w / J.absNorm))‖ ≤
        B * (1 + L * Real.sqrt ((J.absNorm : ℝ) * Y)) := by
  intro L B hb F hf v hv a Y h
  rw [radial_abel_ideal D J hJ a (fun k => F (formRay J.absNorm v k))]
  refine (norm_sub_le _ _).trans ?_
  rw [mul_add, mul_one, norm_mul]
  refine add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (hf.1 _)).trans (h _ le_rfl)) ?_
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ range Y, B * (L * (Real.sqrt ((J.absNorm : ℝ) * (k + 1 : ℕ)) -
          Real.sqrt ((J.absNorm : ℝ) * k))) := by
      refine sum_le_sum fun k hk => ?_
      rw [norm_mul, ← formRay_norm hv]
      exact mul_le_mul (h k (mem_range.mp hk).le) (hf.2 _ _) (norm_nonneg _) hb
    _ = B * (L * Real.sqrt ((J.absNorm : ℝ) * Y)) := by
      rw [← mul_sum, ← mul_sum, sum_range_sub (fun k : ℕ => Real.sqrt ((J.absNorm : ℝ) * k))]
      simp

private def polarKernel (D : ℕ) [NeZero D] (n j : ℕ) :
    𝓞 (ImagQuad D) → ℂ :=
  fun w => ((LocalPolar.K n (formUnitDir D w) j / LocalPolar.mass n : ℝ) : ℂ)

private lemma polar_error_point (D : ℕ) [NeZero D] {J : Ideal (𝓞 (ImagQuad D))} (hJ : J ≠ 0) :
    ∀ {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L) {F : ℂ → ℂ} (hf : PolarTest F L)
      {w : 𝓞 (ImagQuad D)} (hw : w ≠ 0) (hwJ : w ∈ J),
      ‖F (emb w (imagQuadPlace D)) -
        ∑ j ∈ range (LocalPolar.dim n), polarKernel D n j w *
          F (formRay J.absNorm (LocalPolar.node n j) (nrm w / J.absNorm))‖ ≤
        3 * L * Real.sqrt ((J.absNorm : ℝ) * (nrm w / J.absNorm : ℕ)) / n := by
  intro n hn L hL F hf w hw hwJ
  have hu := formUnitDir_norm D hw
  have hm := LocalPolar.mass_pos hn
  have hs : ∑ j ∈ range (LocalPolar.dim n), polarKernel D n j w = 1 := by
    unfold polarKernel
    rw [← Complex.ofReal_sum, ← sum_div, LocalPolar.K_mass n hu, div_self hm.ne', Complex.ofReal_one]
  calc
    _ = ‖∑ j ∈ range (LocalPolar.dim n), polarKernel D n j w *
          (F (emb w (imagQuadPlace D)) -
            F (formRay J.absNorm (LocalPolar.node n j) (nrm w / J.absNorm)))‖ := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul]
    _ ≤ ∑ j ∈ range (LocalPolar.dim n),
          L * Real.sqrt ((J.absNorm : ℝ) * (nrm w / J.absNorm : ℕ)) / LocalPolar.mass n *
          (LocalPolar.K n (formUnitDir D w) j * ‖formUnitDir D w - LocalPolar.node n j‖) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      have hk := LocalPolar.K_nn n (formUnitDir D w) j
      rw [norm_mul, polarKernel, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hk hm.le)]
      refine (mul_le_mul_of_nonneg_left (hf.2 _ _)
        (by positivity : 0 ≤ LocalPolar.K n (formUnitDir D w) j / LocalPolar.mass n)).trans_eq ?_
      rw [formRay_distance D hJ hw hwJ]
      ring
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (LocalPolar.K_error hn hu)
        (by positivity : 0 ≤ L * Real.sqrt ((J.absNorm : ℝ) * (nrm w / J.absNorm : ℕ)) /
          LocalPolar.mass n)).trans_eq ?_
      field_simp

private lemma polar_kernel_bound (D : ℕ) [NeZero D] (J : Ideal (𝓞 (ImagQuad D))) :
    ∀ {n j : ℕ} (hn : 0 < n) (hj : j ∈ range (LocalPolar.dim n)) {Y : ℕ}
      {a : 𝓞 (ImagQuad D) → ℂ} {B : ℝ} (hb : 0 ≤ B)
      (_h : ∀ m ∈ LocalPolar.modes n, ‖LocalPolar.trans (idealElemBall D J Y) a (formUnitDir D) m‖ ≤ B),
      ‖∑ w ∈ idealElemBall D J Y, a w * polarKernel D n j w‖ ≤ 9 * n * B := by
  intro n j hn hj Y a B hb h
  have hm := LocalPolar.mass_pos hn
  have hd : 1 ≤ (LocalPolar.dim n : ℝ) := Nat.one_le_cast.mpr (LocalPolar.dim_pos n)
  have hn' : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have henergy := LocalPolar.K_energy n (idealElemBall D J Y) a (formUnitDir D)
    fun w hw => formUnitDir_norm D ((mem_idealElemBall D).mp hw).1
  simp only [polarKernel, Complex.ofReal_div, ← mul_div_assoc, ← sum_div, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
  rw [div_le_iff₀ hm]
  apply le_of_sq_le_sq _ (by positivity)
  have hmc : ((LocalPolar.modes n).card : ℝ) ≤ 9 * n := by
    have : (LocalPolar.modes n).card ≤ 9 * n := by rw [LocalPolar.modes, Int.card_Icc]; omega
    exact_mod_cast this
  refine (single_le_sum
    (f := fun i => ‖∑ w ∈ idealElemBall D J Y, a w * (LocalPolar.K n (formUnitDir D w) i : ℂ)‖ ^ 2)
    (fun _ _ => sq_nonneg _) hj).trans (henergy.trans ?_)
  calc
    _ ≤ (LocalPolar.dim n : ℝ) * LocalPolar.E n ^ 2 * (9 * n * B ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (sum_le_card_nsmul _ _ (B ^ 2) fun m hm =>
        pow_le_pow_left₀ (norm_nonneg _) (h m hm) 2).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hmc (sq_nonneg _)
    _ = (LocalPolar.dim n : ℝ) * (9 * n) * (LocalPolar.E n ^ 2 * B ^ 2) := by ring
    _ ≤ ((LocalPolar.dim n : ℝ) * (9 * n)) ^ 2 * (LocalPolar.E n ^ 2 * B ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have : 1 ≤ (LocalPolar.dim n : ℝ) * (9 * n) := one_le_mul_of_one_le_of_one_le hd (by linarith)
      nlinarith
    _ = _ := by unfold LocalPolar.mass; ring

private lemma idealElemBall_card_bound (D : ℕ) [NeZero D] (J : Ideal (𝓞 (ImagQuad D))) (hJ : J ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, ((idealElemBall D J Y).card : ℝ) ≤ C * Y := by
  letI : Finite (𝓞 (ImagQuad D))ˣ := imagQuad_units_finite D
  letI : Fintype (𝓞 (ImagQuad D))ˣ := Fintype.ofFinite _
  obtain ⟨δ₀, C₁, hδ₀, _, hC₁, hcount⟩ := MaynardIdealDesmooth.ideal_count_power_saving (ImagQuad D)
  let R := dedekindZeta_residue (ImagQuad D)
  have hR : 0 < R := dedekindZeta_residue_pos (ImagQuad D)
  let U := (Fintype.card (𝓞 (ImagQuad D))ˣ : ℝ)
  have hU : 0 < U := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨U * (R + C₁), by positivity, fun Y => ?_⟩
  let mapI : 𝓞 (ImagQuad D) → Ideal (𝓞 (ImagQuad D)) := fun w => idealDiv (spanI w) J
  have hmaps : ∀ w ∈ idealElemBall D J Y, mapI w ∈ idealBall (ImagQuad D) Y := by
    intro w hw
    have hwb := (mem_idealElemBall D).mp hw
    have hJd : J ∣ spanI w := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr hwb.2.1)
    rw [mem_idealBall]
    refine ⟨idealDiv_ne_zero (mt spanI_eq_zero.mp hwb.1) hJd, ?_⟩
    have hn : J.absNorm * (mapI w).absNorm = nrm w := by
      rw [← map_mul, mul_idealDiv hJd, absNorm_spanI]
    exact Nat.le_of_mul_le_mul_left (by rw [hn]; exact hwb.2.2) (CMGold.absNorm_pos hJ)
  have hfiber (I : Ideal (𝓞 (ImagQuad D))) (_hI : I ∈ idealBall (ImagQuad D) Y) :
      ((idealElemBall D J Y).filter (fun w => mapI w = I)).card ≤ Fintype.card (𝓞 (ImagQuad D))ˣ := by
    rcases ((idealElemBall D J Y).filter (fun w => mapI w = I)).eq_empty_or_nonempty with hemp | ⟨y₁, hy₁⟩
    · rw [hemp, card_empty]; exact Nat.zero_le _
    have hy₁b := (mem_idealElemBall D).mp (mem_filter.mp hy₁).1
    have hy₁J : J ∣ spanI y₁ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr hy₁b.2.1)
    have hy₁_span : spanI y₁ = J * I := by rw [← (mem_filter.mp hy₁).2]; exact (mul_idealDiv hy₁J).symm
    have hsub : (idealElemBall D J Y).filter (fun w => mapI w = I) ⊆
        (univ : Finset (𝓞 (ImagQuad D))ˣ).image (fun u : (𝓞 (ImagQuad D))ˣ => y₁ * (u : 𝓞 (ImagQuad D))) := by
      intro w hw
      have hwb := (mem_idealElemBall D).mp (mem_filter.mp hw).1
      have hwJ : J ∣ spanI w := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr hwb.2.1)
      have hw_span : spanI w = spanI y₁ := by rw [hy₁_span, ← (mem_filter.mp hw).2]; exact (mul_idealDiv hwJ).symm
      obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (show Ideal.span {y₁} = Ideal.span {w} from hw_span.symm)
      exact mem_image.mpr ⟨u, mem_univ u, hu⟩
    exact (card_le_card hsub).trans (card_image_le.trans (by simp))
  have hcard_le : (idealElemBall D J Y).card ≤
      Fintype.card (𝓞 (ImagQuad D))ˣ * (idealBall (ImagQuad D) Y).card := by
    have heq : idealElemBall D J Y =
        (idealBall (ImagQuad D) Y).biUnion (fun I => (idealElemBall D J Y).filter (fun w => mapI w = I)) := by
      ext w; simp only [mem_biUnion, mem_filter]
      exact ⟨fun hw => ⟨mapI w, hmaps w hw, hw, rfl⟩, fun ⟨_, _, hw, _⟩ => hw⟩
    rw [heq, Finset.card_biUnion (fun I _ J' _ hne =>
      disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2))]
    calc
      ∑ I ∈ idealBall (ImagQuad D) Y, ((idealElemBall D J Y).filter (fun w => mapI w = I)).card
          ≤ ∑ _I ∈ idealBall (ImagQuad D) Y, Fintype.card (𝓞 (ImagQuad D))ˣ := sum_le_sum hfiber
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  have hball_le : ((idealBall (ImagQuad D) Y).card : ℝ) ≤ (R + C₁) * Y := by
    rcases Nat.eq_zero_or_pos Y with rfl | hY
    · have he : idealBall (ImagQuad D) 0 = ∅ := by
        ext I; simp only [mem_idealBall, notMem_empty, iff_false]
        exact fun h => (CMGold.absNorm_pos h.1).not_ge h.2
      simp [he]
    · have hc := (abs_le.mp (hcount Y hY)).2
      have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
      have hpow : (Y : ℝ) ^ (1 - δ₀) ≤ Y := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY1 (by linarith : 1 - δ₀ ≤ 1)
      have hC1_nn : 0 ≤ C₁ := zero_le_one.trans hC₁
      nlinarith
  have hcast : ((idealElemBall D J Y).card : ℝ) ≤ U * ((idealBall (ImagQuad D) Y).card : ℝ) := by
    dsimp only [U]
    exact_mod_cast hcard_le
  exact hcast.trans ((mul_le_mul_of_nonneg_left hball_le hU.le).trans_eq (by ring))

private lemma polar_bound_ideal (D : ℕ) [NeZero D] (J : Ideal (𝓞 (ImagQuad D))) (hJ : J ≠ 0) :
    ∀ {Ccard : ℝ} (_hcard : ∀ Y : ℕ, ((idealElemBall D J Y).card : ℝ) ≤ Ccard * Y)
      {n Y : ℕ} (hn : 0 < n) {L B : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ B)
      {F : ℂ → ℂ} (hf : PolarTest F L) {a : 𝓞 (ImagQuad D) → ℂ} (ha : ∀ w, ‖a w‖ ≤ 1)
      (_h : ∀ k ≤ Y, ∀ m ∈ LocalPolar.modes n,
        ‖LocalPolar.trans (idealElemBall D J k) a (formUnitDir D) m‖ ≤ B),
      ‖∑ w ∈ idealElemBall D J Y, a w * F (emb w (imagQuadPlace D))‖ ≤
        3 * Ccard * Y * (L * Real.sqrt ((J.absNorm : ℝ) * Y)) / n +
        45 * (n : ℝ) ^ 2 * B * (1 + L * Real.sqrt ((J.absNorm : ℝ) * Y)) := by
  intro Ccard hcard n Y hn L B hL hb F hf a ha h
  let term (j : ℕ) (w : 𝓞 (ImagQuad D)) :=
    a w * polarKernel D n j w * F (formRay J.absNorm (LocalPolar.node n j) (nrm w / J.absNorm))
  let approx := ∑ w ∈ idealElemBall D J Y, ∑ j ∈ range (LocalPolar.dim n), term j w
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  refine (norm_le_norm_sub_add _ approx).trans (add_le_add ?_ ?_)
  · unfold approx
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _w ∈ idealElemBall D J Y,
            3 * L * Real.sqrt ((J.absNorm : ℝ) * Y) / n := by
        refine sum_le_sum fun w hw => ?_
        obtain ⟨hw0, hwJ, hwn⟩ := (mem_idealElemBall D).mp hw
        unfold term
        simp_rw [mul_assoc, ← mul_sum, ← mul_sub, norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (ha w)).trans
          ((polar_error_point D hJ hn hL hf hw0 hwJ).trans ?_)
        have hJdvd : J.absNorm ∣ nrm w := by
          rw [← absNorm_spanI]
          exact Ideal.absNorm.map_dvd (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr hwJ))
        have hdiv_le : nrm w / J.absNorm ≤ Y := by
          rw [← Nat.mul_div_cancel' hJdvd] at hwn
          exact Nat.le_of_mul_le_mul_left hwn (CMGold.absNorm_pos hJ)
        rw [← mul_assoc 3 L]
        gcongr
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (hcard Y)
          (by positivity : 0 ≤ 3 * L * Real.sqrt ((J.absNorm : ℝ) * Y) / n)).trans_eq (by ring)
  · unfold approx
    rw [sum_comm]
    refine (norm_sum_le _ _).trans ?_
    have hd' : (LocalPolar.dim n : ℝ) ≤ 5 * n := by unfold LocalPolar.dim; push_cast; linarith
    calc
      _ ≤ ∑ _j ∈ range (LocalPolar.dim n),
            9 * n * B * (1 + L * Real.sqrt ((J.absNorm : ℝ) * Y)) := by
        refine sum_le_sum fun j hj => ?_
        exact radial_bound_ideal D J hJ (by positivity : 0 ≤ 9 * n * B) hf
          (LocalPolar.node_unit n j) (a := fun w => a w * polarKernel D n j w)
          (fun k hk => polar_kernel_bound D J hn hj hb (h k hk))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, card_range]
        exact (mul_le_mul_of_nonneg_right hd'
          (by positivity : 0 ≤ 9 * n * B * (1 + L * Real.sqrt ((J.absNorm : ℝ) * Y)))).trans_eq
          (by ring)

private theorem smooth_disk_saving_ideal (D : ℕ) [NeZero D] (J : Ideal (𝓞 (ImagQuad D)))
    (hJ : J ≠ 0) (E Jexp : ℕ) :
    ∀ᶠ X : ℝ in atTop,
      ∀ Y : ℕ, (Y : ℝ) ≤ X →
      ∀ u : ℕ, 0 < u → (u : ℝ) ≤ Real.log X ^ E →
      ∀ g : 𝓞 (ImagQuad D) → ℂ, PeriodicIdealWeight D u g →
      ∀ L : ℝ, 0 ≤ L → L * Real.sqrt ((J.absNorm : ℝ) * X) ≤ Real.log X ^ E →
      ∀ F : ℂ → ℂ, PolarTest F L →
      ‖∑ w ∈ idealElemBall D J Y,
        ((ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) * g w) *
          F (emb w (imagQuadPlace D))‖ ≤ X / Real.log X ^ Jexp := by
  obtain ⟨Ccard, hCcard, hcard⟩ := idealElemBall_card_bound D J hJ
  let P := E + (Jexp + 1) + 1
  let H := P * 2 + E + (Jexp + 1)
  have hlog_big : ∀ᶠ X : ℝ in atTop, max 8 (3 * Ccard + 90) ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlog_big,
    periodic_disk_saving_ideal D J hJ (P + 1) H] with X hX1 hlbig hh
  intro Y hYX u hu huX g hg L hL hLX F hF
  have hX0 : 0 < X := zero_lt_one.trans hX1
  have hl0 : 0 < Real.log X := Real.log_pos hX1
  have hl8 : 8 ≤ Real.log X := (le_max_left _ _).trans hlbig
  have hlC : 3 * Ccard + 90 ≤ Real.log X := (le_max_right _ _).trans hlbig
  have hl1 : 1 ≤ Real.log X := by linarith
  let n := ⌈Real.log X ^ (E + (Jexp + 1))⌉₊
  have hn : Real.log X ^ (E + (Jexp + 1)) ≤ n := Nat.le_ceil _
  have hpos : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hn' : (n : ℝ) ≤ Real.log X ^ P := by
    unfold P; rw [pow_succ]
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log X ^ (E + (Jexp + 1)))
    unfold n
    nlinarith only [hceil, one_le_pow₀ hl1 (n := E + (Jexp + 1)),
      mul_le_mul_of_nonneg_left (by linarith : 2 ≤ Real.log X)
        (by positivity : 0 ≤ Real.log X ^ (E + (Jexp + 1)))]
  have hu'' : (u : ℝ) ≤ Real.log X ^ (P + 1) :=
    huX.trans (pow_le_pow_right₀ hl1 (by unfold P; omega : E ≤ P + 1))
  have ha_le (w : 𝓞 (ImagQuad D)) :
      ‖(ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) * g w‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_intCast]
    exact (mul_le_of_le_one_right (by positivity) (hg.1 w)).trans
      (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one)
  have hpolar := polar_bound_ideal D J hJ hcard hpos hL (by positivity : 0 ≤ X / Real.log X ^ H)
    hF ha_le (fun k hk m hm => by
      have htrans : LocalPolar.trans (idealElemBall D J k)
            (fun w => (ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) * g w)
            (formUnitDir D) m =
          ∑ w ∈ idealElemBall D J k,
            (ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) *
              imagQuadMode D m (emb w) * g w := by
        unfold LocalPolar.trans
        refine sum_congr rfl fun w _ => ?_
        rw [formUnitDir_zpow D w m]; ring
      rw [htrans]
      have hm' : |(m : ℝ)| ≤ Real.log X ^ (P + 1) := by
        have h1 : |(m : ℝ)| ≤ 4 * n := by
          obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
          exact_mod_cast abs_le.mpr ⟨hm1, hm2⟩
        rw [pow_succ]
        exact h1.trans (by rw [mul_comm]; gcongr; linarith)
      exact hh k ((Nat.cast_le.mpr hk).trans hYX) u hu hu'' m hm' g hg)
  refine hpolar.trans ?_
  have hLY : L * Real.sqrt ((J.absNorm : ℝ) * Y) ≤ Real.log X ^ E :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hYX (Nat.cast_nonneg _))) hL).trans hLX
  have h1E : 1 ≤ Real.log X ^ E := one_le_pow₀ hl1
  have h1LY : 1 + L * Real.sqrt ((J.absNorm : ℝ) * Y) ≤ 2 * Real.log X ^ E := by linarith
  calc
    3 * Ccard * Y * (L * Real.sqrt ((J.absNorm : ℝ) * Y)) / n +
        45 * (n : ℝ) ^ 2 * (X / Real.log X ^ H) * (1 + L * Real.sqrt ((J.absNorm : ℝ) * Y))
        ≤ 3 * Ccard * X * Real.log X ^ E / Real.log X ^ (E + (Jexp + 1)) +
          45 * (Real.log X ^ P) ^ 2 * (X / Real.log X ^ H) * (2 * Real.log X ^ E) := by gcongr
    _ = (3 * Ccard + 90) * (X / Real.log X ^ (Jexp + 1)) := by
        unfold H
        rw [pow_add _ E, pow_add _ (P * 2 + E), pow_add _ (P * 2), pow_mul]
        field_simp; ring
    _ ≤ Real.log X * (X / Real.log X ^ (Jexp + 1)) := by gcongr
    _ = X / Real.log X ^ Jexp := by rw [pow_succ]; field_simp

private theorem annulus_saving_ideal (D : ℕ) [NeZero D] (J : Ideal (𝓞 (ImagQuad D)))
    (hJ : J ≠ 0) (E Jexp : ℕ) :
    ∀ᶠ X : ℝ in atTop,
      ∀ Y Z : ℕ, (Y : ℝ) ≤ X →
      ∀ u : ℕ, 0 < u → (u : ℝ) ≤ Real.log X ^ E →
      ∀ g : 𝓞 (ImagQuad D) → ℂ, PeriodicIdealWeight D u g →
      ∀ L : ℝ, 0 ≤ L → L * Real.sqrt ((J.absNorm : ℝ) * X) ≤ Real.log X ^ E →
      ∀ F : ℂ → ℂ, PolarTest F L →
      ‖∑ w ∈ (idealElemBall D J Y).filter (fun w => Z < nrm w / J.absNorm),
        ((ArithmeticFunction.moebius (nrm w / J.absNorm) : ℂ) * g w) *
          F (emb w (imagQuadPlace D))‖ ≤ X / Real.log X ^ Jexp := by
  have hlog2 : ∀ᶠ X : ℝ in atTop, (2 : ℝ) ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlog2,
    smooth_disk_saving_ideal D J hJ E (Jexp + 1)] with X hX1 hl2 he
  intro Y Z hYX u hu huX g hg L hL hLX F hF
  have hl0 : 0 < Real.log X := Real.log_pos hX1
  have hX0 : 0 < X := zero_lt_one.trans hX1
  have hJp : 0 < J.absNorm := CMGold.absNorm_pos hJ
  have hsub : idealElemBall D J (min Y Z) ⊆ idealElemBall D J Y := by
    intro w hw
    have hwb := (mem_idealElemBall D).mp hw
    exact (mem_idealElemBall D).mpr ⟨hwb.1, hwb.2.1, hwb.2.2.trans (Nat.mul_le_mul_left _ (min_le_left Y Z))⟩
  have hs : (idealElemBall D J Y).filter (fun w => Z < nrm w / J.absNorm) =
      idealElemBall D J Y \ idealElemBall D J (min Y Z) := by
    ext w
    simp only [Finset.mem_sdiff, mem_filter, mem_idealElemBall D]
    constructor
    · rintro ⟨⟨hw0, hwJ, hwn⟩, hgt⟩
      refine ⟨⟨hw0, hwJ, hwn⟩, ?_⟩
      rintro ⟨_, _, hle⟩
      have hJdvd : J.absNorm ∣ nrm w := by
        rw [← absNorm_spanI]
        exact Ideal.absNorm.map_dvd (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr hwJ))
      have hle' : J.absNorm * (nrm w / J.absNorm) ≤ J.absNorm * Z := by
        rw [Nat.mul_div_cancel' hJdvd]
        exact hle.trans (Nat.mul_le_mul_left _ (min_le_right Y Z))
      exact hgt.not_ge (Nat.le_of_mul_le_mul_left hle' hJp)
    · rintro ⟨⟨hw0, hwJ, hwn⟩, hnot⟩
      refine ⟨⟨hw0, hwJ, hwn⟩, ?_⟩
      by_contra hle
      push_neg at hle
      have hJdvd : J.absNorm ∣ nrm w := by
        rw [← absNorm_spanI]
        exact Ideal.absNorm.map_dvd (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr hwJ))
      have hle_Z : nrm w ≤ J.absNorm * Z := by
        rw [← Nat.mul_div_cancel' hJdvd]; exact Nat.mul_le_mul_left _ hle
      have hle_min : nrm w ≤ J.absNorm * min Y Z := by
        rcases le_total Y Z with h | h
        · rwa [min_eq_left h]
        · rwa [min_eq_right h]
      exact hnot ⟨hw0, hwJ, hle_min⟩
  rw [hs, sum_sdiff_eq_sub hsub]
  refine (norm_sub_le _ _).trans ((add_le_add
    (he Y hYX u hu huX g hg L hL hLX F hF)
    (he (min Y Z) ((Nat.cast_le.mpr (min_le_left Y Z)).trans hYX) u hu huX g hg L hL hLX F hF)).trans ?_)
  rw [pow_succ]; field_simp; linarith

/-! ### Section 2: Target definition mobiusBandForm and main theorem band_saving_form -/

private def formWave (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

private lemma formWave_add (x y : ℝ) : formWave (x + y) = formWave x * formWave y := by
  rw [formWave, formWave, formWave, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma formWave_unit (x : ℝ) : ‖formWave x‖ = 1 := by
  have heq : 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [formWave, heq, Complex.norm_exp_ofReal_mul_I]

private lemma formWave_int (n : ℤ) : formWave (n : ℝ) = 1 := by
  rw [formWave, Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]

private lemma formWave_lip (x y : ℝ) : ‖formWave x - formWave y‖ ≤ 2 * Real.pi * |x - y| := by
  have h : formWave x - formWave y = formWave y * (formWave (x - y) - 1) := by
    rw [mul_sub, ← formWave_add, mul_one, add_sub_cancel]
  rw [h, norm_mul, formWave_unit, one_mul]
  have he : formWave (x - y) = Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) := by
    unfold formWave; push_cast; congr 1; ring
  rw [he]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

private lemma linear_polarTest (x y : ℝ) :
    PolarTest (fun z : ℂ => formWave (z.re * x + z.im * y)) (2 * Real.pi * (|x| + |y|)) := by
  refine ⟨fun z => (formWave_unit _).le, fun z w => (formWave_lip _ _).trans ?_⟩
  rw [mul_assoc (2 * Real.pi), add_sub_add_comm, ← sub_mul, ← sub_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, ← Complex.sub_re, ← Complex.sub_im, add_mul, mul_comm |x|, mul_comm |y|]
  gcongr
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

def mobiusBandForm (a b : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ) (oddOnly : Bool) (lower upper : ℕ)
    (z : ℤ × ℤ) : ℂ :=
  let n := (quadForm A (vec2 z)).toNat
  if (oddOnly = true → Odd n ∧ n.Coprime (a * b)) ∧ lower < n ∧ n ≤ upper
  then (ArithmeticFunction.moebius n : ℂ) else 0

set_option maxHeartbeats 800000 in
theorem band_saving_form {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsReduced a b A)
    (hprim : Nat.gcd (A 0 0).natAbs (Nat.gcd (2 * (A 0 1).natAbs) (A 1 1).natAbs) = 1)
    (E J : ℕ) : ∀ᶠ Y : ℝ in Filter.atTop,
    ∀ oddOnly : Bool, ∀ lower upper : ℕ, (upper : ℝ) ≤ Y →
    ∀ u : ℕ, 0 < u → (u : ℝ) ≤ Real.log Y ^ E →
    ∀ r s : ℤ, ∀ x y : ℝ, |x| ≤ Real.log Y ^ E / Real.sqrt Y → |y| ≤ Real.log Y ^ E / Real.sqrt Y →
    ‖∑' z : ℤ × ℤ, mobiusBandForm a b A oddOnly lower upper z *
      Complex.exp (2 * Real.pi * Complex.I * ((z.1 : ℝ) * (r / (u : ℝ) + x) + (z.2 : ℝ) * (s / (u : ℝ) + y)))‖ ≤
      Y / Real.log Y ^ J := by
  haveI : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  let J_A : Ideal (𝓞 (ImagQuad (a * b))) := formIdeal ha hb A
  have hJ_A0 : J_A ≠ 0 := formIdeal_ne_zero ha hb hA hprim
  have hJ_Anorm : J_A.absNorm = (A 0 0).natAbs := formIdeal_absNorm ha hb hA hprim
  have hp_pos : 0 < (A 0 0).natAbs := Int.natAbs_pos.mpr hA.pos.ne'
  obtain ⟨ε, hε, hω⟩ := imagQuadPlace_emb_omega (a * b)
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  let m_A : ℕ := formLatIndex a b A
  have hm_A_pos : 0 < m_A := formLatIndex_pos ha hb hA
  let C_mod : ℝ := (m_A * (2 * (a * b)) : ℕ)
  let C_lip : ℝ := 2 * Real.pi * (1 / (A 0 0 : ℝ) + (1 + |(A 0 1 : ℝ)| / (A 0 0 : ℝ)) / Real.sqrt (a * b : ℕ)) *
      Real.sqrt ((J_A.absNorm : ℝ))
  have hlog_big : ∀ᶠ Y : ℝ in Filter.atTop, max C_mod (2 * C_lip) ≤ Real.log Y :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlog_big,
    annulus_saving_ideal (a * b) J_A hJ_A0 (E + 1) J] with Y hY1 hlbig hann
  intro oddOnly lower upper hupY u hu huY r s x y hx hy
  have hY0 : 0 < Y := zero_lt_one.trans hY1
  have hl0 : 0 < Real.log Y := Real.log_pos hY1
  have hsqrtY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
  -- Discrete weight on ℤ × ℤ
  let fDisc : ℤ × ℤ → ℂ := fun z =>
    let n := (quadForm A (vec2 z)).toNat
    (if (oddOnly = true → Odd n ∧ n.Coprime (a * b)) then (1 : ℂ) else 0) *
      formWave ((z.1 : ℝ) * (r / (u : ℝ)) + (z.2 : ℝ) * (s / (u : ℝ)))
  -- Lift fDisc to 𝓞 (ImagQuad (a*b))
  let g : 𝓞 (ImagQuad (a * b)) → ℂ := fun w =>
    if h : ∃ z : ℤ × ℤ, formEmbed ha hb A z = w then fDisc (Classical.choose h) else 0
  have hg_embed (z : ℤ × ℤ) : g (formEmbed ha hb A z) = fDisc z := by
    have hex : ∃ z' : ℤ × ℤ, formEmbed ha hb A z' = formEmbed ha hb A z := ⟨z, rfl⟩
    simp only [g, dif_pos hex]
    rw [formEmbed_injective ha hb hA (Classical.choose_spec hex)]
  -- Prove PeriodicIdealWeight D (m_A * (2 * (a * b) * u)) g
  let U : ℕ := m_A * (2 * (a * b) * u)
  have hU_pos : 0 < U := by unfold U; positivity
  have hg_per : PeriodicIdealWeight (a * b) U g := by
    refine ⟨fun w => ?_, fun w₁ w₂ hcong => ?_⟩
    · dsimp only [g]
      split_ifs
      · dsimp only [fDisc]
        rw [norm_mul, formWave_unit, mul_one]
        split_ifs <;> simp
      · simp
    · have hsub : w₁ - w₂ ∈ Ideal.span {(U : 𝓞 (ImagQuad (a * b)))} := Ideal.Quotient.eq.mp hcong
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hsub
      obtain ⟨v, hv⟩ := formLatIndex_mul_mem_range ha hb hA t
      have hdiff : w₁ - w₂ = formEmbed ha hb A
          (((2 * (a * b) * u : ℕ) : ℤ) * v.1, ((2 * (a * b) * u : ℕ) : ℤ) * v.2) := by
        rw [ht, formEmbed_smul, hv]
        unfold U m_A
        rw [Nat.cast_mul, Int.cast_natCast]
        ring
      have hshift_eq (z : ℤ × ℤ) :
          fDisc (z.1 + ((2 * (a * b) * u : ℕ) : ℤ) * v.1, z.2 + ((2 * (a * b) * u : ℕ) : ℤ) * v.2) =
            fDisc z := by
        let M : ℤ := (2 * (a * b) * u : ℕ)
        let z' : ℤ × ℤ := (z.1 + M * v.1, z.2 + M * v.2)
        have hq_mod : Int.ModEq (2 * (a * b) : ℤ) (quadForm A (vec2 z')) (quadForm A (vec2 z)) := by
          rw [quadForm_expand A hA.sym, quadForm_expand A hA.sym]
          simp only [vec2, Matrix.cons_val_zero, Matrix.cons_val_one, z']
          rw [Int.modEq_iff_dvd]
          have hM_dvd : (2 * (a * b) : ℤ) ∣ M := by
            refine ⟨(u : ℤ), ?_⟩
            dsimp only [M]; push_cast; ring
          obtain ⟨kM, hkM⟩ := hM_dvd
          rw [hkM]
          refine ⟨-(kM * (A 0 0 * (2 * z.1 * v.1 + 2 * (a * b) * kM * v.1 ^ 2) +
            2 * A 0 1 * (z.1 * v.2 + z.2 * v.1 + 2 * (a * b) * kM * v.1 * v.2) +
            A 1 1 * (2 * z.2 * v.2 + 2 * (a * b) * kM * v.2 ^ 2))), ?_⟩
          ring
        have hnat_mod : Nat.ModEq (2 * (a * b)) (quadForm A (vec2 z')).toNat (quadForm A (vec2 z)).toNat := by
          rw [← Int.natCast_modEq_iff]
          have h1 : ((quadForm A (vec2 z')).toNat : ℤ) = quadForm A (vec2 z') :=
            Int.toNat_of_nonneg (isReduced_nonneg hA _)
          have h2 : ((quadForm A (vec2 z)).toNat : ℤ) = quadForm A (vec2 z) :=
            Int.toNat_of_nonneg (isReduced_nonneg hA _)
          rw [h1, h2]
          simpa using hq_mod
        have hodd : Odd (quadForm A (vec2 z')).toNat ↔ Odd (quadForm A (vec2 z)).toNat := by
          have h2 : Nat.ModEq 2 (quadForm A (vec2 z')).toNat (quadForm A (vec2 z)).toNat :=
            hnat_mod.of_dvd (dvd_mul_right 2 (a * b))
          rw [Nat.odd_iff, Nat.odd_iff, h2]
        have hcop : (quadForm A (vec2 z')).toNat.Coprime (a * b) ↔
            (quadForm A (vec2 z)).toNat.Coprime (a * b) := by
          have hab' : Nat.ModEq (a * b) (quadForm A (vec2 z')).toNat (quadForm A (vec2 z)).toNat :=
            hnat_mod.of_dvd (dvd_mul_left (a * b) 2)
          rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one,
            Nat.gcd_comm _ (a * b), Nat.gcd_comm _ (a * b),
            Nat.gcd_rec (a * b), Nat.gcd_rec (a * b), hab']
        have hwave : formWave ((z'.1 : ℝ) * (r / (u : ℝ)) + (z'.2 : ℝ) * (s / (u : ℝ))) =
            formWave ((z.1 : ℝ) * (r / (u : ℝ)) + (z.2 : ℝ) * (s / (u : ℝ))) := by
          have hu' : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
          have harg : (z'.1 : ℝ) * (r / (u : ℝ)) + (z'.2 : ℝ) * (s / (u : ℝ)) =
              ((z.1 : ℝ) * (r / (u : ℝ)) + (z.2 : ℝ) * (s / (u : ℝ))) +
              (((2 * (a * b) : ℤ) * (v.1 * r + v.2 * s) : ℤ) : ℝ) := by
            dsimp only [z', M]
            push_cast
            field_simp
            ring
          rw [harg, formWave_add, formWave_int, mul_one]
        dsimp only [fDisc]
        change (if (oddOnly = true → Odd (quadForm A (vec2 z')).toNat ∧ (quadForm A (vec2 z')).toNat.Coprime (a * b)) then (1 : ℂ) else 0) *
            formWave ((z'.1 : ℝ) * (r / (u : ℝ)) + (z'.2 : ℝ) * (s / (u : ℝ))) = _
        rw [hwave]
        congr 1
        exact if_congr (by rw [hodd, hcop]) rfl rfl
      by_cases h2 : ∃ z : ℤ × ℤ, formEmbed ha hb A z = w₂
      · obtain ⟨z, rfl⟩ := h2
        have hw1 : w₁ = formEmbed ha hb A
            (z.1 + ((2 * (a * b) * u : ℕ) : ℤ) * v.1, z.2 + ((2 * (a * b) * u : ℕ) : ℤ) * v.2) := by
          rw [formEmbed_add ha hb A z (((2 * (a * b) * u : ℕ) : ℤ) * v.1, ((2 * (a * b) * u : ℕ) : ℤ) * v.2), ← hdiff]
          ring
        rw [hw1, hg_embed, hg_embed, hshift_eq z]
      · have h1 : ¬ ∃ z : ℤ × ℤ, formEmbed ha hb A z = w₁ := by
          rintro ⟨z, rfl⟩
          apply h2
          refine ⟨(z.1 - ((2 * (a * b) * u : ℕ) : ℤ) * v.1, z.2 - ((2 * (a * b) * u : ℕ) : ℤ) * v.2), ?_⟩
          have hsub' : formEmbed ha hb A
              (z.1 - ((2 * (a * b) * u : ℕ) : ℤ) * v.1, z.2 - ((2 * (a * b) * u : ℕ) : ℤ) * v.2) +
              formEmbed ha hb A (((2 * (a * b) * u : ℕ) : ℤ) * v.1, ((2 * (a * b) * u : ℕ) : ℤ) * v.2) =
              formEmbed ha hb A z := by
            rw [← formEmbed_add]; congr 1; ext <;> ring
          linear_combination hsub' + hdiff
        simp only [g, dif_neg h1, dif_neg h2]
  -- Smooth phase F on ℂ
  let x' : ℝ := x / (A 0 0 : ℝ)
  let y' : ℝ := ε * (y - (A 0 1 : ℝ) * x / (A 0 0 : ℝ)) / Real.sqrt (a * b : ℕ)
  let F : ℂ → ℂ := fun w => formWave (w.re * x' + w.im * y')
  have hF_eval (z : ℤ × ℤ) :
      F (emb (formEmbed ha hb A z) (imagQuadPlace (a * b))) =
        formWave ((z.1 : ℝ) * x + (z.2 : ℝ) * y) := by
    have hemb : emb (formEmbed ha hb A z) (imagQuadPlace (a * b)) =
        (((A 0 0 : ℝ) * (z.1 : ℝ) + (A 0 1 : ℝ) * (z.2 : ℝ) : ℝ) : ℂ) +
        Complex.I * ((ε * Real.sqrt (a * b : ℕ) * (z.2 : ℝ) : ℝ) : ℂ) := by
      simp only [formEmbed, emb_add, emb_mul, Pi.add_apply, Pi.mul_apply, hω]
      have hcast (n : ℤ) : emb (n : 𝓞 (ImagQuad (a * b))) (imagQuadPlace (a * b)) = (n : ℂ) := by simp [emb]
      simp only [hcast]
      push_cast; ring
    have hre : (emb (formEmbed ha hb A z) (imagQuadPlace (a * b))).re =
        (A 0 0 : ℝ) * (z.1 : ℝ) + (A 0 1 : ℝ) * (z.2 : ℝ) := by
      rw [hemb]; simp
    have him : (emb (formEmbed ha hb A z) (imagQuadPlace (a * b))).im =
        ε * Real.sqrt (a * b : ℕ) * (z.2 : ℝ) := by
      rw [hemb]; simp
    dsimp only [F]
    congr 1
    rw [hre, him]
    have hp0 : (A 0 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hA.pos.ne'
    have hsq0 : Real.sqrt (a * b : ℕ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos ha hb))).ne'
    dsimp only [x', y']
    have h1 : (ε * Real.sqrt (a * b : ℕ) * (z.2 : ℝ)) *
        (ε * (y - (A 0 1 : ℝ) * x / (A 0 0 : ℝ)) / Real.sqrt (a * b : ℕ)) =
        ε ^ 2 * (z.2 : ℝ) * (y - (A 0 1 : ℝ) * x / (A 0 0 : ℝ)) := by field_simp
    rw [h1, hε2, one_mul]
    field_simp
    ring
  -- Rewrite the tsum over ℤ × ℤ as the annulus sum over idealElemBall (a * b) J_A upper
  let S_ann := (idealElemBall (a * b) J_A upper).filter (fun w => lower < nrm w / J_A.absNorm)
  have htsum_eq : (∑' z : ℤ × ℤ, mobiusBandForm a b A oddOnly lower upper z *
      Complex.exp (2 * Real.pi * Complex.I * ((z.1 : ℝ) * (r / (u : ℝ) + x) + (z.2 : ℝ) * (s / (u : ℝ) + y)))) =
      ∑ w ∈ S_ann, ((ArithmeticFunction.moebius (nrm w / J_A.absNorm) : ℂ) * g w) *
        F (emb w (imagQuadPlace (a * b))) := by
    let S_z : Finset (ℤ × ℤ) := S_ann.preimage (formEmbed ha hb A)
      ((formEmbed_injective ha hb hA).injOn)
    have hmem_Sz (z : ℤ × ℤ) : z ∈ S_z ↔
        lower < (quadForm A (vec2 z)).toNat ∧ (quadForm A (vec2 z)).toNat ≤ upper := by
      simp only [S_z, mem_preimage, S_ann, mem_filter, mem_idealElemBall (a * b), hJ_Anorm,
        nrm_formEmbed ha hb hA, Nat.mul_div_cancel_left _ hp_pos]
      constructor
      · rintro ⟨⟨_, _, hle⟩, hlt⟩
        exact ⟨hlt, Nat.le_of_mul_le_mul_left hle hp_pos⟩
      · rintro ⟨hlt, hle⟩
        have hpos : 0 < (quadForm A (vec2 z)).toNat := (Nat.zero_le _).trans_lt hlt
        have hw0 : formEmbed ha hb A z ≠ 0 := by
          intro h0
          have hn := nrm_formEmbed ha hb hA z
          have hn0 : nrm (0 : 𝓞 (ImagQuad (a * b))) = 0 := by simp [nrm]
          rw [h0, hn0] at hn
          have := Nat.mul_pos hp_pos hpos
          omega
        exact ⟨⟨hw0, formEmbed_mem_formIdeal ha hb A z, Nat.mul_le_mul_left _ hle⟩, hlt⟩
    rw [tsum_eq_sum (s := S_z) (fun z hz => by
      have hnot : ¬ (lower < (quadForm A (vec2 z)).toNat ∧ (quadForm A (vec2 z)).toNat ≤ upper) :=
        mt (hmem_Sz z).mpr hz
      simp only [mobiusBandForm]
      rw [if_neg (fun h => hnot ⟨h.2.1, h.2.2⟩), zero_mul])]
    have hsub_img : S_z.image (formEmbed ha hb A) ⊆ S_ann := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
      exact mem_preimage.mp hz
    symm
    rw [← sum_subset hsub_img (fun w _ hnot => by
      have hg0 : g w = 0 := by
        dsimp only [g]
        rw [dif_neg]
        rintro ⟨z, rfl⟩
        exact hnot (mem_image.mpr ⟨z, mem_preimage.mpr (by assumption), rfl⟩)
      rw [hg0, mul_zero, zero_mul])]
    rw [sum_image (fun z₁ _ z₂ _ h => formEmbed_injective ha hb hA h)]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨hlt, hle⟩ := (hmem_Sz z).mp hz
    rw [hJ_Anorm, nrm_formEmbed ha hb hA z, Nat.mul_div_cancel_left _ hp_pos,
      hg_embed z, hF_eval z]
    have hphase : (z.1 : ℝ) * (r / (u : ℝ) + x) + (z.2 : ℝ) * (s / (u : ℝ) + y) =
        ((z.1 : ℝ) * (r / (u : ℝ)) + (z.2 : ℝ) * (s / (u : ℝ))) + ((z.1 : ℝ) * x + (z.2 : ℝ) * y) := by
      ring
    have hcexp : Complex.exp (2 * Real.pi * Complex.I *
        ((z.1 : ℝ) * (r / (u : ℝ) + x) + (z.2 : ℝ) * (s / (u : ℝ) + y))) =
        formWave ((z.1 : ℝ) * (r / (u : ℝ) + x) + (z.2 : ℝ) * (s / (u : ℝ) + y)) := by
      unfold formWave; push_cast; rfl
    rw [hcexp, hphase, formWave_add]
    dsimp only [mobiusBandForm, fDisc]
    by_cases ho : oddOnly = true → Odd (quadForm A (vec2 z)).toNat ∧ (quadForm A (vec2 z)).toNat.Coprime (a * b)
    · rw [if_pos ho, if_pos ⟨ho, hlt, hle⟩, one_mul, mul_assoc, ← formWave_add, ← formWave_add]
    · rw [if_neg ho, if_neg (fun h => ho h.1)]; ring
  rw [htsum_eq]
  -- Apply annulus_saving_ideal
  have hU_le : (U : ℝ) ≤ Real.log Y ^ (E + 1) := by
    have hCmod_le : C_mod ≤ Real.log Y := (le_max_left _ _).trans hlbig
    have hUeq : (U : ℝ) = C_mod * (u : ℝ) := by
      unfold U C_mod; push_cast; ring
    rw [hUeq, pow_succ, mul_comm (Real.log Y ^ E)]
    exact mul_le_mul hCmod_le huY (Nat.cast_nonneg u) hl0.le
  let L_F : ℝ := 2 * Real.pi * (|x'| + |y'|)
  have hLF_le : L_F * Real.sqrt ((J_A.absNorm : ℝ) * Y) ≤ Real.log Y ^ (E + 1) := by
    have hp_r : (0 : ℝ) < A 0 0 := Int.cast_pos.mpr hA.pos
    have hsq_pos : 0 < Real.sqrt (a * b : ℕ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos ha hb))
    have hxy_le : |x'| + |y'| ≤
        (1 / (A 0 0 : ℝ) + (1 + |(A 0 1 : ℝ)| / (A 0 0 : ℝ)) / Real.sqrt (a * b : ℕ)) *
        (Real.log Y ^ E / Real.sqrt Y) := by
      have hx' : |x'| ≤ (1 / (A 0 0 : ℝ)) * (Real.log Y ^ E / Real.sqrt Y) := by
        dsimp only [x']
        rw [abs_div, abs_of_pos hp_r, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right hx hp_r.le
      have hy' : |y'| ≤ ((1 + |(A 0 1 : ℝ)| / (A 0 0 : ℝ)) / Real.sqrt (a * b : ℕ)) *
          (Real.log Y ^ E / Real.sqrt Y) := by
        dsimp only [y']
        rw [abs_div, abs_mul, hεabs, one_mul, abs_of_pos hsq_pos]
        have hnum : |y - (A 0 1 : ℝ) * x / (A 0 0 : ℝ)| ≤
            (1 + |(A 0 1 : ℝ)| / (A 0 0 : ℝ)) * (Real.log Y ^ E / Real.sqrt Y) := by
          refine (abs_sub _ _).trans ?_
          rw [abs_div, abs_mul, abs_of_pos hp_r, mul_div_right_comm]
          have h1 : |(A 0 1 : ℝ)| / (A 0 0 : ℝ) * |x| ≤
              |(A 0 1 : ℝ)| / (A 0 0 : ℝ) * (Real.log Y ^ E / Real.sqrt Y) :=
            mul_le_mul_of_nonneg_left hx (by positivity)
          linarith
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hnum hsq_pos.le
      linarith
    have hClip_le : C_lip ≤ Real.log Y := by
      have h1 : 2 * C_lip ≤ Real.log Y := (le_max_right _ _).trans hlbig
      have h2 : 0 ≤ C_lip := by unfold C_lip; positivity
      linarith
    calc
      L_F * Real.sqrt ((J_A.absNorm : ℝ) * Y)
          = 2 * Real.pi * (|x'| + |y'|) * (Real.sqrt (J_A.absNorm : ℝ) * Real.sqrt Y) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _)]
      _ ≤ 2 * Real.pi * ((1 / (A 0 0 : ℝ) + (1 + |(A 0 1 : ℝ)| / (A 0 0 : ℝ)) / Real.sqrt (a * b : ℕ)) *
            (Real.log Y ^ E / Real.sqrt Y)) * (Real.sqrt (J_A.absNorm : ℝ) * Real.sqrt Y) := by
        gcongr
      _ = C_lip * Real.log Y ^ E := by
        unfold C_lip
        field_simp [hsqrtY.ne']
      _ ≤ Real.log Y * Real.log Y ^ E := mul_le_mul_of_nonneg_right hClip_le (by positivity)
      _ = Real.log Y ^ (E + 1) := by rw [pow_succ, mul_comm]
  exact hann upper lower hupY U hU_pos hU_le g hg_per L_F (by unfold L_F; positivity) hLF_le F
    (linear_polarTest x' y')

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux