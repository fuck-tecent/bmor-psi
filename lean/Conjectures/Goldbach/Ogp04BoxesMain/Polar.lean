import Conjectures.Goldbach.Ogp04BoxesMain.Base
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianLargeSieve

/- Cofactor -/
/- Distance lemmas for the final cofactor in the annular estimate. -/
namespace B2
open B3 GaussianChen Finset Real
open scoped Classical
noncomputable section
def loss (X : ℝ) (F : G → ℂ) :=
  (∑ p ∈ gPrimeBall ⌊X⌋₊, (1 - (F p).re)/(gnorm p : ℝ))/4

lemma tail :
    ∃ C : ℝ, 0 < C ∧ ∀ k n : ℕ, 1 ≤ k → k ≤ n → n+1 ≤ (k+1)^2 →
    ∑ p ∈ gPrimeBall n \ gPrimeBall k, (1:ℝ) / gnorm p ≤ 4*C := by
  obtain ⟨C,hC,hm⟩ := gMertens_sum_inv_error
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨log 2 + C / log 2,by positivity,?_⟩
  intro k n hk hn hs
  have hi : (2:ℝ) ≤ (↑(k+1:ℕ):ℝ) := by exact_mod_cast (by omega : 2 ≤ k+1)
  have hw := log_le_log (by norm_num) hi
  have hz := log_le_log (by positivity : (0:ℝ) < (n+1:ℕ))
    (show (↑(n+1:ℕ):ℝ) ≤ (↑(k+1:ℕ):ℝ)^2 by exact_mod_cast hs)
  rw [log_pow,Nat.cast_ofNat] at hz
  have hv := log_le_log (by positivity : (0:ℝ) < (k+1:ℕ)) (by exact_mod_cast
    (show k+1 ≤ n+1 by omega) : (↑(k+1:ℕ):ℝ) ≤ (n+1:ℕ))
  have ht : log (log (n+1:ℕ) / log (k+1:ℕ)) ≤ log 2 :=
    log_le_log (div_pos (by linarith) (by linarith)) ((div_le_iff₀ (by linarith)).mpr hz)
  have hu := (abs_le.mp (hm (k+1) (n+1) (by omega) (by omega))).2
  have hu' : C / log (k+1:ℕ) ≤ C / log 2 := by gcongr
  let F (p : G) := if k+1 ≤ gnorm p then (1:ℝ) / gnorm p else 0
  have he : gPrimeBall n \ gPrimeBall k = (gPrimeBall n).filter (fun p => k+1 ≤ gnorm p) := by
    ext p
    simp only [mem_sdiff,mem_filter,mem_gPrimeBall]
    by_cases h : Prime p <;> simp [h]
  rw [he,sum_filter]
  change ∑ p ∈ gPrimeBall n, F p ≤ _
  rw [sum_gPrimeBall_eq_sum_units_primary]
  have hb (u) (h : u ∈ gUnits) :
      ∑ p ∈ gPrimaryPrimes n, F (u*p) ≤ log 2 + C / log 2 := by
    have he' : ∑ p ∈ gPrimaryPrimes n, F (u*p) =
        ∑ p ∈ gPrimeAnnulus (k+1) (n+1), (1:ℝ) / gnorm p := by
      simp only [gPrimeAnnulus,Nat.add_sub_cancel,sum_filter,F,gnorm_mul,
        gnorm_unit ((mem_gUnits_iff u).mp h),one_mul]
    rw [he']
    linarith
  exact (sum_le_sum hb).trans_eq (by rw [sum_const,nsmul_eq_mul,card_gUnits]; norm_num)

theorem damped :
    ∃ C : ℝ, 0 < C ∧ ∀ (X x : ℝ), 3 ≤ X → √X ≤ x → x ≤ X →
    ∀ (F : G → ℂ), (∀ p, ‖F p‖ ≤ 1) → ∀ (a : G → ℝ), (∀ p, a p ∈ Set.Icc (0:ℝ) 1) →
    loss X F / 2 - C ≤ loss x (fun p => a p * F p) := by
  obtain ⟨C,hC,ht⟩ := tail
  refine ⟨C,hC,?_⟩
  intro X x hX hx hx' F hf a ha
  have hx0 : 1 ≤ x := le_trans (one_le_sqrt.mpr (by linarith : 1 ≤ X)) hx
  have hk : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx0
  have hn := Nat.floor_mono hx'
  have hw : ⌊X⌋₊+1 ≤ (⌊x⌋₊+1)^2 := by
    have h := hx.trans_lt (Nat.lt_floor_add_one x)
    have hi : (⌊X⌋₊:ℝ) < (↑(⌊x⌋₊+1:ℕ):ℝ)^2 := by
      push_cast
      nlinarith [Real.sq_sqrt (show 0 ≤ X by linarith),Real.sqrt_nonneg X,
        Nat.floor_le (show 0 ≤ X by linarith)]
    exact_mod_cast hi
  have hs : gPrimeBall ⌊x⌋₊ ⊆ gPrimeBall ⌊X⌋₊ := fun p hp =>
    mem_gPrimeBall.mpr ⟨(mem_gPrimeBall.mp hp).1,(mem_gPrimeBall.mp hp).2.trans hn⟩
  let T (p : G) := (1-(F p).re)/(gnorm p : ℝ)
  have hr : ∑ p ∈ gPrimeBall ⌊X⌋₊ \ gPrimeBall ⌊x⌋₊, T p ≤ 2 * (4*C) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ht _ _ hk hn hw) (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp
      ((Complex.abs_re_le_norm (F p)).trans (hf p))).1]) (by positivity)
  have hd : ∑ p ∈ gPrimeBall ⌊x⌋₊, T p ≤
      2 * ∑ p ∈ gPrimeBall ⌊x⌋₊, (1-((a p:ℂ)*F p).re)/(gnorm p:ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    rw [← mul_div_assoc,Complex.re_ofReal_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    obtain ⟨h1,h2⟩ := abs_le.mp ((Complex.abs_re_le_norm (F p)).trans (hf p))
    nlinarith [(ha p).1,(ha p).2]
  unfold loss
  change (∑ p ∈ gPrimeBall ⌊X⌋₊, T p) / 4 / 2 - C ≤ _
  rw [← sum_sdiff hs]
  linarith
end
end B2

namespace B2
open B3 GaussianChen Finset Real
open scoped Classical
noncomputable section

def arch (m : ℤ) (t : ℝ) (p : G) :=
  Complex.exp (Complex.I * (↑((m:ℝ)*Complex.arg (g p) + t*log (N p)) : ℂ))

def radial (X L H : ℝ) := L^30*√X/√H

lemma undo {q : G} (hq : q ≠ 0) (χ : GaussianChar q) {X : ℝ} (hx : 0 ≤ X)
    (f : G → ℂ) (j : ℕ) (m : ℤ) (t v : ℝ) :
    twistLoss X f j (gCharEval χ⁻¹) (-((j:ℤ)+m)) (v-t) =
      loss X (fun p => f p * gCharEval χ p * arch m (t-v) p) := by
  have he (p : G) : N p = (gnorm p:ℝ) := by
    rw [← Int.cast_natCast,gnorm_coe_int]; rfl
  have hi (p : G) : p ∈ gPrimeBall ⌊X⌋₊ ↔ Prime p ∧ N p ≤ X := by
    rw [mem_gPrimeBall,he,Nat.le_floor_iff hx]
  unfold twistLoss loss
  rw [tsum_eq_sum (s := gPrimeBall ⌊X⌋₊) (fun p h => ite_eq_right (mt (hi p).mpr h))]
  congr 1
  apply sum_congr rfl
  intro p hp
  rw [ite_eq_left ((hi p).mp hp),← he]
  have hχ : star (gCharEval χ⁻¹ p) = gCharEval χ p := by
    change starRingEnd ℂ (χ⁻¹ (gModMk q p)) = _
    rw [star_gChar_apply hq,inv_inv]
    rfl
  have ht : -Complex.I * (((j:ℝ) + (-((j:ℤ)+m))) * Complex.arg (GaussianInt.toComplex p) +
      (v-t)*log (N p)) = Complex.I *
        (↑((m:ℝ)*Complex.arg (g p) + (t-v)*log (N p)) : ℂ) := by
    unfold g
    push_cast
    ring
  rw [hχ]
  dsimp only [arch]
  push_cast at ht ⊢
  rw [ht]

lemma limits {X L H : ℝ} {j : ℕ} {m : ℤ} {t v : ℝ}
    (hj : j < 4) (hlg : 1 ≤ log X) (hm : (|m|:ℝ) ≤ radial X L H)
    (ht : |t| ≤ radial X L H) (hv : |v| ≤ log X) :
    (|(-((j:ℤ)+m))|:ℝ) ≤ bandwidth X L H ∧ |v-t| ≤ bandwidth X L H := by
  have hj' : (j:ℝ) < 4 := by exact_mod_cast hj
  have hW : 0 ≤ radial X L H := (abs_nonneg t).trans ht
  have hM : bandwidth X L H = 2*radial X L H + 10*log X := by
    unfold bandwidth radial; ring
  have hk : (|(-((j:ℤ)+m))|:ℝ) ≤ bandwidth X L H := by
    rw [hM]
    push_cast
    rw [abs_neg]
    have hab := abs_add_le (j:ℝ) (m:ℝ)
    have hnj : |(j:ℝ)| = (j:ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [hnj] at hab
    linarith only [hab,hW,hm,hj',hlg]
  have hv' : |v-t| ≤ bandwidth X L H := by
    rw [hM]; linarith only [hlg,hW,hv,ht,abs_sub v t]
  exact ⟨hk,hv'⟩

lemma character_ok {q e : G} (χ : GaussianChar q) (k : ℤ)
    (hu : gCharEval χ e * g e ^ k = 1) : gCharEval χ⁻¹ e * g e ^ (-k) = 1 := by
  unfold gCharEval at hu ⊢
  rw [MulChar.inv_apply_eq_inv',zpow_neg,← mul_inv,hu,inv_one]

lemma half_score {L d C : ℝ} (hd : 40*log L ≤ d) : 20*log L-C ≤ d/2-C := by linarith


lemma raw {X L H : ℝ} {f : G → ℂ} {q : G} {j : ℕ}
    (χ : GaussianChar q) (m : ℤ) (t v : ℝ)
    (hX : 0 ≤ X) (hlg : 1 ≤ log X) (hj : j < 4) (hq : q ≠ 0) :
    (∀ (k : ℤ) (u : ℝ), (|k|:ℝ) ≤ bandwidth X L H → |u| ≤ bandwidth X L H →
      (∀ e : G, IsUnit e → gCharEval χ⁻¹ e * g e ^ k = 1) →
      40*log L ≤ twistLoss X f j (gCharEval χ⁻¹) k u) →
    (∀ e : G, IsUnit e → gCharEval χ e * g e ^ ((j:ℤ)+m) = 1) →
    (|m|:ℝ) ≤ radial X L H → |t| ≤ radial X L H → |v| ≤ log X →
    40*log L ≤ loss X (fun p => f p * gCharEval χ p * arch m (t-v) p) := by
  intro htest hu hm ht hv
  have hh := limits (m := m) (L := L) (H := H) (t := t) (v := v) hj hlg hm ht hv
  exact (htest (-((j:ℤ)+m)) (v-t) (by push_cast; exact hh.1) hh.2
    (fun e he => character_ok χ ((j:ℤ)+m) (hu e he))).trans_eq (undo hq χ hX f j m t v)

lemma good_norm {q : G} (hq : q ≠ 0) (χ : GaussianChar q)
    {f : G → ℂ} (hf : Mult f) (m : ℤ) (t : ℝ) (p : G) :
    ‖f p * gCharEval χ p * arch m t p‖ ≤ 1 := by
  have he : ‖arch m t p‖ = 1 := by simp [arch,Complex.norm_exp]
  rw [norm_mul,he,mul_one,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg (f p))
    (norm_gCharEval_le_one hq χ p)).trans (hf.2.1 p)

theorem cofactor_loss :
    ∃ C : ℝ, 0 < C ∧ ∀ {X L H x : ℝ} {f : G → ℂ} {q : G} {j : ℕ}
      (χ : GaussianChar q) (m : ℤ) (t v : ℝ),
    Scales X L H → 2 ≤ L → 1 ≤ log X → √X ≤ x → x ≤ X →
    Mult f → j < 4 → q ≠ 0 →
    (∀ (k : ℤ) (u : ℝ), (|k|:ℝ) ≤ bandwidth X L H → |u| ≤ bandwidth X L H →
      (∀ e : G, IsUnit e → gCharEval χ⁻¹ e * g e ^ k = 1) →
      40*log L ≤ twistLoss X f j (gCharEval χ⁻¹) k u) →
    (∀ e : G, IsUnit e → gCharEval χ e * g e ^ ((j:ℤ)+m) = 1) →
    (|m|:ℝ) ≤ radial X L H → |t| ≤ radial X L H → |v| ≤ log X →
    ∀ a : G → ℝ, (∀ p, a p ∈ Set.Icc (0:ℝ) 1) →
      20*log L - C ≤ loss x (fun p => a p * (f p * gCharEval χ p * arch m (t-v) p)) := by
  obtain ⟨C,hC,hd⟩ := damped
  refine ⟨C,hC,?_⟩
  intro X L H x f q j χ m t v hs _hl hlg hx hx' hf hj hq htest hu hm ht hv a ha
  have hX : 0 ≤ X := (show (0:ℝ) ≤ 3 by norm_num).trans hs.1
  have hd' := raw (X := X) (L := L) (H := H) (f := f) (j := j) χ m t v hX hlg hj hq htest hu hm ht hv
  exact (half_score (C := C) hd').trans (hd X x hs.1 hx hx'
    (fun p => f p * gCharEval χ p * arch m (t-v) p) (good_norm hq χ hf m (t-v)) a ha)
end
end B2

/- Kernel -/
noncomputable section
namespace B2.Polar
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
end B2.Polar
end

/- KernelBound -/
noncomputable section
namespace B2.Polar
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
end B2.Polar
end

/- Tensor -/
noncomputable section
namespace B2.Polar
open Finset
variable {α : Type*}

def grid (n : ℕ) := range (dim n) ×ˢ range (dim n)
def K2 (n : ℕ) (z u : ℂ) (p : ℕ × ℕ) := K n z p.1 * K n u p.2
def sep (n : ℕ) (z u : ℂ) (p : ℕ × ℕ) := ‖z - node n p.1‖ + ‖u - node n p.2‖
def energy (n : ℕ) (s : Finset α) (a z u : α → ℂ) :=
  ∑ m ∈ modes n, ∑ l ∈ modes n, ‖∑ w ∈ s, a w * z w ^ m * u w ^ l‖^2

lemma K2_mass (n : ℕ) {z u : ℂ} (hz : ‖z‖ = 1) (hu : ‖u‖ = 1) :
    ∑ p ∈ grid n, K2 n z u p = mass n ^ 2 := by
  rw [grid,sum_product]
  simp only [K2,← mul_sum,K_mass n hu,← sum_mul,K_mass n hz,sq]

lemma K2_error {n : ℕ} (hn : 0 < n) {z u : ℂ} (hz : ‖z‖ = 1) (hu : ‖u‖ = 1) :
    ∑ p ∈ grid n, K2 n z u p * sep n z u p ≤ 6*mass n ^ 2/n := by
  rw [grid,sum_product]
  have h (j k : ℕ) : K2 n z u (j,k) * sep n z u (j,k) =
      (K n z j * ‖z-node n j‖) * K n u k + K n z j * (K n u k * ‖u-node n k‖) := by
    unfold K2 sep; dsimp; ring
  simp only [h,sum_add_distrib,← mul_sum,← sum_mul,K_mass n hz,K_mass n hu]
  have hm := (mass_pos hn).le
  exact (add_le_add (mul_le_mul_of_nonneg_right (K_error hn hz) hm)
    (mul_le_mul_of_nonneg_left (K_error hn hu) hm)).trans_eq (by ring)

def conv (n : ℕ) (s : Finset α) (a z u : α → ℂ) (p : ℕ × ℕ) :=
  ∑ w ∈ s, a w * (K2 n (z w) (u w) p:ℂ)

theorem conv_sq (n : ℕ) (s : Finset α) (a z u : α → ℂ)
    (hz : ∀ w ∈ s, ‖z w‖ = 1) (hu : ∀ w ∈ s, ‖u w‖ = 1) :
    ∑ p ∈ grid n, ‖conv n s a z u p‖^2 ≤
      (dim n * E n ^ 2)^2 * energy n s a z u := by
  let r := range (dim n)
  let b (k) (w) := a w * (K n (u w) k:ℂ)
  have h (j k) : conv n s a z u (j,k) = ∑ w ∈ s, b k w * (K n (z w) j:ℂ) := by
    apply sum_congr rfl
    intro w _
    simp only [K2,b,Complex.ofReal_mul]; ring
  have h' (m) (k) : trans s (b k) z m = ∑ w ∈ s, (a w * z w ^ m) * (K n (u w) k:ℂ) := by
    apply sum_congr rfl
    intro w _
    unfold b
    ring
  rw [grid,sum_product,sum_comm]
  simp_rw [h]
  refine (sum_le_sum (s:=r) fun k _ => K_energy n s (b k) z hz).trans ?_
  rw [← mul_sum,sum_comm]
  simp_rw [h']
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=modes n) fun m _ =>
    K_energy n s (fun w => a w * z w ^ m) u hu) (by positivity : 0 ≤ (dim n:ℝ) * E n^2)).trans_eq ?_
  rw [← mul_sum,sq (dim n * E n ^ 2)]
  simp only [trans,energy,mul_assoc]

lemma conv_le (n : ℕ) (s : Finset α) (a z u : α → ℂ)
    (hz : ∀ w ∈ s, ‖z w‖ = 1) (hu : ∀ w ∈ s, ‖u w‖ = 1) {T : ℝ} (ht : 0 ≤ T)
    (he : energy n s a z u ≤ T ^ 2) :
    ∑ p ∈ grid n, ‖conv n s a z u p‖ ≤ mass n ^ 2 * T := by
  apply le_of_sq_le_sq _ (by positivity)
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  refine (mul_le_mul_of_nonneg_left ((conv_sq n s a z u hz hu).trans
    (mul_le_mul_of_nonneg_left he (sq_nonneg _))) (Nat.cast_nonneg _)).trans_eq ?_
  simp only [grid,card_product,card_range,Nat.cast_mul,mass]
  ring

lemma approx {n : ℕ} (hn : 0 < n) {s : Finset α} (hne : s.Nonempty) (V z u : α → ℂ)
    (hz : ∀ w ∈ s, ‖z w‖ = 1) (hu : ∀ w ∈ s, ‖u w‖ = 1)
    (hv : ∀ w ∈ s, ‖V w‖ ≤ 1) {D : ℝ} (hd : 0 ≤ D)
    (hl : ∀ w ∈ s, ∀ y ∈ s, ‖V w - V y‖ ≤ D*(‖z w-z y‖ + ‖u w-u y‖)) :
    ∃ b : ℕ × ℕ → ℂ, (∀ p, ‖b p‖ ≤ 1) ∧ ∀ w ∈ s,
      ‖(mass n:ℂ)^2 * V w - ∑ p ∈ grid n, (K2 n (z w) (u w) p:ℂ) * b p‖ ≤
      mass n^2*(12*D/n) := by
  choose y hy hy' using (fun p => exists_min_image s (fun w => sep n (z w) (u w) p) hne)
  refine ⟨fun p => V (y p),fun p => hv _ (hy p),?_⟩
  intro w hw
  have hh (p : ℕ × ℕ) :
      ‖V w - V (y p)‖ ≤ 2*D*sep n (z w) (u w) p := by
    refine (hl _ hw _ (hy p)).trans ?_
    rw [mul_comm 2,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hd
    have h := hy' p w hw
    dsimp [sep] at h ⊢
    have ht (a b c : ℂ) : ‖a-b‖ ≤ ‖a-c‖ + ‖b-c‖ := by
      simpa only [sub_sub_sub_cancel_right] using norm_sub_le (a-c) (b-c)
    linarith only [h,ht (z w) (z (y p)) (node n p.1),ht (u w) (u (y p)) (node n p.2)]
  have he : (mass n : ℂ)^2 = ∑ p ∈ grid n, (K2 n (z w) (u w) p:ℂ) := by
    rw [← Complex.ofReal_sum,K2_mass n (hz w hw) (hu w hw),Complex.ofReal_pow]
  rw [he,sum_mul,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (K2_error hn (hz w hw) (hu w hw))
    (by positivity : 0 ≤ 2*D)).trans_eq (by ring))
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  have hk : 0 ≤ K2 n (z w) (u w) p := mul_nonneg (K_nn _ _ _) (K_nn _ _ _)
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hk]
  exact (mul_le_mul_of_nonneg_left (hh p) hk).trans_eq (by ring)
end B2.Polar
end

/- PolarTest -/
noncomputable section
namespace B2.Polar
open Finset Real B3
variable {α : Type*}

theorem testing {n : ℕ} (hn : 0 < n) (s : Finset α) (a V z u : α → ℂ)
    (hz : ∀ w ∈ s, ‖z w‖ = 1) (hu : ∀ w ∈ s, ‖u w‖ = 1)
    (hv : ∀ w ∈ s, ‖V w‖ ≤ 1) {D : ℝ} (hd : 0 ≤ D)
    (hl : ∀ w ∈ s, ∀ y ∈ s, ‖V w - V y‖ ≤ D*(‖z w-z y‖ + ‖u w-u y‖))
    {T : ℝ} (ht : 0 ≤ T) (he : energy n s a z u ≤ T^2) :
    ‖∑ w ∈ s, a w * V w‖ ≤ T + (∑ w ∈ s, ‖a w‖)*(12*D/n) := by
  rcases s.eq_empty_or_nonempty with h|h
  · simpa [h] using ht
  obtain ⟨b,hb,hv'⟩ := approx hn h V z u hz hu hv hd hl
  let M := mass n ^ 2
  let W w := ∑ p ∈ grid n, (K2 n (z w) (u w) p:ℂ) * b p
  let S := ∑ w ∈ s, a w * W w
  have hs : ‖S‖ ≤ M*T := by
    have h1 : S = ∑ p ∈ grid n, conv n s a z u p * b p := by
      simp only [S,W,mul_sum,conv,sum_mul,mul_assoc]
      exact sum_comm
    rw [h1]
    refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (conv_le n s a z u hz hu ht he))
    intro p _
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb p)
  have hm : 0 < M := pow_pos (mass_pos hn) _
  apply (mul_le_mul_iff_right₀ hm).mp
  have h2 (v : ℂ) : M * ‖v‖ = ‖(mass n:ℂ)^2 * v‖ := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mass_pos hn)]
  rw [h2, mul_add]
  refine (norm_le_norm_sub_add _ S).trans ?_
  rw [add_comm (M*T)]
  apply add_le_add _ hs
  unfold S
  rw [mul_sum,← sum_sub_distrib,mul_left_comm M, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro w hw
  rw [mul_left_comm ((mass n:ℂ)^2),← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (hv' w hw) (norm_nonneg _)

def rot (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)
lemma rot_norm (t : ℝ) : ‖rot t‖ = 1 := by simp [rot,Complex.norm_exp]

lemma chord_log {t v : ℝ} (h : |t-v| ≤ 2) :
    |t-v| ≤ 2*‖rot t - rot v‖ := by
  let s := (t-v)/(2*π)
  have hp : 0 < 2*π := by positivity
  have h0 : round s = 0 := by
    rw [round_eq_zero_iff]
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    exact ⟨(le_div_iff₀ hp).mpr (by linarith [pi_gt_three]),
      (div_lt_iff₀ hp).mpr (by linarith [pi_gt_three])⟩
  have h1 : phase s = rot t / rot v := by
    have he : 2*π*s = t-v := mul_div_cancel₀ _ hp.ne'
    rw [phase,rot,rot,← Complex.exp_sub]
    congr 1
    calc
      _ = ((2*π*s:ℝ):ℂ)*Complex.I := by push_cast; ring
      _ = _ := by rw [he]; push_cast; ring
  have h2 := chord s
  rw [h0,Int.cast_zero,sub_zero,h1,div_sub_one (norm_ne_zero_iff.mp (by rw [rot_norm]; simp)),
    norm_div,rot_norm,div_one] at h2
  have h3 : |t-v| = (2*π)*|s| := by
    unfold s
    rw [abs_div,abs_of_pos hp,mul_div_cancel₀ _ hp.ne']
  nlinarith only [h3,h2,mul_le_mul_of_nonneg_right pi_le_four (abs_nonneg s)]

lemma log_dist {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ R) (hb' : b ≤ R) :
    |a-b| ≤ R * |log a - log b| := by
  have h (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hx' : x ≤ R) :
      x-y ≤ R * |log x-log y| := by
    have he := log_le_sub_one_of_pos (div_pos hy hx)
    rw [log_div hy.ne' hx.ne',le_sub_iff_add_le,le_div_iff₀ hx] at he
    nlinarith only [he,mul_le_mul_of_nonneg_right (le_abs_self (log x-log y)) hx.le,
      mul_le_mul_of_nonneg_right hx' (abs_nonneg (log x-log y))]
  have h' := h b a hb ha hb'
  rw [abs_sub_comm,← neg_sub a b] at h'
  exact abs_le.mpr ⟨neg_le.mp h', h a b ha hb ha'⟩

def theta (w : G) := rot (Complex.arg (g w))
def radius (w : G) := rot (log ‖g w‖)
def shell (x : ℝ) (w : G) := x/2 ≤ ‖g w‖^2 ∧ ‖g w‖^2 ≤ 2*x

lemma shell_size {x : ℝ} (hx : 0 < x) {w : G} (hw : shell x w) :
    0 < ‖g w‖ ∧ √x/2 ≤ ‖g w‖ ∧ ‖g w‖ ≤ 2*√x := by
  obtain ⟨h1,h2⟩ := hw
  have h3 := sq_sqrt hx.le
  have h4 := sqrt_pos.mpr hx
  have h5 := norm_nonneg (g w)
  constructor
  · nlinarith
  constructor <;> nlinarith

lemma close_log {x : ℝ} (hx : 0 < x) {w y : G} (hw : shell x w) (hy : shell x y) :
    log ‖g w‖ - log ‖g y‖ ≤ 2 := by
  have h1 := shell_size hx hw
  have h2 := shell_size hx hy
  rw [← log_div h1.1.ne' h2.1.ne']
  have h3 : ‖g w‖ / ‖g y‖ ≤ 2 := by
    rw [div_le_iff₀ h2.1]
    nlinarith [hw.2,hy.1,h1.1,h2.1]
  exact (log_le_log (div_pos h1.1 h2.1) h3).trans (by linarith [log_two_lt_d9])

lemma polar_lip {x : ℝ} (hx : 0 < x) {w y : G} (hw : shell x w) (hy : shell x y) :
    ‖g w-g y‖ ≤ 4*√x*(‖theta w - theta y‖ + ‖radius w - radius y‖) := by
  have h1 := shell_size hx hw
  have h2 := shell_size hx hy
  have h3 : |log ‖g w‖ - log ‖g y‖| ≤ 2 :=
    abs_sub_le_iff.mpr ⟨close_log hx hw hy,close_log hx hy hw⟩
  have h4 : |‖g w‖ - ‖g y‖| ≤ 2*√x*(2*‖radius w - radius y‖) :=
    (log_dist h1.1 h2.1 h1.2.2 h2.2.2).trans (mul_le_mul_of_nonneg_left (chord_log h3) (by positivity))
  have h5 (p : G) : (‖g p‖:ℂ) * theta p = g p := Complex.norm_mul_exp_arg_mul_I _
  have h6 : g w-g y = (‖g w‖:ℂ)*(theta w-theta y) + ((‖g w‖-‖g y‖:ℝ):ℂ)*theta y := by
    push_cast
    rw [mul_sub,sub_mul,h5,h5]
    ring
  rw [h6]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),show ‖theta y‖ = 1 from rot_norm _,mul_one]
  nlinarith only [h4,mul_le_mul_of_nonneg_right (show ‖g w‖ ≤ 4*√x by
    linarith [h1.2.2,sqrt_nonneg x]) (norm_nonneg (theta w - theta y))]
end B2.Polar
end

/- Discrete -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

def support (x L : ℝ) : Finset G := (active (band L) (2*√x)).filter (shell x)

lemma support_iff {x L : ℝ} (hx : 0 < x) {w : G} :
    w ∈ support x L ↔ shell x w ∧ hits (band L) w ≠ ∅ := by
  simp only [support,active,mem_filter,B3.mem_ball]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨(shell_size hx h.1).2.2,h.2⟩,h.1⟩⟩

lemma support_card {x L : ℝ} (hx : 0 < x) : ((support x L).card:ℝ) ≤ 64*x := by
  rcases (support x L).eq_empty_or_nonempty with h|⟨w,hw⟩
  · rw [h,card_empty,Nat.cast_zero]; positivity
  have h1 := shell_size hx ((support_iff hx).mp hw).1
  have h0 : w ≠ 0 := by intro he; simp [he] at h1
  have h2 : support x L ⊆ B3.ball (2*√x) := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  refine le_trans (Nat.cast_le.mpr (card_le_card h2)) ?_
  refine (card_ball ((one_le_g h0).trans h1.2.2)).trans_eq ?_
  rw [mul_pow,sq_sqrt hx.le]
  ring

def phi (b : ℝ → ℂ) (x : ℝ) (w : G) :=
  b (‖g w‖^2/x) - b (‖g w‖^2/(x/2))
lemma phi_zero {x : ℝ} (hx : 0 < x) {b : ℝ → ℂ} (hb : Cutoff b) {w : G}
    (hw : ¬shell x w) : phi b x w = 0 := by
  unfold phi
  by_cases h : ‖g w‖^2 < x/2
  · rw [hb.2.1 _ ((div_le_one hx).mpr (by linarith)),
      hb.2.1 _ ((div_le_one (by positivity : 0 < x/2)).mpr h.le),sub_self]
  · have h2 := lt_of_not_ge (fun H => hw ⟨le_of_not_gt h,H⟩)
    rw [hb.2.2 _ ((le_div_iff₀ hx).mpr h2.le),
      hb.2.2 _ ((le_div_iff₀ (by positivity : 0 < x/2)).mpr (by linarith)),sub_self]

def cf {q : G} (χ : GaussianChar q) (f : G → ℂ) (b : ℝ → ℂ) (x : ℝ) (w : G) :=
  gCharEval χ w * f w * phi b x w

lemma cf_norm {x : ℝ} {q : G} (hq : q ≠ 0) (χ : GaussianChar q)
    {f : G → ℂ} (hf : Mult f) {b : ℝ → ℂ} (hb : Cutoff b) (w : G) :
    ‖cf χ f b x w‖ ≤ 2 := by
  unfold cf phi
  rw [norm_mul,norm_mul]
  have h := (mul_le_of_le_one_left (norm_nonneg (f w))
    (norm_gCharEval_le_one hq χ w)).trans (hf.2.1 w)
  exact (mul_le_of_le_one_left (norm_nonneg _) h).trans
    ((norm_sub_le _ _).trans ((add_le_add (hb.1 _) (hb.1 _)).trans_eq (by norm_num)))

lemma cf_sum {x L : ℝ} (hx : 0 < x) {q : G} (hq : q ≠ 0) (χ : GaussianChar q)
    {f : G → ℂ} (hf : Mult f) {b : ℝ → ℂ} (hb : Cutoff b) :
    ∑ w ∈ support x L, ‖cf χ f b x w‖ ≤ 128*x := by
  refine (sum_le_card_nsmul _ _ 2 (fun w _ => cf_norm hq χ hf hb w)).trans ?_
  rw [nsmul_eq_mul]
  linarith [support_card (L := L) hx]

theorem restrict_piece {x L B k R : ℝ} (hx : 0 < x) {q : G} (χ : GaussianChar q)
    (f : G → ℂ) {b : ℝ → ℂ} (hb : Cutoff b) {V : ℂ → ℂ} (hv : Test B k R V) :
    let A := piece (active (band L) (B*R)) (fun w => gCharEval χ w*(f w*V (g w))) b
    A x - A (x/2) = ∑ w ∈ support x L, cf χ f b x w * V (g w) := by
  dsimp only [piece]
  rw [← sum_sub_distrib]
  let s := active (band L) (B*R)
  let t := support x L
  let F (w : G) := cf χ f b x w * V (g w)
  have h1 : ∑ w ∈ s, F w = ∑ w ∈ s ∪ t, F w := by
    apply sum_subset subset_union_left
    intro w hw h
    have ht := (support_iff hx).mp ((mem_union.mp hw).resolve_left h)
    have h' : B*R < ‖g w‖ := lt_of_not_ge fun he => h (mem_filter.mpr ⟨B3.mem_ball.mpr he,ht.2⟩)
    simp [F,hv.2.1 _ h']
  have h2 : ∑ w ∈ t, F w = ∑ w ∈ s ∪ t, F w := by
    apply sum_subset subset_union_right
    intro w hw h
    have hs := (mem_filter.mp ((mem_union.mp hw).resolve_right h)).2
    have h' : ¬shell x w := fun he => h ((support_iff hx).mpr ⟨he,hs⟩)
    simp [F,cf,phi_zero hx hb h']
  refine Eq.trans ?_ (h1.trans h2.symm)
  apply sum_congr rfl
  intro w _
  unfold F cf phi
  ring

lemma arch_eq (w : G) (m l : ℤ) :
    arch m ((l:ℝ)/2) w = theta w ^ m * radius w ^ l := by
  have hN : N w = ‖g w‖^2 := normG w
  unfold arch theta radius rot
  rw [hN,log_pow,← Complex.exp_int_mul,← Complex.exp_int_mul,← Complex.exp_add]
  congr 1
  push_cast
  ring

def spectrum (n : ℕ) (x L : ℝ) (a : G → ℂ) :=
  ∑ m ∈ modes n, ∑ l ∈ modes n,
    ‖∑ w ∈ support x L, a w * arch m ((l:ℝ)/2) w‖^2

lemma spectrum_eq (n : ℕ) (x L : ℝ) (a : G → ℂ) :
    spectrum n x L a = energy n (support x L) a theta radius := by
  simp only [spectrum,energy,arch_eq,mul_assoc]

def Discrete : Prop :=
  ∃ b : ℝ → ℂ, Cutoff b ∧ ∀ B : ℝ, 1 ≤ B →
    ∃ C L₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧
    ∀ (X L H x : ℝ) (f : G → ℂ) (j : ℕ) (q : G) (χ : GaussianChar q) (n : ℕ),
    Scales X L H → Mult f → UnitsOK f j → L₀ ≤ L → X/L^26 < x → x ≤ B^2*X →
    1 ≤ N q → N q ≤ L^4 →
    (∀ (m : ℤ) (t : ℝ), (|m|:ℝ) ≤ bandwidth X L H → |t| ≤ bandwidth X L H →
      (∀ u : G, IsUnit u → gCharEval χ⁻¹ u * g u ^ m = 1) →
      40*log L ≤ twistLoss X f j (gCharEval χ⁻¹) m t) →
    0 < n → 4*(n:ℝ) ≤ radial X L H →
    spectrum n x L (cf χ f b x) ≤ (C*x/L^13)^2
end B2.Polar
end

/- Transfer -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen

lemma grid_choice {X L H : ℝ} (hs : Scales X L H) (hl : 2 ≤ L) :
    ∃ n : ℕ, 0 < n ∧ L^17*√X/√H ≤ n ∧ 4*(n:ℝ) ≤ radial X L H := by
  have hL : 1 ≤ L := by linarith
  have hH := (exp_pos _).trans_le hs.2.2.1
  have hX := hH.trans_le hs.2.2.2
  let y := L^17*√X/√H
  have hy : 1 ≤ y := by
    apply (one_le_div (by positivity : 0 < √H)).mpr
    exact (sqrt_le_sqrt hs.2.2.2).trans (le_mul_of_one_le_left (sqrt_nonneg _)
      (one_le_pow₀ hL))
  have hy' : 0 < y := by linarith
  refine ⟨⌈y⌉₊, Nat.ceil_pos.mpr hy', Nat.le_ceil _, ?_⟩
  have hpow : 8 ≤ L^13 := by
    exact le_trans (by norm_num : (8:ℝ) ≤ 2^13) (pow_le_pow_left₀ (by norm_num) hl _)
  have hr : radial X L H = L^13*y := by
    unfold radial y
    ring
  rw [hr]
  exact (show 4*(⌈y⌉₊:ℝ) ≤ 8*y by linarith [Nat.ceil_lt_add_one hy'.le]).trans
    (mul_le_mul_of_nonneg_right hpow hy'.le)

lemma choose_lip {X L H x K B : ℝ} (hs : Scales X L H) (hl : 2 ≤ L)
    (hx : 0 < x) (hk : 0 < K) {U : ℂ → ℂ} (hu : Test B (K*L^4*√X/√H/√x) (√X) U)
    {n : ℕ} (hn : 0 < n) (hn' : L^17*√X/√H ≤ n) :
    ∃ D : ℝ, 0 ≤ D ∧ 12*D/n ≤ 48*K/L^13 ∧
    ∀ w ∈ support x L, ∀ y ∈ support x L, ‖U (g w) - U (g y)‖ ≤
      D*(‖theta w-theta y‖ + ‖radius w-radius y‖) := by
  have hH := (exp_pos _).trans_le hs.2.2.1
  have hX := hH.trans_le hs.2.2.2
  have hL : 0 < L := by linarith
  let D := K*L^4*√X/√H/√x*(4*√x)
  refine ⟨D,by unfold D; positivity,?_,?_⟩
  · rw [div_le_div_iff₀ (by positivity : 0 < (n:ℝ)) (by positivity : 0 < L^13)]
    calc
      _ = 48*K*(L^17*√X/√H) := by
        unfold D
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hn' (by positivity)
  · intro w hw y hy
    refine (hu.2.2 _ _).trans ?_
    unfold D
    rw [mul_assoc _ (4*√x)]
    exact mul_le_mul_of_nonneg_left (polar_lip hx ((support_iff hx).mp hw).1
      ((support_iff hx).mp hy).1) (by positivity)

theorem annular_of_discrete (hd : Discrete) : B2.Annular := by
  obtain ⟨b,hb,hd⟩ := hd
  refine ⟨b,hb,?_⟩
  intro B K hB hK
  obtain ⟨C,T,hC,hT,hsp⟩ := hd B hB
  refine ⟨C+6144*K,T,by positivity,hT,?_⟩
  intro X L H x f j q χ U hs hf hj hL hx hbx hq hq' ht hu
  have hl := hT.trans hL
  have hl' : 0 < L := by linarith
  have hX : 0 < X := by linarith [hs.1]
  have hx' := (show 0 < X/L^26 by positivity).trans hx
  have hqn : q ≠ 0 := by intro he; norm_num [N,he,Zsqrtd.norm_zero] at hq
  obtain ⟨n,hn,hn',hr⟩ := grid_choice hs hl
  obtain ⟨D,hD,hd',hv⟩ := choose_lip hs hl hx' hK hu hn hn'
  have he := hsp X L H x f j q χ n hs hf hj hL hx hbx hq hq' ht hn hr
  rw [spectrum_eq] at he
  have h := testing hn (support x L) (cf χ f b x) (fun w => U (g w)) theta radius
    (fun _ _ => rot_norm _) (fun _ _ => rot_norm _) (fun _ _ => hu.1 _) hD hv
    (by positivity : 0 ≤ C*x/L^13) he
  dsimp only
  rw [restrict_piece hx' χ f hb hu]
  refine h.trans ?_
  exact (add_le_add (le_refl (C*x/L^13))
    (mul_le_mul (cf_sum (L:=L) hx' hqn χ hf hb) hd' (by positivity) (by positivity))).trans_eq
    (by ring)

end B2.Polar

theorem boxes_of_discrete (hd : B2.Polar.Discrete) :
(by
  classical
  exact
    let N := fun z : GaussianInt => (Zsqrtd.norm z : ℝ)
    let ι := GaussianInt.toComplex
    let B := fun f : GaussianInt → ℂ => f 0 = 0 ∧ (∀ z, ‖f z‖ ≤ 1) ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → IsCoprime x y → f (x*y) = f x*f y
    let J := fun (f : GaussianInt → ℂ) (j : ℕ) => (f = 0 ∧ j = 0) ∨ (j < 4 ∧ ∀ u, IsUnit u → f u = ι u ^ j)
    let D := fun (X Q M T : ℝ) (f : GaussianInt → ℂ) (j : ℕ) =>
     sInf {s : ℝ | ∃ (q : GaussianInt) (χ : GaussianInt → ℂ) (m : ℤ) (t : ℝ),
      1 ≤ N q ∧ N q ≤ Q ∧ (|m| : ℝ) ≤ M ∧ |t| ≤ T ∧
      (∀ a b, q ∣ a-b → χ a = χ b) ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧
      (∀ a, ¬ IsCoprime a q → χ a = 0) ∧ (∀ u, IsUnit u → χ u * ι u ^ m = 1) ∧
      s = (∑' z : GaussianInt, if Prime z ∧ N z ≤ X then
       (1-(f z * star (χ z) * Complex.exp (-Complex.I * (((j : ℝ)+m)*Complex.arg (ι z) + t*Real.log (N z)))).re)/N z else 0)/4}
    ∀ U : Set ℂ, Bornology.IsBounded U → MeasurableSet U → MeasureTheory.volume U = 1 →
    (∃ s : Finset (ℝ → ℂ), (∀ f ∈ s, ∃ k, LipschitzWith k f) ∧ frontier U ⊆ ⋃ f ∈ s, f '' Set.Icc 0 1) →
    ∃ C L₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧ ∀ (X L H : ℝ) (f : GaussianInt → ℂ) (j : ℕ) (γ : ℂ),
    3 ≤ X → B f → J f j → L₀ ≤ L → L ≤ Real.log X ^ (1/100000 : ℝ) → Real.exp (L^(0.995 : ℝ)) ≤ H → H ≤ X →
    let Y := Real.sqrt H
    let R := Real.sqrt X
    let M := 2*L^30*R/Y+10*Real.log X
    40*Real.log L ≤ D X (if γ = 0 then 1 else L^4) M M f j →
    let A := fun v : ℂ => (∑' z : GaussianInt, if (ι z-v)/(Y : ℂ) ∈ U then f z * Complex.exp (2*Real.pi*Complex.I*(γ*ι z).re) else 0)/H
    (∫ v in Metric.closedBall (0 : ℂ) R, ‖A v‖) ≤ Real.pi * X * C * L^(-0.91 : ℝ)) := by
  exact B2.boxes_of_annular (B2.Polar.annular_of_discrete hd)
end

/- Hybrid -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped ComplexConjugate Classical

def phase2 (z k : G) := arch k.re ((k.im:ℝ)/2) z

def coord (z : G) : ℝ × ℝ := (Complex.arg (g z)/(2*π), -log ‖g z‖/(2*π))

lemma phase2_eq (z k : G) :
    phase2 z k = B3.phase ((k.re:ℝ) * (coord z).1 - (k.im:ℝ)*(coord z).2) := by
  simp only [phase2,arch,show N z = ‖g z‖^2 from normG z,log_pow,coord,B3.phase]
  congr 1
  push_cast
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  field_simp
  ring

lemma phase_unit_frac (t : ℝ) : B3.phase (t/(2*π)) = rot t := by
  unfold rot B3.phase
  congr 1
  push_cast
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  field_simp

lemma phase_wrap (s t : ℝ) (m : ℤ) :
    ‖B3.phase s - B3.phase t‖ ≤ 8 * |s-t-(m:ℝ)| := by
  let v := s-t-(m:ℝ)
  have he : B3.phase (m:ℝ) = 1 := by
    rw [B3.phase,Complex.ofReal_intCast,mul_comm,Complex.exp_int_mul_two_pi_mul_I]
  have h1 : B3.phase s - B3.phase t = (B3.phase v-1)*B3.phase t := by
    have h' : s = v + (m:ℝ) + t := by unfold v; ring
    calc
      _ = B3.phase (v + (m:ℝ) + t) - B3.phase t := by rw [← h']
      _ = _ := by rw [phase_add,phase_add,he]; ring
  rw [h1,norm_mul,nphase,mul_one]
  have h2 : B3.phase v = Complex.exp (Complex.I * ((2*π*v:ℝ):ℂ)) := by
    unfold B3.phase; push_cast; congr 1; ring
  rw [h2]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  exact mul_le_mul_of_nonneg_right (by linarith [pi_le_four]) (abs_nonneg _)

lemma coord_sep {x : ℝ} (hx : 0 < x) {w y : G} (hw : shell x w) (hy : shell x y)
    (hne : w ≠ y) (m l : ℤ) :
    1/(64*√x) ≤ max |(coord w).1-(coord y).1-(m:ℝ)| |(coord w).2-(coord y).2-(l:ℝ)| := by
  let d := max |(coord w).1-(coord y).1-(m:ℝ)| |(coord w).2-(coord y).2-(l:ℝ)|
  have h1 : ‖theta w-theta y‖ ≤ 8*d := by
    have h := phase_wrap (coord w).1 (coord y).1 m
    rw [show B3.phase (coord w).1 = theta w from phase_unit_frac _,
      show B3.phase (coord y).1 = theta y from phase_unit_frac _] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  have h2 : ‖radius w-radius y‖ ≤ 8*d := by
    have h := phase_wrap (log ‖g w‖/(2*π)) (log ‖g y‖/(2*π)) (-l)
    rw [phase_unit_frac,phase_unit_frac] at h
    refine h.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (le_max_right _ _)) (by norm_num))
    dsimp [coord]
    push_cast
    rw [← abs_neg (-log ‖g w‖ / (2*π) - -log ‖g y‖ / (2*π) - l)]
    exact le_of_eq (congrArg abs (by ring))
  have h3 := one_le_g (sub_ne_zero.mpr hne)
  rw [map_sub] at h3
  rw [div_le_iff₀ (by positivity : 0 < 64*√x)]
  exact h3.trans ((polar_lip hx hw hy).trans
    ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ 4*√x)).trans_eq (by ring)))

lemma hybrid_dual {x : ℝ} (hx : 1 ≤ x) {s : Finset G} (hs : ∀ w ∈ s, shell x w)
    {M : ℕ} (hM : 1 ≤ M) {t : Finset G} (ht : ∀ k ∈ t, gnorm k ≤ M) (b : G → ℂ) :
    ∑ w ∈ s, ‖∑ k ∈ t, b k * phase2 w k‖^2 ≤
      (16384*x + 7000*M) * ∑ k ∈ t, ‖b k‖^2 := by
  have hx' : 0 < x := by linarith
  have hδ : 1/(64*√x) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)]
    linarith [one_le_sqrt.mpr hx]
  have h := additive_large_sieve_2d s coord (by positivity : 0 < 1/(64*√x)) hδ
    (fun _ hw _ hy hne => coord_sep hx' (hs _ hw) (hs _ hy) hne) M hM t ht b
  have he : 4/(1/(64*√x))^2 = 16384*x := by
    rw [one_div,inv_pow,div_inv_eq_mul,mul_pow,sq_sqrt hx'.le]
    ring
  rw [he] at h
  simpa only [phase2_eq,B3.phase,gTrigPoly] using h

lemma duality {ι κ : Type*} (s : Finset ι) (t : Finset κ) (F : ι → κ → ℂ) (a : ι → ℂ)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ b : κ → ℂ, ∑ w ∈ s, ‖∑ k ∈ t, b k * F w k‖^2 ≤
      C * ∑ k ∈ t, ‖b k‖^2) :
    ∑ k ∈ t, ‖∑ w ∈ s, a w * F w k‖^2 ≤ C * ∑ w ∈ s, ‖a w‖^2 := by
  let b (k) := conj (∑ w ∈ s, a w * F w k)
  let B := ∑ k ∈ t, ‖∑ w ∈ s, a w * F w k‖^2
  let R w := ∑ k ∈ t, b k * F w k
  have h1 : (B:ℂ) = ∑ w ∈ s, a w * R w := by
    unfold B R
    simp only [Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    calc
      _ = ∑ k ∈ t, ∑ w ∈ s, a w * (b k * F w k) := by
        apply sum_congr rfl
        intro k _
        change (∑ w ∈ s, a w * F w k) * b k = _
        rw [sum_mul]
        apply sum_congr rfl
        intro w _
        ring
      _ = _ := by simp only [mul_sum]; exact sum_comm
  have h2 : ∑ w ∈ s, ‖R w‖^2 ≤ C * B := by
    simpa only [b,Complex.norm_conj] using h b
  have h3 : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  have h4 : B ≤ ∑ w ∈ s, ‖a w‖ * ‖R w‖ := by
    calc
      _ = ‖(B:ℂ)‖ := by simp [abs_of_nonneg h3]
      _ ≤ _ := by rw [h1]; simpa only [norm_mul] using norm_sum_le s (fun w => a w * R w)
  have h5 := (pow_le_pow_left₀ h3 h4 2).trans (sum_mul_sq_le_sq_mul_sq s _ _)
  have h6 := h5.trans (mul_le_mul_of_nonneg_left h2 (sum_nonneg fun _ _ => sq_nonneg _))
  by_cases hp : 0 < B
  · apply (mul_le_mul_iff_left₀ hp).mp
    rw [← sq]
    exact h6.trans_eq (by ring)
  · exact (le_of_not_gt hp).trans (mul_nonneg hc (sum_nonneg fun _ _ => sq_nonneg _))

theorem hybrid {x : ℝ} (hx : 1 ≤ x) {s : Finset G} (hs : ∀ w ∈ s, shell x w)
    {M : ℕ} (hM : 1 ≤ M) {t : Finset G} (ht : ∀ k ∈ t, gnorm k ≤ M) (a : G → ℂ) :
    ∑ k ∈ t, ‖∑ w ∈ s, a w * phase2 w k‖^2 ≤
      (16384*x + 7000*M) * ∑ w ∈ s, ‖a w‖^2 :=
  duality s t phase2 a (by positivity) (hybrid_dual hx hs hM ht)
end B2.Polar
end

/- Modes -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical
def rect (n : ℕ) : Finset G :=
  ((modes n) ×ˢ (modes n)).image (fun p => (⟨p.1,p.2⟩:G))
lemma rect_mem {k : G} {n : ℕ} : k ∈ rect n ↔ k.re ∈ modes n ∧ k.im ∈ modes n := by
  obtain ⟨m,l⟩ := k
  simp [rect]
lemma rect_abs {m : ℤ} {n : ℕ} (hm : m ∈ modes n) : |(m:ℝ)| ≤ 4*n := by
  rw [modes,mem_Icc] at hm
  rw [abs_le]
  exact_mod_cast hm
lemma rect_norm {k : G} {n : ℕ} (hk : k ∈ rect n) : gnorm k ≤ 32*n^2 := by
  obtain ⟨h1,h2⟩ := rect_mem.mp hk
  have h (m : ℤ) (hm : m ∈ modes n) : (m:ℝ)^2 ≤ (4*n:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (rect_abs hm) 2
  suffices (gnorm k : ℝ) ≤ 32*(n:ℝ)^2 by exact_mod_cast this
  rw [gnorm_eq_real]
  nlinarith only [h _ h1,h _ h2]
def poly2 (s : Finset G) (a : G → ℂ) (k : G) := ∑ w ∈ s, a w * phase2 w k
lemma spectrum_rect (n : ℕ) (x L : ℝ) (a : G → ℂ) :
    spectrum n x L a = ∑ k ∈ rect n, ‖poly2 (support x L) a k‖^2 := by
  rw [rect,sum_image (by
    intro p _ q _ he
    exact Prod.ext (congrArg Zsqrtd.re he) (congrArg Zsqrtd.im he)),sum_product]
  rfl

lemma phase2_mul {z w : G} (hz : z ≠ 0) (hw : w ≠ 0) (k : G) :
    phase2 (z*w) k = phase2 z k * phase2 w k := by
  have h1 : 0 < ‖g z‖ := lt_of_lt_of_le zero_lt_one (one_le_g hz)
  have h2 : 0 < ‖g w‖ := lt_of_lt_of_le zero_lt_one (one_le_g hw)
  have ht (y : G) : (‖g y‖:ℂ)*theta y = g y := Complex.norm_mul_exp_arg_mul_I _
  have hz' : theta (z*w) = theta z * theta w := by
    have hn : 0 < ‖g (z*w)‖ := by rw [map_mul,norm_mul]; positivity
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hn.ne')
    rw [ht,map_mul,norm_mul,Complex.ofReal_mul,mul_mul_mul_comm,ht,ht]
  have hr : radius (z*w) = radius z * radius w := by
    unfold radius rot
    rw [map_mul,norm_mul,log_mul h1.ne' h2.ne',Complex.ofReal_add,add_mul,Complex.exp_add]
  simp only [phase2,arch_eq,hz',hr,mul_zpow]
  ring

lemma phase2_unit {e : G} (he : IsUnit e) (k : G) :
    phase2 e k = g e ^ k.re := by
  have hn : ‖g e‖ = 1 := by
    have h := B2S.norm_g e
    rw [gnorm_unit he,Nat.cast_one] at h
    nlinarith [norm_nonneg (g e)]
  have ht : theta e = g e := by
    have h : (‖g e‖:ℂ) * theta e = g e := Complex.norm_mul_exp_arg_mul_I _
    simpa [hn] using h
  have hr : radius e = 1 := by simp [radius,hn,rot]
  simp only [phase2,arch_eq,ht,hr,one_zpow,mul_one]

lemma permute {e : G} (he : IsUnit e) {x L : ℝ} (hx : 0 < x) (w : G) :
    e*w ∈ support x L ↔ w ∈ support x L := by
  have hn : ‖g e‖^2 = 1 := by rw [← B2S.norm_g,gnorm_unit he,Nat.cast_one]
  have hh : hits (band L) (e*w) = hits (band L) w := by
    ext p
    simp only [hits,mem_filter]
    exact and_congr_right fun _ => he.dvd_mul_left
  rw [support_iff hx,support_iff hx,hh]
  simp only [shell,map_mul,norm_mul,mul_pow,hn,one_mul]

def admiss (q : G) (χ : GaussianChar q) (j : ℕ) (k : G) :=
  ∀ e : G, IsUnit e → gCharEval χ e * g e ^ ((j:ℤ)+k.re) = 1

lemma forbidden {x L : ℝ} (hx : 0 < x) {q : G} (χ : GaussianChar q) (b : ℝ → ℂ)
    {f : G → ℂ} (hf : Mult f) {j : ℕ} (hj : ∀ u, IsUnit u → f u = g u ^ j)
    {k : G} (hk : ¬admiss q χ j k) :
    poly2 (support x L) (cf χ f b x) k = 0 := by
  unfold admiss at hk
  push Not at hk
  obtain ⟨e,he,he'⟩ := hk
  let S := support x L
  let F w := cf χ f b x w * phase2 w k
  let c := gCharEval χ e * g e ^ ((j:ℤ)+k.re)
  have hm (w) (hw : w ∈ S) : F (e*w) = c * F w := by
    have hw' : w ≠ 0 := by
      have h := (shell_size hx ((support_iff hx).mp hw).1).1
      intro h0
      simp [h0] at h
    have hn : ‖g e‖^2 = 1 := by rw [← B2S.norm_g,gnorm_unit he,Nat.cast_one]
    have hge : g e ≠ 0 := norm_ne_zero_iff.mp (by intro h; simp [h] at hn)
    unfold F c cf phi
    rw [phase2_mul he.ne_zero hw',phase2_unit he,gCharEval_mul,
      hf.2.2 e w he.ne_zero hw' (by
        obtain ⟨u,rfl⟩ := he
        exact ⟨↑(u⁻¹),0,by simp⟩),hj _ he,zpow_add₀ hge,zpow_natCast]
    simp only [map_mul,norm_mul,mul_pow,hn,one_mul]
    ring
  have hsum : ∑ w ∈ S, F (e*w) = ∑ w ∈ S, F w := by
    apply sum_bij (fun w _ => e*w)
    · exact fun w hw => (permute he hx w).mpr hw
    · exact fun _ _ _ _ h => mul_left_cancel₀ he.ne_zero h
    · intro y hy
      obtain ⟨w,hw⟩ := (he.dvd : e ∣ y)
      exact ⟨w,(permute he hx w).mp (hw ▸ hy),hw.symm⟩
    · intros; rfl
  have h : (c-1)*∑ w ∈ S, F w = 0 := by
    rw [sub_mul,one_mul,mul_sum,← sum_congr rfl hm,hsum,sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr he')

lemma hybrid_rect {x : ℝ} (hx : 1 ≤ x) {s : Finset G} (hs : ∀ w ∈ s, shell x w)
    {n : ℕ} (hn : 0 < n) (hn' : 32*(n:ℝ)^2 ≤ x) {t : Finset G}
    (ht : t ⊆ rect n) (a : G → ℂ) :
    ∑ k ∈ t, ‖poly2 s a k‖^2 ≤ 24000*x * ∑ w ∈ s, ‖a w‖^2 := by
  refine (hybrid hx hs (M:=32*n^2) (Nat.succ_le_of_lt (by positivity)) (fun _ hk => rect_norm (ht hk)) a).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  push_cast
  linarith
end B2.Polar
end

/- Band -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical
def bucket (L : ℝ) (p : G) := ⌊log (N p) * L^16⌋₊
def blocks (L : ℝ) := range (⌊2*L^17⌋₊ + 1)
def start (L : ℝ) (i : ℕ) := exp ((i:ℝ) / L^16)
def short (L : ℝ) (i : ℕ) := (band L).filter (fun p => bucket L p = i)

lemma large {L : ℝ} (hl : exp 1000000 ≤ L) : 100 ≤ L := by
  linarith [add_one_le_exp 1000000]
lemma lower {L : ℝ} (hl : exp 1000000 ≤ L) : L^28 ≤ (cut L 0.05 : ℝ) := by
  have hl' := large hl
  have h0 : 0 < L := by linarith
  have he : 1000000 ≤ log L := by simpa only [log_exp] using log_le_log (exp_pos _) hl
  have h1 : 20000 ≤ L^(0.025:ℝ) := by
    rw [rpow_def_of_pos h0]
    linarith [add_one_le_exp (log L * 0.025)]
  have h2 := Real.log_le_rpow_div h0.le (by norm_num : (0:ℝ)<0.025)
  have h3 : L^(0.05:ℝ) = L^(0.025:ℝ) * L^(0.025:ℝ) := by
    rw [← rpow_add h0]; norm_num
  have h4 : 0 < (cut L 0.05 : ℝ) :=
    (exp_pos _).trans_le (Nat.le_ceil _)
  rw [← log_le_log_iff (by positivity) h4,log_pow]
  refine le_trans ?_ (cut_log (by linarith : 1 ≤ L) (by norm_num : (0:ℝ) ≤ 0.05)).1
  rw [h3]
  push_cast
  have h3' : 28*log L ≤ 20000 * L^(0.025:ℝ) := by
    norm_num at h2
    linarith only [h2,h1]
  exact h3'.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
lemma band_data {L : ℝ} {p : G} (hp : p ∈ band L) :
    IsPrimaryPrime p ∧ (cut L 0.05 : ℝ) ≤ N p ∧ N p ≤ (cut L 0.96 : ℝ) := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
  obtain ⟨h₃,h₄⟩ := mem_gPrimaryPrimes.mp h₁
  have he : N p = (gnorm p : ℝ) := (normG p).trans (B2S.norm_g p).symm
  rw [he]
  exact ⟨h₃,Nat.cast_le.mpr h₂,Nat.cast_le.mpr (h₄.trans (Nat.sub_le _ _))⟩

lemma band_primes (L : ℝ) : primeSet (band L) := by
  refine ⟨fun _ hp => (band_data hp).1.2,?_⟩
  intro p hp q hq hd
  exact by_contra fun he => primaryPrime_not_dvd_of_ne (band_data hq).1 (band_data hp).1 he hd

lemma band_mass {L : ℝ} (h : 2 ≤ L) :
    ∑ p ∈ band L, (1:ℝ)/N p ≤ 60*L := by
  have h0 : 1 ≤ L := by linarith
  have ht := (cut_log h0 (by norm_num : (0:ℝ) ≤ 0.96)).2
  have hle : L^(0.96:ℝ) ≤ L := by
    simpa using rpow_le_rpow_of_exponent_le h0 (by norm_num : (0.96:ℝ) ≤ 1)
  have hs : band L ⊆ gPrimaryBall (cut L 0.96) := by
    intro p hp
    have hn := (band_data hp).2.2
    rw [show N p = (gnorm p : ℝ) from (normG p).trans (B2S.norm_g p).symm] at hn
    exact mem_gPrimaryBall.mpr ⟨(band_data hp).1.1,Nat.cast_le.mp hn⟩
  have hc : 1 ≤ cut L 0.96 := Nat.ceil_pos.mpr (exp_pos _)
  refine le_trans ?_ ((sum_inv_gnorm_le hc).trans (by linarith))
  have hN (p : G) : N p = (gnorm p:ℝ) := (normG p).trans (B2S.norm_g p).symm
  simp_rw [hN]
  exact sum_le_sum_of_subset_of_nonneg hs fun p _ _ => by positivity

lemma index_mem {L : ℝ} (hl : 2 ≤ L) {p : G} (hp : p ∈ band L) :
    bucket L p ∈ blocks L := by
  have h1 : 1 ≤ L := by linarith
  have h0 : 0 < N p := by
    rw [show N p = ‖g p‖^2 from normG p]
    have h := one_le_g (band_data hp).1.2.ne_zero
    exact pow_pos (by linarith) _
  have hle : L^(0.96:ℝ) ≤ L := by
    simpa using rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.96:ℝ) ≤ 1)
  have hu := (log_le_log h0 (band_data hp).2.2).trans
    (cut_log h1 (by norm_num : (0:ℝ) ≤ 0.96)).2
  rw [blocks,mem_range,Nat.lt_succ_iff]
  exact Nat.floor_mono ((mul_le_mul_of_nonneg_right (show log (N p) ≤ 2*L by linarith)
    (by positivity : 0 ≤ L^16)).trans_eq (by ring))

lemma small_mesh {L : ℝ} (hl : 2 ≤ L) :
    exp (1/L^16) ≤ 1 + 2/L^16 ∧ 2/L^16 ≤ 1/4 := by
  have h : 8 ≤ L^16 := by
    exact (by norm_num : (8:ℝ) ≤ 2^16).trans (pow_le_pow_left₀ (by norm_num) hl _)
  have h0 : 0 < L := by linarith
  have h1 : 1/L^16 ≤ 1/8 := by gcongr
  have ht := exp_bound_div_one_sub_of_interval (by positivity : 0 ≤ 1/L^16) (by linarith)
  constructor
  · refine ht.trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1-1/L^16)]
    field_simp
    nlinarith
  · rw [div_le_iff₀ (by positivity : 0 < L^16)]; linarith

lemma start_bounds {L : ℝ} (hl : 2 ≤ L) {p : G} (hp : p ∈ band L) :
    let P := start L (bucket L p)
    1 ≤ P ∧ P ≤ N p ∧ N p ≤ (1+2/L^16)*P := by
  have h0 : 0 < L := by linarith
  have hN : 1 ≤ N p := by
    rw [show N p = ‖g p‖^2 from normG p]
    exact one_le_pow₀ (one_le_g (band_data hp).1.2.ne_zero)
  have hn : 0 < N p := by linarith
  refine ⟨one_le_exp_iff.mpr (by positivity),?_,?_⟩
  · rw [start,← le_log_iff_exp_le hn,div_le_iff₀ (by positivity : 0 < L^16)]
    exact Nat.floor_le (mul_nonneg (log_nonneg hN) (by positivity))
  · have he : log (N p) ≤ 1/L^16 + (bucket L p:ℝ)/L^16 := by
      rw [← add_div,le_div_iff₀ (by positivity : 0 < L^16),add_comm]
      exact (Nat.lt_floor_add_one _).le
    have ht := exp_le_exp.mpr he
    rw [exp_log hn,exp_add] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (small_mesh hl).1 (exp_pos _).le)

lemma blocks_card {L : ℝ} (h : 2 ≤ L) : ((blocks L).card:ℝ) ≤ 3*L^17 := by
  have h1 := one_le_pow₀ (by linarith : 1 ≤ L) (n:=17)
  rw [blocks,card_range,Nat.cast_add,Nat.cast_one]
  linarith [Nat.floor_le (by positivity : 0 ≤ 2*L^17)]
end B2.Polar
end

/- Model -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical
def bump (u : ℝ) : ℂ := ((max 0 (min 1 (5-4*u)) : ℝ):ℂ)
lemma bump_zero {u : ℝ} (hu : 5/4 ≤ u) : bump u = 0 := by
  have h : 5-4*u ≤ 0 := by linarith
  rw [bump,max_eq_left ((min_le_right _ _).trans h),Complex.ofReal_zero]
lemma cutoff : Cutoff bump := by
  refine ⟨?_,?_,fun _ h => bump_zero (by linarith)⟩
  · intro t
    rw [bump,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  · intro t ht
    rw [bump,min_eq_left (by linarith : 1 ≤ 5-4*t),max_eq_right zero_le_one,Complex.ofReal_one]
lemma bump_lip (u v : ℝ) : ‖bump u - bump v‖ ≤ 4*|u-v| := by
  rw [bump,bump,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have h (a b : ℝ) : max 0 (min 1 (5-4*a)) - max 0 (min 1 (5-4*b)) ≤ 4*|a-b| := by
    have h0 := abs_nonneg (a-b)
    have h1 := neg_le_abs (a-b)
    simp only [max_def,min_def]
    split_ifs <;> linarith
  exact abs_sub_le_iff.mpr ⟨h _ _,by rw [abs_sub_comm]; exact h _ _⟩

lemma phi_norm (x : ℝ) (w : G) : ‖phi bump x w‖ ≤ 2 :=
  (norm_sub_le _ _).trans ((add_le_add (cutoff.1 _) (cutoff.1 _)).trans_eq (by norm_num))

def scale (L x : ℝ) (p : G) := x/start L (bucket L p)
lemma s_pos {x : ℝ} (hx : 0 < x) (L : ℝ) (p : G) : 0 < scale L x p :=
  div_pos hx (exp_pos _)

lemma phi_support {L x : ℝ} (hl : 2 ≤ L) (hx : 0 < x) {p : G} (hp : p ∈ band L)
    {w : G} (h : phi bump (scale L x p) w ≠ 0) : shell x (p*w) := by
  have hs : shell (scale L x p) w := by_contra fun hh => h (phi_zero (s_pos hx L p) cutoff hh)
  have he : ‖g w‖^2 ≤ 5/4 * scale L x p := by
    by_contra! hc
    have hz := s_pos hx L p
    apply h
    rw [phi,bump_zero ((le_div_iff₀ hz).mpr hc.le),bump_zero
      ((le_div_iff₀ (by positivity : 0 < scale L x p / 2)).mpr (by linarith)),sub_self]
  obtain ⟨h₁,h₂,h₃⟩ := start_bounds hl hp
  let P := start L (bucket L p)
  have hP : 0 < P := exp_pos _
  have e : P * scale L x p = x := mul_div_cancel₀ _ hP.ne'
  have hu : N p ≤ 5/4*P := h₃.trans (mul_le_mul_of_nonneg_right
    (by linarith [(small_mesh hl).2]) hP.le)
  rw [shell,map_mul,norm_mul,mul_pow,← normG]
  change x/2 ≤ N p * ‖g w‖^2 ∧ N p * ‖g w‖^2 ≤ 2*x
  exact ⟨le_trans (by rw [← mul_div_assoc,e])
      (mul_le_mul h₂ hs.1 (half_pos (s_pos hx L p)).le (hP.le.trans h₂)),
    (mul_le_mul hu he (sq_nonneg _) (by positivity)).trans (by nlinarith only [e,hx])⟩

lemma phi_compare {L x : ℝ} (hl : 2 ≤ L) (hx : 0 < x) {p : G} (hp : p ∈ band L)
    {w : G} (hw : shell x (p*w)) :
    ‖phi bump x (p*w) - phi bump (scale L x p) w‖ ≤ 48/L^16 := by
  let r := ‖g (p*w)‖^2/x
  let t := ‖g w‖^2/scale L x p
  have hL : 0 < L := by linarith
  have hr : r ≤ 2 := (div_le_iff₀ hx).mpr hw.2
  have he : r = N p * (‖g w‖^2/x) := by
    unfold r
    rw [map_mul,norm_mul,mul_pow,show N p = ‖g p‖^2 from normG p]; ring
  have ht : t = start L (bucket L p) * (‖g w‖^2/x) := by unfold t scale; rw [div_div_eq_mul_div]; ring
  obtain ⟨_,h1,h2⟩ := start_bounds hl hp
  have h3 : t ≤ r := by rw [ht,he]; gcongr
  have h4 : r ≤ (1+2/L^16)*t := by
    rw [ht,he,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have h5 : |r-t| ≤ 4/L^16 := by
    rw [abs_of_nonneg (sub_nonneg.mpr h3)]
    nlinarith only [h4,mul_le_mul_of_nonneg_left (h3.trans hr) (by positivity : 0 ≤ 2/L^16),
      show 4/L^16 = 2/L^16*2 by ring]
  have h6 (x y : ℝ) : y/(x/2) = 2*(y/x) := by ring
  simp only [phi,h6]
  change ‖(bump r - bump (2*r)) - (bump t - bump (2*t))‖ ≤ _
  rw [sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ((add_le_add (bump_lip _ _) (bump_lip _ _)).trans ?_)
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [h5,show 48/L^16 = 12*(4/L^16) by ring]

def term {q : G} (χ : GaussianChar q) (f : G → ℂ) (L x : ℝ) (p w : G) :=
  gCharEval χ (p*w) * (co (band L) f w*f p) * phi bump (scale L x p) w
def model {q : G} (χ : GaussianChar q) (f : G → ℂ) (L x : ℝ) (z : G) :=
  ∑ p ∈ hits (band L) z, term χ f L x p (z/p)

lemma term_share {q : G} (hq : q ≠ 0) (χ : GaussianChar q) {f : G → ℂ} (hf : Mult f)
    {L x : ℝ} {p : G} (hp : p ∈ band L) (w : G) :
    ‖term χ f L x p w‖ ≤ 2 / ((hits (band L) (p*w)).card:ℝ) := by
  have hs : hits (band L) (p*w) ⊆ insert p (hits (band L) w) := by
    intro r hr
    obtain ⟨hr,hd⟩ := mem_filter.mp hr
    rcases ((band_primes L).1 r hr).dvd_mul.mp hd with h|h
    · exact mem_insert.mpr (.inl ((band_primes L).2 _ hp _ hr h))
    · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨hr,h⟩))
  have hc : (hits (band L) (p*w)).card ≤ (hits (band L) w).card + 1 :=
    (card_le_card hs).trans (card_insert_le _ _)
  have hc' : 0 < (hits (band L) (p*w)).card := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,dvd_mul_right _ _⟩⟩
  rw [term,norm_mul,norm_mul,norm_mul]
  refine le_trans (mul_le_mul (mul_le_of_le_one_left (by positivity)
    (norm_gCharEval_le_one hq _ _)) (phi_norm _ _) (by positivity) (by positivity)) ?_
  have he := mul_le_of_le_one_right (norm_nonneg (co (band L) f w)) (hf.2.1 p)
  refine (mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have hcast : ((hits (band L) w).card:ℂ)+1 = (↑((hits (band L) w).card+1:ℕ):ℂ) := by push_cast; rfl
  rw [co,norm_div,hcast,Complex.norm_natCast,div_mul_eq_mul_div]
  exact div_le_div₀ (by norm_num) (by linarith [hf.2.1 w]) (Nat.cast_pos.mpr hc')
    (Nat.cast_le.mpr hc)
end B2.Polar
end

/- Split -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

def ringSet (y : ℝ) := (B3.ball (2*√y)).filter (shell y)
lemma ring_iff {y : ℝ} (hy : 0 < y) {w : G} : w ∈ ringSet y ↔ shell y w :=
  ⟨fun h => (mem_filter.mp h).2, fun hw =>
    mem_filter.mpr ⟨B3.mem_ball.mpr (shell_size hy hw).2.2,hw⟩⟩

def primeA {q : G} (χ : GaussianChar q) (f : G → ℂ) (L : ℝ) (i : ℕ) (k : G) :=
  poly2 (short L i) (fun p => gCharEval χ p*f p) k

def rest {q : G} (χ : GaussianChar q) (f : G → ℂ) (L y : ℝ) (w : G) :=
  gCharEval χ w * co (band L) f w * phi bump y w
def restA {q : G} (χ : GaussianChar q) (f : G → ℂ) (L y : ℝ) (k : G) :=
  poly2 (ringSet y) (rest χ f L y) k

lemma separate {q : G} (χ : GaussianChar q) (f : G → ℂ) {x L : ℝ} (hx : 0 < x)
    (hl : 2 ≤ L) (k : G) {p : G} (hp : p ∈ band L) :
    ∑ z ∈ (support x L).filter (p ∣ ·), term χ f L x p (z/p)*phase2 z k =
      gCharEval χ p*f p*phase2 p k * restA χ f L (scale L x p) k := by
  have h0 := (band_data hp).1.2.ne_zero
  have hy := s_pos hx L p
  rw [restA,poly2,mul_sum]
  symm
  apply sum_bij_ne_zero (fun w _ _ => p*w)
  · intro w hw he
    have h : phi bump (scale L x p) w ≠ 0 := by
      intro h
      simp [rest,h] at he
    have h1 : hits (band L) (p*w) ≠ ∅ := nonempty_iff_ne_empty.mp
      ⟨p,mem_filter.mpr ⟨hp,dvd_mul_right _ _⟩⟩
    exact mem_filter.mpr ⟨(support_iff hx).mpr ⟨phi_support hl hx hp h,h1⟩,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ _ _ he => mul_left_cancel₀ h0 he
  · intro z hz he
    have hd := (mem_filter.mp hz).2
    have hw : phi bump (scale L x p) (z/p) ≠ 0 := by
      intro h
      simp [term,h] at he
    have hs : z/p ∈ ringSet (scale L x p) :=
      (ring_iff hy).mpr (by_contra fun h => hw (phi_zero hy cutoff h))
    have hw0 : z/p ≠ 0 := by
      have h := (shell_size hy ((ring_iff hy).mp hs)).1
      intro h0'; simp [h0'] at h
    have hz' := EuclideanDomain.mul_div_cancel' h0 hd
    refine ⟨z/p,hs,?_,hz'⟩
    rw [term,gCharEval_mul,show phase2 z k = phase2 p k * phase2 (z/p) k from
      (congrArg (fun w => phase2 w k) hz'.symm).trans (phase2_mul h0 hw0 k)] at he
    unfold rest
    convert he using 1
    ring
  · intro w hw _
    have hw0 : w ≠ 0 := by
      have h := (shell_size hy ((ring_iff hy).mp hw)).1
      intro he; simp [he] at h
    have he : p*w/p = w := mul_left_cancel₀ h0
      (EuclideanDomain.mul_div_cancel' h0 (dvd_mul_right p w))
    rw [he,term,rest,phase2_mul h0 hw0,gCharEval_mul]
    ring

theorem model_product {q : G} (χ : GaussianChar q) (f : G → ℂ) {x L : ℝ}
    (hx : 0 < x) (hl : 2 ≤ L) (k : G) :
    poly2 (support x L) (model χ f L x) k =
      ∑ i ∈ blocks L, primeA χ f L i k * restA χ f L (x/start L i) k := by
  unfold poly2 model primeA
  simp only [hits,short,poly2,sum_mul,sum_filter,ite_mul,zero_mul]
  rw [sum_comm,sum_comm (s:=blocks L)]
  apply sum_congr rfl
  intro p hp
  rw [← sum_filter, separate χ f hx hl k hp,sum_eq_single_of_mem (bucket L p) (index_mem hl hp)]
  · simp [scale]
  · intro i _ hi
    simp [Ne.symm hi]

lemma rest_energy {q : G} (hq : q ≠ 0) (χ : GaussianChar q) {f : G → ℂ} (hf : Mult f)
    {L y : ℝ} {n : ℕ} (hn : 0 < n) (hn' : 32*(n:ℝ)^2 ≤ y) {t : Finset G}
    (ht : t ⊆ rect n) :
    ∑ k ∈ t, ‖restA χ f L y k‖^2 ≤ 6200000*y^2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy : 1 ≤ y := by nlinarith
  have hy' : 0 < y := by linarith
  refine (hybrid_rect hy (s:=ringSet y) (fun _ h => (mem_filter.mp h).2) hn hn' ht
    (rest χ f L y)).trans ?_
  have he : ∑ w ∈ ringSet y, ‖rest χ f L y w‖^2 ≤ 256*y := by
    have h1 (w : G) : ‖rest χ f L y w‖ ≤ 2 := by
      rw [rest,norm_mul,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _)
        (norm_gCharEval_le_one hq χ w)).trans (co_le _ hf w))).trans (phi_norm _ _)
    have h2 : ((ringSet y).card:ℝ) ≤ 64*y := by
      refine (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans ?_
      refine (card_ball (by linarith [one_le_sqrt.mpr hy] : 1 ≤ 2*√y)).trans_eq ?_
      rw [mul_pow,sq_sqrt hy'.le]; ring
    refine (sum_le_card_nsmul _ _ (2^2:ℝ) (fun w _ => pow_le_pow_left₀ (norm_nonneg _) (h1 w) _)).trans ?_
    rw [nsmul_eq_mul]; linarith
  nlinarith only [sq_nonneg y,mul_le_mul_of_nonneg_left he hy'.le]
end B2.Polar
end

/- Approx -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

def bad (L : ℝ) (z : G) := ∃ p ∈ band L, p^2 ∣ z
lemma den {L x : ℝ} (hx : 0 < x) {z : G} (hz : z ∈ support x L) :
    0 < ((hits (band L) z).card:ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr ((support_iff hx).mp hz).2))

lemma model_norm {q : G} (hq : q ≠ 0) (χ : GaussianChar q) {f : G → ℂ} (hf : Mult f)
    {L x : ℝ} (hx : 0 < x) {z : G} (hz : z ∈ support x L) :
    ‖model χ f L x z‖ ≤ 2 := by
  refine (norm_sum_le_of_le _ (fun p hp => ?_) :
    ‖∑ p ∈ hits (band L) z, term χ f L x p (z/p)‖ ≤
      ∑ _p ∈ hits (band L) z, 2 / ((hits (band L) z).card:ℝ)).trans_eq ?_
  · obtain ⟨hp,hd⟩ := mem_filter.mp hp
    simpa only [EuclideanDomain.mul_div_cancel' (band_data hp).1.2.ne_zero hd] using term_share hq χ hf hp (z/p) (x:=x)
  · rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (den hx hz).ne']

lemma model_approx {q : G} (hq : q ≠ 0) (χ : GaussianChar q) {f : G → ℂ} (hf : Mult f)
    {L x : ℝ} (hl : 2 ≤ L) (hx : 0 < x) {z : G} (hz : z ∈ support x L) (h : ¬bad L z) :
    ‖cf χ f bump x z - model χ f L x z‖ ≤ 48/L^16 := by
  let a := hits (band L) z
  have hd : 0 < (a.card:ℝ) := den hx hz
  have he : cf χ f bump x z = ∑ _p ∈ a, cf χ f bump x z / (a.card:ℂ) := by
    rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast
      (Nat.cast_pos.mp hd).ne' : (a.card:ℂ) ≠ 0)]
  rw [he,model,← sum_sub_distrib]
  refine le_trans (b := ∑ _p ∈ a, (48/L^16) / (a.card:ℝ)) (norm_sum_le_of_le _ ?_) ?_
  · intro p hp
    obtain ⟨hp,hdv⟩ := mem_filter.mp hp
    let w := z/p
    have he' : p*w = z := EuclideanDomain.mul_div_cancel' (band_data hp).1.2.ne_zero hdv
    have hn : ¬ p ∣ w := by
      intro hw
      exact h ⟨p,hp,by rw [← he',sq]; exact mul_dvd_mul_left _ hw⟩
    have hshare : co (band L) f w*f p = f z / (a.card:ℂ) := by
      rw [← share_mul (band_primes L) hf hp hn,he']
      rfl
    have hphi := phi_compare hl hx hp (w:=w) (by rw [he']; exact ((support_iff hx).mp hz).1)
    rw [he'] at hphi
    change ‖cf χ f bump x z / (a.card:ℂ) - term χ f L x p w‖ ≤ _
    rw [cf,term,hshare,he',show ∀ A B C D E : ℂ, A*B*C/D - A*(B/D)*E =
      A*B*(C-E)/D by intros; ring,norm_div,Complex.norm_natCast,norm_mul,norm_mul]
    have h1 := (mul_le_of_le_one_left (norm_nonneg _) (norm_gCharEval_le_one hq χ z)).trans
      (hf.2.1 z)
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) h1).trans hphi) hd.le
  · rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hd.ne']

lemma count_sq {L x : ℝ} (hx : 0 < x) {p : G} (hp : p ∈ band L) :
    (((support x L).filter (fun z => p^2 ∣ z)).card:ℝ) ≤ 64*x/(N p)^2 := by
  let s := (support x L).filter (fun z => p^2 ∣ z)
  have hn : 0 < N p := by
    rw [show N p = ‖g p‖^2 from normG p]
    have ht := one_le_g (band_data hp).1.2.ne_zero
    exact pow_pos (by linarith) _
  have hnorm : ‖g (p^2)‖ = N p := by rw [map_pow,norm_pow,← normG]; rfl
  rcases s.eq_empty_or_nonempty with h|⟨z,hz⟩
  · change (s.card:ℝ) ≤ _
    rw [h,card_empty,Nat.cast_zero]; positivity
  obtain ⟨hz,hk⟩ := mem_filter.mp hz
  have h1 := shell_size hx ((support_iff hx).mp hz).1
  obtain ⟨w,hw⟩ := hk
  have h0 : w ≠ 0 := by intro h; simp [hw,h] at h1
  have h2 : N p ≤ 2*√x := by
    refine le_trans ?_ h1.2.2
    rw [hw,map_mul,norm_mul,hnorm]
    exact le_mul_of_one_le_right hn.le (one_le_g h0)
  have hs : s ⊆ (B3.ball (2*√x)).filter (fun y => p^2 ∣ y) := by
    intro y hy
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1,hy'⟩
  exact (Nat.cast_le.mpr (card_le_card hs)).trans ((mult_count h2 hn hnorm.ge).trans_eq
    (by rw [div_pow,mul_pow,sq_sqrt hx.le]; ring))

lemma count_bad {L x : ℝ} (hl : exp 1000000 ≤ L) (hx : 0 < x) :
    (((support x L).filter (bad L)).card:ℝ) ≤ 3840*x/L^26 := by
  let s := support x L
  let F (p : G) := s.filter (fun z => p^2 ∣ z)
  have hs : s.filter (bad L) ⊆ (band L).biUnion F := by
    intro z hz
    obtain ⟨hz,p,hp,hd⟩ := mem_filter.mp hz
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hz,hd⟩⟩
  have h1 := large hl
  have hL : 0 < L := by linarith
  have h : ((s.filter (bad L)).card:ℝ) ≤ ∑ p ∈ band L, ((F p).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans card_biUnion_le
  refine h.trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (band_mass (by linarith : 2 ≤ L))
    (by positivity : 0 ≤ 64*x/L^28)).trans ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hN := (lower hl).trans (band_data hp).2.1
    have hn : 0 < N p := lt_of_lt_of_le (by positivity) hN
    refine (count_sq hx hp).trans ?_
    rw [mul_one_div]
    field_simp
    exact hN
  · field_simp
    linarith
end B2.Polar
end

/- Error -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

lemma error_sq {q : G} (hq : q ≠ 0) (χ : GaussianChar q) {f : G → ℂ} (hf : Mult f)
    {L x : ℝ} (hl : exp 1000000 ≤ L) (hx : 0 < x) :
    ∑ w ∈ support x L, ‖cf χ f bump x w - model χ f L x w‖^2 ≤ 210000*x/L^26 := by
  have h1 := large hl
  have hL : 0 < L := by linarith
  have h2 : 1 ≤ L := by linarith
  have h (w : G) (hw : w ∈ support x L) :
      ‖cf χ f bump x w - model χ f L x w‖^2 ≤
        (48/L^16)^2 + if bad L w then 16 else 0 := by
    split_ifs with hb
    · have h' := (norm_sub_le _ _).trans
        (add_le_add (cf_norm hq χ hf cutoff w (x:=x)) (model_norm hq χ hf hx hw))
      exact (pow_le_pow_left₀ (norm_nonneg _) h' 2).trans
        (by linarith [sq_nonneg (48/L^16)])
    · rw [add_zero]
      exact pow_le_pow_left₀ (norm_nonneg _) (model_approx hq χ hf (by linarith) hx hw hb) _
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right (support_card hx) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (count_bad hl hx) (by norm_num : (0:ℝ) ≤ 16))).trans ?_
  have h3 : (48/L^16)^2 ≤ 2304/L^26 := by
    rw [div_pow,← pow_mul]
    exact div_le_div₀ (by norm_num) (by norm_num) (by positivity)
      (pow_le_pow_right₀ h2 (by norm_num))
  refine (add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 64*x)) (le_refl _)).trans ?_
  field_simp
  norm_num

lemma error_energy {q : G} (hq : q ≠ 0) (χ : GaussianChar q) {f : G → ℂ} (hf : Mult f)
    {L x : ℝ} (hl : exp 1000000 ≤ L) (hx : 1 ≤ x) {n : ℕ} (hn : 0 < n)
    (hn' : 32*(n:ℝ)^2 ≤ x) {t : Finset G} (ht : t ⊆ rect n) :
    ∑ k ∈ t, ‖poly2 (support x L) (cf χ f bump x) k -
      poly2 (support x L) (model χ f L x) k‖^2 ≤ 5040000000*x^2/L^26 := by
  have hx' : 0 < x := by linarith
  have he := hybrid_rect hx (s:=support x L) (fun _ hw => ((support_iff hx').mp hw).1)
    hn hn' ht (fun w => cf χ f bump x w - model χ f L x w)
  simp only [poly2,sub_mul,sum_sub_distrib] at he
  refine he.trans ?_
  exact (mul_le_mul_of_nonneg_left (error_sq hq χ hf hl hx') (by positivity :
    0 ≤ 24000*x)).trans_eq (by ring)
end B2.Polar
end

/- Quiet -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

lemma capacity {X L H : ℝ} (hs : Scales X L H) (hl : exp 1000000 ≤ L) :
    2*L^86*(cut L 0.96:ℝ) ≤ H := by
  have h1 := large hl
  have hL : 0 < L := by linarith
  have h2 : 1 ≤ L := by linarith
  have h3 : 1000000 ≤ log L := by simpa only [log_exp] using log_le_log (exp_pos _) hl
  have ha : 500 ≤ L^(0.035:ℝ) := by
    rw [rpow_def_of_pos hL]
    linarith [add_one_le_exp (log L*0.035)]
  have hb := one_le_rpow h2 (by norm_num : (0:ℝ) ≤ 0.96)
  have hc := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ L^(0.96:ℝ))
  rw [← rpow_add hL,show (0.96:ℝ)+0.035 = 0.995 by norm_num] at hc
  have hd := Real.log_le_rpow_div hL.le (by norm_num : (0:ℝ)<0.96)
  have hcut : 0 < (cut L 0.96:ℝ) := (exp_pos _).trans_le (Nat.le_ceil _)
  refine le_trans ?_ hs.2.2.1
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity) hcut.ne',
    log_mul (by norm_num) (by positivity),log_pow,log_exp]
  push_cast
  norm_num at hd
  linarith only [hb,hc,hd,(cut_log h2 (by norm_num : (0:ℝ) ≤ 0.96)).2,log_two_lt_d9]

lemma cofactor_size {X L H x : ℝ} (hs : Scales X L H) (hl : exp 1000000 ≤ L)
    (hx : X/L^26 < x) {n : ℕ} (hr : 4*(n:ℝ) ≤ radial X L H)
    {P : ℝ} (hp : 0 < P) (hp' : P ≤ (cut L 0.96:ℝ)) : 32*(n:ℝ)^2 ≤ x/P := by
  have hL := (exp_pos _).trans_le hl
  have hH := (exp_pos _).trans_le hs.2.2.1
  have hX := hH.trans_le hs.2.2.2
  have hh := (mul_le_mul_of_nonneg_left hp' (by positivity : 0 ≤ 2*L^86)).trans (capacity hs hl)
  have hn := pow_le_pow_left₀ (by positivity) hr 2
  rw [radial,div_pow,mul_pow (L^30),sq_sqrt hX.le,sq_sqrt hH.le] at hn
  calc
    _ = 2*(4*(n:ℝ))^2 := by ring
    _ ≤ 2*((L^30)^2*X/H) := mul_le_mul_of_nonneg_left hn (by norm_num)
    _ ≤ 2*((L^30)^2*X/(2*L^86*P)) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hX.le) (by positivity) hh) (by norm_num)
    _ = X/L^26/P := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hx.le hp.le

def loud {q : G} (χ : GaussianChar q) (f : G → ℂ) (L : ℝ) (k : G) :=
  ∃ i ∈ blocks L, start L i / L^30 < ‖primeA χ f L i k‖

lemma quiet_block {q : G} (hq : q ≠ 0) (χ : GaussianChar q) {f : G → ℂ} (hf : Mult f)
    {X L H x : ℝ} (hs : Scales X L H) (hl : exp 1000000 ≤ L)
    (hx : X/L^26 < x) {n : ℕ} (hn : 0 < n) (hr : 4*(n:ℝ) ≤ radial X L H)
    {t : Finset G} (ht : t ⊆ rect n) (ht' : ∀ k ∈ t, ¬ loud χ f L k)
    {i : ℕ} (hi : i ∈ blocks L) :
    ∑ k ∈ t, ‖primeA χ f L i k * restA χ f L (x/start L i) k‖^2 ≤
      6200000*x^2/L^60 := by
  rcases (short L i).eq_empty_or_nonempty with he|⟨p,hp⟩
  · simp only [primeA,poly2,he,sum_empty,zero_mul,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,sum_const_zero]
    positivity
  obtain ⟨hp,hi'⟩ := mem_filter.mp hp
  have h2 : 2 ≤ L := by linarith [large hl]
  have hP : 0 < start L i := exp_pos _
  have h : start L i ≤ (cut L 0.96:ℝ) := by
    rw [← hi']
    exact (start_bounds h2 hp).2.1.trans (band_data hp).2.2
  have hc := rest_energy hq χ hf (L:=L) hn (cofactor_size hs hl hx hr hP h) ht
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hc (sq_nonneg (start L i / L^30))).trans_eq ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro k hk
    have hp' : ‖primeA χ f L i k‖ ≤ start L i/L^30 :=
      le_of_not_gt (fun h' => ht' k hk ⟨i,hi,h'⟩)
    rw [norm_mul,mul_pow]; gcongr
  · have hL : 0 < L := by linarith
    field_simp

lemma quiet_model {q : G} (hq : q ≠ 0) (χ : GaussianChar q) {f : G → ℂ} (hf : Mult f)
    {X L H x : ℝ} (hs : Scales X L H) (hl : exp 1000000 ≤ L)
    (hx : X/L^26 < x) {n : ℕ} (hn : 0 < n) (hr : 4*(n:ℝ) ≤ radial X L H)
    {t : Finset G} (ht : t ⊆ rect n) (ht' : ∀ k ∈ t, ¬ loud χ f L k) :
    ∑ k ∈ t, ‖poly2 (support x L) (model χ f L x) k‖^2 ≤ 55800000*x^2/L^26 := by
  have h2 : 2 ≤ L := by linarith [large hl]
  have hX : 0 < X := by linarith [hs.1]
  have hL : 0 < L := by linarith
  have hx' := (show 0 < X/L^26 by positivity).trans hx
  let F i k := primeA χ f L i k * restA χ f L (x/start L i) k
  have h (k : G) :
      ‖poly2 (support x L) (model χ f L x) k‖^2 ≤
        ((blocks L).card:ℝ)*∑ i ∈ blocks L, ‖F i k‖^2 := by
    rw [model_product χ f hx' h2]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans sq_sum_le_card_mul_sum_sq
  refine (sum_le_sum (s:=t) fun k _ => h k).trans ?_
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun _ hi =>
    quiet_block hq χ hf hs hl hx hn hr ht ht' hi) (Nat.cast_nonneg _)).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc,← sq]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (blocks_card h2) 2) (by positivity : 0 ≤ 6200000*x^2/L^60)).trans_eq ?_
  field_simp
  ring
end B2.Polar
end

/- Exceptional -/
noncomputable section
namespace B2.Polar
open Finset Real B3 GaussianChen
open scoped Classical

lemma quiet_estimate {q : G} (hq : q ≠ 0) (χ : GaussianChar q) {f : G → ℂ} (hf : Mult f)
    {X L H x : ℝ} (hs : Scales X L H) (hl : exp 1000000 ≤ L)
    (hx : X/L^26 < x) {n : ℕ} (hn : 0 < n) (hr : 4*(n:ℝ) ≤ radial X L H)
    {t : Finset G} (ht : t ⊆ rect n) (ht' : ∀ k ∈ t, ¬ loud χ f L k) :
    ∑ k ∈ t, ‖poly2 (support x L) (cf χ f bump x) k‖^2 ≤ 11000000000*x^2/L^26 := by
  have hcut : 1 ≤ (cut L 0.96 : ℝ) := by
    exact_mod_cast (Nat.ceil_pos.mpr (exp_pos (L^(0.96:ℝ))))
  have hn' := cofactor_size hs hl hx hr zero_lt_one hcut
  rw [div_one] at hn'
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx' : 1 ≤ x := by nlinarith
  have hL := (exp_pos _).trans_le hl
  have he := error_energy hq χ hf hl hx' hn hn' ht
  have hm := quiet_model hq χ hf hs hl hx hn hr ht ht'
  let A := poly2 (support x L) (cf χ f bump x)
  let B := poly2 (support x L) (model χ f L x)
  have h (k : G) : ‖A k‖^2 ≤ 2*(‖A k-B k‖^2+‖B k‖^2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add (A k) (B k)) 2
    nlinarith only [h1,sq_nonneg (‖A k-B k‖ - ‖B k‖)]
  refine (sum_le_sum (s:=t) fun k _ => h k).trans ?_
  rw [← mul_sum,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add he hm) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  field_simp
  norm_num

def exceptions {q : G} (χ : GaussianChar q) (f : G → ℂ) (L : ℝ) (n j : ℕ) :=
  (rect n).filter (fun k => loud χ f L k ∧ admiss q χ j k)

def distant {q : G} (χ : GaussianChar q) (f : G → ℂ) (X L D : ℝ) (k : G) :=
  ∀ (y v : ℝ), √X ≤ y → y ≤ X → |v| ≤ log X →
    ∀ a : G → ℝ, (∀ p, a p ∈ Set.Icc (0:ℝ) 1) →
      20*log L - D ≤ loss y
        (fun p => a p * (f p * gCharEval χ p * arch k.re ((k.im:ℝ)/2-v) p))

def Exceptional : Prop :=
  ∀ B D : ℝ, 1 ≤ B → 0 < D →
    ∃ C L₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧
    ∀ (X L H x : ℝ) (f : G → ℂ) (j : ℕ) (q : G) (χ : GaussianChar q) (n : ℕ),
    Scales X L H → Mult f → j < 4 → (∀ u, IsUnit u → f u = g u ^ j) →
    L₀ ≤ L → X/L^26 < x → x ≤ B^2*X → 1 ≤ N q → N q ≤ L^4 →
    0 < n → 4*(n:ℝ) ≤ radial X L H →
    (∀ k ∈ exceptions χ f L n j, distant χ f X L D k) →
    ∑ k ∈ exceptions χ f L n j, ‖poly2 (support x L) (cf χ f bump x) k‖^2 ≤ (C*x/L^13)^2

lemma partition {L x : ℝ} (hx : 0 < x) {q : G} (χ : GaussianChar q) {f : G → ℂ}
    (hf : Mult f) {j : ℕ} (hj : ∀ u, IsUnit u → f u = g u ^ j) (n : ℕ) :
    let F (k) := ‖poly2 (support x L) (cf χ f bump x) k‖^2
    spectrum n x L (cf χ f bump x) =
      (∑ k ∈ exceptions χ f L n j, F k) +
      ∑ k ∈ (rect n).filter (fun k => ¬ loud χ f L k), F k := by
  dsimp only
  rw [spectrum_rect,exceptions,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases h : loud χ f L k
  · by_cases ha : admiss q χ j k
    · simp [h,ha]
    · simp [h,ha,forbidden hx χ bump hf hj ha]
  · simp [h]

theorem discrete_of_exceptional (h : Exceptional) : Discrete := by
  obtain ⟨D,hD,hdis⟩ := cofactor_loss
  refine ⟨bump,cutoff,?_⟩
  intro B hB
  obtain ⟨C,T,hC,hT,he⟩ := h B D hB hD
  refine ⟨C+110000,max T (exp 1000000),by positivity,hT.trans (le_max_left _ _),?_⟩
  intro X L H x f j q χ n hs hf hj hL hx hbx hq hq' hd hn hr
  obtain ⟨hT',hl⟩ := max_le_iff.mp hL
  have h2 := hT.trans hT'
  have hL' : 0 < L := by linarith
  have hX : 0 < X := by linarith [hs.1]
  have hx' := (show 0 < X/L^26 by positivity).trans hx
  have hqn : q ≠ 0 := by intro hq0; norm_num [N,hq0,Zsqrtd.norm_zero] at hq
  rcases hj with ⟨hf0,_⟩|⟨hj,hju⟩
  · simp [hf0,spectrum,cf,sq_nonneg]
  have hlg : 1 ≤ log X := (le_log_iff_exp_le hX).mpr (by linarith [hs.1,exp_one_lt_d9])
  have h0 : ∀ k ∈ exceptions χ f L n j, distant χ f X L D k := by
    intro k hk y v hy hy' hv a ha
    obtain ⟨hk,_,ha'⟩ := mem_filter.mp hk
    obtain ⟨hm,ht⟩ := rect_mem.mp hk
    have ht' : |(k.im:ℝ)/2| ≤ radial X L H := by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [rect_abs ht,abs_nonneg (k.im:ℝ)]
    exact hdis χ k.re ((k.im:ℝ)/2) v hs h2 hlg hy hy' hf hj hqn hd ha'
      ((rect_abs hm).trans hr) ht' hv a ha
  have h1 := he X L H x f j q χ n hs hf hj hju hT' hx hbx hq hq' hn hr h0
  have h3 := quiet_estimate hqn χ hf hs hl hx hn hr
    (filter_subset (fun k => ¬ loud χ f L k) (rect n)) (fun _ hk => (mem_filter.mp hk).2)
  rw [partition hx' χ hf hju n]
  refine (add_le_add h1 h3).trans ?_
  have h4 : C^2 + 11000000000 ≤ (C+110000)^2 := by nlinarith
  calc
    _ = (C^2+11000000000)*(x/L^13)^2 := by ring
    _ ≤ (C+110000)^2*(x/L^13)^2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    _ = _ := by ring

end B2.Polar

theorem boxes_of_exceptional (h : B2.Polar.Exceptional) : (by
  classical
  exact
    let N := fun z : GaussianInt => (Zsqrtd.norm z : ℝ)
    let ι := GaussianInt.toComplex
    let B := fun f : GaussianInt → ℂ => f 0 = 0 ∧ (∀ z, ‖f z‖ ≤ 1) ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → IsCoprime x y → f (x*y) = f x*f y
    let J := fun (f : GaussianInt → ℂ) (j : ℕ) => (f = 0 ∧ j = 0) ∨ (j < 4 ∧ ∀ u, IsUnit u → f u = ι u ^ j)
    let D := fun (X Q M T : ℝ) (f : GaussianInt → ℂ) (j : ℕ) =>
     sInf {s : ℝ | ∃ (q : GaussianInt) (χ : GaussianInt → ℂ) (m : ℤ) (t : ℝ),
      1 ≤ N q ∧ N q ≤ Q ∧ (|m| : ℝ) ≤ M ∧ |t| ≤ T ∧
      (∀ a b, q ∣ a-b → χ a = χ b) ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧
      (∀ a, ¬ IsCoprime a q → χ a = 0) ∧ (∀ u, IsUnit u → χ u * ι u ^ m = 1) ∧
      s = (∑' z : GaussianInt, if Prime z ∧ N z ≤ X then
       (1-(f z * star (χ z) * Complex.exp (-Complex.I * (((j : ℝ)+m)*Complex.arg (ι z) + t*Real.log (N z)))).re)/N z else 0)/4}
    ∀ U : Set ℂ, Bornology.IsBounded U → MeasurableSet U → MeasureTheory.volume U = 1 →
    (∃ s : Finset (ℝ → ℂ), (∀ f ∈ s, ∃ k, LipschitzWith k f) ∧ frontier U ⊆ ⋃ f ∈ s, f '' Set.Icc 0 1) →
    ∃ C L₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧ ∀ (X L H : ℝ) (f : GaussianInt → ℂ) (j : ℕ) (γ : ℂ),
    3 ≤ X → B f → J f j → L₀ ≤ L → L ≤ Real.log X ^ (1/100000 : ℝ) → Real.exp (L^(0.995 : ℝ)) ≤ H → H ≤ X →
    let Y := Real.sqrt H
    let R := Real.sqrt X
    let M := 2*L^30*R/Y+10*Real.log X
    40*Real.log L ≤ D X (if γ = 0 then 1 else L^4) M M f j →
    let A := fun v : ℂ => (∑' z : GaussianInt, if (ι z-v)/(Y : ℂ) ∈ U then f z * Complex.exp (2*Real.pi*Complex.I*(γ*ι z).re) else 0)/H
    (∫ v in Metric.closedBall (0 : ℂ) R, ‖A v‖) ≤ Real.pi * X * C * L^(-0.91 : ℝ)) := by
  exact boxes_of_discrete (B2.Polar.discrete_of_exceptional h)
end
