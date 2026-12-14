import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealDivisors
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Basic
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.ExceptionalModuli
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.MinorLatticeIndex
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.GramStability
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.ShortVectorAverage

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.TailKernelAverage (goldbach-proofs, commit 2089407, Apache-2.0).
    Only three disjoint blocks are used. The remaining reciprocal factor is still summable up to a power of log. -/

namespace MaynardFourth

open NumberField Finset CMGold MaynardIdealDivisors
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

private theorem divisors_power (q k : ℕ) : (q^k).divisors.card ≤ q.divisors.card^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact (CaiExceptionalModuli.divisors_card_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem common_multiple_card (S : Finset (Ideal (𝓞 K))) {q : ℕ} (hq : 0 < q)
    (h : ∀ J ∈ S, J.absNorm ∣ q) :
    S.card ≤ q.divisors.card^(Module.finrank ℚ K * Module.finrank ℚ K) := by
  let L : Ideal (𝓞 K) := Ideal.span {(q:𝓞 K)}
  have hL : L ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hq.ne')
  let _ : Finite {J : Ideal (𝓞 K) // J ∣ L} := ideal_divisors_finite K L hL
  have hdiv (J : Ideal (𝓞 K)) (hJ : J ∈ S) : J ∣ L :=
    Ideal.dvd_span_singleton.mpr (Ideal.mem_of_dvd J (Nat.cast_dvd_cast (h J hJ)) (Ideal.absNorm_mem J))
  let code : ↥S → {J : Ideal (𝓞 K) // J ∣ L} := fun J => ⟨J.val,hdiv _ J.property⟩
  have hi : Function.Injective code := fun _ _ he =>
    Subtype.ext (congrArg (fun J : {J : Ideal (𝓞 K) // J ∣ L} => J.val) he)
  rw [← Nat.card_eq_finsetCard]
  apply (Nat.card_le_card_of_injective code hi).trans
  apply (ideal_divisors_bound K L hL).trans
  rw [show L = Ideal.span {(q:𝓞 K)} from rfl,Ideal.absNorm_span_natCast,
    NumberField.RingOfIntegers.rank,pow_mul]
  exact Nat.pow_le_pow_left (divisors_power q _) _

private theorem cube_fiber (F N g r : ℕ) (hg : 0 < g) (hr : 0 < r)
    (S : Finset (Ideal (𝓞 K))) (h : ∀ I ∈ S, F*I.absNorm = g^3*r ∧ F*I.absNorm ≤ N) :
    let j := Module.finrank ℚ K * Module.finrank ℚ K
    (∑ _I ∈ S, (g:ℝ)^2) ≤ (N:ℝ) * (((g.divisors.card:ℝ)^(3*j)/g) *
      ((r.divisors.card:ℝ)^j/r)) := by
  let j := Module.finrank ℚ K * Module.finrank ℚ K
  have hc : S.card ≤ g.divisors.card^(3*j) * r.divisors.card^j := by
    apply (common_multiple_card K S (show 0 < g^3*r by positivity) (fun I hi => by
      rw [← (h I hi).1]
      exact dvd_mul_left _ _)).trans
    rw [pow_mul g.divisors.card,←mul_pow]
    exact Nat.pow_le_pow_left ((CaiExceptionalModuli.divisors_card_mul_le _ _).trans
      (Nat.mul_le_mul_right _ (divisors_power g 3))) _
  have hgr : 0 < (g:ℝ) := Nat.cast_pos.mpr hg
  have hrr : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  calc
    _ ≤ ∑ _I ∈ S, (N:ℝ)/r/g := by
      apply sum_le_sum
      intro I hi
      have hle : (g:ℝ)^3*r ≤ (N:ℝ) := by exact_mod_cast (h I hi).1.symm.trans_le (h I hi).2
      rw [le_div_iff₀ hgr,le_div_iff₀ hrr]
      apply le_trans _ hle
      rw [←pow_succ]
    _ = (S.card:ℝ)*((N:ℝ)/r/g) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ((g.divisors.card:ℝ)^(3*j) * (r.divisors.card:ℝ)^j)*((N:ℝ)/r/g) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by ring

private theorem cube_fixed (F N g : ℕ) (hg : 0 < g)
    (S : Finset (Ideal (𝓞 K))) (h : ∀ I ∈ S, 0 < F*I.absNorm ∧ F*I.absNorm ≤ N ∧ g^3 ∣ F*I.absNorm) :
    let j := Module.finrank ℚ K * Module.finrank ℚ K
    (∑ _I ∈ S, (g:ℝ)^2) ≤
      ∑ r ∈ Icc 1 N, (N:ℝ)*(((g.divisors.card:ℝ)^(3*j)/g) * ((r.divisors.card:ℝ)^j/r)) := by
  let f := fun I : Ideal (𝓞 K) => F*I.absNorm/g^3
  have hmap (I) (hi : I ∈ S) : f I ∈ Icc 1 N := by
    obtain ⟨hp,hb,hd⟩ := h I hi
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hd) (pow_pos hg _),(Nat.div_le_self _ _).trans hb⟩
  rw [←sum_fiberwise_of_maps_to hmap]
  apply sum_le_sum
  intro r hr
  apply cube_fiber K F N g r hg (mem_Icc.mp hr).1
  intro I hi
  obtain ⟨his,he⟩ := mem_filter.mp hi
  rw [←he]
  exact ⟨(Nat.mul_div_cancel' (h I his).2.2).symm,(h I his).2.1⟩

private theorem cube_nat (F N : ℕ) (hN : 1 ≤ N)
    (S : Finset (Ideal (𝓞 K))) (h : ∀ I ∈ S, 0 < F*I.absNorm ∧ F*I.absNorm ≤ N) :
    let j := Module.finrank ℚ K * Module.finrank ℚ K
    (∑ I ∈ S, ∑ g ∈ (F*I.absNorm).divisors.filter (fun g => g^3 ∣ F*I.absNorm), (g:ℝ)^2) ≤
      (N:ℝ)*(1+Real.log N)^(2^(3*j)+2^j) := by
  let j := Module.finrank ℚ K * Module.finrank ℚ K
  let t := fun (k g : ℕ) => (g.divisors.card:ℝ)^k/g
  calc
    _ ≤ ∑ I ∈ S, ∑ g ∈ (Icc 1 N).filter (fun g => g^3 ∣ F*I.absNorm), (g:ℝ)^2 := by
      apply sum_le_sum
      intro I hi
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
      intro g hg
      obtain ⟨hd,h4⟩ := mem_filter.mp hg
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        (Nat.le_of_dvd (h I hi).1 (Nat.mem_divisors.mp hd).1).trans (h I hi).2⟩,h4⟩
    _ = ∑ g ∈ Icc 1 N, ∑ _I ∈ S.filter (fun I => g^3 ∣ F*I.absNorm), (g:ℝ)^2 := by
      simp only [sum_filter]
      rw [sum_comm]
    _ ≤ ∑ g ∈ Icc 1 N, ∑ r ∈ Icc 1 N, (N:ℝ)*(t (3*j) g * t j r) := by
      apply sum_le_sum
      intro g hg
      apply cube_fixed K F N g (mem_Icc.mp hg).1
      intro I hi
      obtain ⟨his,hd⟩ := mem_filter.mp hi
      exact ⟨(h I his).1,(h I his).2,hd⟩
    _ = (N:ℝ)*((∑ g ∈ Icc 1 N, t (3*j) g) * ∑ r ∈ Icc 1 N, t j r) := by
      rw [sum_mul_sum]
      simp only [mul_sum]
    _ ≤ _ := by
      rw [pow_add]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hlog := Real.log_nonneg (Nat.one_le_cast.mpr hN)
      exact mul_le_mul (CaiExceptionalModuli.sum_divisors_pow_div_le (3*j) N hN)
        (CaiExceptionalModuli.sum_divisors_pow_div_le j N hN)
        (sum_nonneg fun _ _ => by positivity) (by positivity)

private theorem normalize_log (F a : ℕ) (hF : 0 < F) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ X : ℝ, 1 ≤ X → ∀ N : ℕ, 1 ≤ N → (N:ℝ) ≤ F*X →
      (N:ℝ)*(1+Real.log N)^a ≤ L*X*(1+Real.log X)^L := by
  let L := max 1 (max ((F:ℝ)*(1+Real.log F)^a) (a:ℝ))
  have hL : 1 ≤ L := le_max_left ..
  have ha : (a:ℝ) ≤ L := (le_max_right ..).trans (le_max_right ..)
  have hc : (F:ℝ)*(1+Real.log F)^a ≤ L := (le_max_left ..).trans (le_max_right ..)
  refine ⟨L,hL,fun X hX N hN hNX => ?_⟩
  have hF' : 0 < (F:ℝ) := Nat.cast_pos.mpr hF
  have hX' : 0 < X := zero_lt_one.trans_le hX
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hf := Real.log_nonneg (Nat.one_le_cast.mpr hF)
  have hx := Real.log_nonneg hX
  have hn := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  have hlog : 1+Real.log N ≤ (1+Real.log F)*(1+Real.log X) := by
    have h := Real.log_le_log hN' hNX
    rw [Real.log_mul hF'.ne' hX'.ne'] at h
    linarith only [h,mul_nonneg hf hx]
  calc
    _ ≤ (F:ℝ)*X*((1+Real.log F)*(1+Real.log X))^a :=
      mul_le_mul hNX (pow_le_pow_left₀ (by positivity) hlog a) (by positivity) (by positivity)
    _ = ((F:ℝ)*(1+Real.log F)^a)*X*(1+Real.log X)^a := by rw [mul_pow]; ring
    _ ≤ L*X*(1+Real.log X)^L := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hc hX'.le) _ (by positivity) (by positivity)
      rw [←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) ha

theorem cube_sum (F : ℕ) (hF : 0 < F) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ X : ℝ, 1 ≤ X →
      (∑ I ∈ idealBall K ⌊X⌋₊,
        ∑ g ∈ (F*I.absNorm).divisors.filter (fun g => g^3 ∣ F*I.absNorm), (g:ℝ)^2) ≤
      L*X*(1+Real.log X)^L := by
  let j := Module.finrank ℚ K * Module.finrank ℚ K
  obtain ⟨L,hL,hb⟩ := normalize_log F (2^(3*j)+2^j) hF
  refine ⟨L,hL,fun X hX => ?_⟩
  let N := F*⌊X⌋₊
  have hN : 1 ≤ N := Nat.mul_pos hF (Nat.le_floor (by simpa using hX : ((1:ℕ):ℝ) ≤ X))
  have hNX : (N:ℝ) ≤ F*X := by
    rw [show N = F*⌊X⌋₊ from rfl,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (zero_le_one.trans hX)) (Nat.cast_nonneg _)
  apply le_trans _ (hb X hX N hN hNX)
  apply cube_nat K F N hN
  intro I hi
  obtain ⟨h0,hsize⟩ := mem_idealBall.mp hi
  exact ⟨Nat.mul_pos hF (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr h0)),
    Nat.mul_le_mul_left F hsize⟩

theorem cube_bound (F : ℕ) (hF : 0 < F) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (Ideal (𝓞 K)),
      (∀ I ∈ S, I ≠ 0 ∧ (I.absNorm:ℝ) ≤ X) → ∀ g : Ideal (𝓞 K) → ℕ,
      (∀ I ∈ S, g I ^ 3 ∣ F * I.absNorm) →
      (∑ I ∈ S, (g I:ℝ)^2) ≤ L*X*(1+Real.log X)^L := by
  obtain ⟨L,hL,h⟩ := cube_sum K F hF
  refine ⟨L,hL,fun X hX S hS g hg => ?_⟩
  have hs : S ⊆ idealBall K ⌊X⌋₊ := fun I hi =>
    mem_idealBall.mpr ⟨(hS I hi).1,Nat.le_floor (hS I hi).2⟩
  apply le_trans _ (h X hX)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sum_nonneg fun _ _ => by positivity))
  apply sum_le_sum
  intro I hi
  have hn : F * I.absNorm ≠ 0 := mul_ne_zero hF.ne'
    (Ideal.absNorm_eq_zero_iff.not.mpr (hS I hi).1)
  exact single_le_sum (f := fun x : ℕ => (x:ℝ)^2) (fun _ _ => by positivity)
    (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_pow_self _ (by decide : 3 ≠ 0)).trans
      (hg I hi),hn⟩,hg I hi⟩)

end MaynardFourth

namespace MaynardMinorIndex

open Matrix MaynardLattice

variable {n k r : ℕ}

/-- 整数乘法矩阵的任意连续行块由末行块的各列循环移位并乘上整系数得到。 -/
private theorem shifted_column (hkn : k ≤ n) (θ : ℤ) (x : Fin n → ℤ) (a : ℕ)
    (ha : a + k ≤ n) (j : Fin n) :
    ∃ c : ℤ, ∃ l : Fin n, ∀ i : Fin k,
      mulMatrix θ x ⟨i.val+a, by omega⟩ j = c * tailRows hkn θ x i l := by
  let b := n-k-a
  by_cases h : j.val+b < n
  · refine ⟨1,⟨j.val+b,h⟩,fun i => ?_⟩
    simp only [mulMatrix,tailRows,tailIndex,submatrix_apply,of_apply,id_eq,one_mul]
    simp only [show j.val+b ≤ n-k+i.val ↔ j.val ≤ i.val+a by dsimp [b]; omega]
    rw [show n-k+i.val-(j.val+b) = i.val+a-j.val by dsimp [b]; omega,
      show n+(n-k+i.val)-(j.val+b) = n+(i.val+a)-j.val by dsimp [b]; omega]
  · refine ⟨θ,⟨j.val+b-n,by dsimp [b]; omega⟩,fun i => ?_⟩
    simp only [mulMatrix,tailRows,tailIndex,submatrix_apply,of_apply,id_eq]
    dsimp only [b] at h ⊢
    rw [ite_eq_right (by omega : ¬ j.val ≤ i.val+a), ite_eq_left (by omega : j.val+(n-k-a)-n ≤ n-k+i.val),
      show n-k+i.val-(j.val+(n-k-a)-n) = n+(i.val+a)-j.val by omega]

private def blockOrder (hr : r*k ≤ n) :
    (Fin k × Fin r) ⊕ Fin (n-r*k) ≃ Fin n :=
  (Equiv.sumCongr ((Equiv.prodComm _ _).trans finProdFinEquiv) (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr)))

private theorem det_pow_dvd_of_blocks (hr : r*k ≤ n) (M : Matrix (Fin n) (Fin n) ℤ)
    (A : Matrix (Fin k) (Fin k) ℤ)
    (h : ∀ u : Fin r, ∀ j : Fin n, ∃ z : Fin k → ℤ, ∀ i : Fin k,
      M (blockOrder hr (.inl (i,u))) j = A.mulVec z i) :
    A.det ^ r ∣ M.det := by
  choose z hz using h
  let e := blockOrder hr
  let B := blockDiagonal fun _ : Fin r => A
  let P := fromBlocks B 0 0 (1 : Matrix (Fin (n-r*k)) (Fin (n-r*k)) ℤ)
  let Q : Matrix ((Fin k × Fin r) ⊕ Fin (n-r*k)) (Fin n) ℤ :=
    fromRows (of fun iu j => z iu.2 j iu.1) (M.submatrix (fun i => e (.inr i)) id)
  have hP : P.det = A.det ^ r := by
    rw [show P = fromBlocks B 0 0 (1 : Matrix (Fin (n-r*k)) (Fin (n-r*k)) ℤ) from rfl,
      det_fromBlocks_zero₂₁,det_one,mul_one,det_blockDiagonal]
    simp
  have hM : M.submatrix e e = P * Q.submatrix id e := by
    ext i j
    rcases i with ⟨i,u⟩|i
    · change M (blockOrder hr (.inl (i,u))) (e j) = _
      rw [hz]
      rw [Matrix.mul_apply]
      simp [P,Q,B,Fintype.sum_sum_type,Fintype.sum_prod_type,blockDiagonal_apply',
        ite_mul,mulVec,dotProduct]
    · rw [Matrix.mul_apply]
      simp [P,Q,Fintype.sum_sum_type,Matrix.one_apply,ite_mul]
  rw [←det_submatrix_equiv_self e M,hM,det_mul,hP]
  exact dvd_mul_right _ _

theorem tail_minorGcd_pow_dvd (hkn : k ≤ n) (hr : r*k ≤ n) (θ : ℤ) (x : Fin n → ℤ) :
    minorGcd (tailRows hkn θ x) ^ r ∣ (mulMatrix θ x).det.natAbs := by
  by_cases hm : (mulMatrix θ x).det = 0
  · rw [hm,Int.natAbs_zero]
    exact dvd_zero _
  let U := tailRows hkn θ x
  have hker : Module.finrank ℤ U.mulVecLin.ker = n-k := by
    rw [show U.mulVecLin = tailMap hkn (mulMatrix θ x) from tailRows_linear ..]
    exact kernel_finrank hkn _ hm
  have hdim := U.mulVecLin.finrank_range_add_finrank_ker
  rw [hker,Module.finrank_pi,Fintype.card_fin] at hdim
  let b := Module.finBasisOfFinrankEq ℤ U.mulVecLin.range
    (by omega : Module.finrank ℤ U.mulVecLin.range = k)
  obtain ⟨B,C,hB,_⟩ := image_factorizations U b
  rw [minorGcd_eq_image_det U b,← Int.natAbs_pow]
  apply Int.natAbs_dvd_natAbs.mpr
  apply det_pow_dvd_of_blocks hr
  intro u j
  have hu : k*u.val + k ≤ n := by
    rw [←Nat.mul_succ,Nat.mul_comm k]
    exact (Nat.mul_le_mul_right k u.isLt).trans hr
  obtain ⟨c,l,hl⟩ := shifted_column hkn θ x (k*u.val) hu j
  refine ⟨c • B.col l,fun i => ?_⟩
  change mulMatrix θ x ⟨i.val+k*u.val, by omega⟩ j = _
  rw [hl,mulVec_smul,Pi.smul_apply,smul_eq_mul]
  change c * U i l = c * (imageColumns U b * B) i l
  rw [hB]

end MaynardMinorIndex

namespace MaynardMinorIndex

open MaynardLattice Matrix Module

variable {n k : ℕ}

noncomputable def tailCovolume (hkn : k ≤ n) (θ : ℕ) (x : Fin n → ℤ) : ℝ :=
  let U := tailRows hkn (θ:ℤ) x
  Real.sqrt (((U * U.transpose).det : ℤ) : ℝ) / (minorGcd U : ℝ)

theorem kernelCovolume_eq_tail (hkn : k ≤ n) (θ : ℕ) (x : Fin n → ℤ)
    (b : Basis (Fin (n-k)) ℤ (tailRows hkn (θ:ℤ) x).mulVecLin.ker) :
    kernelCovolume (tailRows hkn (θ:ℤ) x) b = tailCovolume hkn θ x := by
  let U := tailRows hkn (θ:ℤ) x
  let e : Fin (n-k) ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hkn))
  have hker := finrank_eq_card_basis b
  rw [Fintype.card_fin] at hker
  have hr := U.mulVecLin.finrank_range_add_finrank_ker
  rw [hker,Module.finrank_pi,Fintype.card_fin] at hr
  let d := finBasisOfFinrankEq ℤ U.mulVecLin.range (by omega : finrank ℤ U.mulVecLin.range = k)
  have hv : (imageColumns U d).det ≠ 0 := (kernel_gram_exact e U b d).1
  have hg : (minorGcd U:ℝ) ≠ 0 := by
    rw [minorGcd_eq_image_det U d]
    exact Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hv)
  apply (eq_div_iff hg).mpr
  exact kernelCovolume_mul_minorGcd e U b d

end MaynardMinorIndex

namespace MaynardMinorIndex

open MaynardLattice Matrix Finset

variable {n k θ : ℕ}

/-- 从首行逐次展开，直到只剩指定的末行块。 -/
private theorem rows_gram_bound (U : Matrix (Fin k) (Fin n) ℝ) {B : ℝ} (hB : 0 ≤ B)
    (s : ℕ) (M : Matrix (Fin (k+s)) (Fin n) ℝ)
    (hm : ∀ i j, |M i j| ≤ B)
    (hu : ∀ i : Fin k, ∀ j, M ⟨i.val+s, by omega⟩ j = U i j)
    (f : Fin (k+s) ↪ Fin n) :
    |(M.submatrix id f).det| ≤ ((n:ℝ)*B)^s * Real.sqrt (U*U.transpose).det := by
  induction s with
  | zero =>
    have he : M = U := by ext i j; exact hu i j
    rw [he,pow_zero,one_mul]
    exact MaynardGramStability.minor_le_gram U f
  | succ s ih =>
    let M' := M.submatrix Fin.succ id
    have hm' (i : Fin (k+s)) (j) : |M' i j| ≤ B := hm _ _
    have hu' (i : Fin k) (j) : M' ⟨i.val+s, Nat.add_lt_add_right i.isLt s⟩ j = U i j := by
      change M ⟨i.val+s+1, _⟩ j = _
      exact hu i j
    have hf : ((k+s.succ:ℕ):ℝ) ≤ n := by
      have hcard := Fintype.card_le_of_injective f f.injective
      simp only [Fintype.card_fin] at hcard
      exact_mod_cast hcard
    rw [det_succ_row_zero]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j : Fin (k+s.succ), B * (((n:ℝ)*B)^s * Real.sqrt (U*U.transpose).det) := by
        apply sum_le_sum
        intro j _
        rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
        exact mul_le_mul (hm _ _) (ih M' hm' hu' (j.succAboveEmb.trans f)) (abs_nonneg _) hB
      _ = ((k+s.succ:ℕ):ℝ) * (B * (((n:ℝ)*B)^s * Real.sqrt (U*U.transpose).det)) := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ ≤ (n:ℝ) * (B * (((n:ℝ)*B)^s * Real.sqrt (U*U.transpose).det)) :=
        mul_le_mul_of_nonneg_right hf (by positivity)
      _ = _ := by rw [pow_succ]; ring

theorem det_le_gram_tail (hkn : k ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hm : ∀ i j, |M i j| ≤ B) :
    let U := M.submatrix (tailIndex hkn) id
    |M.det| ≤ ((n:ℝ)*B)^(n-k) * Real.sqrt (U*U.transpose).det := by
  intro U
  let e := finCongr (Nat.add_sub_of_le hkn)
  rw [← Matrix.det_submatrix_equiv_self e M]
  have hu (i : Fin k) (j) :
      (M.submatrix e id) ⟨i.val+(n-k),by omega⟩ j = U i j := by
    have he : e ⟨i.val+(n-k),by omega⟩ = tailIndex hkn i := Fin.ext (Nat.add_comm ..)
    simp only [submatrix_apply,he,U]
  exact rows_gram_bound U hB (n-k) (M.submatrix e id) (fun _ _ => hm _ _) hu e.toEmbedding

theorem tail_gram_lower (hkn : k ≤ n) (θ : ℕ) {c C : ℝ} (hc : 0<c) (hC : 0<C) :
    ∃ D : ℝ, 0<D ∧ ∀ A : ℝ, 1≤A → ∀ x : Fin n → ℤ, (∀ i, |(x i:ℝ)| ≤ C*A) →
      c*A^n ≤ |((mulMatrix (θ:ℤ) x).det:ℝ)| →
      let U := tailRows hkn (θ:ℤ) x
      D*A^k ≤ Real.sqrt (((U*U.transpose).det : ℤ):ℝ) := by
  let W := max 1 (θ:ℝ) * C
  let V := (((n:ℝ)+1)*W)^(n-k)
  have hw : 0 < W := mul_pos (zero_lt_one.trans_le (le_max_left ..)) hC
  have hv : 0 < V := by unfold V; positivity
  refine ⟨c/V, by positivity, fun A hA x hx hx' => ?_⟩
  have ha := zero_lt_one.trans_le hA
  let M := mulMatrix (θ:ℝ) (fun i => (x i:ℝ))
  have hdet : ((mulMatrix (θ:ℤ) x).det:ℝ) = M.det := by
    rw [Int.cast_det]
    apply congrArg Matrix.det
    ext i j
    simp only [Matrix.map_apply,M,mulMatrix,of_apply,coefficients]
    split <;> split <;> simp
  have hcoeff (t : ℕ) : |coefficients (fun i => (x i:ℝ)) t| ≤ C*A := by
    unfold coefficients
    split
    · exact hx _
    · rw [abs_zero]; positivity
  have hm (i j : Fin n) : |M i j| ≤ W*A := by
    simp only [M,mulMatrix,of_apply,W,mul_assoc]
    split
    · exact (hcoeff _).trans (le_mul_of_one_le_left (by positivity) (le_max_left ..))
    · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul (le_max_right ..) (hcoeff _) (abs_nonneg _) (by positivity)
  let U := M.submatrix (tailIndex hkn) id
  have hg := det_le_gram_tail hkn M (mul_pos hw ha).le hm
  have ht : ((n:ℝ)*(W*A))^(n-k) ≤ V*A^(n-k) := by
    rw [show V = (((n:ℝ)+1)*W)^(n-k) from rfl,←mul_pow,mul_assoc ((n:ℝ)+1) W A]
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (mul_pos hw ha).le
  dsimp only
  rw [cast_tailRows_gram_det hkn x,div_mul_eq_mul_div]
  apply (div_le_iff₀ hv).mpr
  apply le_of_mul_le_mul_right _ (pow_pos ha (n-k))
  rw [hdet] at hx'
  calc
    _ = c * A^n := by rw [mul_assoc,←pow_add,Nat.add_sub_of_le hkn]
    _ ≤ |M.det| := hx'
    _ ≤ (V*A^(n-k)) * Real.sqrt (U*U.transpose).det :=
      hg.trans (mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _))
    _ = _ := by
      change V * A^(n-k) * Real.sqrt (U*U.transpose).det =
        Real.sqrt (U*U.transpose).det * V * A^(n-k)
      ring

end MaynardMinorIndex

namespace MaynardMinorIndex

open NumberField Finset MaynardLattice MaynardPureNorm MaynardMaximal
open MaynardAverageAlgebra MaynardUnitMultiplicity CMGold
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {n k θ : ℕ}

theorem norm_embedVector_eq_det (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (x : Fin n → ℤ) :
    Algebra.norm ℤ (embedVector hn E x) = (mulMatrix (θ:ℤ) x).det := by
  have hx : (MaynardPureNorm.basis hn (θ:ℤ)).equivFun.symm x =
      element n (θ:ℤ) (coefficients x) := by
    rw [Module.Basis.equivFun_symm_apply]
    simp only [element,basis_apply,coefficients,Fin.is_lt,↓reduceDIte]
  rw [embedVector,integer_norm,hx]
  exact (det_eq_norm hn (θ:ℤ) (coefficients x)).symm

theorem norm_principal_eq_det (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (x : Fin n → ℤ) :
    (spanI (embedVector hn E x)).absNorm = (mulMatrix (θ:ℤ) x).det.natAbs := by
  rw [spanI,Ideal.absNorm_span_singleton,norm_embedVector_eq_det]

private theorem sum_le_cubes (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (h4 : 3*k < n) (S : Finset (Fin n → ℤ)) (X D : ℝ)
    (hX : ∀ x ∈ S, spanI (embedVector hn E x) ∈ idealBall K ⌊X⌋₊)
    (hσ : ∀ x ∈ S, ∀ σ : K →+* ℂ, ‖σ (embedVector hn E x : K)‖ ≤ X)
    (hD : ∀ I : Ideal (𝓞 K), I ≠ 0 → ((generators K I X).card:ℝ) ≤ D) :
    (∑ x ∈ S, (minorGcd (tailRows (by omega : k ≤ n) (θ:ℤ) x):ℝ)^2) ≤
      D * ∑ I ∈ idealBall K ⌊X⌋₊,
        ∑ g ∈ I.absNorm.divisors.filter (fun g => g^3 ∣ I.absNorm), (g:ℝ)^2 := by
  let hkn := (by omega : k ≤ n)
  let J := fun x => spanI (embedVector hn E x)
  let G := fun x => minorGcd (tailRows hkn (θ:ℤ) x)
  rw [←sum_fiberwise_of_maps_to (g:=J) hX,mul_sum]
  apply sum_le_sum
  intro I hI
  let T := S.filter (fun x => J x = I)
  let Q := I.absNorm.divisors.filter (fun g => g^3 ∣ I.absNorm)
  have hi := (mem_idealBall.mp hI).1
  have hq : I.absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hi
  have hc : (T.card:ℝ) ≤ D := by
    apply le_trans _ (hD I hi)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (embedVector hn E) _ (embedVector_injective hn E).injOn
    intro x hx
    obtain ⟨hxs,hxI⟩ := mem_filter.mp hx
    exact (mem_generators K).mpr ⟨hxI,hσ x hxs⟩
  have hg (x) (hx : x ∈ T) : G x ∈ Q := by
    have he : spanI (embedVector hn E x) = I := (mem_filter.mp hx).2
    have hp : G x ^ 3 ∣ I.absNorm := by
      rw [←he,norm_principal_eq_det]
      exact tail_minorGcd_pow_dvd hkn h4.le _ _
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨((dvd_refl _).pow (by decide : 3≠0)).trans hp,hq⟩,hp⟩
  calc
    _ ≤ ∑ _x ∈ T, ∑ g ∈ Q, (g:ℝ)^2 := by
      apply sum_le_sum
      intro x hx
      exact single_le_sum (f:=fun g : ℕ => (g:ℝ)^2) (fun _ _ => sq_nonneg _) (hg x hx)
    _ = (T.card:ℝ) * ∑ g ∈ Q, (g:ℝ)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (sum_nonneg fun _ _ => sq_nonneg _)

private theorem log_rescale (n : ℕ) {W R p : ℝ} (hW : 1 ≤ W) (hR : 0 < R) (hp : 0 ≤ p) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ A : ℝ, 1 ≤ A →
      R * (W*A^n) * (1+Real.log (W*A^n))^p ≤ L*A^n*(1+Real.log A)^L := by
  let V := 1+Real.log W+(n:ℝ)
  have hw := zero_lt_one.trans_le hW
  have hlog := Real.log_nonneg hW
  have hv : 0 < V := by unfold V; positivity
  let L := max (max 1 p) (R*W*V^p)
  have hl : 1 ≤ L := (le_max_left 1 p).trans (le_max_left ..)
  refine ⟨L,hl,fun A hA => ?_⟩
  have ha := zero_lt_one.trans_le hA
  have hla := Real.log_nonneg hA
  have hlx := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ (n:=n) hA))
  have hle : 1+Real.log (W*A^n) ≤ V*(1+Real.log A) := by
    rw [Real.log_mul hw.ne' (pow_ne_zero _ ha.ne'), Real.log_pow]
    unfold V
    nlinarith [mul_nonneg hlog hla]
  calc
    _ ≤ R * (W*A^n) * (V*(1+Real.log A))^p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle hp) (by positivity)
    _ = R*W*V^p * A^n * (1+Real.log A)^p := by
      rw [Real.mul_rpow hv.le (by positivity)]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
      (Real.rpow_le_rpow_of_exponent_le (by linarith)
        ((le_max_right 1 p).trans (le_max_left ..))) (by positivity) (by positivity)

theorem tail_minor_sum_of_cubes (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (h4 : 3*k < n) (C : ℝ) {P : ℝ} (hP : 1 ≤ P)
    (hcube : ∀ X : ℝ, 1 ≤ X →
      (∑ I ∈ idealBall K ⌊X⌋₊, ∑ g ∈ I.absNorm.divisors.filter (fun g => g^3 ∣ I.absNorm),
        (g:ℝ)^2) ≤ P*X*(1+Real.log X)^P) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ A : ℝ, 1 ≤ A → ∀ S : Finset (Fin n → ℤ),
      (∀ x ∈ S, x ≠ 0) → (∀ x ∈ S, ∀ i, |(x i:ℝ)| ≤ C*A) →
      (∑ x ∈ S, (minorGcd (tailRows (by omega : k ≤ n) (θ:ℤ) x):ℝ)^2) ≤
        L*A^n*(1+Real.log A)^L := by
  let W := max 1 (max ((n.factorial:ℝ)*(max 1 (θ:ℝ)*C)^n) ((n:ℝ)*max 1 (θ:ℝ)*C))
  have hw : 1 ≤ W := le_max_left ..
  have hp := zero_lt_one.trans_le hP
  obtain ⟨D,hD,hgen⟩ := generator_multiplicity K
  let d := Module.finrank ℚ K
  obtain ⟨L,hL,hlog⟩ := log_rescale n hw (mul_pos hD hp)
    (show 0 ≤ (d:ℝ)+P by positivity)
  refine ⟨L,hL,fun A hA S hne hcoord => ?_⟩
  let X := W*A^n
  have ha := zero_lt_one.trans_le hA
  have hx : 1 ≤ X := one_le_mul_of_one_le_of_one_le hw (one_le_pow₀ hA)
  have hl := Real.log_nonneg hx
  have hmap (x) (hx : x ∈ S) : spanI (embedVector hn E x) ∈ idealBall K ⌊X⌋₊ := by
    refine mem_idealBall.mpr ⟨spanI_eq_zero.not.mpr (embedVector_ne_zero hn E (hne x hx)),?_⟩
    apply Nat.le_floor
    calc
      _ ≤ (n.factorial:ℝ)*(max 1 (θ:ℝ)*(C*A))^n := principal_norm_bound hn E x _ (hcoord x hx)
      _ = (n.factorial:ℝ)*(max 1 (θ:ℝ)*C)^n*A^n := by rw [← mul_assoc,mul_pow,mul_assoc]
      _ ≤ X := mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) (by positivity)
  have hσ (x) (hx : x ∈ S) (σ : K →+* ℂ) :
      ‖σ (embedVector hn E x : K)‖ ≤ X := by
    apply (embedding_bound hn E x _ (hcoord x hx) σ).trans
    rw [← mul_assoc]
    exact mul_le_mul ((le_max_right ..).trans (le_max_right ..)) (le_self_pow₀ hA hn.ne')
      ha.le (zero_le_one.trans hw)
  have hG := sum_le_cubes hn E h4 S X (D*(1+Real.log X)^d) hmap hσ
    (fun I hi => hgen I X hi hx)
  apply hG.trans
  apply (mul_le_mul_of_nonneg_left (hcube X hx)
    (show 0 ≤ D*(1+Real.log X)^d by positivity)).trans
  apply le_trans _ (hlog A hA)
  change D*(1+Real.log X)^d*(P*X*(1+Real.log X)^P) ≤ D*P*X*(1+Real.log X)^((d:ℝ)+P)
  rw [Real.rpow_add (by positivity),Real.rpow_natCast]
  exact le_of_eq (by ring)

theorem tail_minor_sum (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) (C : ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ A : ℝ, 1 ≤ A → ∀ S : Finset (Fin n → ℤ),
      (∀ x ∈ S, x ≠ 0) → (∀ x ∈ S, ∀ i, |(x i:ℝ)| ≤ C*A) →
      (∑ x ∈ S, (minorGcd (tailRows (by omega : k ≤ n) (θ:ℤ) x):ℝ)^2) ≤
        L*A^n*(1+Real.log A)^L := by
  have hn' : 0 < n := by omega
  let := radicalField hn' hθ
  let := radical_number_field hn' hθ
  let E : RationalOrder n θ ≃ₐ[ℚ] RadicalAlgebra n θ := (RingEquiv.refl _).toRatAlgEquiv
  obtain ⟨P,hP,h⟩ := MaynardFourth.cube_sum (RadicalAlgebra n θ) 1 one_pos
  exact tail_minor_sum_of_cubes hn' E hn C hP (by simpa only [one_mul] using h)

end MaynardMinorIndex

namespace MaynardMinorIndex

open MaynardLattice Finset

variable {n k θ : ℕ} {c C : ℝ}

theorem tail_covolume_sum (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) (hc : 0 < c) (hC : 0 < C) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ A : ℝ, 1 ≤ A → ∀ S : Finset (Fin n → ℤ),
      (∀ x ∈ S, ∀ i, |(x i:ℝ)| ≤ C*A) →
      (∀ x ∈ S, c*A^n ≤ |((mulMatrix (θ:ℤ) x).det:ℝ)|) →
      (∑ x ∈ S, 1 / (tailCovolume (by omega : k ≤ n) θ x)^2) ≤
        L*A^(n-2*k)*(1+Real.log A)^L := by
  have hkn : k ≤ n := by omega
  have hn' : 0 < n := by omega
  obtain ⟨P,hP,hminor⟩ := tail_minor_sum hk hn hθ C
  obtain ⟨D,hD,hgram⟩ := tail_gram_lower hkn θ hc hC
  let L := max P (P/D^2)
  have hl : P ≤ L := le_max_left ..
  refine ⟨L,hP.trans hl,fun A hA S hcoord hdet => ?_⟩
  have ha := zero_lt_one.trans_le hA
  have hne (x) (hx : x ∈ S) : x ≠ 0 := by
    intro he
    have ht := (mul_pos hc (pow_pos ha n)).trans_le (hdet x hx)
    have hm : mulMatrix (θ:ℤ) x = 0 := by
      ext i j
      simp [he,mulMatrix,coefficients]
    let : NeZero n := ⟨hn'.ne'⟩
    simp [hm] at ht
  let U := fun x => tailRows hkn (θ:ℤ) x
  have ht (x) (hx : x ∈ S) : 1/(tailCovolume hkn θ x)^2 ≤
      (minorGcd (U x):ℝ)^2 / (D*A^k)^2 := by
    have hg := hgram A hA x (hcoord x hx) (hdet x hx)
    unfold tailCovolume
    dsimp only
    rw [div_pow,div_div_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ (mul_pos hD (pow_pos ha _)).le hg _)
  have hlog := Real.log_nonneg hA
  have hp := zero_lt_one.trans_le hP
  calc
    _ ≤ ∑ x ∈ S, (minorGcd (U x):ℝ)^2 / (D*A^k)^2 := sum_le_sum ht
    _ ≤ P*A^n*(1+Real.log A)^P / (D*A^k)^2 := by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right (hminor A hA S hne hcoord) (sq_nonneg _)
    _ = P/D^2*A^(n-2*k)*(1+Real.log A)^P := by
      have he : A^n = A^(n-2*k)*(A^k)^2 := by
        rw [←pow_mul, Nat.mul_comm k 2, ←pow_add, Nat.sub_add_cancel (by omega : 2*k ≤ n)]
      rw [he]
      field_simp
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hl) (by positivity) (by positivity)

end MaynardMinorIndex
