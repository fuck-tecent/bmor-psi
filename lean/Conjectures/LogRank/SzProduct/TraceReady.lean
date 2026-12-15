import Conjectures.LogRank.SzProduct.Orientation
import Conjectures.LogRank.SzProduct.TraceObservation
import Conjectures.LogRank.SzProduct.PostVariance
import Conjectures.LogRank.SzProduct.Tree
import Conjectures.LogRank.SzProduct.Gram

/- Song–Zhang, Lemma 3.13, from the prepared anchors to all the local
observations needed in Lemma 3.11. The height used in the tree expansion
is rounded up by replacing log base 8 with the natural logarithm. -/
namespace SZC.Trace
open Matrix Finset
open scoped MatrixOrder
noncomputable section

def depth (n : ℕ) := ⌈Real.log n⌉₊
def height (n : ℕ) := 12 * (2 * (depth n + 1) + 1) * (depth n + 1)
def scale (n : ℕ) (k : ℝ) := 64*k*(2*(height n:ℝ)+1)
def fee (n : ℕ) (k : ℝ) := 2 + (depth n:ℝ)*(4+4*k)*Real.log ((n:ℝ)+2)

lemma scale_one (n : ℕ) {k : ℝ} (hk : 1 ≤ k) : 1 ≤ scale n k := by
  unfold scale
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hk)
    (le_add_of_nonneg_left (by positivity))

lemma fee_nonneg (n : ℕ) {k : ℝ} (hk : 0 ≤ k) : 0 ≤ fee n k := by
  have hlog : 0 ≤ Real.log ((n:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  unfold fee
  positivity

lemma depth_le (n : ℕ) : (depth n : ℝ) ≤ Real.log (n:ℝ) + 1 := by
  cases n with
  | zero => simp [depth]
  | succ m =>
    exact (Nat.ceil_lt_add_one (Real.log_nonneg (by exact_mod_cast Nat.succ_pos m))).le

lemma height_ok {n : ℕ} (hn : 0 < n) :
    ((n:ℝ)^12)^(2*(depth n+1)+1) ≤ (8:ℝ)^(height n) := by
  have he : (n:ℝ) ≤ (8:ℝ)^(depth n+1) := by
    calc
      _ = Real.exp (Real.log (n:ℝ)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((↑(depth n+1:ℕ):ℝ) * 1) := by
        apply Real.exp_le_exp.mpr
        rw [mul_one]
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
      _ ≤ _ := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) _
  rw [← pow_mul, height, Nat.mul_comm (12*(2*(depth n+1)+1)) (depth n + 1), pow_mul (8:ℝ)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) he _

lemma Tower.expansion {n : ℕ} {k : ℝ} {ι τ : Type} [Fintype ι] [Fintype τ]
    [DecidableEq ι] {T W : Matrix ι ι ℝ} {a : Matrix τ ι ℝ}
    {F : ℕ → Matrix ι ι ℝ} (H : Tower (n:ℝ) k T W a F)
    (hn : 3 ≤ n) (hk : 1 ≤ k) {d : ℝ} (hd : 0 < d) (hdn : d ≤ (n:ℝ)+1)
    (ht : Tᵀ = T) (hw : Wᵀ = W) {J : Matrix ι ι ℝ} (hj : J.PosSemidef)
    (hw2 : W*W = 1 + J + d⁻¹ • (T*T)) :
    a * F (depth n + 1) * aᵀ ≤ Gram.entryExp (2 * scale n k) (a * (W * W) * aᵀ) := by
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨h₁,h₂,h₃⟩ := H.gram_bounds hn' (zero_le_one.trans hk) hd hdn ht hw hj hw2
  let N := fun i => gram a (F i)
  have h := Tree.expansion N (depth n+1) (height n) ((n:ℝ)^12) k
    (one_le_pow₀ (by linarith only [hn'])) hk (fun i _ => h₁ i) (fun i _ => h₂ i)
    (fun i _ => h₃ i) (by unfold height; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
    (height_ok (by omega : 0 < n))
  have he : N 0 = a * (W * W) * aᵀ := by unfold N gram; rw [H.initial]
  rw [he] at h
  exact h

end
end SZC.Trace

namespace SZC
open Matrix Finset
open scoped MatrixOrder
noncomputable section

variable {n m l d : ℕ} {k : ℝ} {p : Fin m → ℝ} {q : Fin l → ℝ}
  {s : Matrix (Fin m) (Fin d) ℝ} {v : Fin l → Fin d → ℝ}
  {σ : Fin d → ℝ} {W J : Matrix (Fin d) (Fin d) ℝ}

lemma Anchors.square_ge_one (H : Anchors n k p q s v σ W J) : 1 ≤ W*W := by
  let T := diagonal fun i => (σ i)⁻¹
  have hpos : (T*T).PosSemidef := by
    simpa only [T,conjTranspose_eq_transpose_of_trivial,diagonal_transpose] using
      posSemidef_conjTranspose_mul_self T
  rw [H.eq]
  exact (le_add_of_nonneg_right H.hj.nonneg).trans
    (le_add_of_nonneg_right (hpos.smul (inv_nonneg.mpr H.hd.le)).nonneg)

theorem Anchors.localize (H : Anchors n k p q s v σ W J)
    (hn : 3 ≤ n) (hl : l ≤ 2^n) (hd : d ≤ n+1) (hk : 1 ≤ k)
    (hk2 : k^2 ≤ (n:ℝ)) (hk3 : 10^12*(n:ℝ) ≤ k^3) (x : Fin m) :
    ∃ (Z : Type) (_ : Fintype Z) (P : Trace.View q Z) (pred : Z → Fin d → ℝ),
      P.info ≤ Trace.fee n k ∧
        trace (Gram.Jgram (Trace.scale n k) (Gram.points s W) s x *
          Post.covariance P.wt P.row v pred) ≤ 16 * (d:ℝ) * (n:ℝ)⁻¹^10 := by
  let T := diagonal fun i => (σ i)⁻¹
  let a := Gram.diff s x
  let L := 10^8*(n:ℝ)/k/k
  have hnr : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd' : (Fintype.card (Fin d):ℝ) ≤ (n:ℝ)+1 := by
    rw [Fintype.card_fin]; exact_mod_cast hd
  have hk' : 0 < k := zero_lt_one.trans_le hk
  have hL : 0 < L := by unfold L; positivity
  have hr : L/k ≤ 1/10000 := by
    unfold L
    rw [div_le_iff₀ hk',div_le_iff₀ hk',div_le_iff₀ hk']
    linarith only [hk3]
  obtain ⟨F,hF⟩ := Trace.tower_exists (n:ℝ) k hk'.le T W H.hw H.sq a
  have ht : trace ((F 1)⁻¹) ≤ L*k := by
    unfold L
    rw [div_mul_cancel₀ _ hk'.ne']
    exact Trace.first_trace (by linarith only [hnr]) hk' hk2 H.hd hd'
      H.hs H.inv H.ht H.hj H.hw H.eq (H.lists x) hF.first
  have hb (j : Fin m) (y : Fin l) :
      a j ⬝ᵥ Trace.signed (s x) v y = 0 ∨ a j ⬝ᵥ Trace.signed (s x) v y = 1 := by
    apply Trace.signed_bits (s x) s v (H.sign x) H.sign a _ j y
    intro i r
    simp only [a,Gram.diff,Gram.center,Matrix.smul_apply, Matrix.of_apply,smul_eq_mul]
    ring
  have ch : Trace.Channel (Fin l) (Fin d) := Post.one_step
  obtain ⟨Z,hZ,P,pred,hi,hc,hz,he⟩ := hF.observation H.right ch (by omega)
    (by simpa only [Fintype.card_fin] using hl) (by simpa only [Fintype.card_fin] using hd) hk' hL hr
    H.hs H.inv H.square_ge_one ht H.gram (s x) (H.sign x) hb
    (Trace.depth n) (Nat.le_ceil _)
  refine ⟨Z,hZ,P,pred,hi,?_⟩
  have hex := hF.expansion hn hk H.hd hd' (diagonal_transpose _) H.hw H.hj H.eq
  have hs := zero_lt_one.trans_le (Trace.scale_one n hk)
  refine (Gram.error_bound H.inj H.pd hs (hF.pos _) hc hz he hex).trans_eq ?_
  rw [Fintype.card_fin]
  ring

end
end SZC
