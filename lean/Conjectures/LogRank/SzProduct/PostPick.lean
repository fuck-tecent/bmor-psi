import Conjectures.LogRank.SzProduct.GramDrop
import Conjectures.LogRank.SzProduct.TraceObservation

/- Progress in Song and Zhang's row iteration (Lemma 3.11). A logarithmic
potential and the divergence from the original row law can be charged together,
so that no exceptional rows or output cells need to be deleted. -/
namespace SZC.Post
open Matrix Finset
open scoped MatrixOrder
noncomputable section
variable {X d : Type} [Fintype X] [Fintype d]

def charge (A B F H : ℝ) := 40*(A+4)*Real.log (1+F) + H/B

lemma tangent {f F : ℝ} (hf : 0 ≤ f) (hF : 0 ≤ F) :
    (1+F) * (Real.log (1+f) - Real.log (1+F)) ≤ f - F := by
  have h0 : 0 < 1+F := by positivity
  have h := Real.log_le_sub_one_of_pos (show 0 < (1+f)/(1+F) by positivity)
  rw [Real.log_div (by positivity) h0.ne'] at h
  refine (mul_le_mul_of_nonneg_left h h0.le).trans_eq ?_
  rw [mul_sub, mul_div_cancel₀ _ h0.ne', mul_one]
  ring

lemma finite_progress {μ : X → ℝ} {F H A B R : ℝ} {f g : X → ℝ}
    (hμ : Law μ) (ha : 0 ≤ A) (hb : 0 < B) (hr : 1/2 < R) (hf : ∀ x, 0 ≤ f x)
    (hF : 0 ≤ F) (hu : F ≤ A*R+1) (hl : ∑ x, μ x*f x ≤ F - R/20)
    (hi : ∑ x, μ x*g x ≤ H+B) :
    ∃ x, charge A B (f x) (g x) + 1 ≤ charge A B F H := by
  have h1 : (1+F)*((∑ x, μ x * Real.log (1+f x)) - Real.log (1+F)) ≤ -(R/20) := by
    have hw := sum_le_sum (s := univ) fun x _ =>
      mul_le_mul_of_nonneg_left (tangent (hf x) hF) (hμ.1 x)
    simp only [mul_left_comm (μ _) (1+F),mul_sub, sum_sub_distrib,← Finset.mul_sum,
      ← Finset.sum_mul, hμ.2, one_mul] at hw
    rw [mul_sub]
    linarith only [hw,hl]
  have h2 : 40*(A+4)*(∑ x, μ x * Real.log (1+f x)) + 2 ≤
      40*(A+4)*Real.log (1+F) := by
    have hw := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 40*(A+4) by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < 1+F by positivity)
    linarith only [hw,hu,hr]
  have h3 : (∑ x, μ x*g x) / B ≤ H/B + 1 := by
    exact (div_le_div_of_nonneg_right hi hb.le).trans_eq (by rw [add_div,div_self hb.ne'])
  apply some_le hμ
  unfold charge
  simp only [mul_add (μ _),mul_one,← mul_div_assoc, mul_left_comm (μ _) (40*(A+4)),sum_add_distrib,
    ← Finset.mul_sum,← sum_div,hμ.2]
  linarith only [h2,h3]

omit [Fintype X] in
lemma points_bound (S : Matrix X d ℝ) (W : Matrix d d ℝ)
    (h : ∀ x, (∑ i, (W *ᵥ S x) i ^ 2) ≤ 17) (x : X) :
    Gram.points S W x ⬝ᵥ Gram.points S W x ≤ 17/4 := by
  have e : Gram.points S W x = (1/2:ℝ) • (W *ᵥ S x) := by
    funext i
    simp only [Gram.points,Matrix.smul_apply,Matrix.mul_apply,transpose_apply,Pi.smul_apply,
      Matrix.mulVec,dotProduct,mul_comm (S x _)]
  rw [e,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← Trace.sq_dot]
  linarith only [h x]

lemma scaled_info {n L : ℕ} {t c : ℝ} {μ : X → ℝ} {Z : Matrix X d ℝ}
    (hc : 0 < c) (hl : c ≤ 4*t*L) (hm : Law μ)
    (hnorm : ∀ x, Z x ⬝ᵥ Z x ≤ 17/4) :
    (4 + 4*(∑ x, μ x * (Z x ⬝ᵥ Z x)) / (1/(2*c))) * Real.log ((n:ℝ)+2)
      ≤ (4+4*(17/4)*(2*(4*t*L))) * Real.log ((n:ℝ)+2) := by
  have hh : (∑ x, μ x * (Z x ⬝ᵥ Z x)) ≤ 17/4 := by
    refine (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hnorm x) (hm.1 x))).trans_eq ?_
    rw [← sum_mul,hm.2,one_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  rw [one_div, div_inv_eq_mul]
  exact add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num))
    (mul_le_mul_of_nonneg_left hl (by norm_num)) (by positivity) (by norm_num))

variable [DecidableEq X] [DecidableEq d]

lemma potential_pos {t : ℝ} {L : ℕ} {Z S : Matrix X d ℝ} {μ : X → ℝ} {D : Matrix d d ℝ}
    (ht : 0 < t) (hz : Function.Injective Z) (hμ : Law μ) :
    0 ≤ Gram.potential t L Z S μ D := by
  refine sum_nonneg fun k hk => mul_nonneg (by positivity) (sum_nonneg fun i _ =>
    mul_nonneg (hμ.1 i) ?_)
  apply Real.log_nonneg
  have hm := Gram.scaleForm_psd (ht.trans_le (Gram.level_ge ht.le
    (Nat.le_of_lt_succ (mem_range.mp hk)))) hz S (Gram.metric D) i
  rw [← Matrix.det_one (n := d) (R := ℝ)]
  exact Reg.mono_det PosDef.one (le_add_of_nonneg_right
    (hm.smul (by positivity : 0 ≤ (Gram.cut (Fintype.card d) k ^ 2)⁻¹)).nonneg)

theorem pick {n L j : ℕ} {t : ℝ} {Z S : Matrix X d ℝ} {μ p₀ : X → ℝ}
    {D : Matrix d d ℝ} {P : ℕ → X → Matrix d d ℝ}
    (s : Gram.Selection t L Z S μ D P j) (hn : 2 ≤ n) (hm : Fintype.card X ≤ 2^n)
    (hd : Fintype.card d ≤ n+1) (hdim : 0 < Fintype.card d)
    (ht : 1 ≤ t) (hz : Function.Injective Z) (hnorm : ∀ x, Z x ⬝ᵥ Z x ≤ 17/4)
    (hμ : Law μ) (hp : Full p₀) (hD : 1 ≤ D)
    (h : (∑ i ∈ univ.filter (fun i => P 0 i = 0), μ i) < 1/2) :
    let A := (L+1:ℝ)*(Gram.logCap (Fintype.card d) L + 3)
    let B := (4+4*(17/4)*(2*(4*t*L)))*Real.log ((n:ℝ)+2)
    ∃ (x:X) (ν:X→ℝ), Law ν ∧
      charge A B (Gram.potential t L Z S ν (Gram.bump t L Z S D x)) (KL ν p₀) + 1 ≤
        charge A B (Gram.potential t L Z S μ D) (KL μ p₀) := by
  intro A B
  have ht' := zero_lt_one.trans_le ht
  have ha : 0 ≤ A := by
    have h0 : 0 ≤ Gram.logCap (Fintype.card d) L :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    unfold A
    positivity
  have hb : 0 < B := by
    have h0 := Real.log_pos (show (1:ℝ) < n+2 by linarith [Nat.cast_nonneg (α:=ℝ) n])
    unfold B
    positivity
  obtain ⟨hr,hj,_⟩ := s.next h
  let c := Gram.factorScale (Gram.level t L j) (Gram.level t L (j+1))
  have hc : 0 < c := Gram.factorScale_pos ht' hj
  obtain ⟨R,hR,he,hρ,hx,hi⟩ := gaussian_channel n hn hm hd μ hμ Z (1/(2*c)) (by positivity)
  rw [← Gram.channel_weight μ Z hc] at he
  let Q : Trace.View μ X := ⟨μ,posterior μ R,hμ,hρ,hx⟩
  have hinfo : (∑ x, μ x * KL (posterior μ R x) p₀) ≤ KL μ p₀ + B := by
    rw [show (∑ x, μ x * KL (posterior μ R x) p₀) = KL μ p₀ + Q.info from Q.info_total hp]
    exact add_le_add le_rfl (hi.trans (scaled_info hc (Gram.factorScale_le ht' hj) hμ hnorm))
  have hdrop := s.drop ht hz hμ.1 hD hdim h hR he
  obtain ⟨x,hx⟩ := finite_progress hμ ha hb hr
    (fun x => potential_pos ht' hz (hρ x)) (s.nonneg hμ.1) s.upper hdrop hinfo
  exact ⟨x,posterior μ R x,hρ x,hx⟩

end
end SZC.Post
