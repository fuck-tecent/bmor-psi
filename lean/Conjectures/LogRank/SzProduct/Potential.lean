import Conjectures.LogRank.SzProduct.Orientation
import Conjectures.LogRank.SzProduct.Payoff
import Conjectures.LogRank.SzProduct.PostKL

/- Entropy cost of restriction and lower bounds for directional moments. -/

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

open Post
variable {n : ℝ} {p b : X → ℝ} {z : X → I → ℝ} {e : I → ℝ}

def keep (_p : X → ℝ) (z : X → I → ℝ) (n : ℝ) (e : I → ℝ) :=
  univ.filter fun i => (e ⬝ᵥ z i)^2 ≤ 1/(256*n)

omit [DecidableEq I] in
lemma markov (hn : 256 ≤ n) (hp : Law p)
    (h : ∑ i, p i * (e ⬝ᵥ z i)^2 < (n^16)⁻¹) :
    1 - (∑ i ∈ keep p z n e, p i) ≤ (n^10)⁻¹ := by
  have hn' : 0 < n := by linarith
  have h1 : (1 - ∑ i ∈ keep p z n e, p i) ≤
      256*n * (∑ i, p i * (e ⬝ᵥ z i)^2) := by
    rw [← hp.2,keep,sum_filter,← sum_sub_distrib,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    split_ifs with hi
    · rw [sub_self]
      exact mul_nonneg (by positivity) (mul_nonneg (hp.1 _) (sq_nonneg _))
    · rw [sub_zero,mul_left_comm]
      apply le_mul_of_one_le_right (hp.1 _)
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity)).mp (le_of_not_ge hi)
  refine h1.trans ((mul_le_mul_of_nonneg_left h.le (by positivity)).trans ?_)
  field_simp
  exact hn.trans (le_self_pow₀ (by linarith) (by decide))

lemma cost_kept (hb : Full b) (hp : Law p) (T : Finset X)
    {r : ℝ} (hr : 0 < r) :
    (∑ i ∈ T, p i * Real.log (p i/b i)) ≤
      KL p b + r - (1 - ∑ i ∈ T,p i) * Real.log r := by
  have h : (∑ i ∈ Tᶜ, p i) * Real.log r ≤
      (∑ i ∈ Tᶜ, p i * Real.log (p i / b i)) + (∑ i ∈ Tᶜ, b i) * r := by
    rw [sum_mul,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h1 := tilt_atom (hp.1 i) (hb.1 i) (Real.log r)
    rw [Real.exp_log hr] at h1
    linarith only [h1,hp.1 i]
  have h2 : (∑ i ∈ Tᶜ, b i) * r ≤ r := mul_le_of_le_one_left hr.le
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hb.law.1 i)).trans hb.2.le)
  have hs : (1 - ∑ i ∈ T, p i) = ∑ i ∈ Tᶜ, p i := by
    rw [sub_eq_iff_eq_add',sum_add_sum_compl,hp.2]
  rw [hs,KL,← sum_add_sum_compl T]
  linarith only [h,h2]

lemma cond_KL (hb : Full b) (hp : Law p) (T : Finset X)
    (ht : 0 < ∑ i ∈ T, p i) :
    KL (restrict p T) b = (∑ i ∈ T, p i * Real.log (p i/b i)) / (∑ i ∈ T,p i) -
      Real.log (∑ i ∈ T,p i) := by
  let m := ∑ i ∈ T, p i
  have h : Real.log m = ∑ i ∈ T, p i / m * Real.log m := by
    rw [← sum_mul,← sum_div,show ∑ i ∈ T,p i = m from rfl,div_self ht.ne',one_mul]
  rw [KL,sum_div,h,← sum_sub_distrib,← sum_filter_of_ne (s := univ)
    (p := fun i => i ∈ T) (by simp [restrict]; aesop)]
  simp only [filter_mem_eq_inter,univ_inter]
  refine sum_congr rfl fun i hi => ?_
  rw [restrict,ite_eq_left hi]
  rcases (hp.1 i).eq_or_lt with h|h
  · simp [← h]
  · rw [div_right_comm,Real.log_div (div_pos h (hb.1 i)).ne' ht.ne']
    ring

end
end SZC.Reg

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

open Post
variable {p b : X → ℝ} {m n V a : ℝ}

lemma loss_arith (hn : 256 ≤ n) (hm : 0 < m) (hm' : 1-m ≤ (n^10)⁻¹)
    (hl : m ≤ 1) (hv : 0 < V) (hv' : V ≤ n) (ha : a ≤ n^3) :
    V * ((a + (n^3)⁻¹ - (1-m) * Real.log (n^3)⁻¹) / m - Real.log m) ≤ V*a + 1/4 := by
  have hn' : 0 < n := by linarith
  have hd : 1-m ≤ (n^6)⁻¹ := hm'.trans (by
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by decide)))
  have hm2 : 1/2 ≤ m := by
    have h := le_self_pow₀ (by linarith : 1 ≤ n) (by decide : (6:ℕ) ≠ 0)
    have h' : (n^6)⁻¹ ≤ 1/2 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    linarith
  have h₁ : -Real.log m ≤ m⁻¹-1 := by
    simpa only [Real.log_inv] using Real.log_le_sub_one_of_pos (inv_pos.mpr hm)
  have h₂ : a+1-Real.log (n^3)⁻¹ ≤ 2*n^3 := by
    rw [Real.log_inv,Real.log_pow]
    norm_num
    have hh : 3*n + 1 ≤ n^3 := by
      have := pow_le_pow_right₀ (by linarith : 1 ≤ n) (by decide : 2 ≤ 3)
      nlinarith
    linarith [Real.log_le_sub_one_of_pos hn']
  have h₃ : (1-m)*(a+1-Real.log (n^3)⁻¹) ≤ 2*(n^3)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ 1-m)).trans ?_
    refine (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 2*n^3)).trans ?_
    field_simp
    exact le_rfl
  have h₄ : (a + (n^3)⁻¹ - (1-m) * Real.log (n^3)⁻¹) / m - Real.log m - a ≤
      6*(n^3)⁻¹ := by
    have h5 := mul_le_mul_of_nonneg_right hm2 (show 0 ≤ 6*(n^3)⁻¹ by positivity)
    have h6 := mul_le_mul_of_nonneg_left h₁ hm.le
    rw [mul_sub,mul_inv_cancel₀ hm.ne'] at h6
    rw [sub_le_iff_le_add,sub_le_iff_le_add,div_le_iff₀ hm]
    linarith only [h₃,h5,h6]
  have h₅ : V * (6*(n^3)⁻¹) ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_right hv' (by positivity : 0 ≤ 6*(n^3)⁻¹)).trans ?_
    field_simp
    nlinarith
  linarith only [h₅,mul_le_mul_of_nonneg_left h₄ hv.le]

end
end SZC.Reg

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

open Post
variable {n V : ℝ} {p b : X → ℝ} {z : X → I → ℝ} {e : I → ℝ}

lemma mass_ratio {m : ℝ} (hn : 256 ≤ n) (hm : 1 - m ≤ (n^10)⁻¹) :
    0 < m ∧ 1 ≤ m * inflate n := by
  have hn' : 0 < n := by linarith
  have h : 1 - m ≤ 1/(4*n) := by
    refine hm.trans ?_
    rw [← one_div]
    have h := pow_le_pow_right₀ (by linarith : 1 ≤ n) (by decide : 2 ≤ 10)
    gcongr
    nlinarith
  have h' : 1/(4*n) ≤ 1/2 := by gcongr; linarith
  have hi : 0 < inflate n := by unfold inflate; positivity
  refine ⟨by linarith,le_trans ?_ (mul_le_mul_of_nonneg_right
    (by linarith : 1-1/(4*n) ≤ m) hi.le)⟩
  unfold inflate
  field_simp
  nlinarith

omit [DecidableEq I] in
lemma delete (hn : 256 ≤ n) (hp : Law p) (hb : Full b)
    (hv : 0 < V) (hv' : V ≤ n) (ha : KL p b ≤ n^3)
    (h : ∑ i, p i * (e ⬝ᵥ z i)^2 < (n^16)⁻¹) :
    ∃ q : X → ℝ, Law q ∧ (∀ i, 0 < q i → 0 < p i ∧ (e ⬝ᵥ z i)^2 ≤ 1/(256*n)) ∧
      (∀ i, q i ≤ inflate n * p i) ∧ V * KL q b ≤ V * KL p b + 1/4 := by
  let T := keep p z n e
  have hm := markov hn hp h
  have hn' : 0 < n := by linarith
  obtain ⟨hm1,hm2⟩ := mass_ratio hn hm
  refine ⟨restrict p T,restrict_law hp hm1,?_,?_,?_⟩
  · intro i hi
    have hi' := restrict_mem hi
    rw [restrict,ite_eq_left hi'] at hi
    exact ⟨(div_pos_iff_of_pos_right hm1).mp hi, (mem_filter.mp hi').2⟩
  · intro i
    have hi : 0 < inflate n := by unfold inflate; positivity
    unfold restrict
    split
    · rw [div_le_iff₀ hm1, mul_comm (inflate n),mul_assoc,mul_comm (inflate n)]
      exact le_mul_of_one_le_right (hp.1 _) hm2
    · exact mul_nonneg hi.le (hp.1 _)
  · rw [cond_KL hb hp _ hm1]
    have hl : (∑ i ∈ T, p i) ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hp.1 i)).trans hp.2.le
    refine le_trans ?_ (loss_arith hn hm1 hm hl hv hv' ha)
    exact mul_le_mul_of_nonneg_left (sub_le_sub
      (div_le_div_of_nonneg_right (cost_kept hb hp T (by positivity)) hm1.le) le_rfl) hv.le

end
end SZC.Reg

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

open Post
variable {n V : ℝ} {p b : X → ℝ} {x z : X → I → ℝ} {R : Matrix I I ℝ}

def Valid (x : X → I → ℝ) (R : Matrix I I ℝ) (p : X → ℝ) :=
  0 < R.det ∧ Law p ∧ Frame (coords R x) {i | 0 < p i}

def fee (n V : ℝ) (b : X → ℝ) (z : X → I → ℝ) (p : X → ℝ) :=
  V * KL p b + Real.log (ridge (n^32)⁻¹ p z).det

def energy (n V : ℝ) (b : X → ℝ) (x : X → I → ℝ) (R : Matrix I I ℝ) (p : X → ℝ) :=
  fee n V b (coords R x) p + 32 * Fintype.card I * Real.log n +
    4 * ((Fintype.card I:ℝ) * Real.log (8*n) - Real.log R.det)

lemma lower (hn : 1 ≤ n) (hd : (Fintype.card I:ℝ) ≤ n+1)
    (hx : ∀ i j, x i j ^ 2 = 1) (h : Valid x R p) :
    V * KL p b ≤ energy n V b x R p := by
  have hn' : 0 < n := by linarith
  have hr : R.det ≤ (8*n)^Fintype.card I :=
    (det_upper h.1 hx h.2.2).trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hb := Real.log_le_log h.1 hr
  rw [Real.log_pow] at hb
  have hl : Real.log (((n^32)⁻¹ • (1:Matrix I I ℝ)).det) ≤
      Real.log (ridge (n^32)⁻¹ p (coords R x)).det :=
    mono_logdet (PosDef.one.smul (by positivity))
      (le_add_of_nonneg_right (moment_psd h.2.1 _).nonneg)
  rw [det_smul,det_one,mul_one,Real.log_pow,Real.log_inv,Real.log_pow] at hl
  norm_num at hl
  unfold energy fee
  linarith only [hb,hl]

lemma initial (hn : 256 ≤ n) (hd : (Fintype.card I:ℝ) ≤ n+1)
    (hx : ∀ i j, x i j ^ 2 = 1) (hs : Submodule.span ℝ (Set.range x) = ⊤)
    (hb : Full b) :
    Valid x (n⁻¹ • (1:Matrix I I ℝ)) b ∧
      energy n V b x (n⁻¹ • (1:Matrix I I ℝ)) b ≤ 128 * n * Real.log n := by
  have hn' : 0 < n := by linarith
  have hf := start (by linarith : 2 ≤ n) hd hx hs
  have hp := hb.law
  have ht : 0 < (n^32)⁻¹ := by positivity
  refine ⟨⟨?_,hp,?_,hf.spans⟩,?_⟩
  · rw [det_smul,det_one,mul_one]
    positivity
  · exact fun i _ => hf.small i trivial
  · have hl := mono_logdet (ridge_pos ht hp _)
      (ridge_le ht hp (fun i => hf.small i trivial))
    rw [det_smul,det_one,mul_one,Real.log_pow] at hl
    have he : 1 ≤ Real.log n :=
      (Real.le_log_iff_exp_le hn').mpr (by linarith [Real.exp_one_lt_d9])
    have hh : Real.log ((n^32)⁻¹+1) ≤ 1 := by
      have hh : (n^32)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
        (one_le_pow₀ (by linarith : 1 ≤ n))
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (n^32)⁻¹+1)]
    have hm : Real.log (8*n) ≤ 2 * Real.log n := by
      rw [Real.log_mul (by norm_num) hn'.ne']
      linarith [Real.log_le_log (by norm_num : (0:ℝ) < 8) (by linarith : (8:ℝ) ≤ n)]
    have h0 : KL b b = 0 := by simp [KL,fun i => (hb.1 i).ne']
    rw [energy,fee,h0,mul_zero,zero_add,det_smul,det_one,mul_one,Real.log_pow,Real.log_inv]
    have hh' := mul_le_mul_of_nonneg_left (hh.trans he) (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
    have hm' := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
    linarith only [hl,hh',hm',mul_le_mul_of_nonneg_right
      (by linarith : (Fintype.card I:ℝ) ≤ 2*n) (by linarith : 0 ≤ Real.log n),
      mul_nonneg hn'.le (by linarith : 0 ≤ Real.log n)]

end
end SZC.Reg

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

open Post
variable {n V : ℝ} {p b : X → ℝ} {x z : X → I → ℝ} {R : Matrix I I ℝ}

def withinSupport (p q : X → ℝ) := ∀ i, 0 < q i → 0 < p i

lemma kl_cont (hb : Full b) : Continuous fun q => KL q b := by
  have h (i : X) (q : X → ℝ) :
      q i * Real.log (q i / b i) = q i * Real.log (q i) - q i * Real.log (b i) := by
    by_cases hq : q i = 0
    · simp [hq]
    · rw [Real.log_div hq (hb.1 i).ne',mul_sub]
  simp only [KL,h]
  refine continuous_finsetSum _ fun i _ => ?_
  exact (Real.continuous_mul_log.comp (continuous_apply i)).sub
    ((continuous_apply i).mul continuous_const)

lemma optimize (hn : 0 < n) (hb : Full b) (z : X → I → ℝ) (V : ℝ)
    (hp : Law p) :
    ∃ q, Law q ∧ withinSupport p q ∧ ∀ r, Law r → withinSupport p r →
      fee n V b z q ≤ fee n V b z r := by
  let E := {q : X → ℝ | ∀ i, 0 < q i → 0 < p i}
  let K := {q : X → ℝ | Law q} ∩ E
  have hc : IsClosed E := by
    change IsClosed {q : X → ℝ | ∀ i, 0 < q i → 0 < p i}
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    by_cases h : 0 < p i
    · simp [h]
    · simpa [h] using (isClosed_le (continuous_apply i) (continuous_const (y := (0:ℝ))))
  have hk : IsCompact K := (isCompact_stdSimplex ℝ X).inter_right hc
  have hM : Continuous fun q => ridge (n^32)⁻¹ q z := by
    unfold ridge moment
    exact continuous_const.add (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).smul continuous_const)
  have h : ContinuousOn (fee n V b z) K :=
    (continuous_const.mul (kl_cont hb)).continuousOn.add
      (hM.matrix_det.continuousOn.log fun q hq =>
        (ridge_pos (by positivity : 0 < (n^32)⁻¹) hq.1 z).det_pos.ne')
  obtain ⟨q,hq,hm⟩ := hk.exists_isMinOn ⟨p,hp,fun _ h => h⟩ h
  exact ⟨q,hq.1,hq.2,fun r hr ht => hm ⟨hr,ht⟩⟩

end
end SZC.Reg

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

open Post
variable {n V : ℝ} {p b : X → ℝ} {x z : X → I → ℝ} {R : Matrix I I ℝ}

def Opt (n V : ℝ) (b : X → ℝ) (z : X → I → ℝ) (p : X → ℝ) :=
  ∀ q, Law q → withinSupport p q → fee n V b z p ≤ fee n V b z q

def Near (n V : ℝ) (b : X → ℝ) (x : X → I → ℝ) (R : Matrix I I ℝ) (p : X → ℝ) :=
  ∀ S q, Valid x S q → energy n V b x R p ≤ energy n V b x S q + 1/4

lemma near (hn : 256 ≤ n) (hd : (Fintype.card I:ℝ) ≤ n+1)
    (hx : ∀ i j, x i j ^ 2 = 1) (hs : Submodule.span ℝ (Set.range x) = ⊤)
    (hb : Full b) (hv : 0 < V) :
    ∃ R p, Valid x R p ∧ Near n V b x R p ∧ Opt n V b (coords R x) p := by
  let C := {a : ℝ | ∃ R p, Valid x R p ∧ a = energy n V b x R p}
  have h1 : 1 ≤ n := by linarith
  have hc : C.Nonempty := ⟨_,_,_,(initial (V := V) hn hd hx hs hb).1,rfl⟩
  have hl : BddBelow C := by
    refine ⟨0,?_⟩
    rintro _ ⟨R,p,h,rfl⟩
    exact (mul_nonneg hv.le (KL_nonneg h.2.1 hb)).trans (lower h1 hd hx h)
  obtain ⟨_,⟨R,p,h,rfl⟩,he⟩ := exists_lt_of_csInf_lt hc
    (show sInf C < sInf C + 1/4 by linarith)
  obtain ⟨q,hq,hq',hm⟩ := optimize (by linarith : 0 < n) hb (coords R x) V h.2.1
  refine ⟨R,q,⟨h.1,hq,fun i hi => h.2.2.small i (hq' i hi),h.2.2.spans⟩,?_,?_⟩
  · intro S u hg
    have hh : energy n V b x R q ≤ energy n V b x R p := by
      exact add_le_add (add_le_add (hm _ h.2.1 (fun _ h => h)) le_rfl) le_rfl
    exact (hh.trans he.le).trans (add_le_add (csInf_le hl ⟨S,u,hg,rfl⟩) le_rfl)
  · exact fun r hr ht => hm _ hr (fun i hi => hq' i (ht i hi))

lemma Near.budget (hn : 256 ≤ n) (hd : (Fintype.card I:ℝ) ≤ n+1)
    (hx : ∀ i j, x i j ^ 2 = 1) (hs : Submodule.span ℝ (Set.range x) = ⊤)
    (hb : Full b) (h : Valid x R p) (ho : Near n V b x R p) :
    V * KL p b ≤ 128 * n * Real.log n + 1/4 := by
  obtain ⟨hi,hh⟩ := initial (V := V) hn hd hx hs hb
  exact (lower (by linarith) hd hx h).trans
    ((ho _ _ hi).trans (add_le_add hh le_rfl))

end
end SZC.Reg

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

open Post
variable {n V : ℝ} {p b : X → ℝ} {x z : X → I → ℝ} {R : Matrix I I ℝ}

def Stable (n : ℝ) (p : X → ℝ) (z : X → I → ℝ) :=
  ∀ e ∈ Submodule.span ℝ (z '' {i | 0 < p i}), e ⬝ᵥ e = 1 →
    (n^16)⁻¹ ≤ ∑ i, p i * (e ⬝ᵥ z i)^2

lemma Near.stable (hn : 256 ≤ n) (hd : (Fintype.card I:ℝ) ≤ n+1)
    (hb : Full b) (h : Valid x R p) (ho : Near n V b x R p)
    (hv : 0 < V) (hv' : V ≤ n) (ha : KL p b ≤ n^3) :
    Stable n p (coords R x) := by
  have hn' : 0 < n := by linarith
  have h1 : 1 ≤ n := by linarith
  intro e he he'
  by_contra! hh
  obtain ⟨D,hd1,hD,hz,hf⟩ := Frame.improve h1 hd h.2.2 he' he
  obtain ⟨q,hq,hq',hi,hcost⟩ := delete hn h.2.1 hb hv hv' ha hh
  have hd' : 0 < D.det := by linarith
  have heq : coords (D*R) x = fun i => D *ᵥ coords R x i :=
    funext fun i => (mulVec_mulVec _ _ _).symm
  have hg : Valid x (D*R) q := by
    refine ⟨by rw [det_mul]; exact mul_pos hd' h.1,hq,?_⟩
    rw [heq]
    exact ⟨fun i h => hf.small i (hq' i h),hf.spans⟩
  have hp := pay (y := coords (D*R) x) h1 hd (by positivity : 0 < (n^32)⁻¹)
    he' h.2.1 hq hi (fun i hi => by rw [heq]; exact hz i (hq' i hi).1)
  have hc := ho _ _ hg
  unfold energy fee at hc
  rw [det_mul,Real.log_mul hd'.ne' h.1.ne',hD] at hc
  linarith only [hp,hcost,hc]

lemma prepare (hn : 256 ≤ n) (hd : (Fintype.card I:ℝ) ≤ n+1)
    (hx : ∀ i j, x i j ^ 2 = 1) (hs : Submodule.span ℝ (Set.range x) = ⊤)
    (hb : Full b) (hv : 1 ≤ V) (hv' : V ≤ n) :
    ∃ R p, Valid x R p ∧ Opt n V b (coords R x) p ∧ Stable n p (coords R x) ∧
      V * KL p b ≤ 128*n*Real.log n + 1/4 := by
  have hv1 : 0 < V := by linarith
  obtain ⟨R,p,h,ho,hm⟩ := near hn hd hx hs hb hv1
  have hb' := ho.budget hn hd hx hs hb h
  refine ⟨R,p,h,hm,ho.stable hn hd hb h hv1 hv' ?_,hb'⟩
  refine (le_mul_of_one_le_left (KL_nonneg h.2.1 hb) hv).trans (hb'.trans ?_)
  have hx := Real.log_le_sub_one_of_pos (by linarith : 0 < n)
  have hh : 256*n^2 ≤ n^3 := by rw [pow_succ n 2,mul_comm]; gcongr
  nlinarith

end
end SZC.Reg
