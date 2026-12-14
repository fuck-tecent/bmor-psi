import Mathlib.Data.Finset.Functor
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- For each horizontal interval first take its residue mean. We then sum
   the deviations of the row means by parts against the exact row lengths. -/
open Finset
noncomputable section
namespace SignedDomain

variable {q : ℕ} [NeZero q] {B : ℝ}

def avg (f : ZMod q → ℂ) : ℂ := (∑ x, f x) / (q:ℂ)

lemma avg_bound (f : ZMod q → ℂ) (hf : ∀ x, ‖f x‖ ≤ B) : ‖avg f‖ ≤ B := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  rw [avg,norm_div,Complex.norm_natCast,div_le_iff₀ hq]
  refine (norm_sum_le ..).trans ((sum_le_sum fun i _ => hf i).trans_eq ?_)
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_comm]

lemma block (f : ZMod q → ℂ) (m : ℕ) :
    ∑ i ∈ range q, (f (↑(m+i : ℕ)) - avg f) = 0 := by
  have he : ∑ i ∈ range q, f (↑(m+i : ℕ)) = ∑ z, f z := by
    refine sum_bij' (fun i _ => (↑(m+i : ℕ) : ZMod q)) (fun z _ => (z-m).val)
      (fun i _ => mem_univ _) (fun z _ => mem_range.mpr (ZMod.val_lt _)) ?_ ?_ (fun i _ => rfl)
    · intro i hi
      rw [Nat.cast_add,add_sub_cancel_left,ZMod.val_natCast_of_lt (mem_range.mp hi)]
    intro z _
    rw [Nat.cast_add,ZMod.natCast_zmod_val,add_sub_cancel]
  rw [sum_sub_distrib,he,sum_const,card_range,nsmul_eq_mul,avg,mul_div_cancel₀ _ (by exact_mod_cast (NeZero.ne q)),sub_self]

lemma rem_bound (f : ZMod q → ℂ) (hb : 0 ≤ B) (hf : ∀ x, ‖f x‖ ≤ B) (m n : ℕ) :
    ‖∑ i ∈ range n, (f (↑(m+i : ℕ)) - avg f)‖ ≤ 2*q*B := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hl : n < q
    · refine (norm_sum_le ..).trans ((sum_le_sum (g := fun _ => B+B)
        fun i _ => (norm_sub_le ..).trans (add_le_add (hf _) (avg_bound f hf))).trans ?_)
      rw [sum_const,card_range,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl.le) (add_nonneg hb hb)).trans_eq (by ring)
    have hp := NeZero.pos q
    have hs := sum_range_add (fun i => f (↑(m+i : ℕ)) - avg f) (n-q) q
    rw [Nat.sub_add_cancel (by omega : q ≤ n)] at hs
    simp only [← Nat.add_assoc,block,add_zero] at hs
    rw [hs]
    exact ih (n-q) (by omega)

lemma line (f : ZMod q → ℂ) (hb : 0 ≤ B) (hf : ∀ x, ‖f x‖ ≤ B) (m n : ℕ) :
    ‖(∑ x ∈ Icc m n, f (x:ZMod q)) - ((Icc m n).card:ℂ) * avg f‖ ≤ 2*q*B := by
  rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib,← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
  exact rem_bound f hb hf m _

def tv (L : ℕ → ℕ) (M : ℕ) : ℤ :=
  ∑ y ∈ Ico 1 M, |(L (y+1):ℤ) - (L y:ℤ)|

lemma parts (w : ℕ → ℂ) (d : ℕ → ℂ) (M : ℕ) (hm : 1 ≤ M) :
    ∑ y ∈ Icc 1 M, w y*d y =
    w M * (∑ y ∈ Icc 1 M, d y) +
    ∑ y ∈ Ico 1 M, (w y-w (y+1)) * (∑ i ∈ Icc 1 y, d i) := by
  induction M, hm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),sum_Icc_succ_top (by omega : 1 ≤ n+1),
      sum_Ico_succ_top hn,ih]
    ring

lemma weighted (L : ℕ → ℕ) (M : ℕ) (hm : 1 ≤ M) (f : ZMod q → ℂ)
    (hb : 0 ≤ B) (hf : ∀ x, ‖f x‖ ≤ B) :
    ‖∑ y ∈ Icc 1 M, (L y:ℂ) * (f (y:ZMod q)-avg f)‖ ≤
      ((L M:ℝ) + (tv L M:ℝ)) * (2*q*B) := by
  let d (y : ℕ) := f (y:ZMod q)-avg f
  have hd (n : ℕ) : ‖∑ i ∈ Icc 1 n, d i‖ ≤ 2*q*B := by
    unfold d
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    exact line f hb hf 1 n
  rw [parts (fun y => (L y:ℂ)) d M hm,add_mul]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hd M) (by positivity)
  rw [tv,Int.cast_sum,sum_mul]
  refine (norm_sum_le ..).trans (sum_le_sum fun y _ => ?_)
  rw [norm_mul,norm_sub_rev,← Int.cast_natCast (R:=ℂ),← Int.cast_natCast (R:=ℂ) (L y),
    ← Int.cast_sub,Complex.norm_intCast,Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (hd y) (abs_nonneg _)

lemma plane (M N : ℕ) (hm : 1 ≤ M) (m L : ℕ → ℕ)
    (hlen : ∀ y, (Icc (m y+1) N).card = L y)
    (F : ZMod q → ZMod q → ℂ) (hb : 0 ≤ B) (hf : ∀ y x, ‖F y x‖ ≤ B) :
    ‖(∑ y ∈ Icc 1 M, ∑ x ∈ Icc (m y+1) N, F (y:ZMod q) (x:ZMod q)) -
      (↑(∑ y ∈ Icc 1 M, L y) : ℂ) * avg (fun y => avg (F y))‖ ≤
    2*q*((M:ℝ)+L M+(tv L M:ℝ))*B := by
  let f (y : ZMod q) := avg (F y)
  let R (y : ℕ) := ∑ x ∈ Icc (m y+1) N, F (y:ZMod q) (x:ZMod q)
  have he (y : ℕ) : ‖R y - (L y:ℂ)*f y‖ ≤ 2*q*B := by
    rw [← hlen]
    exact line (F y) hb (hf y) _ _
  have ha : ‖∑ y ∈ Icc 1 M, (R y - (L y:ℂ)*f y)‖ ≤ (M:ℝ)*(2*q*B) := by
    refine (norm_sum_le ..).trans ((sum_le_sum fun y _ => he y).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  have hw := weighted L M hm f hb (fun y => avg_bound (F y) (hf y))
  rw [Nat.cast_sum,sum_mul,← sum_sub_distrib]
  have hid (y : ℕ) : R y - (L y:ℂ) * avg f =
      R y - (L y:ℂ)*f y + (L y:ℂ)*(f y - avg f) := by ring
  change ‖∑ y ∈ Icc 1 M, (R y - (L y:ℂ)*avg f)‖ ≤ _
  simp_rw [hid,sum_add_distrib]
  exact (norm_add_le ..).trans ((add_le_add ha hw).trans_eq (by ring))

lemma mean_pair (F : ZMod q → ZMod q → ℂ) :
    avg (fun y => avg (F y)) =
      (1 / (↑((q:ℝ)^2):ℂ)) * ∑ z : ZMod q × ZMod q, F z.2 z.1 := by
  simp only [avg,Fintype.sum_prod_type_right,Complex.ofReal_pow,Complex.ofReal_natCast]
  simp only [div_eq_mul_inv]
  rw [← sum_mul]
  ring

variable {k : ℕ}

lemma variation (N : ℕ) (A : Fin (k+1) → ℕ → ℤ) (m L : ℕ → ℕ)
    (hs : ∀ y, m y = univ.sup (fun i => (-A i y).toNat))
    (hl : ∀ y, L y = N - min N (m y)) (M : ℕ) :
    tv L M ≤ ∑ i, ∑ y ∈ Ico 1 M, |A i (y+1) - A i y| := by
  have step (a b : ℕ) :
      (L a:ℤ) - L b ≤ ∑ i, |A i a - A i b| := by
    obtain ⟨i,hi,he⟩ := univ.exists_mem_eq_sup univ_nonempty (fun i => (-A i b).toNat)
    have hb : m b = (-A i b).toNat := (hs b).trans he
    have ha : (-A i a).toNat ≤ m a := by rw [hs]; exact le_sup (f := fun j => (-A j a).toNat) hi
    refine le_trans ?_ (single_le_sum (f := fun j => |A j a - A j b|)
      (fun j _ => abs_nonneg _) hi)
    rw [hl,hl,abs_eq_max_neg]
    omega
  unfold tv
  rw [sum_comm (s := univ)]
  refine sum_le_sum fun y _ => abs_sub_le_iff.mpr ⟨step _ _,?_⟩
  simpa only [abs_sub_comm (A _ y)] using step y (y+1)

lemma row (N : ℕ) (P : Fin (k+1) → Polynomial ℤ) (y : ℕ)
    [DecidablePred (fun x : ℕ => ∀ i, 1 ≤ (x:ℤ)+(P i).eval (y:ℤ))] :
    (Icc 1 N).filter (fun x : ℕ => ∀ i, 1 ≤ (x:ℤ)+(P i).eval (y:ℤ)) =
    Icc (univ.sup (fun i => (- (P i).eval (y:ℤ)).toNat) + 1) N := by
  ext x
  simp only [mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨hx,hn⟩,ha⟩
    refine ⟨?_,hn⟩
    obtain ⟨i,_,he⟩ := univ.exists_mem_eq_sup univ_nonempty (fun i => (- (P i).eval (y:ℤ)).toNat)
    rw [he]
    specialize ha i
    omega
  rintro ⟨hx,hn⟩
  refine ⟨⟨by omega,hn⟩,fun i => ?_⟩
  have := le_sup (f := fun i => (- (P i).eval (y:ℤ)).toNat) (mem_univ i)
  omega

end SignedDomain

open SignedDomain


theorem Conjectures.Goldbach.Ms07SignedShiftValidDomainVariationAndCrt : (letI := Classical.propDecidable;
∀ (k N M : ℕ) (P : Fin (k + 1) → Polynomial ℤ),
  1 ≤ k → 1 ≤ N → 1 ≤ M →
  P 0 = 0 →
  let V : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 M)).filter (fun xy =>
      ∀ i : Fin (k + 1), 1 ≤ (xy.1 : ℤ) + (P i).eval (xy.2 : ℤ))
  let l_row : ℕ → ℕ := fun y =>
    ((Finset.Icc 1 N).filter (fun x =>
      ∀ i : Fin (k + 1), 1 ≤ (x : ℤ) + (P i).eval (y : ℤ))).card
  let m_neg : ℕ → ℕ := fun y =>
    (Finset.univ : Finset (Fin (k + 1))).sup (fun i => (- (P i).eval (y : ℤ)).toNat)
  (∀ y : ℕ, l_row y = N - min N (m_neg y)) ∧
  (V.card = (Finset.Icc 1 M).sum l_row) ∧
  (((Finset.Ico 1 M).sum (fun y => |((l_row (y + 1) : ℤ) - (l_row y : ℤ))|)) ≤
    (Finset.univ : Finset (Fin (k + 1))).sum (fun i =>
      (Finset.Ico 1 M).sum (fun y => |(P i).eval (((y + 1 : ℕ) : ℤ)) - (P i).eval (y : ℤ)|))) ∧
  (∀ (q : ℕ) [NeZero q] (G : ℤ × ℤ → ℂ) (B_G : ℝ),
    0 ≤ B_G →
    (∀ z : ℤ × ℤ, ‖G z‖ ≤ B_G) →
    (∀ x y u v : ℤ, Int.ModEq (q : ℤ) x u → Int.ModEq (q : ℤ) y v → G (x, y) = G (u, v)) →
    let G_bar : ℂ :=
      (1 / (((q : ℝ) ^ 2 : ℝ) : ℂ)) *
        (Finset.univ : Finset (ZMod q × ZMod q)).sum
          (fun z => G ((z.1.val : ℤ), (z.2.val : ℤ)))
    ‖V.sum (fun xy => G ((xy.1 : ℤ), (xy.2 : ℤ))) - (V.card : ℂ) * G_bar‖ ≤
      (2 * (q : ℝ) *
        ((M : ℝ) + (l_row M : ℝ) +
          (((Finset.Ico 1 M).sum (fun y => |((l_row (y + 1) : ℤ) - (l_row y : ℤ))|) : ℤ) : ℝ))) *
        B_G)) := by
  classical
  intro k N M P _ _ hm _ V L m
  have hlen (y : ℕ) : (Icc (m y+1) N).card = L y := by
    let _ := Classical.propDecidable
    unfold L
    have castSet : (Icc 1 N >>= fun a : ℕ => (pure (a:ℤ) : Finset ℤ)) =
        (Icc 1 N).image (fun a : ℕ => (a:ℤ)) := by
      exact sup_singleton_apply (Icc 1 N) (fun a : ℕ => (a:ℤ))
    rw [castSet,filter_image,
      card_image_of_injective _ (show Function.Injective (fun x : ℕ => (x:ℤ)) from fun _ _ e => Int.ofNat_inj.mp e)]
    exact congrArg Finset.card (@row k N P y (fun _ => Classical.propDecidable _)).symm
  have hl (y : ℕ) : L y = N - min N (m y) := by
    rw [← hlen,Nat.card_Icc]
    omega
  have rows {R : Type} [AddCommMonoid R] (g : ℕ × ℕ → R) :
      ∑ z ∈ V, g z = ∑ y ∈ Icc 1 M, ∑ x ∈ Icc (m y+1) N, g (x,y) := by
    unfold V
    rw [sum_filter,sum_product,sum_comm]
    refine sum_congr rfl fun y _ => ?_
    unfold m
    rw [← @row k N P y (fun _ => Classical.propDecidable _),sum_filter]
  have hc : V.card = ∑ y ∈ Icc 1 M, L y := by
    simpa only [sum_const,smul_eq_mul,Nat.cast_id,mul_one,hlen] using rows (fun _ => (1:ℕ))
  refine ⟨hl,hc,variation N (fun i y => (P i).eval (y:ℤ)) m L (fun _ => rfl) hl M,?_⟩
  intro q hq G B hb hg hp μ
  let F (y x : ZMod q) := G ((x.val:ℤ),(y.val:ℤ))
  have hr (x : ℕ) : Int.ModEq (q:ℤ) (x:ℤ) ((x:ZMod q).val:ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val]
  have he (y x : ℕ) : G ((x:ℤ),(y:ℤ)) = F y x := hp _ _ _ _ (hr x) (hr y)
  have hμ : μ = avg (fun y => avg (F y)) := (mean_pair F).symm
  rw [rows,hc,hμ]
  simp_rw [he]
  exact plane M N hm m L hlen F hb (fun _ _ => hg _)

end
