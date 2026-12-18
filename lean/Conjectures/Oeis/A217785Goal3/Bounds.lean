import Conjectures.Oeis.A217785Goal3.Shells
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Vandermonde

/-
A217785, resultant and Archimedean argument. A factor of the reciprocal
polynomial determines an integral resultant. We compare its valuation sum
with a lower bound obtained by scaling a complex Vandermonde determinant
and applying the arithmetic-geometric mean inequality to its Gram matrix.
-/

noncomputable section
namespace ShortSeries
open Polynomial Finset
open scoped Classical

def ct (G : ℤ[X]) := (eval 0 G).natAbs
def atOne (G : ℤ[X]) := (eval 1 G).natAbs
def idx (G : ℤ[X]) := eval 0 (derivative G) - eval 0 G * G.nextCoeff
def cross (G H : ℤ[X]) := (resultant G H).natAbs
def disc (G : ℤ[X]) := cross G (derivative G)

structure Factor (n : ℕ) (G H : ℤ[X]) : Prop where
  hn : 2 ≤ n
  mon : G.Monic
  mon' : H.Monic
  dg : 0 < G.natDegree
  dh : 0 < H.natDegree
  fact : tri ℤ n = (X - C 1)^2 * (G * H)

variable {n : ℕ} {G H : ℤ[X]}

lemma Factor.swap (h : Factor n G H) : Factor n H G :=
  ⟨h.hn,h.mon',h.mon,h.dh,h.dg,by rw [h.fact, mul_comm H G]⟩

lemma Factor.size (h : Factor n G H) : G.natDegree + H.natDegree + 1 = n := by
  have hn := h.hn
  have h1 : (C ((n:ℤ)+1)*X).natDegree < (X^(n+1) : ℤ[X]).natDegree := by
    rw [natDegree_X_pow]
    exact (natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X]; omega)
  have he : (tri ℤ n).natDegree = n+1 := by
    rw [tri, natDegree_add_eq_left_of_natDegree_lt, natDegree_sub_eq_left_of_natDegree_lt h1,
      natDegree_X_pow]
    rw [natDegree_C,natDegree_sub_eq_left_of_natDegree_lt h1,natDegree_X_pow]
    omega
  rw [h.fact, ((monic_X_sub_C _).pow _).natDegree_mul (h.mon.mul h.mon'),
    natDegree_pow, natDegree_X_sub_C, h.mon.natDegree_mul h.mon'] at he
  omega

lemma Factor.prod0 (h : Factor n G H) : eval 0 G * eval 0 H = n := by
  have he := congrArg (eval (0:ℤ)) h.fact
  simpa [tri_eval] using he.symm

lemma Factor.ct_mul (h : Factor n G H) : ct G * ct H = n := by
  rw [ct,ct,← Int.natAbs_mul,h.prod0,Int.natAbs_natCast]

lemma Factor.prod1 (h : Factor n G H) : eval 1 G * eval 1 H = ((n+1).choose 2 : ℤ) := by
  have he := tri_coeff n (1:ℤ) (le_refl 2)
  rw [h.fact, taylor_mul, taylor_pow, taylor_X_sub_C, one_pow, one_mul,
    show (2:ℕ) = 0+2 from rfl, coeff_X_pow_mul, taylor_coeff, hasseDeriv_zero] at he
  change eval 1 (G*H) = _ at he
  rwa [eval_mul] at he

lemma Factor.atOne_mul (h : Factor n G H) : atOne G * atOne H = (n+1).choose 2 := by
  rw [atOne,atOne,← Int.natAbs_mul,h.prod1,Int.natAbs_natCast]

lemma Factor.one_pos (h : Factor n G H) : 0 < atOne G := by
  have hn := h.hn
  have he := h.atOne_mul
  have hp := Nat.choose_pos (by omega : 2 ≤ n+1)
  exact Nat.pos_of_ne_zero fun h0 => by rw [h0,zero_mul] at he; omega

lemma Factor.one_le (h : Factor n G H) : 2 * atOne G ≤ n*(n+1) := by
  have he := Nat.le_mul_of_pos_right (atOne G) h.swap.one_pos
  rw [h.atOne_mul, Nat.choose_two_right, Nat.add_sub_cancel] at he
  exact (Nat.mul_le_mul_left 2 he).trans ((Nat.mul_div_le _ _).trans_eq (Nat.mul_comm _ _))

lemma Factor.linear (h : Factor n G H) :
    eval 0 (derivative G)*eval 0 H + eval 0 G*eval 0 (derivative H) = (n:ℤ)-1 := by
  have he := tri_deriv n (0:ℤ)
  have hn : n ≠ 0 := (by have := h.hn; omega)
  rw [h.fact,derivative_mul,derivative_mul, derivative_pow] at he
  simp [hn] at he
  linear_combination he + 2 * h.prod0

lemma Factor.bezout (h : Factor n G H) :
    eval 0 G * (eval 0 (derivative H) + G.nextCoeff * eval 0 H - eval 0 H)
      + idx G * eval 0 H = -1 := by
  unfold idx
  linear_combination h.linear - h.prod0

lemma Factor.no_common (h : Factor n G H) {d : ℕ} (hd : d ∣ ct G)
    (hd' : d ∣ ct H ∨ d ∣ (idx G).natAbs) : d ∣ 1 := by
  have hd0 := Int.ofNat_dvd_left.mpr hd
  have hd1 : (d:ℤ) ∣ idx G * eval 0 H := by
    rcases hd' with h0|h0
    · exact dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mpr h0) _
    · exact dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mpr h0) _
  have he := dvd_add (dvd_mul_of_dvd_left hd0
    (eval 0 (derivative H) + G.nextCoeff * eval 0 H - eval 0 H)) hd1
  rw [h.bezout, dvd_neg, Int.ofNat_dvd_left] at he
  exact he

lemma Factor.cop (h : Factor n G H) : (ct G).Coprime (ct H) :=
  Nat.dvd_one.mp (h.no_common (Nat.gcd_dvd_left _ (ct H)) (Or.inl (Nat.gcd_dvd_right _ _)))

lemma Factor.idx_nz (h : Factor n G H) (ha : 2 ≤ ct G) : (idx G).natAbs ≠ 0 := by
  intro hz
  have he := Nat.dvd_one.mp (h.no_common (dvd_refl _) (Or.inr (by rw [hz]; exact dvd_zero _)))
  omega

def liftP (K : Type*) [Field K] (G : ℤ[X]) := G.map (algebraMap ℤ K)
def zr (K : Type*) [Field K] (G : ℤ[X]) := (liftP K G).roots.toFinset

variable {K : Type*} [Field K]

lemma lift_monic (K : Type*) [Field K] (hm : G.Monic) : (liftP K G).Monic := hm.map _
lemma lift_eval_zero (K : Type*) [Field K] (G : ℤ[X]) :
    eval 0 (liftP K G) = (↑(eval 0 G):K) := by rw [liftP,eval_zero_map]; rfl

lemma lift_eval_one (K : Type*) [Field K] (G : ℤ[X]) :
    eval 1 (liftP K G) = (↑(eval 1 G):K) := by
  rw [liftP,eval_map,← map_one (algebraMap ℤ K),eval₂_at_apply]; rfl

lemma Factor.lift_fact (h : Factor n G H) (K : Type*) [Field K] :
    tri K n = (X - C 1)^2 * (liftP K G * liftP K H) := by
  have hh := congrArg (Polynomial.map (algebraMap ℤ K)) h.fact
  simpa [liftP,tri,Polynomial.map_add,Polynomial.map_sub] using hh

lemma zr_mem {x : K} (hm : G.Monic) :
    x ∈ zr K G ↔ eval x (liftP K G) = 0 := by
  rw [zr,Multiset.mem_toFinset,mem_roots (lift_monic K hm).ne_zero]
  rfl

variable [CharZero K]

lemma Factor.not_one (h : Factor n G H) (K : Type*) [Field K] [CharZero K] : (1:K) ∉ zr K G := by
  rw [zr_mem h.mon,lift_eval_one,Int.cast_eq_zero]
  intro he
  have hp := h.one_pos
  simp [atOne,he] at hp

lemma Factor.root_deriv (h : Factor n G H) {x : K} (hx : x ∈ zr K G) :
    x * (x-1) * eval x (derivative (liftP K G)) * eval x (liftP K H) = (n:K)*((n:K)+1) := by
  have h1 : x ≠ 1 := fun he => h.not_one K (he ▸ hx)
  have he := (zr_mem h.mon).mp hx
  have he' : x^(n+1) - ((n:K)+1)*x + n = 0 := by
    rw [← tri_eval,h.lift_fact,eval_mul,eval_mul,he]; ring
  have hd := tri_deriv n x
  rw [h.lift_fact, derivative_mul, derivative_mul] at hd
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_add, he, zero_mul, mul_zero,
    zero_add] at hd
  apply mul_left_cancel₀ (sub_ne_zero.mpr h1)
  linear_combination x * hd + ((n:K)+1) * he'

lemma Factor.root_distinct (h : Factor n G H) {x : K} (hx : x ∈ zr K G) :
    eval x (derivative (liftP K G)) ≠ 0 ∧ eval x (liftP K H) ≠ 0 := by
  have hn : (n:K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := h.hn; omega)
  have hnp : (n:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have he := (h.root_deriv hx).trans_ne (mul_ne_zero hn hnp)
  exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul he), right_ne_zero_of_mul he⟩

lemma Factor.disjoint (h : Factor n G H) (K : Type*) [Field K] [CharZero K] :
    Disjoint (zr K G) (zr K H) :=
  disjoint_left.mpr fun _ hx hy => (h.root_distinct hx).2 ((zr_mem h.mon').mp hy)

lemma Factor.nodup (h : Factor n G H) (K : Type*) [Field K] [CharZero K] :
    (liftP K G).roots.Nodup := by
  apply Multiset.nodup_iff_count_le_one.mpr
  intro x
  rw [count_roots]
  by_contra! hh
  have he := (one_lt_rootMultiplicity_iff_isRoot
    (lift_monic K h.mon).ne_zero).mp hh
  exact (h.root_distinct ((zr_mem h.mon).mpr he.1)).1 he.2

lemma Factor.val_roots (h : Factor n G H) (K : Type*) [Field K] [CharZero K] :
    (zr K G).val = (liftP K G).roots := by
  rw [zr,← Multiset.toFinset_eq (h.nodup K)]

lemma Factor.zr_card (h : Factor n G H) (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    (zr K G).card = G.natDegree := by
  rw [Finset.card_def,h.val_roots,← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    liftP,h.mon.natDegree_map]

lemma Factor.split_lift (h : Factor n G H) (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    liftP K G = linProd (zr K G) := by
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (lift_monic K h.mon),← h.val_roots]
  rfl

lemma Factor.split (h : Factor n G H) (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    SplitAt n (zr K G) (zr K H) :=
  ⟨h.disjoint K, by rw [h.lift_fact,h.split_lift,h.swap.split_lift],
    h.not_one K,h.swap.not_one K,⟨G,h.split_lift K⟩,⟨H,h.swap.split_lift K⟩⟩

lemma Factor.zr_size (h : Factor n G H) (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    (zr K G).card+(zr K H).card+1 = n := by rw [h.zr_card,h.swap.zr_card,h.size]

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial Finset
open scoped Classical

variable {n : ℕ} {G H : ℤ[X]}

lemma linProd_deriv_zero {K : Type*} [Field K] {A : Finset K} (hA : ∀ x ∈ A, x ≠ 0) :
    eval 0 (derivative (linProd A)) = -(eval 0 (linProd A)) * ∑ x ∈ A, x⁻¹ := by
  rw [linProd_eval, mul_sum]
  unfold linProd
  rw [derivative_prod_finset, eval_finsetSum]
  refine sum_congr rfl fun x hx => ?_
  rw [eval_mul, derivative_X_sub_C, eval_one, mul_one, eval_prod, ← mul_prod_erase _ _ hx]
  simp only [eval_sub, eval_X, eval_C, zero_sub]
  have hz := hA x hx
  field_simp

lemma Factor.idx_eq (h : Factor n G H) (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    (idx G:K) = (eval 0 (linProd (zr K G))) * ∑ x ∈ zr K G, moment x := by
  have hn : 0 < n := by have := h.hn; omega
  have hh := linProd_deriv_zero (fun x hx => (h.split K).root_nz hn hx)
  rw [← h.split_lift, lift_eval_zero, liftP, derivative_map, eval_zero_map] at hh
  change (↑(eval 0 (derivative G)):K) = -↑(eval 0 G) * _ at hh
  have he := (IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic (lift_monic K h.mon)
  rw [← h.val_roots,liftP,nextCoeff_map (FaithfulSMul.algebraMap_injective ℤ K)] at he
  have hnext : (G.nextCoeff:K) = -∑ x ∈ zr K G, x := by
    simp only [Finset.sum,Multiset.map_id']; exact he
  rw [idx, Int.cast_sub, Int.cast_mul, hh, hnext, ← h.split_lift, lift_eval_zero]
  simp only [moment, sum_sub_distrib]
  ring

lemma Factor.res_eq (h : Factor n G H) (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    (Q : ℤ[X]) :
    (↑(resultant G Q) : K) = ∏ x ∈ zr K G, eval x (liftP K Q) := by
  have he := resultant_eq_prod_eval (liftP K G) (liftP K Q) Q.natDegree natDegree_map_le
    (IsAlgClosed.splits _)
  rw [(lift_monic K h.mon).leadingCoeff, one_pow, one_mul, ← h.val_roots] at he
  unfold liftP at he
  rw [h.mon.natDegree_map, resultant_map_map] at he
  exact he

lemma Factor.exact_prod (h : Factor n G H) :
    eval 0 G * eval 1 G * resultant G (derivative G) * resultant G H =
      ((n:ℤ)*(n+1))^G.natDegree := by
  apply Int.cast_injective (α := ℂ)
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_natCast,Int.cast_one]
  rw [h.res_eq ℂ (derivative G),h.res_eq ℂ H,← lift_eval_zero,← lift_eval_one,
    h.split_lift,linProd_eval, linProd_eval,
    ← prod_mul_distrib,← prod_mul_distrib,← prod_mul_distrib]
  have he : ∀ x ∈ zr ℂ G, (0-x)*(1-x)*eval x (liftP ℂ (derivative G))*eval x (liftP ℂ H) =
      (n:ℂ)*(n+1) := by
    intro x hx
    rw [show (0-x)*(1-x) = x*(x-1) by ring]
    have hf := h.root_deriv hx
    rw [liftP, derivative_map] at hf
    exact hf
  rw [prod_congr rfl he, prod_const, h.zr_card]

lemma Factor.product (h : Factor n G H) :
    ct G * atOne G * disc G * cross G H = (n*(n+1))^G.natDegree := by
  have he := congrArg Int.natAbs h.exact_prod
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at he
  rw [show (n:ℤ)+1 = ↑(n+1:ℕ) by simp,Int.natAbs_natCast] at he
  exact he

lemma Factor.cross_pos (h : Factor n G H) : 0 < cross G H := by
  have hn := h.hn
  have he := h.product
  have hn' : 0 < (n*(n+1))^G.natDegree := by
    have : 0 < n := by omega
    positivity
  exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at he; omega

lemma Factor.disc_pos (h : Factor n G H) : 0 < disc G := by
  have hn := h.hn
  have he := h.product
  have hn' : 0 < (n*(n+1))^G.natDegree := by
    have : 0 < n := by omega
    positivity
  exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero,zero_mul] at he; omega

lemma Factor.cross_dvd {p : ℕ} (h : Factor n G H) (hp : p.Prime) (hd : p ∣ cross G H) :
    p ∣ n*(n+1) := hp.dvd_of_dvd_pow (h.product ▸ dvd_mul_of_dvd_right hd _)

lemma Shape.of_dvd {p : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p ∣ n*(n+1)) :
    ∃ m, Shape p n ((n*(n+1)).factorization p) m := by
  have hr := hp.factorization_pos_of_dvd (mul_pos hn (Nat.succ_pos _)).ne' hd
  rw [Nat.factorization_mul hn.ne' (Nat.succ_ne_zero n), Finsupp.add_apply] at hr ⊢
  rcases hp.dvd_mul.mp hd with h|h
  · have hn' : ¬p ∣ n+1 := fun h' => hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr h')
    rw [Nat.factorization_eq_zero_of_not_dvd hn',add_zero] at hr ⊢
    exact ⟨_,hp,hr,Nat.ordCompl_pos p hn.ne', Nat.coprime_ordCompl hp hn.ne',
      Or.inr (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm⟩
  · have hn' : ¬p ∣ n := fun h' => hp.not_dvd_one ((Nat.dvd_add_iff_right h').mpr h)
    rw [Nat.factorization_eq_zero_of_not_dvd hn',zero_add] at hr ⊢
    exact ⟨_,hp,hr,Nat.ordCompl_pos p (Nat.succ_ne_zero n), Nat.coprime_ordCompl hp (Nat.succ_ne_zero n),
      Or.inl (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm⟩

lemma Factor.rad_dvd {p : ℕ} (h : Factor n G H) (hp : p.Prime)
    (hd : p ∣ ct H * (n+1)) : p ∣ (idx G).natAbs := by
  have hn : 0 < n := by have := h.hn; omega
  have he : p ∣ n*(n+1) := by
    rw [← h.ct_mul] at hd ⊢
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right hd _
  have hn' : ¬p ∣ ct G := by
    intro ha
    rcases hp.dvd_mul.mp hd with hh|hh
    · exact hp.not_dvd_one (h.no_common ha (Or.inl hh))
    · have he' : p ∣ n := by rw [← h.ct_mul]; exact dvd_mul_of_dvd_left ha _
      exact hp.not_dvd_one ((Nat.dvd_add_iff_right he').mpr hh)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,s⟩ := Shape.of_dvd hp hn he
  apply (h.split (PadicAlgCl p)).moment_dvd s (h.zr_size _) _ _ hn'
  · rw [← h.split_lift,lift_eval_zero]
  · rw [h.idx_eq (PadicAlgCl p),← h.split_lift,lift_eval_zero]

lemma Factor.res_vp {p : ℕ} [hp : Fact p.Prime] (h : Factor n G H) :
    ((cross G H).factorization p : ℝ) =
      ∑ x ∈ zr (PadicAlgCl p) G, ∑ y ∈ zr (PadicAlgCl p) H, vp (x-y) := by
  rw [cross,← vp_int (p := p),h.res_eq (PadicAlgCl p),
    vp_prod _ _ (fun _ hx => (h.root_distinct hx).2)]
  refine sum_congr rfl fun x hx => ?_
  rw [h.swap.split_lift,linProd_eval]
  exact vp_prod _ _ fun y hy => sub_ne_zero.mpr
    (by rintro rfl; exact disjoint_left.mp (h.disjoint _) hx hy)

lemma Factor.local_bound {p : ℕ} (h : Factor n G H) (hp : p.Prime) (hd : p ∣ n*(n+1)) :
    ((cross G H).factorization p : ℝ) + 2*(((n*(n+1)).factorization p / 2 : ℕ) : ℝ) ≤
      ((n+1) / p ^ ((n*(n+1)).factorization p) : ℕ) * (cap p 0 ((n*(n+1)).factorization p) : ℝ) := by
  have hn : 0 < n := by have := h.hn; omega
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,s⟩ := Shape.of_dvd hp hn hd
  let r := (n*(n+1)).factorization p
  have haux : ∀ (δ : ℕ), δ ≤ 2 → ∀ j : ℕ, cap p δ j + δ*(j/2) = cap p 0 j := by
    intro δ hδ j
    induction j using Nat.twoStepInduction with
    | zero => simp [cap]
    | one => simp [cap]
    | more j ih _ =>
      rw [cap,cap,show (j+2)/2 = j/2+1 by omega, Nat.mul_succ]
      have he : δ ≤ p^(j+1) := hδ.trans (one_lt_pow₀ hp.one_lt (by omega))
      omega
  have he := (h.split (PadicAlgCl p)).bound_all s (h.zr_size _)
  have hsum : ∑ ζ ∈ centers p m, (cap p (loss ζ) r + loss ζ * (r/2)) = m * cap p 0 r := by
    rw [sum_congr rfl (fun ζ _ => haux _ (loss_le ζ) r), sum_const, center_card _ s.hm, smul_eq_mul]
  rw [sum_add_distrib,← sum_mul,center_loss _ s.hm] at hsum
  have hmul : p^r*m ≤ n+1 := by
    have hk : n + 1 = p^r*m ∨ n = p^r*m := s.eq
    omega
  have hle : m ≤ (n+1)/p^r := (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr
    (by rw [mul_comm];exact hmul)
  rw [h.res_vp (p := p)]
  apply (add_le_add he (le_refl _)).trans
  have hu := hsum.le.trans (Nat.mul_le_mul_right _ hle)
  exact_mod_cast hu

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial Finset Real
open scoped Classical

variable {n : ℕ} {G H : ℤ[X]} {x : ℂ}

lemma Factor.root_outer (h : Factor n G H) (hx : x ∈ zr ℂ G) : 1 < ‖x‖ := by
  by_contra! hn
  have h1 : x ≠ 1 := fun e => h.not_one ℂ (e ▸ hx)
  have re1 : x.re < 1 := by
    refine lt_of_le_of_ne ((Complex.re_le_norm x).trans hn) ?_
    intro he
    have hc := Complex.normSq_apply x
    rw [← Complex.sq_norm] at hc
    have hi : x.im = 0 := by nlinarith [norm_nonneg x]
    exact h1 (Complex.ext (by simpa using he) (by simpa using hi))
  have hs : ∑ k ∈ range (n+1), x^k = (n:ℂ)+1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr h1)
    rw [geom_sum_mul,(h.split ℂ).root hx]
    ring
  have hu : ∑ k ∈ range (n+1), (x^k).re < ∑ _k ∈ range (n+1), (1:ℝ) := by
    refine sum_lt_sum (fun k _ => (Complex.re_le_norm _).trans ?_) ⟨1,?_,?_⟩
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hn
    · exact mem_range.mpr (by have := h.hn; omega)
    · simpa using re1
  rw [← Complex.re_sum, hs] at hu
  simp at hu

lemma Factor.root_upper (h : Factor n G H) (hx : x ∈ zr ℂ G) :
    ‖x‖^n < 2*(n:ℝ)+1 := by
  have ht := h.root_outer hx
  have hm : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := h.hn; omega)
  have hh := norm_sub_le (((n:ℂ)+1)*x) n
  rw [← (h.split ℂ).root hx,norm_pow,pow_succ,norm_mul,← Nat.cast_succ,
    Complex.norm_natCast,Complex.norm_natCast,Nat.cast_succ] at hh
  apply lt_of_mul_lt_mul_right _ (norm_nonneg x)
  nlinarith

lemma norm_cast_int (a : ℤ) : ‖(a:ℂ)‖ = (a.natAbs:ℝ) := by
  rw [Complex.norm_intCast, ← Int.cast_natCast (R := ℝ), Int.natCast_natAbs,Int.cast_abs]

lemma Factor.ct_norm (h : Factor n G H) : (ct G : ℝ) = ∏ x ∈ zr ℂ G, ‖x‖ := by
  rw [ct,← norm_cast_int,← lift_eval_zero,h.split_lift,linProd_eval,norm_prod]
  simp

lemma Factor.log_ct (h : Factor n G H) : log (ct G) = ∑ x ∈ zr ℂ G, log ‖x‖ := by
  rw [h.ct_norm,Real.log_prod (fun _ hx => (zero_lt_one.trans (h.root_outer hx)).ne')]

lemma Factor.nonempty (h : Factor n G H) : (zr ℂ G).Nonempty :=
  card_pos.mp (by rw [h.zr_card]; exact h.dg)

lemma Factor.ct_two (h : Factor n G H) : 2 ≤ ct G := by
  have hlog : 0 < log (ct G) := by
    rw [h.log_ct]
    exact sum_pos (fun _ hx => Real.log_pos (h.root_outer hx)) h.nonempty
  by_contra! hn
  exact hlog.not_ge (Real.log_nonpos (by positivity) (Nat.cast_le_one.mpr (by omega)))

lemma Factor.six (h : Factor n G H) : 6 ≤ n := by
  have ha := h.ct_two
  have hb := h.swap.ct_two
  rw [← h.ct_mul]
  by_cases h3 : ct G = 2
  · have ht : ct H ≠ 2 := by
      intro he
      have hc := h.cop
      rw [h3,he] at hc; revert hc; decide
    rw [h3]; omega
  exact Nat.mul_le_mul (by omega : 3 ≤ ct G) hb

lemma Factor.log_root (h : Factor n G H) (hx : x ∈ zr ℂ G) :
    log ‖x‖ < log (2*(n:ℝ)+1) / (n:ℝ) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := h.hn; omega)
  rw [lt_div_iff₀ hn,mul_comm,← Real.log_pow]
  exact Real.log_lt_log (pow_pos (zero_lt_one.trans (h.root_outer hx)) _) (h.root_upper hx)

lemma Factor.log_ct_lt (h : Factor n G H) :
    log (ct G) < G.natDegree * (log (2*(n:ℝ)+1) / (n:ℝ)) := by
  have hh := sum_lt_sum_of_nonempty h.nonempty (fun x hx => h.log_root hx)
  rw [sum_const,nsmul_eq_mul,h.zr_card,← h.log_ct] at hh
  exact hh

lemma real_moment_le (hx : 1 < ‖x‖) :
    |(moment x).re| ≤ (‖x‖+1) * log ‖x‖ := by
  have h0 := zero_lt_one.trans hx
  have he : (moment x).re = x.re * (1 - (‖x‖^2)⁻¹) := by
    rw [moment,Complex.sub_re,Complex.inv_re,Complex.normSq_eq_norm_sq,div_eq_mul_inv]
    ring
  have hp : 0 ≤ 1-(‖x‖^2)⁻¹ := sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (one_le_pow₀ hx.le))
  rw [he, abs_mul, abs_of_nonneg hp]
  apply (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm x) hp).trans
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr h0)
  rw [Real.log_inv] at hl
  calc
    _ = (‖x‖+1) * (1-‖x‖⁻¹) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma Factor.idx_lt (h : Factor n G H) {c : ℝ} (hc : ∀ x ∈ zr ℂ G, ‖x‖ < c) :
    ((idx G).natAbs:ℝ) < (c+1)*(ct G:ℝ)*log (ct G) := by
  have hu := h.idx_eq ℂ
  rw [← h.split_lift,lift_eval_zero] at hu
  have he : (↑(idx G):ℝ) = (↑(eval 0 G):ℝ) * ∑ x ∈ zr ℂ G, (moment x).re := by
    simpa only [Complex.intCast_re,Complex.mul_re,Complex.intCast_im,zero_mul,sub_zero,
      Complex.re_sum] using congrArg Complex.re hu
  have hi : |∑ x ∈ zr ℂ G, (moment x).re| < (c+1)*log (ct G) := by
    rw [h.log_ct,mul_sum]
    apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
    apply sum_lt_sum_of_nonempty h.nonempty
    intro x hx
    exact (real_moment_le (h.root_outer hx)).trans_lt
      (mul_lt_mul_of_pos_right (add_lt_add_left (hc x hx) 1) (Real.log_pos (h.root_outer hx)))
  have ha : 0 < (ct G:ℝ) := Nat.cast_pos.mpr (by have := h.ct_two; omega)
  have h0 : ((idx G).natAbs:ℝ) = |(↑(idx G):ℝ)| := by
    rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,Int.cast_abs]
  have h1 : |(↑(eval 0 G):ℝ)| = (ct G:ℝ) := by rw [ct,← norm_cast_int,Complex.norm_intCast]
  rw [h0,he,abs_mul,h1,mul_comm (c+1),mul_assoc]
  exact mul_lt_mul_of_pos_left hi ha

lemma annulus_numeric {c : ℝ} {N : ℕ} (hN : N ≤ n) (hc : 1 < c)
    (hbase : 2*(N:ℝ)+1 < c^N) (hstep : 2 ≤ (c-1)*(2*(N:ℝ)+1)) :
    2*(n:ℝ)+1 < c^n := by
  induction n,hN using Nat.le_induction with
  | base => exact hbase
  | succ n hn ih =>
    have hn' : (N:ℝ) ≤ n := Nat.cast_le.mpr hn
    rw [pow_succ,Nat.cast_succ]
    nlinarith

lemma Factor.idx_crude (h : Factor n G H) :
    ((idx G).natAbs:ℝ) < (8/3)*(ct G:ℝ)*log (ct G) := by
  rw [show (8:ℝ)/3 = (5/3)+1 by norm_num]
  apply h.idx_lt
  intro x hx
  by_contra! ht
  have he := annulus_numeric (c := 5/3) h.six (by norm_num) (by norm_num) (by norm_num)
  exact ((h.root_upper hx).trans he).not_ge (pow_le_pow_left₀ (by norm_num) ht _)

lemma Factor.idx_sharp (h : Factor n G H) (hn : 1000 ≤ n) :
    ((idx G).natAbs:ℝ) < (21/10)*(ct G:ℝ)*log (ct G) := by
  rw [show (21:ℝ)/10 = (11/10)+1 by norm_num]
  apply h.idx_lt
  intro x hx
  by_contra! ht
  have he := annulus_numeric (c := 11/10) (show 100 ≤ n by omega)
    (by norm_num) (by norm_num) (by norm_num)
  exact ((h.root_upper hx).trans he).not_ge (pow_le_pow_left₀ (by norm_num) ht _)

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Finset Real Matrix
open scoped Classical ComplexOrder

lemma hadamard_one {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (h : ∀ i : ι, ∑ j : ι, ‖M i j‖^2 ≤ 1) : ‖M.det‖^2 ≤ 1 := by
  have hh := Matrix.posSemidef_self_mul_conjTranspose M
  let e := hh.isHermitian.eigenvalues
  have he : ∀ i : ι, 0 ≤ e i := fun i => hh.eigenvalues_nonneg i
  have hdet : ‖M.det‖^2 = ∏ i, e i := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod, Complex.sq_norm, ← Complex.mul_conj, ← Complex.star_def,
       ← Matrix.det_conjTranspose, ← det_mul, hh.isHermitian.det_eq_prod_eigenvalues]
    rfl
  have ht : ∑ i, e i = ∑ i, ∑ j, ‖M i j‖^2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    change ∑ i, (hh.isHermitian.eigenvalues i : ℂ) = _
    erw [← hh.isHermitian.trace_eq_sum_eigenvalues, trace, Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    rw [Matrix.diag_apply,Matrix.mul_apply, Complex.ofReal_sum]
    apply sum_congr rfl
    intro j _
    rw [conjTranspose_apply, Complex.star_def,Complex.mul_conj,Complex.sq_norm]
  rw [hdet]
  calc
    _ ≤ ∏ i, exp (e i - 1) := by
      apply Finset.prod_le_prod₀ (fun i _ => he i)
      intro i _
      simpa using Real.add_one_le_exp (e i - 1)
    _ = exp (∑ i, (e i-1)) := (Real.exp_sum _ _).symm
    _ ≤ 1 := by
      rw [Real.exp_le_one_iff,sum_sub_distrib,ht,sub_nonpos]
      exact sum_le_sum fun i _ => h i

lemma hadamard {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (h : ∀ i : ι, ∑ j : ι, ‖M i j‖^2 ≤ w i) :
    ‖M.det‖^2 ≤ ∏ i, w i := by
  let u : ι → ℂ := fun i => (↑(Real.sqrt (w i)) : ℂ)⁻¹
  have hu : ∀ i, ‖u i‖^2 = (w i)⁻¹ := by
    intro i
    rw [show u i = (↑(Real.sqrt (w i)) : ℂ)⁻¹ from rfl, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (hw i).le]
  have hb : ∀ i, ∑ j, ‖(diagonal u * M) i j‖^2 ≤ 1 := by
    intro i
    simp only [diagonal_mul,norm_mul,mul_pow,hu,← Finset.mul_sum]
    exact (inv_mul_le_iff₀ (hw i)).mpr (by simpa using h i)
  have hd := hadamard_one _ hb
  rw [det_mul,det_diagonal,norm_mul,mul_pow,norm_prod,← prod_pow] at hd
  simp only [hu,prod_inv_distrib] at hd
  simpa using (inv_mul_le_iff₀ (prod_pos (fun i _ => hw i))).mp hd

lemma symmetric_exp_le {x y : ℝ} (h : |x| ≤ |y|) :
    exp x + exp (-x) ≤ exp y + exp (-y) := by
  have he : ∀ t : ℝ, exp t + exp (-t) = exp |t| + exp (-|t|) := by
    intro t
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht,neg_neg,add_comm]
  rw [he x,he y,Real.exp_neg,Real.exp_neg]
  have h1 : 1 ≤ exp |x| := Real.one_le_exp_iff.mpr (abs_nonneg _)
  have h2 := Real.exp_le_exp.mpr h
  have h3 : 1 ≤ exp |x| * exp |y| := one_le_mul_of_one_le_of_one_le h1 (h1.trans h2)
  have h4 := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)
  have hx := Real.exp_pos |x|
  have hy := Real.exp_pos |y|
  field_simp
  linarith

def mid (d j : ℕ) : ℝ := j - ((d:ℝ)-1)/2

lemma mid_mirror {d j : ℕ} (hj : j < d) : mid d (d-1-j) = -mid d j := by
  rw [mid,mid,Nat.cast_sub (by omega : j ≤ d-1),Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
  ring

lemma mid_sum (d : ℕ) : ∑ j : Fin d, mid d j = 0 := by
  rw [Fin.sum_univ_eq_sum_range (mid d) d]
  have he := sum_range_reflect (mid d) d
  have h1 : ∑ j ∈ range d, mid d (d-1-j) = -∑ j ∈ range d, mid d j := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun _ hj => mid_mirror (mem_range.mp hj)
  linarith

lemma centered_le (d : ℕ) {x t : ℝ} (h : |x| ≤ t) :
    ∑ j : Fin d, exp (mid d j * x) ≤ ∑ j : Fin d, exp (mid d j * t) := by
  let f (u : ℝ) (j : ℕ) := exp (mid d j * u)
  have he (u : ℝ) : ∑ j : Fin d, exp (mid d j * u) = ∑ j ∈ range d, f u j :=
    Fin.sum_univ_eq_sum_range (f u) d
  rw [he,he]
  have ht := (abs_nonneg _).trans h
  have hh : ∑ j ∈ range d, (f x j + f x (d-1-j)) ≤
      ∑ j ∈ range d, (f t j + f t (d-1-j)) := by
    apply sum_le_sum
    intro j hj
    unfold f
    rw [mid_mirror (mem_range.mp hj),neg_mul,neg_mul]
    apply symmetric_exp_le
    rw [abs_mul,abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  rw [sum_add_distrib,sum_add_distrib,sum_range_reflect,sum_range_reflect] at hh
  linarith

lemma centered_geom (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ j : Fin d, exp (mid d j * t) ≤ exp ((d:ℝ)*t/2) / t := by
  let f : ℕ → ℝ := fun i => exp (((i:ℝ) - (d:ℝ)/2)*t)
  have he : (∑ j : Fin d, exp (mid d j * t)) * (exp (t/2) - exp (-(t/2))) = f d - f 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => exp (mid d j * t)),sum_mul,
      ← sum_range_sub f d]
    apply sum_congr rfl
    intro j _
    rw [mul_sub,← Real.exp_add,← Real.exp_add]
    unfold f mid
    push_cast
    congr 2 <;> ring
  have hs := Real.self_le_sinh_iff.mpr (by positivity : 0 ≤ t/2)
  rw [Real.sinh_eq] at hs
  apply (le_div_iff₀ ht).mpr
  have hnon : 0 ≤ ∑ j : Fin d, exp (mid d j * t) :=
    sum_nonneg fun _ _ => (Real.exp_pos _).le
  apply (mul_le_mul_of_nonneg_left (by linarith : t ≤ exp (t/2) - exp (-(t/2))) hnon).trans
  rw [he,show f d = exp ((d:ℝ)*t/2) by unfold f; congr 1; ring]
  exact sub_le_self _ (Real.exp_pos _).le

lemma scaled_vandermonde (d : ℕ) (v : Fin d → ℂ) {t : ℝ} (ht : 0 < t)
    (hlo : ∀ i, 1 < ‖v i‖) (hhi : ∀ i, log ‖v i‖ ≤ t) :
    ‖(vandermonde v).det‖ ^ 2 ≤
      (∏ i, ‖v i‖)^(d-1) * (exp ((d:ℝ)*t/2) / t)^d := by
  let w (j : Fin d) : ℂ := ↑(exp (mid d j * (-t/2)))
  have hw : (diagonal w).det = 1 := by
    rw [det_diagonal]
    unfold w
    rw [← Complex.ofReal_prod, ← Real.exp_sum, ← sum_mul, mid_sum,zero_mul,
      Real.exp_zero,Complex.ofReal_one]
  have hnorm (i j : Fin d) : ‖(vandermonde v * diagonal w) i j‖^2 =
      ‖v i‖^(d-1) * exp (mid d j * (2*log ‖v i‖ - t)) := by
    have hv := zero_lt_one.trans (hlo i)
    rw [mul_diagonal, vandermonde_apply,norm_mul,norm_pow]
    unfold w
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      ← Real.exp_log hv, Real.log_exp, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [mid,Nat.cast_sub (show 1 ≤ d by have := i.isLt; omega)]
    push_cast; ring
  have hrow : ∀ i, ∑ j, ‖(vandermonde v * diagonal w) i j‖^2 ≤
      ‖v i‖^(d-1)*(exp ((d:ℝ)*t/2) / t) := by
    intro i
    simp only [hnorm,← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh : |2*log ‖v i‖-t| ≤ t := by
      rw [abs_le]; constructor <;> linarith [Real.log_pos (hlo i),hhi i]
    exact (centered_le d hh).trans (centered_geom d ht)
  have hh := hadamard _ _ (fun i => by have := hlo i; positivity) hrow
  rw [det_mul,hw,mul_one,prod_mul_distrib,prod_pow,prod_const,card_univ,Fintype.card_fin] at hh
  exact hh

end ShortSeries
end

noncomputable section
namespace ShortSeries
open Polynomial Finset Real Matrix
open scoped Classical

variable {d n : ℕ} {G H : ℤ[X]}

lemma vdm_ordered (v : Fin d → ℂ) :
    ‖(vandermonde v).det‖^2 =
      ∏ i, ∏ j, if i ≠ j then ‖v i - v j‖ else 1 := by
  let u (i j : Fin d) := if i < j then ‖v j - v i‖ else (1:ℝ)
  have he : ‖(vandermonde v).det‖ = ∏ i, ∏ j, u i j := by
    rw [det_vandermonde, norm_prod]
    refine prod_congr rfl fun i _ => ?_
    have hi : Ioi i = univ.filter (fun j => i < j) := by ext; simp
    rw [norm_prod, hi,prod_filter]
  rw [he,pow_two]
  conv_lhs => rhs; rw [prod_comm]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  unfold u
  rcases lt_trichotomy i j with h|h|h
  · rw [ite_eq_left h, ite_eq_right h.not_gt, ite_eq_left h.ne, mul_one,norm_sub_rev]
  · simp [h]
  · rw [ite_eq_left h, ite_eq_right h.not_gt, ite_eq_left h.ne', one_mul]

lemma enum_prod {A : Finset ℂ} (e : Fin d ≃ A) (f : ℂ → ℝ) :
    ∏ i, f ↑(e i) = ∏ x ∈ A, f x := by
  rw [prod_subtype A (p := fun x => x ∈ A) (fun _ => Iff.rfl)]
  exact e.prod_comp (fun x => f x)

lemma Factor.disc_eq (h : Factor n G H) (e : Fin d ≃ zr ℂ G) :
    (disc G:ℝ) = ‖(vandermonde (fun i => (e i:ℂ))).det‖^2 := by
  rw [disc,cross,← norm_cast_int,h.res_eq ℂ,norm_prod,vdm_ordered,
      ← enum_prod e (fun x => ‖eval x (liftP ℂ (derivative G))‖)]
  apply prod_congr rfl
  intro i _
  have hx : (e i:ℂ) ∈ (liftP ℂ G).roots := Multiset.mem_toFinset.mp (e i).property
  have he := (IsAlgClosed.splits _).eval_root_derivative (lift_monic ℂ h.mon) hx
  rw [← h.val_roots,← erase_val] at he
  change eval (e i:ℂ) (derivative (liftP ℂ G)) =
    ∏ y ∈ (zr ℂ G).erase (e i:ℂ), ((e i:ℂ)-y) at he
  rw [liftP,derivative_map] at he
  rw [liftP,he,norm_prod,← filter_ne,prod_filter,
    ← enum_prod e (fun y => if (e i:ℂ) ≠ y then ‖(e i:ℂ) - y‖ else 1)]
  apply prod_congr rfl
  intro j _
  simp [e.injective.eq_iff]

def L (n : ℕ) := log (2*(n:ℝ)+1)
def cost (n R : ℕ) := (log R + log n + log ((n:ℝ)+1) - log 2) / n
def endpoint (t l u : ℝ) := u/l * (t + log l - 3*u/2)

lemma L_pos {n : ℕ} (hn : 0 < n) : 0 < L n := by
  have hh : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  exact Real.log_pos (by linarith : 1 < 2*(n:ℝ)+1)

lemma Factor.disc_upper (h : Factor n G H) :
    (disc G:ℝ) ≤ (ct G:ℝ)^(G.natDegree-1) *
      (exp ((G.natDegree:ℝ) * (L n / n) / 2) / (L n / n))^G.natDegree := by
  let e := (equivFinOfCardEq (h.zr_card ℂ)).symm
  have hn : 0 < n := by have := h.hn; omega
  have ht := div_pos (L_pos hn) (Nat.cast_pos.mpr hn : 0 < (n:ℝ))
  rw [h.disc_eq e, h.ct_norm, ← enum_prod e (fun x => ‖x‖)]
  exact scaled_vandermonde _ _ ht (fun i => h.root_outer (e i).property)
    (fun i => (h.log_root (e i).property).le)

lemma Factor.disc_log (h : Factor n G H) :
    log (disc G) ≤ ((G.natDegree:ℝ)-1) * log (ct G) + G.natDegree *
      ((G.natDegree:ℝ) * (L n / n) / 2 - (log (L n) - log n)) := by
  have hn : 0 < n := by have := h.hn; omega
  have ha : 0 < ct G := by have := h.ct_two; omega
  have hL := L_pos hn
  have hh := Real.log_le_log (Nat.cast_pos.mpr h.disc_pos) h.disc_upper
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow,
    Nat.cast_sub h.dg, Nat.cast_one,log_div (by positivity) (by positivity),
    log_exp,log_div (by positivity) (by positivity)] at hh
  exact hh

lemma Factor.product_log (h : Factor n G H) :
    log (ct G) + log (atOne G) + log (disc G) + log (cross G H) =
      G.natDegree * (log n + log ((n:ℝ)+1)) := by
  have hn : 0 < n := by have := h.hn; omega
  have ha : 0 < ct G := by have := h.ct_two; omega
  have hb := h.one_pos
  have hc := h.disc_pos
  have hd := h.cross_pos
  have hh := congrArg (fun z : ℕ => log (z:ℝ)) h.product
  push_cast at hh
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity)] at hh
  exact hh

lemma Factor.log_one_upper (h : Factor n G H) :
    log (atOne G) ≤ log n + log ((n:ℝ)+1) - log 2 := by
  have hh : 2*(atOne G:ℝ) ≤ n*((n:ℝ)+1) := by exact_mod_cast h.one_le
  have hn : 0 < n := by have := h.hn; omega
  have ha := h.one_pos
  have he := Real.log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at he
  linarith

lemma Factor.cost_lower (h : Factor n G H) :
    (G.natDegree:ℝ)/n * (log n - log (ct G) + log (L n) -
      ((G.natDegree:ℝ)/n) * L n / 2) ≤ cost n (cross G H) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by have := h.hn; omega)
  have he := Real.log_le_log hn (by linarith : (n:ℝ) ≤ (n:ℝ)+1)
  rw [cost,le_div_iff₀ hn]
  have hl : (G.natDegree:ℝ)/n * L n = G.natDegree * (L n / n) := by ring
  rw [hl, mul_right_comm,div_mul_cancel₀ _ hn.ne']
  linarith [h.disc_log,h.product_log,h.log_one_upper,
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg G.natDegree)]

lemma Factor.log_half (h : Factor n G H) (hd : G.natDegree ≤ H.natDegree) :
    log (ct G) < L n / 2 := by
  have hn : 0 < n := by have := h.hn; omega
  have hl : (G.natDegree:ℝ)*2 < n := by
    exact_mod_cast (show G.natDegree*2 < n by have := h.size; omega)
  have hn' := (Nat.cast_pos.mpr hn : 0 < (n:ℝ))
  apply h.log_ct_lt.trans
  change G.natDegree * (L n / n) < _
  rw [← mul_div_assoc,div_lt_div_iff₀ hn' (by norm_num)]
  nlinarith [L_pos hn]

lemma lower_endpoint {t l u x : ℝ} (hl : 0 < l) (hu : u ≤ l/2)
    (hx : x ≤ 1/2) (hxu : u ≤ x*l) (hgap : l ≤ t + log l) :
    endpoint t l u ≤ x * (t-u+log l - x*l/2) := by
  have hp : 0 ≤ x-u/l := sub_nonneg.mpr ((div_le_iff₀ hl).mpr hxu)
  have hq : 0 ≤ t + log l - (3*u+x*l)/2 := by nlinarith
  have he : x * (t-u+log l - x*l/2) - endpoint t l u =
      (x-u/l) * (t + log l - (3*u+x*l)/2) := by
    unfold endpoint
    field_simp
    ring
  exact sub_nonneg.mp (he.ge.trans' (mul_nonneg hp hq))

lemma Factor.endpoint_le (h : Factor n G H) (hd : G.natDegree ≤ H.natDegree)
    (hgap : L n ≤ log n + log (L n)) :
    endpoint (log n) (L n) (log (ct G)) ≤ cost n (cross G H) := by
  have hn : 0 < n := by have := h.hn; omega
  apply le_trans _ h.cost_lower
  apply lower_endpoint (L_pos hn) (h.log_half hd).le _ _ hgap
  · rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact_mod_cast (show G.natDegree*2 ≤ n by have := h.size; omega)
  · rw [div_mul_eq_mul_div, mul_div_assoc]
    exact h.log_ct_lt.le

end ShortSeries
end
