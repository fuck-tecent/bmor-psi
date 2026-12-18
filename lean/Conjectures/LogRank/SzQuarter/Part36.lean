import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.RingTheory.RootsOfUnity.Complex
import Conjectures.LogRank.SzQuarter.Part35

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.TangentArity.TransportCost
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {Ω I : Type} [Fintype Ω] [Fintype I]
  {n : ℕ} {R ε τ : ℝ}
  (s : Site Ω) (P : Law (Fin (n+1) → Ω))
  {w : Law (Ω × Ω)}

lemma Site.KL_nn (p : Law Ω) : 0 ≤ p.KL s.u := KL_nonneg fun x _ => s.full x

lemma Site.total_nn {A : Type} [Fintype A] [DecidableEq A] (p : Law (A → Ω)) :
    0 ≤ p.KL (s.u.samples A) := KL_nonneg fun x _ => full_samples _ s.full x

def excess (x : Ω) := (rest P x).KL (s.u.samples (Fin n))

def fee (ε τ : ℝ) := 16/ε^2 * τ^2

lemma charge_drift (h : Coupled (head P) s.u w) (hR : 0 ≤ R) :
    w.E (fun z => √(R + ‖meanC (head P) s.v‖^2 + excess s P z.1)) ≤
      √(R + P.KL (s.u.samples (Fin (n+1)))) := by
  refine (w.E_sqrt_le (f := fun z => R + ‖meanC (head P) s.v‖^2 + excess s P z.1)
    (fun z => add_nonneg (by positivity) (s.total_nn _))).trans (sqrt_le_sqrt ?_)
  rw [E_add,E_const,h.left (excess s P),split_KL P s.u s.full]
  unfold excess
  linarith only [s.drift (head P)]

def residual (a b : I → ℂ) (z : Ω × Ω) :=
  a + (s.v z.1 - s.v z.2 - meanC (head P) s.v) • b

lemma charge_error (h : Coupled (head P) s.u w) (a b : I → ℂ)
    (he : 0 < ε) (hb : cnorm b ^ 2 ≤ τ) :
    w.E (fun z => √(cnorm (residual s P a b z)^2 + ε^2 * excess s P z.1 + n * fee ε τ)) ≤
      √(cnorm a^2 + ε^2*P.KL (s.u.samples (Fin (n+1))) + (↑(n+1:ℕ):ℝ)*fee ε τ) := by
  have h₀ : 0 ≤ fee ε τ := by unfold fee; positivity
  have hh : ∀ z : Ω × Ω, 0 ≤ cnorm (residual s P a b z)^2 +
      ε^2*excess s P z.1 + n * fee ε τ :=
    fun z => add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (s.total_nn _)))
      (by positivity)
  refine (w.E_sqrt_le hh).trans (sqrt_le_sqrt ?_)
  rw [E_add,E_add,E_const,E_mul_left,h.left (excess s P),split_KL P s.u s.full,
    Nat.cast_succ]
  have h₁ := (h.energy s a b).trans (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 8*√((head P).KL s.u))).trans
      (energy_bound (s.KL_nn _) he)))
  unfold residual excess fee
  linarith only [h₁]

def move {J : Type} [Fintype J] (A : J → I → ℂ) (z : J → ℂ) :=
  ∑ i, z i • A i

def Budget {J : Type} [Fintype J] (A : J → I → ℂ) (r : I → ℂ) (R : ℝ) : Prop :=
  ∀ z, cnorm (r + move A z)^2 ≤ R + ∑ i, ‖z i‖^2

variable {A : Fin (n+1) → I → ℂ} {r : I → ℂ}

omit [Fintype I] [Fintype Ω] in
lemma move_cons (A : Fin (n+1) → I → ℂ) (v : Ω → ℂ) (x : Ω) (y : Fin n → Ω) :
    move A (v ∘ Fin.cons x y) = v x • A 0 + move (fun i : Fin n => A i.succ) (v ∘ y) := by
  rw [move,Fin.sum_univ_succ]
  simp only [Function.comp_apply,Fin.cons_zero,Fin.cons_succ,move]

lemma Budget.next (h : Budget A r R) (x : ℂ) :
    Budget (fun i : Fin n => A i.succ) (r + x • A 0) (R+‖x‖^2) := by
  intro z
  have hh := h (Fin.cons x z)
  rw [move,Fin.sum_univ_succ,Fin.sum_univ_succ] at hh
  simp only [Fin.cons_zero,Fin.cons_succ] at hh
  rw [add_assoc,add_assoc R]
  exact hh

def Distance (F : (I → ℂ) → ℝ) : Prop :=
  ∀ x y, F x - F y ≤ cnorm (x-y)

lemma Distance.shift {F : (I → ℂ) → ℝ} (h : Distance F) (u : I → ℂ) :
    Distance (fun x => F (x+u)) := by
  intro x y
  simpa only [add_sub_add_right_eq_sub] using h (x+u) (y+u)

end LogRank.TangentArity.Transport
end

-- LogRank.TangentArity.Transport
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix

variable {Ω I : Type} [Fintype Ω] [Fintype I]
  {n : ℕ} {R ε τ : ℝ} (s : Site Ω)

theorem induction_bound (P : Law (Fin n → Ω)) (A : Fin n → I → ℂ)
    (F : (I → ℂ) → ℝ) (r a : I → ℂ)
    (hf : Distance F) (he : 0 < ε) (hR : 0 ≤ R)
    (hA : ∀ i, cnorm (A i)^2 ≤ τ) (hd : Budget A r R) :
    P.E (fun z => F (r+a+move A (s.v ∘ z))) -
      (s.u.samples (Fin n)).E (fun z => F (move A (s.v ∘ z))) ≤
      √(R+P.KL (s.u.samples (Fin n))) +
        √(cnorm a^2 + ε^2*P.KL (s.u.samples (Fin n)) + n*fee ε τ) := by
  induction n generalizing R r a F with
  | zero =>
    have hv := hd 0
    have hn := s.total_nn P
    simp only [move,univ_eq_empty,sum_empty,add_zero,E_const,Nat.cast_zero,zero_mul] at hv ⊢
    have hh := hf (r+a) 0
    rw [sub_zero] at hh
    exact hh.trans ((cnorm_add r a).trans (add_le_add
      (le_sqrt_of_sq_le (hv.trans (le_add_of_nonneg_right hn)))
      (le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity)))))
  | succ n ih =>
    obtain ⟨w,hw⟩ := maximal (head P) s.u
    let f (x : Ω) := (rest P x).E (fun z => F (r+a+move A (s.v ∘ Fin.cons x z)))
    let g (y : Ω) := (s.u.samples (Fin n)).E (fun z => F (move A (s.v ∘ Fin.cons y z)))
    rw [split_mean,s.u.E_samples_succ,← hw.left f,← hw.right g,← E_sub]
    refine le_trans ?_ (add_le_add (charge_drift s P hw hR) (charge_error s P hw a (A 0) he (hA 0)))
    rw [← E_add]
    refine w.E_mono fun z _ => ?_
    let m := meanC (head P) s.v
    let A' (i : Fin n) := A i.succ
    let v := s.v z.2 • A 0
    have hh := ih (rest P z.1) A' (fun t => F (t+v)) (r+m • A 0) (residual s P a (A 0) z)
      (hf.shift v) (add_nonneg hR (sq_nonneg ‖m‖)) (fun i => hA i.succ) (hd.next m)
    refine le_trans (le_of_eq ?_) hh
    refine congrArg₂ (· - ·) ((rest P z.1).E_congr (fun x _ => ?_))
      ((s.u.samples (Fin n)).E_congr (fun y _ => ?_))
    · rw [move_cons]
      unfold residual A' m v
      congr 1
      rw [sub_smul,sub_smul]
      abel
    · rw [move_cons,add_comm]

theorem fin_bound (P : Law (Fin n → Ω)) (A : Fin n → I → ℂ)
    (F : (I → ℂ) → ℝ)
    (hf : Distance F) (he : 0 < ε)
    (hA : ∀ i, cnorm (A i)^2 ≤ τ) (hd : Budget A 0 0)
    (hn : n * fee ε τ ≤ 1) :
    P.E (fun z => F (move A (s.v ∘ z))) -
      (s.u.samples (Fin n)).E (fun z => F (move A (s.v ∘ z))) ≤
      (1+ε)*√(P.KL (s.u.samples (Fin n))) + 1 := by
  have hh := induction_bound s P A F 0 0 hf he le_rfl hA hd
  simp only [zero_add,cnorm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow] at hh
  rw [add_mul,one_mul,add_assoc]
  refine hh.trans (add_le_add le_rfl ?_)
  have hk := s.total_nn P
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [add_sq,mul_pow,sq_sqrt hk]
  linarith only [hn,mul_nonneg (show 0 ≤ 2*ε by positivity) (sqrt_nonneg
    (P.KL (s.u.samples (Fin n))))]

end LogRank.TangentArity.Transport
end

-- LogRank.TangentArity.Events
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J] [DecidableEq J]
  {n : ℕ} {R ε τ : ℝ} (s : Site Ω)

lemma fin_event (A : Fin n → I → ℂ) (F : (I → ℂ) → ℝ)
    (hf : Distance F) (he : 0 < ε)
    (hA : ∀ i, cnorm (A i)^2 ≤ τ) (hd : Budget A 0 0)
    (hn : n * fee ε τ ≤ 1) (S : (Fin n → Ω) → Prop)
    (hs : 0 < (s.u.samples (Fin n)).prob S)
    (h : ∀ z, S z → R ≤ F (move A (s.v ∘ z))) :
    R - (s.u.samples (Fin n)).E (fun z => F (move A (s.v ∘ z))) ≤
      (1+ε)*√(-log ((s.u.samples (Fin n)).prob S)) + 1 := by
  have hh := fin_bound s ((s.u.samples (Fin n)).condition S) A F hf he hA hd hn
  rw [condition_KL _ _ hs] at hh
  refine le_trans (sub_le_sub ?_ le_rfl) hh
  · rw [← ((s.u.samples (Fin n)).condition S).E_const R]
    refine Law.E_mono _ fun x hx => h x ?_
    exact ((s.u.samples (Fin n)).condition_pos_iff S hs x).mp hx |>.2

lemma sample_change (p : Law Ω) (e : Fin n ≃ J) (f : (J → Ω) → ℝ) :
    (p.samples J).E f = (p.samples (Fin n)).E (fun x => f (x ∘ e.symm)) := by
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Ω)) _ _ fun x => ?_
  simp only [samples_apply,Equiv.arrowCongr_apply,Equiv.refl_apply,Function.comp_apply,
    Equiv.symm_symm]
  rw [e.prod_comp (fun i => p (x i))]
  simp [Function.comp_def]

omit [DecidableEq J] in
lemma budget_change (A : J → I → ℂ) (e : Fin n ≃ J) (hd : Budget A 0 0) :
    Budget (A ∘ e) 0 0 := by
  intro z
  have hh := hd (z ∘ e.symm)
  rw [move, ← e.sum_comp (fun j => (z ∘ e.symm) j • A j),
    ← e.sum_comp (fun j => ‖(z ∘ e.symm) j‖^2)] at hh
  simpa only [move,Function.comp_apply,Equiv.symm_apply_apply] using hh

lemma event_shift (A : J → I → ℂ) (F : (I → ℂ) → ℝ)
    (hf : Distance F) (he : 0 < ε)
    (hA : ∀ i, cnorm (A i)^2 ≤ τ) (hd : Budget A 0 0)
    (hn : Fintype.card J * fee ε τ ≤ 1) (S : (J → Ω) → Prop)
    (hs : 0 < (s.u.samples J).prob S)
    (h : ∀ z, S z → R ≤ F (move A (s.v ∘ z))) :
    R - (s.u.samples J).E (fun z => F (move A (s.v ∘ z))) ≤
      (1+ε)*√(-log ((s.u.samples J).prob S)) + 1 := by
  let e := (Fintype.equivFin J).symm
  let S' (z : Fin (Fintype.card J) → Ω) := S (z ∘ e.symm)
  have hp : (s.u.samples J).prob S = (s.u.samples _).prob S' := by
    rw [prob_E,prob_E,sample_change _ e]
  have hm (z : Fin (Fintype.card J) → Ω) :
      move A (s.v ∘ (z ∘ e.symm)) = move (A ∘ e) (s.v ∘ z) := by
    rw [move,← e.sum_comp (fun j => (s.v ∘ (z ∘ e.symm)) j • A j)]
    simp [move]
  rw [hp] at hs ⊢
  rw [sample_change _ e]
  simp_rw [hm]
  refine fin_event s (A ∘ e) _ hf he (fun i => hA (e i)) (budget_change A e hd) hn S' hs ?_
  intro z hz
  rw [← hm]
  exact h _ hz

end LogRank.TangentArity.Transport
end

-- LogRank.TangentArity.Tail
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {Ω : Type} [Fintype Ω] (p : Law Ω) (f : Ω → ℝ) {ε : ℝ}

def tail (x : Ω) := p.prob (fun y => f x ≤ f y)

lemma tail_pos (hp : ∀ x, 0 < p x) (x : Ω) : 0 < tail p f x :=
  (hp x).trans_le (p.prob_ge (fun y => f x ≤ f y) le_rfl)

lemma tail_nn (x : Ω) : 0 ≤ -log (tail p f x) :=
  neg_nonneg.mpr (log_nonpos (p.prob_nn _) (p.prob_le_one _))

lemma tail_step {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (he : 0 < ε) (he' : ε ≤ 1) :
    a ^ ε + ε * ((b-a) * b ^ (ε-1)) ≤ b ^ ε := by
  have hh := geom_mean_le_arith_mean2_weighted he.le (sub_nonneg.mpr he') ha hb.le
    (by ring)
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hb (1-ε))
  rw [add_mul,mul_assoc ε,mul_assoc (b-a),← rpow_add hb,← rpow_add hb,
    show ε - 1 + (1 - ε) = 0 by ring,show ε + (1 - ε) = 1 by ring,rpow_zero,rpow_one]
  linarith only [hh]

lemma tail_sum (hp : ∀ x, 0 < p x) (he : 0 < ε) (he' : ε ≤ 1) (S : Finset Ω) :
    ε * (∑ x ∈ S, p x * tail p f x ^ (ε-1)) ≤ (∑ x ∈ S, p x) ^ ε := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h,zero_rpow he.ne']
    obtain ⟨x,hx,hx'⟩ := S.exists_min_image f h
    let S' := S.erase x
    let a := ∑ y ∈ S', p y
    let b := ∑ y ∈ S, p y
    have ha : 0 ≤ a := sum_nonneg fun _ _ => p.nn _
    have hb : 0 < b := sum_pos (fun _ _ => hp _) h
    have hq : b ≤ tail p f x := by
      calc
        _ = ∑ y ∈ S, if f x ≤ f y then p y else 0 :=
          sum_congr rfl fun y hy => (ite_eq_left (hx' y hy)).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ S)
          (fun y _ _ => by split; exact p.nn _; exact le_rfl)
    have hv := rpow_le_rpow_of_nonpos hb hq (sub_nonpos.mpr he')
    have hw := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (p.nn x)) he.le
    have hx'' : b-a = p x := sub_eq_iff_eq_add.mpr
      ((S.add_sum_erase (fun y => p y) hx).symm)
    have ht := tail_step ha hb he he'
    rw [hx''] at ht
    rw [← S.sum_erase_add _ hx,mul_add]
    exact (add_le_add (ih _ (erase_ssubset hx)) hw).trans ht

theorem tail_exp (hp : ∀ x, 0 < p x) (he : 0 < ε) (he' : ε ≤ 1) :
    p.E (fun x => exp ((1-ε)*(-log (tail p f x)))) ≤ 1/ε := by
  have hh := tail_sum p f hp he he' univ
  rw [p.total,one_rpow] at hh
  simp_rw [rpow_def_of_pos (tail_pos p f hp _) _,show ∀ x : Ω,
    log (tail p f x)*(ε-1) = (1-ε)*(-log (tail p f x)) from fun x => by ring] at hh
  exact (le_div_iff₀' he).mpr hh

end LogRank.TangentArity.Transport
end

-- LogRank.TangentArity.Concentration
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J] [DecidableEq J]
  {ε τ : ℝ}

def Concentrated (p : Law Ω) (g : Ω → I → ℂ) (ε : ℝ) : Prop :=
  ∀ S : Ω → Prop, 1/2 ≤ p.prob S → ∃ t : Ω → ℝ, (∀ x, 0 ≤ t x) ∧
    (∀ x, ∃ y, S y ∧ cnorm (g x - g y) ≤ 4 + (1+ε)*√(t x)) ∧
    p.E (fun x => exp ((1-ε)*t x)) ≤ 1/ε

lemma closest (p : Law Ω) (g : Ω → I → ℂ) (S : Ω → Prop) (hs : 0 < p.prob S) :
    ∃ F, Distance (I := I) F ∧ (∀ x, S x → F (g x) = 0) ∧
      ∀ x, ∃ y, S y ∧ cnorm (g x - g y) = F (g x) := by
  obtain ⟨z,hz⟩ := (p.condition S).exists_pos
  let W := univ.filter S
  have hw : W.Nonempty := ⟨z,mem_filter.mpr ⟨mem_univ _,((p.condition_pos_iff S hs z).mp hz).2⟩⟩
  choose y hy h using fun x => W.exists_min_image (fun y => cnorm (x - g y)) hw
  refine ⟨fun x => cnorm (x - g (y x)),?_,?_,fun x =>
    ⟨y (g x),(mem_filter.mp (hy _)).2,rfl⟩⟩
  · intro x t
    refine sub_le_iff_le_add.mpr ((h x _ (hy t)).trans ?_)
    simpa only [sub_add_sub_cancel] using cnorm_add (x-t) (t - g (y t))
  · intro x hx
    have hh := h (g x) x (mem_filter.mpr ⟨mem_univ _,hx⟩)
    rw [sub_self,cnorm_zero] at hh
    exact le_antisymm hh (cnorm_nn _)

lemma Distance.neg {F : (I → ℂ) → ℝ} (h : Distance F) : Distance (fun x => - F x) := by
  intro x y
  rw [neg_sub_neg,← cnorm_neg,neg_sub]
  exact h y x

theorem concentrated (s : Site Ω) (A : J → I → ℂ)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hA : ∀ i, cnorm (A i)^2 ≤ τ) (hd : Budget A 0 0)
    (hn : Fintype.card J * fee ε τ ≤ 1) :
    Concentrated (s.u.samples J) (fun x => move A (s.v ∘ x)) ε := by
  let p := s.u.samples J
  let g (x : J → Ω) := move A (s.v ∘ x)
  intro S hs
  have hp := full_samples s.u s.full (I := J)
  have hu : 0 < p.prob S := lt_of_lt_of_le (by norm_num) hs
  obtain ⟨F,hf,hz,hf'⟩ := closest p g S hu
  let f (x : J → Ω) := F (g x)
  have hh : p.E f ≤ 3 := by
    have hw := event_shift s A _ hf.neg he hA hd hn S hu (R := 0) (fun x hx => by
      change 0 ≤ -F (g x)
      rw [hz x hx,neg_zero])
    rw [E_neg,zero_sub,neg_neg] at hw
    have hs' : √(-log (p.prob S)) ≤ 1 := by
      apply sqrt_le_iff.mpr
      refine ⟨by norm_num,?_⟩
      rw [← log_inv]
      have hi := (one_div_le_one_div_of_le (by norm_num) hs)
      rw [one_div] at hi
      linarith only [hi,log_le_sub_one_of_pos (inv_pos.mpr hu)]
    refine hw.trans ?_
    exact (add_le_add (mul_le_mul (show 1+ε ≤ 2 by linarith) hs' (sqrt_nonneg _)
      (by norm_num)) le_rfl).trans (by norm_num)
  refine ⟨fun x => -log (tail p f x),tail_nn _ _,?_,tail_exp p f hp he he'⟩
  intro x
  obtain ⟨y,hy,hy'⟩ := hf' x
  refine ⟨y,hy,?_⟩
  have ht := event_shift s A F hf he hA hd hn (fun y => f x ≤ f y) (tail_pos p f hp x)
    (R := f x) (fun _ h => h)
  change cnorm (g x - g y) ≤ _
  rw [hy']
  change f x ≤ _
  change f x - p.E f ≤ (1+ε)*√(-log (tail p f x)) + 1 at ht
  linarith only [hh,ht]

end LogRank.TangentArity.Transport
end

-- LogRank.Heat.Construct
noncomputable section
namespace LogRank
open Finset Real
open scoped Classical

namespace Entropy.Law
variable {A : Type} [Fintype A] (p q : Law A)

def bary {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b = 1) : Law A where
  mass x := a * p x + b * q x
  nn x := add_nonneg (mul_nonneg ha (p.nn _)) (mul_nonneg hb (q.nn _))
  total := by rw [sum_add_distrib,← mul_sum,← mul_sum,p.total,q.total,mul_one,mul_one,ht]

theorem bary_apply {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b = 1) (x : A) :
    p.bary q ha hb ht x = a * p x + b * q x := rfl

theorem E_bary {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a+b = 1) (f : A → ℝ) :
    (p.bary q ha hb ht).E f = a * p.E f + b * q.E f := by
  simp only [E,bary_apply,add_mul,mul_assoc,mul_sum,sum_add_distrib]

private theorem lower_log {a : ℝ} (ha : 0 < a) (hd : ∀ x, a * p x ≤ q x) :
    log a - p.H ≤ p.E (fun x => log (q x)) := by
  rw [sub_eq_add_neg,← p.E_log,← p.E_const (log a),← p.E_add]
  refine p.E_mono fun x hx => ?_
  rw [← log_mul ha.ne' hx.ne']
  exact log_le_log (mul_pos ha hx) (hd x)

theorem H_bary {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : a+b = 1) :
    (p.bary q ha.le hb.le ht).H ≤ a * p.H + b * q.H + 1 := by
  let d := p.bary q ha.le hb.le ht
  have hp := mul_le_mul_of_nonneg_left (p.lower_log d ha fun x =>
    le_add_of_nonneg_right (mul_nonneg hb.le (q.nn x))) ha.le
  have hq := mul_le_mul_of_nonneg_left (q.lower_log d hb fun x =>
    le_add_of_nonneg_left (mul_nonneg ha.le (p.nn x))) hb.le
  have hl (x : ℝ) (hx : 0 < x) : x * (-log x) ≤ 1 - x := by
    simpa using log_ratio x 1 hx.le zero_le_one (fun _ => zero_lt_one)
  rw [H,E_bary]
  dsimp only [d] at hp hq
  linarith [hl _ ha,hl _ hb]

end Entropy.Law

namespace Heat
open Entropy Entropy.Law

variable {G : Type} [Fintype G] [AddCommGroup G]

private lemma initial (G : Type) [Fintype G] [AddCommGroup G] :
    ∃ d : Law G, (∀ q, 0 < d q) ∧ 1/2 ≤ d 0 ∧ d.H ≤ 2 := by
  let N := (Fintype.card G : ℝ)
  have hN : 1 ≤ N := Nat.one_le_cast.mpr Fintype.card_pos
  have hN' : 0 < N := zero_lt_one.trans_le hN
  let b := 1 / (N+1)
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have ha : 0 < 1 - b := by linarith
  let d := (atom (0 : G)).bary (uniform G) ha.le hb.le (sub_add_cancel 1 b)
  refine ⟨d,?_,?_,?_⟩
  · intro q
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le ((atom (0 : G)).nn q))
      (mul_pos hb (one_div_pos.mpr hN'))
  · have hd : d 0 = (1-b)*1 + b*(1/N) := by simp [d,bary_apply,atom,uniform_apply,N]
    rw [hd,mul_one]
    exact le_add_of_le_of_nonneg (by linarith) (mul_nonneg hb.le (one_div_nonneg.mpr hN'.le))
  refine ((atom (0:G)).H_bary (uniform G) ha hb (sub_add_cancel 1 b)).trans ?_
  have hu := (uniform G).H_le_log_card univ fun x _ => mem_univ _
  rw [card_univ] at hu
  have hl : (uniform G).H ≤ N + 1 :=
    hu.trans ((log_le_sub_one_of_pos hN').trans (by linarith))
  have h := mul_le_mul_of_nonneg_left hl hb.le
  have he : b * (N+1) = 1 := one_div_mul_cancel (by linarith)
  rw [H_atom,mul_zero,zero_add]
  linarith

private def smooth (η d : Law G) : ℕ → Law G
  | 0 => d
  | n+1 => d.bary (η.conv (smooth η d n))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

private lemma smooth_apply (η d : Law G) (n : ℕ) (q : G) :
    smooth η d (n+1) q = 1/2 * d q + 1/2 * (η.conv (smooth η d n)) q := rfl

private lemma smooth_lower (η d : Law G) (n : ℕ) (q : G) :
    1/2 * d q ≤ smooth η d n q := by
  cases n with
  | zero => exact mul_le_of_le_one_left (d.nn _) (by norm_num)
  | succ n => exact le_add_of_nonneg_right (mul_nonneg (by norm_num) ((η.conv (smooth η d n)).nn q))

private lemma smooth_entropy (η d : Law G) (hd : d.H ≤ 2) (n : ℕ) :
    (smooth η d n).H ≤ η.H + 6 := by
  induction n with
  | zero => rw [smooth]; linarith [η.H_nonneg]
  | succ n ih =>
    refine (d.H_bary (η.conv (smooth η d n)) (by norm_num : (0:ℝ) < 1/2)
      (by norm_num : (0:ℝ) < 1/2) (by norm_num)).trans ?_
    linarith [η.H_conv_le (smooth η d n)]

private lemma smooth_diff (η d : Law G) (n : ℕ) (q : G) :
    smooth η d (n+1) q - smooth η d n q ≤ 1 / 2^n := by
  induction n generalizing q with
  | zero => simp only [pow_zero,div_one]; linarith [(smooth η d 1).le_one q,(smooth η d 0).nn q]
  | succ n ih =>
    have h := η.E_le_of_forall_le (f := fun x => smooth η d (n+1) (q-x) - smooth η d n (q-x))
      (fun x _ => ih (q-x))
    rw [E_sub] at h
    rw [smooth_apply,smooth_apply η d n,conv_apply,conv_apply,pow_succ,← div_div]
    linarith

theorem exists_kernel (η : Law G) : Nonempty (Kernel η) := by
  obtain ⟨d,hd,h0,hH⟩ := initial G
  obtain ⟨q,_,hq⟩ := univ.exists_min_image d.mass univ_nonempty
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1 / d q) (by norm_num : (1:ℝ) < 2)
  have hu := (div_lt_iff₀ (hd q)).mp hn
  have hm : 1 / (2:ℝ)^n ≤ d q := (div_le_iff₀' (by positivity)).mpr hu.le
  have hstay (m) : 1/4 ≤ smooth η d m 0 := by linarith [smooth_lower η d m 0]
  refine ⟨⟨smooth η d (n+1),fun x =>
    (mul_pos (by norm_num) (hd x)).trans_le (smooth_lower _ _ _ _),
    hstay _,?_,?_,smooth_entropy η d hH _⟩⟩
  · intro x
    have hl := η.mul_le_conv (smooth η d n) x 0
    rw [add_zero] at hl
    rw [smooth_apply]
    linarith [mul_le_mul_of_nonneg_left (hstay n) (η.nn x),hd x]
  intro x
  have h := smooth_diff η d (n+1) x
  rw [smooth_apply,pow_succ,← div_div] at h
  linarith [hm.trans (hq x (mem_univ x))]

def kernel (η : Law G) : Kernel η := Classical.choice (exists_kernel η)

end Heat
end LogRank
end

-- LogRank.Heat.Grid
noncomputable section
namespace LogRank.Heat.Grid
open Entropy Entropy.Law Finset Real
open scoped Classical

variable (T : Grid)

theorem law_E (f : T.Index → ℝ) : T.law.E f = (∑ u, f u) / (T.L * (T.A:ℝ)) := by
  rw [law,uniform_E,T.size,Nat.cast_mul]

theorem size_pos : 0 < T.L * (T.A:ℝ) :=
  mul_pos (Nat.cast_pos.mpr T.hL) (Nat.cast_pos.mpr T.hA)

theorem lower (u : T.Index) : 2^u.1.val * T.A ≤ T.time u :=
  Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem upper (u : T.Index) : T.time u < 2^(u.1.val+1) * T.A := by
  rw [time,pow_succ,mul_assoc,two_mul]
  exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left u.2.isLt _) (by positivity)

theorem time_ge (u : T.Index) : T.A ≤ T.time u :=
  (Nat.le_mul_of_pos_left T.A (by positivity : 0 < 2^u.1.val)).trans (T.lower u)

theorem time_pos (u : T.Index) : 1 ≤ T.time u := T.hA.trans_le (T.time_ge u)

theorem time_lt (u : T.Index) : T.time u < 2^T.L * T.A :=
  (T.upper u).trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) u.1.isLt))

theorem time_injective : Function.Injective T.time := by
  have hlt (u v : T.Index) (h : u.1.val < v.1.val) : T.time u < T.time v :=
    (T.upper u).trans_le ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) h)).trans (T.lower v))
  intro u v he
  have h : u.1.val = v.1.val := le_antisymm
    (le_of_not_gt fun h => (hlt _ _ h).ne he.symm)
    (le_of_not_gt fun h => (hlt _ _ h).ne he)
  refine Prod.ext (Fin.ext h) (Fin.ext ?_)
  rw [time,time,h] at he
  exact Nat.add_left_cancel (Nat.mul_left_cancel (by positivity) he)

theorem drop (d : ℕ → ℝ) (hn : ∀ t, 1 ≤ t → 0 ≤ d t)
    (ha : ∀ t, 1 ≤ t → d (t+1) ≤ d t) :
    T.law.E (fun u => d (T.time u) - d (T.time u+1)) ≤ d 1 / (T.L * (T.A:ℝ)) := by
  rw [law_E]
  apply div_le_div_of_nonneg_right _ T.size_pos.le
  let f (n : ℕ) := d (n+1) - d (n+1+1)
  let e (u : T.Index) := T.time u - 1
  have he (u : T.Index) : e u + 1 = T.time u := Nat.sub_add_cancel (T.time_pos u)
  have hi : Function.Injective e := fun u v h =>
    T.time_injective (by rw [← he u,← he v,h])
  calc
    _ ≤ ∑ n ∈ range (2^T.L * T.A), f n := by
      apply sum_le_sum_of_injOn e (Set.injOn_of_injective hi)
      · intro n hn
        obtain ⟨u,_,rfl⟩ := mem_image.mp hn
        exact mem_range.mpr ((Nat.sub_le _ _).trans_lt (T.time_lt u))
      · intro u _
        unfold f
        rw [he]
      intro n _ _
      exact sub_nonneg.mpr (ha _ (by omega))
    _ = d 1 - d (2^T.L * T.A + 1) := sum_range_sub' (fun n => d (n+1)) _
    _ ≤ d 1 := sub_le_self _ (hn _ (by omega))

private lemma scale_sum (d : ℕ → ℝ) (b : ℝ)
    (hn : ∀ t, 0 ≤ d t) (hb : ∀ t, d t ≤ b) (L r : ℕ) :
    ∑ j ∈ range L, (d j - d (r+j)) ≤ (r:ℝ) * b := by
  have he := (sum_range_add d L r).symm.trans
    ((congrArg (fun k => ∑ j ∈ range k, d j) (Nat.add_comm L r)).trans (sum_range_add d r L))
  have h₁ : 0 ≤ ∑ j ∈ range r, d (L+j) := sum_nonneg fun j _ => hn _
  have h₂ : ∑ j ∈ range r, d j ≤ r * b :=
    (sum_le_sum (fun j _ => hb j)).trans_eq (by simp)
  rw [sum_sub_distrib]
  linarith

theorem dilate (d : ℕ → ℝ) (hn : ∀ t, 1 ≤ t → 0 ≤ d t)
    (ha : ∀ t u, 1 ≤ t → t ≤ u → d u ≤ d t) {m r : ℕ} (hm : 1 ≤ m) (hr : m ≤ 2^r) :
    T.law.E (fun u => d (T.time u) - d (m*T.time u)) ≤ (r:ℝ) / T.L * d 1 := by
  rw [law_E,div_le_iff₀ T.size_pos,Fintype.sum_prod_type,sum_comm]
  calc
    _ ≤ ∑ _ : Fin T.A, (r:ℝ) * d 1 := by
      refine sum_le_sum fun i _ => ?_
      let t (j : ℕ) := 2^j * (T.A+i.val)
      have ht (j) : 1 ≤ t j := Nat.mul_pos (by positivity) (by have := T.hA; omega)
      have hn' (j) : 0 ≤ d (t j) := hn _ (ht j)
      have hb (j) : d (t j) ≤ d 1 := ha 1 _ le_rfl (ht j)
      refine le_trans ?_ (scale_sum (fun j => d (t j)) _ hn' hb T.L r)
      rw [← Fin.sum_univ_eq_sum_range]
      refine sum_le_sum fun j _ => sub_le_sub_left ?_ _
      change d (t (r+j.val)) ≤ d (m*t j.val)
      apply ha _ _ (Nat.mul_pos hm (ht _))
      rw [show t (r+j.val) = 2^r * t j.val by simp only [t,pow_add,mul_assoc]]
      exact Nat.mul_le_mul_right _ hr
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      have hL := (Nat.cast_pos (α := ℝ)).mpr T.hL
      field_simp

end LogRank.Heat.Grid
end

-- LogRank.Heat.Dissipation
noncomputable section
namespace LogRank.Heat
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G] {η : Law G}

def penalty (z : ℝ) : ℝ := z - 1 - log z

theorem penalty_nn {z : ℝ} (hz : 0 < z) : 0 ≤ penalty z :=
  sub_nonneg.mpr (log_le_sub_one_of_pos hz)

theorem abs_log_le {z : ℝ} (hz : 0 < z) : |log z| ≤ 2 * √(penalty z) + penalty z := by
  have hl := log_le_sub_one_of_pos (sqrt_pos_of_pos hz)
  rw [log_sqrt hz.le] at hl
  have hu : (√z - 1)^2 ≤ penalty z := by
    unfold penalty
    nlinarith [sq_sqrt hz.le]
  have hu' := le_sqrt_of_sq_le hu
  have hl' := le_sqrt_of_sq_le (show (1 - √z)^2 ≤ penalty z by nlinarith)
  apply abs_le.mpr
  constructor
  · have he : 1-z ≤ 2*(1-√z) := by nlinarith [sq_sqrt hz.le,sq_nonneg (1-√z)]
    linarith [show penalty z = z - 1 - log z from rfl]
  · linarith [penalty_nn hz]

namespace Kernel
variable (W : Kernel η)

def diff (t : ℕ) (h q : G) : ℝ := log (W.p t q) - log (W.p t (q+h))

theorem D_eq (t : ℕ) (h : G) : W.D t h = (W.p t).E (W.diff t h) := rfl

theorem log_shift {x : G} (hx : 0 < η x) (q : G) :
    log (W.step q) - log (W.step (q+x)) ≤ log (2 / η x) := by
  rw [← log_div (W.pos _).ne' (W.pos _).ne']
  apply log_le_log (div_pos (W.pos _) (W.pos _))
  rw [div_le_div_iff₀ (W.pos _) hx,mul_comm (W.step q),add_comm q x]
  exact (η.mul_le_conv W.step x q).trans (W.control _)

theorem log_word {I : Type} (S : Finset I) (a : I → G) (ha : ∀ i ∈ S, 0 < η (a i))
    (q : G) : log (W.step q) - log (W.step (q + ∑ i ∈ S, a i)) ≤
      ∑ i ∈ S, log (2 / η (a i)) := by
  induction S using Finset.induction_on generalizing q with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi,← add_assoc]
    have h := ih (fun j hj => ha j (mem_insert_of_mem hj)) (q+a i)
    linarith [W.log_shift (ha i (mem_insert_self _ _)) q]

theorem word {I : Type} (S : Finset I) (a : I → G) (ha : ∀ i ∈ S, 0 < η (a i)) :
    W.D 1 (∑ i ∈ S, a i) ≤ ∑ i ∈ S, log (2 / η (a i)) := by
  rw [D,p_one]
  exact W.step.E_le_of_forall_le fun q _ => W.log_word S a ha q

def ratio (t : ℕ) (h q x : G) : ℝ :=
  W.p (t+1) (q+x) / W.p (t+1) (q+x+h) * W.p t (q+h) / W.p t q

theorem ratio_pos {t : ℕ} (ht : 1 ≤ t) (h q x : G) : 0 < W.ratio t h q x :=
  div_pos (mul_pos (div_pos (W.p_pos (by omega) _) (W.p_pos (by omega) _))
    (W.p_pos ht _)) (W.p_pos ht _)

theorem log_ratio_eq {t : ℕ} (ht : 1 ≤ t) (h q x : G) :
    log (W.ratio t h q x) = W.diff (t+1) h (q+x) - W.diff t h q := by
  have hp := W.p_pos (t := t+1) (by omega)
  rw [ratio,log_div (mul_pos (div_pos (hp _) (hp _)) (W.p_pos ht _)).ne' (W.p_pos ht q).ne',
    log_mul (div_pos (hp _) (hp _)).ne' (W.p_pos ht _).ne',
    log_div (hp _).ne' (hp _).ne',diff,diff]
  ring

theorem E_ratio {t : ℕ} (ht : 1 ≤ t) (h : G) :
    (W.p t).E (fun q => W.step.E (W.ratio t h q)) = 1 := by
  let f (y : G) := W.p (t+1) (y-h) / W.p (t+1) y
  have he (x : G) : (W.p t).E (fun q => W.ratio t h q x) =
      (W.p t).E (fun q => f (q+x)) := by
    rw [E,E,← sum_shift h (fun q => W.p t q * f (q+x))]
    refine sum_congr rfl fun q _ => ?_
    dsimp only [ratio,f]
    rw [show h+q+x = q+x+h by abel,add_sub_cancel_right,add_comm h q,
      mul_div_cancel₀ _ (W.p_pos ht _).ne',mul_comm]
  rw [E_comm]
  simp_rw [he]
  rw [E_comm,← E_conv,conv_comm,← W.p_succ]
  calc
    _ = ∑ y, W.p (t+1) (y-h) :=
      sum_congr rfl fun y _ => mul_div_cancel₀ _ (W.p_pos (by omega) _).ne'
    _ = 1 := by rw [sum_unshift,(W.p (t+1)).total]

theorem E_log_ratio {t : ℕ} (ht : 1 ≤ t) (h : G) :
    (W.p t).E (fun q => W.step.E (fun x => log (W.ratio t h q x))) =
      W.D (t+1) h - W.D t h := by
  simp_rw [W.log_ratio_eq ht,E_sub,E_const]
  rw [← E_conv _ _ (W.diff (t+1) h),conv_comm,← W.p_succ]
  rfl

theorem dissipation {t : ℕ} (ht : 1 ≤ t) (h : G) :
    (W.p t).E (fun q => W.step.E (fun x => penalty (W.ratio t h q x))) =
      W.D t h - W.D (t+1) h := by
  simp only [penalty,E_sub,E_const]
  rw [W.E_ratio ht,W.E_log_ratio ht]
  ring

theorem drop_nn {t : ℕ} (ht : 1 ≤ t) (h : G) : 0 ≤ W.D t h - W.D (t+1) h := by
  rw [← W.dissipation ht]
  exact (W.p t).E_nonneg fun q => W.step.E_nonneg fun x => penalty_nn (W.ratio_pos ht h q x)

theorem D_anti {t u : ℕ} (ht : 1 ≤ t) (htu : t ≤ u) (h : G) : W.D u h ≤ W.D t h := by
  induction u, htu using Nat.le_induction with
  | base => exact le_rfl
  | succ u hut ih => exact (sub_nonneg.mp (W.drop_nn (ht.trans hut) h)).trans ih

end Kernel
end LogRank.Heat
end

-- LogRank.Heat.Defect
noncomputable section
namespace LogRank.Heat.Kernel
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G] {η : Law G} (W : Kernel η)

def defect (t : ℕ) (h x : G) : ℝ := |W.D t x + W.D t h - W.D t (h+x)|

private theorem E_log_abs {t : ℕ} (ht : 1 ≤ t) (h : G) :
    (W.p t).E (fun q => W.step.E (fun x => |log (W.ratio t h q x)|)) ≤
      2 * √(W.D t h - W.D (t+1) h) + (W.D t h - W.D (t+1) h) := by
  let r (z : G × G) := W.ratio t h z.1 z.2
  let P := (W.p t).joint (fun _ => W.step)
  have hd : P.E (fun z => penalty (r z)) = W.D t h - W.D (t+1) h := by
    rw [E_joint]
    exact W.dissipation ht h
  have hr (z) : 0 < r z := W.ratio_pos ht h _ _
  have hl := P.E_mono (f := fun z => |log (r z)|)
    (g := fun z => 2 * √(penalty (r z)) + penalty (r z))
    (fun z _ => abs_log_le (hr z))
  rw [E_add,E_mul_left,hd,E_joint] at hl
  have hs := P.E_sqrt_le (f := fun z => penalty (r z)) fun z => penalty_nn (hr z)
  rw [hd] at hs
  exact hl.trans (add_le_add_left (mul_le_mul_of_nonneg_left hs zero_le_two) _)

private theorem log_split {t : ℕ} (ht : 1 ≤ t) (h x : G) :
    W.defect t h x ≤ (W.p t).E (fun q => |log (W.ratio t h q x)| +
        |log (W.ratio t h (q+x) 0)|) := by
  have he : W.D t x + W.D t h - W.D t (h+x) = (W.p t).E
      (fun q => log (W.ratio t h (q+x) 0) - log (W.ratio t h q x)) := by
    rw [D_eq,D_eq,D_eq,← E_add,← E_sub]
    refine (W.p t).E_congr fun q _ => ?_
    rw [W.log_ratio_eq ht,W.log_ratio_eq ht,add_zero]
    unfold diff
    rw [show q+(h+x) = q+x+h by abel]
    ring
  rw [defect,he]
  refine ((W.p t).abs_E_le _).trans ((W.p t).E_mono fun q _ => ?_)
  rw [abs_sub_comm]
  exact abs_sub _ _

private theorem hold_control {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) : f 0 ≤ 4 * W.step.E f := by
  have he : W.step 0 * f 0 ≤ W.step.E f :=
    single_le_sum (f := fun x => W.step x * f x)
      (fun x _ => mul_nonneg (W.step.nn _) (hf _)) (mem_univ _)
  linarith [mul_le_mul_of_nonneg_right W.stay (hf 0)]

private theorem zero_cost {t : ℕ} (ht : 1 ≤ t) (h : G) :
    η.E (fun x => (W.p t).E (fun q => |log (W.ratio t h (q+x) 0)|)) ≤
      8 * (W.p t).E (fun q => W.step.E (fun x => |log (W.ratio t h q x)|)) := by
  let f (q : G) := |log (W.ratio t h q 0)|
  rw [E_comm,← E_conv _ _ f,conv_comm]
  have hl := (η.conv (W.p t)).E_dom (W.p t) (W.p_control ht) (f := f) (fun q => abs_nonneg _)
  have hr : (W.p t).E f ≤
      4 * (W.p t).E (fun q => W.step.E (fun x => |log (W.ratio t h q x)|)) := by
    rw [← E_mul_left]
    refine (W.p t).E_mono fun q _ => ?_
    exact W.hold_control (f := fun x => |log (W.ratio t h q x)|) fun _ => abs_nonneg _
  exact hl.trans ((mul_le_mul_of_nonneg_left hr zero_le_two).trans_eq (by ring))

theorem defect_bound {t : ℕ} (ht : 1 ≤ t) (h : G) :
    η.E (W.defect t h) ≤
      16 * (2 * √(W.D t h - W.D (t+1) h) + (W.D t h - W.D (t+1) h)) := by
  let f (q x : G) := |log (W.ratio t h q x)|
  have hl : η.E (fun x => (W.p t).E (fun q => f q x)) ≤
      8 * (W.p t).E (fun q => W.step.E (f q)) := by
    rw [E_comm,← E_mul_left]
    exact (W.p t).E_mono fun q _ => η.E_dom W.step W.dom (fun _ => abs_nonneg _)
  have hd := η.E_mono (f := W.defect t h) (g := fun x => (W.p t).E
    (fun q => |log (W.ratio t h q x)| + |log (W.ratio t h (q+x) 0)|))
    (fun x _ => W.log_split ht h x)
  simp only [E_add] at hd
  dsimp only [f] at hl
  linarith [W.zero_cost ht h,W.E_log_abs ht h]

end LogRank.Heat.Kernel
end

-- LogRank.Heat.Average
noncomputable section
namespace LogRank.Heat
open Entropy Entropy.Law Finset Real
open scoped Classical

namespace Grid
variable (T : Grid)

def err (d : ℝ) : ℝ :=
  16 * (2 * √(d / (T.L * (T.A:ℝ))) + d / (T.L * (T.A:ℝ)))

theorem err_nn {d : ℝ} (hd : 0 ≤ d) : 0 ≤ T.err d := by unfold err; positivity

theorem err_mono : Monotone T.err := by
  intro a b h
  unfold err
  gcongr

theorem E_err_le {Ω : Type} [Fintype Ω] (μ : Law Ω) {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) :
    μ.E (fun x => T.err (f x)) ≤ T.err (μ.E f) := by
  have hs := μ.E_sqrt_le (f := fun x => f x / (T.L * (T.A:ℝ)))
    (fun x => div_nonneg (hf x) T.size_pos.le)
  have he : μ.E (fun x => f x / (T.L * (T.A:ℝ))) = μ.E f / (T.L * (T.A:ℝ)) := by
    simp only [div_eq_mul_inv,E_mul_right]
  unfold err
  rw [E_mul_left,E_add,E_mul_left,he]
  rw [he] at hs
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left hs zero_le_two) _) (by norm_num)

end Grid

namespace Kernel
variable {G : Type} [Fintype G] [AddCommGroup G] {η : Law G} (W : Kernel η) (T : Grid)

theorem additivity (h : G) :
    T.law.E (fun u => η.E (W.defect (T.time u) h)) ≤ T.err (W.D 1 h) := by
  let f (u : T.Index) := W.D (T.time u) h - W.D (T.time u+1) h
  have hd := T.drop (fun n => W.D n h) (fun _ ht => W.D_nonneg ht h)
    (fun _ ht => sub_nonneg.mp (W.drop_nn ht h))
  have hs := T.law.E_sqrt_le (f := f) (fun u => W.drop_nn (T.time_pos u) h)
  refine (T.law.E_mono (g := fun u => 16 * (2 * √(f u) + f u))
    (fun u _ => W.defect_bound (T.time_pos u) h)).trans ?_
  rw [E_mul_left,E_add,E_mul_left,Grid.err]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hs.trans (sqrt_le_sqrt hd)) zero_le_two) hd) (by norm_num)

theorem telescoping (h : G) {m r : ℕ} (hm : 1 ≤ m) (hr : m ≤ 2^r) :
    T.law.E (fun u => W.D (T.time u) h - W.D (m*T.time u) h) ≤
      (r:ℝ) / T.L * W.D 1 h :=
  T.dilate (fun n => W.D n h) (fun _ ht => W.D_nonneg ht h)
    (fun _ _ ht hu => W.D_anti ht hu h) hm hr

theorem telescoping_clog (h : G) {m : ℕ} (hm : 1 ≤ m) :
    T.law.E (fun u => W.D (T.time u) h - W.D (m*T.time u) h) ≤
      (Nat.clog 2 m:ℝ) / T.L * W.D 1 h :=
  W.telescoping T h hm (Nat.le_pow_clog (by decide) m)

end Kernel
end LogRank.Heat
end

-- LogRank.Heat.Words
noncomputable section
namespace LogRank.Heat
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G] {η : Law G}
  {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
  (p : ∀ i, Law (X i)) (z : ∀ i, X i → G)

def budget (M : ℝ) := ∑ i, (log (2*M) + (p i).H)

omit [DecidableEq I] in
theorem budget_eq (M : ℝ) :
    budget p M = (Fintype.card I:ℝ) * log (2*M) + ∑ i, (p i).H := by
  simp [budget,sum_add_distrib]

omit [DecidableEq I] in
theorem budget_le (M : ℝ) (S : ∀ i, Finset (X i))
    (hs : ∀ i x, 0 < p i x → x ∈ S i) :
    budget p M ≤ Fintype.card I * log (2*M) + ∑ i, log ((S i).card : ℝ) := by
  rw [budget_eq]
  exact add_le_add_right (sum_le_sum fun i _ => (p i).H_le_log_card (S i) (hs i)) _

namespace Kernel
variable (W : Kernel η)

private lemma letter {a M b : ℝ} (ha : 0 < a) (hM : 0 < M) (h : a ≤ M*b) :
    log (2 / b) ≤ log (2*M) - log a := by
  have hb := pos_of_mul_pos_right (ha.trans_le h) hM.le
  rw [← log_div (by positivity) ha.ne']
  apply log_le_log (by positivity)
  rw [div_le_div_iff₀ hb ha]
  linarith

omit [Fintype I] [DecidableEq I] in
theorem word_projected (S : Finset I) (x : ∀ i, X i) (hx : ∀ i ∈ S, 0 < p i (x i))
    {M : ℝ} (hM : 0 < M) (hd : ∀ i a, p i a ≤ M * η (z i a)) :
    W.D 1 (∑ i ∈ S, z i (x i)) ≤ ∑ i ∈ S, (log (2*M) - log (p i (x i))) := by
  have hp (i) (hi : i ∈ S) :=
    pos_of_mul_pos_right ((hx i hi).trans_le (hd i (x i))) hM.le
  exact (W.word S (fun i => z i (x i)) hp).trans
    (sum_le_sum fun i hi => letter (hx i hi) hM (hd i _))

theorem word_reference (S : Finset I) {M : ℝ}
    (hM : 1 ≤ M) (hd : ∀ i a, p i a ≤ M * η (z i a)) :
    (tensor p).E (fun x => W.D 1 (∑ i ∈ S, z i (x i))) ≤ budget p M := by
  have h := (tensor p).E_mono
    (f := fun x => W.D 1 (∑ i ∈ S, z i (x i)))
    (g := fun x => ∑ i ∈ S, (log (2*M) - log (p i (x i))))
    (fun x hx => W.word_projected p z S x (fun i _ => tensor_pos p hx i)
      (zero_lt_one.trans_le hM) hd)
  rw [E_sum_finset] at h
  refine h.trans ?_
  calc
    _ = ∑ i ∈ S, (log (2*M) + (p i).H) := by
      refine sum_congr rfl fun i _ => ?_
      rw [E_tensor_coord p i (fun a => log (2*M) - log (p i a)),E_sub,E_const,E_log,sub_neg_eq_add]
    _ ≤ budget p M := sum_le_univ_sum_of_nonneg fun i =>
      (add_nonneg (log_nonneg (by linarith)) (p i).H_nonneg)

theorem word_actual (μ : Law (∀ i, X i)) {C M : ℝ} (hC : 0 < C) (hM : 0 < M)
    (hμ : ∀ x, μ x ≤ C * tensor p x) (hd : ∀ i a, p i a ≤ M * η (z i a)) :
    μ.E (fun x => W.D 1 (∑ i, z i (x i))) ≤
      Fintype.card I * log (2*M) + μ.H + log C := by
  have h : μ.E (fun x => W.D 1 (∑ i, z i (x i))) ≤
      μ.E (fun x => Fintype.card I * log (2*M) - log (tensor p x)) := by
    refine μ.E_mono fun x hx => ?_
    have ht := pos_of_mul_pos_right (hx.trans_le (hμ x)) hC.le
    refine (W.word_projected p z univ x (fun i _ => tensor_pos p ht i) hM hd).trans_eq ?_
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,tensor_apply,
      log_prod (fun i _ => (tensor_pos p ht i).ne')]
  have hu := KL_le_log hC hμ
  rw [KL,E_sub,E_log] at hu
  rw [E_sub,E_const] at h
  linarith

theorem word_bound (μ : Law (∀ i, X i)) {C M : ℝ} (hC : 0 < C) (hM : 0 < M)
    (hμ : ∀ x, μ x ≤ C * tensor p x) (hd : ∀ i a, p i a ≤ M * η (z i a))
    (S : ∀ i, Finset (X i)) (hs : ∀ i x, 0 < p i x → x ∈ S i) :
    μ.E (fun x => W.D 1 (∑ i, z i (x i))) ≤
      Fintype.card I * log (2*M) + (∑ i, log ((S i).card:ℝ)) + log C := by
  have hsupport : ∀ x, 0 < μ x → x ∈ Fintype.piFinset S := by
    intro x hx
    have ht := pos_of_mul_pos_right (hx.trans_le (hμ x)) hC.le
    exact Fintype.mem_piFinset.mpr fun i => hs i _ (tensor_pos p ht i)
  have hpos (i) : 0 < (S i).card := by
    obtain ⟨x,hx⟩ := (p i).exists_pos
    exact card_pos.mpr ⟨_,hs _ _ hx⟩
  have h := μ.H_le_log_card _ hsupport
  rw [Fintype.card_piFinset,Nat.cast_prod,log_prod
    (fun i _ => Nat.cast_ne_zero.mpr (hpos i).ne')] at h
  exact (W.word_actual p z μ hC hM hμ hd).trans
    (add_le_add_left (add_le_add_right h _) _)

end Kernel
end LogRank.Heat
end

-- LogRank.Heat.WordsAverage
noncomputable section
namespace LogRank.Heat.Kernel
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [Fintype G] [AddCommGroup G] {η : Law G} (W : Kernel η) (T : Grid)
  {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
  (p : ∀ i, Law (X i)) (z : ∀ i, X i → G)

def deviation (t : ℕ) (S : Finset I) (a : I → G) : ℝ :=
  |(∑ i ∈ S, W.D t (a i)) - W.D t (∑ i ∈ S, a i)|

omit [Fintype I] in
theorem deviation_insert (t : ℕ) (S : Finset I) {i : I} (hi : i ∉ S) (a : I → G) :
    W.deviation t (insert i S) a ≤ W.deviation t S a +
      W.defect t (∑ j ∈ S, a j) (a i) := by
  rw [deviation,deviation,defect,sum_insert hi,sum_insert hi,add_comm (a i)]
  refine le_trans (le_of_eq ?_) (abs_add_le _ _)
  congr 1
  ring

omit [Fintype I] [DecidableEq I] [AddCommGroup G] in
theorem projected_dom {M : ℝ} (hd : ∀ i q, (p i).push (z i) q ≤ M * η q) :
    ∀ i a, p i a ≤ M * η (z i a) :=
  fun i a => ((p i).le_push _ a).trans (hd i _)

theorem insert_cost (S : Finset I) {i : I} (hi : i ∉ S) {M : ℝ} (hM : 1 ≤ M)
    (hd : ∀ i q, (p i).push (z i) q ≤ M * η q) :
    T.law.E (fun u => (tensor p).E (fun x =>
      W.defect (T.time u) (∑ j ∈ S, z j (x j)) (z i (x i)))) ≤ M * T.err (budget p M) := by
  let h (x : ∀ i, X i) := ∑ j ∈ S, z j (x j)
  have he (u : T.Index) : (tensor p).E (fun x =>
      W.defect (T.time u) (h x) (z i (x i))) ≤
      M * (tensor p).E (fun x => η.E (W.defect (T.time u) (h x))) := by
    rw [E_tensor_update p i,← E_mul_left]
    refine (tensor p).E_mono fun x _ => ?_
    have hc (a : X i) : h (Function.update x i a) = h x := by
      refine sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))]
    simp only [hc,Function.update_self]
    rw [← E_push (p i) (z i) (W.defect _ _)]
    exact E_dom _ η (hd i) (fun _ => abs_nonneg _)
  have hl := T.law.E_mono
    (f := fun u => (tensor p).E (fun x => W.defect (T.time u) (h x) (z i (x i))))
    (g := fun u => M * (tensor p).E (fun x => η.E (W.defect (T.time u) (h x))))
    (fun u _ => he u)
  refine hl.trans ?_
  rw [E_mul_left,E_comm]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hM)
  refine ((tensor p).E_mono (g := fun x => T.err (W.D 1 (h x)))
    (fun x _ => W.additivity T (h x))).trans ?_
  refine (T.E_err_le _ (f := fun x => W.D 1 (h x)) (fun _ => W.D_nonneg le_rfl _)).trans ?_
  exact T.err_mono (W.word_reference p z S hM (projected_dom p z hd))

theorem reference_additivity (S : Finset I) {M : ℝ} (hM : 1 ≤ M)
    (hd : ∀ i q, (p i).push (z i) q ≤ M * η q) :
    T.law.E (fun u => (tensor p).E (fun x =>
      W.deviation (T.time u) S (fun i => z i (x i)))) ≤ S.card * (M * T.err (budget p M)) := by
  induction S using Finset.induction_on with
  | empty => simp [deviation]
  | @insert i S hi ih =>
    have h := T.law.E_mono
      (f := fun u => (tensor p).E (fun x =>
        W.deviation (T.time u) (insert i S) (fun i => z i (x i))))
      (g := fun u => (tensor p).E (fun x =>
        W.deviation (T.time u) S (fun i => z i (x i)) +
        W.defect (T.time u) (∑ j ∈ S, z j (x j)) (z i (x i))))
      (fun u _ => (tensor p).E_mono fun x _ =>
        W.deviation_insert _ S hi (fun i => z i (x i)))
    simp only [E_add] at h
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact h.trans (add_le_add ih (W.insert_cost T p z S hi hM hd))

theorem actual_additivity (μ : Law (∀ i, X i)) {C M : ℝ} (hC : 0 ≤ C) (hM : 1 ≤ M)
    (hμ : ∀ x, μ x ≤ C * tensor p x) (hd : ∀ i q, (p i).push (z i) q ≤ M * η q) :
    T.law.E (fun u => μ.E (fun x =>
      W.deviation (T.time u) univ (fun i => z i (x i)))) ≤
      C * (Fintype.card I * (M * T.err (budget p M))) := by
  have h := W.reference_additivity T p z univ hM hd
  rw [card_univ] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hC)
  rw [← E_mul_left]
  exact T.law.E_mono fun _ _ => μ.E_dom _ hμ (fun _ => abs_nonneg _)

end LogRank.Heat.Kernel
end

-- LogRank.Heat.Information
noncomputable section
namespace LogRank.Heat
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {Ω B A : Type} [Fintype Ω] [Fintype A] (μ : Law Ω) (F : Ω → B)

def info (K : Ω → Law A) : ℝ :=
  μ.E (fun x => (K x).KL ((posterior μ F x).bind K))

theorem info_nn (K : Ω → Law A) : 0 ≤ info μ F K :=
  μ.le_E_of_forall_le fun _ hx => KL_nonneg (ac_bind _ K (posterior_self μ F hx))

theorem info_chain (K : Ω → Law A) (r : Law A) :
    μ.E (fun x => (K x).KL r) = info μ F K +
      μ.E (fun x => ((posterior μ F x).bind K).KL r) := by
  rw [← E_posterior μ F (fun x => (K x).KL r)]
  simp_rw [KL_chain _ K r]
  rw [E_add,info]
  congr 1
  exact E_fiber μ F (fun x y => (K y).KL ((posterior μ F x).bind K))
    (fun x y _ _ he => by rw [posterior_eq μ F he])

theorem info_le (K : Ω → Law A) (r : Law A) (h : ∀ x, 0 < μ x → (K x).AC r) :
    info μ F K ≤ μ.E (fun x => (K x).KL r) := by
  rw [info_chain]
  refine le_add_of_nonneg_right (μ.le_E_of_forall_le fun x hx => KL_nonneg ?_)
  intro y hy
  obtain ⟨t,ht,hy⟩ := (bind_pos_iff _ K y).mp hy
  exact h t ((posterior_pos_iff μ F hx _).mp ht).1 y hy

variable {G I : Type} [Fintype G] [AddCommGroup G] [Fintype I] [DecidableEq I]
  (Z : Ω → I → G)

def noiseInfo (w : Law G) : ℝ := info μ F (fun x => w.noisy (Z x))

def fixesSum : Prop :=
  ∀ x y, 0 < μ x → 0 < μ y → F x = F y → ∑ i, Z x i = ∑ i, Z y i

theorem posterior_sum (h : fixesSum μ F Z) (w : Law G) {x : Ω} (hx : 0 < μ x) :
    ((posterior μ F x).bind (fun y => w.noisy (Z y))).push (fun a => ∑ i, a i) =
      (w.walk (Fintype.card I)).shift (∑ i, Z x i) := by
  apply ext_E
  intro f
  rw [E_push,E_bind]
  refine (posterior μ F x).E_congr (g := fun _ =>
    ((w.walk (Fintype.card I)).shift (∑ i, Z x i)).E f) ?_ |>.trans (E_const _ _)
  intro y hy
  obtain ⟨hy,he⟩ := (posterior_pos_iff μ F hx y).mp hy
  rw [← E_push _ (fun a : I → G => ∑ i, a i) f,push_noisy_sum,h _ _ hy hx he]

namespace Kernel
variable {η : Law G} (W : Kernel η)

theorem residual {t : ℕ} (ht : 1 ≤ t) (h : fixesSum μ F Z) {x : Ω} (hx : 0 < μ x) :
    W.D (Fintype.card I * t) (∑ i, Z x i) ≤
      ((posterior μ F x).bind (fun y => (W.p t).noisy (Z y))).KL ((W.p t).samples I) := by
  have ha : ((posterior μ F x).bind (fun y => (W.p t).noisy (Z y))).AC ((W.p t).samples I) :=
    fun _ _ => prod_pos fun _ _ => W.p_pos ht _
  have hk := KL_push_le ha (fun a => ∑ i, a i)
  rw [posterior_sum μ F Z h _ hx,push_samples_sum,p,walk_walk] at hk
  rw [W.D_eq_KL]
  exact hk

theorem noiseInfo_le {t : ℕ} (ht : 1 ≤ t) (h : fixesSum μ F Z) :
    noiseInfo μ F Z (W.p t) ≤
      μ.E (fun x => (∑ i, W.D t (Z x i)) - W.D (Fintype.card I * t) (∑ i, Z x i)) := by
  have he := info_chain μ F (fun x => (W.p t).noisy (Z x)) ((W.p t).samples I)
  simp_rw [W.KL_noisy ht] at he
  rw [E_sub,noiseInfo,le_sub_iff_add_le,he]
  exact add_le_add_right (μ.E_mono fun _ hx => W.residual μ F Z ht h hx) _

theorem noiseInfo_average (T : Grid) [Nonempty I] (h : fixesSum μ F Z) :
    T.law.E (fun u => noiseInfo μ F Z (W.p (T.time u))) ≤
      T.law.E (fun u => μ.E (fun x => W.deviation (T.time u) univ (Z x))) +
      (Nat.clog 2 (Fintype.card I):ℝ) / T.L * μ.E (fun x => W.D 1 (∑ i, Z x i)) := by
  let s (x : Ω) := ∑ i, Z x i
  let m := Fintype.card I
  have hl (u : T.Index) :
      noiseInfo μ F Z (W.p (T.time u)) ≤
        μ.E (fun x => W.deviation (T.time u) univ (Z x)) +
        μ.E (fun x => W.D (T.time u) (s x) - W.D (m*T.time u) (s x)) := by
    rw [← E_add]
    refine (W.noiseInfo_le μ F Z (T.time_pos u) h).trans (μ.E_mono fun x _ => ?_)
    have hh := le_abs_self ((∑ i, W.D (T.time u) (Z x i)) - W.D (T.time u) (s x))
    unfold deviation
    dsimp only [s,m] at *
    linarith
  have he := T.law.E_mono
    (f := fun u => noiseInfo μ F Z (W.p (T.time u)))
    (g := fun u => μ.E (fun x => W.deviation (T.time u) univ (Z x)) +
      μ.E (fun x => W.D (T.time u) (s x) - W.D (m*T.time u) (s x)))
    (fun u _ => hl u)
  rw [E_add] at he
  refine he.trans (add_le_add_right ?_ _)
  rw [E_comm,← E_mul_left]
  exact μ.E_mono fun x _ => W.telescoping_clog T _ Fintype.card_pos

end Kernel
end LogRank.Heat
end

-- LogRank.Heat.Scales
noncomputable section
namespace LogRank.Heat
open Entropy Entropy.Law Real Finset
open scoped Classical

structure Grid.Good (T : Grid) (K : ℝ) : Prop where
  one : 1 ≤ K
  large : 30 ≤ log K
  start : K ^ (1/5:ℝ) ≤ 2 * T.A
  stop : (2:ℝ)^T.L * T.A ≤ K ^ (2/5:ℝ)
  scales : log K ≤ 6 * T.L * log 2

lemma good_grid {K : ℝ} (hK : 1 ≤ K) (hl : 30 ≤ log K) : ∃ T : Grid, T.Good K := by
  obtain ⟨L,h₁,h₂⟩ := exists_nat_pow_near
    (one_le_rpow hK (by norm_num : (0:ℝ) ≤ 1/5)) (by norm_num : (1:ℝ) < 2)
  have hp := zero_lt_one.trans_le hK
  have hh := log_lt_log (rpow_pos_of_pos hp (1/5)) h₂
  rw [log_rpow hp,log_pow,Nat.cast_succ] at hh
  have hs : log K ≤ 6 * L * log 2 := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hL : 0 < L := by
    by_contra! h
    rw [show L = 0 by omega,Nat.cast_zero] at hs
    linarith
  refine ⟨⟨2^L,L,by positivity,hL⟩,hK,hl,?_,?_,hs⟩
  · simp only [Nat.cast_pow,Nat.cast_ofNat]
    rw [pow_succ'] at h₂
    exact h₂.le
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  rw [show (2/5:ℝ) = 1/5 + 1/5 by norm_num,rpow_add hp]
  exact mul_self_le_mul_self (by positivity) h₁

namespace Grid.Good
variable {T : Grid} {K : ℝ} (h : T.Good K)

include h

theorem time_upper (u : T.Index) : (T.time u:ℝ) ≤ K ^ (2/5:ℝ) := by
  refine le_trans ?_ h.stop
  exact_mod_cast (T.time_lt u).le

theorem time_lower (u : T.Index) : K ^ (1/5:ℝ) / 2 ≤ (T.time u:ℝ) := by
  rw [div_le_iff₀' (by norm_num : (0:ℝ) < 2)]
  exact h.start.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (T.time_ge u)) zero_le_two)

theorem scales_lower : log K ≤ 6 * T.L := by
  have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  exact h.scales.trans (mul_le_of_le_one_right (by positivity) (by linarith))

theorem cost {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m:ℝ) / T.L ≤ 6 * log (2 * (m:ℝ)) / log K := by
  have he : 2 ^ Nat.clog 2 m ≤ 2 * m := by
    by_cases hp : 1 < m
    · have hd := Nat.pow_pred_clog_lt_self 2 hp
      rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos (b := 2) (by decide) hp),pow_succ']
      omega
    rw [show m = 1 by omega]
    simp
  have hb := log_le_log (by positivity : (0:ℝ) < 2^Nat.clog 2 m)
    (show (2:ℝ)^Nat.clog 2 m ≤ 2 * m by exact_mod_cast he)
  rw [log_pow] at hb
  have hL : (0:ℝ) < T.L := Nat.cast_pos.mpr T.hL
  have hl : 0 < log K := lt_of_lt_of_le (by norm_num) h.large
  rw [div_le_div_iff₀ hL hl]
  linarith [mul_le_mul_of_nonneg_left h.scales (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 m)),
    mul_le_mul_of_nonneg_right hb hL.le]

theorem density {d b : ℝ} (hb : 0 ≤ b) (hd : d ≤ b * log K) :
    d / (T.L * (T.A:ℝ)) ≤ 12 * b / K ^ (1/5:ℝ) := by
  have hp := zero_lt_one.trans_le h.one
  rw [div_le_div_iff₀ T.size_pos (by positivity)]
  calc
    _ ≤ b * log K * (2 * T.A) := by
      refine (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ K ^ (1/5:ℝ))).trans ?_
      exact mul_le_mul_of_nonneg_left h.start (mul_nonneg hb (log_nonneg h.one))
    _ ≤ b * (6 * T.L) * (2 * T.A) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.scales_lower hb) (by positivity)
    _ = _ := by ring

theorem err_le {d b : ℝ} (hb : 0 ≤ b) (hd : d ≤ b * log K) :
    T.err d ≤ 16 * (2 * √(12 * b / K ^ (1/5:ℝ)) + 12 * b / K ^ (1/5:ℝ)) := by
  have he := h.density hb hd
  unfold Grid.err
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (sqrt_le_sqrt he) zero_le_two) he) (by norm_num)

theorem err_small {d b : ℝ} (hb : 0 ≤ b) (hd : d ≤ b * log K)
    (hs : 12 * b ≤ K ^ (1/5:ℝ)) : T.err d ≤ 192 * √b / K ^ (1/10:ℝ) := by
  have hp := zero_lt_one.trans_le h.one
  let v := 12 * b / K ^ (1/5:ℝ)
  have hv : 0 ≤ v := by unfold v; positivity
  have hv' : v ≤ 1 := (div_le_one (by positivity)).mpr hs
  have hle := le_sqrt_of_sq_le (show v^2 ≤ v by nlinarith)
  calc
    _ ≤ 16 * (2 * √v + v) := h.err_le hb hd
    _ ≤ 48 * √v := by linarith
    _ ≤ _ := by
      unfold v
      rw [sqrt_div (by positivity),sqrt_mul (by norm_num),sqrt_eq_rpow (K ^ (1/5:ℝ)),
        ← rpow_mul hp.le,show (1/5:ℝ)*(1/2) = 1/10 by norm_num,← mul_div_assoc]
      have hl : √(12:ℝ) ≤ 4 := by rw [sqrt_le_left (by norm_num)]; norm_num
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [mul_le_mul_of_nonneg_right hl (sqrt_nonneg b)]

end Grid.Good
end LogRank.Heat
end

-- LogRank.Heat.FineGrid
noncomputable section
namespace LogRank.Heat
open Entropy Entropy.Law Finset Real
open scoped Classical

namespace Grid
variable (T : Grid)

private lemma range_shift (f : ℕ → ℝ) (A r : ℕ) :
    ∑ i ∈ range A, (f i - f (r+i)) = ∑ i ∈ range r, (f i - f (A+i)) := by
  have he := (sum_range_add f A r).symm.trans
    ((congrArg (fun k => ∑ i ∈ range k, f i) (Nat.add_comm A r)).trans (sum_range_add f r A))
  rw [sum_sub_distrib,sum_sub_distrib]
  linarith

theorem fine (d : ℕ → ℝ) (hn : ∀ t, 1 ≤ t → 0 ≤ d t)
    (ha : ∀ t u, 1 ≤ t → t ≤ u → d u ≤ d t) {n : ℕ} (hp : 1 ≤ n) (hb : n ≤ T.A) :
    T.law.E (fun u => d (n*T.time u) - d ((n+1)*T.time u)) ≤
      3 / ((n:ℝ)*T.L) * d 1 := by
  let r := (2*T.A+n-1)/n
  have hr : 2*T.A ≤ n*r := by
    unfold r
    have h := Nat.div_add_mod (2*T.A+n-1) n
    have h' := Nat.mod_lt (2*T.A+n-1) hp
    omega
  have hr' : n*r ≤ 3*T.A := (Nat.mul_div_le _ _).trans (by omega)
  let t (j i : ℕ) := 2^j * (T.A+i)
  let f (j i : ℕ) := d (n*t j i)
  have ht (j i) : 1 ≤ t j i := by
    have := T.hA
    exact Nat.mul_pos (by positivity) (by omega)
  have hrow (j : ℕ) :
      ∑ i : Fin T.A, (d (n*t j i.val) - d ((n+1)*t j i.val)) ≤
        ∑ i ∈ range r, (f j i - f (j+1) i) := by
    calc
      _ ≤ ∑ i ∈ range T.A, (f j i - f j (r+i)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine sum_le_sum fun i _ => sub_le_sub_left ?_ _
        refine ha _ _ (Nat.mul_pos (by omega) (ht j i.val)) ?_
        dsimp only [t]
        rw [mul_left_comm (n+1),mul_left_comm n]
        apply Nat.mul_le_mul_left
        have hi := i.isLt
        nlinarith
      _ = _ := range_shift (f j) _ _
      _ ≤ _ := by
        refine sum_le_sum fun i _ => sub_le_sub_left ?_ _
        refine ha _ _ (Nat.mul_pos hp (ht _ _)) (Nat.mul_le_mul_left n ?_)
        dsimp only [t]
        rw [pow_succ,mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
  rw [law_E,div_le_iff₀ T.size_pos,Fintype.sum_prod_type]
  calc
    _ ≤ ∑ j : Fin T.L, ∑ i ∈ range r, (f j.val i - f (j.val+1) i) :=
      sum_le_sum fun j _ => hrow j.val
    _ ≤ ∑ _ ∈ range r, d 1 := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [Fin.sum_univ_eq_sum_range (fun j => f j i - f (j+1) i),sum_range_sub' (fun j => f j i)]
      exact (sub_le_self _ (hn _ (Nat.mul_pos hp (ht _ _)))).trans
        (ha _ _ le_rfl (Nat.mul_pos hp (ht _ _)))
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hp
      have hL : (0:ℝ) < T.L := Nat.cast_pos.mpr T.hL
      have hrr : (n:ℝ) * r ≤ 3 * T.A := by exact_mod_cast hr'
      field_simp
      linarith [mul_le_mul_of_nonneg_right hrr (hn 1 le_rfl)]

end Grid

namespace Kernel
variable {G : Type} [Fintype G] [AddCommGroup G] {η : Law G} (W : Kernel η) (T : Grid)

theorem additivity_mul (h : G) {n : ℕ} (hn : 1 ≤ n) :
    T.law.E (fun u => η.E (W.defect (n*T.time u) h)) ≤ T.err (W.D 1 h) := by
  let d (t : ℕ) := W.D (n*t) h
  let f (u : T.Index) := W.D (n*T.time u) h - W.D (n*T.time u+1) h
  have hf (u) : 0 ≤ f u := W.drop_nn (Nat.mul_pos hn (T.time_pos u)) _
  have hd : T.law.E f ≤ W.D 1 h / (T.L * (T.A:ℝ)) := by
    have hp (t u) (ht : 1 ≤ t) (h : t ≤ u) : d u ≤ d t :=
      W.D_anti (Nat.mul_pos hn ht) (Nat.mul_le_mul_left n h) _
    have hdrop := T.drop d (fun _ ht => W.D_nonneg (Nat.mul_pos hn ht) _)
      (fun _ ht => hp _ _ ht (Nat.le_succ _))
    refine le_trans ?_ (hdrop.trans (div_le_div_of_nonneg_right
      (W.D_anti le_rfl (by rw [mul_one]; exact hn) h) T.size_pos.le))
    refine T.law.E_mono fun u _ => sub_le_sub_left ?_ _
    exact W.D_anti (by omega) (by rw [Nat.mul_succ]; omega) _
  have hs := T.law.E_sqrt_le hf
  refine (T.law.E_mono (g := fun u => 16 * (2 * √(f u) + f u))
    (fun u _ => W.defect_bound (Nat.mul_pos hn (T.time_pos u)) h)).trans ?_
  rw [E_mul_left,E_add,E_mul_left,Grid.err]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hs.trans (sqrt_le_sqrt hd)) zero_le_two) hd) (by norm_num)

theorem telescoping_fine (h : G) {n : ℕ} (hn : 1 ≤ n) (hb : n ≤ T.A) :
    T.law.E (fun u => W.D (n*T.time u) h - W.D ((n+1)*T.time u) h) ≤
      3 / ((n:ℝ)*T.L) * W.D 1 h :=
  T.fine (fun t => W.D t h) (fun _ ht => W.D_nonneg ht h)
    (fun _ _ ht hu => W.D_anti ht hu h) hn hb

end Kernel
end LogRank.Heat
end

-- LogRank.Heat.Asymmetric
noncomputable section
namespace LogRank
open Finset Real
open scoped Classical

namespace Entropy.Law
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  (p : Law A) (q : Law B)

def pair : Law (A × B) := p.joint (fun _ => q)

theorem pair_apply (x : A × B) : p.pair q x = p x.1 * q x.2 := rfl

theorem E_pair (f : A × B → ℝ) : (p.pair q).E f = p.E (fun x => q.E (fun y => f (x,y))) :=
  p.E_joint _ _

@[simp] theorem pair_fst : (p.pair q).push Prod.fst = p := by
  apply ext_E
  intro f
  simp [E_push,E_pair]

@[simp] theorem pair_snd : (p.pair q).push Prod.snd = q := by
  apply ext_E
  intro f
  simp [E_push,E_pair]

theorem bind_push (K : A → Law B) (f : B → C) :
    (p.bind K).push f = p.bind (fun x => (K x).push f) := by
  apply ext_E
  intro g
  simp only [E_push,E_bind]

theorem KL_pair {u : Law A} {v : Law B} (hp : p.AC u) (hq : q.AC v) :
    (p.pair q).KL (u.pair v) = p.KL u + q.KL v := by
  rw [KL,E_pair]
  have h (x y) (hx : 0 < p x) (hy : 0 < q y) :
      log (p.pair q (x,y)) - log (u.pair v (x,y)) =
        log (p x) - log (u x) + (log (q y) - log (v y)) := by
    rw [pair_apply,pair_apply,log_mul hx.ne' hy.ne',log_mul (hp _ hx).ne' (hq _ hy).ne']
    ring
  refine (p.E_congr (g := fun x => q.E (fun y =>
    log (p x) - log (u x) + (log (q y) - log (v y))))
    (fun x hx => q.E_congr fun y hy => h _ _ hx hy)).trans ?_
  simp only [E_add,E_sub,E_const,KL]

variable {G : Type} [Fintype G] [AddCommGroup G]

theorem shift_pair_sum (u v : Law G) (a b : G) :
    ((u.shift a).pair (v.shift b)).push (fun x => x.1+x.2) = (u.conv v).shift (a+b) := by
  apply ext_E
  intro f
  rw [E_push,E_pair,E_shift,E_shift,E_conv]
  refine u.E_congr fun x _ => ?_
  rw [E_shift]
  exact v.E_congr fun y _ => congrArg f (by dsimp only; abel)

theorem pair_sum (u v : Law G) :
    (u.pair v).push (fun x => x.1+x.2) = u.conv v := by
  apply ext_E
  intro f
  rw [E_push,E_pair,E_conv]

end Entropy.Law

namespace Heat
open Entropy Entropy.Law
variable {Ω B : Type} [Fintype Ω] (μ : Law Ω) (F : Ω → B)

theorem info_push {A C : Type} [Fintype A] [Fintype C] (K : Ω → Law A) (f : A → C) :
    info μ F (fun x => (K x).push f) ≤ info μ F K := by
  refine μ.E_mono fun x hx => ?_
  rw [← bind_push]
  exact KL_push_le (ac_bind _ K (posterior_self μ F hx)) _

namespace Kernel
variable {G : Type} [Fintype G] [AddCommGroup G] {η : Law G} (W : Kernel η)
    (A B' : Ω → G)

theorem asymmetric {t u : ℕ} (ht : 1 ≤ t) (hu : 1 ≤ u)
    (h : ∀ x y, 0 < μ x → 0 < μ y → F x = F y → A x + B' x = A y + B' y) :
    info μ F (fun x => (W.p t).shift (A x)) ≤
      μ.E (fun x => W.D t (A x) + W.D u (B' x) - W.D (t+u) (A x + B' x)) := by
  let L := fun x => ((W.p t).shift (A x)).pair ((W.p u).shift (B' x))
  let r := (W.p t).pair (W.p u)
  have hk : info μ F (fun x => (W.p t).shift (A x)) ≤ info μ F L := by
    simpa only [L,pair_fst] using info_push μ F L Prod.fst
  have hr (x) (hx : 0 < μ x) :
      W.D (t+u) (A x + B' x) ≤ ((posterior μ F x).bind L).KL r := by
    let s := fun y : G × G => y.1 + y.2
    have hl : ((posterior μ F x).bind L).push s =
        (W.p (t+u)).shift (A x + B' x) := by
      rw [bind_push,p_add]
      apply LogRank.Entropy.Law.ext; intro z
      rw [bind_apply]
      refine ((posterior μ F x).E_congr (g := fun _ =>
        (((W.p t).conv (W.p u)).shift (A x+B' x)) z) ?_).trans (E_const _ _)
      intro y hy
      obtain ⟨hy,hf⟩ := (posterior_pos_iff μ F hx y).mp hy
      rw [show (L y).push s = _ from shift_pair_sum _ _ _ _,h _ _ hy hx hf]
    have hp : ((posterior μ F x).bind L).AC r :=
      fun _ _ => mul_pos (W.p_pos ht _) (W.p_pos hu _)
    have hb := KL_push_le hp s
    rw [hl,show r.push s = (W.p t).conv (W.p u) from pair_sum _ _,← W.p_add,← W.D_eq_KL] at hb
    exact hb
  have hd (x) : (L x).KL r = W.D t (A x) + W.D u (B' x) := by
    rw [D_eq_KL,D_eq_KL]
    exact KL_pair _ _ (fun _ _ => W.p_pos ht _) (fun _ _ => W.p_pos hu _)
  rw [E_sub]
  apply hk.trans
  simp_rw [← hd]
  rw [info_chain,le_sub_iff_add_le]
  exact add_le_add_right (μ.E_mono hr) _

theorem asymmetric_average (T : Grid) {n : ℕ} (hn : 1 ≤ n) (hb : n ≤ T.A)
    (h : ∀ x y, 0 < μ x → 0 < μ y → F x = F y → A x + B' x = A y + B' y) :
    T.law.E (fun u => info μ F (fun x => (W.p (T.time u)).shift (A x))) ≤
      T.law.E (fun u => μ.E (fun x => W.defect (n*T.time u) (B' x) (A x))) +
      (Nat.clog 2 n:ℝ)/T.L * μ.E (fun x => W.D 1 (A x)) +
      3 / ((n:ℝ)*T.L) * μ.E (fun x => W.D 1 (A x+B' x)) := by
  let d (u : T.Index) (x) := W.defect (n*T.time u) (B' x) (A x)
  let e (u : T.Index) (x) := W.D (T.time u) (A x) - W.D (n*T.time u) (A x)
  let g (u : T.Index) (x) :=
    W.D (n*T.time u) (A x+B' x) - W.D ((n+1)*T.time u) (A x+B' x)
  have hu (u : T.Index) :
      info μ F (fun x => (W.p (T.time u)).shift (A x)) ≤
        μ.E (d u) + μ.E (e u) + μ.E (g u) := by
    rw [← E_add,← E_add]
    refine (W.asymmetric μ F A B' (T.time_pos u) (Nat.mul_pos hn (T.time_pos u)) h).trans ?_
    refine μ.E_mono fun x _ => ?_
    dsimp only [d,e,g,defect]
    rw [add_comm (B' x) (A x),Nat.succ_mul,add_comm (T.time u)]
    linarith [le_abs_self (W.D (n*T.time u) (A x) + W.D (n*T.time u) (B' x) -
      W.D (n*T.time u) (A x+B' x))]
  have hE : T.law.E (fun u => μ.E (e u)) ≤
      (Nat.clog 2 n:ℝ)/T.L * μ.E (fun x => W.D 1 (A x)) := by
    rw [E_comm,← E_mul_left]
    exact μ.E_mono fun _ _ => W.telescoping_clog T _ hn
  have hG : T.law.E (fun u => μ.E (g u)) ≤
      3 / ((n:ℝ)*T.L) * μ.E (fun x => W.D 1 (A x+B' x)) := by
    rw [E_comm,← E_mul_left]
    exact μ.E_mono fun _ _ => W.telescoping_fine T _ hn hb
  refine (T.law.E_mono (g := fun u => μ.E (d u) + μ.E (e u) + μ.E (g u))
    (fun u _ => hu u)).trans ?_
  rw [E_add,E_add]
  exact add_le_add (add_le_add le_rfl hE) hG

end Kernel
end Heat
end LogRank
end

-- LogRank.TangentArity.Circle
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]

lemma meanC_pair (p : Law Ω) (q : Law Γ) (f : Ω × Γ → ℂ) :
    meanC (p.pair q) f = meanC p (fun x => meanC q (fun y => f (x,y))) := by
  simp only [meanC,Fintype.sum_prod_type,pair_apply,mul_sum,Complex.ofReal_mul,mul_assoc]

lemma meanC_mul_left (p : Law Ω) (a : ℂ) (f : Ω → ℂ) :
    meanC p (fun x => a*f x) = a * meanC p f := by
  simp only [meanC,mul_sum]
  exact sum_congr rfl fun x _ => by ring

lemma meanC_mul_right (p : Law Ω) (f : Ω → ℂ) (a : ℂ) :
    meanC p (fun x => f x*a) = meanC p f * a := by
  simp only [meanC,sum_mul,mul_assoc]

def turns : Fin 4 → ℂ := ![1,-1,Complex.I,-Complex.I]

lemma turns_unit (i : Fin 4) : ‖turns i‖ = 1 := by
  fin_cases i <;> simp [turns]

lemma turns_center : meanC (uniform (Fin 4)) turns = 0 := by
  norm_num [meanC,uniform_apply,Fin.sum_univ_succ,turns]

lemma turns_mgf (z : ℂ) :
    (uniform (Fin 4)).E (fun x => exp (2*(z * turns x).re)) ≤ exp (‖z‖^2) := by
  refine le_trans (b := cosh (z.re + z.im) * cosh (z.re - z.im)) ?_ ?_
  · apply le_of_eq
    have hh (a b : ℝ) : cosh (a+b) * cosh (a-b) =
        (exp (2*a) + exp (-2*a) + exp (2*b) + exp (-2*b))/4 := by
      rw [cosh_eq,cosh_eq,div_mul_div_comm,add_mul,mul_add,mul_add]
      simp only [← exp_add]
      ring_nf
    rw [hh]
    norm_num [Law.E,uniform_apply,Fin.sum_univ_succ,turns]
    ring_nf
  · refine (mul_le_mul (cosh_le_exp_half_sq _) (cosh_le_exp_half_sq _)
      (cosh_pos _).le (exp_pos _).le).trans ?_
    rw [← exp_add,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    exact le_of_eq (congrArg exp (by ring))

def root (N : ℕ) := Complex.exp (2 * (π:ℂ) * Complex.I / ↑(N+1 : ℕ))

lemma root_primitive (N : ℕ) : IsPrimitiveRoot (root N) (N+1) :=
  Complex.isPrimitiveRoot_exp _ (by omega)

lemma root_unit (N : ℕ) : ‖root N‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (root_primitive N).pow_eq_one (by omega)

abbrev Alphabet (N : ℕ) := Fin (N+1) × Fin 4

def circle (N : ℕ) : Site (Alphabet N) where
  u := (uniform (Fin (N+1))).pair (uniform (Fin 4))
  v x := root N ^ x.1.val * turns x.2
  full := by
    intro x
    rw [pair_apply,uniform_apply,uniform_apply,Fintype.card_fin,Fintype.card_fin]
    positivity
  unit := by intro x; rw [norm_mul,norm_pow,root_unit,turns_unit,one_pow,one_mul]
  center := by
    rw [meanC_pair]
    simp_rw [meanC_mul_left,turns_center,mul_zero,meanC_const]
  mgf := by
    intro z
    rw [E_pair]
    refine E_le_of_forall_le _ fun i _ => ?_
    simp_rw [← mul_assoc z]
    simpa only [norm_mul,norm_pow,root_unit,one_pow,mul_one] using turns_mgf (z*root N^i.val)

def Circular (s : Site Ω) (N : ℕ) : Prop :=
  ∀ k l : ℕ, k ≤ N → l ≤ N →
    meanC s.u (fun x => s.v x ^ k * star (s.v x ^ l)) = if k = l then 1 else 0

lemma circle_orthogonal (N : ℕ) : Circular (circle N) N := by
  intro k l hk hl
  split
  · next h =>
    subst l
    have he (x : Alphabet N) : (circle N).v x ^ k * star ((circle N).v x ^ k) = 1 := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,
        (circle N).unit,one_pow,one_pow,Complex.ofReal_one]
    simp_rw [he,meanC_const]
  · next h =>
    let r := root N ^ k * star (root N ^ l)
    have hr : r ≠ 1 := by
      unfold r
      rw [Complex.star_def,← Complex.inv_eq_conj (by rw [norm_pow,root_unit,one_pow])]
      intro he
      exact h ((root_primitive N).pow_inj (by omega) (by omega)
        ((mul_inv_eq_one₀ (pow_ne_zero _ (norm_pos_iff.mp (by rw [root_unit]; norm_num)))).mp he))
    have hs : r^(N+1) = 1 := by
      unfold r
      rw [mul_pow,← star_pow,← pow_mul,← pow_mul,mul_comm k,mul_comm l,
        pow_mul,pow_mul,(root_primitive N).pow_eq_one,one_pow,one_pow,star_one,mul_one]
    have hm : meanC (uniform (Fin (N+1))) (fun i => r^i.val) = 0 := by
      simp only [meanC,uniform_apply,← mul_sum]
      rw [Fin.sum_univ_eq_sum_range (fun i => r^i),geom_sum_eq hr,hs,sub_self,zero_div,mul_zero]
    have he (i : Fin (N+1)) (j : Fin 4) :
        (circle N).v (i,j) ^ k * star ((circle N).v (i,j) ^ l) =
          r ^ i.val * (turns j ^ k * star (turns j ^ l)) := by
      simp only [circle,r,mul_pow,star_mul',← star_pow,← pow_mul]
      rw [mul_comm i.val k,mul_comm i.val l]
      ring
    change meanC ((uniform _).pair (uniform _)) _ = _
    rw [meanC_pair]
    simp_rw [he,meanC_mul_left,meanC_mul_right,hm,zero_mul]

end LogRank.TangentArity.Transport
end

-- LogRank.TangentArity.Mesh
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {Ω I : Type} [Fintype Ω] [Fintype I] [DecidableEq I]
  {L : ℕ} {ε : ℝ}

abbrev Grid (I : Type) (L : ℕ) := I × Fin L

def step (L : ℕ) := (√(L:ℝ):ℂ)⁻¹

lemma step_sq (L : ℕ) : ‖step L‖ ^ 2 = 1 / (L:ℝ) := by
  rw [step,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    inv_pow,sq_sqrt (Nat.cast_nonneg L),one_div]

def directions (L : ℕ) : Grid I L → I → ℂ :=
  fun u i => if u.1 = i then step L else 0

def aggregate (z : Grid I L → ℂ) (i : I) :=
  step L * ∑ l, z (i,l)

def draws (s : Site Ω) (I : Type) [Fintype I] [DecidableEq I] (L : ℕ) :=
  s.u.samples (Grid I L)

def gaussian (s : Site Ω) (z : Grid I L → Ω) : I → ℂ := aggregate (s.v ∘ z)

lemma aggregate_move (z : Grid I L → ℂ) :
    move (directions L) z = aggregate z := by
  funext i
  rw [move,aggregate,Finset.sum_apply,Fintype.sum_prod_type]
  simp only [Pi.smul_apply,smul_eq_mul,directions,mul_ite,mul_zero]
  rw [sum_eq_single i]
  · simp [mul_sum,mul_comm]
  · exact fun j _ h => by simp [h]
  · simp

lemma directions_sq (u : Grid I L) : cnorm (directions L u)^2 = 1 / (L:ℝ) := by
  rw [cnorm_sq,sum_eq_single u.1]
  · simp [directions,step_sq]
  · exact fun j _ h => by simp [directions,h.symm]
  · simp

lemma directions_budget (I : Type) [Fintype I] [DecidableEq I] (hL : 0 < L) :
    Budget (I := I) (directions L) 0 0 := by
  intro z
  rw [zero_add,zero_add,aggregate_move,cnorm_sq,Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [aggregate,norm_mul,mul_pow,step_sq,one_div,inv_mul_le_iff₀ (by positivity : 0 < (L:ℝ))]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin L => (1:ℝ))
    (fun j => ‖z (i,j)‖)

theorem gaussian_concentrated (s : Site Ω) (he : 0 < ε) (he' : ε ≤ 1)
    (hL : 0 < L) (h : 16 * Fintype.card I / ε^2 ≤ (L:ℝ)) :
    Concentrated (draws s I L) (gaussian s) ε := by
  have hn : (Fintype.card (Grid I L):ℝ) * fee ε (1 / (L:ℝ)) ≤ 1 := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,fee]
    calc
      _ = (16*Fintype.card I / ε^2) / L := by field_simp
      _ ≤ _ := (div_le_one (by positivity : 0 < (L:ℝ))).mpr h
  have hw := concentrated s (directions L) he he' (fun i => (directions_sq i).le)
    (directions_budget I hL) hn
  simp only [aggregate_move] at hw
  exact hw

end LogRank.TangentArity.Transport
end

-- LogRank.TangentArity.Words
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law

open scoped Classical Matrix ComplexConjugate

open ScaleFock

variable {Ω A I : Type} [Fintype Ω] [Fintype A] [Fintype I]
  [DecidableEq A] [DecidableEq I] {N : ℕ} {s : Site Ω}

def word (x : I → ℂ) (a : A → I) : ℂ := ∏ i, x (a i)

def poly (f : (A → I) → ℂ) (x : I → ℂ) : ℂ := ∑ a, f a * word x a

def Symmetric (f : (A → I) → ℂ) : Prop := ∀ a (σ : Equiv.Perm A), f (a ∘ σ) = f a

omit [Fintype I] [DecidableEq I] [DecidableEq A] in
lemma word_perm (x : I → ℂ) (a : A → I) (σ : Equiv.Perm A) :
    word x (a ∘ σ) = word x a :=
  Equiv.prod_comp σ (fun i => x (a i))

omit [DecidableEq I] [DecidableEq A] in
lemma word_counts (x : I → ℂ) (a : A → I) :
    word x a = ∏ i, x i ^ counts a i := by
  rw [word,← Fintype.prod_fiberwise a]
  refine prod_congr rfl fun i _ => ?_
  rw [counts_apply,← card_univ,← prod_const]
  exact prod_congr rfl fun j _ => congrArg x j.property

lemma meanC_product (p : Law Ω) (f : I → Ω → ℂ) :
    meanC (p.samples I) (fun x => ∏ i, f i (x i)) = ∏ i, meanC p (f i) := by
  simp only [meanC,samples_apply,Complex.ofReal_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => (p x:ℂ) * f i x)]

omit [Fintype I] [DecidableEq A] [DecidableEq I] in
lemma counts_bound (a : A → I) (i : I) : counts a i ≤ Fintype.card A := by
  rw [counts_apply]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

omit [DecidableEq A] in
lemma orthogonal_words (hc : Circular s N) (hN : Fintype.card A ≤ N) (a b : A → I) :
    meanC (s.u.samples I) (fun x => word (s.v ∘ x) a * star (word (s.v ∘ x) b)) =
      if counts a = counts b then 1 else 0 := by
  simp_rw [word_counts,Function.comp_apply,star_prod,← prod_mul_distrib]
  rw [meanC_product s.u (fun i z => s.v z ^ counts a i * star (s.v z ^ counts b i))]
  simp_rw [fun i => hc _ _ ((counts_bound a i).trans hN) ((counts_bound b i).trans hN)]
  rw [prod_boole]
  simp only [mem_univ,forall_true_left,Finsupp.ext_iff]

lemma orbit_eq (a : A → I) :
    univ.filter (fun b : A → I => counts a = counts b) =
      univ.image (fun σ : Equiv.Perm A => a ∘ σ) := by
  ext b
  simp only [mem_filter,mem_univ,true_and,mem_image]
  constructor
  · intro h
    let e (i : I) : Fiber b i ≃ Fiber a i :=
      Fintype.equivOfCardEq (by
        have he := (counts_apply b i).symm.trans ((congrFun (congrArg DFunLike.coe h) i).symm.trans
          (counts_apply a i))
        simpa only [Fintype.card_subtype,Fiber] using he)
    let σ := (matchEquiv b a).symm e
    exact ⟨σ.val,(funext σ.property).symm⟩
  · rintro ⟨σ,rfl⟩
    exact (counts_comp a σ).symm

def weight (a : A → I) : ℝ := (univ.filter (fun b : A → I => counts a = counts b)).card

lemma weight_le (a : A → I) :
    weight a ≤ ((Fintype.card A).factorial:ℝ) := by
  unfold weight
  rw [orbit_eq,← Fintype.card_perm (α := A),← card_univ]
  exact_mod_cast card_image_le

lemma weight_eq (a : A → I) (h : Function.Injective a) :
    weight a = ((Fintype.card A).factorial:ℝ) := by
  have hi : Function.Injective (fun σ : Equiv.Perm A => a ∘ σ) := by
    intro x y he
    exact Equiv.ext (fun i => h (congrFun he i))
  unfold weight
  rw [orbit_eq,card_image_of_injective _ hi,card_univ,Fintype.card_perm]

omit [DecidableEq I] in
lemma expansion (p : Law Ω) (g : Ω → I → ℂ) (f : (A → I) → ℂ) :
    (p.E (fun x => ‖poly f (g x)‖^2) : ℂ) =
      ∑ a, ∑ b, f a * star (f b) *
        meanC p (fun x => word (g x) a * star (word (g x) b)) := by
  rw [← meanC_lift]
  simp only [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,poly,map_sum,map_mul,
    sum_mul,mul_sum]
  rw [meanC_sum,sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [meanC_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← meanC_mul_left]
  exact meanC_congr fun _ _ => by simp only [Complex.star_def]; ring

theorem exact_moment (hc : Circular s N) (hN : Fintype.card A ≤ N)
    {f : (A → I) → ℂ} (hf : Symmetric f) :
    (s.u.samples I).E (fun x => ‖poly f (s.v ∘ x)‖^2) = ∑ a, weight a * ‖f a‖^2 := by
  apply Complex.ofReal_injective
  rw [expansion,Complex.ofReal_sum]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [orthogonal_words hc hN,mul_ite,mul_one,mul_zero,← sum_filter]
  have he : ∀ b ∈ univ.filter (fun b : A → I => counts a = counts b),
      f a * star (f b) = ((‖f a‖^2:ℝ):ℂ) := by
    rw [orbit_eq]
    intro b hb
    obtain ⟨σ,_,rfl⟩ := mem_image.mp hb
    rw [hf a σ,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,weight,Complex.ofReal_mul,Complex.ofReal_natCast]

end LogRank.TangentArity.Transport
end

-- LogRank.TangentArity.Symmetric
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {Ω A I : Type} [Fintype Ω] [Fintype A] [Fintype I]
  [DecidableEq A]

lemma norm_meanC_le (p : Law Ω) (f : Ω → ℂ) :
    ‖meanC p f‖ ≤ p.E (fun x => ‖f x‖) := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  exact sum_congr rfl fun x _ => by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (p.nn x)]

lemma norm_meanC_sq (p : Law Ω) (f : Ω → ℂ) :
    ‖meanC p f‖^2 ≤ p.E (fun x => ‖f x‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_meanC_le p f) _).trans (p.sq_E_le _)

def sym (f : (A → I) → ℂ) (a : A → I) :=
  meanC (uniform (Equiv.Perm A)) (fun σ => f (a ∘ σ))

omit [Fintype I] in
lemma sym_symmetric (f : (A → I) → ℂ) : Symmetric (sym f) := by
  intro a τ
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  simp only [uniform_apply]
  rfl

lemma poly_perm (f : (A → I) → ℂ) (x : I → ℂ) (σ : Equiv.Perm A) :
    (∑ a, f (a ∘ σ) * word x a) = poly f x := by
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl I)) _ _ fun a => ?_
  change f (a ∘ σ) * word x a = f (a ∘ σ) * word x (a ∘ σ)
  rw [word_perm]

lemma poly_sym (f : (A → I) → ℂ) (x : I → ℂ) :
    poly (sym f) x = poly f x := by
  unfold poly sym
  simp_rw [← meanC_mul_right]
  rw [← meanC_sum]
  simp_rw [poly_perm,meanC_const]
  rfl

lemma cnorm_sym (f : (A → I) → ℂ) : cnorm (sym f)^2 ≤ cnorm f^2 := by
  rw [cnorm_sq]
  unfold sym
  refine (sum_le_sum (s := univ) fun a _ => norm_meanC_sq (uniform (Equiv.Perm A)) (fun σ => f (a ∘ σ))).trans ?_
  rw [← E_sum]
  refine E_le_of_forall_le _ fun σ _ => ?_
  rw [cnorm_sq]
  exact le_of_eq (Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl I)) _ _ fun _ => rfl)

end LogRank.TangentArity.Transport
end

-- LogRank.TangentArity.Distinct
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I] {L : ℕ}

lemma distinct_count (d : ℕ) (hL : 0 < L) (hd : 2*d^2 ≤ L) :
    (L:ℝ)^d / 2 ≤ (L.descFactorial d:ℝ) := by
  have hp : 0 < (L:ℝ) := by positivity
  have hh : d ≤ L := by nlinarith only [hd,sq_nonneg (d-1)]
  have hb : (d:ℝ) ≤ L := by exact_mod_cast hh
  have hm : 2*(d:ℝ)^2 ≤ L := by exact_mod_cast hd
  have h' : 1/2 ≤ (1 + -(d:ℝ)/L)^d := by
    refine le_trans ?_ (one_add_mul_le_pow ((le_div_iff₀ hp).mpr (by linarith)) d)
    rw [← mul_div_assoc]
    have hw : -(1/2) ≤ (d:ℝ) * -(d:ℝ)/L := (le_div_iff₀ hp).mpr (by linarith)
    linarith
  have h₁ := mul_le_mul_of_nonneg_left h' (pow_nonneg hp.le d)
  rw [← mul_pow,mul_add,mul_one,mul_div_cancel₀ _ hp.ne',← sub_eq_add_neg] at h₁
  rw [div_eq_mul_one_div]
  refine h₁.trans (le_trans ?_ (Nat.cast_le.mpr (Nat.pow_sub_le_descFactorial L d)))
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hb) ((Nat.cast_sub hh).symm.le.trans
    (Nat.cast_le.mpr (by omega))) _

lemma weight_total (a : A → I) (L : ℕ) :
    (∑ b : A → Fin L, weight (fun i => (a i,b i))) ≤
      (L:ℝ)^(Fintype.card A) * (Fintype.card A).factorial := by
  refine (sum_le_sum fun b _ => weight_le (fun i => (a i,b i))).trans ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    le_refl]

lemma distinct_weight (a : A → I) (b : A ↪ Fin L) :
    weight (fun i => (a i,b i)) = (Fintype.card A).factorial := by
  exact weight_eq _ fun _ _ h => b.injective (congrArg Prod.snd h)

lemma weight_total_lower (a : A → I) (hL : 0 < L) (hd : 2*(Fintype.card A)^2 ≤ L) :
    ((L:ℝ)^(Fintype.card A) / 2) * (Fintype.card A).factorial ≤
      ∑ b : A → Fin L, weight (fun i => (a i,b i)) := by
  let f (b : A → Fin L) := weight (fun i => (a i,b i))
  let g (b : A ↪ Fin L) := (b : A → Fin L)
  have hg : Function.Injective g := fun _ _ h => Function.Embedding.ext (congrFun h)
  have hn (b : A → Fin L) : 0 ≤ f b := Nat.cast_nonneg _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f) (subset_univ (univ.image g))
    (fun b _ _ => hn b))
  rw [sum_image hg.injOn]
  simp only [f,g,distinct_weight,sum_const,card_univ,Fintype.card_embedding_eq,
    Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (distinct_count _ hL hd) (Nat.cast_nonneg _)

end LogRank.TangentArity.Transport
end

-- LogRank.TangentArity.Moment
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {A I Ω : Type} [Fintype A] [Fintype I] [Fintype Ω]
  [DecidableEq A] [DecidableEq I] {L N : ℕ} {s : Site Ω}

def spread (L : ℕ) (f : (A → I) → ℂ) (a : A → Grid I L) := f (Prod.fst ∘ a)

omit [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I] in
lemma Symmetric.spread {f : (A → I) → ℂ} (h : Symmetric f) (L : ℕ) :
    Symmetric (spread L f) := fun a σ => h (Prod.fst ∘ a) σ

def decomp (A I : Type) (L : ℕ) : (A → Grid I L) ≃ (A → I) × (A → Fin L) :=
  Equiv.arrowProdEquivProdArrow A (fun _ => I) (fun _ => Fin L)

omit [DecidableEq I] in
lemma poly_aggregate (f : (A → I) → ℂ) (z : Grid I L → ℂ) :
    poly f (aggregate z) = (step L)^(Fintype.card A) * poly (spread L f) z := by
  rw [poly,poly,← Equiv.sum_comp (decomp A I L).symm,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [word]
  simp only [aggregate,prod_mul_distrib,prod_const,card_univ,
    Fintype.prod_sum (fun i j => z (a i,j))]
  rw [mul_left_comm, mul_sum]
  rfl

theorem gaussian_identity (f : (A → I) → ℂ)
    (hc : Circular s N) (hN : Fintype.card A ≤ N) (hL : 0 < L) :
    (L:ℝ) ^ (Fintype.card A) *
      (draws s I L).E (fun x => ‖poly f (gaussian s x)‖^2) =
      ∑ a, (∑ b : A → Fin L, weight (fun i => (a i,b i))) * ‖sym f a‖^2 := by
  simp_rw [← poly_sym f,gaussian,poly_aggregate,norm_mul,mul_pow,norm_pow]
  rw [E_mul_left,← mul_assoc,← pow_mul,mul_comm _ 2,pow_mul,step_sq,← mul_pow,
    mul_one_div_cancel (by positivity : (L:ℝ) ≠ 0),one_pow,one_mul]
  rw [draws,exact_moment hc hN ((sym_symmetric f).spread L),
    ← Equiv.sum_comp (decomp A I L).symm,Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => by rw [sum_mul]; rfl

theorem gaussian_upper (f : (A → I) → ℂ)
    (hc : Circular s N) (hN : Fintype.card A ≤ N) (hL : 0 < L) :
    (draws s I L).E (fun x => ‖poly f (gaussian s x)‖^2) ≤
      (Fintype.card A).factorial * cnorm f^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cnorm_sym f)
    (Nat.cast_nonneg (Fintype.card A).factorial))
  apply le_of_mul_le_mul_left _ (pow_pos (by positivity : 0 < (L:ℝ)) (Fintype.card A))
  rw [gaussian_identity f hc hN hL,cnorm_sq,← mul_assoc,mul_sum]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (weight_total a L) (sq_nonneg _)

theorem gaussian_lower (f : (A → I) → ℂ)
    (hc : Circular s N) (hN : Fintype.card A ≤ N) (hL : 0 < L)
    (hd : 2*(Fintype.card A)^2 ≤ L) :
    ((Fintype.card A).factorial:ℝ)/2 * cnorm (sym f)^2 ≤
      (draws s I L).E (fun x => ‖poly f (gaussian s x)‖^2) := by
  apply le_of_mul_le_mul_left _ (pow_pos (by positivity : 0 < (L:ℝ)) (Fintype.card A))
  rw [gaussian_identity f hc hN hL,cnorm_sq,← mul_assoc,
    ← mul_div_assoc,← div_mul_eq_mul_div,mul_sum]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (weight_total_lower a hL hd) (sq_nonneg _)

end LogRank.TangentArity.Transport
end

-- LogRank.TangentArity.Repeat
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {A I Ω : Type} [Fintype A] [Fintype I] [Fintype Ω]
  [DecidableEq A] [DecidableEq I] {L N n : ℕ} {s : Site Ω}

def repeated (f : (A → I) → ℂ) (n : ℕ) : (Fin n × A → I) → ℂ :=
  pw n f ∘ Equiv.curry (Fin n) A I

omit [DecidableEq I] in
lemma poly_repeated (f : (A → I) → ℂ) (x : I → ℂ) (n : ℕ) :
    poly (repeated f n) x = (poly f x)^n := by
  change _ = (f ⬝ᵥ word x)^n
  rw [← dot_pw]
  refine Fintype.sum_equiv (Equiv.curry (Fin n) A I) _ _ fun a => ?_
  simp only [repeated,Function.comp_apply,word,pw,Fintype.prod_prod_type]
  rfl

omit [DecidableEq I] in
lemma cnorm_repeated (f : (A → I) → ℂ) (n : ℕ) :
    cnorm (repeated f n) = cnorm f ^ n := by
  rw [← cnorm_pw,cnorm,cnorm]
  exact congrArg sqrt (Fintype.sum_equiv (Equiv.curry (Fin n) A I) _ _ fun a => rfl)

theorem upper (f : (A → I) → ℂ) (hf : cnorm f ≤ 1)
    (hc : Circular s N) (hN : n * Fintype.card A ≤ N) (hL : 0 < L) :
    (draws s I L).E (fun x => (‖poly f (gaussian s x)‖^2)^n) ≤
      (n * Fintype.card A).factorial := by
  have hw := gaussian_upper (repeated f n) hc (by rw [Fintype.card_prod,Fintype.card_fin]; exact hN) hL
  simp only [poly_repeated,norm_pow,Fintype.card_prod,Fintype.card_fin,cnorm_repeated] at hw
  simp_rw [pow_right_comm _ 2 n]
  refine hw.trans ?_
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (pow_nonneg (cnorm_nn f) n)
    (pow_le_one₀ (cnorm_nn f) hf))

theorem lower (f : (A → I) → ℂ) (hc : Circular s N)
    (hN : n * Fintype.card A ≤ N) (hL : 0 < L)
    (hd : 2*(n * Fintype.card A)^2 ≤ L) :
    ((n * Fintype.card A).factorial:ℝ)/2 * cnorm (sym (repeated f n))^2 ≤
      (draws s I L).E (fun x => (‖poly f (gaussian s x)‖^2)^n) := by
  have hw := gaussian_lower (repeated f n) hc (by rw [Fintype.card_prod,Fintype.card_fin]; exact hN)
    hL (by rw [Fintype.card_prod,Fintype.card_fin]; exact hd)
  simp only [poly_repeated,norm_pow,Fintype.card_prod,Fintype.card_fin] at hw
  simp_rw [pow_right_comm _ 2 n]
  exact hw

end LogRank.TangentArity.Transport
end
