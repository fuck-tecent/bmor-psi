import Mathlib
import Conjectures.Erdos.P52.Part001
import Conjectures.Erdos.P52.Part004
import Conjectures.Erdos.P52.Part008
import Conjectures.Erdos.P52.Part010
import Conjectures.Erdos.P52.Part011

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable {e : ℕ × Tile S} {D : Finset (ℕ × Tile S)} {H G : Graded S}
  {A B K E δ γ ε t τ : ℝ} {s m : ℕ}

set_option maxHeartbeats 4000000 in
lemma ListModel.word {x : Tile S} (h : ListModel D l H d w γ K B b r t)
    (u : Word D n x) :
    Model H d w γ K B (l*n) (x^l) (b*↑(l*n)) (r*↑(l*n)) (t*↑(l*n)) := by
  induction u with
  | nil => simpa only [Nat.mul_zero,one_pow,Nat.cast_zero,mul_zero] using
      (Model.idle H d w γ K B)
  | @step j k x y _ e ih =>
    have a := h (k,y) e
    dsimp only at a
    rw [Nat.mul_add,mul_pow,Nat.cast_add,mul_add,mul_add,mul_add]
    exact ih.join a

def Full (D : Finset (ℕ × Tile S)) (H : Graded S) (d w : ℕ)
    (γ K B b τ : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ x, Word D n x →
    Model H d w γ K B n x (b*n) (2*τ*n) n

set_option maxHeartbeats 4000000 in
lemma finish_rates (hK : 1 ≤ K) (ht : 0 < τ) (b c : ℝ) (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ u j : ℕ, n = u+j → j ≤ L →
      b*u + c*j ≤ max b c * n ∧ τ*u + c*j ≤ 2*τ*n ∧ K*j ≤ n := by
  filter_upwards [fixed_loss ht (max 0 c * L),fixed_loss (by norm_num : (0:ℝ)<1) (K*L)]
    with n hv hw u j e hj
  have k := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (show 0 ≤ K by linarith)
  have p := mul_le_mul (le_max_right 0 c) (Nat.cast_le.mpr hj) (Nat.cast_nonneg j) (le_max_left ..)
  have q := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show u ≤ n by omega)) ht.le
  refine ⟨?_,by linarith,by linarith⟩
  rw [e,Nat.cast_add,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _))

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable {e : ℕ × Tile S} {D : Finset (ℕ × Tile S)} {H G : Graded S}
  {A B K E δ γ ε t τ : ℝ} {s m : ℕ}

set_option maxHeartbeats 4000000 in
lemma Uniform.full (h : Uniform D g C w K B E δ) (hw : 0 < w) (ht : 0 < τ)
    (q : ∀ᶠ l : ℕ in atTop, ∃ m, Errors d l m E δ) :
    ∃ H, Rated H C (tax g) ∧ ∃ b, Full D H d w g.γ K B b τ := by
  obtain ⟨G,hG,c,p⟩ := h.short hw d
  obtain ⟨l,hl,H,hH,b,u⟩ := ((eventually_gt_atTop (0:ℕ)).and (h.long hw ht q)).exists
  obtain ⟨L,hL⟩ := Word.chunks D l hl
  have t : Rated (H ∪ G) C (tax g) :=
    fun e he => (Finset.mem_union.mp he).elim (hH e) (hG e)
  refine ⟨H ∪ G,t,max b c,?_⟩
  filter_upwards [finish_rates h.1 ht b c L] with n hn x hx
  obtain ⟨a,j,y,z,en,ex,hy,hz,hj⟩ := hL hx
  have i := p.word hz
  rw [one_mul,pow_one] at i
  have v := u.word hy
  rw [zero_mul] at v
  have w := (v.enlarge (show H ⊆ H ∪ G from Finset.subset_union_left) le_rfl le_rfl le_rfl).join
    (i.enlarge Finset.subset_union_right le_rfl le_rfl le_rfl)
  rw [← en,← ex,zero_add] at w
  obtain ⟨s,t,r⟩ := hn _ _ en hj
  exact w.enlarge (Finset.Subset.refl _) s t r

set_option maxHeartbeats 4000000 in
theorem Ready.full (h : Ready D g C w K) (hw : 0 < w) (ht : 0 < τ) (B : ℝ) :
    ∃ (E δ : ℝ) (d : ℕ), B ≤ E ∧ δ ≤ 1 ∧
      (∀ᶠ n : ℕ in atTop, ∃ m, Errors d n m E δ) ∧
      ∃ H, Rated H C (tax g) ∧ ∃ b, Full D H d w g.γ K B b τ := by
  obtain ⟨E,δ,u⟩ := h.uniform B
  obtain ⟨d,q⟩ := shifts E δ u.2.2.2.1
  exact ⟨E,δ,d,u.2.1,u.2.2.2.2.1,q,u.full hw ht q⟩

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Dyad Filter
open scoped Pointwise
variable {S X Y I : Type} {P : Board S X} {Q : Board S Y} {H : Graded S}
    {D E : Finset (ℕ × Tile S)} {n a w m d : ℕ} {b r t s g v : ℝ}
    {x y : X → ℝ} [Finite X] [Finite Y]

def Near (a : ℕ) (t u v : ℝ) := ∃ z : ℤ, |u - v - box a*z| ≤ exp t

set_option maxHeartbeats 4000000 in
lemma Near.weaken {u : ℝ} (h : Near a t u v) (e : t ≤ s) : Near a s u v := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,hz.trans (Real.exp_le_exp.mpr e)⟩

set_option maxHeartbeats 4000000 in
lemma Near.close {u : ℝ} (h : Near a t u v) (e : t ≤ -(m:ℝ)) (k : m ≤ a) : Close m u v := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨j,hj⟩ := increase k
  refine ⟨j*z,?_⟩
  rw [Int.cast_mul,← mul_assoc,← hj]
  refine hz.trans ?_
  rw [← expo,← Real.exp_neg,Real.exp_le_exp]
  exact e.trans (neg_le_neg (mul_le_of_le_one_left (Nat.cast_nonneg _)
    (by linarith [Real.log_two_lt_d9])))

set_option maxHeartbeats 4000000 in
lemma Near.sum [Fintype I] {f h : I → ℝ} (hi : Terms I r)
    (e : ∀ i, Near a t (f i) (h i)) :
    Near a (r+t) (∑ i, f i) (∑ i, h i) := by
  unfold Near at e
  choose z hz using e
  refine ⟨∑ i, z i,?_⟩
  rw [Int.cast_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ => hz i).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le

set_option maxHeartbeats 4000000 in
lemma Near.adjust {u α β : ℝ} (h : Near a t u v)
    (e : Near a t α u) (m : t+1 ≤ β) : Near a β α v := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := e
  refine ⟨j+i,?_⟩
  rw [Int.cast_add,show α-v-box a*((j:ℝ)+i) =
    (α-u-box a*j)+(u-v-box a*i) by ring]
  exact (add_slack hj hi).trans (Real.exp_le_exp.mpr m)

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Dyad Filter
open scoped Pointwise
variable {S X Y I : Type} {P : Board S X} {Q : Board S Y} {H : Graded S}
    {D E : Finset (ℕ × Tile S)} {n a w m d : ℕ} {b r t s g v : ℝ}
    {x y : X → ℝ} [Finite X] [Finite Y]

def Fit (D : Finset (ℕ × Tile S)) (n : ℕ) (P : Board S X) (x : X → ℝ)
    (a : ℕ) (b r t : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (c : I → ℝ) (f : I → X → ℤ),
    Terms I r ∧ (∀ i, |c i| ≤ exp b) ∧ (∀ i, Outputs D n P (f i)) ∧
    ∀ y, Near a t (x y) (∑ i, c i * (f i y:ℝ))

set_option maxHeartbeats 4000000 in
lemma Fit.small (h : ∀ y, |x y| ≤ exp t) : Fit D n P x a b r t := by
  refine ⟨Empty,inferInstance,0,0,?_,fun i => i.elim,fun i => i.elim,fun y => ⟨0,?_⟩⟩
  · simpa [Terms] using (Real.exp_pos r).le
  simpa using h y

set_option maxHeartbeats 4000000 in
lemma Fit.enlarge (h : Fit D n P x a b r t) (hb : b ≤ g) (hr : r ≤ s) (ht : t ≤ v) :
    Fit D n P x a g s v := by
  obtain ⟨I,F,c,f,u,w,p,o⟩ := h
  exact ⟨I,F,c,f,u.mono hr,fun i => (w i).trans (Real.exp_le_exp.mpr hb),p,
    fun y => (o y).weaken ht⟩

set_option maxHeartbeats 4000000 in
lemma Fit.adjust (h : Fit D n P y a b r t) (e : ∀ j, Near a t (x j) (y j))
    (k : t+1 ≤ v) : Fit D n P x a b r v := by
  obtain ⟨I,F,c,f,u,w,p,o⟩ := h
  exact ⟨I,F,c,f,u,w,p,fun j => (o j).adjust (e j) k⟩

set_option maxHeartbeats 4000000 in
lemma Fit.back {y : Y → ℝ} (h : Fit D n Q y a b r t) {e : X ≃ Y}
    (he : ∀ s i j, P.rel s i j ↔ Q.rel s (e i) (e j)) (hx : ∀ i, x i = y (e i)) :
    Fit D n P x a b r t := by
  obtain ⟨I,F,c,f,u,w,p,o⟩ := h
  exact ⟨I,F,c,fun i => f i ∘ e,u,w,fun i => (p i).back (e:=e) he (fun _ => rfl),
    fun j => by rw [hx];exact o (e j)⟩

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Dyad Filter
open scoped Pointwise
variable {S X Y I : Type} {P : Board S X} {Q : Board S Y} {H : Graded S}
    {D E : Finset (ℕ × Tile S)} {n a w m d : ℕ} {b r t s g v : ℝ}
    {x y : X → ℝ} [Finite X] [Finite Y]

set_option maxHeartbeats 4000000 in
lemma Terms.sigma [Fintype I] {J : I → Type} [∀ i, Fintype (J i)] (hi : Terms I s)
    (hj : ∀ i, Terms (J i) r) : Terms (Σ i, J i) (s+r) := by
  rw [Terms,Fintype.card_sigma,Nat.cast_sum,Real.exp_add]
  refine (Finset.sum_le_sum (g:=fun _ => exp r) (fun i _ => hj i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le

set_option maxHeartbeats 4000000 in
lemma Fit.sum [Fintype I] {f : I → X → ℝ} (hi : Terms I s)
    (h : ∀ i, Fit D n P (f i) a b r t) :
    Fit D n P (fun y => ∑ i, f i y) a b (s+r) (s+t) := by
  unfold Fit at h
  choose J G c u z k p e using h
  let _ : ∀ i, Fintype (J i) := G
  refine ⟨Σ i, J i,inferInstance,fun q => c q.1 q.2,fun q => u q.1 q.2,hi.sigma z,
    fun q => k _ _,fun q => p _ _,fun y => ?_⟩
  rw [Fintype.sum_sigma]
  exact Near.sum hi (fun i => e i y)

def Pays (H : Graded S) (D : Finset (ℕ × Tile S)) :=
  ∀ {n j x}, GWord H n j x → 0 ≤ j → Word D n x

set_option maxHeartbeats 4000000 in
lemma Span.paid {j : ℤ} (h : Span H n j P x b r) (p : Pays H D) (e : 0 ≤ j)
    {u : ℝ} (q : |u| ≤ exp g) : Fit D n P (fun y => u*x y) a (g+b) r t := by
  obtain ⟨I,F,c,f,hi,hc,hf,k⟩ := h
  refine ⟨I,F,fun i => u*c i,f,hi,fun i => abs_times q (hc i),fun i l => p (hf i l) e,
    fun y => ⟨0,?_⟩⟩
  simp only [k,Finset.mul_sum,mul_assoc,sub_self,Int.cast_zero,mul_zero,abs_zero]
  exact (Real.exp_pos _).le

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Dyad Filter
open scoped Pointwise
variable {S X Y I : Type} {P : Board S X} {Q : Board S Y} {H : Graded S}
    {D E : Finset (ℕ × Tile S)} {n a w m d : ℕ} {b r t s g v : ℝ}
    {x y : X → ℝ} [Finite X] [Finite Y]

set_option maxHeartbeats 4000000 in
lemma Spectrum.fit {γ A M u : ℝ} (h : Spectrum H n P x γ b r A)
    (p : Pays H D) (hg : 0 ≤ γ) (hm : (Nat.card X:ℝ) ≤ exp M)
    (q : |u| ≤ exp g) (a : ℕ) :
    Fit D n P (fun y => u*x y) a (g+b) (r+r) (r+(g+(M+A))) := by
  obtain ⟨I,F,z,f,hi,hf,hs,e⟩ := h
  have h0 (i) : Fit D n P (fun y => u*f i y) a (g+b) r (g+(M+A)) := by
    rcases le_total 0 (z i) with he|he
    · exact (hf i).paid p he q
    apply Fit.small
    intro y
    refine abs_times q ((hs i y).trans ?_)
    rw [Real.exp_add M]
    refine mul_le_mul hm (Real.exp_le_exp.mpr (add_le_of_nonpos_right ?_))
      (Real.exp_pos _).le (Real.exp_pos _).le
    exact mul_nonpos_of_nonneg_of_nonpos hg (by exact_mod_cast he)
  have w : (fun y => u*x y) = fun y => ∑ i, u*f i y := by
    ext y
    rw [e,Finset.mul_sum]
  rw [w]
  exact Fit.sum hi h0

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Dyad Filter
open scoped Pointwise
variable {S X Y I : Type} {P : Board S X} {Q : Board S Y} {H : Graded S}
    {D E : Finset (ℕ × Tile S)} {n a w m d : ℕ} {b r t s g v : ℝ}
    {x y : X → ℝ} [Finite X] [Finite Y]
variable {K B γ τ E₀ δ R : ℝ} {p : ℕ} {F : Fin (d+1) → X → ℝ}
    {u : Row d}

def other (u : Row d) (F : Fin (d+1) → X → ℝ) (y : X) :=
  ∑ i : Fin d, -(u i.succ) * F i.succ y

set_option maxHeartbeats 4000000 in
lemma Branch.secondary (h : Branch H w γ K B n P p F (b*n) (2*τ*n) n)
    (pay : Pays H D) (hg : 0 ≤ γ) (hk : K*p ≤ n)
    (hw : 0 < w) (ht : τ ≤ 1) (hm : (Nat.card X:ℝ) ≤ exp (w*n:ℝ))
    (hd : Terms (Fin d) (τ*n)) (hu : ∀ j : Fin d, |u j.succ| ≤ exp n) :
    Fit D n P (other u F) (w*n) ((1+b)*n) (5*τ*n) (-23*w*n) := by
  have e (j : Fin d) : |-(u j.succ)| ≤ exp n := by rw [abs_neg]; exact hu _
  have z := Fit.sum hd (fun j => (h.2.2 j).fit pay hg hm (e j) (w*n))
  refine z.enlarge (le_of_eq (by ring)) (le_of_eq (by ring)) ?_
  have h1 := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) n)
  have h2 : (n:ℝ) ≤ w*(n:ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left n hw
  unfold saving
  linarith only [hk,h1,h2]

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Dyad Filter
open scoped Pointwise
variable {S X Y I : Type} {P : Board S X} {Q : Board S Y} {H : Graded S}
    {D E : Finset (ℕ × Tile S)} {n a w m d : ℕ} {b r t s g v : ℝ}
    {x y : X → ℝ} [Finite X] [Finite Y]
variable {K B γ τ E₀ δ R : ℝ} {p : ℕ} {F : Fin (d+1) → X → ℝ}
    {u : Row d}

def Adequate (K B R : ℝ) (w : ℕ) :=
  1 ≤ K ∧ 0 ≤ R ∧ K+23*w ≤ B ∧ K*(R+K+22*w) ≤ B

set_option maxHeartbeats 4000000 in
lemma Adequate.exists (hK : 1 ≤ K) (hR : 0 ≤ R) (w : ℕ) :
    ∃ B, Adequate K B R w :=
  ⟨max (K+23*w) (K*(R+K+22*w)),hK,hR,le_max_left ..,le_max_right ..⟩

set_option maxHeartbeats 4000000 in
lemma Branch.principal (h : Branch H w γ K B n P p F (b*n) (2*τ*n) n)
    (k : Adequate K B R w) (hu : u ∈ alg d) (e : |u 0-v| ≤ exp (-B*n)) (y : X) :
    Near (w*n) (-23*w*n) (v * F 0 y) (other u F y) := by
  obtain ⟨z,hz⟩ := ((h.1 y).scale hu).trace
  refine ⟨z,?_⟩
  have o : other u F y = -∑ j : Fin d, F j.succ y * u j.succ := by
    simp only [other,neg_mul,Finset.sum_neg_distrib]
    simp only [mul_comm]
  rw [← hz,o,Fin.sum_univ_succ]
  simp only [Pi.mul_apply]
  rw [show v * F 0 y - -∑ j : Fin d, F j.succ y * u j.succ -
      (F 0 y * u 0 + ∑ j : Fin d, F j.succ y * u j.succ) =
      (v-u 0)*F 0 y by ring]
  rw [abs_sub_comm] at e
  refine (abs_times e (h.2.1 y)).trans (Real.exp_le_exp.mpr ?_)
  have hK := k.1
  have t := k.2.2.1
  have q : 0 ≤ B := by linarith [Nat.cast_nonneg (α:=ℝ) w]
  linarith only [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α:=ℝ) n),
    mul_nonneg q (Nat.cast_nonneg (α:=ℝ) p)]

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Dyad Filter
open scoped Pointwise
variable {S X Y I : Type} {P : Board S X} {Q : Board S Y} {H : Graded S}
    {D E : Finset (ℕ × Tile S)} {n a w m d : ℕ} {b r t s g v : ℝ}
    {x y : X → ℝ} [Finite X] [Finite Y]
variable {K B γ τ E₀ δ R : ℝ} {p : ℕ} {F : Fin (d+1) → X → ℝ}
    {u : Row d}

set_option maxHeartbeats 4000000 in
lemma Adequate.drop (h : Adequate K B R w) (hp : (n:ℝ) ≤ K*p) :
    R*n + (K*n-B*p) ≤ -22*w*n := by
  have z := h.1
  have y := h.2.1
  have t : 0 ≤ R+K+22*w := by linarith [Nat.cast_nonneg (α:=ℝ) w]
  linarith only [mul_le_mul_of_nonneg_left hp t,
    mul_le_mul_of_nonneg_right h.2.2.2 (Nat.cast_nonneg (α:=ℝ) p)]

set_option maxHeartbeats 4000000 in
lemma Branch.fit (h : Branch H w γ K B n P p F (b*n) (2*τ*n) n)
    (pay : Pays H D) (hg : 0 ≤ γ) (k : Adequate K B R w)
    (hw : 0 < w) (hn : 0 < n) (ht : τ ≤ 1)
    (hm : (Nat.card X:ℝ) ≤ exp (w*n:ℝ)) (hd : Terms (Fin d) (τ*n))
    (hu : u ∈ alg d) (e : |u 0-v| ≤ exp (-B*n))
    (q : ∀ j : Fin d, |u j.succ| ≤ exp n) (hv : |v| ≤ exp (R*n)) :
    Fit D n P (fun y => v*F 0 y) (w*n) ((1+b)*n) (5*τ*n) (-22*w*n) := by
  rcases le_total (K*p) (n:ℝ) with a|a
  · refine (h.secondary pay hg a hw ht hm hd q).adjust (h.principal k hu e) ?_
    have t : (1:ℝ) ≤ (w:ℝ)*n := by exact_mod_cast (show 1 ≤ w*n from mul_pos hw hn)
    linarith
  exact Fit.small (fun y => (abs_times hv (h.2.1 y)).trans (Real.exp_le_exp.mpr (k.drop a)))

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Dyad Filter
open scoped Pointwise
variable {S X Y I : Type} {P : Board S X} {Q : Board S Y} {H : Graded S}
    {D E : Finset (ℕ × Tile S)} {n a w m d : ℕ} {b r t s g v : ℝ}
    {x y : X → ℝ} [Finite X] [Finite Y]
variable {K B γ τ E₀ δ R : ℝ} {p : ℕ} {F : Fin (d+1) → X → ℝ}
    {u : Row d}

set_option maxHeartbeats 4000000 in
lemma Errors.scalar (h : Errors d n m E₀ δ) (hB : B ≤ E₀) (hd : δ ≤ 1) (v : ℝ) :
    ∃ u ∈ alg d, |u 0-v| ≤ exp (-B*n) ∧ ∀ j : Fin d, |u j.succ| ≤ exp n := by
  obtain ⟨a,q,k⟩ := h.entry v
  refine ⟨evalZ m a, evalZ_mem m a,q.trans (Real.exp_le_exp.mpr ?_),
    fun j => (k j).trans (Real.exp_le_exp.mpr ?_)⟩
  · exact mul_le_mul_of_nonneg_right (neg_le_neg hB) (Nat.cast_nonneg _)
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) hd

set_option maxHeartbeats 4000000 in
lemma Model.fit {U : Pack S}
    (h : Model H d w γ K B n (Tile.make U) (b*n) (2*τ*n) n)
    (pay : Pays H D) (hg : 0 ≤ γ) (k : Adequate K B (R+K) w)
    (hw : 0 < w) (hn : 0 < n) (ht : τ ≤ 1)
    (hm : (Nat.card U.X:ℝ) ≤ exp (w*n:ℝ)) (hd : Terms (Fin d) (τ*n))
    (q : Errors d n m E₀ δ) (hB : B ≤ E₀) (hδ : δ ≤ 1)
    (hv : |v| ≤ exp (R*n)) :
    Fit D n U.B (fun y => v*(U.x y:ℝ)) (w*n) ((1+b)*n) (7*τ*n) (-20*w*n) := by
  obtain ⟨V,e,c,hc,J,F,p,f,i,a,o⟩ := h
  obtain ⟨u,hu,l,s⟩ := q.scalar hB hδ (v*c)
  obtain ⟨z,hz,g⟩ := Tile.make_eq.mp e.symm
  have md : (Nat.card V.X:ℝ) ≤ exp (w*n:ℝ) := by rwa [← Nat.card_congr z]
  have bound : |v*c| ≤ exp ((R+K)*n) := by rw [add_mul];exact abs_times hv hc
  have y := Fit.sum i (fun j => (a j).fit pay hg k hw hn ht md hd hu l s bound)
  refine (y.enlarge le_rfl (le_of_eq (by ring : 2*τ*n+5*τ*n = 7*τ*n))
    (show 2*τ*n + -22*w*n ≤ -20*w*n from ?_)).back (e:=z) hz ?_
  · have h1 : τ ≤ w := ht.trans (by exact_mod_cast hw)
    linarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) n)]
  intro j
  simp only [g,o,← Finset.mul_sum,mul_assoc]

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Dyad Filter
open scoped Pointwise
variable {S X Y I : Type} {P : Board S X} {Q : Board S Y} {H : Graded S}
    {D E : Finset (ℕ × Tile S)} {n a w m d : ℕ} {b r t s g v : ℝ}
    {x y : X → ℝ} [Finite X] [Finite Y]
variable {K B γ τ E₀ δ R : ℝ} {p : ℕ} {F : Fin (d+1) → X → ℝ}
    {u : Row d}

def Refit (D E : Finset (ℕ × Tile S)) (w : ℕ) (R b τ : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ (X : Type) [Finite X] (P : Board S X) (f : X → ℤ) (v : ℝ),
    (Nat.card X:ℝ) ≤ exp (w*n:ℝ) → Outputs D n P f → |v| ≤ exp (R*n) →
    Fit E n P (fun y => v*(f y:ℝ)) (w*n) (b*n) (7*τ*n) (-20*w*n)

set_option maxHeartbeats 4000000 in
lemma Ready.refit {T : Type} {i : S → T} {g : Stretch i} {C : Menu S}
    (h : Ready D g C w K) (hw : 0 < w) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hR : 0 ≤ R) :
    ∃ E, Affordable E C ∧ ∃ b, Refit D E w R b τ := by
  obtain ⟨B,k⟩ := Adequate.exists h.1 (by linarith [h.1] : 0 ≤ R+K) w
  obtain ⟨E₀,δ,d,hB,hδ,hs,H,p,b,hf⟩ := h.full hw ht B
  obtain ⟨A,ha,e⟩ := p.group (tax_nonneg g)
  refine ⟨A,ha,1+b,?_⟩
  filter_upwards [hs,hf,eventually_gt_atTop 0,fixed_count ht d] with
    n hs q hn t X _ P f v hm u hv
  obtain ⟨m,he⟩ := hs
  have hd : Terms (Fin d) (τ*n) := by simpa [Terms] using t
  by_cases l : f = 0
  · subst f
    exact Fit.small (by intro y; simp [Real.exp_nonneg])
  exact (q _ (u l)).fit (U:=⟨X,P,f,l⟩) e g.damp k hw hn ht' hm hd he hB hδ hv

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Dyad Filter
open scoped Pointwise
variable {S X Y I : Type} {P : Board S X} {Q : Board S Y} {H : Graded S}
    {D E : Finset (ℕ × Tile S)} {n a w m d : ℕ} {b r t s g v : ℝ}
    {x y : X → ℝ} [Finite X] [Finite Y]
variable {p c L k : ℕ} {τ ε : ℝ} {f : X → ℤ} {A C : Menu S}

set_option maxHeartbeats 4000000 in
lemma size_bits (k n : ℕ) : box (k*n) ≤ exp (k*n:ℝ) := by
  rw [← expo,Real.exp_le_exp]
  have h := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) (k*n))
    (show log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
  simpa only [Nat.cast_mul] using h

set_option maxHeartbeats 4000000 in
lemma terms_bits (h : 8*τ ≤ log 2) (n : ℕ) : exp (8*τ*n) ≤ box n := by
  rw [← expo]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

set_option maxHeartbeats 4000000 in
lemma Fit.round (h : Fit E n P x (w*n) (b*n) (8*τ*n) (-19*w*n))
    (h0 : ∀ j, Close ((p+3)*n) (f j) (x j)) (hn : 0 < n) (hw : p+3 ≤ w)
    (ht : 8*τ ≤ log 2) (hk : exp (b*n) ≤ box (k*n))
    (hu : ∀ y, Outputs E n P y → ∀ j, |(y j:ℝ)| ≤ box (L*n)) :
    Approx E n P f (p*n+1) ((p+L+k+4)*n) (exp (8*τ*n)) := by
  obtain ⟨I,F,u,y,hi,he,hv,ho⟩ := h
  have q : (p+3)*n ≤ w*n := Nat.mul_le_mul_right n hw
  have e : -19*w*(n:ℝ) ≤ -(↑((p+3)*n):ℝ) := by
    have v : (↑((p+3)*n):ℝ) ≤ (w:ℝ)*n := by exact_mod_cast q
    linarith only [v,show 0 ≤ (w:ℝ)*n by positivity]
  have z := Approx.from_real (a:=p*n+1) (f:=f) (u:=u) (v:=y)
    (show (Fintype.card I:ℝ) ≤ exp (8*τ*n) from hi) (terms_bits ht n)
    (fun i => (he i).trans hk) hv (fun i => hu _ (hv i))
    (fun j => merge (by rw [Nat.add_mul];omega) (h0 j) ((ho j).close e q))
  exact z.weaken (Finset.Subset.refl _) le_rfl (by simp only [Nat.add_mul];omega) le_rfl

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Dyad Filter
open scoped Pointwise
variable {S X Y I : Type} {P : Board S X} {Q : Board S Y} {H : Graded S}
    {D E : Finset (ℕ × Tile S)} {n a w m d : ℕ} {b r t s g v : ℝ}
    {x y : X → ℝ} [Finite X] [Finite Y]
variable {p c L k : ℕ} {τ ε : ℝ} {f : X → ℤ} {A C : Menu S}
variable {G : Finset (ℕ × Tile S)}

def Works (D E : Finset (ℕ × Tile S)) (p c : ℕ) (τ : ℝ) :=
  ∀ᶠ n : ℕ in atTop, Run D E n (p*n) (c*n) (exp (τ*n))

set_option maxHeartbeats 4000000 in
lemma Refit.apply (h : Refit E G w c b τ) (hd : FitsWord D d)
    (q : Works D E (p+3) c τ) (hg : Affordable G C)
    (hw : p+3 ≤ w) (hs : d ≤ w) (ht : 8*τ ≤ log 2) (hu : τ ≤ 1) (hx : 0 < τ) :
    ∃ j : ℕ, ∀ᶠ n : ℕ in atTop, Run D G n (p*n+1) (j*n) (exp (8*τ*n)) := by
  obtain ⟨A,hA⟩ := hg.funded
  obtain ⟨L,hL⟩ := hA.output_bound
  obtain ⟨k,hk⟩ := rate_bound b
  refine ⟨p+L+k+4,?_⟩
  filter_upwards [h,q,eventually_gt_atTop 0] with n hn qn hp
  apply run_of_packs (Real.one_le_exp (by positivity))
  intro U he
  have hU := hd.word he
  rw [dim_make] at hU
  have hm := hU.trans ((Dyad.mono (Nat.mul_le_mul_right n hs)).trans (size_bits w n))
  obtain ⟨I,F,u,x,t,j,z,o⟩ := qn _ _ _ (outputs_pack.mpr he)
  have a (i : I) := hn _ U.B (x i) (u i) hm (z i) ((j i).1.trans (size_bits c n))
  have v := Fit.sum (show Terms I (τ*n) from t) a
  have e : τ ≤ (w:ℝ) := hu.trans (by exact_mod_cast (show 1 ≤ w by omega))
  have l : τ*n + -20*w*n ≤ -19*w*(n:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) n)]
  exact (v.enlarge le_rfl (le_of_eq (by ring : τ*n+7*τ*n = 8*τ*n)) l).round
    o hp hw ht (hk n) (fun _ k => hL k)

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Dyad Filter
open scoped Pointwise
variable {S X Y I : Type} {P : Board S X} {Q : Board S Y} {H : Graded S}
    {D E : Finset (ℕ × Tile S)} {n a w m d : ℕ} {b r t s g v : ℝ}
    {x y : X → ℝ} [Finite X] [Finite Y]
variable {p c L k : ℕ} {τ ε : ℝ} {f : X → ℤ} {A C : Menu S}
variable {G : Finset (ℕ × Tile S)}

set_option maxHeartbeats 4000000 in
lemma use_affordable (h : ∀ᶠ n : ℕ in atTop, Run D G n (p*n+1) (k*n) (exp (8*τ*n)))
    (hg : Affordable G C) (ht : 8*τ ≤ log 2) (hx : 0 < τ) (he : 9*τ ≤ ε) :
    Prepared D C ε p := by
  obtain ⟨E,hE,b,hb⟩ := hg.prepared hx (p+k+2)
  refine ⟨E,hE,k+b,?_⟩
  filter_upwards [h,hb,eventually_ge_atTop 1] with n hn q hp X _ P f u
  have a : p*n+1+n+k*n ≤ (p+k+2)*n := by rw [Nat.add_mul,Nat.add_mul];omega
  have y := (hn _ P f u).sub (s:=exp (τ*n)) (c:=b*n) (terms_bits ht n)
    (Real.exp_pos _).le (fun v t => (q _ P v t).weaken (Finset.Subset.refl _) a le_rfl le_rfl)
  rw [Nat.add_mul]
  refine y.weaken (Finset.Subset.refl E) le_rfl le_rfl ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) n)]

set_option maxHeartbeats 4000000 in
lemma allowance (he : 0 < ε) :
    ∃ τ, 0 < τ ∧ τ ≤ 1 ∧ 8*τ ≤ log 2 ∧ 9*τ ≤ ε := by
  let τ := min (ε/9) (log 2/8)
  have l : τ ≤ ε/9 := min_le_left ..
  have r : τ ≤ log 2/8 := min_le_right ..
  exact ⟨τ,lt_min (by positivity) (div_pos (Real.log_pos (by norm_num)) (by norm_num)),
    by linarith [Real.log_two_lt_d9],by linarith,by linarith⟩

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Dyad Filter
open scoped Pointwise
variable {S X Y I : Type} {P : Board S X} {Q : Board S Y} {H : Graded S}
    {D E : Finset (ℕ × Tile S)} {n a w m d : ℕ} {b r t s g v : ℝ}
    {x y : X → ℝ} [Finite X] [Finite Y]
variable {p c L k : ℕ} {τ ε : ℝ} {f : X → ℤ} {A C : Menu S}
variable {G : Finset (ℕ × Tile S)}

set_option maxHeartbeats 4000000 in
lemma first_comparison {T : Type} {i : S → T} {r : T → S} {B : Menu T}
    (e : Function.LeftInverse r i) (h : Sim (Menu.send i A) B) (q : Valid D A)
    (ht : 0 < τ) (p : ℕ) :
    ∃ E, (∀ v ∈ E, Available i B v) ∧ ∃ c, Works D E p c τ := by
  obtain ⟨F,hF,c,z⟩ := h _ (q.send i) _ ht p
  refine ⟨returns i r F,?_,c,?_⟩
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨k,t⟩ := Finset.mem_filter.mp hw
    refine ⟨(hF _ k).1,?_⟩
    change Menu.Gives (B^w.1) (Tile.send i (Tile.send r w.2))
    rw [t.restore e]
    exact (hF _ k).2
  filter_upwards [z] with n hn
  refine run_of_packs (Real.one_le_exp (by positivity)) (fun U hu => ?_)
  have w : Outputs (sent i D) n (U.send i).B (U.send i).x := outputs_pack.mpr (hu.send i)
  exact Approx.unsend (U:=U) (f:=i) (hn _ _ _ w) (fun _ hw => hw.returned e)

end Ledger.Lift

end
end

section
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

open Lift

set_option maxHeartbeats 4000000 in
theorem trace_transfer : TraceTransfer := by
  intro S R i r e g A C B D p d w ε h u q f hw he
  obtain ⟨τ,ht,ht',hs,hε⟩ := allowance he
  obtain ⟨E,hE,c,v⟩ := first_comparison e h q ht (p+3)
  obtain ⟨K,k⟩ := Lift.ready u hE
  obtain ⟨G,hG,b,t⟩ := k.refit (by omega : 0 < w) ht ht' (Nat.cast_nonneg (α:=ℝ) c)
  obtain ⟨j,hj⟩ := t.apply f v hG (by omega) (by omega) hs ht' ht
  exact use_affordable hj hG hs ht hε

end Ledger

end
end

section
namespace Ledger.Fork
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} {p q : Tariff S} {T : Pack S} (f : Fork p T) {n : ℕ}

def grade (j : Fin (n+1)) : ℤ := (f.b:ℤ)*j.val - n

def part (j : Fin (n+1)) : (Fin n → T.X) → ℤ :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin n → Bool => indexOfWord u = j), strand f.E f.Z u

set_option maxHeartbeats 4000000 in
lemma assemble (n : ℕ) : (↑(f.m^n):ℤ) • tpow T.x n = ∑ j : Fin (n+1), f.part j := by
  rw [Nat.cast_pow,← tpow_scale,f.split,strand_sum]
  exact (Finset.sum_fiberwise _ indexOfWord _).symm

set_option maxHeartbeats 4000000 in
lemma part_size (j : Fin (n+1)) :
    Arch (f.part j) (log (f.m^n:ℕ) + n*(-90:ℝ) + f.gamma*f.grade j) := by
  let a := n * (log f.m - 100:ℝ) + f.gamma*f.grade j
  refine (Arch.sum (a:=a) (v:=strand f.E f.Z) ?_ (card_bound _)).mono ?_
  · intro u hu
    have e : counts u = j.val := congrArg Fin.val (Finset.mem_filter.mp hu).2
    apply (word_arch f.normE f.normZ u).mono
    unfold a grade charge
    rw [e]
    push_cast
    exact le_of_eq (by ring)
  unfold a
  rw [Nat.cast_pow,Real.log_pow]
  have l := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  linarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg n),Nat.cast_nonneg (α:=ℝ) n]

set_option maxHeartbeats 4000000 in
lemma part_cost (j : Fin (n+1)) {c μ : ℝ}
    (he : q.val T.B f.E ≤ ↑(c - q.tile (flag f.D) + μ))
    (hz : q.val T.B f.Z ≤ ↑(c - q.tile (flag f.D) - μ*(f.b-1:ℝ))) :
    q.val (T.B.pow n) (f.part j) ≤ ↑(n*c - μ*f.grade j) := by
  let a := n * (c - q.tile (flag f.D)) - μ*f.grade j
  apply le_trans (q.book.sum (a:=a) (v:=strand f.E f.Z) f.active
    ((T.B.supp_pow n).trans f.covered) ?_ (card_log_bound _))
  · change (↑(a + q.width f.D * (n*log 2)) : WithBot ℝ) ≤ _
    unfold a
    rw [q.flag_fee]
    exact WithBot.coe_le_coe.mpr (le_of_eq (by ring))
  intro u hu
  have e : counts u = j.val := congrArg Fin.val (Finset.mem_filter.mp hu).2
  apply le_trans (q.book.by_letter u he hz)
  apply WithBot.coe_le_coe.mpr
  unfold charge a grade
  rw [e]
  push_cast
  exact le_of_eq (by ring)

end
end Ledger.Fork
end

section
namespace Ledger.Fork
noncomputable section
open Classical
open Real (log exp)

variable {I : Type 1} {S R : Type} {U V : Pack S} {x y : Tile S}
    {w : I → Tariff S} {c e : I → ℝ} {μ : I → ℝ} {γ a b : ℝ} {n m k l : ℕ}
variable {p q : Tariff S} {T : Pack S} (f : Fork p T)

def Reads (q : Tariff S) (c μ : ℝ) : Prop :=
  q.val T.B f.E ≤ ↑(c - q.tile (flag f.D) + μ) ∧
  q.val T.B f.Z ≤ ↑(c - q.tile (flag f.D) - μ*(f.b-1:ℝ))

def probes : Finset (Pack S) :=
  {Pack.letter T.B f.error,Pack.letter T.B f.main,(flag f.D).read}

set_option maxHeartbeats 4000000 in
lemma free (v : Tariff R) (r : R) :
    f.Reads (v.pull (fun _ => r)) 0 0 := by
  have eq := v.at_one_site r (flag f.D).read
  rw [Tariff.cost,Tile.make_read] at eq
  simp [Reads,eq,Tariff.live _ _ f.error,Tariff.live _ _ f.main,v.at_one_site]

set_option maxHeartbeats 4000000 in
lemma read_of_probes (h : ∀ W ∈ f.probes, a*q.cost W ≤ p.cost W + 1) (ha : 0 < a) :
    f.Reads q ((p.cost T-7)/a) (f.beta/a) := by
  have l := h (flag f.D).read (by simp [probes])
  simp only [Tariff.cost,Tile.make_read] at l
  have e := f.feeE
  have z := f.feeZ
  rw [p.live _ f.error,WithBot.coe_le_coe] at e
  rw [p.live _ f.main,WithBot.coe_le_coe] at z
  unfold Reads
  rw [q.live _ f.error,q.live _ f.main,WithBot.coe_le_coe,WithBot.coe_le_coe]
  have d := h (Pack.letter T.B f.error) (by simp [probes])
  have g := h (Pack.letter T.B f.main) (by simp [probes])
  constructor
  · field_simp
    linarith only [d,l,e]
  field_simp
  linarith only [g,l,z]

set_option maxHeartbeats 4000000 in
lemma shred (h : ∀ i, f.Reads (w i) (c i) (μ i)) :
    Shred w μ f.gamma (Tile.make T) c (-90) 1 := by
  refine ⟨T,rfl,fun i => by simpa using f.even i,1,fun n =>
    ⟨⟨Fin (n+1),by simp,f.m^n,pow_pos f.pos _,f.part,f.grade,
      f.assemble n,fun j i => f.part_cost j (h i).1 (h i).2,f.part_size⟩⟩⟩

end
end Ledger.Fork
end

section
namespace Ledger.Smooth.Layout
noncomputable section
open Classical
open Real (log exp)

open Menu
open scoped Pointwise
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E} {T : Pack E}
    {S : Type} {j m A : ℕ} {l : Layout p T} {q : Tariff S}
    {i : E → S} {f : Fork p T} {b : l.Choice A}

abbrev liftSite (i : E → S) : E ⊕ Grid → S ⊕ Grid := Sum.map i id

structure Offer (f : Fork p T) (b : l.Choice A) (j : ℕ) (i : E → S) (q : Tariff S) where
  z : Tariff (S ⊕ Grid)
  s : ℝ
  pos : 0 < s
  scale : z.pull Sum.inl = q.scale s pos.le
  μ : ℝ
  nn : 0 ≤ μ
  a : ℝ
  labels : ∀ x : l.Origins j, f.Reads
    ((z.pull (liftSite i)).pull (l.stamp (atGrid x))) a μ
  cover : b.k * ((((l.H*j:ℕ):ℝ)^2)*a +
    (A*j:ℕ) * (z.pull (liftSite i)).tile (l.tether j)) + j * (s * (q.pull i) b.C)
        ≤ j * (s * (q.pull i) b.Y)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
set_option maxHeartbeats 4000000 in
lemma recover (z : Tariff (S ⊕ Grid)) (i : E → S) :
    (z.pull (liftSite i)).pull Sum.inl = (z.pull Sum.inl).pull i := by
  rw [Tariff.pull_twice,Tariff.pull_twice]
  rfl

set_option maxHeartbeats 4000000 in
lemma far (f : Fork p T) (j : ℕ)
    (h : (q.pull i) b.C + b.k * (q.pull i) (just l.loose ^ A) ≤ (q.pull i) b.Y) :
    Nonempty (Offer f b j i q) := by
  let z := q.pull (Sum.elim id (fun _ : Grid => i 0))
  have e : z.pull (liftSite i) = (q.pull i).pull (Sum.elim id (fun _ : Grid => 0)) := by
    unfold z
    rw [Tariff.pull_twice,Tariff.pull_twice]
    congr 1
    funext t
    cases t <;> rfl
  refine ⟨⟨z,1,one_pos,?_,0,le_rfl,0,?_,?_⟩⟩
  · unfold z
    rw [Tariff.pull_twice]
    apply Tariff.ext
    intro B
    change (q.pull id) B = 1*q B
    simp
  · intro x
    rw [e,Tariff.pull_twice]
    exact f.free (q.pull i) 0
  rw [e]
  rw [Tariff.power] at h
  push_cast
  have g := l.collapse_tether (q.pull i) j
  change (q.pull i) b.C + b.k * (A * (q.pull i).tile l.loose) ≤ _ at h
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg j),
    mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (b.k:ℝ)*A*j)]

end
end Ledger.Smooth.Layout
end

section
namespace Ledger.Smooth.Layout
noncomputable section
open Classical
open Real (log exp)

open Menu
open scoped Pointwise
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E} {T : Pack E}
    {S : Type} {j m A : ℕ} {l : Layout p T} {q : Tariff S}
    {i : E → S} {f : Fork p T} {b : l.Choice A}

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 4000000 in
lemma fee_slack (l : Layout p T) (hj : 0 < j) :
    ((↑(l.H*j):ℝ)^2)*((p.cost T-7)/j) ≤ (j:ℝ)*(l.Rate-2) := by
  have h : (1:ℝ) ≤ l.H := by exact_mod_cast l.side.1
  unfold Rate
  rw [Nat.cast_mul,mul_pow,mul_assoc, sq (j:ℝ),mul_assoc, mul_div_cancel₀ _
    (by exact_mod_cast hj.ne' : (j:ℝ) ≠ 0)]
  linarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) h) (Nat.cast_nonneg j),
    Nat.cast_nonneg (α:=ℝ) j]

set_option maxHeartbeats 4000000 in
lemma near (hp : Least p) (hf : f.probes ⊆ l.d.tests) (hm : 0 < m) {s : ℝ} (hs : 0 < s)
    (h : l.Ready ((q.pull i).scale s hs.le))
    (e : s*(q.pull i) b.C + b.k*(s*(q.pull i) (just l.reserve ^ A) + l.Rate - 2)
        ≤ s*(q.pull i) b.Y) : Nonempty (Offer f b (l.a*m) i q) := by
  let j := l.a*m
  have hj : 0 < j := Nat.mul_pos l.groups.pos hm
  obtain ⟨z,hz,v⟩ := l.extend (w:=q.scale s hs.le) (i:=i) hp hm h
  refine ⟨⟨z,s,hs,hz,f.beta/j,div_nonneg f.paid (by positivity),
    (p.cost T-7)/j,fun x => f.read_of_probes (fun W hW => v.cost x W (hf hW))
      (by exact_mod_cast hj),?_⟩⟩
  have t := v.panels
  rw [recover,hz] at t
  change (z.pull (liftSite i)).tile (l.tether j) ≤ s*(q.pull i).tile l.reserve at t
  rw [Tariff.power] at e
  change s*(q.pull i) b.C + b.k*(s*(A*(q.pull i).tile l.reserve) + l.Rate - 2)
    ≤ s*(q.pull i) b.Y at e
  rw [Nat.cast_mul A]
  linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg j),
    mul_le_mul_of_nonneg_left (l.fee_slack hj) (Nat.cast_nonneg b.k),
    mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (b.k:ℝ)*A*j)]

set_option maxHeartbeats 4000000 in
theorem supply_offer (hp : Least p) (hf : f.probes ⊆ l.d.tests) (hm : 0 < m) (b : l.Choice A)
    (i : E → S) (q : Tariff S) : Nonempty (Offer f b (l.a*m) i q) := by
  rcases b.bounds (q.pull i) with ⟨_,h⟩|⟨_,hs,u,_,k⟩
  · exact far f _ h
  exact near hp hf hm hs u k

end
end Ledger.Smooth.Layout
end

section
noncomputable section
open Classical
namespace Ledger.Smooth.Layout
open Real (log exp)

open Menu
open scoped Pointwise
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E} {T : Pack E}
    {S : Type} {j m A : ℕ} {l : Layout p T} {q : Tariff S}
    {i : E → S} {f : Fork p T} {b : l.Choice A}
    (o : ∀ q : Tariff S, Offer f b j i q)

def deals : Stretch (Sum.inl (α:=S) (β:=Grid)) where
  z q := (o q).z
  s q := (o q).s
  pos q := (o q).pos
  scale q := (o q).scale
  μ q := (o q).μ
  nn q := (o q).nn
  γ := f.gamma
  damp := f.damp

abbrev localPrices (q : Tariff S) := (o q).z.pull (liftSite i)

set_option maxHeartbeats 4000000 in
lemma cells_shred :
    Shred (localPrices o) (deals o).μ f.gamma (l.cells j)
      (fun q => (((l.H*j:ℕ):ℝ)^2)*(o q).a) ((((l.H*j:ℕ):ℝ)^2)*(-90)) ((l.H*j)^2) := by
  have each (x : l.Origins j) : Shred (localPrices o) (deals o).μ f.gamma
      (Tile.send (l.stamp (atGrid x)) (Tile.make T)) (fun q => (o q).a) (-90) 1 :=
    Shred.send _ (f.shred (fun q => (o q).labels x))
  have e := Shred.prod Finset.univ (fun x _ => each x)
  have z : Fintype.card (l.Origins j) = (l.H*j)^2 := by simp [Origins,Box,sq]
  simp only [Finset.card_univ,z,Nat.cast_pow,mul_one] at e
  exact e

set_option maxHeartbeats 4000000 in
lemma tether_shred :
    Shred (localPrices o) (deals o).μ f.gamma (l.tether j)
      (fun q => (localPrices o q).tile (l.tether j)) l.centers.card 0 :=
  Shred.flags _ _ (fun c _ => l.occupied j c)

def rate (l : Layout p T) (A j : ℕ) (b : l.Choice A) (a : ℝ) :=
  (b.k:ℝ) * ((((l.H*j:ℕ):ℝ)^2)*(-90) + ((A*j:ℕ):ℝ)*l.centers.card) + j*a

end Ledger.Smooth.Layout

end
end

section
noncomputable section
open Classical
namespace Ledger.Smooth.Layout
open Real (log exp)

open Menu
open scoped Pointwise
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E} {T : Pack E}
    {S : Type} {j m A : ℕ} {l : Layout p T} {q : Tariff S}
    {i : E → S} {f : Fork p T} {b : l.Choice A}
    (o : ∀ q : Tariff S, Offer f b j i q)

set_option maxHeartbeats 4000000 in
lemma supply_backed {a : ℝ} (h : b.C.Limited a) :
    Backed (deals o) (send (liftSite i) (l.supply b j)) ((send i b.Y)^j)
      (l.rate A j b a) (b.k*(l.H*j)^2) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,u,hu,rfl⟩ := mem_mul.mp hy
  rw [← map_pow,just_val,Finset.mem_singleton] at hv
  subst v
  have e := (cells_shred o).mul ((tether_shred o).power (A*j))
  have d := (e.power b.k).mul
    (Shred.sent (w:=localPrices o) (μ:=(deals o).μ) (γ:=f.gamma) Sum.inl h hu)
  apply Shred.send
  refine d.mono ?_ le_rfl (by simp)
  intro q
  simp only [Pi.add_apply,Tariff.power,localPrices,recover,(o q).scale]
  change _ ≤ (o q).s * ((j:ℝ) * (q.pull i) b.Y)
  rw [mul_left_comm (o q).s]
  exact (o q).cover

end Ledger.Smooth.Layout

end
end

section
noncomputable section
open Classical
namespace Ledger.Smooth.Layout
open Real (log exp)

open Menu
open scoped Pointwise
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E} {T : Pack E}
    {S : Type} {j m A : ℕ} {l : Layout p T} {q : Tariff S}
    {i : E → S} {f : Fork p T} {b : l.Choice A}
    (o : ∀ q : Tariff S, Offer f b j i q)

open Filter

def widthAt (l : Layout p T) (b : l.Choice A) (j : ℕ) := b.k*(l.H*j)^2

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 4000000 in
lemma wide_enough (b : l.Choice A) (j : ℕ) : j*j ≤ l.widthAt b j := by
  have e := Nat.le_mul_of_pos_left j l.side.1
  rw [widthAt,sq]
  exact (Nat.mul_le_mul e e).trans (Nat.le_mul_of_pos_left _ b.pos)

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 4000000 in
lemma room (b : l.Choice A) (k K : ℕ) (a c : ℝ) (hc : 0 ≤ c) :
    ∃ j m : ℕ, 0 < j ∧ 0 < m ∧ j = l.a*m ∧
      K*(j*k) ≤ l.widthAt b j ∧ l.rate A j b a ≤ 0 ∧
        ((j*k:ℕ):ℝ)*c + l.rate A j b a ≤ -32 * l.widthAt b j := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (↑(K*k+1):ℝ)
    ((k:ℝ)*c + b.k*A*l.centers.card + a))
  let j := l.a*m
  have e : K*k+1 ≤ m := by exact_mod_cast ((le_max_left ..).trans hm.le)
  have h : m ≤ j := Nat.le_mul_of_pos_left _ l.groups.pos
  have r : K*(j*k) ≤ l.widthAt b j := by
    rw [Nat.mul_left_comm]
    exact (Nat.mul_le_mul_left j (show K*k ≤ j by omega)).trans (wide_enough b j)
  have t : (k:ℝ)*c + b.k*A*l.centers.card + a ≤ j :=
    (le_max_right _ _).trans (hm.le.trans (Nat.cast_le.mpr h))
  have q : (j:ℝ)*j ≤ l.widthAt b j := by exact_mod_cast wide_enough b j
  have w : ((j*k:ℕ):ℝ)*c + l.rate A j b a ≤ -32 * l.widthAt b j := by
    unfold rate widthAt at *
    push_cast at q ⊢
    linarith only [q,mul_le_mul_of_nonneg_right t (Nat.cast_nonneg j),mul_self_nonneg (j:ℝ)]
  refine ⟨j,m,by omega,by omega,rfl,r,?_,w⟩
  linarith only [w,Nat.cast_nonneg (α:=ℝ) (l.widthAt b j),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (j*k)) hc]

end Ledger.Smooth.Layout

end
end

section
noncomputable section
open Classical
namespace Ledger.Smooth.Layout
open Real (log exp)

open Menu
open scoped Pointwise
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E} {T : Pack E}
    {S : Type} {j m A : ℕ} {l : Layout p T} {q : Tariff S}
    {i : E → S} {f : Fork p T} {b : l.Choice A}
    (o : ∀ q : Tariff S, Offer f b j i q)

set_option maxHeartbeats 4000000 in
lemma input_order (hp : Least p) (ha : l.Rate ≤ A*l.margin) (b : l.Choice A)
    (hj : 0 < j) (i : E → S) :
    Compare (send Sum.inl ((send i b.D)^j)) (send (liftSite i) (l.supply b j)) := by
  have t : Compare (send (liftSite i) (send Sum.inl (b.D^j)))
      (send (liftSite i) (l.supply b j)) :=
    Compare.send (l.comparison hp ha b hj) (liftSite i)
  rw [send_send] at t
  rw [← map_pow,send_send]
  intro R _ _ u X Y
  exact t u X Y

set_option maxHeartbeats 4000000 in
lemma forcing (h : TraceTransfer) (hp : Least p) (hf : f.probes ⊆ l.d.tests)
    (ha : l.Rate ≤ A*l.margin) (b : l.Choice A) : Compare b.D b.Y := by
  intro S _ _ i U V
  apply Sim.of_batches
  intro D hD ε hε a
  obtain ⟨d,hd⟩ := hD.dim_bound
  obtain ⟨k,hk,cost⟩ := extra_cost (send i b.Y) U V (half_pos hε)
  obtain ⟨c,_,hc⟩ := limit_exists b.C
  obtain ⟨u,hu,hU⟩ := limit_exists U
  obtain ⟨v,_,hV⟩ := limit_exists V
  have hU' : U.Limited (max u v) := fun x hx => (hU x hx).mono (le_max_left ..)
  have hV' : V.Limited (max u v) := fun x hx => (hV x hx).mono (le_max_right ..)
  obtain ⟨j,m,hj,hm,rfl,hw,hr,hg⟩ :=
    room b k (32*(a+d+2)) c (max u v) (hu.trans (le_max_left ..))
  let offers := fun q : Tariff S => (supply_offer hp hf hm b i q).some
  have e := (supply_backed offers hc).extra_run (k:=k) hU' hV' hr
  have t := Compare.everywhere (extra_compare (k:=k) (input_order hp ha b hj i) (U:=U) (V:=V))
  have back : Function.LeftInverse (Sum.elim id (fun _ : Grid => i 0)) Sum.inl := fun _ => rfl
  exact h.batch (deals offers) back hD hd (group_raise _ _ _ _) t
    (e.weaken (fun _ => le_rfl) hg le_rfl) (cost _) (Nat.mul_pos hj hk) hε hw

end Ledger.Smooth.Layout

end
end

section
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

open Smooth

set_option maxHeartbeats 4000000 in
theorem TraceTransfer.test (h : TraceTransfer) : RealTest := by
  intro d p hp
  by_contra bad
  obtain ⟨T,⟨f⟩⟩ := failed_test bad
  obtain ⟨l,hl⟩ := layout d hp T f.probes
  obtain ⟨A,hA⟩ := exists_nat_gt (l.Rate / l.margin)
  obtain ⟨b⟩ := l.choose_gate f.large A
  exact b.separate.not_ge (p.order
    (Layout.forcing h hp hl ((div_lt_iff₀ l.margin_pos).mp hA).le b))

end Ledger

end
end

section
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

set_option maxHeartbeats 4000000 in
theorem real_test_independent :
    ∀ (d : Stage) (p : Tariff d.E), Least p → Tested p.book :=
  trace_transfer.test

end Ledger

end
end

section
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}

abbrev Site := Fin 4
abbrev Label (n : ℕ) := Fin (2^n)
abbrev Table (X K : Type) (u v : ℕ) := X → Label u → Label v → K

def value [CommSemiring K] (A B C D : Table X K u v) (x : X) : K :=
  ∑ i, ∑ j, ∑ a, ∑ b, A x i b * B x i a * C x j a * D x j b

def Local (P : Board Site X) (s : Site) (A : Table X K u v) :=
  ∀ i a, P.At s (fun x => A x i a)

def Fits (A : Table X ℤ u v) (c : ℕ) := ∀ x i j, |(A x i j : ℝ)| ≤ box c

def Has (P : Board Site X) (f : X → ℤ) (n c : ℕ) :=
  ∃ (u v : ℕ) (_ : u+v = n) (d : ℕ) (_ : 0 < d) (_ : (d:ℝ) ≤ box c)
    (A B C D : Table X ℤ u v),
    Local P 0 A ∧ Local P 1 B ∧ Local P 2 C ∧ Local P 3 D ∧
    Fits A c ∧ Fits B c ∧ Fits C c ∧ Fits D c ∧
    ∀ x, (d:ℤ) * f x = value A B C D x

def Supported (x : Tile Site) (n c : ℕ) := Has x.read.B x.read.x n c

def split (u v : ℕ) : Label (u+v) ≃ Label u × Label v :=
  Fintype.equivOfCardEq (by simp [Label,pow_add])

set_option maxHeartbeats 4000000 in
lemma fuse [CommSemiring K] (f : Label u → K) (g : Label v → K) :
    (∑ i, f i) * ∑ j, g j =
      ∑ k, f ((split u v k).1) * g ((split u v k).2) := by
  rw [← Equiv.sum_comp (split u v).symm]
  simp only [Equiv.apply_symm_apply,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

def join [Mul K] (A : Table X K u v) (A' : Table Y K i j) : Table (X × Y) K (u+i) (v+j) :=
  fun x r s => A x.1 (split u i r).1 (split v j s).1 * A' x.2 (split u i r).2 (split v j s).2

set_option maxHeartbeats 4000000 in
lemma product [CommSemiring K] (A B C D : Table X K u v) (A' B' C' D' : Table Y K i j)
    (x : X × Y) :
    value (join A A') (join B B') (join C C') (join D D') x =
      value A B C D x.1 * value A' B' C' D' x.2 := by
  unfold value
  simp only [fuse]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  unfold join
  ac_rfl

end
end Ledger.Square
end

section
namespace Dyad
noncomputable section
open Classical
open Real (log exp)

variable {b c m h n : ℕ} {x : ℝ} {d : ℕ}

set_option maxHeartbeats 4000000 in
lemma cleared_coefficient (hx : |x| ≤ box b) (hd : 0 < d) (hb : (d:ℝ) ≤ box c)
    (e : m+c+h+b+1 ≤ n) : ∃ z : ℤ, |(z:ℝ)| ≤ box (n+n) ∧
    ∀ y : ℝ, |y| ≤ box h → Close m (x*y) (z*(d*y)/box n) := by
  have l : (1:ℝ) ≤ d := by exact_mod_cast hd
  have p : (0:ℝ) < d := zero_lt_one.trans_le l
  have g : |x/(d:ℝ)| ≤ box b := by
    rw [abs_div,abs_of_pos p]
    exact (div_le_self (abs_nonneg _) l).trans hx
  obtain ⟨u,hs,k⟩ := round _ (m+c+h) g
  obtain ⟨q,z,hz⟩ := hs.mono e
  refine ⟨z,?_,fun y hy => ⟨0,?_⟩⟩
  · rw [← hz,abs_mul,abs_of_pos (pos n),add]
    exact mul_le_mul_of_nonneg_left q (pos n).le
  have v := mul_le_mul (mul_le_mul k (show |(d:ℝ)| ≤ box c by rwa [abs_of_pos p])
    (abs_nonneg _) (inv_pos.mpr (pos _)).le) hy (abs_nonneg _) (by have := pos (m+c+h);have := pos c;positivity)
  rw [Int.cast_zero,mul_zero,sub_zero,← hz,
    show x*y - box n*u*(d*y)/box n = (x/d-u)*d*y by have := pos n;field_simp,abs_mul,abs_mul]
  refine v.trans_eq ?_
  rw [add,add]
  have := pos m
  have := pos c
  have := pos h
  field_simp

end
end Dyad
end

section
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}
variable {P : Board Site X} {Q : Board Site Y} {f : X → ℤ} {g : Y → ℤ} {s : Site}
    {A : Table X ℤ u v} {A' : Table Y ℤ i j} {U V : Pack Site}

set_option maxHeartbeats 4000000 in
lemma Local.joined (h : Local P s A) (h' : Local Q s A') :
    Local (P.prod Q) s (join A A') := by
  intro a b x y e
  simp only [join]
  exact congrArg₂ (· * ·) (h _ _ _ _ e.1) (h' _ _ _ _ e.2)

set_option maxHeartbeats 4000000 in
lemma Fits.joined (h : Fits A c) (h' : Fits A' b) : Fits (join A A') (c+b) := by
  intro x a d
  rw [join,Int.cast_mul,abs_mul,Dyad.add]
  exact mul_le_mul (h ..) (h' ..) (abs_nonneg _) (pos _).le

set_option maxHeartbeats 4000000 in
lemma Fits.mono (h : Fits A c) (e : c ≤ b) : Fits A b := fun _ _ _ => (h ..).trans (Dyad.mono e)

set_option maxHeartbeats 4000000 in
lemma Has.mono (h : Has P f n c) (e : c ≤ b) : Has P f n b := by
  obtain ⟨u,v,k,d,hd,hb,A,B,C,D,a,g,l,r,m,f,z,w,y⟩ := h
  exact ⟨u,v,k,d,hd,hb.trans (Dyad.mono e),A,B,C,D,a,g,l,r,m.mono e,f.mono e,z.mono e,w.mono e,y⟩

set_option maxHeartbeats 4000000 in
lemma Has.prod (h : Has P f n c) (t : Has Q g m b) :
    Has (P.prod Q) (tmul f g) (n+m) (c+b) := by
  obtain ⟨u,v,k,d,hd,hb,A,B,C,D,a,a',l,l',i₁,i₂,i₃,i₄,x⟩ := h
  obtain ⟨u',v',k',d',hd',hb',F,G,H,I,r,r',s,s',j₁,j₂,j₃,j₄,y⟩ := t
  refine ⟨u+u',v+v',by omega,d*d',Nat.mul_pos hd hd',by
    rw [Nat.cast_mul,Dyad.add]
    exact mul_le_mul hb hb' (by positivity) (pos _).le,_,_,_,_,a.joined r,a'.joined r',
    l.joined s,l'.joined s',i₁.joined j₁,i₂.joined j₂,i₃.joined j₃,i₄.joined j₄,?_⟩
  intro z
  rw [product,← x,← y,tmul_apply,Nat.cast_mul]
  ring

set_option maxHeartbeats 4000000 in
lemma Has.back (h : Has P f n c) {e : Y → X} (he : Q.Local P e)
    (eq : ∀ i, g i = f (e i)) : Has Q g n c := by
  obtain ⟨u,v,k,d,hd,hb,A,B,C,D,a,w,l,r,i,j,m,t,z⟩ := h
  have a₁ {F : Table X ℤ u v} {s : Site} (q : Local P s F) :
      Local Q s (F ∘ e) := fun _ _ _ _ h => q _ _ _ _ (he _ h)
  have a₂ {F : Table X ℤ u v} (q : Fits F c) : Fits (F ∘ e) c := fun _ _ _ => q .. 
  refine ⟨u,v,k,d,hd,hb,_,_,_,_,a₁ a,a₁ w,a₁ l,a₁ r,a₂ i,a₂ j,a₂ m,a₂ t,fun y => ?_⟩
  rw [eq]
  exact z _

end
end Ledger.Square
end

section
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}
variable {P : Board Site X} {Q : Board Site Y} {f : X → ℤ} {g : Y → ℤ} {s : Site}
    {A : Table X ℤ u v} {A' : Table Y ℤ i j} {U V : Pack Site}
variable {x y : Tile Site} {D : Finset (ℕ × Tile Site)}

set_option maxHeartbeats 4000000 in
lemma Has.rename (h : Has U.B U.x n c) (e : Tile.make V = Tile.make U) :
    Has V.B V.x n c := by
  obtain ⟨a,l,k⟩ := Tile.make_eq.mp e
  exact h.back (e:=a) (fun s x y z => (l s x y).mp z) k

set_option maxHeartbeats 4000000 in
lemma Has.zero (P : Board Site X) (n c : ℕ) : Has P 0 n c := by
  let T : Table X ℤ n 0 := fun _ _ _ => 0
  have t (s : Site) : Local P s T := fun _ _ _ _ _ => rfl
  have u : Fits T c := fun _ _ _ => by simpa [T] using (pos c).le
  exact ⟨n,0,rfl,1,by decide,by simpa using Dyad.base c,T,T,T,T,t _,t _,t _,t _,u,u,u,u,
    fun x => by simp [value,T]⟩

set_option maxHeartbeats 4000000 in
lemma Supported.one (c : ℕ) : Supported 1 0 c := by
  let T : Table Unit ℤ 0 0 := fun _ _ _ => 1
  have t (s : Site) : Local (Pack.idle Site).B s T := fun _ _ _ _ _ => rfl
  have u : Fits T c := fun _ _ _ => by simpa [T] using Dyad.base c
  have b : Has (Pack.idle Site).B (Pack.idle Site).x 0 c := by
    refine ⟨0,0,rfl,1,by decide,by simpa using Dyad.base c,T,T,T,T,t _,t _,t _,t _,u,u,u,u,?_⟩
    intro x
    change (↑(1:ℕ):ℤ) * 1 = _
    simp [value,T,Label]
  exact b.rename (Tile.make_read _)

set_option maxHeartbeats 4000000 in
lemma Supported.mul (h : Supported x n c) (k : Supported y m b) : Supported (x*y) (n+m) (c+b) := by
  have r := Has.prod h k
  change Has (x.read.pair y.read).B (x.read.pair y.read).x _ _ at r
  exact r.rename (by simp)

set_option maxHeartbeats 4000000 in
lemma word (hc : ∀ d ∈ D, Supported d.2 d.1 (c*d.1)) (h : Word D n x) :
    Supported x n (c*n) := by
  induction h with
  | nil => exact Supported.one _
  | step _ g ih =>
    rw [Nat.mul_add]
    exact ih.mul (hc _ g)

set_option maxHeartbeats 4000000 in
lemma outputs [Finite X] (hc : ∀ d ∈ D, Supported d.2 d.1 (c*d.1)) (h : Outputs D n P f) :
    Has P f n (c*n) := by
  by_cases e : f = 0
  · rw [e]
    exact Has.zero P _ _
  let U : Pack Site := ⟨X,P,f,e⟩
  have a := word hc (h e)
  exact Has.rename (V:=U) a (Tile.make_read _).symm

end
end Ledger.Square
end

section
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}

abbrev Duo (w : ℕ) := (Label w × Label w) × (Label w × Label w)
abbrev Wires (u v : ℕ) := Duo u × Duo v
abbrev pair (a b c d : Site) (w : ℕ) : Pack Site :=
  (Pack.line a b (Label w)).pair (Pack.line c d (Label w))
abbrev supply (u v : ℕ) : Pack Site :=
  (pair 0 1 2 3 u).pair (pair 1 2 0 3 v)
def setFour (i j : Label u) (a b : Label v) : Wires u v := (((i,i),(j,j)),((a,a),(b,b)))

set_option maxHeartbeats 4000000 in
lemma collapse (f : Wires u v → ℚ) :
    (∑ x : Wires u v, (supply u v).rat x * f x) =
    ∑ i, ∑ j, ∑ a, ∑ b, f (setFour i j a b) := by
  change (∑ x : Wires u v, ((wire (Label u) ℤ x.1.1 * wire (Label u) ℤ x.1.2 *
    (wire (Label v) ℤ x.2.1 * wire (Label v) ℤ x.2.2) : ℤ) : ℚ) * f x) = _
  simp [Fintype.sum_prod_type,wire,ite_mul,mul_ite,setFour,Finset.sum_ite_irrel]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  simp

set_option maxHeartbeats 4000000 in
lemma factors {P : Board Site X} {f : X → ℚ} (h : P.Pure f) :
    ∃ A B C D : X → ℚ, P.At 0 A ∧ P.At 1 B ∧ P.At 2 C ∧ P.At 3 D ∧
      ∀ x, f x = A x * B x * C x * D x := by
  by_cases g : f = 0
  · exact ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ _ _ => rfl,
      fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ => by simp [g]⟩
  obtain ⟨z,hz⟩ := Function.ne_iff.mp g
  let a (s : Site) (x : X) := f (P.replace s z x)/f z
  have e (s : Site) : P.At s (a s) :=
    fun x y t => congrArg (fun w => f w / f z) (P.get_eq _ _ _ _ t)
  refine ⟨fun x => f z * a 0 x,a 1,a 2,a 3,fun x y k => congrArg (f z * ·) (e _ x y k),
    e _,e _,e _,fun x => ?_⟩
  have j : f x = f z * ∏ s, a s x := h.pieces hz _ x (by simp)
  rw [j,Fin.prod_univ_four]
  ring

end
end Ledger.Square
end

section
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}
variable {P : Board Site X} {Q : Board Site Y} {f : X → ℤ} {g : Y → ℤ} {s : Site}
    {A : Table X ℤ u v} {A' : Table Y ℤ i j} {U V : Pack Site}
variable [Finite X]

set_option maxHeartbeats 4000000 in
lemma clear (s : Site) (T : Table X ℚ u v) (h : Local P s T) :
    ∃ d : ℕ, 0 < d ∧ ∃ A : Table X ℤ u v, Local P s A ∧
      ∀ x i j, (A x i j : ℚ) = (d:ℚ) * T x i j := by
  let g := fun a : X × Label u × Label v => T a.1 a.2.1 a.2.2
  obtain ⟨d,a,hd,e⟩ := clearable g
  let A : Table X ℤ u v := fun x i j => a (x,i,j)
  have b (x : X) (i : Label u) (j : Label v) : (A x i j : ℚ) = (d:ℚ)* T x i j := e (x,i,j)
  refine ⟨d,hd,A,?_,b⟩
  intro i j x y r
  apply Int.cast_injective (α:=ℚ)
  exact (b x i j).trans ((congrArg ((d:ℚ) * ·) (h i j x y r)).trans (b y i j).symm)

set_option maxHeartbeats 4000000 in
lemma bounded (A : Table X ℤ u v) : ∃ c : ℕ, Fits A c := by
  let := Fintype.ofFinite X
  choose k e using fun z : X × Label u × Label v => unbounded |(A z.1 z.2.1 z.2.2:ℝ)|
  exact ⟨Finset.univ.sup k,fun x i j => (e (x,i,j)).trans
    (Dyad.mono (Finset.le_sup (f:=k) (Finset.mem_univ _)))⟩

set_option maxHeartbeats 4000000 in
lemma rational {A B C D : Table X ℚ u v}
    (ha : Local P 0 A) (hb : Local P 1 B) (hc : Local P 2 C) (hd : Local P 3 D)
    (h : ∀ x, (f x:ℚ) = value A B C D x) : ∃ c, Has P f (u+v) c := by
  obtain ⟨a,pa,T,h₁,g₁⟩ := clear _ A ha
  obtain ⟨b,pb,U,h₂,g₂⟩ := clear _ B hb
  obtain ⟨c,pc,V,h₃,g₃⟩ := clear _ C hc
  obtain ⟨d,pd,W,h₄,g₄⟩ := clear _ D hd
  obtain ⟨i,i'⟩ := bounded T
  obtain ⟨j,j'⟩ := bounded U
  obtain ⟨k,k'⟩ := bounded V
  obtain ⟨l,l'⟩ := bounded W
  obtain ⟨m,m'⟩ := unbounded ((a*b*c*d:ℕ):ℝ)
  refine ⟨i+j+k+l+m,u,v,rfl,a*b*c*d,by positivity,m'.trans (Dyad.mono (by omega)),
    T,U,V,W,h₁,h₂,h₃,h₄,i'.mono (by omega),j'.mono (by omega),k'.mono (by omega),l'.mono (by omega),?_⟩
  intro x
  apply Int.cast_injective (α:=ℚ)
  simp only [h,value,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,
    Finset.mul_sum,g₁,g₂,g₃,g₄]
  iterate 4 (apply Finset.sum_congr rfl; intro _ _)
  ring

end
end Ledger.Square
end
