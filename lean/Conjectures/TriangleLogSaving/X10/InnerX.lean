import Conjectures.TriangleLogSaving.X10.ApproxX
import Conjectures.TriangleLogSaving.X10.AnchorX
import Conjectures.TriangleLogSaving.X10.TestX

noncomputable section
namespace X10
open Finset Polynomial
open scoped Classical

def price (L d q t h G : ℕ) : ℝ :=
  2*(2*(q:ℝ)+1) * (48*((h:ℝ)/G))^t * ((L:ℝ)*4^(d+1))^(d+1) *
    (96*(2*(q:ℝ)+1))^2 * 2^(d+1)

lemma approximate (L d q t h G : ℕ) (hL : 32 ∣ L)
    (ht : d+1 ≤ t) (htq : t ≤ q) (hh : 1 ≤ h) (hhg : h ≤ G)
    (hg : q*G ≤ L/32) (hR : (q+(d+1)+4)*4^(d+1) ≤ L/32)
    (w : ℕ → ℕ → ℝ) (hw : w ∈ W d) (ε : ℝ) (he : 0 ≤ ε)
    (f : ℕ → ℕ → ℝ) (hf : ∀ a c : ℕ, ∃ p : ℝ[X], p.natDegree ≤ q ∧
      ∀ v : ℕ, f (v+a) (v+c) = p.eval (v:ℝ)+w (v+a) (v+c))
    (hb : ∀ x < L, ∀ y < L, |f x y| ≤ ε)
    (x y : ℕ) (hx : L/4 ≤ x) (hy : L/4 ≤ y)
    (hx' : x+t*h < 3*L/4) (hy' : y+t*h < 3*L/4) :
    ∃ a : ℝ[X], a.natDegree < t ∧ ∀ i ≤ t,
      |(f (x+i*h) (y+i*h) - w (x+i*h) (y+i*h)) - a.eval (i:ℝ)| ≤
        price L d q t h G * ε := by
  let v := min x y
  let a := x-v
  let c := y-v
  have hav : v+a=x := by unfold a v; omega
  have hcv : v+c=y := by unfold c v; omega
  have hv : L/4 ≤ v := le_min hx hy
  obtain ⟨p,hp,hfe⟩ := hf a c
  obtain ⟨s,hs,hclose⟩ := anchor d q L a c hL (by omega) (by omega) (ht.trans htq)
    hR p hp w hw ε he (by
      intro j ha hc
      rw [← hfe]
      exact hb _ ha _ hc)
  let B := ((L:ℝ)*4^(d+1))^(d+1) * (96*(2*(q:ℝ)+1))^2 * 2^(d+1) * ε
  have near : ∀ i : ℕ, i ≤ q →
      |(p-s).eval ((v:ℝ)+(i:ℝ)*G)| ≤ B ∧ |(p-s).eval ((v:ℝ)-(i:ℝ)*G)| ≤ B := by
    intro i hi
    have hstep := (Nat.mul_le_mul_right G hi).trans hg
    have hplus := hclose (v+i*G) (by omega) (by omega) (by omega)
    have hminus := hclose (v-i*G) (by omega) (by omega) (by omega)
    rw [Nat.cast_add,Nat.cast_mul] at hplus
    rw [Nat.cast_sub (by omega),Nat.cast_mul] at hminus
    rw [eval_sub,eval_sub]
    exact ⟨hplus,hminus⟩
  have hg0 : 0 < (G:ℝ) := by exact_mod_cast (show 0 < G by omega)
  obtain ⟨b,hb',he'⟩ := trunc_interp q t (p-s)
    ((natDegree_sub_le _ _).trans (max_le hp (hs.trans (by omega)))) (by omega) htq
    v G h B (by positivity) hg0 (by exact_mod_cast hhg) (by unfold B; positivity) near
  refine ⟨b+s.comp (C (v:ℝ) + C (h:ℝ)*X),
    lt_of_le_of_lt (natDegree_add_le _ _)
      (max_lt hb' (lt_of_le_of_lt ((Intp.shift_deg _ _).trans hs) (by omega))),?_⟩
  intro i hi
  have hpi := hfe (v+i*h)
  rw [show v+i*h+a=x+i*h by omega,show v+i*h+c=y+i*h by omega,
    Nat.cast_add,Nat.cast_mul] at hpi
  rw [hpi,add_sub_cancel_right,eval_add,eval_comp,eval_add,eval_C,eval_mul,eval_C,
    eval_X,mul_comm (h:ℝ)]
  have hres := he' i hi
  rw [eval_sub,sub_right_comm,← sub_add_eq_sub_sub] at hres
  exact hres.trans_eq (by unfold B price; ring)

lemma interior (L d q t h G : ℕ) (hl : 0 < L) (hL : 32 ∣ L)
    (ht : d+1 ≤ t) (htq : t ≤ q) (hh : 1 ≤ h) (hhg : h ≤ G)
    (hg : q*G ≤ L/32) (hR : (q+(d+1)+4)*4^(d+1) ≤ L/32)
    (hsize : 128*(L:ℝ) ≤ (2:ℝ)^d * h)
    (hbudget : (L:ℝ)^2 * price L d q t h G ≤ 1/(2:ℝ)^d)
    (E : ℕ → ℕ → ℝ) (hE : ArrayWitness L d t h E) :
    ∃ F, Inner L d q F := by
  obtain ⟨h0,h1,h2,h3⟩ := hE
  refine repaired d q L hl E h0 (le_trans ?_ h2) ?_
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg (α := ℝ) L)]
  intro f hf ε he hb
  obtain ⟨w,hw,hf⟩ := hf
  have hbound := h3 (fun x y => f x y-w x y) (price L d q t h G * ε)
    (by unfold price; positivity) (approximate L d q t h G hL ht htq hh hhg hg hR w hw ε he f hf hb)
  have hzero := h1 w hw
  unfold quad at hbound hzero ⊢
  simp only [mul_sub,sum_sub_distrib,hzero,sub_zero] at hbound
  rw [← mul_assoc] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right hbudget he)

end X10
end
