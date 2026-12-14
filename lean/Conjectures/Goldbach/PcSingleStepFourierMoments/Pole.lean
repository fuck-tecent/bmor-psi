import Conjectures.Goldbach.PcSingleStepFourierMoments.Near

noncomputable section
open Real Finset
open scoped ComplexConjugate
namespace PCMom

structure Peak (m M q d : ℕ) (U H : ℝ) (f : ℝ → ℝ) : Prop where
  pos : 0 < q
  hM : M = 0 ∨ (Odd m ∧ M ≤ m)
  un : 0 ≤ U
  hn : 0 ≤ H
  hb : H ≤ 1011/1000
  hz : M = 0 → H = 0
  per : ∀ x : ℝ, ∀ k : ℤ, f (x+k) = f x
  high : ∀ x, f x ≤ cap (val q)
  far : d ≠ 0 → ∀ (b : ℕ), 0 < b → 24*b ≤ 25*m → ∀ y : ℝ, 0 < |y| → |y| ≤ b/2 →
    f (y/b) ≤ fade d (val q) |y|
  near : ∀ (x r F Z : ℝ), M = 0 ∨ |x| ≤ 1/14 → val q ≤ r → 0 ≤ F → F ≤ G m x →
    0 ≤ Z → (M = 0 ∨ G m (x+1/2) ≤ Z) →
    f x ≤ cap r + H*((C (val q)-C r)*(F*Z)) - (C (val q)-C r)*F^2*U

theorem flipSum {b : ℕ} {f : ℝ → ℝ} (hb : 0 < b)
    (hf : ∀ x : ℝ, ∀ k : ℤ, f (x+k) = f x) (t : ℝ) :
    samples b (-t) (fun x => f (-x)) = samples b t f := by
  have h : ∀ x : ℝ, ∀ k : ℤ, f (-(x+k)) = f (-x) := by
    intro x k
    simpa [neg_add,add_comm] using hf (-x) (-k)
  rw [← sample_shift hb (f := fun x => f (-x)) h (-t) 1]
  unfold samples
  rw [← sum_range_reflect (fun i : ℕ => f (-(((i:ℝ)+(-t+↑(1:ℤ)))/b))) b]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have he : (↑(b-1-i:ℕ):ℝ) + 1 + i = b := by
    exact_mod_cast (show b-1-i+1+i=b by omega)
  have e' : -((↑(b-1-i:ℕ)+(-t+↑(1:ℤ)))/b) = ((i:ℝ)+t)/b+↑(-1:ℤ) := by
    push_cast
    have : (0:ℝ) < b := by positivity
    field_simp
    linarith
  rw [e',hf]

variable {m M q d : ℕ} {f : ℝ → ℝ} {U H : ℝ}

theorem Peak.flip (hp : Peak m M q d U H f) : Peak m M q d U H (fun x => f (-x)) := by
  refine ⟨hp.pos,hp.hM,hp.un,hp.hn,hp.hb,hp.hz,?_,fun x => hp.high (-x),?_,?_⟩
  · intro x k
    simpa [neg_add,add_comm] using hp.per (-x) (-k)
  · intro hd b hb hm y hy hz
    simpa only [neg_div,abs_neg] using
      hp.far hd b hb hm (-y) (by rwa [abs_neg]) (by rwa [abs_neg])
  · intro x r F Z hx hr hn hf hz hg
    apply hp.near (-x) r F Z (by rwa [abs_neg]) hr hn (by rwa [gneg]) hz
    rw [show -x + 1/2 = -(x+1/2)+↑(1:ℤ) by push_cast; ring]
    have he : G m (-(x+1/2)+↑(1:ℤ)) = G m (-(x+1/2)) :=
      congrArg norm (Kper _ _ _)
    rwa [he,gneg]

theorem Peak.single (hp : Peak m M q d U H f) (k F Z : ℕ) {x : ℝ}
    (hx : M = 0 ∨ |x| ≤ 1/14) (hf : val F ≤ G m x)
    (hz : M = 0 ∨ G m (x+1/2) ≤ val Z) :
    f x ≤ val (bill M q k F Z) - val (benefit q k F)*U := by
  have hh := hp.near x _ _ _ hx (vle (le_max_left q (root (md k F)))) (nn _) hf (nn _) hz
  exact hh.trans (sub_le_sub (bill_ok k F Z hp.pos hp.hn hp.hb hp.hz)
    (mul_le_mul_of_nonneg_right (benefit_ok k F hp.pos) hp.un))

def billN (a A M q k J l u : ℕ) :=
  bill M q k (centerF a A l u) (otherG a A M l u) +
  both J l u (fun i j => bill M q k (sideF a A i j) (otherG a A M i j))

theorem sbill (a A q J l u : ℕ) : billN a A 0 q D J l u = feeN a A q J l u := by
  simp [billN,bill,feeN]

theorem vbill (a A M q k J l u : ℕ) (h : 0 < M) :
    billN a A M q k J l u = payN a A M q k J l u := by
  simp [billN,bill,payN,h.ne']

end PCMom
